import Benitoite.Release.Refinement.Surface.Property1Calls

/-!
# 性質1の分岐と束縛の補題

条件の値を一つ束縛した文脈で枝を型付ける（設計書 01-12「Lists, lambdas, conditionals, and match」）。表層の枝は元の文脈で
型付け、脱糖は枝の自由変数を一つ移す。枝の事実の列は、束縛した条件の値の真偽から導ける。
-/

namespace Benitoite.Release.Refinement.Surface

variable {P : Refinement.Program} {B : Builtins} {Q : NoFailCtx} {C : TypeCtx}

/-- 元の文脈の計算を、一つ束縛を加えた文脈へ移す。事実は束縛の下で導ける。 -/
theorem shift_one {Γ Φ Φ' R L m b ε a} (hA : Builtins.ValueAssumptions P B)
    (h : HasTypeCQ P B StoreTy.empty Q C Γ Φ R m b ε L)
    (hf : ∀ q ∈ Φ, Entails [] .empty (Γ.extend a).sortTable ((Γ.extend a).facts ++ Φ') (q.shiftV 1 0)) :
    HasTypeCQ P B StoreTy.empty Q C (Γ.extend a) Φ' (R.map (Ty.shiftV 1 0)) (m.rename (· + 1))
      (b.shiftV 1 0) (Eff.shiftV 1 0 ε) (localExtend 1 L) := by
  have hm : FullShiftMap 1 0 Γ (Γ.extend a) := by simpa only [bindParams_single, List.length_cons, List.length_nil, Nat.zero_add] using FullShiftMap.outer Γ [a]
  have hh := h.shift_values hA storeEmpty_wf (StoreTy.Extends.refl _) hm (LocalCtx.Shift.outer 1 L) hf
  simpa only [shiftIndex_add] using hh

/-- 同じ事実の列は、一つ束縛を加えた文脈でも導ける。 -/
theorem facts_lift (Γ : Ctx) (Φ : List Pred) (a : Ty) (Ξ : List Pred) :
    ∀ q ∈ Φ, Entails [] .empty (Γ.extend a).sortTable ((Γ.extend a).facts ++ Ξ ++ Φ.map Pred.lift) (q.shiftV 1 0) := by
  intro q hq
  have h := Entails.under_params (Γ := Γ) (Φ := Φ) (Entails.hyp (List.mem_append_right _ hq)) [a]
  simp only [bindParams_single, List.length_cons, List.length_nil, Nat.zero_add, liftMany_one] at h
  apply h.weaken
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · exact List.mem_append_left _ (List.mem_append_left _ hr)
  · exact List.mem_append_right _ hr

/-- 同前。条件の値の真偽の事実を一つ加えた文脈でも、元の事実の列は導ける（and の偽の枝の false）。 -/
theorem facts_lift_cond (Γ : Ctx) (Φ : List Pred) (a : Ty) (b : Bool) :
    ∀ q ∈ Φ, Entails [] .empty (Γ.extend a).sortTable ((Γ.extend a).facts ++ boolCond (.var 0) b :: Φ.map Pred.lift) (q.shiftV 1 0) := by
  simpa only [List.append_assoc, List.singleton_append] using facts_lift Γ Φ a [boolCond (.var 0) b]

/-- 条件の計算を束縛し、その値で分岐する。枝は条件の値を束縛した文脈で型付ける。 -/
theorem ite_typed {Γ Φ R L m yes no a b ε} (hm : HasTypeCQ P B StoreTy.empty Q C Γ Φ R m a ε L)
    (ho : Ordinary a) (hle : Ty.LeQ P [] .empty (Γ.extend a) (Φ.map Pred.lift) (a.shiftV 1 0) (.base .boolean))
    (hy : HasTypeCQ P B StoreTy.empty Q C (Γ.extend a) (boolCond (.var 0) true :: Φ.map Pred.lift)
      (R.map (Ty.shiftV 1 0)) yes (b.shiftV 1 0) (Eff.shiftV 1 0 ε) (localExtend 1 L))
    (hn : HasTypeCQ P B StoreTy.empty Q C (Γ.extend a) (boolCond (.var 0) false :: Φ.map Pred.lift)
      (R.map (Ty.shiftV 1 0)) no (b.shiftV 1 0) (Eff.shiftV 1 0 ε) (localExtend 1 L))
    (hb : Ty.Declared P C Γ b) :
    HasTypeCQ P B StoreTy.empty Q C Γ Φ R (.letIn m (.ite (.var 0) yes no)) b ε L := by
  have hv : HasTypeVQ P B StoreTy.empty Q C (Γ.extend a) (Φ.map Pred.lift) (.var 0) (a.shiftV 1 0) :=
    .V_Var (by simp [Ctx.extend]) ((Ty.ordinary_shiftV _ _ _).mpr ho)
  have hbool : HasTypeVQ P B StoreTy.empty Q C (Γ.extend a) (Φ.map Pred.lift) (.var 0) (.base .boolean) :=
    .V_Sub₀ hv hle trivial trivial trivial
  exact .C_Let hm (.C_If hbool rfl hy hn) hb

/-- 篩の自己を読まない述語は、自己の位置へ何を代入しても変わらない。 -/
theorem pred_open_shiftV_zero (p : Pred) (t : Term) : (p.shiftV 1 0).open t = p := by
  simp only [Pred.shiftV, Pred.open, predBind_comp]
  have hi : (fun i => (some (Term.var (shiftIndex 1 0 i))).bind
      (termBind? (fun j => match j with | 0 => some t | j+1 => some (.var j)))) =
      (fun i => some (Term.var i)) := by
    funext i
    simp [termBind?, shiftIndex]
  exact (congrArg (fun σ => predBind σ p) hi).trans (predBind_id p)

/-- 単位値は、事実の列から導ける自己を読まない q の篩付きの `Unit` を持つ（else なしの if の偽の枝）。 -/
theorem unit_refined {Γ Φ R L q ε} (ha : Ty.Annotation P C Γ (.refined (.base .unit) (q.shiftV 1 0)))
    (hq : Entails [] .empty Γ.sortTable (Γ.facts ++ Φ) q) :
    HasTypeCQ P B StoreTy.empty Q C Γ Φ R (.ret (.const .unit)) (.refined (.base .unit) (q.shiftV 1 0)) ε L :=
  .C_Eff (.C_Return (.V_Refine₀ (sort := .unit) (.V_Const trivial) rfl rfl ha.sorted.2 ha.wf.2.1
    (by rw [pred_open_shiftV_zero]; exact hq) ha.declared.1 ha.declared.2)) (Eff.covers_empty _ _ _)

/-- `Unit{u | q}` の値を束縛した文脈では、q と外側の事実から導ける事実の列が後ろの文の事実として導ける。 -/
theorem seq_facts {Γ : Ctx} {Φ Φ' : List Pred} {q : Pred} (hf : ∀ r ∈ Φ', Entails [] .empty Γ.sortTable (Γ.facts ++ q :: Φ) r) :
    ∀ r ∈ Φ', Entails [] .empty (Γ.extend (.refined (.base .unit) (q.shiftV 1 0))).sortTable ((Γ.extend (.refined (.base .unit) (q.shiftV 1 0))).facts ++ Φ.map Pred.lift)
      (r.shiftV 1 0) := by
  intro r hr
  have h := Entails.under_params (hf r hr) [.refined (.base .unit) (q.shiftV 1 0)]
  simp only [bindParams_single, List.length_cons, List.length_nil, Nat.zero_add, liftMany_one,
    List.map_cons] at h
  apply h.cut
  intro s hs
  rcases List.mem_append.mp hs with hs | hs
  · exact .hyp (List.mem_append_left _ hs)
  · rcases List.mem_cons.mp hs with rfl | hs
    · have hl : q.lift = q.shiftV 1 0 := by
        simp only [Pred.lift, Pred.shiftV]
        congr 1
      rw [hl]
      apply Entails.of_conjuncts
      intro c hc
      apply Entails.hyp
      apply List.mem_append_left
      apply Ctx.mem_facts_extend.mpr
      left
      simpa [Ty.assume, Ty.core, Ty.carrierFacts, Ty.refinementPredicates] using hc
    · exact .hyp (List.mem_append_right _ hs)

/-- 外側の文脈の通常の値を、継続を隠してから引数を束縛した文脈で読む。 -/
theorem ShiftMap.hideOuter (Γ : Ctx) (ps : List Ty) : ShiftMap ps.length 0 Γ (bindParams (hideConts Γ) ps) := by
  have h := ShiftMap.outer (hideConts Γ) ps
  refine ⟨by simpa [hideConts] using h.length, fun i a hi ho => h.lookup i a ?_ ho⟩
  exact hideConts_lookup.mpr ⟨hi, ho⟩

end Benitoite.Release.Refinement.Surface
