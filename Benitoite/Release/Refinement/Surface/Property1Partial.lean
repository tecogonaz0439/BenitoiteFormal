import Benitoite.Release.Refinement.Surface.Property1Interp

/-!
# 性質1の部分適用の補題

部分適用は穴を引数とするラムダに脱糖する（設計書 01-12「Desugaring from the surface language」の前段）。固定の式はラムダの本体で書いた順に
束縛し、穴はラムダの引数を直接参照する。固定の式は継続を隠した元の文脈で型付け、ラムダの引数の下へ移す。
-/

namespace Benitoite.Release.Refinement.Surface

variable {P : Refinement.Program} {B : Builtins} {Q : NoFailCtx} {C : TypeCtx}

/-- 穴を含む引数の固定の式の脱糖を、ソース順に並べる。 -/
noncomputable def fixedComps (op : OpPrim) : HoleArgs → List Comp
  | .nil => []
  | .expr _ _ e rest => desugarExpr op .other e :: fixedComps op rest
  | .hole _ _ _ rest => fixedComps op rest

theorem argEvals_desugarHoleArgs (op : OpPrim) (n : Nat) : (args : HoleArgs) →
    argEvals (desugarHoleArgs op n args) = (fixedComps op args).map (Comp.rename (· + n))
  | .nil => rfl
  | .expr _ _ _ rest => by
    simp [desugarHoleArgs, argEvals, fixedComps, argEvals_desugarHoleArgs op n rest]
  | .hole _ _ _ rest => by
    simp [desugarHoleArgs, argEvals, fixedComps, argEvals_desugarHoleArgs op n rest]

theorem fixedComps_length (op : OpPrim) : (args : HoleArgs) → (fixedComps op args).length = args.fixedCount
  | .nil => rfl
  | .expr _ _ _ rest => by simp [fixedComps, HoleArgs.fixedCount, fixedComps_length op rest]
  | .hole _ _ _ rest => by simp [fixedComps, HoleArgs.fixedCount, fixedComps_length op rest]

theorem argValues_desugarHoleArgs (op : OpPrim) (n m : Nat) : (args : HoleArgs) →
    argValues m (desugarHoleArgs op n args) = args.argVals m
  | .nil => rfl
  | .expr _ _ _ rest => by
    simp [desugarHoleArgs, argValues, HoleArgs.argVals, argValues_desugarHoleArgs op n m rest,
      argEvals_desugarHoleArgs, fixedComps_length]
  | .hole _ _ _ rest => by
    simp [desugarHoleArgs, argValues, HoleArgs.argVals, argValues_desugarHoleArgs op n m rest, Val.rename]

theorem localExtend_nil_lookup : ∀ (n i : Nat) (b : BuilderKind), (localExtend n [])[i]? ≠ some (some b)
  | 0, i, b => by simp [localExtend]
  | n + 1, 0, b => by simp [localExtend, LocalCtx.extend]
  | n + 1, i + 1, b => by
    simp only [localExtend, LocalCtx.extend, List.getElem?_cons_succ, List.getElem?_map]
    intro h
    cases hi : (localExtend n [])[i]? with
    | none => simp [hi] at h
    | some x =>
      cases x with
      | none => simp [hi] at h
      | some y => exact localExtend_nil_lookup n i y hi

/-- 引数だけを束縛した局所の文脈は、構築器を持たない。 -/
theorem localExtend_nil_shift (n : Nat) : LocalCtx.Shift 0 0 (localExtend n []) [] :=
  fun i b h => absurd h (localExtend_nil_lookup n i b)

/-- 計算の列を、ラムダの引数を束縛した文脈へ移す。構築器の文脈は空のまま保つ。 -/
theorem CompsTy.shiftParams {Γ Φ R ms as ε} (hA : Builtins.ValueAssumptions P B)
    (h : CompsTy P B StoreTy.empty Q C Γ Φ R [] ms as ε) (ps : List Ty) :
    CompsTy P B StoreTy.empty Q C (bindParams Γ ps) (liftMany ps.length Φ) (R.map (Ty.shiftV ps.length 0)) []
      (ms.map (Comp.rename (· + ps.length))) (as.map (Ty.shiftV ps.length 0)) (Eff.shiftV ps.length 0 ε) := by
  induction h with
  | nil => exact .nil
  | cons hm _ ih =>
    have hh := hm.shift_values hA storeEmpty_wf (StoreTy.Extends.refl _) (FullShiftMap.outer _ ps)
      (LocalCtx.Shift.outer ps.length []) (facts_under _ _ ps)
    simp only [shiftIndex_add] at hh
    exact .cons (HasTypeCQ.local_zero hh (localExtend_nil_shift _)) ih

theorem shift_outerType {a : Ty} {k : Nat} (h : a.renameFixed (shiftImage k) = true) :
    (a.renameValues (unshiftValue k 0)).shiftV k 0 = a := by
  rw [Ty.shiftV_eq_renameValues, Ty.renameValues_comp]
  exact (Ty.renameFixed_iff (shiftImage k) a).mp h

theorem shift_outerEffect {e : Eff} {k : Nat} (h : e.renameFixed (shiftImage k) = true) :
    (e.renameValues (unshiftValue k 0)).shiftV k 0 = e := by
  rw [Eff.shiftV_eq_renameValues, Eff.renameValues_comp]
  exact (Eff.renameFixed_iff (shiftImage k) e).mp h

theorem holeLam_shift (ns : List String) (ps : List Ty) (r : Ty) (ε : Eff) (body : Comp)
    (hp : paramsIndependent ps 0 = true) :
    holeLam ns ps (r.shiftV ps.length 0) (Eff.shiftV ps.length 0 ε) body = .lam ns (outerParams ps 0) body := by
  have h := (shiftImage_pair_iff ps.length _ _).mp ⟨r, ε, rfl, rfl⟩
  simp only [holeLam, lambdaIndependent, hp, h, Bool.and_self, if_true]

theorem holeLam_dependent {ns : List String} {ps : List Ty} {r : Ty} {e : Eff} {body : Comp}
    (h : lambdaIndependent ps r e = false) :
    holeLam ns ps r e body = .dependentLam (signatureTel ns ps r e) body := by
  simp only [holeLam, h, Bool.false_eq_true, if_false]

private theorem extendMany_outerParams_aux (Γ : Ctx) (ps pre : List Ty)
    (h : paramsIndependent ps pre.length = true) :
    (bindParams Γ pre).extendMany ps = bindParams Γ (pre ++ outerParams ps pre.length) := by
  induction ps generalizing pre with
  | nil => simp [Ctx.extendMany, outerParams]
  | cons a ps ih =>
    obtain ⟨ha, ht⟩ := Bool.and_eq_true_iff.mp h
    have hl : (pre ++ [a.renameValues (unshiftValue pre.length 0)]).length = pre.length + 1 := by simp
    specialize ih (pre ++ [a.renameValues (unshiftValue pre.length 0)]) (by rw [hl]; exact ht)
    rw [bindParams_snoc, shift_outerType ha, hl] at ih
    simpa only [Ctx.extendMany, outerParams, List.append_assoc, List.singleton_append] using ih

theorem extendMany_outerParams {ps : List Ty} (Γ : Ctx) (h : paramsIndependent ps 0 = true) :
    Γ.extendMany ps = bindParams Γ (outerParams ps 0) := by
  simpa using extendMany_outerParams_aux Γ ps [] h

theorem fullShiftMap_extendMany (Γ : Ctx) (ps : List Ty) :
    FullShiftMap ps.length 0 Γ (Γ.extendMany ps) := by
  refine ⟨Ctx.extendMany_length Γ ps, fun i a hi => ?_⟩
  induction ps generalizing Γ i a with
  | nil => simpa [Ctx.extendMany, shiftIndex, Ty.shiftV_zero] using hi
  | cons p ps ih =>
    have hi' : (Γ.extend p)[i+1]? = some (some (a.shiftV 1 0)) := by
      simp [Ctx.extend, hi]
    simpa [Ctx.extendMany, shiftIndex, Ty.shiftV_add, Nat.add_comm 1, Nat.add_assoc] using
      ih (Γ := Γ.extend p) (i := i+1) (a := a.shiftV 1 0) hi'

theorem shiftMap_hideExtendMany (Γ : Ctx) (ps : List Ty) :
    ShiftMap ps.length 0 Γ ((hideConts Γ).extendMany ps) := by
  have h := fullShiftMap_extendMany (hideConts Γ) ps
  exact ⟨by simpa [hideConts] using h.length, fun i a hi ho => h.lookup i a (hideConts_lookup.mpr ⟨hi, ho⟩)⟩

theorem facts_extendMany (Γ : Ctx) (Φ : List Pred) (ps : List Ty) :
    ∀ q ∈ Φ, Entails [] .empty (Γ.extendMany ps).sortTable ((Γ.extendMany ps).facts ++ liftMany ps.length Φ) (q.shiftV ps.length 0) := by
  intro q hq
  apply Entails.hyp
  exact List.mem_append_right _ (by rw [liftMany_eq]; exact List.mem_map_of_mem hq)

theorem CompsTy.shiftDependentParams {Γ Φ R ms as ε} (hA : Builtins.ValueAssumptions P B)
    (h : CompsTy P B StoreTy.empty Q C Γ Φ R [] ms as ε) (ps : List Ty) :
    CompsTy P B StoreTy.empty Q C (Γ.extendMany ps) (liftMany ps.length Φ) (R.map (Ty.shiftV ps.length 0)) []
      (ms.map (Comp.rename (· + ps.length))) (as.map (Ty.shiftV ps.length 0)) (Eff.shiftV ps.length 0 ε) := by
  induction h with
  | nil => exact .nil
  | cons hm _ ih =>
    have hh := hm.shift_values hA storeEmpty_wf (StoreTy.Extends.refl _) (fullShiftMap_extendMany _ ps)
      (LocalCtx.Shift.outer ps.length []) (facts_extendMany _ _ ps)
    simp only [shiftIndex_add] at hh
    exact .cons (HasTypeCQ.local_zero hh (localExtend_nil_shift _)) ih

/-- 型付けした本体を、引数を一つずつ束縛する依存列の型付けへ写す。 -/
theorem signatureTel_body {Γ Φ r e body} (ns : List String) (ps : List Ty) (hlen : ns.length = ps.length)
    (h : HasTypeCQ P B StoreTy.empty Q C (Γ.extendMany ps) (liftMany ps.length Φ) (some r) body r e []) :
    TelBodyTy P B StoreTy.empty Q C Γ Φ (signatureTel ns ps r e) body := by
  induction ns generalizing ps Γ Φ with
  | nil =>
    cases ps with
    | nil => exact .done h
    | cons => simp at hlen
  | cons n ns ih =>
    cases ps with
    | nil => simp at hlen
    | cons a ps =>
      refine .param (ih ps (by simpa using hlen) ?_)
      simpa only [Ctx.extendMany, List.length_cons, Nat.add_comm _ 1, ← liftMany_one, liftMany_add] using h

theorem telBinders_signatureTel : ∀ (ns : List String) (ps : List Ty) (r : Ty) (e : Eff), ns.length = ps.length →
    telBinders (signatureTel ns ps r e) = ps.length
  | [], [], _, _, _ => rfl
  | _ :: ns, _ :: ps, r, e, h => by
    simp only [signatureTel, telBinders, List.length_cons]
    rw [telBinders_signatureTel ns ps r e (by simpa using h)]
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h

/-- 戻り値型を持たない計算の列は、効果を被覆で広げて任意の戻り値型で読める。 -/
theorem CompsTy.retarget {Γ Φ ms as ε ε'} (h : CompsTy P B StoreTy.empty Q C Γ Φ none [] ms as ε)
    (hc : Eff.Covers Γ Φ ε' ε) (R' : Option Ty) : CompsTy P B StoreTy.empty Q C Γ Φ R' [] ms as ε' := by
  induction h with
  | nil => exact .nil
  | cons hm _ ih => exact .cons (.C_Eff (HasTypeCQ.withReturn hm rfl rfl R') hc) (ih hc)

end Benitoite.Release.Refinement.Surface
