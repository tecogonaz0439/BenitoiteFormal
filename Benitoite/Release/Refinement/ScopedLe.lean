import Benitoite.Release.Refinement.ClosureTypingCapture
import Benitoite.Release.Refinement.ScopedLeCore
import Benitoite.Release.Refinement.TypedFactsDerives

/-! # 閉じた文脈の、主張の列を範囲に持つ部分型

継続の部分型と閉包を閉じる部分型は、閉じた文脈で、正当化した主張の列を照会の範囲に持つ（`Ty.ScopedLe`）。その形の
部分型を、捕捉の代入で閉じる。依存列の関係の後続は、実引数の値で開き、値の自己の主張と事実の列を範囲に積む
（`TelClosure.openScoped`）。
-/

namespace Benitoite.Release.Refinement

/-- 開いた文脈の部分型を、捕捉の環境で閉じる。主張の列は値の代入の行き先へ移す（`Ty.LeQ.valueSubst`）。 -/
theorem CaptureOk.closeLe {P B Ψ R Γ Φ cap a b} (hc : CaptureOk P B Ψ R Γ Φ cap)
    (hA : Builtins.ValueAssumptions P B) (hl : Ty.ScopedLe P B [] Γ Φ a b) :
    Ty.ScopedLe P B [] [] [] (cap.closeTy a) (cap.closeTy b) := by
  obtain ⟨vs, ⟨hvs, hsub⟩, hl⟩ := hl
  obtain ⟨vs', j, s, l⟩ := hl.valueSubst hA hc.substOk.images
    (fun p hp => hc.conditions p (List.mem_append_right _ hp)) hvs hsub
  exact ⟨vs', ⟨j, s⟩, l⟩

/-- 依存列の関係の両辺を正規形にしても関係である。 -/
theorem TelClosure.norm_both {P L A Γ Φ t u} (h : TelClosure P L A Γ Φ t u) :
    TelClosure P L A Γ Φ (Tel.norm t) (Tel.norm u) :=
  ((TelClosure.refl.tail (TelLe.of_norm_eq (Tel.norm_idem t))).trans h).tail
    (TelLe.of_norm_eq (Tel.norm_idem u).symm)

private theorem extend_withSelf_shape {A : ResultScope} {a : Ty} {cs : List Ty} :
    ∀ x ∈ ((A.extend a).withSelf cs).typed, ∃ Y : Ty, x.2 = Y.shiftV 1 0 := by
  intro x hx
  simp only [ResultScope.withSelf, ResultScope.extend, ResultScope.shiftV, List.mem_append, List.mem_map,
    List.mem_cons] at hx
  rcases hx with ⟨c, _, rfl⟩ | rfl | ⟨y, _, rfl⟩
  · exact ⟨c, rfl⟩
  · exact ⟨a, rfl⟩
  · exact ⟨y.2, rfl⟩

/-- 自己の変数を束縛した範囲を実引数 `v` で開いた像（生の代入の後に閉じた部分をとる）は、自己の主張を積んだ列の
範囲に含まれる。 -/
theorem Ctx.scope_extend_withSelf_open_le {P : Program} {Γ : Ctx} {vs W : List VClaim} {a : Ty} {cs : List Ty}
    {v : Val} (hself : ∀ c ∈ a :: cs, c.claimable = true → (v.toTerm?.getD (.integer 0), c) ∈ VClaim.claims W)
    (hvs : ∀ x ∈ vs, x ∈ W) :
    ScopeLe ((((Ctx.scope P Γ vs).extend a).withSelf cs).rawBind (valEnv (openValue v))).closedPart
      (Ctx.scope P Γ W).closedPart := by
  have hb := Ctx.scope_extend_withSelf_bind_le (P := P) (Γ := Γ) (vs := vs) (W := W) (a := a) (cs := cs)
    (ν := (valEnv (openValue v)).values) rfl (fun _ => rfl) hself hvs
  refine ⟨hb.allowed, hb.recursion, fun y hy => hb.typed y ?_⟩
  simp only [ResultScope.closedPart, ResultScope.rawBind, ResultScope.bind, List.mem_filter, List.mem_map] at hy ⊢
  obtain ⟨⟨x, hx, rfl⟩, hcl⟩ := hy
  obtain ⟨Y, hY⟩ := extend_withSelf_shape x hx
  refine ⟨x, ⟨hx, ?_⟩, rfl⟩
  have hY' : x.2.rawBind (valEnv (openValue v)) = Y := by
    rw [hY]; exact Ty.rawBind_open_shiftV (fun _ => rfl) Y
  rw [hY', ← Ty.claimable_shiftV Y 1 0, ← hY] at hcl
  exact hcl

/-- 一束縛を開く置換の像は、普通の型の束縛ごとに型付く（文脈の形成を使わない）。 -/
theorem HasTypeVQ.openImages {P B Ψ Q C Γ Φ v a} (hv : HasTypeVQ P B Ψ Q C Γ Φ v a) :
    TypedImages P B Ψ Q C (Γ.extend a) Γ Φ (openValue v) := by
  intro i b hi ho
  cases i with
  | zero =>
    simp only [Ctx.extend,List.getElem?_cons_zero,Option.some.injEq] at hi
    cases hi
    rw [Ty.openValue_shift]
    exact hv.V_Normal
  | succ i =>
    simp only [Ctx.extend,List.getElem?_cons_succ,List.getElem?_map] at hi
    obtain ⟨x,hx,he⟩ := Option.map_eq_some_iff.mp hi
    cases x with
    | none => cases he
    | some t =>
      cases he
      rw [Ty.openValue_shift]
      exact (HasTypeVQ.V_Var hx ((Ty.ordinary_shiftV _ _ _).mp ho)).V_Normal

/-- 仮引数の型 `b` の値 `v` で後続を開く置換の材料。行き先の列 `W` は、`v` の自己の主張（`b` と、部分型の上の
型 `cs`）、もとの列 `vs`、文脈の事実の像を導く列を並べたものである。 -/
theorem HasTypeVQ.openScope {P B Ψ Q C Γ Φ b cs v} {vs : List VClaim}
    (hb : Ty.Annotation P C Γ b)
    (hvs : VClaims.Justified P B C Γ Φ vs)
    (hcs : ∀ c ∈ cs, Ty.LeQ P P.logic (Ctx.scope P Γ vs) Γ Φ b c)
    (hv : HasTypeVQ P B Ψ Q C Γ Φ v b) :
    ∃ W, VClaims.Justified P B C Γ Φ W ∧
      TransportCore (valEnv (openValue v)) (Γ.extend b) (Φ.map Pred.lift) Γ Φ ∧
      (∀ p ∈ (Γ.extend b).facts ++ Φ.map Pred.lift, Entails P.logic (Ctx.scope P Γ W).closedPart Γ.sortTable
        (Γ.facts ++ Φ) (predBind (valEnv (openValue v)).values p)) ∧
      ScopeLe ((((Ctx.scope P Γ vs).extend b).withSelf cs).rawBind (valEnv (openValue v))).closedPart
        (Ctx.scope P Γ W).closedPart := by
  have ht := hv.openImages
  obtain ⟨ws, hws, hfw⟩ := ht.facts_scoped (Φ := Φ.map Pred.lift) (fun p hp => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    rw [Pred.openValue_lift]
    exact Ctx.Derives.of_entails (Entails.hyp (List.mem_append_right Γ.facts hq)))
  let selfs : List VClaim := match v.toTerm? with
    | some t => VClaim.selfClaims t b cs
    | none => []
  have hjust : VClaims.Justified P B C Γ Φ (selfs ++ (vs ++ ws)) := by
    refine ⟨fun x hx => ?_, (hws.2.append hvs.2).prepend fun x hx => ?_⟩
    · rcases List.mem_append.mp hx with hx | hx
      · simp only [selfs] at hx
        split at hx
        · rename_i t ht
          simp only [VClaim.selfClaims, List.mem_cons, List.mem_map] at hx
          rcases hx with rfl | ⟨c, _, rfl⟩ <;> exact hv.toObsTyped ht
        · cases hx
      · rcases List.mem_append.mp hx with hx | hx
        · exact hvs.1 x hx
        · exact hws.1 x hx
    · simp only [selfs] at hx
      split at hx
      · simp only [VClaim.selfClaims, List.mem_cons, List.mem_map] at hx
        rcases hx with rfl | ⟨c, hc, rfl⟩
        · exact .refl
        · exact (hcs c hc).mono_scope (Ctx.scope_mono_claims fun _ hz => List.mem_append_left _ hz)
      · cases hx
  have hself : ∀ c ∈ b :: cs, c.claimable = true →
      (v.toTerm?.getD (.integer 0), c) ∈ VClaim.claims (selfs ++ (vs ++ ws)) := by
    intro c hc hcl
    have hsort : ∃ s, b.sort? = some s := by
      simp only [Ty.claimable, Bool.and_eq_true, Option.isSome_iff_exists] at hcl
      obtain ⟨s, hs⟩ := hcl.2
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ⟨s, hs⟩
      · exact ⟨s, (hcs c hc).sort_source hs⟩
    obtain ⟨s, hs⟩ := hsort
    obtain ⟨t, ht, _⟩ := hv.observation (sort := s) hs
    simp only [selfs, ht, Option.getD_some, VClaim.claims, List.map_append, List.mem_append]
    left
    simp only [VClaim.selfClaims, List.map_cons, List.map_map, List.mem_cons, List.mem_map, Function.comp_def]
    rcases List.mem_cons.mp hc with rfl | hc
    · exact .inl rfl
    · exact .inr ⟨c, hc, rfl⟩
  have hAB := Ctx.scope_extend_withSelf_open_le (P := P) (Γ := Γ) (vs := vs) (a := b) (cs := cs) (v := v) hself
    (fun x hx => List.mem_append_right _ (List.mem_append_left _ hx))
  exact ⟨_, hjust, ht.core, fun p hp => (hfw p hp).mono_scopeLe
    (Ctx.scope_mono_claims fun _ hz => List.mem_append_right _ (List.mem_append_right _ hz)).closedPart, hAB⟩

/-- 依存列の関係の後続を、仮引数の型 `b` の値 `v` で開く。 -/
theorem TelClosure.openScoped {P B Ψ Q C Γ Φ b cs t u v} {vs : List VClaim}
    (hb : Ty.Annotation P C Γ b)
    (hvs : VClaims.Justified P B C Γ Φ vs)
    (hcs : ∀ c ∈ cs, Ty.LeQ P P.logic (Ctx.scope P Γ vs) Γ Φ b c)
    (hv : HasTypeVQ P B Ψ Q C Γ Φ v b)
    (h : TelClosure P P.logic (((Ctx.scope P Γ vs).extend b).withSelf cs) (Γ.extend b) (Φ.map Pred.lift) t u) :
    TelClosure.Scoped P B C Γ Φ (Tel.bind (Tel.argumentsEnv v) t) (Tel.bind (Tel.argumentsEnv v) u) := by
  obtain ⟨W, hW, hc, hf, hAB⟩ := hv.openScope hb hvs hcs
  have hr := h.rawBindWith (valEnv (openValue v)) hc hf hAB
  rw [valEnv_openValue] at hr
  exact ⟨_, hW, hr.norm_both⟩

/-- 部分型の関係を、仮引数の型 `b` の値 `v` で開く。 -/
theorem Ty.LeQ.openScoped {P B Ψ Q C Γ Φ b cs r s v} {vs : List VClaim}
    (hb : Ty.Annotation P C Γ b)
    (hvs : VClaims.Justified P B C Γ Φ vs)
    (hcs : ∀ c ∈ cs, Ty.LeQ P P.logic (Ctx.scope P Γ vs) Γ Φ b c)
    (hv : HasTypeVQ P B Ψ Q C Γ Φ v b)
    (h : Ty.LeQ P P.logic (((Ctx.scope P Γ vs).extend b).withSelf cs) (Γ.extend b) (Φ.map Pred.lift) r s) :
    Ty.ScopedLe P B C Γ Φ (substTyValues (openValue v) r) (substTyValues (openValue v) s) := by
  obtain ⟨W, hW, hc, hf, hAB⟩ := hv.openScope hb hvs hcs
  exact ⟨_, hW, (h.rawBindWith (valEnv (openValue v)) hc hf hAB).norm⟩

/-- 依存列の一段の関係を、仮引数の型 `b` の値 `v` で開く。 -/
theorem TelLe.openScoped {P B Ψ Q C Γ Φ b cs t u v} {vs : List VClaim}
    (hb : Ty.Annotation P C Γ b)
    (hvs : VClaims.Justified P B C Γ Φ vs)
    (hcs : ∀ c ∈ cs, Ty.LeQ P P.logic (Ctx.scope P Γ vs) Γ Φ b c)
    (hv : HasTypeVQ P B Ψ Q C Γ Φ v b)
    (h : TelLe P P.logic (((Ctx.scope P Γ vs).extend b).withSelf cs) (Γ.extend b) (Φ.map Pred.lift) t u) :
    ∃ W, VClaims.Justified P B C Γ Φ W ∧
      TelLe P P.logic (Ctx.scope P Γ W) Γ Φ (Tel.bind (Tel.argumentsEnv v) t) (Tel.bind (Tel.argumentsEnv v) u) := by
  obtain ⟨W, hW, hc, hf, hAB⟩ := hv.openScope hb hvs hcs
  have hr := (h.rawBindWith (valEnv (openValue v)) hc hf hAB).norm
  rw [valEnv_openValue] at hr
  exact ⟨_, hW, hr⟩

/-- 条件の列を、元の文脈の事実と条件をすべて含む列へ広げる（範囲はそのまま）。 -/
theorem Ty.LeQ.weaken_mem {P L A Γ Φ Ξ a b} (h : Ty.LeQ P L A Γ Φ a b)
    (hm : ∀ q ∈ Γ.facts ++ Φ, q ∈ Γ.facts ++ Ξ) : Ty.LeQ P L A Γ Ξ a b := by
  have ht := Transport.id Γ Φ
  have hh := h.rawBind (renEnv id) (Δ := Γ) (Ψ := Ξ)
    ⟨ht.values, ht.references, ht.typeImages, by
      intro p hp
      simp only [renEnv_values, id_eq, predBind_id]
      exact .hyp (hm p hp), ht.allSigs⟩ (B := A) (by rw [ResultScope.rawBind_renEnv_id]; exact ScopeLe.refl _)
  simpa only [Ty.rawBind_id] using hh

/-- 範囲つきの部分型の条件の列を広げる（主張の列はそのまま）。 -/
theorem Ty.ScopedLe.weaken_mem {P B C Γ Φ Ξ a b} (h : Ty.ScopedLe P B C Γ Φ a b)
    (hm : ∀ q ∈ Γ.facts ++ Φ, q ∈ Γ.facts ++ Ξ) : Ty.ScopedLe P B C Γ Ξ a b := by
  obtain ⟨vs, ⟨hvs, hdc⟩, hl⟩ := h
  exact ⟨vs, ⟨fun x hx => (hvs x hx).weaken_mem hm, hdc.weaken hm⟩, hl.weaken_mem hm⟩

/-- 範囲つきの部分型を、外側に足した仮引数の束縛の下へ移す（主張の列もずらす）。 -/
theorem Ty.ScopedLe.under_params {P B C Γ Φ a b} (h : Ty.ScopedLe P B C Γ Φ a b)
    (hA : Builtins.ValueAssumptions P B) (ps : List Ty) :
    Ty.ScopedLe P B C (bindParams Γ ps) (liftMany ps.length Φ) (a.shiftV ps.length 0) (b.shiftV ps.length 0) := by
  obtain ⟨vs, ⟨hvs, hdc⟩, hl⟩ := h
  have hm := ShiftMap.outer Γ ps
  have hf : ∀ q ∈ Φ, Entails [] .empty (bindParams Γ ps).sortTable
      ((bindParams Γ ps).facts ++ liftMany ps.length Φ) (q.shiftV ps.length 0) :=
    fun q hq => .hyp (List.mem_append_right _ (by rw [liftMany_eq]; exact List.mem_map.mpr ⟨q, hq, rfl⟩))
  exact ⟨vs.map (VClaim.shiftV ps.length 0), ⟨VClaims.obs_shift_values hvs hA hm hf, hdc.shiftV hm (hm.transport hf)⟩,
    hl.shiftScoped hm hf⟩

end Benitoite.Release.Refinement
