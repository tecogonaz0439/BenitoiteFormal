import Benitoite.Release.Refinement.SubstTypingImagesScoped

/-! # 核の照会の範囲と値の代入

値の代入の下で、正当化した主張の列を行き先へ移す。項の像が欠ける主張（閉包などの観測できない値を代入した変数）は
落とす。落ちる主張の型は観測できないので、積める型ではなく、閉じた部分の範囲に残らない。行き先の列は、写した列に、
文脈の変数の像の主張と、事実を導く列 `ws` を足した列である。
-/

namespace Benitoite.Release.Refinement
variable {P : Program} {B : Builtins}

theorem Ty.NonObs.rawBind {a : Ty} (h : a.NonObs) (θ : SubstEnv) : (a.rawBind θ).NonObs := by
  cases a <;> simp only [Ty.rawBind, Ty.NonObs] at h ⊢
  case refined a p => exact Ty.NonObs.rawBind (a := a) h θ

theorem Ty.NonObs.sort_none {a : Ty} (h : a.NonObs) : a.sort? = none := by
  cases a with
  | refined a p => exact Ty.NonObs.sort_none (a := a) h
  | _ => first | rfl | simp [Ty.NonObs] at h

theorem Ty.NonObs.not_claimable {a : Ty} (h : a.NonObs) : a.claimable = false := by
  simp [Ty.claimable, h.sort_none]

theorem Ty.nonObs_substTyValues {σ : Nat → Val} {a : Ty} :
    (substTyValues σ a).NonObs ↔ (a.rawBind (valEnv σ)).NonObs := by
  unfold substTyValues Ty.bind; exact Ty.nonObs_norm _

/-- 値の代入の下の観測の像の型付けの行き先。項の像があれば型付き、欠ければ型は観測できない。 -/
def ObsSubst (P : Program) (B : Builtins) (C : TypeCtx) (Δ : Ctx) (Ξ : List Pred) (σ : Nat → Val)
    (t : Term) (a : Ty) : Prop :=
  match termBind? (valEnv σ).values t with
  | some t' => ObsTyped P B C Δ Ξ t' (substTyValues σ a)
  | none => (substTyValues σ a).NonObs

theorem ObsSubst.of_some {C Δ Ξ σ t a t'} (he : termBind? (valEnv σ).values t = some t')
    (h : ObsTyped P B C Δ Ξ t' (substTyValues σ a)) : ObsSubst P B C Δ Ξ σ t a := by
  unfold ObsSubst; rw [he]; exact h

theorem ObsSubst.of_none {C Δ Ξ σ t a} (he : termBind? (valEnv σ).values t = none)
    (h : (substTyValues σ a).NonObs) : ObsSubst P B C Δ Ξ σ t a := by
  unfold ObsSubst; rw [he]; exact h

theorem ObsSubst.some_of {C Δ Ξ σ t a t'} (h : ObsSubst P B C Δ Ξ σ t a)
    (he : termBind? (valEnv σ).values t = some t') : ObsTyped P B C Δ Ξ t' (substTyValues σ a) := by
  unfold ObsSubst at h; rw [he] at h; exact h

theorem ObsSubst.none_of {C Δ Ξ σ t a} (h : ObsSubst P B C Δ Ξ σ t a)
    (he : termBind? (valEnv σ).values t = none) : (substTyValues σ a).NonObs := by
  unfold ObsSubst at h; rw [he] at h; exact h

/-- 主張の値の代入の像。項の像が欠ける主張は落とす。 -/
noncomputable def VClaim.substV (σ : Nat → Val) (x : VClaim) : Option VClaim :=
  (termBind? (valEnv σ).values x.t).map fun t => ⟨t, substTyValues σ x.d, x.c.rawBind (valEnv σ)⟩

/-- 文脈の変数の像の主張（像の項があり、生の像の型を積める変数だけ）。 -/
noncomputable def Ctx.imageClaim (σ : Nat → Val) (Γ : Ctx) (i : Nat) : Option VClaim :=
  match Γ[i]?, (σ i).toTerm? with
  | some (some a), some t =>
    if (a.rawBind (valEnv σ)).claimable then some ⟨t, substTyValues σ a, a.rawBind (valEnv σ)⟩ else none
  | _, _ => none

noncomputable def Ctx.imageClaims (σ : Nat → Val) (Γ : Ctx) : List VClaim :=
  (List.range Γ.length).filterMap (Ctx.imageClaim σ Γ)

/-- 値の代入の行き先の主張の列。 -/
noncomputable abbrev VClaims.substV (σ : Nat → Val) (Γ : Ctx) (ws vs : List VClaim) : List VClaim :=
  vs.filterMap (VClaim.substV σ) ++ (Ctx.imageClaims σ Γ ++ ws)

theorem Ctx.imageClaim_spec {σ Γ i x} (h : Ctx.imageClaim σ Γ i = some x) :
    ∃ a t, Γ[i]? = some (some a) ∧ (σ i).toTerm? = some t ∧ (a.rawBind (valEnv σ)).claimable = true ∧
      x = ⟨t, substTyValues σ a, a.rawBind (valEnv σ)⟩ := by
  cases hg : Γ[i]? with
  | none => simp [Ctx.imageClaim, hg] at h
  | some o =>
    cases o with
    | none => simp [Ctx.imageClaim, hg] at h
    | some a =>
      cases htm : (σ i).toTerm? with
      | none => simp [Ctx.imageClaim, hg, htm] at h
      | some t =>
        by_cases hc : (a.rawBind (valEnv σ)).claimable = true
        · simp only [Ctx.imageClaim, hg, htm, hc, if_true, Option.some.injEq] at h
          exact ⟨a, t, rfl, rfl, hc, h.symm⟩
        · simp [Ctx.imageClaim, hg, htm, hc] at h

theorem Ctx.imageClaim_mem {σ Γ i a t} (hg : Γ[i]? = some (some a)) (htm : (σ i).toTerm? = some t)
    (hc : (a.rawBind (valEnv σ)).claimable = true) :
    (⟨t, substTyValues σ a, a.rawBind (valEnv σ)⟩ : VClaim) ∈ Ctx.imageClaims σ Γ := by
  obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.mp hg
  exact List.mem_filterMap.mpr ⟨i, List.mem_range.mpr hi, by simp [Ctx.imageClaim, hg, htm, hc]⟩

theorem Ctx.imageClaims_norm {σ Γ} : ∀ x ∈ Ctx.imageClaims σ Γ, x.d.norm = x.c.norm := by
  intro x hx
  obtain ⟨i, -, hi⟩ := List.mem_filterMap.mp hx
  obtain ⟨a, t, -, -, -, rfl⟩ := Ctx.imageClaim_spec hi
  simp only [substTyValues, Ty.bind, Ty.norm_idem]

theorem Ctx.imageClaims_typed {store Q C Γ Δ Ξ σ} (ht : TypedImages P B store Q C Γ Δ Ξ σ) :
    ∀ x ∈ Ctx.imageClaims σ Γ, ObsTyped P B C Δ Ξ x.t x.d := by
  intro x hx
  obtain ⟨i, -, hi⟩ := List.mem_filterMap.mp hx
  obtain ⟨a, t, hg, htm, hc, rfl⟩ := Ctx.imageClaim_spec hi
  simp only [Ty.claimable, Bool.and_eq_true] at hc
  have ho : a.Ordinary := (Ty.ordinary_bind_values a σ).mp (by
    unfold substTyValues Ty.bind; exact (Ty.ordinary_norm _).mpr (Ty.ordinary_of_closedObs hc.1))
  exact (ht i a hg ho).toObsTyped htm

theorem Ctx.scope_claim_mem {Δ : Ctx} {vs : List VClaim} {x : VClaim} (hx : x ∈ vs) (hc : x.c.claimable = true) :
    (x.t, x.c) ∈ (Ctx.scope P Δ vs).closedPart.typed := by
  simp only [ResultScope.closedPart, List.mem_filter, Ctx.scope, ResultScope.withClaims, VClaim.claims,
    List.mem_append, List.mem_map]
  exact ⟨.inl ⟨x, hx, rfl⟩, hc⟩

/-- 空の列の範囲の像（文脈の主張の像）は、行き先の列の範囲に含まれる。 -/
theorem Ctx.scope_valueSubst_nil_le {store Q C Γ Δ Ξ σ} (ht : TypedImages P B store Q C Γ Δ Ξ σ)
    (vs' ws : List VClaim) :
    ScopeLe ((Ctx.scope P Γ []).rawBind (valEnv σ)).closedPart
      (Ctx.scope P Δ (vs' ++ (Ctx.imageClaims σ Γ ++ ws))).closedPart := by
  refine ⟨fun f hf => hf, fun fs m hm => (by cases hm), ?_⟩
  intro y hy
  simp only [ResultScope.closedPart, List.mem_filter, Ctx.scope, ResultScope.withClaims, ResultScope.rawBind,
    List.mem_map, List.mem_append, VClaim.claims, List.map_nil, List.nil_append] at hy
  obtain ⟨⟨⟨t, a⟩, hmem, rfl⟩, hcl⟩ := hy
  obtain ⟨i, rfl, hi⟩ := Ctx.claimsFrom_mem hmem
  simp only [Nat.zero_add] at hi hcl ⊢
  have hcl' := hcl
  simp only [Ty.claimable, Bool.and_eq_true] at hcl'
  have ho : a.Ordinary := (Ty.ordinary_bind_values a σ).mp (by
    unfold substTyValues Ty.bind; exact (Ty.ordinary_norm _).mpr (Ty.ordinary_of_closedObs hcl'.1))
  cases htm : (σ i).toTerm? with
  | none =>
    have hn := (Ty.nonObs_substTyValues.mp ((ht i a hi ho).nonObs_of_toTerm_none htm)).not_claimable
    rw [hn] at hcl; cases hcl
  | some t =>
    have he : termBind (valEnv σ).values (.var i) = t := by simp [valEnv, htm]
    rw [he]
    exact Ctx.scope_claim_mem (x := ⟨t, substTyValues σ a, a.rawBind (valEnv σ)⟩)
      (List.mem_append_right _ (List.mem_append_left _ (Ctx.imageClaim_mem hi htm hcl))) hcl

/-- 列の頭の主張の像が行き先にあれば（積めるときだけ）、残りの列の包含から列の全体の包含が出る。 -/
theorem Ctx.scope_rawBind_cons_le {Γ : Ctx} {θ : SubstEnv} {x : VClaim} {rest : List VClaim} {A : ResultScope}
    (h : ScopeLe ((Ctx.scope P Γ rest).rawBind θ).closedPart A.closedPart)
    (hx : (x.c.rawBind θ).claimable = true → (termBind θ.values x.t, x.c.rawBind θ) ∈ A.closedPart.typed) :
    ScopeLe ((Ctx.scope P Γ (x :: rest)).rawBind θ).closedPart A.closedPart := by
  refine ⟨fun f hf => h.allowed f hf, fun fs m hm => h.recursion fs m hm, ?_⟩
  intro y hy
  simp only [ResultScope.closedPart, List.mem_filter, Ctx.scope, ResultScope.withClaims, ResultScope.rawBind,
    VClaim.claims, List.map_cons, List.cons_append, List.mem_cons] at hy
  obtain ⟨hmem | hmem, hcl⟩ := hy
  · subst hmem; exact hx hcl
  · apply h.typed y
    simp only [ResultScope.closedPart, List.mem_filter, Ctx.scope, ResultScope.withClaims, ResultScope.rawBind,
      VClaim.claims]
    exact ⟨hmem, hcl⟩

/-- 閉じた部分の範囲の照会を、置換の行き先の範囲 `B` へ移す（事実は `B` の照会で受ける）。 -/
theorem TransportCore.entails_closedWith {L : LogicDefs} {θ Γ Φ Δ Ξ p} {A B : ResultScope} (ht : TransportCore θ Γ Φ Δ Ξ)
    (hf : ∀ q ∈ Γ.facts ++ Φ, Entails L B.closedPart Δ.sortTable (Δ.facts ++ Ξ) (predBind θ.values q))
    (hAB : ScopeLe (A.rawBind θ).closedPart B.closedPart)
    (h : Entails L A.closedPart Γ.sortTable (Γ.facts ++ Φ) p) :
    Entails L B.closedPart Δ.sortTable (Δ.facts ++ Ξ) (predBind θ.values p) := by
  apply ((h.rawBindClosed θ ht.allSigs ht.values.sortPreserving).mono_scopeLe hAB).cut
  intro q hq
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
  exact hf r hr

theorem VClaims.substV_facts {Γ Φ Δ Ξ σ ws} {vs : List VClaim}
    (hfw : ∀ p ∈ Γ.facts ++ Φ,
      Entails P.logic (Ctx.scope P Δ ws).closedPart Δ.sortTable (Δ.facts ++ Ξ) (predBind (valEnv σ).values p)) :
    ∀ p ∈ Γ.facts ++ Φ, Entails P.logic (Ctx.scope P Δ (VClaims.substV σ Γ ws vs)).closedPart Δ.sortTable
      (Δ.facts ++ Ξ) (predBind (valEnv σ).values p) :=
  fun p hp => (hfw p hp).mono_scopeLe
    (Ctx.scope_mono_claims fun _ hy => List.mem_append_right _ (List.mem_append_right _ hy)).closedPart

/-- 主張の列を値の代入の行き先へ移す。要素ごとの像の型付け（`ObsSubst`）を受け、行き先の列の正当化と、
範囲の包含を返す。 -/
theorem VClaims.substV_ok {store Q C Γ Φ Δ Ξ σ ws} (ht : TypedImages P B store Q C Γ Δ Ξ σ)
    (hws : VClaims.Justified P B C Δ Ξ ws)
    (hfw : ∀ p ∈ Γ.facts ++ Φ,
      Entails P.logic (Ctx.scope P Δ ws).closedPart Δ.sortTable (Δ.facts ++ Ξ) (predBind (valEnv σ).values p)) :
    ∀ {vs : List VClaim}, (∀ x ∈ vs, ObsSubst P B C Δ Ξ σ x.t x.d) → VClaims.SubOk P Γ Φ vs →
      (∀ x ∈ VClaims.substV σ Γ ws vs, ObsTyped P B C Δ Ξ x.t x.d) ∧
      VClaims.SubOk P Δ Ξ (VClaims.substV σ Γ ws vs) ∧
      ScopeLe ((Ctx.scope P Γ vs).rawBind (valEnv σ)).closedPart
        (Ctx.scope P Δ (VClaims.substV σ Γ ws vs)).closedPart
  | [], _, _ => by
    refine ⟨fun x hx => ?_, ?_, Ctx.scope_valueSubst_nil_le ht [] ws⟩
    · simp only [VClaims.substV, List.filterMap_nil, List.nil_append, List.mem_append] at hx
      rcases hx with hx | hx
      · exact Ctx.imageClaims_typed ht x hx
      · exact hws.1 x hx
    · simpa only [VClaims.substV, List.filterMap_nil, List.nil_append] using
        hws.2.append (VClaims.SubOk.of_norm Ctx.imageClaims_norm)
  | x :: rest, hr, .cons hx hsub => by
    obtain ⟨j, s, le⟩ := VClaims.substV_ok ht hws hfw (fun y hy => hr y (.tail _ hy)) hsub
    have hl := hx.rawBindWith (valEnv σ) ht.core (VClaims.substV_facts (vs := rest) hfw) le
    cases hterm : termBind? (valEnv σ).values x.t with
    | none =>
      have hnc : (x.c.rawBind (valEnv σ)).NonObs :=
        hl.nonObs (Ty.nonObs_substTyValues.mp ((hr x (.head _)).none_of hterm))
      have heq : VClaims.substV σ Γ ws (x :: rest) = VClaims.substV σ Γ ws rest := by
        simp only [VClaims.substV, List.filterMap_cons, VClaim.substV, hterm, Option.map_none]
      rw [heq]
      refine ⟨j, s, Ctx.scope_rawBind_cons_le le fun hc => ?_⟩
      rw [hnc.not_claimable] at hc; cases hc
    | some t' =>
      have heq : VClaims.substV σ Γ ws (x :: rest) =
          ⟨t', substTyValues σ x.d, x.c.rawBind (valEnv σ)⟩ :: VClaims.substV σ Γ ws rest := by
        simp only [VClaims.substV, List.filterMap_cons, VClaim.substV, hterm, Option.map_some, List.cons_append]
      rw [heq]
      refine ⟨fun y hy => ?_, .cons (.trans (.convert ?_) hl) s, ?_⟩
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact (hr x (.head _)).some_of hterm
        · exact j y hy
      · simp only [substTyValues, Ty.bind, Ty.norm_idem]
      · refine Ctx.scope_rawBind_cons_le
          (le.trans (Ctx.scope_mono_claims fun _ hy => List.mem_cons_of_mem _ hy).closedPart) fun hc => ?_
        have he : termBind (valEnv σ).values x.t = t' := by simp only [termBind, hterm, Option.getD_some]
        rw [he]
        exact Ctx.scope_claim_mem (x := ⟨t', substTyValues σ x.d, x.c.rawBind (valEnv σ)⟩) (.head _) hc

end Benitoite.Release.Refinement
