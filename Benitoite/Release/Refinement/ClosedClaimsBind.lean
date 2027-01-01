import Benitoite.Release.Refinement.Basic
import Benitoite.Release.Refinement.RawBindingShift
import Benitoite.Release.Refinement.ClosedClaims

/-!
# 閉じた主張の代入での写し

閉じた主張だけの範囲（`ResultScope.closedPart`）の導出は、型の構造を替える代入を含む任意の代入で写せる
（`Entails.rawBindClosed`）。閉じた型の生の代入は値と範囲の像だけで決まり（`Ty.rawBind_closedObs`）、像も閉じて
いる（`Ty.claimable_rawBind`）。
-/
namespace Benitoite.Release.Refinement

mutual
  /-- 閉じた型の生の代入は、範囲と値の像だけで決まる。 -/
  theorem Ty.rawBind_closedObs {θ θ' : SubstEnv} (hr : θ.ranges = θ'.ranges) (hv : θ.values = θ'.values) :
      (a : Ty) → Ty.closedObs a = true → a.rawBind θ = a.rawBind θ'
    | .base _, _ | .bytes, _ | .ctor _, _ | .pathBases, _ | .scopePattern _, _ => by simp only [Ty.rawBind]
    | .opaque _ _, _ | .scoped _ _ _, _ => by simp only [Ty.rawBind, hr]
    | .data _ as, h | .external _ as, h => by
      simp only [Ty.closedObs] at h; simp only [Ty.rawBind, rawBindTys_closedObs hr hv as h]
    | .list a, h | .reference a, h | .lazy a, h | .set a, h | .dict _ a, h => by
      simp only [Ty.closedObs] at h; simp only [Ty.rawBind, Ty.rawBind_closedObs hr hv a h]
    | .map a b, h => by
      simp only [Ty.closedObs, Bool.and_eq_true] at h
      simp only [Ty.rawBind, Ty.rawBind_closedObs hr hv a h.1, Ty.rawBind_closedObs hr hv b h.2]
    | .refined a p, h => by
      simp only [Ty.closedObs, Bool.and_eq_true] at h; simp only [Ty.rawBind, Ty.rawBind_closedObs hr hv a h.1, hv]
    | .fn .., h | .tvar _, h | .cont .., h | .tapp .., h | .dependentFn _, h => by simp [Ty.closedObs] at h
  theorem rawBindTys_closedObs {θ θ' : SubstEnv} (hr : θ.ranges = θ'.ranges) (hv : θ.values = θ'.values) :
      (as : List Ty) → closedObsTys as = true → rawBindTys θ as = rawBindTys θ' as
    | [], _ => rfl
    | a :: as, h => by
      simp only [closedObsTys, Bool.and_eq_true] at h
      simp only [rawBindTys, Ty.rawBind_closedObs hr hv a h.1, rawBindTys_closedObs hr hv as h.2]
end

mutual
  /-- 閉じた型の生の代入の像も閉じている（値の像の項の署名が閉じていれば）。 -/
  theorem Ty.closedObs_rawBind (θ : SubstEnv) (hν : θ.values.AllSigs (SymbolSig.tvarsBelow? 0)) :
      (a : Ty) → Ty.closedObs a = true → Ty.closedObs (a.rawBind θ) = true
    | .base _, _ | .bytes, _ | .ctor _, _ | .pathBases, _ | .scopePattern _, _
    | .opaque _ _, _ | .scoped _ _ _, _ => by simp only [Ty.rawBind, Ty.closedObs]
    | .data _ as, h | .external _ as, h => by
      simp only [Ty.closedObs] at h; simp only [Ty.rawBind, Ty.closedObs, closedObsTys_rawBind θ hν as h]
    | .list a, h | .reference a, h | .lazy a, h | .set a, h | .dict _ a, h => by
      simp only [Ty.closedObs] at h; simp only [Ty.rawBind, Ty.closedObs, Ty.closedObs_rawBind θ hν a h]
    | .refined a p, h => by
      simp only [Ty.closedObs, Bool.and_eq_true] at h
      simp only [Ty.rawBind, Ty.closedObs, Bool.and_eq_true]
      exact ⟨Ty.closedObs_rawBind θ hν a h.1, Pred.allSigs?_predBind hν.up p h.2⟩
    | .map a b, h => by
      simp only [Ty.closedObs, Bool.and_eq_true] at h
      simp only [Ty.rawBind, Ty.closedObs, Ty.closedObs_rawBind θ hν a h.1, Ty.closedObs_rawBind θ hν b h.2,
        Bool.and_self]
    | .fn .., h | .tvar _, h | .cont .., h | .tapp .., h | .dependentFn _, h => by simp [Ty.closedObs] at h
  theorem closedObsTys_rawBind (θ : SubstEnv) (hν : θ.values.AllSigs (SymbolSig.tvarsBelow? 0)) :
      (as : List Ty) → closedObsTys as = true → closedObsTys (rawBindTys θ as) = true
    | [], _ => rfl
    | a :: as, h => by
      simp only [closedObsTys, Bool.and_eq_true] at h
      simp only [rawBindTys, closedObsTys, Ty.closedObs_rawBind θ hν a h.1, closedObsTys_rawBind θ hν as h.2,
        Bool.and_self]
end

/-- 閉じた型の生の代入は sort を保つ。 -/
theorem Ty.sort?_rawBind_closedObs (θ : SubstEnv) :
    (a : Ty) → Ty.closedObs a = true → (a.rawBind θ).sort? = a.sort?
  | .refined a _, h => by
    simp only [Ty.closedObs, Bool.and_eq_true] at h
    simp only [Ty.rawBind, Ty.sort?]
    exact Ty.sort?_rawBind_closedObs θ a h.1
  | .base _, _ | .opaque _ _, _ | .bytes, _ | .ctor _, _ | .scoped .., _ | .pathBases, _ | .scopePattern _, _
  | .data _ _, _ | .external _ _, _ | .list _, _ | .reference _, _ | .lazy _, _ | .set _, _ | .dict _ _, _
  | .map _ _, _ => by simp only [Ty.rawBind, Ty.sort?]
  | .fn .., h | .tvar _, h | .cont .., h | .tapp .., h | .dependentFn _, h => by simp [Ty.closedObs] at h

theorem Ty.claimable_rawBind (θ : SubstEnv) (hν : θ.values.AllSigs (SymbolSig.tvarsBelow? 0)) (a : Ty)
    (h : a.claimable = true) : (a.rawBind θ).claimable = true := by
  simp only [Ty.claimable, Bool.and_eq_true] at h ⊢
  exact ⟨Ty.closedObs_rawBind θ hν a h.1, by rw [Ty.sort?_rawBind_closedObs θ a h.1]; exact h.2⟩

/-! ## 閉じた部分と導出の写し -/
theorem closedPart_rawBind_valuesPart (A : ResultScope) (θ : SubstEnv) :
    A.closedPart.rawBind θ = A.closedPart.rawBind θ.valuesPart := by
  simp only [ResultScope.rawBind, ResultScope.closedPart, SubstEnv.valuesPart, ResultScope.mk.injEq, true_and]
  apply List.map_congr_left
  intro x hx
  have hc := (List.mem_filter.mp hx).2
  simp only [Ty.claimable, Bool.and_eq_true] at hc
  simp only [Ty.rawBind_closedObs (θ := θ) (θ' := θ.valuesPart) rfl rfl x.2 hc.1, SubstEnv.valuesPart]

theorem closedPart_rawBind_sub (A : ResultScope) (θ : SubstEnv) (hν : θ.values.AllSigs (SymbolSig.tvarsBelow? 0)) :
    ∀ x ∈ (A.closedPart.rawBind θ).typed, x ∈ (A.rawBind θ).closedPart.typed := by
  intro x hx
  simp only [ResultScope.rawBind, ResultScope.closedPart, List.mem_map, List.mem_filter] at hx ⊢
  obtain ⟨y, ⟨hy, hc⟩, rfl⟩ := hx
  exact ⟨⟨y, hy, rfl⟩, Ty.claimable_rawBind θ hν y.2 hc⟩

/-- (エ) の要: 閉じた主張だけの範囲の導出は、型の構造を替える代入を含む任意の代入で写せる。 -/
theorem Entails.rawBindClosed {L : LogicDefs} {A : ResultScope} {S S' : List SortSlot} {Ξ : List Pred} {p : Pred}
    (h : Entails L A.closedPart S Ξ p) (θ : SubstEnv) (hν : θ.values.AllSigs (SymbolSig.tvarsBelow? 0))
    (hσ : θ.values.SortPreserving S S') :
    Entails L (A.rawBind θ).closedPart S' (Ξ.map (predBind θ.values)) (predBind θ.values p) := by
  have h₁ := h.rawBind θ.valuesPart rfl hσ
  rw [← closedPart_rawBind_valuesPart] at h₁
  exact h₁.mono_scope (fun f hf => hf) (fun fs m hm => .inr hm) (closedPart_rawBind_sub A θ hν)

/-- 閉じた範囲との結びも、任意の代入で写せる（`Ty.ClaimInst.step` を値と範囲だけの代入で使う）。 -/
theorem Linked.compClosed {A₀ A : ResultScope} {ν : ObservationEnv} (h : A₀.Linked ν A.closedPart)
    (θ : SubstEnv) (hν : θ.values.AllSigs (SymbolSig.tvarsBelow? 0)) :
    A₀.Linked (fun i => (ν i).bind (termBind? θ.values)) (A.rawBind θ).closedPart := by
  have h₁ := h.compRaw θ.valuesPart rfl
  rw [← closedPart_rawBind_valuesPart] at h₁
  exact h₁.mono (fun f hf => hf) (fun fs m hm => .inr hm) (closedPart_rawBind_sub A θ hν)

theorem termBind_up_shift (σ : ObservationEnv) (t : Term) :
    termBind (upValues σ) (termBind (fun i => some (.var (shiftIndex 1 0 i))) t) =
      termBind (fun i => some (.var (shiftIndex 1 0 i))) (termBind σ t) := by
  rw [termBind_comp, termBind_comp]
  congr 1
  funext i
  simp only [shiftIndex, Nat.not_lt_zero, ↓reduceIte, Option.bind_some]
  rw [← map_rename_eq_bind (σ i) (fun j => j + 1)]
  rfl

theorem scope_rawBind_up_typed (A : ResultScope) (a : Ty) (cs : List Ty) (θ : SubstEnv) :
    (((A.extend a).withSelf cs).rawBind θ.up).typed =
      (((A.rawBind θ).extend (a.rawBind θ)).withSelf (cs.map (·.rawBind θ))).typed := by
  simp only [ResultScope.rawBind, ResultScope.withSelf, ResultScope.extend, ResultScope.shiftV, List.map_append,
    List.map_map, List.map_cons, SubstEnv.up_values, Function.comp_def, Ty.rawBind_up, termBind_up_shift]
  simp [upValues]

theorem scope_rawBind_up_recursion (A : ResultScope) (a : Ty) (cs : List Ty) (θ : SubstEnv) :
    (((A.extend a).withSelf cs).rawBind θ.up).recursion =
      (((A.rawBind θ).extend (a.rawBind θ)).withSelf (cs.map (·.rawBind θ))).recursion := by
  simp only [ResultScope.rawBind, ResultScope.withSelf, ResultScope.extend, ResultScope.shiftV, Option.map_map,
    Function.comp_def, SubstEnv.up_values, termBind_up_shift]

/-- `TelLe.rawBind`・`TelLe.bind` の `.param` の枝の範囲の包含: 束縛の下の範囲の像の閉じた部分は、行き先の範囲に
仮引数の像の型 `b'` と主張の列の像 `cs'` を足した範囲の閉じた部分に含まれる（仮引数の型と主張の像が `b'` か `cs'`
に構文で入るとき）。 -/
theorem ScopeLe.extend_withSelf_rawBind_up {A B : ResultScope} {θ : SubstEnv} {b b' : Ty} {cs cs' : List Ty}
    (hAB : ScopeLe (A.rawBind θ).closedPart B.closedPart)
    (hb : b.rawBind θ = b' ∨ b.rawBind θ ∈ cs') (hcs : ∀ c ∈ cs, c.rawBind θ = b' ∨ c.rawBind θ ∈ cs') :
    ScopeLe (((A.extend b).withSelf cs).rawBind θ.up).closedPart ((B.extend b').withSelf cs').closedPart := by
  have h₁ := ScopeLe.extend_withSelf_closed hAB (b.rawBind θ) (cs.map (·.rawBind θ))
  have h₂ : ScopeLe ((B.extend (b.rawBind θ)).withSelf (cs.map (·.rawBind θ))).closedPart
      ((B.extend b').withSelf cs').closedPart := by
    refine (ScopeLe.extend_withSelf hb ?_).closedPart
    intro c hc
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
    exact hcs c₀ hc₀
  have h₀ : ScopeLe (((A.extend b).withSelf cs).rawBind θ.up).closedPart
      (((A.rawBind θ).extend (b.rawBind θ)).withSelf (cs.map (·.rawBind θ))).closedPart := by
    refine ⟨fun f hf => hf, fun fs m hm => .inr ?_, fun x hx => ?_⟩
    · simpa only [ResultScope.closedPart, scope_rawBind_up_recursion] using hm
    · simpa only [ResultScope.closedPart, scope_rawBind_up_typed] using hx
  exact (h₀.trans h₁).trans h₂

/-- `introduce` の照会の写し（型の構造を替える代入を含む任意の `θ`）。 -/
theorem introduce_rawBindClosed {L : LogicDefs} {A : ResultScope} {S S' : List SortSlot} {Ξ : List Pred} {p : Pred}
    {a : Ty} {cs : List Ty} (θ : SubstEnv) (hν : θ.values.AllSigs (SymbolSig.tvarsBelow? 0))
    (he : Entails L ((A.extend a).withSelf cs).closedPart S Ξ p)
    (hσ : (upValues θ.values).SortPreserving S S') :
    Entails L (((A.rawBind θ).extend (a.rawBind θ)).withSelf (cs.map (·.rawBind θ))).closedPart S'
      (Ξ.map (predBind (upValues θ.values))) (predBind (upValues θ.values) p) := by
  have h₁ := he.rawBindClosed θ.up (by simpa only [SubstEnv.up_values] using hν.up)
    (by simpa only [SubstEnv.up_values] using hσ)
  simp only [SubstEnv.up_values] at h₁
  refine h₁.mono_scope (fun f hf => hf) (fun fs m hm => .inr ?_) (fun x hx => ?_)
  · simpa only [ResultScope.closedPart, scope_rawBind_up_recursion] using hm
  · simpa only [ResultScope.closedPart, scope_rawBind_up_typed] using hx

/-! ## 閉じた部分の範囲の照会の持ち上げ -/

/-- 範囲の改名による移しは、範囲の移動と一致する。 -/
theorem ResultScope.rawBind_renEnv_shiftIndex (A : ResultScope) (k c : Nat) :
    A.rawBind (renEnv (shiftIndex k c)) = A.shiftV k c := by
  simp only [ResultScope.rawBind, ResultScope.shiftV, Ty.shiftV_eq_renameTy, renameTy, renEnv]

/-- 閉じた部分を一つずらした範囲は、自己の変数を束縛した範囲の閉じた部分に含まれる。 -/
theorem ScopeLe.closedPart_shiftV_extend (A : ResultScope) (a : Ty) :
    ScopeLe (A.closedPart.shiftV 1 0) (A.extend a).closedPart := by
  refine ⟨fun _ hf => hf, fun _ _ hm => .inr hm, ?_⟩
  intro x hx
  simp only [ResultScope.shiftV, ResultScope.closedPart, ResultScope.extend_typed, List.mem_map,
    List.mem_filter, List.mem_cons] at hx ⊢
  obtain ⟨⟨t, c⟩, ⟨hm, hc⟩, rfl⟩ := hx
  exact ⟨.inr ⟨(t, c), hm, rfl⟩, by simpa only [Ty.claimable_shiftV] using hc⟩

/-- 自己の主張の列を足しても、閉じた部分は広がる向きにだけ変わる。 -/
theorem ScopeLe.closedPart_withSelf (A : ResultScope) (cs : List Ty) :
    ScopeLe A.closedPart (A.withSelf cs).closedPart := by
  refine ⟨fun _ hf => hf, fun _ _ hm => .inr hm, ?_⟩
  intro x hx
  simp only [ResultScope.closedPart, ResultScope.withSelf, List.mem_filter, List.mem_append] at hx ⊢
  exact ⟨.inr hx.1, hx.2⟩

/-- 先頭に一つ変数を足した文脈への持ち上げ（閉じた部分の範囲の照会。範囲は自己の変数を束縛した範囲の閉じた
部分へ移る）。`Entails.liftS` の、表と範囲を持つ版である。 -/
theorem Entails.liftS_closed {L : LogicDefs} {A : ResultScope} {S : List SortSlot} {Ξ : List Pred} {p : Pred}
    (h : Entails L A.closedPart S Ξ p) (a : Ty) (σ : SortSlot) :
    Entails L (A.extend a).closedPart (σ :: S) (Ξ.map Pred.lift) p.lift := by
  have hsh : (renEnv (shiftIndex 1 0)).values = fun i => some (.var (i + 1)) := by
    funext i; simp [renEnv, shiftIndex]
  have h₁ := h.rawBind (renEnv (shiftIndex 1 0)) rfl (by rw [hsh]; exact .succ S σ)
  rw [ResultScope.rawBind_renEnv_shiftIndex, hsh] at h₁
  exact h₁.mono_scopeLe (ScopeLe.closedPart_shiftV_extend A a)

end Benitoite.Release.Refinement

