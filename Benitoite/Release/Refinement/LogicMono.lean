import Benitoite.Release.Refinement.Logic

/-!
# 定義の表を広げる導出の移し

証明書の検査は、定義の表 `L` を、葉の行の検査 `ReflectLeaf.check` が関数の行を引く所でだけ読む（引けなければ断る）。
そのため、引ける行を変えずに表を広げても、通る証明書は通る（`Certificate.check_mono_logic`）。導出 `Entails` の表も
同じ条件で広げられる（`Entails.mono_logic`）。空の表と空の範囲の導出は、どの表と範囲の導出でもある（`Entails.ofEmpty`）。
-/
namespace Benitoite.Release.Refinement

/-- 葉の検査は、定義の表を、引ける行を変えずに広げても通る。 -/
theorem PreparedLeaf.checkRaw_mono_logic {L L' : LogicDefs}
    (hL : ∀ f d, L.lookup f = some d → L'.lookup f = some d) {A : ResultScope} {S : List SortSlot}
    {Φ : List Pred} {l : PreparedLeaf} (h : l.checkRaw L A S Φ = true) : l.checkRaw L' A S Φ = true := by
  unfold PreparedLeaf.checkRaw at h ⊢
  cases hk : l.lemma <;> simp only [hk] at h ⊢ <;> first | exact h | exact ReflectLeaf.check_mono_logic hL h

namespace CertificateKernel

private theorem consume_mono {f g : List NNF → List NNF → Bool}
    (hfg : ∀ todo facts, f todo facts = true → g todo facts = true) :
    ∀ todo facts, consume f todo facts = true → consume g todo facts = true := by
  intro todo facts h
  cases todo with
  | nil => simp [consume] at h
  | cons x rest => cases x <;> simp only [consume] at h ⊢ <;> first | exact hfg _ _ h | exact h

private theorem cases_mono {f₁ g₁ f₂ g₂ : List NNF → List NNF → Bool}
    (hf : ∀ todo facts, f₁ todo facts = true → f₂ todo facts = true)
    (hg : ∀ todo facts, g₁ todo facts = true → g₂ todo facts = true) :
    ∀ todo facts, cases f₁ g₁ todo facts = true → cases f₂ g₂ todo facts = true := by
  intro todo facts h
  cases todo with
  | nil => simp [cases] at h
  | cons x rest =>
    cases x <;> simp only [cases, Bool.and_eq_true] at h ⊢ <;> first | exact ⟨hf _ _ h.1, hg _ _ h.2⟩ | exact h

private theorem split_mono {f₁ g₁ f₂ g₂ : List NNF → List NNF → Bool}
    (hf : ∀ todo facts, f₁ todo facts = true → f₂ todo facts = true)
    (hg : ∀ todo facts, g₁ todo facts = true → g₂ todo facts = true) (keys : KeyTable) (key : Nat) (cut : Int) :
    ∀ todo facts, split keys todo facts key cut f₁ g₁ = true → split keys todo facts key cut f₂ g₂ = true := by
  intro todo facts h
  unfold split at h ⊢
  cases hk : keys[key]? <;> simp only [hk, Bool.and_eq_true] at h ⊢
  · exact h
  · exact ⟨hf _ _ h.1, hg _ _ h.2⟩

private theorem discardTodo_mono {f g : List NNF → List NNF → Bool}
    (hfg : ∀ todo facts, f todo facts = true → g todo facts = true) :
    ∀ todo facts, discardTodo f todo facts = true → discardTodo g todo facts = true := by
  intro todo facts h
  cases todo with
  | nil => simp [discardTodo] at h
  | cons x rest => exact hfg _ _ h

private theorem discardFact_mono {f g : List NNF → List NNF → Bool}
    (hfg : ∀ todo facts, f todo facts = true → g todo facts = true) (i : Nat) :
    ∀ todo facts, discardFact f todo facts i = true → discardFact g todo facts i = true := by
  intro todo facts h
  unfold discardFact at h ⊢
  split at h
  · rename_i hi; simp only [hi, ↓reduceIte]; exact hfg _ _ h
  · cases h

/-- 反証の検査は、定義の表を、引ける行を変えずに広げても通る。 -/
theorem refute_mono_logic {L L' : LogicDefs} (hL : ∀ f d, L.lookup f = some d → L'.lookup f = some d)
    {A : ResultScope} {S : List SortSlot} {keys : KeyTable} (r : Refutation) :
    ∀ todo facts, refute L A S keys todo facts r = true → refute L' A S keys todo facts r = true := by
  induction r with
  | consume c ih => exact consume_mono ih
  | cases l r ihl ihr => exact cases_mono ihl ihr
  | derive step c ih =>
    intro todo facts h
    simp only [refute, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ih _ _ h.2⟩
  | split key cut l r ihl ihr => exact split_mono ihl ihr keys key cut
  | closeLinear i => intro todo facts h; exact h
  | closeAtom p n => intro todo facts h; exact h
  | discardTodo c ih => exact discardTodo_mono ih
  | discardFact i c ih => exact discardFact_mono ih i
  | builtin l c ih =>
    intro todo facts h
    simp only [refute, Bool.and_eq_true] at h ⊢
    refine ⟨PreparedLeaf.checkRaw_mono_logic hL h.1, ?_⟩
    revert h
    cases normalize keys l.predicate false with
    | none => intro h; exact h.2
    | some q => intro h; exact ih _ _ h.2

end CertificateKernel

/-- 証明書の検査は、定義の表を、引ける行を変えずに広げても通る。 -/
theorem Certificate.check_mono_logic {L L' : LogicDefs} (hL : ∀ f d, L.lookup f = some d → L'.lookup f = some d)
    {A : ResultScope} {S : List SortSlot} (c : Certificate) :
    ∀ Φ goal, c.check L A S Φ goal = true → c.check L' A S Φ goal = true := by
  induction c with
  | use i => intro Φ goal h; exact h
  | leaf l =>
    intro Φ goal h
    simp only [Certificate.check, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, PreparedLeaf.checkRaw_mono_logic hL h.2⟩
  | substitute p t u eq c mode ih =>
    intro Φ goal h
    simp only [Certificate.check, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ih _ _ h.2⟩
  | consume c ih =>
    intro Φ goal h
    cases Φ with
    | nil => simp [Certificate.check] at h
    | cons p rest => cases p <;> simp only [Certificate.check] at h ⊢ <;> first | exact ih _ _ h | exact h
  | cases l r ihl ihr =>
    intro Φ goal h
    cases Φ with
    | nil => simp [Certificate.check] at h
    | cons p rest =>
      cases p <;> simp only [Certificate.check, Bool.and_eq_true] at h ⊢ <;>
        first | exact ⟨ihl _ _ h.1, ihr _ _ h.2⟩ | exact h
  | discard c ih =>
    intro Φ goal h
    cases Φ with
    | nil => simp [Certificate.check] at h
    | cons p rest => exact ih _ _ h
  | refute r =>
    intro Φ goal h
    unfold Certificate.check at h ⊢
    dsimp only at h ⊢
    revert h
    split
    · intro h; exact CertificateKernel.refute_mono_logic hL r _ _ h
    · intro h; exact h
  | _ =>
    first
    | rename_i p q l r ihl ihr
      intro Φ goal h
      simp only [Certificate.check, Bool.and_eq_true] at h ⊢
      exact ⟨⟨h.1.1, ihl _ _ h.1.2⟩, ihr _ _ h.2⟩
    | rename_i allow premises conclusion proof ih
      intro Φ goal h
      simp only [Certificate.check, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
      exact ⟨h.1, h.2.elim (fun h => .inl (ih _ _ h)) (fun h => .inr (ih _ _ h))⟩

/-- 含意の検査は、定義の表を、引ける行を変えずに広げても通る。 -/
theorem CertificateKernel.check_mono_logic {L L' : LogicDefs}
    (hL : ∀ f d, L.lookup f = some d → L'.lookup f = some d) {A : ResultScope} {S : List SortSlot}
    {p q : Pred} {c : Certificate} (h : CertificateKernel.check L A S p q c = true) :
    CertificateKernel.check L' A S p q c = true :=
  Certificate.check_mono_logic hL c _ _ h

/-- 導出の定義の表を、引ける行を変えずに広げる。 -/
theorem Entails.mono_logic {L L' : LogicDefs} {A : ResultScope} {S : List SortSlot} {Ξ : List Pred} {p : Pred}
    (h : Entails L A S Ξ p) (hL : ∀ f d, L.lookup f = some d → L'.lookup f = some d) : Entails L' A S Ξ p := by
  induction h with
  | hyp h => exact .hyp h
  | truth => exact .truth
  | false_elim _ ih => exact .false_elim ih
  | and_intro _ _ ih₁ ih₂ => exact .and_intro ih₁ ih₂
  | and_left _ ih => exact .and_left ih
  | and_right _ ih => exact .and_right ih
  | or_left _ ih => exact .or_left ih
  | or_right _ ih => exact .or_right ih
  | or_elim _ _ _ ih₀ ih₁ ih₂ => exact .or_elim ih₀ ih₁ ih₂
  | not_intro _ ih => exact .not_intro ih
  | not_elim _ _ ih₁ ih₂ => exact .not_elim ih₁ ih₂
  | not_not_elim _ ih => exact .not_not_elim ih
  | eq_refl => exact .eq_refl
  | le_refl => exact .le_refl
  | integer_eq h => exact .integer_eq h
  | integer_le h => exact .integer_le h
  | integer_lt h => exact .integer_lt h
  | closed hw hs he => exact .closed hw hs he
  | measured ha hb oa ob => exact .measured ha hb oa ob
  | fieldAtom atom _ _ ih₁ ih₂ => exact .fieldAtom atom ih₁ ih₂
  | checkedAt ν hs hl hc _ ih => exact .checkedAt ν hs hl (CertificateKernel.check_mono_logic hL hc) ih

/-- 空の表と空の範囲の導出は、どの表と範囲の導出でもある。 -/
theorem Entails.ofEmpty {L : LogicDefs} {A : ResultScope} {S : List SortSlot} {Ξ : List Pred} {p : Pred}
    (h : Entails [] .empty S Ξ p) : Entails L A S Ξ p :=
  (h.mono_logic (fun _ _ hd => by simp at hd)).mono_scope (by simp [ResultScope.empty])
    (by simp [ResultScope.empty]) (by simp [ResultScope.empty])

end Benitoite.Release.Refinement
