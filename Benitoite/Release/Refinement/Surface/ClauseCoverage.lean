import Benitoite.Release.Refinement.RangeSubst

/-! 節の本体から外側へ渡す効果だけに使う被覆（設計書 01-12「Core calculus formalization with refinements」）。 -/
namespace Benitoite.Release.Refinement.Surface.ClauseCoverage

/-- 新しく束縛した番号だけは、同名のTopで覆える。 -/
def AtomCovers (n : Nat) (outer inner : Atom) : Prop :=
  outer.Covers inner ∨ ∃ l i, outer = .name l (.fixed .top) ∧ inner = .name l (.rvar i) ∧ i < n

/-- 失敗の型には従来と同じ正規形による包含を求める。 -/
def Covers (n : Nat) (outer inner : Eff) : Prop :=
  (∀ a, inner.test a = true → ∃ b, outer.test b = true ∧ AtomCovers n b a) ∧
  (∀ t, inner.memFail t → outer.memFail t)

theorem of_covers {Γ Φ n outer inner} (h : Eff.Covers Γ Φ outer inner) : Covers n outer inner :=
  ⟨fun a ha => let ⟨b, hb, hc⟩ := h.1 a ha; ⟨b, hb, Or.inl hc⟩, h.2⟩

private theorem atom_map {n a b} (h : AtomCovers n a b) (ρ : Nat → RangeIx)
    (hρ : ∀ i, i < n → ∃ r, ρ i = .fixed r) :
    (mapAtomRanges ρ a).Covers (mapAtomRanges ρ b) := by
  rcases h with h | ⟨l, i, rfl, rfl, hi⟩
  · rcases a with ⟨l, r | i⟩ | i <;> rcases b with ⟨m, s | j⟩ | j <;> simp only [Atom.Covers] at h
    · exact h
    · obtain ⟨rfl, rfl⟩ := h; exact Atom.Covers.refl _
    · cases h; exact Atom.Covers.refl _
  · obtain ⟨r, hr⟩ := hρ i hi
    simp [mapAtomRanges, mapIx, hr, Atom.Covers, RangeExpr.Covers]

/-- 節の番号を閉じた範囲へ写すと、核の通常の被覆を得る。 -/
theorem mapRanges {n outer inner Γ Φ} (h : Covers n outer inner) (ρ : Nat → RangeIx)
    (hρ : ∀ i, i < n → ∃ r, ρ i = .fixed r) :
    Eff.Covers Γ Φ (Eff.mapRanges ρ outer) (Eff.mapRanges ρ inner) := by
  classical
  rw [Eff.mapRanges, Eff.mapRanges, Eff.covers_norm_left, Eff.covers_norm_right]
  cases outer with
  | mk ea es =>
    cases inner with
    | mk fa fs =>
      constructor
      · intro a ha
        have ha : ∃ b, fa b = true ∧ mapAtomRanges ρ b = a := of_decide_eq_true ha
        obtain ⟨b, hb, rfl⟩ := ha
        obtain ⟨c, hc, hcb⟩ := h.1 b hb
        refine ⟨mapAtomRanges ρ c, ?_, atom_map hcb ρ hρ⟩
        exact decide_eq_true ⟨c, hc, rfl⟩
      · intro t ht
        obtain ⟨x, hx, hxt⟩ := ht
        change x ∈ mapRangesTys ρ fs at hx
        rw [mapRangesTys_eq_map] at hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        obtain ⟨z, hz, hzy⟩ := h.2 y ⟨y, hy, rfl⟩
        refine ⟨z.rawMapRanges ρ, ?_, ?_⟩
        · change z.rawMapRanges ρ ∈ mapRangesTys ρ es
          rw [mapRangesTys_eq_map]
          exact List.mem_map.mpr ⟨z, hz, rfl⟩
        · rw [← Ty.norm_rawMapRanges, hzy, Ty.norm_rawMapRanges]
          exact hxt

/-- 内側の全具体化と外側の具体化を合わせた列に適用できる。 -/
theorem instR {n outer inner Γ Φ} (h : Covers n outer inner) (rs : List RangeExpr)
    (hlen : n ≤ rs.length) : Eff.Covers Γ Φ (Eff.instR rs outer) (Eff.instR rs inner) := by
  apply mapRanges h (rangeAt 0 rs)
  intro i hi
  have hil : i < rs.length := Nat.lt_of_lt_of_le hi hlen
  exact ⟨rs[i], by simp [rangeAt, List.getElem?_eq_getElem hil]⟩

end Benitoite.Release.Refinement.Surface.ClauseCoverage
