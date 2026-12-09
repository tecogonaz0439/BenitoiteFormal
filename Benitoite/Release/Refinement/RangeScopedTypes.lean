import Benitoite.Release.Refinement.SourceScope
import Benitoite.Release.Refinement.RangeCode

/-! # 範囲の上限内で一致する型の写像

深さ 0 の閉じた型だけでなく、節の範囲束縛の下でも写像を比較する。
行の原子の範囲の添字も RangesScoped で検査する。
-/
namespace Benitoite.Release.Refinement
noncomputable section

private theorem scoped_mapIx_congr {nr : Nat} (ix : RangeIx) (h : ix.Bound nr)
    (ρ σ : Nat → RangeIx) (he : ∀ i, i < nr → ρ i = σ i) : mapIx ρ ix = mapIx σ ix := by
  cases ix with
  | fixed r => rfl
  | rvar i => exact he i h

private theorem scoped_atoms_congr {nr : Nat} (atoms : Atom → Bool)
    (h : ∀ n ix, atoms (.name n ix) = true → ix.Bound nr)
    (ρ σ : Nat → RangeIx) (he : ∀ i, i < nr → ρ i = σ i) :
    mapRangeAtoms ρ atoms = mapRangeAtoms σ atoms := by
  have hm : ∀ x, atoms x = true → mapAtomRanges ρ x = mapAtomRanges σ x := by
    intro x hx
    cases x with
    | rho i => rfl
    | name n ix => exact congrArg (Atom.name n) (scoped_mapIx_congr ix (h n ix hx) ρ σ he)
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [mapRangeAtoms_spec]
  constructor
  · rintro ⟨y, hy, heq⟩
    exact ⟨y, hy, (hm y hy).symm.trans heq⟩
  · rintro ⟨y, hy, heq⟩
    exact ⟨y, hy, (hm y hy).trans heq⟩

mutual
  /-- 上限未満で一致する写像は、型の生の写像で同じ結果を返す。 -/
  theorem Ty.rawMapRanges_congr_of_rangesScoped (a : Ty) {nr : Nat} (h : a.RangesScoped nr)
      (ρ σ : Nat → RangeIx) (he : ∀ i, i < nr → ρ i = σ i) :
      a.rawMapRanges ρ = a.rawMapRanges σ := by
    cases a <;> simp only [Ty.RangesScoped] at h <;> simp only [Ty.rawMapRanges]
    all_goals first
      | rfl
      | rw [scoped_mapIx_congr _ h ρ σ he]
      | rw [Ty.rawMapRanges_congr_of_rangesScoped _ h ρ σ he]
      | rw [mapRangesTys_congr_of_rangesScoped _ h ρ σ he]
      | skip
    case fn ns ps r e =>
      rw [mapRangesTys_congr_of_rangesScoped _ h.1 ρ σ he,
        Ty.rawMapRanges_congr_of_rangesScoped _ h.2.1 ρ σ he,
        Eff.rawMapRanges_congr_of_rangesScoped _ h.2.2 ρ σ he]
    case cont a b e =>
      rw [Ty.rawMapRanges_congr_of_rangesScoped _ h.1 ρ σ he,
        Ty.rawMapRanges_congr_of_rangesScoped _ h.2.1 ρ σ he,
        Eff.rawMapRanges_congr_of_rangesScoped _ h.2.2 ρ σ he]
    case map a b =>
      rw [Ty.rawMapRanges_congr_of_rangesScoped _ h.1 ρ σ he,
        Ty.rawMapRanges_congr_of_rangesScoped _ h.2 ρ σ he]
    case dependentFn t => rw [Tel.rawMapRanges_congr_of_rangesScoped _ h ρ σ he]
  theorem mapRangesTys_congr_of_rangesScoped (ts : List Ty) {nr : Nat} (h : rangesScopedTypes nr ts)
      (ρ σ : Nat → RangeIx) (he : ∀ i, i < nr → ρ i = σ i) :
      mapRangesTys ρ ts = mapRangesTys σ ts := by
    cases ts with
    | nil => rfl
    | cons a ts =>
      simp only [mapRangesTys, Ty.rawMapRanges_congr_of_rangesScoped _ h.1 ρ σ he,
        mapRangesTys_congr_of_rangesScoped _ h.2 ρ σ he]
  theorem Eff.rawMapRanges_congr_of_rangesScoped (e : Eff) {nr : Nat} (h : e.RangesScoped nr)
      (ρ σ : Nat → RangeIx) (he : ∀ i, i < nr → ρ i = σ i) :
      e.rawMapRanges ρ = e.rawMapRanges σ := by
    cases e with
    | mk atoms fs =>
      simp only [Eff.rawMapRanges, scoped_atoms_congr atoms h.1 ρ σ he,
        mapRangesTys_congr_of_rangesScoped _ h.2 ρ σ he]
  theorem Tel.rawMapRanges_congr_of_rangesScoped (t : Tel) {nr : Nat} (h : t.RangesScoped nr)
      (ρ σ : Nat → RangeIx) (he : ∀ i, i < nr → ρ i = σ i) :
      t.rawMapRanges ρ = t.rawMapRanges σ := by
    cases t with
    | done a e =>
      simp only [Tel.rawMapRanges, Ty.rawMapRanges_congr_of_rangesScoped _ h.1 ρ σ he,
        Eff.rawMapRanges_congr_of_rangesScoped _ h.2 ρ σ he]
    | param n a t =>
      simp only [Tel.rawMapRanges, Ty.rawMapRanges_congr_of_rangesScoped _ h.1 ρ σ he,
        Tel.rawMapRanges_congr_of_rangesScoped _ h.2 ρ σ he]
end

/-- 深さ 0 で閉じた型に対する恒等性。既存のパターン用の言明を保つ系である。 -/
theorem Ty.rawMapRanges_eq_self_of_rangesScoped (a : Ty) (h : a.RangesScoped 0) (ρ : Nat → RangeIx) :
    a.rawMapRanges ρ = a := by
  have he := Ty.rawMapRanges_congr_of_rangesScoped a h ρ RangeIx.rvar (by intro i hi; omega)
  simpa only [Ty.rawMapRanges_id] using he

end
end Benitoite.Release.Refinement
