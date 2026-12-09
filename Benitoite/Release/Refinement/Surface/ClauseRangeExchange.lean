import Benitoite.Release.Refinement.ContextNormEqBase
import Benitoite.Release.Refinement.RangeTyping
import Benitoite.Release.Refinement.RangeScopedCodeBase
import Benitoite.Release.Refinement.AnnotationNormalizeCommute

/-! # 節の内外の範囲具体化の合成 -/
namespace Benitoite.Release.Refinement
noncomputable section

private theorem ix_comp (ρ τ : Nat → RangeIx) (ix : RangeIx) :
    mapIx τ (mapIx ρ ix) = mapIx (fun i => mapIx τ (ρ i)) ix := by
  cases ix <;> rfl

private theorem atom_comp (ρ τ : Nat → RangeIx) (a : Atom) :
    mapAtomRanges τ (mapAtomRanges ρ a) = mapAtomRanges (fun i => mapIx τ (ρ i)) a := by
  cases a <;> simp [mapAtomRanges, ix_comp]

private theorem atoms_comp (ρ τ : Nat → RangeIx) (a : Atom → Bool) :
    mapRangeAtoms τ (mapRangeAtoms ρ a) = mapRangeAtoms (fun i => mapIx τ (ρ i)) a := by
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [mapRangeAtoms_spec]
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, hz, (atom_comp ρ τ z).symm⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨mapAtomRanges ρ z, ⟨z, hz, rfl⟩, atom_comp ρ τ z⟩

mutual
  theorem Ty.rawMapRanges_comp (a : Ty) (ρ τ : Nat → RangeIx) :
      (a.rawMapRanges ρ).rawMapRanges τ = a.rawMapRanges (fun i => mapIx τ (ρ i)) := by
    cases a <;> simp only [Ty.rawMapRanges, ix_comp, Ty.rawMapRanges_comp, tys_comp, Eff.rawMapRanges_comp, Tel.rawMapRanges_comp]
  private theorem tys_comp (as : List Ty) (ρ τ : Nat → RangeIx) :
      mapRangesTys τ (mapRangesTys ρ as) = mapRangesTys (fun i => mapIx τ (ρ i)) as := by
    cases as <;> simp only [mapRangesTys, Ty.rawMapRanges_comp, tys_comp]
  theorem Eff.rawMapRanges_comp (e : Eff) (ρ τ : Nat → RangeIx) :
      Eff.rawMapRanges τ (Eff.rawMapRanges ρ e) = Eff.rawMapRanges (fun i => mapIx τ (ρ i)) e := by
    cases e <;> simp only [Eff.rawMapRanges, atoms_comp, tys_comp]
  theorem Tel.rawMapRanges_comp (t : Tel) (ρ τ : Nat → RangeIx) :
      Tel.rawMapRanges τ (Tel.rawMapRanges ρ t) = Tel.rawMapRanges (fun i => mapIx τ (ρ i)) t := by
    cases t <;> simp only [Tel.rawMapRanges, Ty.rawMapRanges_comp, Eff.rawMapRanges_comp, Tel.rawMapRanges_comp]
end


theorem Ty.mapRanges_comp (a : Ty) (ρ τ : Nat → RangeIx) :
    (a.mapRanges ρ).mapRanges τ = a.mapRanges (fun i => mapIx τ (ρ i)) := by
  simp only [Ty.mapRanges, Ty.norm_rawMapRanges, Ty.rawMapRanges_comp]

theorem Eff.mapRanges_comp (e : Eff) (ρ τ : Nat → RangeIx) :
    (e.mapRanges ρ).mapRanges τ = e.mapRanges (fun i => mapIx τ (ρ i)) := by
  simp only [Eff.mapRanges, Eff.norm_rawMapRanges, Eff.rawMapRanges_comp]

theorem Tel.mapRanges_comp (t : Tel) (ρ τ : Nat → RangeIx) :
    (t.mapRanges ρ).mapRanges τ = t.mapRanges (fun i => mapIx τ (ρ i)) := by
  simp only [Tel.mapRanges, Tel.norm_rawMapRanges, Tel.rawMapRanges_comp]

private theorem lift_comp (n : Nat) (ρ τ : Nat → RangeIx) :
    (fun i => mapIx (liftRanges n τ) (liftRanges n ρ i)) =
      liftRanges n (fun i => mapIx τ (ρ i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext i
    cases i with
    | zero => rfl
    | succ i =>
      simp only [liftRanges]
      have he := congrFun ih i
      cases hx : liftRanges n ρ i with
      | fixed r => simpa only [hx, mapIx] using congrArg (mapIx (fun j => .rvar (j+1))) he
      | rvar j => simpa only [hx, mapIx, liftRanges] using congrArg (mapIx (fun j => .rvar (j+1))) he

private theorem kind_comp (k : BuilderKind) (ρ τ : Nat → RangeIx) :
    (k.mapRangesN ρ).mapRangesN τ = k.mapRangesN (fun i => mapIx τ (ρ i)) := by
  cases k <;> simp only [BuilderKind.mapRangesN, Ty.mapRanges_comp]

mutual
  theorem Val.mapRangesN_comp (v : Val) (ρ τ : Nat → RangeIx) :
      (v.mapRangesN ρ).mapRangesN τ = v.mapRangesN (fun i => mapIx τ (ρ i)) := by
    cases v <;> simp only [Val.mapRangesN, List.map_map, Function.comp_def,
      Ty.mapRanges_comp, Eff.mapRanges_comp, Tel.mapRanges_comp, ix_comp,
      Val.mapRangesN_comp, Val.mapRangesListN_comp, Comp.mapRangesN_comp]
  termination_by structural v
  theorem Val.mapRangesListN_comp (vs : List Val) (ρ τ : Nat → RangeIx) :
      Val.mapRangesListN τ (Val.mapRangesListN ρ vs) =
        Val.mapRangesListN (fun i => mapIx τ (ρ i)) vs := by
    cases vs <;> simp only [Val.mapRangesListN, Val.mapRangesN_comp, Val.mapRangesListN_comp]
  termination_by structural vs
  theorem Comp.mapRangesN_comp (m : Comp) (ρ τ : Nat → RangeIx) :
      (m.mapRangesN ρ).mapRangesN τ = m.mapRangesN (fun i => mapIx τ (ρ i)) := by
    cases m with
    | checkAt k o sh bs p v ix =>
      cases bs <;> simp only [Comp.mapRangesN, Ty.mapRanges_comp, Val.mapRangesN_comp, ix_comp]
    | _ => simp only [Comp.mapRangesN, kind_comp, Val.mapRangesN_comp,
        Val.mapRangesListN_comp, Comp.mapRangesN_comp, Arm.mapRangesListN_comp,
        Clause.mapRangesListN_comp, List.map_map, Function.comp_def,
        Ty.mapRanges_comp, Eff.mapRanges_comp, ix_comp]
  termination_by structural m
  theorem Arm.mapRangesListN_comp (arms : List Arm) (ρ τ : Nat → RangeIx) :
      Arm.mapRangesListN τ (Arm.mapRangesListN ρ arms) =
        Arm.mapRangesListN (fun i => mapIx τ (ρ i)) arms := by
    cases arms with
    | nil => rfl
    | cons a arms =>
      cases a with
      | mk alts guard body => cases guard <;> simp only [Arm.mapRangesListN,
          Comp.mapRangesN_comp, Arm.mapRangesListN_comp]
  termination_by structural arms
  theorem Clause.mapRangesListN_comp (cs : List Clause) (ρ τ : Nat → RangeIx) :
      Clause.mapRangesListN τ (Clause.mapRangesListN ρ cs) =
        Clause.mapRangesListN (fun i => mapIx τ (ρ i)) cs := by
    cases cs with
    | nil => rfl
    | cons c cs => cases c <;> simp only [Clause.mapRangesListN, Comp.mapRangesN_comp,
        Clause.mapRangesListN_comp, Ty.mapRanges_comp, lift_comp]
  termination_by structural cs
end

/-- 外を束縛数だけ飛ばして具体化した後、内側を具体化する写像の合成。 -/
theorem rangeAt_outer_inner (us rs : List RangeExpr) :
    (fun i => mapIx (rangeAt 0 us) (liftRanges us.length (rangeAt 0 rs) i)) =
      rangeAt 0 (us ++ rs) := by
  rw [liftRanges_rangeAt]
  funext i
  simp only [Nat.add_zero]
  by_cases hi : i < us.length
  · simp only [rangeAt, hi, ↓reduceIte, Nat.not_lt_zero, Nat.sub_zero,
      List.getElem?_append_left hi]
    simp only [mapIx, rangeAt, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
  · simp only [rangeAt, hi, ↓reduceIte, Nat.not_lt_zero, Nat.sub_zero,
      List.getElem?_append_right (by omega : us.length ≤ i)]
    cases h : rs[i-us.length]? with
    | some r => rfl
    | none =>
      simp only [mapIx]
      simp only [rangeAt, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero,
        List.getElem?_eq_none (by omega : us.length ≤ i)]

/-- 節の内外の具体化は、内側を先に並べた一つの具体化と等しい。 -/
theorem Comp.instR_clause_outer_inner (body : Comp) (us rs : List RangeExpr)
    (hne : us ≠ []) :
    (body.mapRangesN (liftRanges us.length (rangeAt 0 rs))).instR us =
      body.instR (us ++ rs) := by
  cases us with
  | nil => exact False.elim (hne rfl)
  | cons u us =>
    simp only [Comp.instR, Comp.substR, Comp.mapRangesN_comp]
    rw [rangeAt_outer_inner]
    rfl

/-- 空の外側具体化はコードをそのまま保ち、内側だけを具体化する。 -/
theorem Comp.instR_clause_outer_nil (body : Comp) (us : List RangeExpr) :
    body.instR us = body.instR (us ++ []) := by rw [List.append_nil]

private theorem shifted_rangeAt {us rs : List RangeExpr} {i : Nat} (hi : i < rs.length) :
    mapIx (rangeAt 0 (us ++ rs)) (.rvar (shiftIndex us.length 0 i)) = rangeAt 0 rs i := by
  simp only [mapIx, shiftIndex, Nat.not_lt_zero, ↓reduceIte, rangeAt,
    Nat.sub_zero, List.getElem?_append_right (by omega : us.length ≤ i + us.length)]
  have he : i + us.length - us.length = i := by omega
  simp only [he, List.getElem?_eq_getElem hi]

/-- 束縛数だけ移した外側の型は、内側の具体値に依存しない。空の外側では正規形を返す。 -/
theorem rangeTy_shiftR_outer (a : Ty) (us rs : List RangeExpr) (hu : us ≠ [])
    (ha : a.RangesScoped rs.length) :
    rangeTy (us ++ rs) (a.shiftR us.length 0) = (rangeTy rs a).norm := by
  have hcongr := Ty.rawMapRanges_congr_of_rangesScoped a ha
    (fun i => mapIx (rangeAt 0 (us ++ rs)) (.rvar (shiftIndex us.length 0 i)))
    (rangeAt 0 rs) (fun i hi => shifted_rangeAt hi)
  cases us with
  | nil => exact False.elim (hu rfl)
  | cons u us =>
    simp only [rangeTy, List.cons_append, Ty.instR, Ty.substRAt, Ty.shiftR, Ty.mapRanges_comp]
    change (a.rawMapRanges _).norm = (rangeTy rs a).norm
    simp only [List.cons_append] at hcongr
    rw [hcongr]
    cases rs with
    | nil => simp only [rangeTy, rangeAt_nil, Ty.rawMapRanges_id]
    | cons r rs => exact (Ty.norm_idem _).symm

/-- 外側の効果の変数も、内側の束縛数を飛ばして同じ具体化を読む。 -/
theorem rangeEff_shiftR_outer (e : Eff) (us rs : List RangeExpr) (hu : us ≠ [])
    (he : e.RangesScoped rs.length) :
    rangeEff (us ++ rs) (e.shiftR us.length 0) = (rangeEff rs e).norm := by
  have hcongr := Eff.rawMapRanges_congr_of_rangesScoped e he
    (fun i => mapIx (rangeAt 0 (us ++ rs)) (.rvar (shiftIndex us.length 0 i)))
    (rangeAt 0 rs) (fun i hi => shifted_rangeAt hi)
  cases us with
  | nil => exact False.elim (hu rfl)
  | cons u us =>
    simp only [rangeEff, List.cons_append, Eff.instR, Eff.substRAt, Eff.shiftR, Eff.mapRanges_comp]
    change (e.rawMapRanges _).norm = (rangeEff rs e).norm
    simp only [List.cons_append] at hcongr
    rw [hcongr]
    cases rs with
    | nil => simp only [rangeEff, rangeAt_nil, Eff.rawMapRanges_id]
    | cons r rs => exact (Eff.norm_idem _).symm

/-- 持ち上げた外側文脈は、内外を具体化した後で元の外側文脈と同じ正規形になる。 -/
theorem rangeCtx_shiftR_outer (Γ : Ctx) (us rs : List RangeExpr) (hu : us ≠ [])
    (hΓ : ∀ a ∈ Γ, ∀ t, a = some t → t.RangesScoped rs.length) :
    (rangeCtx (us ++ rs) (Γ.mapRanges (fun i => .rvar (shiftIndex us.length 0 i)))).NormEq
      (rangeCtx rs Γ) := by
  have he : ∀ a ∈ Γ, Option.map (fun t => (rangeTy (us ++ rs) (t.shiftR us.length 0)).norm) a =
      Option.map (fun t => (rangeTy rs t).norm) a := by
    intro a ha
    cases a with
    | none => rfl
    | some t => simp only [Option.map_some, rangeTy_shiftR_outer t us rs hu (hΓ _ ha t rfl), Ty.norm_idem]
  unfold Ctx.NormEq
  cases us with
  | nil => exact False.elim (hu rfl)
  | cons u us =>
    cases rs <;> simp only [rangeCtx, Ctx.mapRanges, List.cons_append,
      List.map_map, Option.map_map, Function.comp_def]
    all_goals apply List.map_congr_left; intro a ha
    all_goals simpa only [rangeTy, List.cons_append, Ty.instR, Ty.substRAt, Ty.shiftR,
      Option.map_map, Function.comp_def] using he a ha

private theorem rangeAt_append_inner {us rs : List RangeExpr} {i : Nat} (hi : i < us.length) :
    rangeAt 0 (us ++ rs) i = rangeAt 0 us i := by
  simp only [rangeAt, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, List.getElem?_append_left hi]

/-- 操作が束縛した型の範囲は、後ろに並べた外側の具体化に依存しない。 -/
theorem rangeTy_append_inner (a : Ty) (us rs : List RangeExpr) (hu : us ≠ [])
    (ha : a.RangesScoped us.length) :
    rangeTy (us ++ rs) a = rangeTy us a := by
  have he := Ty.rawMapRanges_congr_of_rangesScoped a ha (rangeAt 0 (us ++ rs)) (rangeAt 0 us)
    (fun i hi => rangeAt_append_inner hi)
  cases us with
  | nil => exact False.elim (hu rfl)
  | cons u us =>
    simp only [rangeTy, List.cons_append, Ty.instR, Ty.substRAt, Ty.mapRanges]
    exact congrArg Ty.norm he

/-- 操作が束縛した効果の範囲も、外側の具体化を読まない。 -/
theorem rangeEff_append_inner (e : Eff) (us rs : List RangeExpr) (hu : us ≠ [])
    (he : e.RangesScoped us.length) :
    rangeEff (us ++ rs) e = rangeEff us e := by
  have heq := Eff.rawMapRanges_congr_of_rangesScoped e he (rangeAt 0 (us ++ rs)) (rangeAt 0 us)
    (fun i hi => rangeAt_append_inner hi)
  cases us with
  | nil => exact False.elim (hu rfl)
  | cons u us =>
    simp only [rangeEff, List.cons_append, Eff.instR, Eff.substRAt, Eff.mapRanges]
    exact congrArg Eff.norm heq

end
end Benitoite.Release.Refinement
