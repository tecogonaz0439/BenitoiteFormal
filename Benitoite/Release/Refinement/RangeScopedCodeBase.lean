import Benitoite.Release.Refinement.RangeScopedTypes

/-! # 型付けに依存しない項の範囲写像の性質

範囲写像での観測項の不変性と、範囲の上限内で一致する写像の結果の一致を示す。
代入の型付けに依存する交換補題は上層の RangeCommute に残す。
-/
namespace Benitoite.Release.Refinement
noncomputable section

mutual
  /-- 値の観測の項は、範囲の写像で変わらない（観測の項は型の注釈と範囲を含まない）。 -/
  theorem Val.toTerm?_mapRangesN (v : Val) (ρ : Nat → RangeIx) : (v.mapRangesN ρ).toTerm? = v.toTerm? := by
    cases v
    case const k => cases k <;> rfl
    all_goals simp only [Val.mapRangesN, Val.toTerm?, Val.toTermSlots_mapRangesN]
  theorem Val.toTermSlots_mapRangesN (vs : List Val) (ρ : Nat → RangeIx) :
      Val.toTermSlots (Val.mapRangesListN ρ vs) = Val.toTermSlots vs := by
    cases vs <;> simp only [Val.mapRangesListN, Val.toTermSlots, Val.toTerm?_mapRangesN, Val.toTermSlots_mapRangesN]
end

private theorem scoped_ix_congr {nr : Nat} {ρ σ : Nat → RangeIx}
    (he : ∀ i, i < nr → ρ i = σ i) (ix : RangeIx) (h : ix.Bound nr) :
    mapIx ρ ix = mapIx σ ix := by
  cases ix with
  | fixed r => rfl
  | rvar i => exact he i h

private theorem scoped_ixs_congr {nr : Nat} {ρ σ : Nat → RangeIx}
    (he : ∀ i, i < nr → ρ i = σ i) (rs : List RangeIx) (h : ∀ ix ∈ rs, ix.Bound nr) :
    rs.map (mapIx ρ) = rs.map (mapIx σ) :=
  List.map_congr_left (fun ix hi => scoped_ix_congr he ix (h ix hi))

private theorem scoped_lift_congr {nr : Nat} {ρ σ : Nat → RangeIx}
    (he : ∀ i, i < nr → ρ i = σ i) (n : Nat) :
    ∀ i, i < nr+n → liftRanges n ρ i = liftRanges n σ i := by
  induction n with
  | zero => simpa only [Nat.add_zero, liftRanges_zero] using he
  | succ n ih =>
    intro i hi
    cases i with
    | zero => rfl
    | succ i =>
      simp only [liftRanges]
      rw [ih i (by omega)]

private theorem scoped_types_congr {nr : Nat} {ρ σ : Nat → RangeIx}
    (he : ∀ i, i < nr → ρ i = σ i) (ts : List Ty) (h : ∀ a ∈ ts, a.RangesScoped nr) :
    ts.map (Ty.mapRanges ρ) = ts.map (Ty.mapRanges σ) := by
  apply List.map_congr_left
  intro a ha
  exact congrArg Ty.norm (Ty.rawMapRanges_congr_of_rangesScoped a (h a ha) ρ σ he)

private theorem scoped_rows_congr {nr : Nat} {ρ σ : Nat → RangeIx}
    (he : ∀ i, i < nr → ρ i = σ i) (es : List Eff) (h : ∀ e ∈ es, e.RangesScoped nr) :
    es.map (Eff.mapRanges ρ) = es.map (Eff.mapRanges σ) := by
  apply List.map_congr_left
  intro e hm
  exact congrArg Eff.norm (Eff.rawMapRanges_congr_of_rangesScoped e (h e hm) ρ σ he)

private theorem scoped_type_congr {nr : Nat} {ρ σ : Nat → RangeIx}
    (he : ∀ i, i < nr → ρ i = σ i) (a : Ty) (h : a.RangesScoped nr) :
    a.mapRanges ρ = a.mapRanges σ :=
  congrArg Ty.norm (Ty.rawMapRanges_congr_of_rangesScoped a h ρ σ he)

private theorem scoped_tel_congr {nr : Nat} {ρ σ : Nat → RangeIx}
    (he : ∀ i, i < nr → ρ i = σ i) (t : Tel) (h : t.RangesScoped nr) :
    t.mapRanges ρ = t.mapRanges σ :=
  congrArg Tel.norm (Tel.rawMapRanges_congr_of_rangesScoped t h ρ σ he)

private theorem scoped_kind_congr {nr : Nat} {ρ σ : Nat → RangeIx}
    (he : ∀ i, i < nr → ρ i = σ i) (k : BuilderKind) (h : k.RangesScoped nr) :
    k.mapRangesN ρ = k.mapRangesN σ := by
  cases k <;> simp only [BuilderKind.mapRangesN]
  exact congrArg BuilderKind.list (scoped_type_congr he _ h)

mutual
  /-- 範囲の上限未満で一致する二つの写像は、同じ値を返す。 -/
  theorem Val.RangesScoped.mapRangesN_congr (v : Val) {nr : Nat} (h : v.RangesScoped nr)
      (ρ σ : Nat → RangeIx) (he : ∀ i, i < nr → ρ i = σ i) :
      v.mapRangesN ρ = v.mapRangesN σ := by
    cases v <;> (try simp only [Val.RangesScoped] at h) <;> simp only [Val.mapRangesN]
    all_goals first
      | rfl
      | rw [scoped_types_congr he _ h]
      | rw [Val.RangesScoped.mapRangesN_congr _ h ρ σ he]
      | rw [Val.rangesScopedList_mapRangesN_congr _ h ρ σ he]
      | skip
    case fnRef f ts es rs | prim f ts es rs =>
      rw [scoped_types_congr he _ h.1, scoped_rows_congr he _ h.2.1, scoped_ixs_congr he _ h.2.2]
    case lam ns ps body =>
      rw [scoped_types_congr he _ h.1, Comp.RangesScoped.mapRangesN_congr _ h.2 ρ σ he]
    case dependentLam t body =>
      rw [scoped_tel_congr he _ h.1, Comp.RangesScoped.mapRangesN_congr _ h.2 ρ σ he]
    case con c ts vs =>
      rw [scoped_types_congr he _ h.1, Val.rangesScopedList_mapRangesN_congr _ h.2 ρ σ he]
    case dict c ts vs rs =>
      rw [scoped_types_congr he _ h.1, Val.rangesScopedList_mapRangesN_congr _ h.2.1 ρ σ he,
        scoped_ixs_congr he _ h.2.2]
    case op o ts rs => rw [scoped_types_congr he _ h.1, scoped_ixs_congr he _ h.2]
    case raise a e => rw [scoped_type_congr he _ h.1, scoped_type_congr he _ h.2]
    case mapV ks vs =>
      rw [Val.rangesScopedList_mapRangesN_congr _ h.1 ρ σ he, Val.rangesScopedList_mapRangesN_congr _ h.2 ρ σ he]
  termination_by structural v
  theorem Val.rangesScopedList_mapRangesN_congr (vs : List Val) {nr : Nat}
      (h : Val.RangesScopedList nr vs) (ρ σ : Nat → RangeIx) (he : ∀ i, i < nr → ρ i = σ i) :
      Val.mapRangesListN ρ vs = Val.mapRangesListN σ vs := by
    cases vs with
    | nil => rfl
    | cons v vs =>
      simp only [Val.mapRangesListN, Val.RangesScoped.mapRangesN_congr _ h.1 ρ σ he,
        Val.rangesScopedList_mapRangesN_congr _ h.2 ρ σ he]
  termination_by structural vs
  /-- 節の範囲の束縛の下では、一致する区間も同じ個数だけ延ばす。 -/
  theorem Comp.RangesScoped.mapRangesN_congr (m : Comp) {nr : Nat} (h : m.RangesScoped nr)
      (ρ σ : Nat → RangeIx) (he : ∀ i, i < nr → ρ i = σ i) :
      m.mapRangesN ρ = m.mapRangesN σ := by
    cases m
    case checkAt k o sh bs p v ix =>
      cases bs with
      | none =>
        simp only [Comp.mapRangesN, scoped_type_congr he _ h.1, scoped_ix_congr he _ h.2.1,
          Val.RangesScoped.mapRangesN_congr p h.2.2.2.1 ρ σ he,
          Val.RangesScoped.mapRangesN_congr v h.2.2.2.2 ρ σ he]
      | some b =>
        simp only [Comp.mapRangesN, scoped_type_congr he _ h.1, scoped_ix_congr he _ h.2.1,
          Val.RangesScoped.mapRangesN_congr b h.2.2.1 ρ σ he,
          Val.RangesScoped.mapRangesN_congr p h.2.2.2.1 ρ σ he,
          Val.RangesScoped.mapRangesN_congr v h.2.2.2.2 ρ σ he]
    all_goals simp only [Comp.mapRangesN]
    case builderLet k body =>
      rw [scoped_kind_congr he _ h.1, Comp.RangesScoped.mapRangesN_congr _ h.2 ρ σ he]
    case builderOp k op r vs =>
      rw [scoped_kind_congr he _ h.1, Val.rangesScopedList_mapRangesN_congr _ h.2 ρ σ he]
    case ret v | escape v => rw [Val.RangesScoped.mapRangesN_congr _ h ρ σ he]
    case letIn m n =>
      rw [Comp.RangesScoped.mapRangesN_congr _ h.1 ρ σ he, Comp.RangesScoped.mapRangesN_congr _ h.2 ρ σ he]
    case app v vs =>
      rw [Val.RangesScoped.mapRangesN_congr _ h.1 ρ σ he, Val.rangesScopedList_mapRangesN_congr _ h.2 ρ σ he]
    case ite v m n =>
      rw [Val.RangesScoped.mapRangesN_congr _ h.1 ρ σ he, Comp.RangesScoped.mapRangesN_congr _ h.2.1 ρ σ he,
        Comp.RangesScoped.mapRangesN_congr _ h.2.2 ρ σ he]
    case «match» v arms =>
      rw [Val.RangesScoped.mapRangesN_congr _ h.1 ρ σ he, Arm.rangesScopedList_mapRangesN_congr _ h.2 ρ σ he]
    case lazyC m => rw [Comp.RangesScoped.mapRangesN_congr m h ρ σ he]
    case use v m =>
      rw [Val.RangesScoped.mapRangesN_congr _ h.1 ρ σ he, Comp.RangesScoped.mapRangesN_congr _ h.2 ρ σ he]
    case handle m cs =>
      rw [Comp.RangesScoped.mapRangesN_congr _ h.1 ρ σ he, Clause.rangesScopedList_mapRangesN_congr _ h.2 ρ σ he]
    case resume k v =>
      rw [Val.RangesScoped.mapRangesN_congr _ h.1 ρ σ he, Val.RangesScoped.mapRangesN_congr _ h.2 ρ σ he]
    case externalCall f ts vs =>
      rw [scoped_types_congr he _ h.1, Val.rangesScopedList_mapRangesN_congr _ h.2 ρ σ he]
    case meth d m ts es vs rs =>
      rw [Val.RangesScoped.mapRangesN_congr _ h.1 ρ σ he, scoped_types_congr he _ h.2.1,
        scoped_rows_congr he _ h.2.2.1, Val.rangesScopedList_mapRangesN_congr _ h.2.2.2.1 ρ σ he,
        scoped_ixs_congr he _ h.2.2.2.2]
  termination_by structural m
  theorem Arm.rangesScopedList_mapRangesN_congr (arms : List Arm) {nr : Nat}
      (h : Arm.RangesScopedList nr arms) (ρ σ : Nat → RangeIx) (he : ∀ i, i < nr → ρ i = σ i) :
      Arm.mapRangesListN ρ arms = Arm.mapRangesListN σ arms := by
    cases arms with
    | nil => rfl
    | cons arm arms =>
      cases arm with
      | mk alts guard body =>
        cases guard with
        | none =>
          simp only [Arm.mapRangesListN, Comp.RangesScoped.mapRangesN_congr _ h.2.1 ρ σ he,
            Arm.rangesScopedList_mapRangesN_congr _ h.2.2 ρ σ he]
        | some g =>
          simp only [Arm.mapRangesListN, Comp.RangesScoped.mapRangesN_congr _ h.1 ρ σ he,
            Comp.RangesScoped.mapRangesN_congr _ h.2.1 ρ σ he, Arm.rangesScopedList_mapRangesN_congr _ h.2.2 ρ σ he]
  termination_by structural arms
  theorem Clause.rangesScopedList_mapRangesN_congr (cs : List Clause) {nr : Nat}
      (h : Clause.RangesScopedList nr cs) (ρ σ : Nat → RangeIx) (he : ∀ i, i < nr → ρ i = σ i) :
      Clause.mapRangesListN ρ cs = Clause.mapRangesListN σ cs := by
    cases cs with
    | nil => rfl
    | cons cl cs =>
      cases cl with
      | mk o n k body nb =>
        simp only [Clause.mapRangesListN, Comp.RangesScoped.mapRangesN_congr _ h.1 _ _ (scoped_lift_congr he nb),
          Clause.rangesScopedList_mapRangesN_congr _ h.2 ρ σ he]
      | fail e body =>
        simp only [Clause.mapRangesListN, scoped_type_congr he _ h.1, Comp.RangesScoped.mapRangesN_congr _ h.2.1 ρ σ he,
          Clause.rangesScopedList_mapRangesN_congr _ h.2.2 ρ σ he]
  termination_by structural cs
end

end
end Benitoite.Release.Refinement
