import Benitoite.Release.Refinement.RangeScopeRename

/-! # 値代入による範囲閉性の保存

代入像は範囲について閉じた値とする。節下では型変数の移動と範囲深さの増加を
別々に扱い、局所参照の像には範囲についての条件を課さない。
-/
namespace Benitoite.Release.Refinement
noncomputable section

private theorem ix_weaken {nr nr' : Nat} {ix : RangeIx}
    (h : ix.Bound nr) (hle : nr ≤ nr') : ix.Bound nr' := by
  cases ix with
  | fixed r => trivial
  | rvar i => exact Nat.lt_of_lt_of_le h hle

mutual
  private theorem ty_weaken {nr nr' : Nat} (a : Ty)
      (h : a.RangesScoped nr) (hle : nr ≤ nr') : a.RangesScoped nr' := by
    cases a <;> simp only [Ty.RangesScoped] at h ⊢
    all_goals first
      | trivial
      | exact ix_weaken h hle
      | exact ty_weaken _ h hle
      | exact tys_weaken _ h hle
      | exact tel_weaken _ h hle
      | skip
    case fn ns ps r e => exact ⟨tys_weaken ps h.1 hle,
      ty_weaken r h.2.1 hle, eff_weaken e h.2.2 hle⟩
    case cont a b e => exact ⟨ty_weaken a h.1 hle,
      ty_weaken b h.2.1 hle, eff_weaken e h.2.2 hle⟩
    case map a b => exact ⟨ty_weaken a h.1 hle, ty_weaken b h.2 hle⟩
  private theorem tys_weaken {nr nr' : Nat} (as : List Ty)
      (h : rangesScopedTypes nr as) (hle : nr ≤ nr') : rangesScopedTypes nr' as := by
    cases as with
    | nil => trivial
    | cons a as => exact ⟨ty_weaken a h.1 hle, tys_weaken as h.2 hle⟩
  private theorem eff_weaken {nr nr' : Nat} (e : Eff)
      (h : e.RangesScoped nr) (hle : nr ≤ nr') : e.RangesScoped nr' := by
    cases e with
    | mk atoms fs => exact ⟨fun n ix hi => ix_weaken (h.1 n ix hi) hle,
        tys_weaken fs h.2 hle⟩
  private theorem tel_weaken {nr nr' : Nat} (t : Tel)
      (h : t.RangesScoped nr) (hle : nr ≤ nr') : t.RangesScoped nr' := by
    cases t with
    | done a e => exact ⟨ty_weaken a h.1 hle, eff_weaken e h.2 hle⟩
    | param n a t => exact ⟨ty_weaken a h.1 hle, tel_weaken t h.2 hle⟩
end

private theorem types_weaken {nr nr' : Nat} {as : List Ty}
    (h : ∀ a ∈ as, a.RangesScoped nr) (hle : nr ≤ nr') :
    ∀ a ∈ as, a.RangesScoped nr' := fun a ha => ty_weaken a (h a ha) hle

private theorem rows_weaken {nr nr' : Nat} {es : List Eff}
    (h : ∀ e ∈ es, e.RangesScoped nr) (hle : nr ≤ nr') :
    ∀ e ∈ es, e.RangesScoped nr' := fun e he => eff_weaken e (h e he) hle

private theorem ixs_weaken {nr nr' : Nat} {rs : List RangeIx}
    (h : ∀ ix ∈ rs, ix.Bound nr) (hle : nr ≤ nr') :
    ∀ ix ∈ rs, ix.Bound nr' := fun ix hi => ix_weaken (h ix hi) hle

private theorem kind_weaken {nr nr' : Nat} (k : BuilderKind)
    (h : k.RangesScoped nr) (hle : nr ≤ nr') : k.RangesScoped nr' := by
  cases k with
  | string => trivial
  | bytes => trivial
  | list a => exact ty_weaken a h hle

mutual
  /-- 範囲の許容深さを増やすと、値の閉性は保たれる。 -/
  theorem Val.RangesScoped.weaken {nr nr' : Nat} (v : Val) (h : v.RangesScoped nr)
      (hle : nr ≤ nr') : v.RangesScoped nr' := by
    cases v <;> try simp only [Val.RangesScoped] at h ⊢
    all_goals first | exact h | trivial | skip
    case fnRef f ts es rs => exact ⟨types_weaken h.1 hle, rows_weaken h.2.1 hle, ixs_weaken h.2.2 hle⟩
    case prim b ts es rs => exact ⟨types_weaken h.1 hle, rows_weaken h.2.1 hle, ixs_weaken h.2.2 hle⟩
    case lam ns ps m => exact ⟨types_weaken h.1 hle, Comp.RangesScoped.weaken m h.2 hle⟩
    case dependentLam t m => exact ⟨tel_weaken t h.1 hle, Comp.RangesScoped.weaken m h.2 hle⟩
    case con c ts vs => exact ⟨types_weaken h.1 hle, Val.RangesScoped.weakenList vs h.2 hle⟩
    case list vs => exact Val.RangesScoped.weakenList vs h hle
    case op o ts rs => exact ⟨types_weaken h.1 hle, ixs_weaken h.2 hle⟩
    case raise a e => exact ⟨ty_weaken a h.1 hle, ty_weaken e h.2 hle⟩
    case mapV ks vs => exact ⟨Val.RangesScoped.weakenList ks h.1 hle, Val.RangesScoped.weakenList vs h.2 hle⟩
    case setV vs => exact Val.RangesScoped.weakenList vs h hle
    case dict i ts vs rs => exact ⟨types_weaken h.1 hle, Val.RangesScoped.weakenList vs h.2.1 hle, ixs_weaken h.2.2 hle⟩
    case super v s => exact Val.RangesScoped.weaken v h hle
    case externalRef f ts => exact types_weaken h hle
    case externalHandle f ts => exact types_weaken h hle
    case checkedAt r snapshot target request =>
      cases request <;> exact h
  termination_by structural v

  theorem Val.RangesScoped.weakenList {nr nr' : Nat} (vs : List Val)
      (h : Val.RangesScopedList nr vs) (hle : nr ≤ nr') : Val.RangesScopedList nr' vs := by
    cases vs with
    | nil => trivial
    | cons v vs => exact ⟨Val.RangesScoped.weaken v h.1 hle, Val.RangesScoped.weakenList vs h.2 hle⟩
  termination_by structural vs

  /-- 節下の束縛を含めて計算の範囲深さを弱化する。 -/
  theorem Comp.RangesScoped.weaken {nr nr' : Nat} (m : Comp) (h : m.RangesScoped nr)
      (hle : nr ≤ nr') : m.RangesScoped nr' := by
    cases m
    case checkAt k o sh bs p v ix =>
      cases bs with
      | none =>
        simp only [Comp.RangesScoped] at h ⊢
        exact ⟨ty_weaken _ h.1 hle, ix_weaken h.2.1 hle, trivial,
          Val.RangesScoped.weaken p h.2.2.2.1 hle, Val.RangesScoped.weaken v h.2.2.2.2 hle⟩
      | some b =>
        simp only [Comp.RangesScoped] at h ⊢
        exact ⟨ty_weaken _ h.1 hle, ix_weaken h.2.1 hle,
          Val.RangesScoped.weaken b h.2.2.1 hle,
          Val.RangesScoped.weaken p h.2.2.2.1 hle, Val.RangesScoped.weaken v h.2.2.2.2 hle⟩
    all_goals simp only [Comp.RangesScoped] at h ⊢
    case builderLet k m => exact ⟨kind_weaken k h.1 hle, Comp.RangesScoped.weaken m h.2 hle⟩
    case builderOp k op r vs => exact ⟨kind_weaken k h.1 hle, Val.RangesScoped.weakenList vs h.2 hle⟩
    case ret v => exact Val.RangesScoped.weaken v h hle
    case letIn m n => exact ⟨Comp.RangesScoped.weaken m h.1 hle, Comp.RangesScoped.weaken n h.2 hle⟩
    case app v vs => exact ⟨Val.RangesScoped.weaken v h.1 hle, Val.RangesScoped.weakenList vs h.2 hle⟩
    case ite v m n => exact ⟨Val.RangesScoped.weaken v h.1 hle,
      Comp.RangesScoped.weaken m h.2.1 hle, Comp.RangesScoped.weaken n h.2.2 hle⟩
    case «match» v arms => exact ⟨Val.RangesScoped.weaken v h.1 hle, Arm.RangesScoped.weakenList arms h.2 hle⟩
    case lazyC m => exact Comp.RangesScoped.weaken m h hle
    case escape v => exact Val.RangesScoped.weaken v h hle
    case use v m => exact ⟨Val.RangesScoped.weaken v h.1 hle, Comp.RangesScoped.weaken m h.2 hle⟩
    case handle m cs => exact ⟨Comp.RangesScoped.weaken m h.1 hle, Clause.RangesScoped.weakenList cs h.2 hle⟩
    case resume k v => exact ⟨Val.RangesScoped.weaken k h.1 hle, Val.RangesScoped.weaken v h.2 hle⟩
    case externalCall f ts vs => exact ⟨types_weaken h.1 hle, Val.RangesScoped.weakenList vs h.2 hle⟩
    case meth d m ts es vs rs => exact ⟨Val.RangesScoped.weaken d h.1 hle, types_weaken h.2.1 hle,
      rows_weaken h.2.2.1 hle, Val.RangesScoped.weakenList vs h.2.2.2.1 hle, ixs_weaken h.2.2.2.2 hle⟩
  termination_by structural m

  theorem Arm.RangesScoped.weakenList {nr nr' : Nat} (arms : List Arm)
      (h : Arm.RangesScopedList nr arms) (hle : nr ≤ nr') : Arm.RangesScopedList nr' arms := by
    cases arms with
    | nil => trivial
    | cons arm arms =>
      cases arm with
      | mk alts guard body =>
        cases guard with
        | none => exact ⟨trivial, Comp.RangesScoped.weaken body h.2.1 hle,
            Arm.RangesScoped.weakenList arms h.2.2 hle⟩
        | some g => exact ⟨Comp.RangesScoped.weaken g h.1 hle,
            Comp.RangesScoped.weaken body h.2.1 hle, Arm.RangesScoped.weakenList arms h.2.2 hle⟩
  termination_by structural arms

  theorem Clause.RangesScoped.weakenList {nr nr' : Nat} (cs : List Clause)
      (h : Clause.RangesScopedList nr cs) (hle : nr ≤ nr') : Clause.RangesScopedList nr' cs := by
    cases cs with
    | nil => trivial
    | cons cl cs =>
      cases cl with
      | mk o n k body nb => exact ⟨Comp.RangesScoped.weaken body h.1 (Nat.add_le_add_right hle nb),
          Clause.RangesScoped.weakenList cs h.2 hle⟩
      | fail e body => exact ⟨ty_weaken e h.1 hle, Comp.RangesScoped.weaken body h.2.1 hle,
          Clause.RangesScoped.weakenList cs h.2.2 hle⟩
  termination_by structural cs
end

private theorem forall_map_scope {α β : Type} (f : α → β) (as : List α) (p : β → Prop) :
    (∀ b ∈ as.map f, p b) ↔ ∀ a ∈ as, p (f a) := by
  constructor
  · intro h a ha
    exact h (f a) (List.mem_map.mpr ⟨a, ha, rfl⟩)
  · intro h b hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    exact h a ha

private theorem shiftKindE_scope_iff (nr : Nat) (b : BuilderKind) (k c : Nat) :
    (shiftKindE k c b).RangesScoped nr ↔ b.RangesScoped nr := by
  cases b <;> simp only [shiftKindE, BuilderKind.RangesScoped, shiftTypes_rangesScoped_iff]

mutual
  /-- 型変数だけの移動は範囲の添字を変更しない。 -/
  theorem Val.shiftEAt_rangesScoped_iff (nr : Nat) (v : Val) (k c : Nat) :
      (v.shiftEAt k c).RangesScoped nr ↔ v.RangesScoped nr := by
    cases v <;> simp only [Val.shiftEAt, Val.RangesScoped, forall_map_scope,
      shiftTypes_rangesScoped_iff, shiftRowsTypes_rangesScoped_iff, shiftTelTypes_rangesScoped_iff,
      Val.shiftEListAt_rangesScoped_iff, Comp.shiftEAt_rangesScoped_iff,
      Val.shiftEAt_rangesScoped_iff]
  termination_by structural v

  theorem Val.shiftEListAt_rangesScoped_iff (nr : Nat) (vs : List Val) (k c : Nat) :
      Val.RangesScopedList nr (Val.shiftEListAt k c vs) ↔ Val.RangesScopedList nr vs := by
    cases vs <;> simp only [Val.shiftEListAt, Val.RangesScopedList,
      Val.shiftEAt_rangesScoped_iff, Val.shiftEListAt_rangesScoped_iff]
  termination_by structural vs

  theorem Comp.shiftEAt_rangesScoped_iff (nr : Nat) (m : Comp) (k c : Nat) :
      (m.shiftEAt k c).RangesScoped nr ↔ m.RangesScoped nr := by
    cases m
    case checkAt b o sh bs p v ix =>
      cases bs <;> simp only [Comp.shiftEAt, Comp.RangesScoped,
        shiftTypes_rangesScoped_iff, Val.shiftEAt_rangesScoped_iff]
    all_goals simp only [Comp.shiftEAt, Comp.RangesScoped, forall_map_scope,
      shiftKindE_scope_iff, shiftTypes_rangesScoped_iff, shiftRowsTypes_rangesScoped_iff,
      Val.shiftEAt_rangesScoped_iff, Val.shiftEListAt_rangesScoped_iff,
      Comp.shiftEAt_rangesScoped_iff, Arm.shiftEListAt_rangesScoped_iff,
      Clause.shiftEListAt_rangesScoped_iff]
  termination_by structural m

  theorem Arm.shiftEListAt_rangesScoped_iff (nr : Nat) (arms : List Arm) (k c : Nat) :
      Arm.RangesScopedList nr (Arm.shiftEListAt k c arms) ↔ Arm.RangesScopedList nr arms := by
    cases arms with
    | nil => trivial
    | cons arm arms =>
      cases arm with
      | mk alts guard body =>
        cases guard <;> simp only [Arm.shiftEListAt, Arm.RangesScopedList,
          Comp.shiftEAt_rangesScoped_iff, Arm.shiftEListAt_rangesScoped_iff]
  termination_by structural arms

  theorem Clause.shiftEListAt_rangesScoped_iff (nr : Nat) (cs : List Clause) (k c : Nat) :
      Clause.RangesScopedList nr (Clause.shiftEListAt k c cs) ↔ Clause.RangesScopedList nr cs := by
    cases cs with
    | nil => trivial
    | cons cl cs =>
      cases cl <;> simp only [Clause.shiftEListAt, Clause.RangesScopedList,
        shiftTypes_rangesScoped_iff, Comp.shiftEAt_rangesScoped_iff, Clause.shiftEListAt_rangesScoped_iff]
  termination_by structural cs
end

/-- 束縛の下へ持ち上げた値代入も範囲について閉じた像を持つ。 -/
theorem upSubst_rangesScoped (k : Nat) (σ : Nat → Val)
    (hσ : ∀ i, (σ i).RangesScoped 0) : ∀ i, (upSubst k σ i).RangesScoped 0 := by
  intro i
  unfold upSubst
  split
  · trivial
  · exact Val.RangesScoped.rename _ (hσ (i-k)) _

private theorem subst_types_scope {nr : Nat} (σ : Nat → Val) (as : List Ty)
    (h : ∀ a ∈ as, a.RangesScoped nr) :
    ∀ a ∈ as.map (substTyValues σ), a.RangesScoped nr := by
  intro _ hm
  obtain ⟨a, hmem, rfl⟩ := List.mem_map.mp hm
  exact substTyValues_rangesScoped σ a (h a hmem)

private theorem subst_rows_scope {nr : Nat} (σ : Nat → Val) (es : List Eff)
    (h : ∀ e ∈ es, e.RangesScoped nr) :
    ∀ e ∈ es.map (substEffValues σ), e.RangesScoped nr := by
  intro _ hm
  obtain ⟨e, hmem, rfl⟩ := List.mem_map.mp hm
  exact substEffValues_rangesScoped σ e (h e hmem)

private theorem subst_kind_scope {nr : Nat} (σ : Nat → Val) (b : BuilderKind)
    (h : b.RangesScoped nr) : (substKind σ b).RangesScoped nr := by
  cases b with
  | string => trivial
  | bytes => trivial
  | list a => exact substTyValues_rangesScoped σ a h

mutual
  /-- 範囲について閉じた像による値代入は、値の範囲の上限を保つ。 -/
  theorem Val.RangesScoped.subst {nr : Nat} (v : Val) (h : v.RangesScoped nr)
      (σ : Nat → Val) (hσ : ∀ i, (σ i).RangesScoped 0) (ρ : Nat → LocalRef) :
      (v.subst σ ρ).RangesScoped nr := by
    cases v <;> simp only [Val.subst, Val.RangesScoped] at h ⊢
    all_goals first | exact h | trivial | skip
    case var i => exact Val.RangesScoped.weaken _ (hσ i) (Nat.zero_le nr)
    case fnRef f ts es rs => exact ⟨subst_types_scope σ ts h.1,
      subst_rows_scope σ es h.2.1, h.2.2⟩
    case prim b ts es rs => exact ⟨subst_types_scope σ ts h.1,
      subst_rows_scope σ es h.2.1, h.2.2⟩
    case lam ns ps body => exact ⟨subst_types_scope σ ps h.1,
      Comp.RangesScoped.subst body h.2 _ (upSubst_rangesScoped _ σ hσ) _⟩
    case dependentLam t body => exact ⟨Tel.norm_rangesScoped _
      ((Tel.rawBindValues_rangesScoped_iff nr t _).mpr h.1),
      Comp.RangesScoped.subst body h.2 _ (upSubst_rangesScoped _ σ hσ) _⟩
    case con c ts vs => exact ⟨subst_types_scope σ ts h.1,
      Val.RangesScoped.substList vs h.2 σ hσ ρ⟩
    case list vs => exact Val.RangesScoped.substList vs h σ hσ ρ
    case op o ts rs => exact ⟨subst_types_scope σ ts h.1, h.2⟩
    case raise a e => exact ⟨substTyValues_rangesScoped σ a h.1, substTyValues_rangesScoped σ e h.2⟩
    case mapV ks vs => exact ⟨Val.RangesScoped.substList ks h.1 σ hσ ρ,
      Val.RangesScoped.substList vs h.2 σ hσ ρ⟩
    case setV vs => exact Val.RangesScoped.substList vs h σ hσ ρ
    case dict i ts vs rs => exact ⟨subst_types_scope σ ts h.1,
      Val.RangesScoped.substList vs h.2.1 σ hσ ρ, h.2.2⟩
    case super v s => exact Val.RangesScoped.subst v h σ hσ ρ
    case externalRef f ts => exact subst_types_scope σ ts h
    case externalHandle f ts => exact subst_types_scope σ ts h
  termination_by structural v

  /-- 値列への値代入も範囲の上限を保つ。 -/
  theorem Val.RangesScoped.substList {nr : Nat} (vs : List Val)
      (h : Val.RangesScopedList nr vs) (σ : Nat → Val)
      (hσ : ∀ i, (σ i).RangesScoped 0) (ρ : Nat → LocalRef) :
      Val.RangesScopedList nr (Val.substList σ vs ρ) := by
    cases vs with
    | nil => trivial
    | cons v vs => exact ⟨Val.RangesScoped.subst v h.1 σ hσ ρ,
        Val.RangesScoped.substList vs h.2 σ hσ ρ⟩
  termination_by structural vs

  /-- 節下の範囲の深さでも、閉じた像による値代入は計算の閉性を保つ。 -/
  theorem Comp.RangesScoped.subst {nr : Nat} (m : Comp) (h : m.RangesScoped nr)
      (σ : Nat → Val) (hσ : ∀ i, (σ i).RangesScoped 0) (ρ : Nat → LocalRef) :
      (m.subst σ ρ).RangesScoped nr := by
    cases m
    case checkAt k o sh bs p v ix =>
      cases bs with
      | none =>
        simp only [Comp.subst, Comp.RangesScoped] at h ⊢
        exact ⟨substTyValues_rangesScoped σ _ h.1, h.2.1, trivial,
          Val.RangesScoped.subst p h.2.2.2.1 σ hσ ρ,
          Val.RangesScoped.subst v h.2.2.2.2 σ hσ ρ⟩
      | some b =>
        simp only [Comp.subst, Comp.RangesScoped] at h ⊢
        exact ⟨substTyValues_rangesScoped σ _ h.1, h.2.1,
          Val.RangesScoped.subst b h.2.2.1 σ hσ ρ,
          Val.RangesScoped.subst p h.2.2.2.1 σ hσ ρ,
          Val.RangesScoped.subst v h.2.2.2.2 σ hσ ρ⟩
    all_goals simp only [Comp.subst, Comp.RangesScoped] at h ⊢
    case builderLet k body => exact ⟨subst_kind_scope σ k h.1,
      Comp.RangesScoped.subst body h.2 _ (upSubst_rangesScoped _ σ hσ) _⟩
    case builderOp k op r vs => exact ⟨subst_kind_scope σ k h.1, Val.RangesScoped.substList vs h.2 σ hσ ρ⟩
    case ret v => exact Val.RangesScoped.subst v h σ hσ ρ
    case letIn m n => exact ⟨Comp.RangesScoped.subst m h.1 σ hσ ρ,
      Comp.RangesScoped.subst n h.2 _ (upSubst_rangesScoped _ σ hσ) _⟩
    case app v vs => exact ⟨Val.RangesScoped.subst v h.1 σ hσ ρ, Val.RangesScoped.substList vs h.2 σ hσ ρ⟩
    case ite v m n => exact ⟨Val.RangesScoped.subst v h.1 σ hσ ρ,
      Comp.RangesScoped.subst m h.2.1 σ hσ ρ, Comp.RangesScoped.subst n h.2.2 σ hσ ρ⟩
    case «match» v arms => exact ⟨Val.RangesScoped.subst v h.1 σ hσ ρ,
      Arm.RangesScoped.substList arms h.2 σ hσ ρ⟩
    case lazyC m => exact Comp.RangesScoped.subst m h σ hσ ρ
    case escape v => exact Val.RangesScoped.subst v h σ hσ ρ
    case use v m => exact ⟨Val.RangesScoped.subst v h.1 σ hσ ρ, Comp.RangesScoped.subst m h.2 σ hσ ρ⟩
    case handle m cs => exact ⟨Comp.RangesScoped.subst m h.1 σ hσ ρ,
      Clause.RangesScoped.substList cs h.2 σ hσ ρ⟩
    case resume k v => exact ⟨Val.RangesScoped.subst k h.1 σ hσ ρ, Val.RangesScoped.subst v h.2 σ hσ ρ⟩
    case externalCall f ts vs => exact ⟨subst_types_scope σ ts h.1, Val.RangesScoped.substList vs h.2 σ hσ ρ⟩
    case meth d m ts es vs rs => exact ⟨Val.RangesScoped.subst d h.1 σ hσ ρ,
      subst_types_scope σ ts h.2.1, subst_rows_scope σ es h.2.2.1,
      Val.RangesScoped.substList vs h.2.2.2.1 σ hσ ρ, h.2.2.2.2⟩
  termination_by structural m

  /-- ガードと本体への値代入は、腕列の範囲の上限を保つ。 -/
  theorem Arm.RangesScoped.substList {nr : Nat} (arms : List Arm)
      (h : Arm.RangesScopedList nr arms) (σ : Nat → Val)
      (hσ : ∀ i, (σ i).RangesScoped 0) (ρ : Nat → LocalRef) :
      Arm.RangesScopedList nr (Arm.substList σ arms ρ) := by
    cases arms with
    | nil => trivial
    | cons arm arms =>
      cases arm with
      | mk alts guard body =>
        cases guard with
        | none => exact ⟨trivial, Comp.RangesScoped.subst body h.2.1 _ (upSubst_rangesScoped _ σ hσ) _,
            Arm.RangesScoped.substList arms h.2.2 σ hσ ρ⟩
        | some g => exact ⟨Comp.RangesScoped.subst g h.1 _ (upSubst_rangesScoped _ σ hσ) _,
            Comp.RangesScoped.subst body h.2.1 _ (upSubst_rangesScoped _ σ hσ) _,
            Arm.RangesScoped.substList arms h.2.2 σ hσ ρ⟩
  termination_by structural arms

  /-- 節の型束縛による像の移動も、範囲についての閉性を保つ。 -/
  theorem Clause.RangesScoped.substList {nr : Nat} (cs : List Clause)
      (h : Clause.RangesScopedList nr cs) (σ : Nat → Val)
      (hσ : ∀ i, (σ i).RangesScoped 0) (ρ : Nat → LocalRef) :
      Clause.RangesScopedList nr (Clause.substList σ cs ρ) := by
    cases cs with
    | nil => trivial
    | cons cl cs =>
      cases cl with
      | mk o n k body nb =>
        exact ⟨Comp.RangesScoped.subst body h.1 _
          (upSubst_rangesScoped (n+1) (fun i => (σ i).shiftEAt k 0)
            (fun i => (Val.shiftEAt_rangesScoped_iff 0 (σ i) k 0).mpr (hσ i))) _,
          Clause.RangesScoped.substList cs h.2 σ hσ ρ⟩
      | fail e body =>
        exact ⟨substTyValues_rangesScoped σ e h.1,
          Comp.RangesScoped.subst body h.2.1 _
            (upSubst_rangesScoped 2 (fun i => (σ i).shiftEAt 1 0)
              (fun i => (Val.shiftEAt_rangesScoped_iff 0 (σ i) 1 0).mpr (hσ i))) _,
          Clause.RangesScoped.substList cs h.2.2 σ hσ ρ⟩
  termination_by structural cs
end

end
end Benitoite.Release.Refinement
