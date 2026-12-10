import Benitoite.Release.Refinement.RangeScopeAlgebra

/-! # 項の型代入による範囲閉性の保存

型・行の像は範囲について閉じているものとする。節の本体では範囲の束縛も
増えるため、項の帰納法は任意の範囲深さで行う。
-/
namespace Benitoite.Release.Refinement
noncomputable section

private theorem rangeIx_weaken {nr nr' : Nat} {ix : RangeIx}
    (h : ix.Bound nr) (hle : nr ≤ nr') : ix.Bound nr' := by
  cases ix with
  | fixed r => trivial
  | rvar i => exact Nat.lt_of_lt_of_le h hle

mutual
  private theorem ty_ranges_weaken {nr nr' : Nat} (a : Ty)
      (h : a.RangesScoped nr) (hle : nr ≤ nr') : a.RangesScoped nr' := by
    cases a <;> simp only [Ty.RangesScoped] at h ⊢
    all_goals first
      | trivial
      | exact rangeIx_weaken h hle
      | exact ty_ranges_weaken _ h hle
      | exact tys_ranges_weaken _ h hle
      | exact tel_ranges_weaken _ h hle
      | skip
    case fn ns ps r e => exact ⟨tys_ranges_weaken ps h.1 hle,
      ty_ranges_weaken r h.2.1 hle, eff_ranges_weaken e h.2.2 hle⟩
    case cont a b e => exact ⟨ty_ranges_weaken a h.1 hle,
      ty_ranges_weaken b h.2.1 hle, eff_ranges_weaken e h.2.2 hle⟩
    case map a b => exact ⟨ty_ranges_weaken a h.1 hle, ty_ranges_weaken b h.2 hle⟩
  private theorem tys_ranges_weaken {nr nr' : Nat} (as : List Ty)
      (h : rangesScopedTypes nr as) (hle : nr ≤ nr') : rangesScopedTypes nr' as := by
    cases as with
    | nil => trivial
    | cons a as => exact ⟨ty_ranges_weaken a h.1 hle, tys_ranges_weaken as h.2 hle⟩
  private theorem eff_ranges_weaken {nr nr' : Nat} (e : Eff)
      (h : e.RangesScoped nr) (hle : nr ≤ nr') : e.RangesScoped nr' := by
    cases e with
    | mk atoms fs => exact ⟨fun n ix hi => rangeIx_weaken (h.1 n ix hi) hle,
        tys_ranges_weaken fs h.2 hle⟩
  private theorem tel_ranges_weaken {nr nr' : Nat} (t : Tel)
      (h : t.RangesScoped nr) (hle : nr ≤ nr') : t.RangesScoped nr' := by
    cases t with
    | done a e => exact ⟨ty_ranges_weaken a h.1 hle, eff_ranges_weaken e h.2 hle⟩
    | param n a t => exact ⟨ty_ranges_weaken a h.1 hle, tel_ranges_weaken t h.2 hle⟩
end

private theorem shiftV_types_closed (ts : List Ty) (k : Nat)
    (ht : ∀ a ∈ ts, a.RangesScoped 0) :
    ∀ a ∈ ts.map (Ty.shiftV k 0), a.RangesScoped 0 := by
  intro _ ha
  obtain ⟨a, hmem, rfl⟩ := List.mem_map.mp ha
  exact (Ty.shiftV_rangesScoped_iff 0 a k 0).mpr (ht a hmem)

private theorem shiftV_rows_closed (es : List Eff) (k : Nat)
    (he : ∀ e ∈ es, e.RangesScoped 0) :
    ∀ e ∈ es.map (Eff.shiftV k 0), e.RangesScoped 0 := by
  intro _ he'
  obtain ⟨e, hmem, rfl⟩ := List.mem_map.mp he'
  exact (Eff.shiftV_rangesScoped_iff 0 e k 0).mpr (he e hmem)

private theorem substTypeAt_scoped {nr : Nat} (c : Nat) (ts : List Ty) (es : List Eff)
    (a : Ty) (h : a.RangesScoped nr)
    (ht : ∀ a ∈ ts, a.RangesScoped 0) (he : ∀ e ∈ es, e.RangesScoped 0) :
    (substTypeAt c ts es a).RangesScoped nr :=
  Ty.bind_typeEnvAt_rangesScoped c ts es a h
    (fun a ha => ty_ranges_weaken a (ht a ha) (Nat.zero_le nr))
    (fun e he' => eff_ranges_weaken e (he e he') (Nat.zero_le nr))

private theorem substTypes_scoped {nr : Nat} (c : Nat) (ts : List Ty) (es : List Eff)
    (as : List Ty) (h : ∀ a ∈ as, a.RangesScoped nr)
    (ht : ∀ a ∈ ts, a.RangesScoped 0) (he : ∀ e ∈ es, e.RangesScoped 0) :
    ∀ a ∈ as.map (substTypeAt c ts es), a.RangesScoped nr := by
  intro _ ha
  obtain ⟨a, hmem, rfl⟩ := List.mem_map.mp ha
  exact substTypeAt_scoped c ts es a (h a hmem) ht he

private theorem substRows_scoped {nr : Nat} (c : Nat) (ts : List Ty) (es : List Eff)
    (fs : List Eff) (h : ∀ e ∈ fs, e.RangesScoped nr)
    (ht : ∀ a ∈ ts, a.RangesScoped 0) (he : ∀ e ∈ es, e.RangesScoped 0) :
    ∀ e ∈ fs.map (substRowAt c ts es), e.RangesScoped nr := by
  intro _ hf
  obtain ⟨e, hmem, rfl⟩ := List.mem_map.mp hf
  exact Eff.bind_typeEnvAt_rangesScoped c ts es e (h e hmem)
    (fun a ha => ty_ranges_weaken a (ht a ha) (Nat.zero_le nr))
    (fun e he' => eff_ranges_weaken e (he e he') (Nat.zero_le nr))

private theorem substBuilderAt_scoped {nr : Nat} (c : Nat) (ts : List Ty) (es : List Eff)
    (k : BuilderKind) (h : k.RangesScoped nr)
    (ht : ∀ a ∈ ts, a.RangesScoped 0) (he : ∀ e ∈ es, e.RangesScoped 0) :
    (substBuilderAt c ts es k).RangesScoped nr := by
  cases k with
  | string => trivial
  | bytes => trivial
  | list a => exact substTypeAt_scoped c ts es a h ht he

mutual
  /-- 型・行の閉じた像による型代入は、値の範囲の上限を保つ。 -/
  theorem Val.RangesScoped.substTyAt {nr : Nat} (v : Val) (h : v.RangesScoped nr)
      (c : Nat) (ts : List Ty) (es : List Eff)
      (ht : ∀ a ∈ ts, a.RangesScoped 0) (he : ∀ e ∈ es, e.RangesScoped 0) :
      (v.substTyAt c ts es).RangesScoped nr := by
    cases v <;> simp only [Val.substTyAt, Val.RangesScoped] at h ⊢
    all_goals first | exact h | trivial | skip
    case fnRef f tys effs rs => exact ⟨substTypes_scoped c ts es tys h.1 ht he,
      substRows_scoped c ts es effs h.2.1 ht he, h.2.2⟩
    case prim b tys effs rs => exact ⟨substTypes_scoped c ts es tys h.1 ht he,
      substRows_scoped c ts es effs h.2.1 ht he, h.2.2⟩
    case lam ns ps body => exact ⟨substTypes_scoped c ts es ps h.1 ht he,
      Comp.RangesScoped.substTyAt body h.2 c _ _
        (shiftV_types_closed ts _ ht) (shiftV_rows_closed es _ he)⟩
    case dependentLam t body => exact ⟨Tel.bind_typeEnvAt_rangesScoped c ts es t h.1
      (fun a ha => ty_ranges_weaken a (ht a ha) (Nat.zero_le nr))
      (fun e he' => eff_ranges_weaken e (he e he') (Nat.zero_le nr)),
      Comp.RangesScoped.substTyAt body h.2 c _ _
        (shiftV_types_closed ts _ ht) (shiftV_rows_closed es _ he)⟩
    case con k tys args => exact ⟨substTypes_scoped c ts es tys h.1 ht he,
      Val.RangesScoped.substTyAtList args h.2 c ts es ht he⟩
    case list vs => exact Val.RangesScoped.substTyAtList vs h c ts es ht he
    case op o tys rs => exact ⟨substTypes_scoped c ts es tys h.1 ht he, h.2⟩
    case raise a e => exact ⟨substTypeAt_scoped c ts es a h.1 ht he,
      substTypeAt_scoped c ts es e h.2 ht he⟩
    case mapV ks vs => exact ⟨Val.RangesScoped.substTyAtList ks h.1 c ts es ht he,
      Val.RangesScoped.substTyAtList vs h.2 c ts es ht he⟩
    case setV vs => exact Val.RangesScoped.substTyAtList vs h c ts es ht he
    case dict i tys args rs => exact ⟨substTypes_scoped c ts es tys h.1 ht he,
      Val.RangesScoped.substTyAtList args h.2.1 c ts es ht he, h.2.2⟩
    case super v cl => exact Val.RangesScoped.substTyAt v h c ts es ht he
    case externalRef f tys => exact substTypes_scoped c ts es tys h ht he
    case externalHandle f tys => exact substTypes_scoped c ts es tys h ht he

  /-- 値列の型代入は各要素の範囲の上限を保つ。 -/
  theorem Val.RangesScoped.substTyAtList {nr : Nat} (vs : List Val)
      (h : Val.RangesScopedList nr vs) (c : Nat) (ts : List Ty) (es : List Eff)
      (ht : ∀ a ∈ ts, a.RangesScoped 0) (he : ∀ e ∈ es, e.RangesScoped 0) :
      Val.RangesScopedList nr (Val.substTyAtList c ts es vs) := by
    cases vs with
    | nil => trivial
    | cons v vs => exact ⟨Val.RangesScoped.substTyAt v h.1 c ts es ht he,
        Val.RangesScoped.substTyAtList vs h.2 c ts es ht he⟩

  /-- 型代入は計算の範囲の上限を保つ。 -/
  theorem Comp.RangesScoped.substTyAt {nr : Nat} (m : Comp) (h : m.RangesScoped nr)
      (c : Nat) (ts : List Ty) (es : List Eff)
      (ht : ∀ a ∈ ts, a.RangesScoped 0) (he : ∀ e ∈ es, e.RangesScoped 0) :
      (m.substTyAt c ts es).RangesScoped nr := by
    cases m
    case checkAt k o sh bs p v ix =>
      cases bs with
      | none =>
        simp only [Comp.substTyAt, Comp.RangesScoped] at h ⊢
        exact ⟨substTypeAt_scoped c ts es sh.errorType h.1 ht he, h.2.1, trivial,
          Val.RangesScoped.substTyAt p h.2.2.2.1 c ts es ht he,
          Val.RangesScoped.substTyAt v h.2.2.2.2 c ts es ht he⟩
      | some b =>
        simp only [Comp.substTyAt, Comp.RangesScoped] at h ⊢
        exact ⟨substTypeAt_scoped c ts es sh.errorType h.1 ht he, h.2.1,
          Val.RangesScoped.substTyAt b h.2.2.1 c ts es ht he,
          Val.RangesScoped.substTyAt p h.2.2.2.1 c ts es ht he,
          Val.RangesScoped.substTyAt v h.2.2.2.2 c ts es ht he⟩
    all_goals simp only [Comp.substTyAt, Comp.RangesScoped] at h ⊢
    case builderLet k body => exact ⟨substBuilderAt_scoped c ts es k h.1 ht he,
      Comp.RangesScoped.substTyAt body h.2 c _ _
        (shiftV_types_closed ts _ ht) (shiftV_rows_closed es _ he)⟩
    case builderOp k op r vs => exact ⟨substBuilderAt_scoped c ts es k h.1 ht he,
      Val.RangesScoped.substTyAtList vs h.2 c ts es ht he⟩
    case ret v => exact Val.RangesScoped.substTyAt v h c ts es ht he
    case letIn m n => exact ⟨Comp.RangesScoped.substTyAt m h.1 c ts es ht he,
      Comp.RangesScoped.substTyAt n h.2 c _ _
        (shiftV_types_closed ts _ ht) (shiftV_rows_closed es _ he)⟩
    case app v vs => exact ⟨Val.RangesScoped.substTyAt v h.1 c ts es ht he,
      Val.RangesScoped.substTyAtList vs h.2 c ts es ht he⟩
    case ite v m n => exact ⟨Val.RangesScoped.substTyAt v h.1 c ts es ht he,
      Comp.RangesScoped.substTyAt m h.2.1 c ts es ht he,
      Comp.RangesScoped.substTyAt n h.2.2 c ts es ht he⟩
    case «match» v arms => exact ⟨Val.RangesScoped.substTyAt v h.1 c ts es ht he,
      Arm.RangesScoped.substTyAtList arms h.2 c ts es ht he⟩
    case lazyC m => exact Comp.RangesScoped.substTyAt m h c ts es ht he
    case escape v => exact Val.RangesScoped.substTyAt v h c ts es ht he
    case use v m => exact ⟨Val.RangesScoped.substTyAt v h.1 c ts es ht he,
      Comp.RangesScoped.substTyAt m h.2 c ts es ht he⟩
    case handle m cs => exact ⟨Comp.RangesScoped.substTyAt m h.1 c ts es ht he,
      Clause.RangesScoped.substTyAtList cs h.2 c ts es ht he⟩
    case resume k v => exact ⟨Val.RangesScoped.substTyAt k h.1 c ts es ht he,
      Val.RangesScoped.substTyAt v h.2 c ts es ht he⟩
    case externalCall f tys vs => exact ⟨substTypes_scoped c ts es tys h.1 ht he,
      Val.RangesScoped.substTyAtList vs h.2 c ts es ht he⟩
    case meth d m tys effs vs rs => exact ⟨Val.RangesScoped.substTyAt d h.1 c ts es ht he,
      substTypes_scoped c ts es tys h.2.1 ht he, substRows_scoped c ts es effs h.2.2.1 ht he,
      Val.RangesScoped.substTyAtList vs h.2.2.2.1 c ts es ht he, h.2.2.2.2⟩

  /-- 腕列の型代入は、ガードと本体の範囲の上限を保つ。 -/
  theorem Arm.RangesScoped.substTyAtList {nr : Nat} (arms : List Arm)
      (h : Arm.RangesScopedList nr arms) (c : Nat) (ts : List Ty) (es : List Eff)
      (ht : ∀ a ∈ ts, a.RangesScoped 0) (he : ∀ e ∈ es, e.RangesScoped 0) :
      Arm.RangesScopedList nr (Arm.substTyAtList c ts es arms) := by
    cases arms with
    | nil => trivial
    | cons arm arms =>
      cases arm with
      | mk alts guard body =>
        cases guard <;> simp only [Arm.substTyAtList, Arm.RangesScopedList] at h ⊢
        case none => exact ⟨trivial, Comp.RangesScoped.substTyAt body h.2.1 c _ _
          (shiftV_types_closed ts _ ht) (shiftV_rows_closed es _ he),
          Arm.RangesScoped.substTyAtList arms h.2.2 c ts es ht he⟩
        case some g => exact ⟨Comp.RangesScoped.substTyAt g h.1 c _ _
          (shiftV_types_closed ts _ ht) (shiftV_rows_closed es _ he),
          Comp.RangesScoped.substTyAt body h.2.1 c _ _
          (shiftV_types_closed ts _ ht) (shiftV_rows_closed es _ he),
          Arm.RangesScoped.substTyAtList arms h.2.2 c ts es ht he⟩

  /-- 節の範囲束縛を含む深さでも、閉じた像は使用できる。 -/
  theorem Clause.RangesScoped.substTyAtList {nr : Nat} (cs : List Clause)
      (h : Clause.RangesScopedList nr cs) (c : Nat) (ts : List Ty) (es : List Eff)
      (ht : ∀ a ∈ ts, a.RangesScoped 0) (he : ∀ e ∈ es, e.RangesScoped 0) :
      Clause.RangesScopedList nr (Clause.substTyAtList c ts es cs) := by
    cases cs with
    | nil => trivial
    | cons clause cs =>
      cases clause with
      | mk o n k body nb => exact ⟨Comp.RangesScoped.substTyAt body h.1 (c+k) _ _
          (shiftV_types_closed ts _ ht) (shiftV_rows_closed es _ he),
          Clause.RangesScoped.substTyAtList cs h.2 c ts es ht he⟩
      | fail e body => exact ⟨substTypeAt_scoped c ts es e h.1 ht he,
          Comp.RangesScoped.substTyAt body h.2.1 (c+1) _ _
          (shiftV_types_closed ts _ ht) (shiftV_rows_closed es _ he),
          Clause.RangesScoped.substTyAtList cs h.2.2 c ts es ht he⟩
end

end
end Benitoite.Release.Refinement
