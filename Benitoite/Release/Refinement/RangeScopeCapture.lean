import Benitoite.Release.Refinement.RangeScopeAlgebra
import Benitoite.Release.Refinement.Capture

/-! # 捕捉値と閉包の表示による範囲閉性の保存

範囲の注釈と行の原子も検査し、型付けや実行時契約は前提にしない。
-/
namespace Benitoite.Release.Refinement
noncomputable section

private theorem slots_lookup_scope {vs : List (Option Val)} (h : rangesClosedSlots vs)
    (i : Nat) : (vs[i]?.join.getD (.const .unit)).RangesScoped 0 := by
  induction vs generalizing i with
  | nil => trivial
  | cons v vs ih =>
    cases i with
    | zero =>
      cases v with
      | none => trivial
      | some v => exact h.1
    | succ i =>
      simp only [List.getElem?_cons_succ]
      cases v with
      | none => exact ih h i
      | some v => exact ih h.2 i

/-- 低層の捕捉環境の参照も、範囲について閉じた値を返す。 -/
theorem Capture.RangesClosed.env_scope {cap : Capture} (h : cap.RangesClosed) (i : Nat) :
    (cap.env i).RangesScoped 0 := by
  cases cap with
  | mk vs => exact slots_lookup_scope h i

/-- 型の値代入は範囲の添字を変更しない。 -/
theorem Capture.closeTy_rangesScoped (cap : Capture) {a : Ty} (h : a.RangesScoped 0) :
    (cap.closeTy a).RangesScoped 0 :=
  substTyValues_rangesScoped cap.env a h

/-- 行の値代入も範囲の添字を変更しない。 -/
theorem Capture.closeEff_rangesScoped (cap : Capture) {e : Eff} (h : e.RangesScoped 0) :
    (cap.closeEff e).RangesScoped 0 :=
  substEffValues_rangesScoped cap.env e h

/-- 依存列の束縛を越える値代入でも範囲閉性を保つ。 -/
theorem Capture.closeTel_rangesScoped (cap : Capture) {t : Tel} (h : t.RangesScoped 0) :
    (cap.closeTel t).RangesScoped 0 :=
  Tel.norm_rangesScoped _ ((Tel.rawBindValues_rangesScoped_iff 0 t _).mpr h)

private theorem toTel_scope (ns : List String) (ps : List Ty) (r : Ty) (e : Eff)
    (hp : rangesScopedTypes 0 ps) (hr : r.RangesScoped 0) (he : e.RangesScoped 0) :
    (Ty.toTel ns ps r e).RangesScoped 0 := by
  induction ns generalizing ps r e with
  | nil => exact ⟨hr, he⟩
  | cons n ns ih =>
    cases ps with
    | nil => exact ⟨hr, he⟩
    | cons a ps =>
      exact ⟨hp.1, ih _ _ _ ((shiftVTys_rangesScoped_iff 0 ps 1 0).mpr hp.2)
        ((Ty.shiftV_rangesScoped_iff 0 r 1 0).mpr hr)
        ((Eff.shiftV_rangesScoped_iff 0 e 1 0).mpr he)⟩

/-- 名前列と型列の長さが異なる場合も、実際に残る注釈は範囲について閉じる。 -/
theorem lambdaShape_rangesScoped (ns : List String) (ps : List Ty)
    (h : ∀ a ∈ ps, a.RangesScoped 0) : (lambdaShape ns ps).RangesScoped 0 := by
  apply toTel_scope ns ps (.base .unit) Eff.empty (rangesScopedTypes_iff.mpr h) True.intro
  simp [Eff.empty, Eff.RangesScoped, rangesScopedTypes]

private theorem close_types_scope (cap : Capture) (as : List Ty)
    (h : ∀ a ∈ as, a.RangesScoped 0) :
    ∀ a ∈ as.map cap.closeTy, a.RangesScoped 0 := by
  intro _ hm
  obtain ⟨a, hmem, rfl⟩ := List.mem_map.mp hm
  exact cap.closeTy_rangesScoped (h a hmem)

private theorem close_rows_scope (cap : Capture) (es : List Eff)
    (h : ∀ e ∈ es, e.RangesScoped 0) :
    ∀ e ∈ es.map cap.closeEff, e.RangesScoped 0 := by
  intro _ hm
  obtain ⟨e, hmem, rfl⟩ := List.mem_map.mp hm
  exact cap.closeEff_rangesScoped (h e hmem)

mutual
  /-- 閉じた捕捉環境で値を閉じると、型・行を含む範囲閉性を保つ。 -/
  theorem Val.RangesScoped.closeVal {v : Val} (h : v.RangesScoped 0)
      (cap : Capture) (hc : cap.RangesClosed) : (closeVal cap v).RangesScoped 0 := by
    cases v <;> simp only [closeVal, Val.RangesScoped] at h ⊢
    all_goals first | exact h | trivial | skip
    case var i => exact hc.env_scope i
    case fnRef f ts es rs => exact ⟨close_types_scope cap ts h.1,
      close_rows_scope cap es h.2.1, h.2.2⟩
    case prim b ts es rs => exact ⟨close_types_scope cap ts h.1,
      close_rows_scope cap es h.2.1, h.2.2⟩
    case lam ns ps body => exact ⟨cap.closeTel_rangesScoped (lambdaShape_rangesScoped ns ps h.1),
      hc, h.2⟩
    case dependentLam t body => exact ⟨cap.closeTel_rangesScoped h.1, hc, h.2⟩
    case con c ts vs => exact ⟨close_types_scope cap ts h.1, closeVals_rangesScoped h.2 cap hc⟩
    case list vs => exact closeVals_rangesScoped h cap hc
    case op o ts rs => exact ⟨close_types_scope cap ts h.1, h.2⟩
    case raise a e => exact ⟨cap.closeTy_rangesScoped h.1, cap.closeTy_rangesScoped h.2⟩
    case mapV ks vs => exact ⟨closeVals_rangesScoped h.1 cap hc, closeVals_rangesScoped h.2 cap hc⟩
    case setV vs => exact closeVals_rangesScoped h cap hc
    case dict i ts vs rs => exact ⟨close_types_scope cap ts h.1, closeVals_rangesScoped h.2.1 cap hc, h.2.2⟩
    case super v s => exact Val.RangesScoped.closeVal h cap hc
    case externalRef f ts => exact close_types_scope cap ts h
    case externalHandle f ts => exact close_types_scope cap ts h
  termination_by structural v

  /-- 値列を閉じる操作も範囲閉性を保つ。 -/
  theorem closeVals_rangesScoped {vs : List Val} (h : Val.RangesScopedList 0 vs)
      (cap : Capture) (hc : cap.RangesClosed) : Val.RangesScopedList 0 (closeVals cap vs) := by
    cases vs with
    | nil => trivial
    | cons v vs => exact ⟨Val.RangesScoped.closeVal h.1 cap hc, closeVals_rangesScoped h.2 cap hc⟩
  termination_by structural vs
end

private theorem substKind_scope (cap : Capture) {k : BuilderKind} (h : k.RangesScoped 0) :
    (substKind cap.env k).RangesScoped 0 := by
  cases k with
  | string => trivial
  | bytes => trivial
  | list a => exact substTyValues_rangesScoped cap.env a h

/-- 一歩分の表示は捕捉値を閉じ、残るコードと注釈の範囲閉性を保つ。 -/
theorem Closure.RangesClosed.view {q : Closure} (h : q.RangesClosed) :
    q.view.RangesScoped 0 := by
  cases q with
  | mk cap m =>
    have hc : cap.RangesClosed := h.1
    have hm : m.RangesScoped 0 := h.2
    cases m
    case checkAt k o sh bs p v ix =>
      cases bs with
      | none =>
        simp only [Closure.view, Closure.capture, Closure.code, Comp.RangesScoped] at hm ⊢
        exact ⟨cap.closeTy_rangesScoped hm.1, hm.2.1, trivial,
          Val.RangesScoped.closeVal hm.2.2.2.1 cap hc, Val.RangesScoped.closeVal hm.2.2.2.2 cap hc⟩
      | some b =>
        simp only [Closure.view, Closure.capture, Closure.code, Comp.RangesScoped, Option.map_some] at hm ⊢
        exact ⟨cap.closeTy_rangesScoped hm.1, hm.2.1, Val.RangesScoped.closeVal hm.2.2.1 cap hc,
          Val.RangesScoped.closeVal hm.2.2.2.1 cap hc, Val.RangesScoped.closeVal hm.2.2.2.2 cap hc⟩
    all_goals simp only [Closure.view, Closure.capture, Closure.code, Comp.RangesScoped] at hm ⊢
    case builderLet k m => exact ⟨substKind_scope cap hm.1, hm.2⟩
    case builderOp k op r vs => exact ⟨substKind_scope cap hm.1, closeVals_rangesScoped hm.2 cap hc⟩
    case ret v => exact Val.RangesScoped.closeVal hm cap hc
    case letIn m n => exact hm
    case app v vs => exact ⟨Val.RangesScoped.closeVal hm.1 cap hc, closeVals_rangesScoped hm.2 cap hc⟩
    case ite v m n => exact ⟨Val.RangesScoped.closeVal hm.1 cap hc, hm.2⟩
    case «match» v arms => exact ⟨Val.RangesScoped.closeVal hm.1 cap hc, hm.2⟩
    case lazyC m => exact hm
    case escape v => exact Val.RangesScoped.closeVal hm cap hc
    case use v m => exact ⟨Val.RangesScoped.closeVal hm.1 cap hc, hm.2⟩
    case handle m cs => exact hm
    case resume k v => exact ⟨Val.RangesScoped.closeVal hm.1 cap hc,
      Val.RangesScoped.closeVal hm.2 cap hc⟩
    case externalCall f ts vs => exact ⟨close_types_scope cap ts hm.1, closeVals_rangesScoped hm.2 cap hc⟩
    case meth v m ts es vs rs => exact ⟨Val.RangesScoped.closeVal hm.1 cap hc,
      close_types_scope cap ts hm.2.1, close_rows_scope cap es hm.2.2.1,
      closeVals_rangesScoped hm.2.2.2.1 cap hc, hm.2.2.2.2⟩

end
end Benitoite.Release.Refinement
