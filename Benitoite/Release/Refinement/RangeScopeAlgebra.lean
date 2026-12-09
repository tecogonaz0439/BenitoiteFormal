import Benitoite.Release.Refinement.RangeScope
import Benitoite.Release.Refinement.Subst
import Benitoite.Release.Refinement.ValueRenamingSyntax
import Benitoite.Release.Refinement.Bind

/-! # 型・行の範囲閉性の代数

範囲を変更しない操作の保存則を、型付けと型代入の上位モジュールから独立に置く。
篩の値代入は範囲添字を変更しないので、値の型付けや WF は要求しない。
-/
namespace Benitoite.Release.Refinement
noncomputable section

/-- 構造的な型列の条件と、要素ごとの条件は一致する。 -/
theorem rangesScopedTypes_iff {nr : Nat} {as : List Ty} :
    rangesScopedTypes nr as ↔ ∀ a ∈ as, a.RangesScoped nr := by
  induction as with
  | nil => simp [rangesScopedTypes]
  | cons a as ih => simp [rangesScopedTypes, ih]

mutual
  theorem Ty.renameValues_rangesScoped_iff (nr : Nat) (a : Ty) (ξ : Nat → Nat) :
      (a.renameValues ξ).RangesScoped nr ↔ a.RangesScoped nr := by
    cases a <;> simp only [Ty.renameValues, Ty.RangesScoped,
      Ty.renameValues_rangesScoped_iff, renameValueTys_rangesScoped_iff,
      Eff.renameValues_rangesScoped_iff, Tel.renameValues_rangesScoped_iff]
  theorem renameValueTys_rangesScoped_iff (nr : Nat) (as : List Ty) (ξ : Nat → Nat) :
      rangesScopedTypes nr (renameValueTys ξ as) ↔ rangesScopedTypes nr as := by
    cases as <;> simp only [renameValueTys, rangesScopedTypes,
      Ty.renameValues_rangesScoped_iff, renameValueTys_rangesScoped_iff]
  theorem Eff.renameValues_rangesScoped_iff (nr : Nat) (e : Eff) (ξ : Nat → Nat) :
      (Eff.renameValues ξ e).RangesScoped nr ↔ e.RangesScoped nr := by
    cases e
    simp only [Eff.renameValues, Eff.RangesScoped, renameValueTys_rangesScoped_iff]
  theorem Tel.renameValues_rangesScoped_iff (nr : Nat) (t : Tel) (ξ : Nat → Nat) :
      (t.renameValues ξ).RangesScoped nr ↔ t.RangesScoped nr := by
    cases t <;> simp only [Tel.renameValues, Tel.RangesScoped,
      Ty.renameValues_rangesScoped_iff, Eff.renameValues_rangesScoped_iff,
      Tel.renameValues_rangesScoped_iff]
end

theorem Ty.shiftV_rangesScoped_iff (nr : Nat) (a : Ty) (k c : Nat) :
    (a.shiftV k c).RangesScoped nr ↔ a.RangesScoped nr := by
  rw [Ty.shiftV_eq_renameValues]
  exact Ty.renameValues_rangesScoped_iff nr a _

theorem Eff.shiftV_rangesScoped_iff (nr : Nat) (e : Eff) (k c : Nat) :
    (Eff.shiftV k c e).RangesScoped nr ↔ e.RangesScoped nr := by
  rw [Eff.shiftV_eq_renameValues]
  exact Eff.renameValues_rangesScoped_iff nr e _

theorem Tel.shiftV_rangesScoped_iff (nr : Nat) (t : Tel) (k c : Nat) :
    (t.shiftV k c).RangesScoped nr ↔ t.RangesScoped nr := by
  rw [Tel.shiftV_eq_renameValues]
  exact Tel.renameValues_rangesScoped_iff nr t _

theorem shiftVTys_rangesScoped_iff (nr : Nat) (as : List Ty) (k c : Nat) :
    rangesScopedTypes nr (shiftVTys k c as) ↔ rangesScopedTypes nr as := by
  rw [shiftVTys_eq_map, rangesScopedTypes_iff, rangesScopedTypes_iff]
  simp only [List.mem_map, forall_exists_index, and_imp]
  constructor
  · intro h a ha
    exact (Ty.shiftV_rangesScoped_iff nr a k c).mp (h _ a ha rfl)
  · intro h _ a ha he
    subst he
    exact (Ty.shiftV_rangesScoped_iff nr a k c).mpr (h a ha)

theorem Ty.toTel_rangesScoped_iff (nr : Nat) (ns : List String) (ps : List Ty)
    (r : Ty) (e : Eff) (hn : NamesWF ns ps) :
    (Ty.toTel ns ps r e).RangesScoped nr ↔
      rangesScopedTypes nr ps ∧ r.RangesScoped nr ∧ e.RangesScoped nr := by
  induction ns generalizing ps r e with
  | nil =>
    cases ps with
    | nil => simp [Ty.toTel, Tel.RangesScoped, rangesScopedTypes]
    | cons => simp [NamesWF] at hn
  | cons n ns ih =>
    cases ps with
    | nil => simp [NamesWF] at hn
    | cons a ps =>
      have hn' : NamesWF ns (shiftVTys 1 0 ps) :=
        ⟨by simpa [NamesWF] using Nat.succ.inj hn.1, hn.2.of_cons⟩
      simp only [Ty.toTel, Tel.RangesScoped, ih _ _ _ hn', rangesScopedTypes,
        shiftVTys_rangesScoped_iff, Ty.shiftV_rangesScoped_iff,
        Eff.shiftV_rangesScoped_iff, and_assoc]

theorem Ty.foldFn_rangesScoped_iff (nr : Nat) (t : Tel) :
    (Ty.foldFn t).RangesScoped nr ↔ t.RangesScoped nr := by
  classical
  by_cases h : ∃ f : FnView, f.toTel = t
  · obtain ⟨f, rfl⟩ := h
    rw [Ty.foldFn_toTel]
    exact (Ty.toTel_rangesScoped_iff nr f.names f.params f.result f.effect f.names_wf).symm
  · rw [Ty.foldFn_no_view h]
    rfl

theorem Ty.core_rangesScoped_iff (nr : Nat) (a : Ty) :
    a.core.RangesScoped nr ↔ a.RangesScoped nr := by
  cases a <;> try rfl
  case refined a q => exact Ty.core_rangesScoped_iff nr a

theorem Ty.refineNorm_rangesScoped_iff (nr : Nat) (a : Ty) (q : Pred) :
    (a.refineNorm q).RangesScoped nr ↔ a.RangesScoped nr := by
  unfold Ty.refineNorm
  generalize a.refinementPredicates ++ q.conjuncts = ps
  cases ps <;> exact Ty.core_rangesScoped_iff nr a

mutual
  theorem Ty.norm_rangesScoped {nr : Nat} (a : Ty) (h : a.RangesScoped nr) :
      a.norm.RangesScoped nr := by
    cases a <;> simp only [Ty.norm, Ty.RangesScoped] at h ⊢
    all_goals first
      | trivial
      | exact Ty.norm_rangesScoped _ h
      | exact normTys_rangesScoped _ h
      | skip
    case refined a q =>
      exact (Ty.refineNorm_rangesScoped_iff nr a.norm q).mpr (Ty.norm_rangesScoped a h)
    case dependentFn t =>
      exact (Ty.foldFn_rangesScoped_iff nr (Tel.norm t)).mpr (Tel.norm_rangesScoped t h)
    case fn ns ps r e => exact ⟨normTys_rangesScoped ps h.1,
      Ty.norm_rangesScoped r h.2.1, Eff.norm_rangesScoped e h.2.2⟩
    case cont a b e => exact ⟨Ty.norm_rangesScoped a h.1,
      Ty.norm_rangesScoped b h.2.1, Eff.norm_rangesScoped e h.2.2⟩
    case map a b => exact ⟨Ty.norm_rangesScoped a h.1, Ty.norm_rangesScoped b h.2⟩
  theorem normTys_rangesScoped {nr : Nat} (as : List Ty) (h : rangesScopedTypes nr as) :
      rangesScopedTypes nr (Ty.normTys as) := by
    cases as with
    | nil => trivial
    | cons a as => exact ⟨Ty.norm_rangesScoped a h.1, normTys_rangesScoped as h.2⟩
  theorem Eff.norm_rangesScoped {nr : Nat} (e : Eff) (h : e.RangesScoped nr) :
      (Eff.norm e).RangesScoped nr := by
    cases e with
    | mk atoms fs =>
      refine ⟨h.1, rangesScopedTypes_iff.mpr ?_⟩
      intro a ha
      exact rangesScopedTypes_iff.mp (normTys_rangesScoped fs h.2) a
        (Order.mem_sortUnique.mp ha)
  theorem Tel.norm_rangesScoped {nr : Nat} (t : Tel) (h : t.RangesScoped nr) :
      (Tel.norm t).RangesScoped nr := by
    cases t with
    | done r e => exact ⟨Ty.norm_rangesScoped r h.1, Eff.norm_rangesScoped e h.2⟩
    | param n a t => exact ⟨Ty.norm_rangesScoped a h.1, Tel.norm_rangesScoped t h.2⟩
end

mutual
  theorem shiftTypes_rangesScoped_iff (nr : Nat) (a : Ty) (k c : Nat) :
      (shiftTypes k c a).RangesScoped nr ↔ a.RangesScoped nr := by
    cases a <;> simp only [shiftTypes, Ty.RangesScoped, shiftTypes_rangesScoped_iff,
      shiftTypesList_rangesScoped_iff, shiftRowsTypes_rangesScoped_iff,
      shiftTelTypes_rangesScoped_iff]
  theorem shiftTypesList_rangesScoped_iff (nr : Nat) (as : List Ty) (k c : Nat) :
      rangesScopedTypes nr (shiftTypesList k c as) ↔ rangesScopedTypes nr as := by
    cases as <;> simp only [shiftTypesList, rangesScopedTypes,
      shiftTypes_rangesScoped_iff, shiftTypesList_rangesScoped_iff]
  theorem shiftRowsTypes_rangesScoped_iff (nr : Nat) (e : Eff) (k c : Nat) :
      (shiftRowsTypes k c e).RangesScoped nr ↔ e.RangesScoped nr := by
    cases e
    simp only [shiftRowsTypes, Eff.RangesScoped, shiftTypesList_rangesScoped_iff]
  theorem shiftTelTypes_rangesScoped_iff (nr : Nat) (t : Tel) (k c : Nat) :
      (shiftTelTypes k c t).RangesScoped nr ↔ t.RangesScoped nr := by
    cases t <;> simp only [shiftTelTypes, Tel.RangesScoped,
      shiftTypes_rangesScoped_iff, shiftRowsTypes_rangesScoped_iff,
      shiftTelTypes_rangesScoped_iff]
end

/- 一般の値の環境にしておくと、依存列の束縛を越えた upValues にも同じ証明を使える。 -/
mutual
  theorem Ty.rawBindValues_rangesScoped_iff (nr : Nat) (a : Ty)
      (vs : Nat → Option Term) :
      (a.rawBind ⟨Ty.tvar, [], [], vs⟩).RangesScoped nr ↔ a.RangesScoped nr := by
    cases a <;> simp only [Ty.rawBind, Ty.RangesScoped, RangeIx.inst_nil, rawApply,
      Ty.rawBindValues_rangesScoped_iff, rawBindValueTys_rangesScoped_iff,
      Eff.rawBindValues_rangesScoped_iff, Tel.rawBindValues_rangesScoped_iff]
  theorem rawBindValueTys_rangesScoped_iff (nr : Nat) (as : List Ty)
      (vs : Nat → Option Term) :
      rangesScopedTypes nr (rawBindTys ⟨Ty.tvar, [], [], vs⟩ as) ↔ rangesScopedTypes nr as := by
    cases as <;> simp only [rawBindTys, rangesScopedTypes,
      Ty.rawBindValues_rangesScoped_iff, rawBindValueTys_rangesScoped_iff]
  theorem Eff.rawBindValues_rangesScoped_iff (nr : Nat) (e : Eff)
      (vs : Nat → Option Term) :
      (Eff.rawBind ⟨Ty.tvar, [], [], vs⟩ e).RangesScoped nr ↔ e.RangesScoped nr := by
    cases e
    simp only [Eff.rawBind, instAtoms_nil, substAtoms_nil, rowFails, List.length_nil,
      List.range_zero, List.filter_nil, List.flatMap_nil, List.append_nil,
      Eff.RangesScoped, rawBindValueTys_rangesScoped_iff]
  theorem Tel.rawBindValues_rangesScoped_iff (nr : Nat) (t : Tel)
      (vs : Nat → Option Term) :
      (Tel.rawBind ⟨Ty.tvar, [], [], vs⟩ t).RangesScoped nr ↔ t.RangesScoped nr := by
    cases t <;> simp only [Tel.rawBind, SubstEnv.up, Ty.shiftV, List.map_nil, Tel.RangesScoped,
      Ty.rawBindValues_rangesScoped_iff, Eff.rawBindValues_rangesScoped_iff,
      Tel.rawBindValues_rangesScoped_iff]
end

/-- 項の改名に用いる rawBind も範囲添字を変えない。 -/
theorem renameTy_rangesScoped_iff (nr : Nat) (a : Ty) (ξ : Nat → Nat) :
    (renameTy ξ a).RangesScoped nr ↔ a.RangesScoped nr :=
  Ty.rawBindValues_rangesScoped_iff nr a _

theorem renameEff_rangesScoped_iff (nr : Nat) (e : Eff) (ξ : Nat → Nat) :
    (renameEff ξ e).RangesScoped nr ↔ e.RangesScoped nr :=
  Eff.rawBindValues_rangesScoped_iff nr e _

/-- 値代入の像には範囲閉性の前提は不要である。型の篩だけが像を読む。 -/
theorem substTyValues_rangesScoped {nr : Nat} (σ : Nat → Val) (a : Ty)
    (h : a.RangesScoped nr) : (substTyValues σ a).RangesScoped nr :=
  Ty.norm_rangesScoped _ ((Ty.rawBindValues_rangesScoped_iff nr a _).mpr h)

theorem substEffValues_rangesScoped {nr : Nat} (σ : Nat → Val) (e : Eff)
    (h : e.RangesScoped nr) : (substEffValues σ e).RangesScoped nr :=
  Eff.norm_rangesScoped _ ((Eff.rawBindValues_rangesScoped_iff nr e _).mpr h)

/-- 型適用は、像と引数にない範囲添字を作らない。 -/
theorem rawApply_rangesScoped {nr : Nat} (a : Ty) (as : List Ty)
    (h : a.RangesScoped nr) (hs : rangesScopedTypes nr as) :
    (rawApply a as).RangesScoped nr := by
  cases a <;> try exact h
  case tvar i => exact hs
  case refined a q => exact rawApply_rangesScoped a as h hs
  case ctor c =>
    cases c <;> cases as <;> simp_all [rawApply, Ty.RangesScoped, rangesScopedTypes]
    all_goals rename_i as; cases as <;> simp_all [Ty.RangesScoped, rangesScopedTypes]

/- 範囲の環境は空とし、型と行の像だけに範囲閉性を要求する。
   値の環境は任意なので、依存列の束縛を越えた環境にも再帰できる。 -/
mutual
  theorem Ty.rawBind_rangesScoped {nr : Nat} (θ : SubstEnv) (a : Ty)
      (h : a.RangesScoped nr) (hr : θ.ranges = [])
      (ht : ∀ i, (θ.types i).RangesScoped nr)
      (he : ∀ e ∈ θ.rows, e.RangesScoped nr) :
      (a.rawBind θ).RangesScoped nr := by
    cases a <;> simp only [Ty.RangesScoped] at h <;>
      simp only [Ty.rawBind, hr, RangeIx.inst_nil, Ty.RangesScoped]
    all_goals first
      | trivial
      | exact Ty.rawBind_rangesScoped θ _ h hr ht he
      | exact rawBindTys_rangesScoped θ _ h hr ht he
      | exact Tel.rawBind_rangesScoped θ _ h hr ht he
      | skip
    case tvar i => exact ht i
    case fn ns ps r e => exact ⟨rawBindTys_rangesScoped θ ps h.1 hr ht he,
      Ty.rawBind_rangesScoped θ r h.2.1 hr ht he,
      Eff.rawBind_rangesScoped θ e h.2.2 hr ht he⟩
    case cont a b e => exact ⟨Ty.rawBind_rangesScoped θ a h.1 hr ht he,
      Ty.rawBind_rangesScoped θ b h.2.1 hr ht he,
      Eff.rawBind_rangesScoped θ e h.2.2 hr ht he⟩
    case map a b => exact ⟨Ty.rawBind_rangesScoped θ a h.1 hr ht he,
      Ty.rawBind_rangesScoped θ b h.2 hr ht he⟩
    case tapp i as =>
      exact rawApply_rangesScoped _ _ (ht i) (rawBindTys_rangesScoped θ as h hr ht he)
  theorem rawBindTys_rangesScoped {nr : Nat} (θ : SubstEnv) (as : List Ty)
      (h : rangesScopedTypes nr as) (hr : θ.ranges = [])
      (ht : ∀ i, (θ.types i).RangesScoped nr)
      (he : ∀ e ∈ θ.rows, e.RangesScoped nr) :
      rangesScopedTypes nr (rawBindTys θ as) := by
    cases as with
    | nil => trivial
    | cons a as => exact ⟨Ty.rawBind_rangesScoped θ a h.1 hr ht he,
      rawBindTys_rangesScoped θ as h.2 hr ht he⟩
  theorem Eff.rawBind_rangesScoped {nr : Nat} (θ : SubstEnv) (e : Eff)
      (h : e.RangesScoped nr) (hr : θ.ranges = [])
      (ht : ∀ i, (θ.types i).RangesScoped nr)
      (he : ∀ e ∈ θ.rows, e.RangesScoped nr) :
      (Eff.rawBind θ e).RangesScoped nr := by
    cases e with
    | mk atoms fs =>
      simp only [Eff.rawBind, hr, instAtoms_nil, Eff.RangesScoped]
      refine ⟨?_, rangesScopedTypes_iff.mpr ?_⟩
      · intro name ix hx
        rcases (Eff.mem_substAtoms θ.rows (.mk atoms []) (.name name ix)).mp hx with
          hx | ⟨i, f, hf, _, hx⟩
        · exact h.1 name ix hx
        · cases f with
          | mk bs gs => exact (he _ (List.mem_of_getElem? hf)).1 name ix hx
      · intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · exact rangesScopedTypes_iff.mp (rawBindTys_rangesScoped θ fs h.2 hr ht he) a ha
        · obtain ⟨i, f, hf, _, ha⟩ := Eff.mem_rowFails.mp ha
          cases f with
          | mk bs gs =>
            exact rangesScopedTypes_iff.mp (he _ (List.mem_of_getElem? hf)).2 a ha
  theorem Tel.rawBind_rangesScoped {nr : Nat} (θ : SubstEnv) (t : Tel)
      (h : t.RangesScoped nr) (hr : θ.ranges = [])
      (ht : ∀ i, (θ.types i).RangesScoped nr)
      (he : ∀ e ∈ θ.rows, e.RangesScoped nr) :
      (Tel.rawBind θ t).RangesScoped nr := by
    cases t with
    | done a e => exact ⟨Ty.rawBind_rangesScoped θ a h.1 hr ht he,
      Eff.rawBind_rangesScoped θ e h.2 hr ht he⟩
    | param n a t =>
      refine ⟨Ty.rawBind_rangesScoped θ a h.1 hr ht he,
        Tel.rawBind_rangesScoped θ.up t h.2 (by simpa only [SubstEnv.up_ranges] using hr)
          (fun i => (Ty.shiftV_rangesScoped_iff nr _ 1 0).mpr (ht i)) ?_⟩
      intro e hm
      change e ∈ θ.rows.map (Eff.shiftV 1 0) at hm
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hm
      exact (Eff.shiftV_rangesScoped_iff nr f 1 0).mpr (he f hf)
end

/-- 有限列による型・行の代入環境は、範囲閉性を保つ像だけを持つ。 -/
theorem typeEnvAt_rangesScoped {nr : Nat} (c : Nat) (ts : List Ty) (es : List Eff)
    (ht : ∀ a ∈ ts, a.RangesScoped nr) (he : ∀ e ∈ es, e.RangesScoped nr) :
    (∀ i, ((typeEnvAt c ts es).types i).RangesScoped nr) ∧
      (∀ e ∈ (typeEnvAt c ts es).rows, e.RangesScoped nr) := by
  constructor
  · intro i
    simp only [typeEnvAt]
    split
    · trivial
    · split
      · apply (shiftTypes_rangesScoped_iff nr _ c 0).mpr
        cases hi : ts[i-c]? with
        | none => trivial
        | some a => exact ht a (List.mem_of_getElem? hi)
      · trivial
  · intro e hm
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hm
    exact (shiftRowsTypes_rangesScoped_iff nr f c 0).mpr (he f hf)

/-- 上位の substAt の定義に依存せず、同じ型代入の結果を述べる。 -/
theorem Ty.bind_typeEnvAt_rangesScoped {nr : Nat} (c : Nat) (ts : List Ty) (es : List Eff)
    (a : Ty) (h : a.RangesScoped nr)
    (ht : ∀ t ∈ ts, t.RangesScoped nr) (he : ∀ e ∈ es, e.RangesScoped nr) :
    (a.bind (typeEnvAt c ts es)).RangesScoped nr := by
  obtain ⟨ht', he'⟩ := typeEnvAt_rangesScoped c ts es ht he
  exact Ty.norm_rangesScoped _ (Ty.rawBind_rangesScoped _ a h rfl ht' he')

theorem Eff.bind_typeEnvAt_rangesScoped {nr : Nat} (c : Nat) (ts : List Ty) (es : List Eff)
    (e : Eff) (h : e.RangesScoped nr)
    (ht : ∀ t ∈ ts, t.RangesScoped nr) (he : ∀ e ∈ es, e.RangesScoped nr) :
    (Eff.bind (typeEnvAt c ts es) e).RangesScoped nr := by
  obtain ⟨ht', he'⟩ := typeEnvAt_rangesScoped c ts es ht he
  exact Eff.norm_rangesScoped _ (Eff.rawBind_rangesScoped _ e h rfl ht' he')

theorem Tel.bind_typeEnvAt_rangesScoped {nr : Nat} (c : Nat) (ts : List Ty) (es : List Eff)
    (t : Tel) (h : t.RangesScoped nr)
    (ht : ∀ a ∈ ts, a.RangesScoped nr) (he : ∀ e ∈ es, e.RangesScoped nr) :
    (Tel.bind (typeEnvAt c ts es) t).RangesScoped nr := by
  obtain ⟨ht', he'⟩ := typeEnvAt_rangesScoped c ts es ht he
  exact Tel.norm_rangesScoped _ (Tel.rawBind_rangesScoped _ t h rfl ht' he')

end
end Benitoite.Release.Refinement
