import Benitoite.Release.Refinement.RangeScopeAlgebra
import Benitoite.Release.Refinement.RangeScopedCodeBase

/-! # 範囲の添字を保つ項の注釈の正規化

範囲の恒等写像でも mapRangesN は、写像が辿る型・行の注釈を正規化する。
実行時閉包や保持要求の保存領域は、既存の写像と同じく固定する。
空の範囲具体化は従来どおり恒等であり、この操作とは区別する。
型付けの保存はここでは扱わない。
-/
namespace Benitoite.Release.Refinement
noncomputable section

/-- 範囲の添字を変えず、値の範囲写像が辿る型・行の注釈を正規化する。 -/
def Val.normAnnotations (v : Val) : Val := v.mapRangesN RangeIx.rvar

/-- 範囲の添字を変えず、計算の範囲写像が辿る型・行の注釈を正規化する。 -/
def Comp.normAnnotations (m : Comp) : Comp := m.mapRangesN RangeIx.rvar

theorem Ty.mapRanges_rvar (a : Ty) : a.mapRanges RangeIx.rvar = a.norm := by
  simp only [Ty.mapRanges, Ty.rawMapRanges_id]

theorem Eff.mapRanges_rvar (e : Eff) : e.mapRanges RangeIx.rvar = e.norm := by
  simp only [Eff.mapRanges, Eff.rawMapRanges_id]

theorem Tel.mapRanges_rvar (t : Tel) : t.mapRanges RangeIx.rvar = t.norm := by
  simp only [Tel.mapRanges, Tel.rawMapRanges_id]

theorem Ty.mapRanges_rvar_fun : Ty.mapRanges RangeIx.rvar = Ty.norm :=
  funext Ty.mapRanges_rvar

theorem Eff.mapRanges_rvar_fun : Eff.mapRanges RangeIx.rvar = Eff.norm :=
  funext Eff.mapRanges_rvar

theorem BuilderKind.mapRangesN_rvar (k : BuilderKind) :
    k.mapRangesN RangeIx.rvar = k.norm := by
  cases k <;> simp only [BuilderKind.mapRangesN, BuilderKind.norm, Ty.mapRanges_rvar]

private theorem kind_normalize_twice (k : BuilderKind) :
    (k.mapRangesN RangeIx.rvar).mapRangesN RangeIx.rvar = k.mapRangesN RangeIx.rvar := by
  cases k <;> simp only [BuilderKind.mapRangesN, Ty.mapRanges_rvar, Ty.norm_idem]

mutual
  private theorem normalize_value_twice (v : Val) :
      (v.mapRangesN RangeIx.rvar).mapRangesN RangeIx.rvar = v.mapRangesN RangeIx.rvar := by
    cases v <;> simp only [Val.mapRangesN, Ty.mapRanges_rvar_fun, Eff.mapRanges_rvar_fun,
      Tel.mapRanges_rvar, List.map_map, Function.comp_def, Ty.norm_idem, Eff.norm_idem,
      Tel.norm_idem, mapIx_id_fun, List.map_id, normalize_value_twice, normalize_values_twice,
      normalize_comp_twice]
  termination_by structural v

  private theorem normalize_values_twice (vs : List Val) :
      Val.mapRangesListN RangeIx.rvar (Val.mapRangesListN RangeIx.rvar vs) =
        Val.mapRangesListN RangeIx.rvar vs := by
    cases vs <;> simp only [Val.mapRangesListN, normalize_value_twice, normalize_values_twice]
  termination_by structural vs

  private theorem normalize_comp_twice (m : Comp) :
      (m.mapRangesN RangeIx.rvar).mapRangesN RangeIx.rvar = m.mapRangesN RangeIx.rvar := by
    cases m with
    | checkAt k o sh bs p v ix =>
      cases bs <;> simp only [Comp.mapRangesN, Ty.mapRanges_rvar, Ty.norm_idem,
        normalize_value_twice, mapIx_id]
    | _ => simp only [Comp.mapRangesN, kind_normalize_twice, normalize_value_twice,
        normalize_values_twice, normalize_comp_twice, normalize_arms_twice,
        normalize_clauses_twice, Ty.mapRanges_rvar_fun, Eff.mapRanges_rvar_fun,
        List.map_map, Function.comp_def, Ty.norm_idem, Eff.norm_idem, mapIx_id_fun, List.map_id]
  termination_by structural m

  private theorem normalize_arms_twice (arms : List Arm) :
      Arm.mapRangesListN RangeIx.rvar (Arm.mapRangesListN RangeIx.rvar arms) =
        Arm.mapRangesListN RangeIx.rvar arms := by
    cases arms with
    | nil => rfl
    | cons arm arms =>
      cases arm with
      | mk alts guard body =>
        cases guard <;> simp only [Arm.mapRangesListN, normalize_comp_twice, normalize_arms_twice]
  termination_by structural arms

  private theorem normalize_clauses_twice (cs : List Clause) :
      Clause.mapRangesListN RangeIx.rvar (Clause.mapRangesListN RangeIx.rvar cs) =
        Clause.mapRangesListN RangeIx.rvar cs := by
    cases cs with
    | nil => rfl
    | cons cl cs =>
      cases cl <;> simp only [Clause.mapRangesListN, liftRanges_rvar,
        normalize_comp_twice, normalize_clauses_twice, Ty.mapRanges_rvar, Ty.norm_idem]
  termination_by structural cs
end

theorem Val.normAnnotations_idem (v : Val) :
    v.normAnnotations.normAnnotations = v.normAnnotations := normalize_value_twice v

theorem Comp.normAnnotations_idem (m : Comp) :
    m.normAnnotations.normAnnotations = m.normAnnotations := normalize_comp_twice m

/-- 注釈の正規化で、値を観測する項は変わらない。 -/
theorem Val.toTerm?_normAnnotations (v : Val) :
    v.normAnnotations.toTerm? = v.toTerm? := v.toTerm?_mapRangesN RangeIx.rvar

/-- 範囲について閉じた値の非空具体化は、注釈の正規化と一致する。 -/
theorem Val.RangesScoped.instR_eq_normAnnotations {v : Val} (h : v.RangesScoped 0)
    {rs : List RangeExpr} (hne : rs ≠ []) : v.instR rs = v.normAnnotations := by
  cases rs with
  | nil => exact (hne rfl).elim
  | cons r rs =>
    exact Val.RangesScoped.mapRangesN_congr v h (rangeAt 0 (r :: rs)) RangeIx.rvar
      (by intro i hi; omega)

/-- 節の束縛の下も含め、範囲について閉じた計算の非空具体化は注釈の正規化に等しい。 -/
theorem Comp.RangesScoped.instR_eq_normAnnotations {m : Comp} (h : m.RangesScoped 0)
    {rs : List RangeExpr} (hne : rs ≠ []) : m.instR rs = m.normAnnotations := by
  cases rs with
  | nil => exact (hne rfl).elim
  | cons r rs =>
    exact Comp.RangesScoped.mapRangesN_congr m h (rangeAt 0 (r :: rs)) RangeIx.rvar
      (by intro i hi; omega)

private theorem normalize_types_scope {nr : Nat} (as : List Ty)
    (h : ∀ a ∈ as, a.RangesScoped nr) : ∀ a ∈ as.map Ty.norm, a.RangesScoped nr := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact Ty.norm_rangesScoped b (h b hb)

private theorem normalize_rows_scope {nr : Nat} (es : List Eff)
    (h : ∀ e ∈ es, e.RangesScoped nr) : ∀ e ∈ es.map Eff.norm, e.RangesScoped nr := by
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact Eff.norm_rangesScoped f (h f hf)

private theorem normalize_kind_scope {nr : Nat} (k : BuilderKind) (h : k.RangesScoped nr) :
    k.norm.RangesScoped nr := by
  cases k <;> first | exact Ty.norm_rangesScoped _ h | trivial

mutual
  theorem Val.RangesScoped.normAnnotations {nr : Nat} (v : Val) (h : v.RangesScoped nr) :
      v.normAnnotations.RangesScoped nr := by
    cases v <;> (try simp only [Val.RangesScoped] at h) <;>
      simp only [Val.normAnnotations,Val.mapRangesN,Val.RangesScoped,Ty.mapRanges_rvar_fun,Eff.mapRanges_rvar_fun,Tel.mapRanges_rvar,mapIx_id_fun,id_eq,List.map_id]
    all_goals first
      | exact h
      | exact normalize_types_scope _ h
      | exact ⟨normalize_types_scope _ h.1,normalize_rows_scope _ h.2.1,h.2.2⟩
      | exact ⟨normalize_types_scope _ h.1,Comp.RangesScoped.normAnnotations _ h.2⟩
      | exact ⟨Tel.norm_rangesScoped _ h.1,Comp.RangesScoped.normAnnotations _ h.2⟩
      | exact ⟨normalize_types_scope _ h.1,Val.rangesScopedList_normAnnotations _ h.2⟩
      | exact ⟨normalize_types_scope _ h.1,Val.rangesScopedList_normAnnotations _ h.2.1,h.2.2⟩
      | exact Val.rangesScopedList_normAnnotations _ h
      | exact ⟨normalize_types_scope _ h.1,h.2⟩
      | exact ⟨Ty.norm_rangesScoped _ h.1,Ty.norm_rangesScoped _ h.2⟩
      | exact ⟨Val.rangesScopedList_normAnnotations _ h.1,Val.rangesScopedList_normAnnotations _ h.2⟩
      | exact Val.RangesScoped.normAnnotations _ h
  termination_by structural v

  theorem Val.rangesScopedList_normAnnotations {nr : Nat} (vs : List Val) (h : Val.RangesScopedList nr vs) :
      Val.RangesScopedList nr (Val.mapRangesListN RangeIx.rvar vs) := by
    cases vs with
    | nil => trivial
    | cons v vs => exact ⟨Val.RangesScoped.normAnnotations v h.1,Val.rangesScopedList_normAnnotations vs h.2⟩
  termination_by structural vs

  theorem Comp.RangesScoped.normAnnotations {nr : Nat} (m : Comp) (h : m.RangesScoped nr) :
      m.normAnnotations.RangesScoped nr := by
    cases m
    case checkAt k o sh bs p v ix =>
      cases bs <;> simp only [Comp.normAnnotations,Comp.mapRangesN,Comp.RangesScoped,Ty.mapRanges_rvar,mapIx_id]
      all_goals exact ⟨Ty.norm_rangesScoped _ h.1,h.2.1,by first | trivial | exact Val.RangesScoped.normAnnotations _ h.2.2.1,
        Val.RangesScoped.normAnnotations _ h.2.2.2.1,Val.RangesScoped.normAnnotations _ h.2.2.2.2⟩
    all_goals simp only [Comp.RangesScoped] at h ⊢
    all_goals simp only [Comp.normAnnotations,Comp.mapRangesN,Comp.RangesScoped,BuilderKind.mapRangesN_rvar,
      Ty.mapRanges_rvar_fun,Eff.mapRanges_rvar_fun,mapIx_id_fun,id_eq,List.map_id]
    all_goals first
      | exact h
      | exact Val.RangesScoped.normAnnotations _ h
      | exact Comp.RangesScoped.normAnnotations _ h
      | exact ⟨normalize_kind_scope _ h.1,Comp.RangesScoped.normAnnotations _ h.2⟩
      | exact ⟨normalize_kind_scope _ h.1,Val.rangesScopedList_normAnnotations _ h.2⟩
      | exact ⟨Comp.RangesScoped.normAnnotations _ h.1,Comp.RangesScoped.normAnnotations _ h.2⟩
      | exact ⟨Val.RangesScoped.normAnnotations _ h.1,Val.rangesScopedList_normAnnotations _ h.2⟩
      | exact ⟨Val.RangesScoped.normAnnotations _ h.1,Comp.RangesScoped.normAnnotations _ h.2.1,Comp.RangesScoped.normAnnotations _ h.2.2⟩
      | exact ⟨Val.RangesScoped.normAnnotations _ h.1,Arm.rangesScopedList_normAnnotations _ h.2⟩
      | exact ⟨Val.RangesScoped.normAnnotations _ h.1,Comp.RangesScoped.normAnnotations _ h.2⟩
      | exact ⟨Comp.RangesScoped.normAnnotations _ h.1,Clause.rangesScopedList_normAnnotations _ h.2⟩
      | exact ⟨Val.RangesScoped.normAnnotations _ h.1,Val.RangesScoped.normAnnotations _ h.2⟩
      | exact ⟨normalize_types_scope _ h.1,Val.rangesScopedList_normAnnotations _ h.2⟩
      | exact ⟨normalize_types_scope _ h.1,Val.rangesScopedList_normAnnotations _ h.2.1,h.2.2⟩
      | exact ⟨Val.RangesScoped.normAnnotations _ h.1,normalize_types_scope _ h.2.1,normalize_rows_scope _ h.2.2.1,
          Val.rangesScopedList_normAnnotations _ h.2.2.2.1,h.2.2.2.2⟩
  termination_by structural m

  theorem Arm.rangesScopedList_normAnnotations {nr : Nat} (arms : List Arm) (h : Arm.RangesScopedList nr arms) :
      Arm.RangesScopedList nr (Arm.mapRangesListN RangeIx.rvar arms) := by
    cases arms with
    | nil => trivial
    | cons a arms => cases a with
      | mk alts guard body =>
        cases guard <;> exact ⟨by first | trivial | exact Comp.RangesScoped.normAnnotations _ h.1,
          Comp.RangesScoped.normAnnotations _ h.2.1,Arm.rangesScopedList_normAnnotations _ h.2.2⟩
  termination_by structural arms

  theorem Clause.rangesScopedList_normAnnotations {nr : Nat} (cs : List Clause) (h : Clause.RangesScopedList nr cs) :
      Clause.RangesScopedList nr (Clause.mapRangesListN RangeIx.rvar cs) := by
    cases cs with
    | nil => trivial
    | cons c cs =>
      cases c <;> simp only [Clause.mapRangesListN,liftRanges_rvar,Clause.RangesScopedList,Ty.mapRanges_rvar]
      · exact ⟨Comp.RangesScoped.normAnnotations _ h.1,Clause.rangesScopedList_normAnnotations _ h.2⟩
      · exact ⟨Ty.norm_rangesScoped _ h.1,Comp.RangesScoped.normAnnotations _ h.2.1,Clause.rangesScopedList_normAnnotations _ h.2.2⟩
  termination_by structural cs
end

theorem Val.RangesScoped.instR_closed {v : Val} (h : v.RangesScoped 0) (rs : List RangeExpr) :
    (v.instR rs).RangesScoped 0 := by
  cases rs with
  | nil => simpa only [Val.instR_nil] using h
  | cons r rs => rw [h.instR_eq_normAnnotations (by intro he; cases he)]; exact Val.RangesScoped.normAnnotations v h

end
end Benitoite.Release.Refinement
