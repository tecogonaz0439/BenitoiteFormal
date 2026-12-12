import Benitoite.Release.Refinement.Surface.CheckSoundSupport

/-! 呼出しの値の並べ替えと、部分適用で作る束縛型の有限支持。 -/
namespace Benitoite.Release.Refinement.Surface.Check
open CheckArguments

private theorem values_support_members {s vs} (hv : ∀ v ∈ vs, ValueSupport s v) : ValuesSupport s vs := by
  induction vs with
  | nil => trivial
  | cons v vs ih => exact ⟨hv v (by simp), ih (fun w hw => hv w (by simp [hw]))⟩

private theorem fieldAt_support {s positions vs fallback} (hv : ValuesSupport s vs) (hf : ValueSupport s fallback)
    (i : Nat) : ValueSupport s ((fieldAt i positions vs).getD fallback) := by
  induction positions generalizing vs with
  | nil => exact hf
  | cons j js ih =>
    cases vs with
    | nil => exact hf
    | cons v vs =>
      simp only [fieldAt]
      split
      · exact hv.1
      · exact ih hv.2

/-- 未指定の欄の値も含めて、並べ替えは値に現れる型の有限支持を保つ。 -/
theorem recordFields_support {s n positions vs fallback} (hv : ValuesSupport s vs) (hf : ValueSupport s fallback) :
    ValuesSupport s (recordFields n positions vs fallback) := by
  apply values_support_members
  intro v hm
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm
  exact fieldAt_support hv hf i


mutual
  /-- 欄の位置で直接に値へ写るソースは、その値に現れる型の有限支持を保つ。 -/
  theorem source_fieldValueOf_support {q e v} (hs : ExprSupport q e)
      (hv : e.fieldValueOf? = some v) : ValueSupport q.formation.atoms v := by
    cases e with
    | paren e =>
      simp only [Expr.fieldValueOf?] at hv
      exact source_fieldValueOf_support
        (by simpa only [ExprSupport, CheckSource.ExprSupport] using hs) hv
    | conCall c ts args =>
      simp only [Expr.fieldValueOf?, Option.map_eq_some_iff] at hv
      obtain ⟨vs, hvs, rfl⟩ := hv
      simp only [ExprSupport, CheckSource.ExprSupport] at hs
      exact ⟨hs.1, source_fieldValues_support hs.2 hvs⟩
    | record c ts positions args =>
      simp only [Expr.fieldValueOf?, Option.map_eq_some_iff] at hv
      obtain ⟨vs, hvs, rfl⟩ := hv
      simp only [ExprSupport, CheckSource.ExprSupport] at hs
      exact ⟨hs.1, recordFields_support (source_fieldValues_support hs.2 hvs) trivial⟩
    | list a es =>
      simp only [Expr.fieldValueOf?, Option.map_eq_some_iff] at hv
      obtain ⟨vs, hvs, rfl⟩ := hv
      have hs' := hs
      simp only [ExprSupport, CheckSource.ExprSupport] at hs'
      exact source_elementValues_support hs'.2 hvs
    | _ =>
      simp only [Expr.fieldValueOf?] at hv <;> cases hv <;>
        first | trivial | exact hs | exact ⟨hs, trivial⟩
  termination_by structural e

  theorem source_fieldValues_support {q es vs} (hs : ExprsSupport q es)
      (hv : es.fieldValues? = some vs) : ValuesSupport q.formation.atoms vs := by
    cases es with
    | nil => cases hv; trivial
    | cons e es =>
      cases he : e.fieldValueOf? with
      | none => simp [Exprs.fieldValues?, he] at hv
      | some v =>
        cases hr : es.fieldValues? with
        | none => simp [Exprs.fieldValues?, he, hr] at hv
        | some rest =>
          simp [Exprs.fieldValues?, he, hr] at hv
          subst hv
          exact ⟨source_fieldValueOf_support hs.1 he, source_fieldValues_support hs.2 hr⟩
  termination_by structural es

  theorem source_elementValues_support {q es vs} (hs : ExprsSupport q es) (hv : es.elementValues? = some vs) :
      ValuesSupport q.formation.atoms vs := by
    cases es with
    | nil => cases hv; trivial
    | cons e es =>
      cases he : e.valueOf? with
      | none => simp [Exprs.elementValues?, he] at hv
      | some v =>
        cases hrest : es.elementValues? with
        | none => simp [Exprs.elementValues?, he, hrest] at hv
        | some rest =>
          simp [Exprs.elementValues?, he, hrest] at hv
          subst vs
          exact ⟨source_fieldValueOf_support hs.1 (Expr.fieldValueOf_of_valueOf he),
            source_elementValues_support hs.2 hrest⟩
  termination_by structural es
end

/-- 直接に値へ写るソースは、その値に現れる型の有限支持を保つ。 -/
theorem source_value_support {q e v} (hs : ExprSupport q e) (hv : e.valueOf? = some v) :
    ValueSupport q.formation.atoms v :=
  source_fieldValueOf_support hs (Expr.fieldValueOf_of_valueOf hv)


/-- 引数の位置の値も、元の式の型の有限支持を保つ。 -/
theorem source_argValue_support {q e v} (hs : ExprSupport q e) (hv : e.argValueOf? = some v) :
    ValueSupport q.formation.atoms v := by
  cases e
  case paren e =>
    simp only [Expr.argValueOf?] at hv
    exact source_argValue_support (by simpa only [ExprSupport, CheckSource.ExprSupport] using hs) hv
  case list a es =>
    simp only [Expr.argValueOf?, Option.map_eq_some_iff] at hv
    obtain ⟨vs, hvs, rfl⟩ := hv
    simp only [ExprSupport, CheckSource.ExprSupport] at hs
    exact source_elementValues_support hs.2 hvs
  case conCall => simp [Expr.argValueOf?] at hv
  case record => simp [Expr.argValueOf?] at hv
  all_goals exact source_value_support hs (by simpa only [Expr.argValueOf?] using hv)
termination_by structural e

theorem source_values_support {q args vs} (hs : ExprsSupport q args) (hv : args.values? = some vs) :
    ValuesSupport q.formation.atoms vs := by
  cases args with
  | nil => cases hv; trivial
  | cons e es =>
    cases he : e.argValueOf? with
    | none => simp [Exprs.values_nil, Exprs.values_cons, he] at hv
    | some v =>
      cases hrest : es.values? with
      | none => simp [Exprs.values_nil, Exprs.values_cons, he, hrest] at hv
      | some rest =>
        simp [Exprs.values_nil, Exprs.values_cons, he, hrest] at hv
        subst vs
        exact ⟨source_argValue_support hs.1 he, source_values_support hs.2 hrest⟩
termination_by structural args

theorem value_support_member {s vs v} (hv : ValuesSupport s vs) (hm : v ∈ vs) : ValueSupport s v := by
  induction vs with
  | nil => cases hm
  | cons w ws ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hv.1
    · exact ih hv.2 hm

theorem holeTypes_support {q args} (h : HolesSupport q args) :
    Ty.SupportList (· ∈ q.formation.atoms) args.holeTypes := by
  cases args with
  | nil => trivial
  | expr label pos e rest => exact holeTypes_support (args := rest) h.2
  | hole label pos a rest => exact ⟨h.1, holeTypes_support (args := rest) h.2⟩

/-- 穴の値と固定の式の値は、どちらも局所の変数を指す。 -/
theorem argVals_support (s : List Atom) (args : HoleArgs) (n : Nat) :
    ValuesSupport s (args.argVals n) := by
  cases args with
  | nil => trivial
  | expr label pos e rest | hole label pos a rest => exact ⟨trivial, argVals_support s rest n⟩

theorem signatureTel_support {s : List Atom} {ps r e} (hp : Ty.SupportList (· ∈ s) ps)
    (hr : r.Support (· ∈ s)) (he : e.Support (· ∈ s)) (ns : List String) :
    (signatureTel ns ps r e).Support (· ∈ s) := by
  induction ns generalizing ps with
  | nil => exact ⟨hr, he⟩
  | cons name ns ih =>
    cases ps with
    | nil => exact ⟨hr, he⟩
    | cons a ps => exact ⟨hp.1, ih hp.2⟩

theorem outerParams_support {s : List Atom} {ps} (hp : Ty.SupportList (· ∈ s) ps) (k : Nat) :
    Ty.SupportList (· ∈ s) (outerParams ps k) := by
  induction ps generalizing k with
  | nil => trivial
  | cons a ps ih => exact ⟨(Ty.support_renameValues_iff _ _ _).mpr hp.1, ih hp.2 (k + 1)⟩

theorem lambdaTy_support {s : List Atom} {ps r e} (hp : Ty.SupportList (· ∈ s) ps)
    (hr : r.Support (· ∈ s)) (he : e.Support (· ∈ s)) (ns : List String) :
    (lambdaTy ns ps r e).Support (· ∈ s) := by
  unfold lambdaTy
  split
  · exact ⟨outerParams_support hp 0, (Ty.support_renameValues_iff _ _ _).mpr hr,
      (Eff.support_renameValues_iff _ _ _).mpr he⟩
  · exact signatureTel_support hp hr he ns

mutual
  theorem value_shift_support {s v} (h : ValueSupport s v) (k : Nat) :
      ValueSupport s (v.rename (· + k)) := by
    cases v <;> try trivial
    case list vs => exact values_shift_support h k
    case super v cl => exact value_shift_support (v := v) h k
    case con i ts vs | dict i ts vs =>
      refine ⟨?_, values_shift_support h.2 k⟩
      apply Ty.SupportList.iff.mpr
      intro a ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      have hi : shiftIndex k 0 = (· + k) := by funext j; simp [shiftIndex]
      rw [← hi, ← Ty.shiftV_eq_renameTy]
      exact type_shift_support (Ty.SupportList.iff.mp h.1 b hb) k 0
  termination_by sizeOf v
  decreasing_by all_goals subst_vars <;> simp_wf <;> omega

  theorem values_shift_support {s vs} (h : ValuesSupport s vs) (k : Nat) :
      ValuesSupport s (Val.renameList (· + k) vs) := by
    cases vs with
    | nil => trivial
    | cons v vs => exact ⟨value_shift_support (v := v) h.1 k, values_shift_support (vs := vs) h.2 k⟩
  termination_by sizeOf vs
  decreasing_by all_goals subst_vars <;> simp_wf <;> omega
end

/-- 評価しない値は最後の値列の検査へ保持する。評価する式の支持も失わない。 -/
theorem source_evaluated_support {q args} (hs : ExprsSupport q args) : ExprsSupport q args.evaluated := by
  cases args with
  | nil => trivial
  | cons e es =>
    have ih := source_evaluated_support hs.2
    cases he : e.argValueOf? <;> simp_all [CheckSource.ExprsSupport]
termination_by structural args

theorem source_argValues_support {q args} (hs : ExprsSupport q args) (k : Nat) :
    ValuesSupport q.formation.atoms (argValues k args.argPlan) := by
  cases args with
  | nil => trivial
  | cons e es =>
    cases he : e.argValueOf? with
    | none =>
      simp only [Exprs.argPlan, he, argValues]
      exact ⟨trivial, source_argValues_support hs.2 k⟩
    | some v =>
      simp only [Exprs.argPlan, he, argValues]
      exact ⟨value_shift_support (source_argValue_support hs.1 he) k, source_argValues_support hs.2 k⟩
termination_by structural args

end Benitoite.Release.Refinement.Surface.Check
