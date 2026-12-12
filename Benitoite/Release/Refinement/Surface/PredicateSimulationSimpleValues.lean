import Benitoite.Release.Refinement.Surface.Desugar
import Benitoite.Release.Refinement.TypeShiftExchange
import Benitoite.Release.Refinement.Capture

/-! # 元の値の解析が返す構文の形 -/
namespace Benitoite.Release.Refinement.Surface.PredicateSimulation
noncomputable section

/-- 元のvalueOf?が直接返す値は、局所参照・定数・全引数がこの形である構成子とリストである。 -/
inductive SimpleValue : Val → Prop
  | var (index) : SimpleValue (.var index)
  | constant (value) : SimpleValue (.const value)
  | con {name types args} : (∀ value ∈ args, SimpleValue value) → SimpleValue (.con name types args)
  | list {args} : (∀ value ∈ args, SimpleValue value) → SimpleValue (.list args)

/-- ソース順の全引数が、元の値の解析で得られる形である。 -/
def SimpleValues (values : List Val) : Prop := ∀ value ∈ values, SimpleValue value

private theorem fieldAt_mem_of_some {positions : List Nat} {values : List Val} {i v}
    (h : fieldAt i positions values = some v) : v ∈ values := by
  induction positions generalizing values with
  | nil => cases h
  | cons p ps ih =>
    cases values with
    | nil => cases h
    | cons w ws =>
      simp only [fieldAt] at h
      split at h
      · cases h; exact .head _
      · exact List.mem_cons_of_mem _ (ih h)

mutual
  /-- 欄の位置の値の解析から、閉包本体を含まない構文の証拠を得る。 -/
  theorem SimpleValue.of_fieldValueOf {expression : Expr} {value}
      (found : expression.fieldValueOf? = some value) : SimpleValue value := by
    cases expression with
    | paren expression =>
      exact SimpleValue.of_fieldValueOf (by simpa only [Expr.fieldValueOf?] using found)
    | list _ es =>
      simp only [Expr.fieldValueOf?, Option.map_eq_some_iff] at found
      obtain ⟨vs, hvs, rfl⟩ := found
      exact .list (SimpleValues.of_elementValues hvs)
    | conCall _ _ args =>
      simp only [Expr.fieldValueOf?, Option.map_eq_some_iff] at found
      obtain ⟨vs, hvs, rfl⟩ := found
      exact .con (SimpleValues.of_fieldValues hvs)
    | record _ _ positions args =>
      simp only [Expr.fieldValueOf?, Option.map_eq_some_iff] at found
      obtain ⟨vs, hvs, rfl⟩ := found
      refine .con fun w hw => ?_
      simp only [recordFields, List.mem_range, List.mem_map] at hw
      obtain ⟨i, _, rfl⟩ := hw
      cases hfa : fieldAt i positions vs with
      | none =>
        simp only [hfa, Option.getD_none]
        exact .constant _
      | some v =>
        simp only [hfa, Option.getD_some]
        exact SimpleValues.of_fieldValues hvs v (fieldAt_mem_of_some hfa)
    | «local» i =>
      simp only [Expr.fieldValueOf?, Option.some.injEq] at found
      subst found
      exact .var _
    | literal l =>
      simp only [Expr.fieldValueOf?, Option.some.injEq] at found
      subst found
      exact .constant _
    | negInt n =>
      simp only [Expr.fieldValueOf?, Option.some.injEq] at found
      subst found
      exact .constant _
    | negFloat x =>
      simp only [Expr.fieldValueOf?, Option.some.injEq] at found
      subst found
      exact .constant _
    | negDecimal n scale =>
      simp only [Expr.fieldValueOf?, Option.some.injEq] at found
      subst found
      exact .constant _
    | negInteger8 n =>
      simp only [Expr.fieldValueOf?, Option.some.injEq] at found
      subst found
      exact .constant _
    | negInteger16 n =>
      simp only [Expr.fieldValueOf?, Option.some.injEq] at found
      subst found
      exact .constant _
    | negInteger32 n =>
      simp only [Expr.fieldValueOf?, Option.some.injEq] at found
      subst found
      exact .constant _
    | negFloat32 bits =>
      simp only [Expr.fieldValueOf?, Option.some.injEq] at found
      subst found
      exact .constant _
    | unit =>
      simp only [Expr.fieldValueOf?, Option.some.injEq] at found
      subst found
      exact .constant _
    | nullCon c ts =>
      simp only [Expr.fieldValueOf?, Option.some.injEq] at found
      subst found
      exact .con (fun _ hv => by cases hv)
    | _ => cases found
  termination_by structural expression

  /-- 欄の位置の引数列の解析から、閉包本体を含まない構文の証拠を得る。 -/
  theorem SimpleValues.of_fieldValues {expressions : Exprs} {values}
      (found : expressions.fieldValues? = some values) : SimpleValues values := by
    cases expressions with
    | nil =>
      simp only [Exprs.fieldValues?, Option.some.injEq] at found
      subst found
      intro _ hv
      cases hv
    | cons e es =>
      cases he : e.fieldValueOf? with
      | none => simp [Exprs.fieldValues?, he] at found
      | some v =>
        cases hr : es.fieldValues? with
        | none => simp [Exprs.fieldValues?, he, hr] at found
        | some rest =>
          simp only [Exprs.fieldValues?, he, hr, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
            Option.some.injEq] at found
          subst found
          intro w hw
          rcases List.mem_cons.mp hw with rfl | hw
          · exact SimpleValue.of_fieldValueOf he
          · exact SimpleValues.of_fieldValues hr w hw
  termination_by structural expressions

  /-- リストの要素の値の解析から、閉包本体を含まない構文の証拠を得る。 -/
  theorem SimpleValues.of_elementValues {expressions : Exprs} {values}
      (found : expressions.elementValues? = some values) : SimpleValues values := by
    cases expressions with
    | nil =>
      simp only [Exprs.elementValues?, Option.some.injEq] at found
      subst found
      intro _ hv
      cases hv
    | cons e es =>
      cases he : e.valueOf? with
      | none => simp [Exprs.elementValues?, he] at found
      | some v =>
        cases hr : es.elementValues? with
        | none => simp [Exprs.elementValues?, he, hr] at found
        | some rest =>
          simp only [Exprs.elementValues?, he, hr, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
            Option.some.injEq] at found
          subst found
          intro w hw
          rcases List.mem_cons.mp hw with rfl | hw
          · exact SimpleValue.of_fieldValueOf (Expr.fieldValueOf_of_valueOf he)
          · exact SimpleValues.of_elementValues hr w hw
  termination_by structural expressions
end

/-- 元の値の解析から、閉包本体を含まない構文の証拠を得る。 -/
theorem SimpleValue.of_valueOf {expression : Expr} {value} (found : expression.valueOf? = some value) :
    SimpleValue value :=
  SimpleValue.of_fieldValueOf (Expr.fieldValueOf_of_valueOf found)

private theorem mem_renameList {ξ : Nat → Nat} {vs : List Val} {w : Val}
    (hw : w ∈ Val.renameList ξ vs) : ∃ v ∈ vs, w = v.rename ξ := by
  induction vs with
  | nil => simp [Val.renameList] at hw
  | cons a vs ih =>
    simp only [Val.renameList, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact ⟨a, by simp, rfl⟩
    · obtain ⟨v, hv, rfl⟩ := ih hw
      exact ⟨v, by simp [hv], rfl⟩

private theorem mem_substTyAtList {c : Nat} {ts : List Ty} {es : List Eff} {vs : List Val} {w : Val}
    (hw : w ∈ Val.substTyAtList c ts es vs) : ∃ v ∈ vs, w = v.substTyAt c ts es := by
  induction vs with
  | nil => simp [Val.substTyAtList] at hw
  | cons a vs ih =>
    simp only [Val.substTyAtList, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact ⟨a, by simp, rfl⟩
    · obtain ⟨v, hv, rfl⟩ := ih hw
      exact ⟨v, by simp [hv], rfl⟩

private theorem mem_mapRangesListN {ρ : Nat → RangeIx} {vs : List Val} {w : Val}
    (hw : w ∈ Val.mapRangesListN ρ vs) : ∃ v ∈ vs, w = v.mapRangesN ρ := by
  induction vs with
  | nil => simp [Val.mapRangesListN] at hw
  | cons a vs ih =>
    simp only [Val.mapRangesListN, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact ⟨a, by simp, rfl⟩
    · obtain ⟨v, hv, rfl⟩ := ih hw
      exact ⟨v, by simp [hv], rfl⟩

private theorem mem_shiftEListAt {k c : Nat} {vs : List Val} {w : Val}
    (hw : w ∈ Val.shiftEListAt k c vs) : ∃ v ∈ vs, w = v.shiftEAt k c := by
  induction vs with
  | nil => simp [Val.shiftEListAt] at hw
  | cons a vs ih =>
    simp only [Val.shiftEListAt, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact ⟨a, by simp, rfl⟩
    · obtain ⟨v, hv, rfl⟩ := ih hw
      exact ⟨v, by simp [hv], rfl⟩

private theorem mem_substList {σ : Nat → Val} {vs : List Val} {w : Val} {ρ : Nat → LocalRef}
    (hw : w ∈ Val.substList σ vs ρ) : ∃ v ∈ vs, w = v.subst σ ρ := by
  induction vs with
  | nil => simp [Val.substList] at hw
  | cons a vs ih =>
    simp only [Val.substList, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact ⟨a, by simp, rfl⟩
    · obtain ⟨v, hv, rfl⟩ := ih hw
      exact ⟨v, by simp [hv], rfl⟩

/-- 改名は、この元の値の構文の形を保つ。 -/
theorem SimpleValue.rename {value} (simple : SimpleValue value) (rename : Nat → Nat) :
    SimpleValue (value.rename rename) := by
  induction simple with
  | var _ => exact .var _
  | constant _ => exact .constant _
  | con _ ih =>
    exact .con (fun w hw => by
      obtain ⟨v, hv, rfl⟩ := mem_renameList hw
      exact ih v hv)
  | list _ ih =>
    exact .list (fun w hw => by
      obtain ⟨v, hv, rfl⟩ := mem_renameList hw
      exact ih v hv)

/-- 型具体化は、この元の値の構文の形を保つ。 -/
theorem SimpleValue.substTy {value} (simple : SimpleValue value) (index : Nat) (types : List Ty) (effects : List Eff) :
    SimpleValue (value.substTyAt index types effects) := by
  induction simple with
  | var _ => exact .var _
  | constant _ => exact .constant _
  | con _ ih =>
    exact .con (fun w hw => by
      obtain ⟨v, hv, rfl⟩ := mem_substTyAtList hw
      exact ih v hv)
  | list _ ih =>
    exact .list (fun w hw => by
      obtain ⟨v, hv, rfl⟩ := mem_substTyAtList hw
      exact ih v hv)

/-- 範囲具体化は、この元の値の構文の形を保つ。 -/
theorem SimpleValue.mapRanges {value} (simple : SimpleValue value) (ranges : Nat → RangeIx) :
    SimpleValue (value.mapRangesN ranges) := by
  induction simple with
  | var _ => exact .var _
  | constant _ => exact .constant _
  | con _ ih =>
    exact .con (fun w hw => by
      obtain ⟨v, hv, rfl⟩ := mem_mapRangesListN hw
      exact ih v hv)
  | list _ ih =>
    exact .list (fun w hw => by
      obtain ⟨v, hv, rfl⟩ := mem_mapRangesListN hw
      exact ih v hv)

/-- 型変数の追加は、この元の値の構文の形を保つ。 -/
theorem SimpleValue.shiftE {value} (simple : SimpleValue value) (count cutoff : Nat) :
    SimpleValue (value.shiftEAt count cutoff) := by
  induction simple with
  | var _ => exact .var _
  | constant _ => exact .constant _
  | con _ ih =>
    exact .con (fun w hw => by
      obtain ⟨v, hv, rfl⟩ := mem_shiftEListAt hw
      exact ih v hv)
  | list _ ih =>
    exact .list (fun w hw => by
      obtain ⟨v, hv, rfl⟩ := mem_shiftEListAt hw
      exact ih v hv)

/-- 同じ形の値の置換像を使うと、元の値の構文の形を保つ。 -/
theorem SimpleValue.subst {value} (simple : SimpleValue value) (images : Nat → Val) (locals : Nat → LocalRef)
    (closed : ∀ index, SimpleValue (images index)) : SimpleValue (value.subst images locals) := by
  induction simple with
  | var index => exact closed index
  | constant _ => exact .constant _
  | con _ ih =>
    exact .con (fun w hw => by
      obtain ⟨v, hv, rfl⟩ := mem_substList hw
      exact ih v hv)
  | list _ ih =>
    exact .list (fun w hw => by
      obtain ⟨v, hv, rfl⟩ := mem_substList hw
      exact ih v hv)

/-- 束縛を越えた置換像も、局所参照と同じ形の値である。 -/
theorem simple_upSubst {images : Nat → Val} (simple : ∀ index, SimpleValue (images index)) (count index : Nat) :
    SimpleValue (upSubst count images index) := by
  unfold upSubst
  split
  · exact .var _
  · exact (simple _).rename _

/-- builderの実規則が使う置換像は、Unit又は局所参照である。 -/
theorem simple_builder_substitution (index : Nat) : SimpleValue (builderValueSubst index) := by
  cases index <;> first | exact .constant _ | exact .var _

private theorem simple_cons {value values} : SimpleValues (value :: values) ↔ SimpleValue value ∧ SimpleValues values := by
  simp only [SimpleValues, List.mem_cons, forall_eq_or_imp]

/-- 全引数の改名は、元の値の構文の形を保つ。 -/
theorem SimpleValues.rename {values} (simple : SimpleValues values) (rename : Nat → Nat) :
    SimpleValues (Val.renameList rename values) := by
  induction values with
  | nil => exact simple
  | cons value values ih =>
    obtain ⟨head, tail⟩ := simple_cons.mp simple
    exact simple_cons.mpr ⟨head.rename rename, ih tail⟩

/-- 全引数の型具体化は、元の値の構文の形を保つ。 -/
theorem SimpleValues.substTy {values} (simple : SimpleValues values) (index : Nat) (types : List Ty) (effects : List Eff) :
    SimpleValues (Val.substTyAtList index types effects values) := by
  induction values with
  | nil => exact simple
  | cons value values ih =>
    obtain ⟨head, tail⟩ := simple_cons.mp simple
    exact simple_cons.mpr ⟨head.substTy index types effects, ih tail⟩

/-- 全引数の範囲具体化は、元の値の構文の形を保つ。 -/
theorem SimpleValues.mapRanges {values} (simple : SimpleValues values) (ranges : Nat → RangeIx) :
    SimpleValues (Val.mapRangesListN ranges values) := by
  induction values with
  | nil => exact simple
  | cons value values ih =>
    obtain ⟨head, tail⟩ := simple_cons.mp simple
    exact simple_cons.mpr ⟨head.mapRanges ranges, ih tail⟩

/-- 全引数への型変数の追加は、元の値の構文の形を保つ。 -/
theorem SimpleValues.shiftE {values} (simple : SimpleValues values) (count cutoff : Nat) :
    SimpleValues (Val.shiftEListAt count cutoff values) := by
  induction values with
  | nil => exact simple
  | cons value values ih =>
    obtain ⟨head, tail⟩ := simple_cons.mp simple
    exact simple_cons.mpr ⟨head.shiftE count cutoff, ih tail⟩

/-- 全引数の値置換は、同じ形の置換像を使うと元の構文の形を保つ。 -/
theorem SimpleValues.subst {values} (simple : SimpleValues values) (images : Nat → Val) (locals : Nat → LocalRef)
    (closed : ∀ index, SimpleValue (images index)) : SimpleValues (Val.substList images values locals) := by
  induction values with
  | nil => exact simple
  | cons value values ih =>
    obtain ⟨head, tail⟩ := simple_cons.mp simple
    exact simple_cons.mpr ⟨head.subst images locals closed, ih tail⟩

end
end Benitoite.Release.Refinement.Surface.PredicateSimulation
