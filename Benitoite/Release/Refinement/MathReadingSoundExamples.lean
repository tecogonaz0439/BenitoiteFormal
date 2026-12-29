import Benitoite.Release.Refinement.MathReadingSound

/-!
# 結果の篩の行の成り立ちの例
-/
namespace Benitoite.Release.Refinement

/-! ## 結果の篩の行の成り立ちの例

上の形と、引数の最上位の篩だけを前提に置く形（`LogicDefs.ResultHoldsTopAt`。比べるためだけに置き、範囲の成り立ちには
使わない）を、三つの場合で比べる。最上位の篩だけの形は、(i) sort の合わない引数にも結果を求め、(ii) 結果の sort を
結論に含めず、(iii) 観測の無い型に具体化した多相の結果にも観測を求める。 -/

/-- 比べのための形: 引数の最上位の篩だけを前提に置き、結論は適用の観測の存在と結果の篩である（引数と結果の型を
読まず、型引数を sort の列で受ける）。 -/
def LogicDefs.ResultHoldsTopAt (L : LogicDefs) (ι : SymbolModel) (f : FunName)
    (τs : List (Option «Sort»)) (os : List (Option Observation)) : Prop :=
  ∀ d, L.lookup f = some d → τs.length = d.tparams → os.length = d.params.length →
    (∀ p ∈ d.argumentRefinements, p.interpret (ι.withTypeArgs τs) (ObservationEnvModel.ofArgs os) = true) →
    ∃ r, ι.apply (.defined f) τs os = some r ∧
      d.resultRefinement.interpret (ι.withTypeArgs τs) ((ObservationEnvModel.ofArgs os).withSelf (some r)) = true

namespace ResultHoldsExamples

/-- 結果の篩 `0 ≤ self`。 -/
def nonNeg : Pred := .le (.integer 0) (.var 0)

/-- `abs(x: Integer) -> {v: Integer | 0 ≤ v}` の行（引数の篩は無い）。 -/
def absRow : LogicDef :=
  { sig := { arguments := [.fixed .integer], result := .fixed .integer, resultData := none }, tparams := 0,
    params := [.base .integer], ret := .refined (.base .integer) nonNeg, argumentRefinements := [.truth],
    evalGuard := .truth, resultRefinement := nonNeg, clauses := [], component := 0,
    measure := .metric (.integer 0), obligations := [] }

/-- `id<A>(x: A) -> A` の行。 -/
def idRow : LogicDef :=
  { sig := { arguments := [.tvar 0], result := .tvar 0, resultData := none }, tparams := 1, params := [.tvar 0],
    ret := .tvar 0, argumentRefinements := [.truth], evalGuard := .truth, resultRefinement := .truth,
    clauses := [], component := 0, measure := .metric (.integer 0), obligations := [] }

def table : LogicDefs := [("abs", absRow), ("id", idRow)]

theorem lookup_abs : table.lookup "abs" = some absRow := rfl
theorem lookup_id : table.lookup "id" = some idRow := rfl

/-- 整数の引数でだけ絶対値を返す記号の意味。 -/
def absModel : SymbolModel :=
  { apply := fun f _ os => match f, os with
      | .defined "abs", [some (.integer n)] => some (.integer n.natAbs)
      | _, _ => none,
    tvarSort := fun _ => none }

/-- どの適用にも文字列を返す記号の意味。 -/
def stringModel : SymbolModel := { apply := fun _ _ _ => some (.string "x"), tvarSort := fun _ => none }

private theorem subst_integer (ts : List Ty) : (Ty.base .integer).subst ts [] = .base .integer := by
  rw [Ty.subst, Ty.substAt_nil_of_wf (nr := 0) (nv := 0) ts _ (by simp [Ty.WF])]
  rfl

private theorem absParams (ts : List Ty) : absRow.params.map (·.subst ts []) = [.base .integer] := by
  simp [absRow, subst_integer]

private theorem truth_refinements (ι : SymbolModel) (η : ObservationEnvModel) :
    ∀ p ∈ [Pred.truth], p.interpret ι η = true := by
  simp [Pred.interpret, Pred.atomValue]

/-- 整数の観測の列は、`Integer` の引数の列の意味を満たす。 -/
private theorem absArgs (cons : ConName → Option ConDecl) (ι : SymbolModel) (n : Int) :
    MathArgs cons ι [.base .integer] [some (.integer n)] := by
  refine ⟨rfl, ?_⟩
  intro i a o ha ho
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at ha ho
    subst ha ho
    exact MathMeaning.integer _ _ _ _
  | succ i => simp at ha

/-- (i) 最上位の篩だけの形は、sort の違う引数 `"abc"` にも結果を求める（整数の引数でだけ値を返す意味では成り立たない）。 -/
theorem top_string_arg_fails : ¬ table.ResultHoldsTopAt absModel "abs" [] [some (.string "abc")] := by
  intro h
  obtain ⟨r, hr, _⟩ := h absRow lookup_abs rfl rfl (truth_refinements _ _)
  simp [absModel] at hr

/-- (i) 同じく、観測の無い引数にも結果を求める。 -/
theorem top_none_arg_fails : ¬ table.ResultHoldsTopAt absModel "abs" [] [none] := by
  intro h
  obtain ⟨r, hr, _⟩ := h absRow lookup_abs rfl rfl (truth_refinements _ _)
  simp [absModel] at hr

/-- (i) 直した形は、sort の違う引数と観測の無い引数には何も求めない（同じ意味で成り立つ）。 -/
theorem string_arg_holds (cons : ConName → Option ConDecl) :
    table.ResultHoldsAt cons absModel "abs" [] [some (.string "abc")] := by
  intro d hd _ _ _ ha _
  rw [lookup_abs, Option.some.injEq] at hd
  subst hd
  rw [absParams] at ha
  obtain ⟨ob, ho, hs⟩ := (ha.2 0 _ _ rfl rfl).observed (s := .integer) rfl
  cases ho
  simp [Observation.sort] at hs

theorem none_arg_holds (cons : ConName → Option ConDecl) : table.ResultHoldsAt cons absModel "abs" [] [none] := by
  intro d hd _ _ _ ha _
  rw [lookup_abs, Option.some.injEq] at hd
  subst hd
  rw [absParams] at ha
  obtain ⟨ob, ho, _⟩ := (ha.2 0 _ _ rfl rfl).observed (s := .integer) rfl
  cases ho

private theorem absRet (ts : List Ty) : absRow.ret.subst ts [] = absRow.ret.norm :=
  Ty.substAt_nil_of_wf (nr := 0) (nv := 0) ts _
    (by simp [absRow, nonNeg, Ty.WF, Pred.WF, Pred.VarsIn, Term.VarsIn, Ty.NotContCore, Ty.core])

/-- 結果の型 `{v: Integer | 0 ≤ v}` の意味は、整数の観測で篩が真であることである。 -/
private theorem absRet_meaning {cons ι η} {n : Int} (h : 0 ≤ n) (ts : List Ty) :
    MathMeaning cons ι η (absRow.ret.subst ts []) (some (.integer n)) := by
  rw [absRet, MathMeaning.norm_iff]
  refine MathMeaning.refined_iff.mpr ⟨MathMeaning.integer _ _ _ _, ?_⟩
  simp [nonNeg, Pred.conjuncts, Pred.interpret, Pred.atomValue, integerAs, observeAs, Term.interpret,
    ObservationEnvModel.withSelf, Observation.sort, h]

/-- (i) 直した形は、整数でだけ値を返す意味で、全ての引数の列について成り立つ。 -/
theorem abs_holds (cons : ConName → Option ConDecl) (os : List (Option Observation)) :
    table.ResultHoldsAt cons absModel "abs" [] os := by
  intro d hd _ _ _ ha _
  rw [lookup_abs, Option.some.injEq] at hd
  subst hd
  rw [absParams] at ha
  obtain ⟨hl, ha⟩ := ha
  match os, hl with
  | [], h => simp at h
  | _ :: _ :: _, h => simp at h
  | [o], _ =>
    obtain ⟨ob, rfl, hs⟩ := (ha 0 _ _ rfl rfl).observed (s := .integer) rfl
    cases ob <;> simp [Observation.sort] at hs
    case integer n => exact absRet_meaning (by omega) []

/-- (ii) 最上位の篩だけの形は、結果の sort を読まない（どの適用にも文字列を返す意味でも、整数の引数で成り立つ。
文字列は整数の比べで既定値 0 に読まれ、`0 ≤ 0` が真になる）。 -/
theorem top_string_result_holds : table.ResultHoldsTopAt stringModel "abs" [] [some (.integer 5)] := by
  intro d hd _ _ _
  rw [lookup_abs, Option.some.injEq] at hd
  subst hd
  exact ⟨.string "x", rfl, by simp [absRow, nonNeg, Pred.interpret, Pred.atomValue, integerAs, observeAs,
    Term.interpret, ObservationEnvModel.withSelf, Observation.sort, Observation.default]⟩

/-- (ii) 直した形は、結果の sort を結論に含む（同じ意味では成り立たない）。 -/
theorem string_result_fails (cons : ConName → Option ConDecl) :
    ¬ table.ResultHoldsAt cons stringModel "abs" [] [some (.integer 5)] := by
  intro h
  have hm := h absRow lookup_abs rfl (by simp) (by simp) (by rw [absParams]; exact absArgs _ _ 5) (truth_refinements _ _)
  obtain ⟨ob, ho, hs⟩ := hm.observed (s := .integer) (Ty.sort?_subst_of rfl [])
  cases ho
  simp [Observation.sort] at hs

/-- (ii) 直した形の結論から、論理の項の適用の解釈の `alignTo` が値を変えないことが出る。 -/
theorem abs_alignTo (cons : ConName → Option ConDecl) (n : Int) :
    Observation.alignTo (absRow.ret.subst [] []).sort? (absModel.apply (.defined "abs") [] [some (.integer n)]) =
      absModel.apply (.defined "abs") [] [some (.integer n)] :=
  (abs_holds cons [some (.integer n)]).alignTo lookup_abs rfl (by simp) (by simp)
    (by rw [absParams]; exact absArgs _ _ n) (truth_refinements _ _)

/-- (iii) 最上位の篩だけの形は、観測の無い型に具体化した多相の結果にも観測を求める（適用が値を持たない意味では
成り立たない）。 -/
theorem top_unobserved_result_fails : ¬ table.ResultHoldsTopAt SymbolModel.empty "id" [none] [none] := by
  intro h
  obtain ⟨r, hr, _⟩ := h idRow lookup_id rfl rfl (truth_refinements _ _)
  cases hr

/-- (iii) 直した形は、観測の無い型 `Lazy[Integer]` に具体化した結果に観測を求めない（同じ意味で成り立つ）。 -/
theorem unobserved_result_holds (cons : ConName → Option ConDecl) :
    table.ResultHoldsAt cons SymbolModel.empty "id" [.lazy (.base .integer)] [none] := by
  intro d hd _ _ _ _ _
  rw [lookup_id, Option.some.injEq] at hd
  subst hd
  show MathMeaning _ _ _ ((Ty.tvar 0).subst [.lazy (.base .integer)] []) _
  rw [Ty.subst_tvar_zero, MathMeaning.norm_iff]
  exact .of_unobserved rfl rfl

/-! 引数の列の意味は、前の引数を環境に置いて読む。`f(a: Integer{v | 0 ≤ v}, b: Integer{v | a < v})` の二つ目の型の
篩は、自己が番号 0、`a` が番号 1 である。引数の列の全体の環境（`b` が番号 0）で全ての型を読む形では、`b` の篩が
`b < b` と読まれ、`[0, 1]` が引数の型の意味を満たさなくなる。 -/

/-- 二つの引数の型 `[Integer{v | 0 ≤ v}, Integer{v | a < v}]`。 -/
def pairParams : List Ty := [.refined (.base .integer) nonNeg, .refined (.base .integer) (.lt (.var 1) (.var 0))]

/-- 前の引数を環境に置く形では、`[0, 1]` は引数の型の意味を満たす。 -/
theorem pair_args (cons : ConName → Option ConDecl) (ι : SymbolModel) :
    MathArgs cons ι pairParams [some (.integer 0), some (.integer 1)] := by
  refine ⟨rfl, ?_⟩
  intro i a o ha ho
  match i with
  | 0 =>
    simp only [pairParams, List.getElem?_cons_zero, Option.some.injEq] at ha ho
    subst ha ho
    refine MathMeaning.refined_iff.mpr ⟨MathMeaning.integer _ _ _ _, ?_⟩
    simp [nonNeg, Pred.conjuncts, Pred.interpret, Pred.atomValue, integerAs, observeAs, Term.interpret,
      ObservationEnvModel.withSelf, Observation.sort]
  | 1 =>
    simp only [pairParams, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at ha ho
    subst ha ho
    refine MathMeaning.refined_iff.mpr ⟨MathMeaning.integer _ _ _ _, ?_⟩
    simp [Pred.conjuncts, Pred.interpret, Pred.atomValue, integerAs, observeAs, Term.interpret,
      ObservationEnvModel.withSelf, ObservationEnvModel.ofArgs, Observation.sort]
  | _ + 2 => simp [pairParams] at ha

/-- 全ての型を引数の列の全体の環境で読む形では、`[0, 1]` は引数の型の意味を満たさない。 -/
theorem pair_single_env_fails (cons : ConName → Option ConDecl) (ι : SymbolModel) :
    ¬ MathMeanings cons ι (ObservationEnvModel.ofArgs [some (.integer 0), some (.integer 1)]) pairParams
      [some (.integer 0), some (.integer 1)] := by
  intro h
  cases h with
  | cons _ h =>
    cases h with
    | cons hb _ =>
      have h2 := (MathMeaning.refined_iff.mp hb).2 (.lt (.var 1) (.var 0)) (by simp [Pred.conjuncts])
      simp [Pred.interpret, Pred.atomValue, integerAs, observeAs, Term.interpret, ObservationEnvModel.withSelf,
        ObservationEnvModel.ofArgs, Observation.sort] at h2

end ResultHoldsExamples

end Benitoite.Release.Refinement
