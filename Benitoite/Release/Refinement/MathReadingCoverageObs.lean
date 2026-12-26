import Benitoite.Release.Refinement.MathReadingCoverageShape
import Benitoite.Release.Refinement.MathReadingBodyMeaning
import Benitoite.Release.Refinement.CoverageRefinement

/-!
# 数学の読みから網羅の形だけの所属へ入る部品

`MathReadingCoverageShape.lean` の形だけの所属（`ShapeInhabits`）と初期領域の形だけの所属（`DomainShapeMember`）へ、
数学の読み（`MathMeaning`）を持つ観測から入る部品を置く。

- `domainShapeMember_of_math`: 形だけの所属と領域の問いへの照合から、初期領域の形だけの所属を出す。
  `.empty` の初期領域は、数学の読みが無い（`MathMeaning.not_falsity`）ので矛盾から出る。
- 観測から形だけの値への写し `shapeOfObs`・`shapeOfOpt`・`shapeOfOpts` と、整数・真偽値・リスト（一層）・
  data（一層）の型での所属。
- 空でないリストと長さの篩の数学の意味から、領域の問いへの照合。

出せないもの: 整数の位置を 0 に潰す写しは、月の初期領域（1 から 12）の問いに照合しない（`month_query_zero_fails`）。
幅のある整数・Float・Decimal・Byte・opaque・scoped は観測だけを見る写しでは型が合わない。型の全体の定理は、
data の欄の型 `cd.args.map (Ty.subst ts [])` が型の部分項でないので、型の構造の帰納では組めない。
写しの値がパターンに照合することと、観測の側の照合との一致は、まだ示していない。
-/

namespace Benitoite.Release.Refinement
namespace ShapeCov
open _root_.Benitoite.Release.Refinement.Coverage


/-- 数学の読みを持つ観測について、形だけの所属と領域の問いへの照合から、初期領域の形だけの所属を出す。
`.empty` は数学の読みが無い（`MathMeaning.not_falsity`）ので矛盾から出る。 -/
theorem domainShapeMember_of_math {P : Program} {cons : ConName → Option ConDecl} {ι : SymbolModel}
    {η : ObservationEnvModel} {a : Ty} {o : Option Observation} {v : Val}
    (hm : MathMeaning cons ι η a o) (hs : ShapeInhabits P a v)
    (hq : (matchVal (initialDomain a).query v).isSome = true) :
    DomainShapeMember P (initialDomain a) v := by
  generalize initialDomain a = d at hq ⊢
  cases d with
  | empty b => exact (MathMeaning.not_falsity hm).elim
  | plain b => exact hs
  | month => exact ⟨ShapeInhabits.refined_iff.mp hs, hq⟩
  | nonempty b => exact ⟨ShapeInhabits.refined_iff.mp hs, hq⟩
  | length b n => exact ⟨ShapeInhabits.refined_iff.mp hs, hq⟩

/-- 問いが `.wild` の初期領域（`.empty` と `.plain`）では、照合の前提が要らない。 -/
theorem domainShapeMember_of_math_wild {P : Program} {cons : ConName → Option ConDecl} {ι : SymbolModel}
    {η : ObservationEnvModel} {a : Ty} {o : Option Observation} {v : Val}
    (hm : MathMeaning cons ι η a o) (hs : ShapeInhabits P a v)
    (hw : (initialDomain a).query = .wild) :
    DomainShapeMember P (initialDomain a) v :=
  domainShapeMember_of_math hm hs (by rw [hw]; simp [matchVal])

/-- `.plain` の初期領域の版。 -/
theorem domainShapeMember_of_math_plain {P : Program} {cons : ConName → Option ConDecl} {ι : SymbolModel}
    {η : ObservationEnvModel} {a : Ty} {o : Option Observation} {v : Val}
    (hm : MathMeaning cons ι η a o) (hs : ShapeInhabits P a v)
    (hp : initialDomain a = .plain a) :
    DomainShapeMember P (initialDomain a) v :=
  domainShapeMember_of_math_wild hm hs (by rw [hp]; rfl)

/-! ## 観測から形だけの値への写し -/

/-- 整数の位置に置く値。 -/
def zero64 : Integer64Value := ⟨0, by unfold min64 max64; omega⟩

mutual
  /-- 観測から形だけの値への写し。整数の位置は 0 に潰し、真偽値・文字・文字列・unit は観測の値を写す。
  data は構成子と欄、リストは要素を写す。ほかの観測は `.const .unit` にする。 -/
  def shapeOfObs : Observation → Val
    | .integer _ => .const (.integer zero64)
    | .character c => .const (.character c)
    | .boolean b => .const (.boolean b)
    | .unitValue => .const .unit
    | .string s => .const (.string s)
    | .listValue xs => .list (shapeOfOpts xs)
    | .dataValue c fs => .con c [] (shapeOfOpts fs)
    | _ => .const .unit
  /-- 観測の無い位置は `.const .unit`。 -/
  def shapeOfOpt : Option Observation → Val
    | none => .const .unit
    | some o => shapeOfObs o
  def shapeOfOpts : List (Option Observation) → List Val
    | [] => []
    | o :: os => shapeOfOpt o :: shapeOfOpts os
end

/-- 整数の型: 数学の読みを持つ観測の写しは、形だけの所属を持つ。 -/
theorem shape_integer {P : Program} {cons : ConName → Option ConDecl} {ι : SymbolModel}
    {η : ObservationEnvModel} {o : Option Observation}
    (hm : MathMeaning cons ι η (.base .integer) o) : ShapeInhabits P (.base .integer) (shapeOfOpt o) := by
  obtain ⟨ob, rfl, hob⟩ := hm.observed (s := .integer) rfl
  cases ob with
  | integer n => simp only [shapeOfOpt, shapeOfObs]; exact ShapeInhabits.const (c := .integer zero64)
  | _ => simp [Observation.sort] at hob

/-- 真偽値の型の版。 -/
theorem shape_boolean {P : Program} {cons : ConName → Option ConDecl} {ι : SymbolModel}
    {η : ObservationEnvModel} {o : Option Observation}
    (hm : MathMeaning cons ι η (.base .boolean) o) : ShapeInhabits P (.base .boolean) (shapeOfOpt o) := by
  obtain ⟨ob, rfl, hob⟩ := hm.observed (s := .boolean) rfl
  cases ob with
  | boolean b => simp only [shapeOfOpt, shapeOfObs]; exact ShapeInhabits.const (c := .boolean b)
  | _ => simp [Observation.sort] at hob

/-- 要素の列の写し。 -/
theorem shapeEach_of_math {P : Program} {cons : ConName → Option ConDecl} {ι : SymbolModel}
    {η : ObservationEnvModel} {a : Ty}
    (ih : ∀ o, MathMeaning cons ι η a o → ShapeInhabits P a (shapeOfOpt o)) :
    ∀ xs, MathMeaningEach cons ι η a.norm xs → ShapeInhabitsEach P a (shapeOfOpts xs) := by
  intro xs
  induction xs with
  | nil => intro _; simp only [shapeOfOpts]; exact .nil
  | cons x xs ihx =>
    intro h
    cases h with
    | cons h1 h2 =>
      simp only [shapeOfOpts]
      exact .cons (ih _ ((MathMeaning.norm_iff _ _).mp h1)) (ihx h2)

/-- リストの型の一層: 要素の型で写しが所属を持てば、リストの型でも持つ。 -/
theorem shape_list {P : Program} {cons : ConName → Option ConDecl} {ι : SymbolModel}
    {η : ObservationEnvModel} {a : Ty} {o : Option Observation}
    (ih : ∀ o, MathMeaning cons ι η a o → ShapeInhabits P a (shapeOfOpt o))
    (hm : MathMeaning cons ι η (.list a) o) : ShapeInhabits P (.list a) (shapeOfOpt o) := by
  cases hm with
  | mk hs _ =>
    have hs' : MathShape cons ι η (.list a.norm) o := by
      simpa only [Ty.core_norm, Ty.core, Ty.norm] using hs
    cases hs' with
    | unobserved h0 => simp [Ty.sort?] at h0
    | sorted h0 _ hl _ => simp only [Ty.sort?, Option.some.injEq] at h0; exact absurd h0.symm hl
    | list he =>
      simp only [shapeOfOpt, shapeOfObs]
      exact .list (shapeEach_of_math ih _ he)

/-- data の型の一層。構成子の表が一致する前提（`cons = P.cons`）と、欄の型の列についての写しの所属を前提に置く。 -/
theorem shape_data {P : Program} {cons : ConName → Option ConDecl} {ι : SymbolModel}
    {η : ObservationEnvModel} {d : DataName} {ts : List Ty} {o : Option Observation}
    (hc : ∀ c, cons c = P.cons c)
    (ih : ∀ tys fs, MathMeanings cons ι η tys fs → ShapeInhabitsAll P tys (shapeOfOpts fs))
    (hm : MathMeaning cons ι η (.data d ts) o) : ShapeInhabits P (.data d ts) (shapeOfOpt o) := by
  rw [← ShapeInhabits.norm_iff]
  cases hm with
  | mk hs _ =>
    have hs' : MathShape cons ι η (.data d (Ty.normTys ts)) o := by
      simpa only [Ty.core_norm, Ty.core, Ty.norm] using hs
    have hn : (Ty.data d ts).norm = .data d (Ty.normTys ts) := by rw [Ty.norm]
    rw [hn]
    cases hs' with
    | unobserved h0 => simp [Ty.sort?] at h0
    | sorted h0 hd _ _ => simp only [Ty.sort?, Option.some.injEq] at h0; exact absurd h0.symm hd
    | data hcd hdd hnt hw hms =>
      subst hdd
      simp only [shapeOfOpt, shapeOfObs]
      exact .con ((hc _).symm.trans hcd) hnt hw (ih _ _ hms)

/-- 空でないリストの型: 数学の読みを持つ観測の写しは、領域の問い（先頭と残り）に照合する。 -/
theorem math_nonempty_query {cons : ConName → Option ConDecl} {ι : SymbolModel}
    {η : ObservationEnvModel} {a : Ty} {o : Option Observation}
    (hm : MathMeaning cons ι η (nonemptyType a) o) :
    (matchVal headRestPattern (shapeOfOpt o)).isSome = true := by
  cases hm with
  | mk hs hp =>
    have hs' : MathShape cons ι η (.list a.norm) o := by
      simpa only [nonemptyType, Ty.norm, Ty.core_refineNorm, Ty.core] using hs
    have hmem : nonemptyPredicate ∈ (nonemptyType a).norm.refinementPredicates := by
      simp only [nonemptyType, Ty.norm, Ty.predicates_refineNorm]
      simp [Pred.conjuncts, nonemptyPredicate]
    have hi := hp _ hmem
    cases hs' with
    | unobserved h0 => simp [Ty.sort?] at h0
    | sorted h0 _ hl _ => simp only [Ty.sort?, Option.some.injEq] at h0; exact absurd h0.symm hl
    | @list b xs he =>
      cases xs with
      | nil =>
        simp [nonemptyPredicate, Pred.interpret, Pred.atomValue, integerAs, observeAs, Term.interpret,
          ObservationEnvModel.withSelf, Observation.measure, Observation.sort] at hi
      | cons x xs =>
        simp [shapeOfOpt, shapeOfObs, shapeOfOpts, headRestPattern, matchVal, matchList]

theorem shapeOfOpts_length (xs : List (Option Observation)) : (shapeOfOpts xs).length = xs.length := by
  induction xs with
  | nil => simp [shapeOfOpts]
  | cons x xs ih => simp [shapeOfOpts, ih]

/-- 長さが n のリストの型: 数学の読みを持つ観測の写しは、領域の問い（ちょうど n 個）に照合する。 -/
theorem math_length_query {cons : ConName → Option ConDecl} {ι : SymbolModel}
    {η : ObservationEnvModel} {a : Ty} {n : Int} {o : Option Observation}
    (hm : MathMeaning cons ι η (lengthType a n) o) :
    (matchVal (exactLengthPattern n.toNat) (shapeOfOpt o)).isSome = true := by
  cases hm with
  | mk hs hp =>
    have hs' : MathShape cons ι η (.list a.norm) o := by
      simpa only [lengthType, Ty.norm, Ty.core_refineNorm, Ty.core] using hs
    have hmem : Pred.eq (.measure .listLength (.var 0)) (.integer n) ∈
        (lengthType a n).norm.refinementPredicates := by
      simp only [lengthType, Ty.norm, Ty.predicates_refineNorm]
      simp [Pred.conjuncts]
    have hi := hp _ hmem
    cases hs' with
    | unobserved h0 => simp [Ty.sort?] at h0
    | sorted h0 _ hl _ => simp only [Ty.sort?, Option.some.injEq] at h0; exact absurd h0.symm hl
    | @list b xs he =>
      have hn : (xs.length : Int) = n := by
        simpa [Pred.interpret, Pred.atomValue, integerAs, observeAs, Term.interpret,
          ObservationEnvModel.withSelf, Observation.measure, Observation.sort] using hi
      have hlen : (shapeOfOpts xs).length = n.toNat := by rw [shapeOfOpts_length]; omega
      have hm' : (matchList (List.replicate n.toNat .wild) (shapeOfOpts xs)).isSome = true :=
        matchList_wild (by simp [isWild]) (by simpa using hlen.symm)
      rw [← hlen] at hm' ⊢
      simp [shapeOfOpt, shapeOfObs, exactLengthPattern, matchVal, matchList, hm']

/-- `.month` の初期領域は、整数の位置を 0 に潰す写しでは出せない: 写しの値は月の問い（1 から 12）に照合しない。 -/
theorem month_query_zero_fails : (matchVal monthPattern (.const (.integer zero64))).isSome = false := by
  simp [monthPattern, matchVal, patternRange, zero64, Integer64Value.toInt]

end ShapeCov
end Benitoite.Release.Refinement
