import Benitoite.Release.Refinement.MathReadingCoverageObs

/-!
# 数学の読みから網羅の判定へ入る型で導く写し

`MathReadingCoverageObs.lean` の観測だけを見る写し（`shapeOfObs`）は、整数の位置を 0 に潰し、幅のある整数・Float・
Decimal・Byte・opaque の型に合わない。ここでは写しを関係（`CopyMeaning`）として置き、数学の読みの導出の帰納で、
形だけの所属を持つ写しの値を作る（`MathMeaning.copy`。data の欄の型は型の部分項でないが、導出の部分項である）。

- 葉の写し（`CopyScalar`）: 整数の位置は型の幅の整数の定数で、値が 0 以上 `max64` 以下なら観測の値と等しい。真偽値・
  文字・文字列・unit は観測の値。観測を持たない型と、Float・Decimal・バイト列・Map・Set・対象の観測は値を制約しない。
- 初期領域の問いへの照合（`copy_month_query`・`copy_nonempty_query`・`copy_length_query`）と、初期領域の形だけの所属
  （`copy_domainShapeMember`）。
- 網羅の判定へ入る鎖（`math_exhaustive_copy`）: 網羅の判定が通れば、数学の読みを持つ観測の写しの値に照合する
  パターンがある。

写しの値のパターンへの照合と、観測の側の照合（`Pattern.reflectMatch?` の条件）の一致は、リストと record のパターンを除いて
`MathReadingCoverageAgree.lean` で示す。
-/

namespace Benitoite.Release.Refinement
namespace ShapeCov
open _root_.Benitoite.Release.Refinement.Coverage

/-! ## 型で導く写し -/

/-- 葉の観測と値の対応。整数の位置は整数の定数で、値が 0 以上 `max64` 以下なら観測の値と等しい。真偽値・文字・
文字列・unit は観測の値そのもの。リストと data の観測は葉ではない。ほかの観測（Float・Decimal・バイト列・Map・
Set・対象）は値を制約しない。 -/
def CopyScalar : Observation → Val → Prop
  | .integer n, v => ∃ c m, v = .const c ∧ c.reflectInt? = some m ∧ (0 ≤ n → n ≤ max64 → m = n)
  | .boolean b, v => v = .const (.boolean b)
  | .character ch, v => v = .const (.character ch)
  | .string s, v => v = .const (.string s)
  | .unitValue, v => v = .const .unit
  | .listValue _, _ => False
  | .dataValue _ _, _ => False
  | _, _ => True

mutual
  /-- 型 `a` での観測 `o` の写しの値 `v`（`MathMeaning` と同じく `a.norm.core` で読む）。 -/
  inductive CopyMeaning (cons : ConName → Option ConDecl) : Ty → Option Observation → Val → Prop where
    | mk {a o v} : CopyShape cons a.norm.core o v → CopyMeaning cons a o v
  /-- 核の型での写し。観測を持たない型は値を制約しない。 -/
  inductive CopyShape (cons : ConName → Option ConDecl) : Ty → Option Observation → Val → Prop where
    | unobserved {a o v} : a.sort? = none → CopyShape cons a o v
    | sorted {a ob v} : a.sort? = some ob.sort → CopyScalar ob v → CopyShape cons a (some ob) v
    | data {d ts c fs cd tys args} : cons c = some cd →
        CopyMeanings cons (cd.args.map (Ty.subst ts [])) fs args →
        CopyShape cons (.data d ts) (some (.dataValue c fs)) (.con c tys args)
    | list {a xs vs} : CopyEach cons a xs vs → CopyShape cons (.list a) (some (.listValue xs)) (.list vs)
  inductive CopyMeanings (cons : ConName → Option ConDecl) :
      List Ty → List (Option Observation) → List Val → Prop where
    | nil : CopyMeanings cons [] [] []
    | cons {a as o os v vs} : CopyMeaning cons a o v → CopyMeanings cons as os vs →
        CopyMeanings cons (a :: as) (o :: os) (v :: vs)
  inductive CopyEach (cons : ConName → Option ConDecl) : Ty → List (Option Observation) → List Val → Prop where
    | nil {a} : CopyEach cons a [] []
    | cons {a o os v vs} : CopyMeaning cons a o v → CopyEach cons a os vs → CopyEach cons a (o :: os) (v :: vs)
end

theorem CopyEach.length_eq {cons : ConName → Option ConDecl} {a : Ty} :
    ∀ {xs : List (Option Observation)} {vs : List Val}, CopyEach cons a xs vs → vs.length = xs.length
  | [], _, h => by cases h; rfl
  | _ :: xs, _, h => by
    cases h with
    | cons _ h2 => simp [CopyEach.length_eq h2]

/-- 観測を持たない型には、形だけの所属の値がある。 -/
theorem shapeInhabits_of_unobserved (P : Program) : ∀ (t : Ty), t.sort? = none → ∃ v, ShapeInhabits P t v
  | .base b, h => by cases b <;> simp [Ty.sort?] at h
  | .refined a _, h => by
    obtain ⟨v, hv⟩ := shapeInhabits_of_unobserved P a (by simpa [Ty.sort?] using h)
    exact ⟨v, .refined hv⟩
  | .opaque _ _, _ => ⟨_, .checkedAtOpaque (r := .secrets) (snapshot := none) (target := .path []) (req := none)⟩
  | .fn _ _ _ _, _ => ⟨.const .unit, .fn⟩
  | .dependentFn _, _ => ⟨.const .unit, .dependentFn⟩
  | .tvar _, _ => ⟨.const .unit, .tvar⟩
  | .reference _, _ => ⟨.const .unit, .reference⟩
  | .lazy _, _ => ⟨.const .unit, .lazy⟩
  | .cont _ _ _, _ => ⟨.const .unit, .cont⟩
  | .dict _ _, _ => ⟨.const .unit, .dict⟩
  | .tapp _ _, _ => ⟨.const .unit, .tapp⟩
  | .ctor _, _ => ⟨.const .unit, .ctor⟩
  | .external _ _, _ => ⟨.const .unit, .external⟩
  | .pathBases, _ => ⟨.const .unit, .pathBases⟩
  | .scopePattern _, _ => ⟨.const .unit, .scopePattern⟩
  | .list _, h => by simp [Ty.sort?] at h
  | .bytes, h => by simp [Ty.sort?] at h
  | .map _ _, h => by simp [Ty.sort?] at h
  | .set _, h => by simp [Ty.sort?] at h
  | .data _ _, h => by simp [Ty.sort?] at h
  | .scoped _ _ _, h => by simp [Ty.sort?] at h

/-- 整数の位置に置く値: 64 bit の範囲の中なら観測の値、外なら 0。 -/
def int64Of (n : Int) : Integer64Value :=
  if h : min64 ≤ n ∧ n ≤ max64 then ⟨n, h⟩ else zero64

theorem int64Of_val {n : Int} (h0 : 0 ≤ n) (h1 : n ≤ max64) : (int64Of n).val = n := by
  have : min64 ≤ n := by unfold min64; omega
  simp [int64Of, this, h1]

/-- 観測を持つ葉の型には、葉の写しの対応を満たす形だけの所属の値がある。 -/
theorem shapeInhabits_of_sorted (P : Program) : ∀ (t : Ty) (ob : Observation), t.sort? = some ob.sort →
    ob.sort ≠ .data → ob.sort ≠ .list → ∃ v, ShapeInhabits P t v ∧ CopyScalar ob v
  | .refined a _, ob, h, hd, hl => by
    obtain ⟨v, hv, hc⟩ := shapeInhabits_of_sorted P a ob (by simpa [Ty.sort?] using h) hd hl
    exact ⟨v, .refined hv, hc⟩
  | .base b, ob, h, hd, hl => by
    clear hd hl
    cases b <;> cases ob <;> simp [Ty.sort?, Observation.sort] at h
    case integer.integer n =>
      exact ⟨_, .const (c := .integer (int64Of n)), _, _, rfl, rfl, fun h0 h1 => int64Of_val h0 h1⟩
    case integer8.integer n => exact ⟨_, .const (c := .integer8 n), _, _, rfl, rfl, fun _ _ => rfl⟩
    case integer16.integer n => exact ⟨_, .const (c := .integer16 n), _, _, rfl, rfl, fun _ _ => rfl⟩
    case integer32.integer n => exact ⟨_, .const (c := .integer32 n), _, _, rfl, rfl, fun _ _ => rfl⟩
    case unsignedInteger16.integer n =>
      exact ⟨_, .const (c := .unsignedInteger16 n), _, _, rfl, rfl, fun _ _ => rfl⟩
    case unsignedInteger32.integer n =>
      exact ⟨_, .const (c := .unsignedInteger32 n), _, _, rfl, rfl, fun _ _ => rfl⟩
    case unsignedInteger64.integer n =>
      exact ⟨_, .const (c := .unsignedInteger64 n), _, _, rfl, rfl, fun _ _ => rfl⟩
    case byte.integer n =>
      exact ⟨_, .const (c := .byte n.toNat), _, _, rfl, rfl, fun h0 _ => by simp; omega⟩
    case character.character ch => exact ⟨_, .const (c := .character ch), rfl⟩
    case float.float64 x => exact ⟨_, .const (c := .float64 x), trivial⟩
    case float32.float32 x => exact ⟨_, .const (c := .float32 x), trivial⟩
    case decimal.decimal k s => exact ⟨_, .const (c := .decimal k s), trivial⟩
    case boolean.boolean x => exact ⟨_, .const (c := .boolean x), rfl⟩
    case unit.unitValue => exact ⟨_, .const (c := .unit), rfl⟩
    case string.string s => exact ⟨_, .const (c := .string s), rfl⟩
  | .bytes, ob, h, _, _ => by
    cases ob <;> simp [Ty.sort?, Observation.sort] at h
    exact ⟨.const .unit, .bytes, trivial⟩
  | .map _ _, ob, h, _, _ => by
    cases ob <;> simp [Ty.sort?, Observation.sort] at h
    exact ⟨.const .unit, .map, trivial⟩
  | .set _, ob, h, _, _ => by
    cases ob <;> simp [Ty.sort?, Observation.sort] at h
    exact ⟨.const .unit, .set, trivial⟩
  | .scoped _ _ _, ob, h, _, _ => by
    cases ob <;> simp [Ty.sort?, Observation.sort] at h
    exact ⟨.const .unit, .scoped, trivial⟩
  | .list _, ob, h, _, hl => by simp only [Ty.sort?, Option.some.injEq] at h; exact absurd h.symm hl
  | .data _ _, ob, h, hd, _ => by simp only [Ty.sort?, Option.some.injEq] at h; exact absurd h.symm hd
  | .opaque _ _, _, h, _, _ => by simp [Ty.sort?] at h
  | .fn _ _ _ _, _, h, _, _ => by simp [Ty.sort?] at h
  | .dependentFn _, _, h, _, _ => by simp [Ty.sort?] at h
  | .tvar _, _, h, _, _ => by simp [Ty.sort?] at h
  | .reference _, _, h, _, _ => by simp [Ty.sort?] at h
  | .lazy _, _, h, _, _ => by simp [Ty.sort?] at h
  | .cont _ _ _, _, h, _, _ => by simp [Ty.sort?] at h
  | .dict _ _, _, h, _, _ => by simp [Ty.sort?] at h
  | .tapp _ _, _, h, _, _ => by simp [Ty.sort?] at h
  | .ctor _, _, h, _, _ => by simp [Ty.sort?] at h
  | .external _ _, _, h, _, _ => by simp [Ty.sort?] at h
  | .pathBases, _, h, _, _ => by simp [Ty.sort?] at h
  | .scopePattern _, _, h, _, _ => by simp [Ty.sort?] at h

mutual
  /-- 型の全体の定理: 数学の読みを持つ観測には、形だけの所属を持つ写しの値がある（構成子の表が一致する前提で）。 -/
  theorem MathMeaning.copy {P : Program} {cons : ConName → Option ConDecl} {ι : SymbolModel}
      {η : ObservationEnvModel} (hc : ∀ c, cons c = P.cons c) {a : Ty} {o : Option Observation}
      (h : MathMeaning cons ι η a o) : ∃ v, ShapeInhabits P a v ∧ CopyMeaning cons a o v := by
    match h with
    | .mk hs _ =>
      obtain ⟨v, hv, hcp⟩ := MathShape.copy hc hs
      exact ⟨v, (ShapeInhabits.norm_iff a v).mp ((ShapeInhabits.core_iff _ v).mp hv), .mk hcp⟩
  theorem MathShape.copy {P : Program} {cons : ConName → Option ConDecl} {ι : SymbolModel}
      {η : ObservationEnvModel} (hc : ∀ c, cons c = P.cons c) {t : Ty} {o : Option Observation}
      (h : MathShape cons ι η t o) : ∃ v, ShapeInhabits P t v ∧ CopyShape cons t o v := by
    match h with
    | .unobserved h0 =>
      obtain ⟨v, hv⟩ := shapeInhabits_of_unobserved P t h0
      exact ⟨v, hv, .unobserved h0⟩
    | .sorted (ob := ob) h0 hd hl hob =>
      subst hob
      obtain ⟨v, hv, hcp⟩ := shapeInhabits_of_sorted P t ob h0 hd hl
      exact ⟨v, hv, .sorted h0 hcp⟩
    | .data (cd := cd) hcd hdd hnt hw hms =>
      obtain ⟨args, ha, hcp⟩ := MathMeanings.copy hc hms
      subst hdd
      exact ⟨.con _ [] args, .con ((hc _).symm.trans hcd) hnt hw ha, .data hcd hcp⟩
    | .list he =>
      obtain ⟨vs, hvs, hcp⟩ := MathMeaningEach.copy hc he
      exact ⟨.list vs, .list hvs, .list hcp⟩
  theorem MathMeanings.copy {P : Program} {cons : ConName → Option ConDecl} {ι : SymbolModel}
      {η : ObservationEnvModel} (hc : ∀ c, cons c = P.cons c) {as : List Ty} {os : List (Option Observation)}
      (h : MathMeanings cons ι η as os) : ∃ vs, ShapeInhabitsAll P as vs ∧ CopyMeanings cons as os vs := by
    match h with
    | .nil => exact ⟨[], .nil, .nil⟩
    | .cons h1 h2 =>
      obtain ⟨v, hv, hcv⟩ := MathMeaning.copy hc h1
      obtain ⟨vs, hvs, hcvs⟩ := MathMeanings.copy hc h2
      exact ⟨v :: vs, .cons hv hvs, .cons hcv hcvs⟩
  theorem MathMeaningEach.copy {P : Program} {cons : ConName → Option ConDecl} {ι : SymbolModel}
      {η : ObservationEnvModel} (hc : ∀ c, cons c = P.cons c) {a : Ty} {os : List (Option Observation)}
      (h : MathMeaningEach cons ι η a os) : ∃ vs, ShapeInhabitsEach P a vs ∧ CopyEach cons a os vs := by
    match h with
    | .nil => exact ⟨[], .nil, .nil⟩
    | .cons h1 h2 =>
      obtain ⟨v, hv, hcv⟩ := MathMeaning.copy hc h1
      obtain ⟨vs, hvs, hcvs⟩ := MathMeaningEach.copy hc h2
      exact ⟨v :: vs, .cons hv hvs, .cons hcv hcvs⟩
end

/-! ## 写しの値の初期領域の問いへの照合 -/

/-- 月の型: 写しの値は、月の問い（1 から 12）に照合する。 -/
theorem copy_month_query {P : Program} {cons : ConName → Option ConDecl} {ι : SymbolModel}
    {η : ObservationEnvModel} {o : Option Observation} {v : Val}
    (hm : MathMeaning cons ι η monthType o) (hs : ShapeInhabits P monthType v)
    (hcp : CopyMeaning cons monthType o v) : (matchVal monthPattern v).isSome = true := by
  have hcore : monthType.norm.core = .base .integer := by
    simp [monthType, Ty.norm, Ty.core_refineNorm, Ty.core]
  obtain ⟨ob, rfl, hob⟩ := hm.observed (s := .integer) (by simp [monthType, Ty.sort?])
  cases ob with
  | integer n =>
    have hi : 1 ≤ n ∧ n ≤ 12 := by
      cases hm with
      | mk _ hp =>
        have hmem : monthPredicate ∈ monthType.norm.refinementPredicates ∨
            (∀ p ∈ monthPredicate.conjuncts, p ∈ monthType.norm.refinementPredicates) := by
          right
          simp only [monthType, Ty.norm, Ty.predicates_refineNorm]
          simp [Pred.conjuncts, monthPredicate]
        rcases hmem with hmem | hmem
        · have := hp _ hmem
          simpa [monthPredicate, Pred.interpret, Pred.atomValue, integerAs, observeAs, Term.interpret,
            ObservationEnvModel.withSelf, Observation.sort] using this
        · have h1 := hp (.le (.integer 1) (.var 0)) (hmem _ (by simp [Pred.conjuncts, monthPredicate]))
          have h2 := hp (.le (.var 0) (.integer 12)) (hmem _ (by simp [Pred.conjuncts, monthPredicate]))
          simp [Pred.interpret, Pred.atomValue, integerAs, observeAs, Term.interpret,
            ObservationEnvModel.withSelf, Observation.sort] at h1 h2
          exact ⟨h1, h2⟩
    cases hcp with
    | mk hc =>
      rw [hcore] at hc
      cases hc with
      | unobserved h0 => simp [Ty.sort?] at h0
      | sorted _ hsc =>
        obtain ⟨c, m, rfl, hcm, hmn⟩ := hsc
        have hmv : m = n := hmn (by omega) (by unfold max64; omega)
        subst hmv
        have hb : ShapeInhabits P (.base .integer) (.const c) := ShapeInhabits.refined_iff.mp hs
        have : ∀ t, t = Ty.base .integer → ShapeInhabits P t (.const c) → ∃ k, c = .integer k := by
          intro t ht h
          match h with
          | .const (c := c') => cases c' <;> simp [Const.type] at ht ⊢
          | .refined _ => cases ht
          | .fn | .dependentFn | .tvar | .reference | .lazy | .cont | .map | .set | .bytes | .dict | .tapp
            | .ctor | .external | .scoped | .pathBases | .scopePattern => cases ht
        obtain ⟨k, rfl⟩ := this _ rfl hb
        simp only [Const.reflectInt?, Option.some.injEq] at hcm
        subst hcm
        simp [monthPattern, matchVal, patternRange, Integer64Value.toInt, hi.1, hi.2]
  | _ => simp [Observation.sort] at hob

/-- 写しの値のリストの形。 -/
theorem copy_list_shape {cons : ConName → Option ConDecl} {ι : SymbolModel} {η : ObservationEnvModel}
    {b : Ty} {p : Pred} {o : Option Observation} {v : Val}
    (hm : MathMeaning cons ι η (.refined (.list b) p) o) (hcp : CopyMeaning cons (.refined (.list b) p) o v) :
    ∃ xs vs, o = some (.listValue xs) ∧ v = .list vs ∧ vs.length = xs.length := by
  have hcore : (Ty.refined (.list b) p).norm.core = .list b.norm := by
    simp [Ty.norm, Ty.core_refineNorm, Ty.core]
  obtain ⟨ob, rfl, hob⟩ := hm.observed (s := .list) (by simp [Ty.sort?])
  cases hcp with
  | mk hc =>
    rw [hcore] at hc
    cases hc with
    | unobserved h0 => simp [Ty.sort?] at h0
    | sorted h0 hsc =>
      cases ob <;> simp [Observation.sort] at hob
      exact hsc.elim
    | list he => exact ⟨_, _, rfl, rfl, he.length_eq⟩

/-- 空でないリストの型: 写しの値は、領域の問い（先頭と残り）に照合する。 -/
theorem copy_nonempty_query {cons : ConName → Option ConDecl} {ι : SymbolModel}
    {η : ObservationEnvModel} {a : Ty} {o : Option Observation} {v : Val}
    (hm : MathMeaning cons ι η (nonemptyType a) o) (hcp : CopyMeaning cons (nonemptyType a) o v) :
    (matchVal headRestPattern v).isSome = true := by
  obtain ⟨xs, vs, rfl, rfl, hlen⟩ := copy_list_shape hm hcp
  have hq := math_nonempty_query hm
  cases xs with
  | nil => simp [shapeOfOpt, shapeOfObs, shapeOfOpts, headRestPattern, matchVal] at hq
  | cons x xs =>
    cases vs with
    | nil => simp at hlen
    | cons w ws => simp [headRestPattern, matchVal, matchList]

/-- 長さが n のリストの型: 写しの値は、領域の問い（ちょうど n 個）に照合する。 -/
theorem copy_length_query {cons : ConName → Option ConDecl} {ι : SymbolModel}
    {η : ObservationEnvModel} {a : Ty} {n : Int} {o : Option Observation} {v : Val}
    (hm : MathMeaning cons ι η (lengthType a n) o) (hcp : CopyMeaning cons (lengthType a n) o v) :
    (matchVal (exactLengthPattern n.toNat) v).isSome = true := by
  obtain ⟨xs, vs, rfl, rfl, hlen⟩ := copy_list_shape hm hcp
  have hx : (xs.length : Int) = n := by
    cases hm with
    | mk _ hp =>
      have hmem : Pred.eq (.measure .listLength (.var 0)) (.integer n) ∈
          (lengthType a n).norm.refinementPredicates := by
        simp only [lengthType, Ty.norm, Ty.predicates_refineNorm]
        simp [Pred.conjuncts]
      have hi := hp _ hmem
      simpa [Pred.interpret, Pred.atomValue, integerAs, observeAs, Term.interpret,
        ObservationEnvModel.withSelf, Observation.measure, Observation.sort] using hi
  have hn : n.toNat = vs.length := by omega
  have hm' : (matchList (List.replicate n.toNat .wild) vs).isSome = true :=
    matchList_wild (by simp [isWild]) (by simp [hn])
  rw [hn] at hm'
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hm'
  simp [exactLengthPattern, matchVal, hn, hr, matchList]

/-- 写しの値は初期領域の形だけの所属を持つ（`.empty` は数学の読みが無いので矛盾）。 -/
theorem copy_domainShapeMember {P : Program} {cons : ConName → Option ConDecl} {ι : SymbolModel}
    {η : ObservationEnvModel} {a : Ty} {o : Option Observation} {v : Val}
    (hm : MathMeaning cons ι η a o) (hs : ShapeInhabits P a v) (hcp : CopyMeaning cons a o v) :
    ∀ d : InitialDomain a, DomainShapeMember P d v := by
  intro d
  cases d with
  | plain b => exact hs
  | empty b => exact (MathMeaning.not_falsity hm).elim
  | month => exact ⟨ShapeInhabits.refined_iff.mp hs, copy_month_query hm hs hcp⟩
  | nonempty b => exact ⟨ShapeInhabits.refined_iff.mp hs, copy_nonempty_query hm hcp⟩
  | length b n => exact ⟨ShapeInhabits.refined_iff.mp hs, copy_length_query hm hcp⟩

/-- 数学の読みから網羅の判定へ入る鎖: 網羅の判定が通れば、数学の読みを持つ観測には、写しの値がいずれかの
パターンに照合するものがある。 -/
theorem math_exhaustive_copy {q : Surface.Check.Input} {view : CoverageView} {a : Ty} {ps : List Pat}
    {cons : ConName → Option ConDecl} {ι : SymbolModel} {η : ObservationEnvModel} {o : Option Observation}
    (hcc : CtorsComplete q.D.core q.formation.ctors) (hex : Surface.Check.exhaustive q view a ps = true)
    (hc : ∀ c, cons c = q.D.core.cons c) (hm : MathMeaning cons ι η a o) :
    ∃ v, CopyMeaning cons a o v ∧ ∃ p ∈ ps, (matchVal p v).isSome = true := by
  obtain ⟨v, hs, hcp⟩ := MathMeaning.copy hc hm
  exact ⟨v, hcp, exhaustive_shape_sound hcc hex v (copy_domainShapeMember hm hs hcp _)⟩

end ShapeCov
end Benitoite.Release.Refinement
