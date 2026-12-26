import Benitoite.Release.Refinement.MathReadingCoverageCopy
import Benitoite.Release.Refinement.MathReadingCallsCovered
import Benitoite.Release.Refinement.MathReadingMeasureModels

/-!
# 写しの値の照合と観測の側の照合の一致

`MathReadingCoverageCopy.lean` の写し（`CopyMeaning`）の値がパターンに照合すれば、そのパターンの写し
（`Pattern.reflectMatch?`）の条件は、照合する値の項の解釈で真である（`reflectMatch_true_of_copy`）。前提は補助の述語に
置く。

- パターンの型付け（`PatternFits`）: `_`・変数、unit・真偽値・文字・文字列の定数、文字の範囲、data の型の構成子の
  パターン（欄のパターンが欄の型に合う）、data の型の record のパターン（書いた欄のパターンがその位置の欄の型に合う。
  `PatternsFitAt`）、リストの型のリストのパターン（前と後の要素のパターンが要素の型に合う）。整数のパターン
  （`reflectMatch_integer_covered` が扱う）は扱わない。
- リストのパターンの要素の項（`listAtTerm`）は、要素の型が `_`・変数のほかのパターンに合えば範囲の対象でない sort を
  持つので、要素の観測をそのまま読む（`PatternFits.observedSort`）。
- 写しの宣言と構成子の表の一致（`ReflectFieldsAgree`）: 照合する型が原子の上にあれば、本体の写しの構成子の欄の型が、
  構成子の表の欄の型を具体化した型と正規形で等しい。パターンの宣言の対応と形成の入力の健全性から得る
  （`ReflectFieldsAgree.of_decls`）。照合する型が原子の上にあることは、パターンの照合の各々の段に前提として置く。
- 照合する値の項は射影の鎖（`Term.FieldChainBase`）で、解釈が写しの元の観測である。

網羅の判定へ入る鎖（`math_exhaustive_copy`）と組むと、全ての選択肢が型に合えば、条件が真になる選択肢がある
（`reflectMatch_covered_of_copy`）。
-/

namespace Benitoite.Release.Refinement
namespace ShapeCov
open _root_.Benitoite.Release.Refinement.Coverage
open _root_.Benitoite.Release.Refinement.Surface

theorem Ty.sort?_norm_core_copy (a : Ty) : a.norm.core.sort? = a.sort? := by
  rw [Ty.sort?_core]
  cases a <;> simp only [Ty.norm, Ty.sort?]
  case refined a p =>
    rw [←Ty.sort?_core, Ty.core_refineNorm, Ty.sort?_core]
    exact (Ty.sort?_core _).symm.trans (Ty.sort?_norm_core_copy a)
  case dependentFn t => unfold Ty.foldFn; split <;> rfl

/-- 写しの関係は型の正規形だけを読む。 -/
theorem CopyMeaning.of_norm_eq {cons : ConName → Option ConDecl} {a b : Ty} {o : Option Observation} {v : Val}
    (he : a.norm = b.norm) (h : CopyMeaning cons a o v) : CopyMeaning cons b o v := by
  cases h with
  | mk hs => exact .mk (by rw [← he]; exact hs)

theorem CopyMeanings.of_norm_eq {cons : ConName → Option ConDecl} :
    ∀ {as bs : List Ty} {os : List (Option Observation)} {vs : List Val},
      as.map Ty.norm = bs.map Ty.norm → CopyMeanings cons as os vs → CopyMeanings cons bs os vs
  | [], [], _, _, _, h => by cases h; exact .nil
  | [], _ :: _, _, _, he, _ => by simp at he
  | _ :: _, [], _, _, he, _ => by simp at he
  | _ :: _, _ :: _, _, _, he, h => by
    simp only [List.map_cons, List.cons.injEq] at he
    cases h with
    | cons h1 h2 => exact .cons (h1.of_norm_eq he.1) (CopyMeanings.of_norm_eq he.2 h2)

/-- 観測を持つ型の写しの観測はある。 -/
theorem CopyMeaning.observed {cons : ConName → Option ConDecl} {a : Ty} {o : Option Observation} {v : Val}
    {s : «Sort»} (h : CopyMeaning cons a o v) (hs : a.sort? = some s) : ∃ x, o = some x ∧ x.sort = s := by
  cases h with
  | mk hc =>
    have hs' : a.norm.core.sort? = some s := by rw [Ty.sort?_norm_core_copy]; exact hs
    generalize a.norm.core = t at hc hs'
    cases hc with
    | unobserved h0 => rw [h0] at hs'; cases hs'
    | sorted h0 _ => rw [h0] at hs'; cases hs'; exact ⟨_, rfl, rfl⟩
    | data => simp only [Ty.sort?, Option.some.injEq] at hs'; subst hs'; exact ⟨_, rfl, rfl⟩
    | list => simp only [Ty.sort?, Option.some.injEq] at hs'; subst hs'; exact ⟨_, rfl, rfl⟩

/-! ## パターンの型付け（照合の一致の前提） -/

mutual
  /-- パターンが型に合う: 観測を持たない位置のパターンは `_`・変数だけ、定数のパターンは型の sort に合い、構成子の
  パターンは data の型の構成子で欄のパターンが欄の型に合い、record のパターンは data の型の構成子で書いた欄の
  パターンがその位置の欄の型に合い、リストのパターンはリストの型で前と後の要素のパターンが要素の型に合う。整数の
  パターンは扱わない。 -/
  def PatternFits (cons : ConName → Option ConDecl) (a : Ty) : Pattern → Prop
    | .wild | .var => True
    | .unit => a.norm.core.sort? = some .unit
    | .boolean _ => a.norm.core.sort? = some .boolean
    | .character _ => a.norm.core.sort? = some .character
    | .string _ => a.norm.core.sort? = some .string
    | .range lo hi => a.norm.core.sort? = some .character ∧ (∃ l, lo = .character l) ∧ ∃ h, hi = .character h
    | .con _ c args => ∃ d ts cd, a.norm.core = .data d ts ∧ cons c = some cd ∧
        PatternsFit cons (cd.args.map (Ty.subst ts [])) args
    | .list before _ after => ∃ e, a.norm.core = .list e ∧ PatternsFitEach cons e before ∧ PatternsFitEach cons e after
    | .record c _ positions args => ∃ d ts cd, a.norm.core = .data d ts ∧ cons c = some cd ∧
        PatternsFitAt cons (cd.args.map (Ty.subst ts [])) positions args
    | .integer _ | .negInt _ => False
  def PatternsFit (cons : ConName → Option ConDecl) : List Ty → List Pattern → Prop
    | [], [] => True
    | a :: as, p :: ps => PatternFits cons a p ∧ PatternsFit cons as ps
    | _, _ => False
  /-- 全ての要素のパターンが要素の型に合う。 -/
  def PatternsFitEach (cons : ConName → Option ConDecl) (e : Ty) : List Pattern → Prop
    | [] => True
    | p :: ps => PatternFits cons e p ∧ PatternsFitEach cons e ps
  /-- record のパターンの書いた欄: 位置と同じ数のパターンで、各々の位置の欄があり、パターンがその欄の型に合う。 -/
  def PatternsFitAt (cons : ConName → Option ConDecl) (fs : List Ty) : List Nat → List Pattern → Prop
    | [], [] => True
    | k :: ks, p :: ps => (∃ fty, fs[k]? = some fty ∧ PatternFits cons fty p) ∧ PatternsFitAt cons fs ks ps
    | _, _ => False
end

mutual
  theorem PatternFits.of_norm_eq {cons : ConName → Option ConDecl} {a b : Ty} (he : a.norm = b.norm) :
      (p : Pattern) → PatternFits cons a p → PatternFits cons b p
    | .wild, h | .var, h => h
    | .unit, h | .boolean _, h | .character _, h | .string _, h => by
      simp only [PatternFits] at h ⊢; rw [← he]; exact h
    | .range _ _, h => by simp only [PatternFits] at h ⊢; rw [← he]; exact h
    | .con _ _ _, h => by simp only [PatternFits] at h ⊢; rw [← he]; exact h
    | .list _ _ _, h => by simp only [PatternFits] at h ⊢; rw [← he]; exact h
    | .record _ _ _ _, h => by simp only [PatternFits] at h ⊢; rw [← he]; exact h
    | .integer _, h | .negInt _, h => by simp [PatternFits] at h
  theorem PatternsFit.of_norm_eq {cons : ConName → Option ConDecl} :
      (as bs : List Ty) → as.map Ty.norm = bs.map Ty.norm →
        (ps : List Pattern) → PatternsFit cons as ps → PatternsFit cons bs ps
    | [], [], _, [], h => h
    | [], [], _, _ :: _, h => by simp [PatternsFit] at h
    | [], _ :: _, he, _, _ => by simp at he
    | _ :: _, [], he, _, _ => by simp at he
    | _ :: _, _ :: _, _, [], h => by simp [PatternsFit] at h
    | _ :: as, _ :: bs, he, p :: ps, h => by
      simp only [List.map_cons, List.cons.injEq] at he
      simp only [PatternsFit] at h ⊢
      exact ⟨PatternFits.of_norm_eq he.1 p h.1, PatternsFit.of_norm_eq as bs he.2 ps h.2⟩
end

theorem PatternsFitEach.get {cons : ConName → Option ConDecl} {e : Ty} :
    {qs : List Pattern} → PatternsFitEach cons e qs → ∀ {j : Nat} {q : Pattern}, qs[j]? = some q → PatternFits cons e q
  | [], _, _, _, hq => by simp at hq
  | _ :: _, h, 0, _, hq => by simp only [List.getElem?_cons_zero, Option.some.injEq] at hq; subst hq; exact h.1
  | _ :: _, h, j + 1, _, hq => by
    simp only [List.getElem?_cons_succ] at hq; exact PatternsFitEach.get h.2 hq

theorem PatternsFitEach.of_norm_eq {cons : ConName → Option ConDecl} {e e' : Ty} (he : e.norm = e'.norm) :
    (qs : List Pattern) → PatternsFitEach cons e qs → PatternsFitEach cons e' qs
  | [], h => h
  | q :: qs, h => ⟨PatternFits.of_norm_eq he q h.1, PatternsFitEach.of_norm_eq he qs h.2⟩

theorem PatternsFitAt.of_norm_eq {cons : ConName → Option ConDecl} {fs fs' : List Ty}
    (he : fs.map Ty.norm = fs'.map Ty.norm) :
    (ks : List Nat) → (qs : List Pattern) → PatternsFitAt cons fs ks qs → PatternsFitAt cons fs' ks qs
  | [], [], h => h
  | [], _ :: _, h | _ :: _, [], h => by simp [PatternsFitAt] at h
  | k :: ks, q :: qs, h => by
    simp only [PatternsFitAt] at h ⊢
    obtain ⟨⟨fty, hk, hq⟩, hr⟩ := h
    have h1 : (fs.map Ty.norm)[k]? = (fs'.map Ty.norm)[k]? := by rw [he]
    rw [List.getElem?_map, List.getElem?_map, hk] at h1
    cases hk' : fs'[k]? with
    | none => rw [hk'] at h1; cases h1
    | some fty' =>
      rw [hk'] at h1
      simp only [Option.map_some, Option.some.injEq] at h1
      exact ⟨⟨fty', rfl, PatternFits.of_norm_eq h1 q hq⟩, PatternsFitAt.of_norm_eq he ks qs hr⟩

theorem CopyMeanings.get {cons : ConName → Option ConDecl} :
    {fs : List Ty} → {os : List (Option Observation)} → {vs : List Val} → CopyMeanings cons fs os vs →
      ∀ {k : Nat} {fty : Ty}, fs[k]? = some fty → ∃ o v, os[k]? = some o ∧ vs[k]? = some v ∧ CopyMeaning cons fty o v
  | [], _, _, _, _, _, hk => by simp at hk
  | _ :: _, _, _, .cons h1 _, 0, _, hk => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hk; subst hk; exact ⟨_, _, rfl, rfl, h1⟩
  | _ :: _, _, _, .cons _ h2, k + 1, _, hk => by
    simp only [List.getElem?_cons_succ] at hk ⊢; exact CopyMeanings.get h2 hk

/-- `_` と変数のほかの型に合うパターンの型は、範囲の対象でない sort を持つ。 -/
theorem PatternFits.observedSort {cons : ConName → Option ConDecl} {a : Ty} :
    (q : Pattern) → PatternFits cons a q → q ≠ .wild → q ≠ .var → ∃ so, a.sort? = some so ∧ ∀ k, so ≠ .target k
  | .wild, _, h, _ => absurd rfl h
  | .var, _, _, h => absurd rfl h
  | .unit, hf, _, _ => ⟨_, by rw [← Ty.sort?_norm_core_copy]; exact hf, fun _ h => by cases h⟩
  | .boolean _, hf, _, _ => ⟨_, by rw [← Ty.sort?_norm_core_copy]; exact hf, fun _ h => by cases h⟩
  | .character _, hf, _, _ => ⟨_, by rw [← Ty.sort?_norm_core_copy]; exact hf, fun _ h => by cases h⟩
  | .string _, hf, _, _ => ⟨_, by rw [← Ty.sort?_norm_core_copy]; exact hf, fun _ h => by cases h⟩
  | .range _ _, hf, _, _ => ⟨_, by rw [← Ty.sort?_norm_core_copy]; exact hf.1, fun _ h => by cases h⟩
  | .con _ _ _, hf, _, _ => by
    obtain ⟨d, ts, _, hc, _⟩ := hf
    exact ⟨.data, by rw [← Ty.sort?_norm_core_copy, hc]; rfl, fun _ h => by cases h⟩
  | .list _ _ _, hf, _, _ => by
    obtain ⟨e, hc, _⟩ := hf
    exact ⟨.list, by rw [← Ty.sort?_norm_core_copy, hc]; rfl, fun _ h => by cases h⟩
  | .record _ _ _ _, hf, _, _ => by
    obtain ⟨d, ts, _, hc, _⟩ := hf
    exact ⟨.data, by rw [← Ty.sort?_norm_core_copy, hc]; rfl, fun _ h => by cases h⟩
  | .integer _, hf, _, _ | .negInt _, hf, _, _ => by simp [PatternFits] at hf

theorem CopyEach.get {cons : ConName → Option ConDecl} {e : Ty} :
    {xs : List (Option Observation)} → {vs : List Val} → CopyEach cons e xs vs →
      ∀ {i : Nat} {o : Option Observation} {v : Val}, xs[i]? = some o → vs[i]? = some v → CopyMeaning cons e o v
  | [], _, _, _, _, _, hx, _ => by simp at hx
  | _ :: _, _, .cons h1 _, 0, _, _, hx, hv => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hx hv; subst hx hv; exact h1
  | _ :: _, _, .cons _ h2, i + 1, _, _, hx, hv => by
    simp only [List.getElem?_cons_succ] at hx hv; exact CopyEach.get h2 hx hv

theorem matchList_get : {ps : List Pat} → {ws : List Val} → (matchList ps ws).isSome = true →
    ∀ {j : Nat} {p : Pat}, ps[j]? = some p → ∃ w, ws[j]? = some w ∧ (matchVal p w).isSome = true
  | [], _, _, _, _, hp => by simp at hp
  | _ :: _, [], h, _, _, _ => by simp [matchList] at h
  | p0 :: ps, w0 :: ws, h, j, p, hp => by
    have h' : (matchVal p0 w0).isSome = true ∧ (matchList ps ws).isSome = true := by
      simp only [matchList] at h
      cases h1 : matchVal p0 w0 <;> cases h2 : matchList ps ws <;> simp_all
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hp; subst hp
      exact ⟨w0, rfl, h'.1⟩
    | succ j =>
      simp only [List.getElem?_cons_succ] at hp
      simpa only [List.getElem?_cons_succ] using matchList_get h'.2 hp

/-- 葉の観測の型の写しは葉の写しの対応を満たす。 -/
theorem CopyMeaning.scalar {cons : ConName → Option ConDecl} {a : Ty} {ob : Observation} {v : Val}
    (h : CopyMeaning cons a (some ob) v) (hd : ob.sort ≠ .data) (hl : ob.sort ≠ .list)
    (hs : a.norm.core.sort? = some ob.sort) : CopyScalar ob v := by
  cases h with
  | mk hc =>
    generalize a.norm.core = t at hc hs
    cases hc with
    | unobserved h0 => rw [h0] at hs; cases hs
    | sorted _ hsc => exact hsc
    | data => exact absurd rfl hd
    | list => exact absurd rfl hl

/-- 本体の写しの宣言と構成子の表の一致: 照合する型が写しの形成の入力の原子の上にあれば、写しの構成子の欄の型は、
構成子の表の欄の型を具体化した型と正規形で等しく、また原子の上にある。 -/
def ReflectFieldsAgree (B : ReflectBodyEnv) (cons : ConName → Option ConDecl) : Prop :=
  (∀ c a d fs cd d' ts, a.Support (· ∈ B.formation.atoms) → B.conFields? c a = some (d, fs) → cons c = some cd →
    a.norm.core = .data d' ts → fs.map Ty.norm = (cd.args.map (Ty.subst ts [])).map Ty.norm) ∧
  ∀ c a d fs, a.Support (· ∈ B.formation.atoms) → B.conFields? c a = some (d, fs) →
    ∀ f ∈ fs, f.Support (· ∈ B.formation.atoms)

section Agree

variable {ι : SymbolModel} {η : ObservationEnvModel}

mutual
  /-- 写しの値の照合から観測の側の照合の条件へ: 型に合うパターンの写し（`Pattern.reflectMatch?`）の条件は、写しの
  値が照合すれば、照合する値の項の解釈（写しの元の観測）で真である。 -/
  theorem reflectMatch_true_of_copy {B : ReflectBodyEnv} {cons : ConName → Option ConDecl}
      (hB : ReflectFieldsAgree B cons) :
      (p : Pattern) → (a : Ty) → (s : Option Term) → (o : Option Observation) → (v : Val) → (g : Pred) →
      (bs : List (Option Term × Ty)) → p.reflectMatch? B s a = some (g, bs) →
      (∀ t, s = some t → t.FieldChainBase ∧ t.interpret ι η = o) → CopyMeaning cons a o v →
      PatternFits cons a p → (matchVal p.toCore v).isSome = true → a.Support (· ∈ B.formation.atoms) →
      g.interpret ι η = true
    | .wild, _, _, _, _, _, _, h, _, _, _, _, _ => by
      simp only [Pattern.reflectMatch?, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]; rfl
    | .var, _, _, _, _, _, _, h, _, _, _, _, _ => by
      simp only [Pattern.reflectMatch?, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]; rfl
    | .unit, _, s, _, _, _, _, h, _, _, _, _, _ => by
      cases s with
      | none => simp [Pattern.reflectMatch?] at h
      | some st => simp only [Pattern.reflectMatch?, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]; rfl
    | .boolean b, a, s, o, v, _, _, h, hs, hcp, hf, hm, _ => by
      cases s with
      | none => simp [Pattern.reflectMatch?] at h
      | some st =>
        simp only [Pattern.reflectMatch?, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, _⟩ := h
        obtain ⟨_, hst⟩ := hs st rfl
        simp only [PatternFits] at hf
        obtain ⟨ob, rfl, hob⟩ := hcp.observed (s := .boolean) (by rw [← Ty.sort?_norm_core_copy]; exact hf)
        cases ob <;> simp [Observation.sort] at hob
        rename_i b0
        have hsc := hcp.scalar (by simp [Observation.sort]) (by simp [Observation.sort]) (by simpa [Observation.sort] using hf)
        simp only [CopyScalar] at hsc
        subst hsc
        have hb : b = b0 := by simpa [Pattern.toCore, matchVal, patternMatches] using hm
        subst hb
        simp [Pred.interpret, Pred.atomValue, observeAs, hst, Term.interpret, Observation.sort, Observation.compare,
          Comparison.fromEqLt]
    | .character ch, a, s, o, v, _, _, h, hs, hcp, hf, hm, _ => by
      cases s with
      | none => simp [Pattern.reflectMatch?] at h
      | some st =>
        simp only [Pattern.reflectMatch?, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, _⟩ := h
        obtain ⟨_, hst⟩ := hs st rfl
        simp only [PatternFits] at hf
        obtain ⟨ob, rfl, hob⟩ := hcp.observed (s := .character) (by rw [← Ty.sort?_norm_core_copy]; exact hf)
        cases ob <;> simp [Observation.sort] at hob
        rename_i c0
        have hsc := hcp.scalar (by simp [Observation.sort]) (by simp [Observation.sort]) (by simpa [Observation.sort] using hf)
        simp only [CopyScalar] at hsc
        subst hsc
        have hc : ch = c0 := by simpa [Pattern.toCore, matchVal, patternMatches] using hm
        subst hc
        simp [Pred.interpret, Pred.atomValue, observeAs, hst, Term.interpret, Observation.sort, Observation.compare,
          Comparison.fromEqLt]
    | .string str, a, s, o, v, _, _, h, hs, hcp, hf, hm, _ => by
      cases s with
      | none => simp [Pattern.reflectMatch?] at h
      | some st =>
        simp only [Pattern.reflectMatch?, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, _⟩ := h
        obtain ⟨_, hst⟩ := hs st rfl
        simp only [PatternFits] at hf
        obtain ⟨ob, rfl, hob⟩ := hcp.observed (s := .string) (by rw [← Ty.sort?_norm_core_copy]; exact hf)
        cases ob <;> simp [Observation.sort] at hob
        rename_i s0
        have hsc := hcp.scalar (by simp [Observation.sort]) (by simp [Observation.sort]) (by simpa [Observation.sort] using hf)
        simp only [CopyScalar] at hsc
        subst hsc
        have hc : str = s0 := by simpa [Pattern.toCore, matchVal, patternMatches] using hm
        subst hc
        simp [Pred.interpret, Pred.atomValue, observeAs, hst, Term.interpret, Observation.sort, Observation.compare,
          Comparison.fromEqLt]
    | .range lo hi, a, s, o, v, _, _, h, hs, hcp, hf, hm, _ => by
      simp only [PatternFits] at hf
      obtain ⟨hf, ⟨l, rfl⟩, ⟨u, rfl⟩⟩ := hf
      cases s with
      | none => simp [Pattern.reflectMatch?] at h
      | some st =>
        simp [Pattern.reflectMatch?, Const.reflectInt?] at h
        obtain ⟨rfl, _⟩ := h
        obtain ⟨_, hst⟩ := hs st rfl
        obtain ⟨ob, rfl, hob⟩ := hcp.observed (s := .character) (by rw [← Ty.sort?_norm_core_copy]; exact hf)
        cases ob <;> simp [Observation.sort] at hob
        rename_i c0
        have hsc := hcp.scalar (by simp [Observation.sort]) (by simp [Observation.sort]) (by simpa [Observation.sort] using hf)
        simp only [CopyScalar] at hsc
        subst hsc
        simp [Pattern.toCore, matchVal, patternRange, Const.legacy] at hm
        simp [Pred.interpret, Pred.atomValue, observeAs, hst, Term.interpret, Observation.sort, Observation.compare,
          Comparison.fromEqLt]
        have hce : ∀ x y : Char, x.toNat = y.toNat → x = y := fun x y hxy => Char.ext (UInt32.toNat_inj.mp hxy)
        refine ⟨?_, ?_⟩
        · rcases Nat.lt_or_eq_of_le hm.1 with h1 | h1
          · exact .inl h1
          · exact .inr (hce _ _ h1)
        · rcases Nat.lt_or_eq_of_le hm.2 with h1 | h1
          · exact .inl h1
          · exact .inr (hce _ _ h1)
    | .con _ c args, a, s, o, v, _, _, h, hs, hcp, hf, hm, hsa => by
      simp only [PatternFits] at hf
      obtain ⟨d', ts, cd, hcore, hcd, hfit⟩ := hf
      cases s with
      | none => simp [Pattern.reflectMatch?] at h
      | some st =>
        simp only [Pattern.reflectMatch?, Option.bind_some] at h
        obtain ⟨⟨d, fs⟩, hcf, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨⟨p1, b1⟩, hfm, h⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, _⟩ := h
        obtain ⟨hcb, hst⟩ := hs st rfl
        cases hcp with
        | mk hc =>
          rw [hcore] at hc
          cases hc with
          | unobserved h0 => simp [Ty.sort?] at h0
          | sorted h0 hsc =>
            rename_i ob
            simp only [Ty.sort?, Option.some.injEq] at h0
            cases ob <;> simp [Observation.sort] at h0
            exact hsc.elim
          | data hcd0 hcms =>
            rename_i c0 fos cd0 tys vargs
            have hmc : c = c0 ∧ (matchList (Pattern.toCoreList args) vargs).isSome = true := by
              by_cases hc0 : c = c0
              · simp [Pattern.toCore, matchVal, hc0] at hm ⊢; exact hm
              · simp [Pattern.toCore, matchVal, hc0] at hm
            obtain ⟨rfl, hml⟩ := hmc
            rw [hcd] at hcd0; cases hcd0
            have hfe := hB.1 c a d fs cd d' ts hsa hcf hcd hcore
            have hcms' : CopyMeanings cons fs fos vargs := CopyMeanings.of_norm_eq hfe.symm hcms
            have hfit' : PatternsFit cons fs args := PatternsFit.of_norm_eq _ _ hfe.symm args hfit
            have hp1 := reflectMatchFields_true_of_copy hB args st d c 0 fs fos fos vargs p1 b1 hfm hcb hst
              (List.drop_zero) hcms' hfit' hml (hB.2 c a d fs hsa hcf)
            refine reflectAnd_interpret_of ?_ hp1
            simp [Pred.interpret, Pred.atomValue, observeAs, hst, Observation.sort]
    | .list before rest after, a, s, o, v, _, _, h, hs, hcp, hf, hm, hsa => by
      cases rest
      all_goals
        simp only [PatternFits] at hf
        obtain ⟨e, hcore, hfb, hfa⟩ := hf
        cases s with
        | none => simp [Pattern.reflectMatch?] at h
        | some st =>
          simp only [Pattern.reflectMatch?, Option.bind_some] at h
          split at h
          · next e0 hstrip =>
            obtain ⟨⟨p1, b1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
            obtain ⟨⟨p2, b2⟩, h2, h⟩ := Option.map_eq_some_iff.mp h
            simp only [Prod.mk.injEq] at h
            obtain ⟨rfl, _⟩ := h
            obtain ⟨_, hst⟩ := hs st rfl
            have he0 : e0.Support (· ∈ B.formation.atoms) := by
              have := (Ty.support_core_iff _ a).mpr hsa
              rw [Ty.core_eq_stripTopRefinements, hstrip] at this
              simpa only [Ty.Support] using this
            have hcore' : a.norm.core = .list e0.norm := by
              rw [Ty.core_norm, Ty.core_eq_stripTopRefinements, hstrip]; rfl
            rw [hcore'] at hcore
            cases hcore
            have hfb' := PatternsFitEach.of_norm_eq (Ty.norm_idem e0) before hfb
            have hfa' := PatternsFitEach.of_norm_eq (Ty.norm_idem e0) after hfa
            cases hcp with
            | mk hc =>
              rw [hcore'] at hc
              cases hc with
              | unobserved h0 => simp [Ty.sort?] at h0
              | sorted h0 hsc =>
                rename_i ob
                simp only [Ty.sort?, Option.some.injEq] at h0
                cases ob <;> simp [Observation.sort] at h0
                exact hsc.elim
              | list hce =>
                rename_i xs vs
                have hlv := hce.length_eq
                have hlb : (Pattern.toCoreList before).length = before.length := by
                  rw [Pattern.toCoreList_eq_map, List.length_map]
                have hla : (Pattern.toCoreList after).length = after.length := by
                  rw [Pattern.toCoreList_eq_map, List.length_map]
                have hgb : ∀ j : Nat, (Pattern.toCoreList before)[j]? = before[j]?.map Pattern.toCore := by
                  intro j; rw [Pattern.toCoreList_eq_map, List.getElem?_map]
                have hga : ∀ j : Nat, (Pattern.toCoreList after)[j]? = after[j]?.map Pattern.toCore := by
                  intro j; rw [Pattern.toCoreList_eq_map, List.getElem?_map]
                simp only [Pattern.toCore, matchVal, Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ↓reduceIte] at hm
                split at hm
                · next hcond =>
                  obtain ⟨hml, hmr⟩ :
                      (matchList (Pattern.toCoreList before) (vs.take (Pattern.toCoreList before).length)).isSome = true ∧
                      (matchList (Pattern.toCoreList after)
                        (vs.drop (vs.length - (Pattern.toCoreList after).length))).isSome = true := by
                    revert hm
                    cases matchList (Pattern.toCoreList before) (vs.take (Pattern.toCoreList before).length) <;>
                      cases matchList (Pattern.toCoreList after)
                        (vs.drop (vs.length - (Pattern.toCoreList after).length)) <;> simp
                  rw [hlb] at hml
                  rw [hla] at hmr
                  have hnm : before.length + after.length ≤ xs.length := by
                    rw [hlb, hla, hlv] at hcond
                    first | omega | (simp at hcond; omega)
                  -- 要素の項の解釈
                  have helem : ∀ (kt : Term) (j : Nat) (q : Pattern) (o : Option Observation)
                      (rd : Option (DataName × ErasedTyList)) (t : Term), PatternFits cons e0 q → q ≠ .wild → q ≠ .var → xs[j]? = some o →
                      CopyMeaning cons e0 o (vs[j]?.getD (.const .unit)) →
                      kt.interpret ι η = some (.integer (j : Int)) →
                      reflectElemValue? e0 st kt rd = some (some t) →
                      t.FieldChainBase ∧ t.interpret ι η = o := by
                    intro kt j q o _ t hfq hq1 hq2 hxj hcm hk ht
                    obtain ⟨so, hso, hnt⟩ := PatternFits.observedSort q hfq hq1 hq2
                    have hslot : e0.erase.reflectSlot = .fixed so := by
                      rw [ErasedTy.reflectSlot_erase]; exact Ty.reflectSlot_of_sort e0 hso
                    simp only [reflectElemValue?, hslot, Option.some.injEq] at ht
                    subst ht
                    refine ⟨by simp [listAtTerm, Term.FieldChainBase], ?_⟩
                    obtain ⟨x, rfl, hx⟩ := hcm.observed hso
                    have hjl : j < xs.length := (List.getElem?_eq_some_iff.mp hxj).1
                    rw [Term.interpret_listAtTerm, hst, hk]
                    have hft : Observation.filterTarget (some x) = some x := by
                      cases x <;> simp [Observation.filterTarget]
                      exact absurd hx.symm (hnt _)
                    have hxj' : xs[j] = some x := by
                      rw [List.getElem?_eq_getElem hjl, Option.some.injEq] at hxj; exact hxj
                    have hev : LogicBuiltin.eval .listAt [some (.listValue xs), some (.integer (j : Int))] = some x := by
                      simp [LogicBuiltin.eval, hjl, hxj', hft]
                    rw [Observation.alignTo_some_list, Observation.alignTo_some_integer, hev]
                    simp [Observation.alignTo, hx]
                  refine reflectAnd_interpret_of ?_ (reflectAnd_interpret_of ?_ ?_)
                  · rw [hlb, hla, hlv] at hcond
                    simp [Pred.interpret, Pred.atomValue, integerAs, observeAs, Term.interpret, hst,
                      Observation.measure, Observation.sort] <;> omega
                  · refine reflectMatchElems_true_of_copy hB before e0 _ 0 xs vs p1 b1 h1 ?_ he0
                    intro j q hq
                    have hj : j < before.length := (List.getElem?_eq_some_iff.mp hq).1
                    obtain ⟨w, hw, hmv⟩ := matchList_get hml (by rw [hgb, hq]; rfl)
                    rw [List.getElem?_take_of_lt hj] at hw
                    obtain ⟨o, ho⟩ : ∃ o, xs[j]? = some o := by
                      have : j < xs.length := by omega
                      exact ⟨_, List.getElem?_eq_getElem this⟩
                    have hcm : CopyMeaning cons e0 o w := (hce.get ho hw).of_norm_eq (Ty.norm_idem e0)
                    refine ⟨o, w, by simpa using ho, by simpa using hw, hcm, hmv, hfb'.get hq, ?_⟩
                    intro hq1 hq2 t ht
                    exact helem _ j q o _ t (hfb'.get hq) hq1 hq2 ho (by rw [hw]; exact hcm)
                      rfl (by simpa using ht)
                  · refine reflectMatchElems_true_of_copy hB after e0 _ 0 (xs.drop (xs.length - after.length))
                      (vs.drop (vs.length - after.length)) p2 b2 h2 ?_ he0
                    intro j q hq
                    have hj : j < after.length := (List.getElem?_eq_some_iff.mp hq).1
                    obtain ⟨w, hw, hmv⟩ := matchList_get hmr (by rw [hga, hq]; rfl)
                    rw [List.getElem?_drop] at hw
                    obtain ⟨o, ho⟩ : ∃ o, xs[xs.length - after.length + j]? = some o := by
                      have : xs.length - after.length + j < xs.length := by omega
                      exact ⟨_, List.getElem?_eq_getElem this⟩
                    rw [hlv] at hw
                    have hcm : CopyMeaning cons e0 o w := (hce.get ho hw).of_norm_eq (Ty.norm_idem e0)
                    refine ⟨o, w, by simpa [List.getElem?_drop] using ho, by simpa [List.getElem?_drop, hlv] using hw,
                      hcm, hmv, hfa'.get hq, ?_⟩
                    intro hq1 hq2 t ht
                    refine helem _ (xs.length - after.length + j) q o _ t (hfa'.get hq) hq1 hq2 ho
                      (by rw [← hlv] at hw ⊢; rw [hw]; exact hcm) ?_ (by simpa using ht)
                    rw [Term.interpret_patternLength hst]
                    congr 2
                    omega
                · simp at hm
          · simp at h
    | .record c n positions args, a, s, o, v, _, _, h, hs, hcp, hf, hm, hsa => by
      simp only [PatternFits] at hf
      obtain ⟨d', ts, cd, hcore, hcd, hfit⟩ := hf
      cases s with
      | none => simp [Pattern.reflectMatch?] at h
      | some st =>
        simp only [Pattern.reflectMatch?, Option.bind_some] at h
        obtain ⟨⟨d, fs⟩, hcf, h⟩ := Option.bind_eq_some_iff.mp h
        split at h
        · next hok =>
          obtain ⟨⟨p1, b1⟩, hfm, h⟩ := Option.map_eq_some_iff.mp h
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, _⟩ := h
          obtain ⟨hcb, hst⟩ := hs st rfl
          simp only [Bool.and_eq_true] at hok
          obtain ⟨hpl, _, hnd, hlt⟩ := recordPatPositionsOkB_iff.mp hok.2
          cases hcp with
          | mk hc =>
            rw [hcore] at hc
            cases hc with
            | unobserved h0 => simp [Ty.sort?] at h0
            | sorted h0 hsc =>
              rename_i ob
              simp only [Ty.sort?, Option.some.injEq] at h0
              cases ob <;> simp [Observation.sort] at h0
              exact hsc.elim
            | data hcd0 hcms =>
              rename_i c0 fos cd0 tys vargs
              have hmc : c = c0 ∧
                  (matchList (recordFields n positions (Pattern.toCoreList args) .wild) vargs).isSome = true := by
                by_cases hc0 : c = c0
                · simp [Pattern.toCore, matchVal, hc0] at hm ⊢; exact hm
                · simp [Pattern.toCore, matchVal, hc0] at hm
              obtain ⟨rfl, hml⟩ := hmc
              rw [hcd] at hcd0; cases hcd0
              have hfe := hB.1 c a d fs cd d' ts hsa hcf hcd hcore
              have hcms' : CopyMeanings cons fs fos vargs := CopyMeanings.of_norm_eq hfe.symm hcms
              have hfit' : PatternsFitAt cons fs positions args := PatternsFitAt.of_norm_eq hfe.symm _ _ hfit
              have hw : ∀ (j k : Nat) (q : Pattern), positions[j]? = some k → args[j]? = some q →
                  ∃ w, vargs[k]? = some w ∧ (matchVal q.toCore w).isSome = true := by
                intro j k q hk hq
                obtain ⟨hj, hk'⟩ := List.getElem?_eq_some_iff.mp hk
                have hlen : (Pattern.toCoreList args).length = positions.length := by
                  rw [Pattern.toCoreList_eq_map, List.length_map, hpl]
                have hja : j < (Pattern.toCoreList args).length := by rw [hlen]; exact hj
                have hr := recordFields_getElem_written (n := n) Pat.wild hnd hlen hlt hj
                rw [hk'] at hr
                have hqc : (Pattern.toCoreList args)[j]? = some q.toCore := by
                  rw [Pattern.toCoreList_eq_map, List.getElem?_map, hq]; rfl
                rw [List.getElem?_eq_getElem hja] at hqc
                exact matchList_get hml (by rw [hr]; exact hqc)
              have hp1 := reflectMatchRecord_true_of_copy hB positions args st d c fs fos vargs p1 _ hfm hcb hst
                hcms' hfit' hw (hB.2 c a d fs hsa hcf)
              refine reflectAnd_interpret_of ?_ hp1
              simp [Pred.interpret, Pred.atomValue, observeAs, hst, Observation.sort]
        · simp at h
    | .integer _, _, _, _, _, _, _, _, _, _, hf, _, _ | .negInt _, _, _, _, _, _, _, _, _, _, hf, _, _ => by
      simp [PatternFits] at hf
  /-- record のパターンの書いた欄の版。位置の欄の値が書いた欄のパターンに照合することを前提に置く。 -/
  theorem reflectMatchRecord_true_of_copy {B : ReflectBodyEnv} {cons : ConName → Option ConDecl}
      (hB : ReflectFieldsAgree B cons) :
      (ks : List Nat) → (args : List Pattern) → (st : Term) → (d : DataName) → (c : ConName) → (fs : List Ty) →
      (full : List (Option Observation)) → (vs : List Val) → (g : Pred) →
      (bs : List (Nat × List (Option Term × Ty))) →
      Pattern.reflectMatchRecord? B st d c fs ks args = some (g, bs) → st.FieldChainBase →
      st.interpret ι η = some (.dataValue c full) → CopyMeanings cons fs full vs → PatternsFitAt cons fs ks args →
      (∀ (j k : Nat) (q : Pattern), ks[j]? = some k → args[j]? = some q →
        ∃ w, vs[k]? = some w ∧ (matchVal q.toCore w).isSome = true) →
      (∀ f ∈ fs, f.Support (· ∈ B.formation.atoms)) → g.interpret ι η = true
    | [], [], _, _, _, _, _, _, _, _, h, _, _, _, _, _, _ => by
      simp only [Pattern.reflectMatchRecord?, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]; rfl
    | [], _ :: _, _, _, _, _, _, _, _, _, _, _, _, _, hf, _, _ => by simp [PatternsFitAt] at hf
    | _ :: _, [], _, _, _, _, _, _, _, _, _, _, _, _, hf, _, _ => by simp [PatternsFitAt] at hf
    | k :: ks, q :: qs, st, d, c, fs, full, vs, g, bs, h, hcb, hst, hcms, hf, hw, hfs => by
      simp only [PatternsFitAt] at hf
      obtain ⟨⟨fty, hfk, hfq⟩, hfr⟩ := hf
      have hw' : ∀ (j k' : Nat) (q' : Pattern), ks[j]? = some k' → qs[j]? = some q' →
          ∃ w, vs[k']? = some w ∧ (matchVal q'.toCore w).isSome = true :=
        fun j k' q' h1 h2 => hw (j + 1) k' q' (by simpa using h1) (by simpa using h2)
      by_cases hq : q = .wild
      · subst hq
        rw [Pattern.reflectMatchRecord?] at h
        obtain ⟨fty', hfk', h⟩ := Option.bind_eq_some_iff.mp h
        rw [hfk] at hfk'; cases hfk'
        obtain ⟨⟨p1, b1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨⟨p2, b2⟩, h2, h⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq, Option.some.injEq] at h h1
        obtain ⟨rfl, _⟩ := h
        obtain ⟨rfl, _⟩ := h1
        exact reflectAnd_interpret_of rfl
          (reflectMatchRecord_true_of_copy hB ks qs st d c fs full vs p2 b2 h2 hcb hst hcms hfr hw' hfs)
      rw [Pattern.reflectMatchRecord?] at h
      obtain ⟨fty', hfk', h⟩ := Option.bind_eq_some_iff.mp h
      rw [hfk] at hfk'; cases hfk'
      obtain ⟨fo, fv, hk, hv, hfo⟩ := CopyMeanings.get hcms hfk
      obtain ⟨w, hw0, hmw⟩ := hw 0 k q rfl rfl
      rw [hv] at hw0; cases hw0
      split at h
      · exact absurd rfl hq
      obtain ⟨⟨p1, b1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨p2, b2⟩, h2, h⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h
      have hp2 := reflectMatchRecord_true_of_copy hB ks qs st d c fs full vs p2 b2 h2 hcb hst hcms hfr hw' hfs
      refine reflectAnd_interpret_of ?_ hp2
      obtain ⟨t, ht, h1⟩ := Option.bind_eq_some_iff.mp h1
      refine reflectMatch_true_of_copy hB q fty t fo fv p1 b1 h1 ?_ hfo hfq hmw (hfs fty (List.mem_of_getElem? hfk))
      intro t' ht'
      subst ht'
      simp only [reflectFieldTerm?, Option.bind_some, reflectFieldValue?] at ht
      split at ht
      · next so hso =>
        simp only [Option.some.injEq] at ht
        subst ht
        refine ⟨hcb, ?_⟩
        have hsort : fty.sort? = some so := by
          rw [ErasedTy.reflectSlot_erase] at hso; exact (Ty.reflectSlot_fixed_iff fty).mp hso
        obtain ⟨x, rfl, hx⟩ := hfo.observed hsort
        rw [Term.interpret_field_chain hcb, hst]
        simp [Observation.projectField, hk, hx]
      · simp at ht
      · simp at ht
  /-- 構成子の欄の列の版。 -/
  theorem reflectMatchFields_true_of_copy {B : ReflectBodyEnv} {cons : ConName → Option ConDecl}
      (hB : ReflectFieldsAgree B cons) :
      (args : List Pattern) → (st : Term) → (d : DataName) → (c : ConName) → (k : Nat) → (fs : List Ty) →
      (full fos : List (Option Observation)) → (vs : List Val) → (g : Pred) → (bs : List (Option Term × Ty)) →
      Pattern.reflectMatchFields? B st d c k fs args = some (g, bs) → st.FieldChainBase →
      st.interpret ι η = some (.dataValue c full) → full.drop k = fos → CopyMeanings cons fs fos vs →
      PatternsFit cons fs args → (matchList (Pattern.toCoreList args) vs).isSome = true →
      (∀ f ∈ fs, f.Support (· ∈ B.formation.atoms)) → g.interpret ι η = true
    | [], _, _, _, _, [], _, _, _, _, _, h, _, _, _, _, _, _, _ => by
      simp only [Pattern.reflectMatchFields?, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]; rfl
    | [], _, _, _, _, _ :: _, _, _, _, _, _, _, _, _, _, _, hf, _, _ => by simp [PatternsFit] at hf
    | _ :: _, _, _, _, _, [], _, _, _, _, _, _, _, _, _, _, hf, _, _ => by simp [PatternsFit] at hf
    | q :: qs, st, d, c, k, fty :: ftys, full, fos, vs, g, bs, h, hcb, hst, hdrop, hcms, hf, hm, hfs => by
      simp only [PatternsFit] at hf
      cases hcms with
      | cons hfo hrest =>
        rename_i fo fos' fv fvs
        have hm' : (matchVal q.toCore fv).isSome = true ∧ (matchList (Pattern.toCoreList qs) fvs).isSome = true := by
          simp only [Pattern.toCoreList, matchList] at hm
          cases h1 : matchVal q.toCore fv <;> cases h2 : matchList (Pattern.toCoreList qs) fvs <;> simp_all
        have hk : full[k]? = some fo := by
          have := congrArg List.head? hdrop
          simpa [List.head?_drop] using this
        have hdrop' : full.drop (k + 1) = fos' := by
          rw [← List.drop_drop, hdrop]; rfl
        by_cases hq : q = .wild
        · subst hq
          rw [Pattern.reflectMatchFields?] at h
          obtain ⟨⟨p1, b1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨⟨p2, b2⟩, h2, h⟩ := Option.map_eq_some_iff.mp h
          simp only [Prod.mk.injEq, Option.some.injEq] at h h1
          obtain ⟨rfl, _⟩ := h
          obtain ⟨rfl, _⟩ := h1
          exact reflectAnd_interpret_of rfl (reflectMatchFields_true_of_copy hB qs st d c (k + 1) ftys full fos' fvs
            p2 b2 h2 hcb hst hdrop' hrest hf.2 hm'.2 (fun f hf' => hfs f (List.mem_cons_of_mem _ hf')))
        rw [Pattern.reflectMatchFields?] at h
        rotate_left
        · exact hq
        obtain ⟨⟨p1, b1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨⟨p2, b2⟩, h2, h⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, _⟩ := h
        have hp2 := reflectMatchFields_true_of_copy hB qs st d c (k + 1) ftys full fos' fvs p2 b2 h2 hcb hst hdrop'
          hrest hf.2 hm'.2 (fun f hf' => hfs f (List.mem_cons_of_mem _ hf'))
        refine reflectAnd_interpret_of ?_ hp2
        obtain ⟨t, ht, h1⟩ := Option.bind_eq_some_iff.mp h1
        refine reflectMatch_true_of_copy hB q fty t fo fv p1 b1 h1 ?_ hfo hf.1 hm'.1 (hfs fty List.mem_cons_self)
        intro t' ht'
        subst ht'
        simp only [reflectFieldTerm?, Option.bind_some, reflectFieldValue?] at ht
        split at ht
        · next so hso =>
          simp only [Option.some.injEq] at ht
          subst ht
          refine ⟨hcb, ?_⟩
          have hsort : fty.sort? = some so := by
            rw [ErasedTy.reflectSlot_erase] at hso; exact (Ty.reflectSlot_fixed_iff fty).mp hso
          obtain ⟨x, rfl, hx⟩ := hfo.observed hsort
          rw [Term.interpret_field_chain hcb, hst]
          simp [Observation.projectField, hk, hx]
        · simp at ht
        · simp at ht
  /-- リストの要素のパターンの版。位置 `j` の要素の観測・値・写し・照合・型付けと、要素の項の解釈を前提に置く。 -/
  theorem reflectMatchElems_true_of_copy {B : ReflectBodyEnv} {cons : ConName → Option ConDecl}
      (hB : ReflectFieldsAgree B cons) :
      (qs : List Pattern) → (e : Ty) → (atK : Nat → Option (Option Term)) → (k : Nat) →
      (os : List (Option Observation)) → (vs : List Val) → (g : Pred) → (bs : List (Option Term × Ty)) →
      Pattern.reflectMatchElems? B e atK k qs = some (g, bs) →
      (∀ (j : Nat) (q : Pattern), qs[j]? = some q → ∃ o v, os[k + j]? = some o ∧ vs[k + j]? = some v ∧
        CopyMeaning cons e o v ∧ (matchVal q.toCore v).isSome = true ∧ PatternFits cons e q ∧
        (q ≠ .wild → q ≠ .var → ∀ t, atK (k + j) = some (some t) → t.FieldChainBase ∧ t.interpret ι η = o)) →
      e.Support (· ∈ B.formation.atoms) → g.interpret ι η = true
    | [], _, _, _, _, _, _, _, h, _, _ => by
      simp only [Pattern.reflectMatchElems?, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]; rfl
    | q :: qs, e, atK, k, os, vs, g, bs, h, H, hse => by
      have H' : ∀ (j : Nat) (q' : Pattern), qs[j]? = some q' → ∃ o v, os[k + 1 + j]? = some o ∧
          vs[k + 1 + j]? = some v ∧ CopyMeaning cons e o v ∧ (matchVal q'.toCore v).isSome = true ∧
          PatternFits cons e q' ∧
          (q' ≠ .wild → q' ≠ .var → ∀ t, atK (k + 1 + j) = some (some t) → t.FieldChainBase ∧ t.interpret ι η = o) := by
        intro j q' hq'
        rw [show k + 1 + j = k + (j + 1) by omega]
        exact H (j + 1) q' (by simpa using hq')
      obtain ⟨o, v, _, _, hcm, hmv, hfq, hat⟩ := H 0 q rfl
      simp only [Nat.add_zero] at hat
      by_cases hq : q = .wild
      · subst hq
        rw [Pattern.reflectMatchElems?] at h
        obtain ⟨⟨p1, b1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨⟨p2, b2⟩, h2, h⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq, Option.some.injEq] at h h1
        obtain ⟨rfl, _⟩ := h
        obtain ⟨rfl, _⟩ := h1
        exact reflectAnd_interpret_of rfl (reflectMatchElems_true_of_copy hB qs e atK (k + 1) os vs p2 b2 h2 H' hse)
      rw [Pattern.reflectMatchElems?] at h
      rotate_left
      · exact hq
      obtain ⟨⟨p1, b1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨p2, b2⟩, h2, h⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h
      refine reflectAnd_interpret_of ?_ (reflectMatchElems_true_of_copy hB qs e atK (k + 1) os vs p2 b2 h2 H' hse)
      obtain ⟨s', hs', h1⟩ := Option.bind_eq_some_iff.mp h1
      by_cases hqv : q = .var
      · subst hqv
        simp only [Pattern.reflectMatch?, Option.some.injEq, Prod.mk.injEq] at h1
        rw [← h1.1]; rfl
      · exact reflectMatch_true_of_copy hB q e s' o v p1 b1 h1 (fun t ht => by subst ht; exact hat hq hqv t hs')
          hcm hfq hmv hse
end

/-- 網羅の判定から観測の側の照合へ: 網羅の判定が通り、照合する値の項の解釈が数学の意味を満たし、全ての選択肢のパターンが
型に合い写しが作れれば、照合の条件が真になる選択肢がある（整数・真偽値の型の版 `reflectMatch_integer_covered_of_check`・
`reflectMatch_boolean_covered_of_check` の、一般の型の版）。 -/
theorem reflectMatch_covered_of_copy {cons : ConName → Option ConDecl} {q : Check.Input} {view : CoverageView}
    {a : Ty} {ps : List Pattern} (hcc : CtorsComplete q.D.core q.formation.ctors)
    (hex : Check.exhaustive q view a (ps.map Pattern.toCore) = true) (hc : ∀ c, cons c = q.D.core.cons c)
    {B : ReflectBodyEnv} (hB : ReflectFieldsAgree B cons) {s : Term} (hs : s.FieldChainBase)
    (hsa : a.Support (· ∈ B.formation.atoms))
    (hm : MathMeaning cons ι η a (s.interpret ι η)) (hfit : ∀ p ∈ ps, PatternFits cons a p)
    (hok : ∀ p ∈ ps, ∃ g bs, p.reflectMatch? B (some s) a = some (g, bs)) :
    ∃ p ∈ ps, ∃ g bs, p.reflectMatch? B (some s) a = some (g, bs) ∧ g.interpret ι η = true := by
  obtain ⟨v, hcp, p', hp', hmv⟩ := math_exhaustive_copy hcc hex hc hm
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
  obtain ⟨g, bs, hr⟩ := hok p hp
  exact ⟨p, hp, g, bs, hr, reflectMatch_true_of_copy hB p a (some s) _ v g bs hr
    (fun t ht => by cases ht; exact ⟨hs, rfl⟩) hcp (hfit p hp) hmv hsa⟩

/-- 写しの宣言と構成子の表の一致は、パターンの宣言の対応（`ReflectPatternDeclsAgree`）と形成の入力の健全性から得る:
写しの欄の型は、宣言の欄の型を照合する型の型引数で具体化した型（有限化の原子の上では正規化と一致する）である。 -/
theorem ReflectFieldsAgree.of_decls {q : Check.Input} {B : ReflectBodyEnv} (hD : ReflectPatternDeclsAgree q B)
    (hq : q.formation.Sound q.D.core) : ReflectFieldsAgree B q.D.core.cons := by
  have hfs : ∀ c a d fs, a.Support (· ∈ B.formation.atoms) → B.conFields? c a = some (d, fs) →
      ∃ ts₂ cd, a.stripTopRefinements = .data d ts₂ ∧ q.D.core.cons c = some cd ∧
        Ty.SupportList (· ∈ q.formation.atoms) ts₂ ∧ fs = cd.args.map (Ty.subst ts₂ []) ∧
        ∀ A ∈ cd.args, A.Support (· ∈ q.formation.atoms) := by
    intro c a d fs hsa h
    obtain ⟨ts₂, cd, hstrip, hcd, _, _, rfl⟩ := ReflectBodyEnv.conFields?_some h
    rw [hD.cons] at hcd
    have hcd' : q.D.core.cons c = some cd := hcd
    have hAs : ∀ A ∈ cd.args, A.Support (· ∈ q.formation.atoms) := Ty.SupportList.iff.mp (hq.fields c cd hcd')
    have hts₂ : Ty.SupportList (· ∈ q.formation.atoms) ts₂ := by
      rw [hD.atoms] at hsa
      have := (Ty.support_core_iff _ a).mpr hsa
      rw [Ty.core_eq_stripTopRefinements, hstrip] at this
      simpa only [Ty.Support] using this
    refine ⟨ts₂, cd, hstrip, hcd', hts₂, ?_, hAs⟩
    rw [hD.fields c cd hcd, hD.substTy]
    exact List.map_congr_left fun A hA => CheckFormation.substTy_eq (hAs A hA) hts₂ (by simp)
  refine ⟨fun c a d fs cd d' ts hsa h hcd hcore => ?_, fun c a d fs hsa h f hf => ?_⟩
  · obtain ⟨ts₂, cd₂, hstrip, hcd₂, _, rfl, _⟩ := hfs c a d fs hsa h
    rw [hcd] at hcd₂; cases hcd₂
    rw [Ty.core_norm, Ty.core_eq_stripTopRefinements, hstrip] at hcore
    simp only [Ty.norm, Ty.data.injEq] at hcore
    obtain ⟨_, rfl⟩ := hcore
    rw [List.map_congr_left fun A _ => Ty.subst_norm_images A ts₂]
  · obtain ⟨ts₂, cd, _, _, hts₂, rfl, hAs⟩ := hfs c a d fs hsa h
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hf
    rw [hD.atoms]
    have := CheckFormation.substTy_support (es := []) (hAs A hA) hts₂ (by simp)
    rwa [CheckFormation.substTy_eq (hAs A hA) hts₂ (by simp)] at this

end Agree

end ShapeCov
end Benitoite.Release.Refinement
