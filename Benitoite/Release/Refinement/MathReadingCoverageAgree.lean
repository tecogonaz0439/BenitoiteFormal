import Benitoite.Release.Refinement.MathReadingCoverageCopy
import Benitoite.Release.Refinement.MathReadingCallsCovered
import Benitoite.Release.Refinement.MathReadingMeasureModels

/-!
# 写しの値の照合と観測の側の照合の一致

`MathReadingCoverageCopy.lean` の写し（`CopyMeaning`）の値がパターンに照合すれば、そのパターンの写し
（`Pattern.reflectMatch?`）の条件は、照合する値の項の解釈で真である（`reflectMatch_true_of_copy`）。前提は補助の述語に
置く。

- パターンの型付け（`PatternFits`）: `_`・変数、unit・真偽値・文字・文字列の定数、文字の範囲、data の型の構成子の
  パターン（欄のパターンが欄の型に合う）。整数のパターン（`reflectMatch_integer_covered` が扱う）と、リストと record の
  パターンは扱わない。
- 写しの宣言と構成子の表の一致（`ReflectFieldsAgree`）: 本体の写しの構成子の欄の型が、構成子の表の欄の型を具体化した
  型と正規形で等しい。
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
  パターンは data の型の構成子で欄のパターンが欄の型に合う。整数のパターン、リストと record のパターンは扱わない。 -/
  def PatternFits (cons : ConName → Option ConDecl) (a : Ty) : Pattern → Prop
    | .wild | .var => True
    | .unit => a.norm.core.sort? = some .unit
    | .boolean _ => a.norm.core.sort? = some .boolean
    | .character _ => a.norm.core.sort? = some .character
    | .string _ => a.norm.core.sort? = some .string
    | .range lo hi => a.norm.core.sort? = some .character ∧ (∃ l, lo = .character l) ∧ ∃ h, hi = .character h
    | .con _ c args => ∃ d ts cd, a.norm.core = .data d ts ∧ cons c = some cd ∧
        PatternsFit cons (cd.args.map (Ty.subst ts [])) args
    | .integer _ | .negInt _ | .list _ _ _ | .record _ _ _ _ => False
  def PatternsFit (cons : ConName → Option ConDecl) : List Ty → List Pattern → Prop
    | [], [] => True
    | a :: as, p :: ps => PatternFits cons a p ∧ PatternsFit cons as ps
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
    | .integer _, h | .negInt _, h | .list _ _ _, h | .record _ _ _ _, h => by simp [PatternFits] at h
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

/-- 構成子の欄の型が、構成子の表の欄の型を具体化した型と正規形で等しい（本体の写しの宣言と構成子の表の一致）。 -/
def ReflectFieldsAgree (B : ReflectBodyEnv) (cons : ConName → Option ConDecl) : Prop :=
  ∀ c a d fs cd d' ts, B.conFields? c a = some (d, fs) → cons c = some cd → a.norm.core = .data d' ts →
    fs.map Ty.norm = (cd.args.map (Ty.subst ts [])).map Ty.norm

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
      PatternFits cons a p → (matchVal p.toCore v).isSome = true → g.interpret ι η = true
    | .wild, _, _, _, _, _, _, h, _, _, _, _ => by
      simp only [Pattern.reflectMatch?, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]; rfl
    | .var, _, _, _, _, _, _, h, _, _, _, _ => by
      simp only [Pattern.reflectMatch?, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]; rfl
    | .unit, _, s, _, _, _, _, h, _, _, _, _ => by
      cases s with
      | none => simp [Pattern.reflectMatch?] at h
      | some st => simp only [Pattern.reflectMatch?, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]; rfl
    | .boolean b, a, s, o, v, _, _, h, hs, hcp, hf, hm => by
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
    | .character ch, a, s, o, v, _, _, h, hs, hcp, hf, hm => by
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
    | .string str, a, s, o, v, _, _, h, hs, hcp, hf, hm => by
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
    | .range lo hi, a, s, o, v, _, _, h, hs, hcp, hf, hm => by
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
    | .con _ c args, a, s, o, v, _, _, h, hs, hcp, hf, hm => by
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
            have hfe := hB c a d fs cd d' ts hcf hcd hcore
            have hcms' : CopyMeanings cons fs fos vargs := CopyMeanings.of_norm_eq hfe.symm hcms
            have hfit' : PatternsFit cons fs args := PatternsFit.of_norm_eq _ _ hfe.symm args hfit
            have hp1 := reflectMatchFields_true_of_copy hB args st d c 0 fs fos fos vargs p1 b1 hfm hcb hst
              (List.drop_zero) hcms' hfit' hml
            refine reflectAnd_interpret_of ?_ hp1
            simp [Pred.interpret, Pred.atomValue, observeAs, hst, Observation.sort]
    | .integer _, _, _, _, _, _, _, _, _, _, hf, _ | .negInt _, _, _, _, _, _, _, _, _, _, hf, _
    | .list _ _ _, _, _, _, _, _, _, _, _, _, hf, _ | .record _ _ _ _, _, _, _, _, _, _, _, _, _, hf, _ => by
      simp [PatternFits] at hf
  /-- 構成子の欄の列の版。 -/
  theorem reflectMatchFields_true_of_copy {B : ReflectBodyEnv} {cons : ConName → Option ConDecl}
      (hB : ReflectFieldsAgree B cons) :
      (args : List Pattern) → (st : Term) → (d : DataName) → (c : ConName) → (k : Nat) → (fs : List Ty) →
      (full fos : List (Option Observation)) → (vs : List Val) → (g : Pred) → (bs : List (Option Term × Ty)) →
      Pattern.reflectMatchFields? B st d c k fs args = some (g, bs) → st.FieldChainBase →
      st.interpret ι η = some (.dataValue c full) → full.drop k = fos → CopyMeanings cons fs fos vs →
      PatternsFit cons fs args → (matchList (Pattern.toCoreList args) vs).isSome = true → g.interpret ι η = true
    | [], _, _, _, _, [], _, _, _, _, _, h, _, _, _, _, _, _ => by
      simp only [Pattern.reflectMatchFields?, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]; rfl
    | [], _, _, _, _, _ :: _, _, _, _, _, _, _, _, _, _, _, hf, _ => by simp [PatternsFit] at hf
    | _ :: _, _, _, _, _, [], _, _, _, _, _, _, _, _, _, _, hf, _ => by simp [PatternsFit] at hf
    | q :: qs, st, d, c, k, fty :: ftys, full, fos, vs, g, bs, h, hcb, hst, hdrop, hcms, hf, hm => by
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
            p2 b2 h2 hcb hst hdrop' hrest hf.2 hm'.2)
        rw [Pattern.reflectMatchFields?] at h
        rotate_left
        · exact hq
        obtain ⟨⟨p1, b1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨⟨p2, b2⟩, h2, h⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, _⟩ := h
        have hp2 := reflectMatchFields_true_of_copy hB qs st d c (k + 1) ftys full fos' fvs p2 b2 h2 hcb hst hdrop'
          hrest hf.2 hm'.2
        refine reflectAnd_interpret_of ?_ hp2
        obtain ⟨t, ht, h1⟩ := Option.bind_eq_some_iff.mp h1
        refine reflectMatch_true_of_copy hB q fty t fo fv p1 b1 h1 ?_ hfo hf.1 hm'.1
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
end

/-- 網羅の判定から観測の側の照合へ: 網羅の判定が通り、照合する値の項の解釈が数学の意味を満たし、全ての選択肢のパターンが
型に合い写しが作れれば、照合の条件が真になる選択肢がある（整数・真偽値の型の版 `reflectMatch_integer_covered_of_check`・
`reflectMatch_boolean_covered_of_check` の、リストと record のパターンを除く一般の型の版）。 -/
theorem reflectMatch_covered_of_copy {cons : ConName → Option ConDecl} {q : Check.Input} {view : CoverageView}
    {a : Ty} {ps : List Pattern} (hcc : CtorsComplete q.D.core q.formation.ctors)
    (hex : Check.exhaustive q view a (ps.map Pattern.toCore) = true) (hc : ∀ c, cons c = q.D.core.cons c)
    {B : ReflectBodyEnv} (hB : ReflectFieldsAgree B cons) {s : Term} (hs : s.FieldChainBase)
    (hm : MathMeaning cons ι η a (s.interpret ι η)) (hfit : ∀ p ∈ ps, PatternFits cons a p)
    (hok : ∀ p ∈ ps, ∃ g bs, p.reflectMatch? B (some s) a = some (g, bs)) :
    ∃ p ∈ ps, ∃ g bs, p.reflectMatch? B (some s) a = some (g, bs) ∧ g.interpret ι η = true := by
  obtain ⟨v, hcp, p', hp', hmv⟩ := math_exhaustive_copy hcc hex hc hm
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
  obtain ⟨g, bs, hr⟩ := hok p hp
  exact ⟨p, hp, g, bs, hr, reflectMatch_true_of_copy hB p a (some s) _ v g bs hr
    (fun t ht => by cases ht; exact ⟨hs, rfl⟩) hcp (hfit p hp) hmv⟩

end Agree

end ShapeCov
end Benitoite.Release.Refinement
