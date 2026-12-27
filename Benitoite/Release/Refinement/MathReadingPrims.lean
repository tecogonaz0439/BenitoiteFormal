import Benitoite.Release.Refinement.MathReadingOperators
import Benitoite.Release.Refinement.Surface.ReflectPrimRet

/-! # 本体の写しが扱う組込みの呼出しの、数学の意味の帰結

本体の写しは、組込みの呼出しのうち幅を広げる変換を引数の値そのものに、measure を `Term.measure` に、`String.isPattern`・
`String.matches` を正規表現の記号の適用に写す（`reflectPrimValueTerm`）。型付けは同じ呼出しの結果の型を組込みの表の
署名から読む。ここでは、署名の形の判定（`Surface.reflectPrimRetOk`）を通る署名では、写しの値が、引数の値を当てた結果の型の
数学の意味を満たすこと（`ReflectPrimRetMeaning`）を導く。

- 結果の型を読む: 単項は `opRetTy1`、`String.matches` は `opRetTy2` で、判定を通る署名の結果の型は具体化と値の代入で
  変わらない（`opRetTy1_prim`・`opRetTy2_matches`）。
- 値の sort: measure の値と正規表現の記号の適用の値は、引数に依らずそれぞれ整数と真偽値である（`measure_integer`・
  `regexPatternTerm_boolean`・`regexMatchTerm_boolean`）。幅を広げる変換の値は引数の値なので、引数の値が整数であることを
  前提に置く。
- 篩: 等式の篩は両辺が同じ値に読め、正規表現の同値の篩は、値と篩の記号の適用が同じ引数の値の同じ記号の適用に読める。
- `String.charactersIn` は写しが述語に写すので、値の項を持たない。 -/

namespace Benitoite.Release.Refinement.Surface

/-- 写しの組込みの呼出しの値の項。仮引数は、一つなら `.var 0`、二つなら前が `.var 1`、後が `.var 0`。 -/
def reflectPrimValueTerm (b : PrimName) : Option Term :=
  if reflectWideningPrims.contains b then some (.var 0)
  else match reflectMeasurePrim b with
  | some m => some (.measure m (.var 0))
  | none =>
    if b == "String.isPattern" then some (regexPatternTerm (.var 0))
    else if b == "String.matches" then some (regexMatchTerm (.var 1) (.var 0))
    else none

set_option maxHeartbeats 2000000 in
/-- 単項の組込みの結果の型の篩（等式か、正しいパターンかの同値）は、依存列の具体化と値の代入で変わらない。 -/
theorem opRetTy1_prim {q : CheckFormation.Input} {sg : PrimSig} {ts : List Ty} {b : BaseTy} {P : Pred} {r : Ty}
    (hP : P = .eq (.var 0) (.var 1) ∨ (∃ m, P = .eq (.var 0) (.measure m (.var 1))) ∨
      P = predicateIff (boolCond (.var 0) true) (regexPatternAtom (.var 1)))
    (hlen : sg.params.length = 1) (hr : sg.ret = .refined (.base b) P)
    (h : opRetTy1 q sg ts = some r) : r = .refined (.base b) P := by
  unfold opRetTy1 at h
  rw [PrimSig.tel, hr] at h
  rcases hp : sg.params with _ | ⟨p, _ | ⟨p', ps⟩⟩ <;> rw [hp] at hlen <;> simp at hlen
  rw [hp] at h
  rcases hn : sg.names with _ | ⟨n, ns⟩ <;> rw [hn] at h <;>
    rcases hP with rfl | ⟨m, rfl⟩ | rfl <;>
    simp [signatureTel, CheckFormation.instTel, CheckFormation.instRangeTel, CheckFormation.bindValueTel, Tel.rawBind,
      Tel.normWith, Tel.shiftV, Ty.rawBind, Ty.normWith, Ty.shiftV, Ty.refineNorm, Ty.packRefinements, Ty.core,
      Ty.refinementPredicates, Pred.conjuncts, Pred.ofConjuncts, predBind, termBind, termBind?, upValues,
      Tel.argumentsEnv, valEnv, typeEnvAt, SubstEnv.rangesOnly, Val.toTerm?, SubstEnv.up, predicateIff, boolCond,
      regexPatternAtom, regexPatternAtomForm, regexPatternTerm, RegexAtomForm.comparison, RegexAtomForm.constant] at h <;> exact h.symm

set_option maxHeartbeats 2000000 in
/-- 全体の一致の結果の型の篩は、依存列の具体化と値の代入で変わらない。 -/
theorem opRetTy2_matches {q : CheckFormation.Input} {sg : PrimSig} {ts : List Ty} {b : BaseTy} {r : Ty}
    (hlen : sg.params.length = 2)
    (hr : sg.ret = .refined (.base b) (predicateIff (boolCond (.var 0) true) (regexMatchAtom (.var 2) (.var 1))))
    (h : opRetTy2 q sg ts = some r) :
    r = .refined (.base b) (predicateIff (boolCond (.var 0) true) (regexMatchAtom (.var 2) (.var 1))) := by
  unfold opRetTy2 at h
  rw [PrimSig.tel, hr] at h
  rcases hp : sg.params with _ | ⟨p, _ | ⟨p', _ | ⟨p'', ps⟩⟩⟩ <;> rw [hp] at hlen <;> simp at hlen
  rw [hp] at h
  rcases hn : sg.names with _ | ⟨n, _ | ⟨n', ns⟩⟩ <;> rw [hn] at h <;>
    simp [signatureTel, CheckFormation.instTel, CheckFormation.instRangeTel, CheckFormation.bindValueTel, Tel.rawBind,
      Tel.normWith, Tel.shiftV, Ty.rawBind, Ty.normWith, Ty.shiftV, Ty.refineNorm, Ty.packRefinements, Ty.core,
      Ty.refinementPredicates, Pred.conjuncts, Pred.ofConjuncts, predBind, termBind, termBind?, upValues,
      Tel.argumentsEnv, valEnv, typeEnvAt, SubstEnv.rangesOnly, SubstEnv.up, predicateIff, boolCond,
      regexMatchAtom, regexMatchAtomForm, regexMatchTerm, RegexAtomForm.comparison, RegexAtomForm.constant] at h <;> exact h.symm


/-- 真偽値の sort にそろえた観測は真偽値である。 -/
theorem alignTo_boolean (x : Option Observation) :
    ∃ y, Observation.alignTo (some .boolean) x = some (.boolean y) := by
  cases x with
  | none => exact ⟨false, rfl⟩
  | some ob =>
    by_cases hs : ob.sort = .boolean
    · cases ob <;> simp [Observation.sort] at hs
      rename_i v
      exact ⟨v, by simp [Observation.alignTo, Observation.sort]⟩
    · exact ⟨false, by simp [Observation.alignTo, hs, Observation.default]⟩

/-- 正しいパターンかの記号の適用の解釈は真偽値である。 -/
theorem regexPatternTerm_boolean (ι : SymbolModel) (η : ObservationEnvModel) (t : Term) :
    ∃ x, (regexPatternTerm t).interpret ι η = some (.boolean x) := by
  simp only [regexPatternTerm, Term.interpret, regexPatternSig, SortSlot.resolve]
  exact alignTo_boolean _

/-- 全体の一致の記号の適用の解釈は真偽値である。 -/
theorem regexMatchTerm_boolean (ι : SymbolModel) (η : ObservationEnvModel) (t p : Term) :
    ∃ x, (regexMatchTerm t p).interpret ι η = some (.boolean x) := by
  simp only [regexMatchTerm, Term.interpret, regexMatchSig, SortSlot.resolve]
  exact alignTo_boolean _

/-- measure の項の解釈は整数である（読めない観測は既定の 0）。 -/
theorem measure_integer (ι : SymbolModel) (η : ObservationEnvModel) (m : Measure) (t : Term) :
    ∃ n, (Term.measure m t).interpret ι η = some (.integer n) := by
  simp only [Term.interpret]
  cases h : (t.interpret ι η).bind (Observation.measure m) with
  | none => exact ⟨0, rfl⟩
  | some ob =>
    simp only [Option.getD_some]
    obtain ⟨x, _, hx⟩ := Option.bind_eq_some_iff.mp h
    unfold Observation.measure at hx
    obtain ⟨n, _, rfl⟩ := Option.map_eq_some_iff.mp hx
    exact ⟨_, rfl⟩

/-- 幅を広げる変換の値（引数の値そのもの）は、判定を通る署名の結果の型の意味を満たす。 -/
theorem primRet_widen_meaning {q : CheckFormation.Input} {sg : PrimSig} {ts : List Ty} {t : BaseTy}
    (hlen : sg.params.length = 1) (hts : (Ty.base t).sort? = some .integer)
    (hshape : sg.ret = .base t ∨ sg.ret = .refined (.base t) (.eq (.var 0) (.var 1))) :
    ∀ r, opRetTy1 q sg ts = some r → r.Support (· ∈ q.atoms) ∧
      ∀ (cons : ConName → Option ConDecl) (ι : SymbolModel) (η : ObservationEnvModel) (us : List Ty)
        (o : Option Observation), (∃ n, o = some (.integer n)) →
        MathMeaning cons ι (η.withSelf o) (r.subst us []) ((Term.var 0).interpret ι (η.withSelf o)) := by
  intro r hr
  rcases hshape with hret | hret
  · rw [opRetTy1_base hret hr]
    refine ⟨by simp [Ty.Support], fun cons ι η us o ho => ?_⟩
    obtain ⟨n, rfl⟩ := ho
    exact MathMeaning.base_integer hts us n
  · rw [opRetTy1_prim (.inl rfl) hlen hret hr]
    refine ⟨by simp [Ty.Support], fun cons ι η us o ho => ?_⟩
    obtain ⟨n, rfl⟩ := ho
    refine MathMeaning.subst_refined_iff.mpr ⟨MathMeaning.base_integer hts us _, ?_⟩
    simp [Pred.conjuncts, Pred.interpret, Pred.atomValue, integerAs, observeAs, Term.interpret,
      ObservationEnvModel.withSelf, Observation.sort]

/-- measure の値は、判定を通る署名の結果の型の意味を満たす。 -/
theorem primRet_measure_meaning {q : CheckFormation.Input} {sg : PrimSig} {ts : List Ty} {t : BaseTy} {m : Measure}
    (hlen : sg.params.length = 1) (hts : (Ty.base t).sort? = some .integer)
    (hshape : sg.ret = .base t ∨ sg.ret = .refined (.base t) (.eq (.var 0) (.measure m (.var 1)))) :
    ∀ r, opRetTy1 q sg ts = some r → r.Support (· ∈ q.atoms) ∧
      ∀ (cons : ConName → Option ConDecl) (ι : SymbolModel) (η : ObservationEnvModel) (us : List Ty)
        (o : Option Observation),
        MathMeaning cons ι (η.withSelf o) (r.subst us []) ((Term.measure m (.var 0)).interpret ι (η.withSelf o)) := by
  intro r hr
  rcases hshape with hret | hret
  · rw [opRetTy1_base hret hr]
    refine ⟨by simp [Ty.Support], fun cons ι η us o => ?_⟩
    obtain ⟨n, hn⟩ := measure_integer ι (η.withSelf o) m (.var 0)
    rw [hn]
    exact MathMeaning.base_integer hts us n
  · rw [opRetTy1_prim (.inr (.inl ⟨m, rfl⟩)) hlen hret hr]
    refine ⟨by simp [Ty.Support], fun cons ι η us o => ?_⟩
    obtain ⟨n, hn⟩ := measure_integer ι (η.withSelf o) m (.var 0)
    have hn' : (o.bind (Observation.measure m)).getD (.integer 0) = .integer n := by
      simpa [Term.interpret, ObservationEnvModel.withSelf] using hn
    rw [hn]
    refine MathMeaning.subst_refined_iff.mpr ⟨MathMeaning.base_integer hts us _, ?_⟩
    simp [Pred.conjuncts, Pred.interpret, Pred.atomValue, integerAs, observeAs, Term.interpret,
      ObservationEnvModel.withSelf, Observation.sort, hn']

/-- 正しいパターンかの値は、判定を通る署名の結果の型の意味を満たす。 -/
theorem primRet_isPattern_meaning {q : CheckFormation.Input} {sg : PrimSig} {ts : List Ty} {t : BaseTy}
    (hlen : sg.params.length = 1) (hts : (Ty.base t).sort? = some .boolean)
    (hshape : sg.ret = .base t ∨
      sg.ret = .refined (.base t) (predicateIff (boolCond (.var 0) true) (regexPatternAtom (.var 1)))) :
    ∀ r, opRetTy1 q sg ts = some r → r.Support (· ∈ q.atoms) ∧
      ∀ (cons : ConName → Option ConDecl) (ι : SymbolModel) (η : ObservationEnvModel) (us : List Ty)
        (o : Option Observation),
        MathMeaning cons ι (η.withSelf o) (r.subst us []) ((regexPatternTerm (.var 0)).interpret ι (η.withSelf o)) := by
  intro r hr
  rcases hshape with hret | hret
  · rw [opRetTy1_base hret hr]
    refine ⟨by simp [Ty.Support], fun cons ι η us o => ?_⟩
    obtain ⟨x, hx⟩ := regexPatternTerm_boolean ι (η.withSelf o) (.var 0)
    rw [hx]
    exact MathMeaning.base_boolean hts us x
  · rw [opRetTy1_prim (.inr (.inr rfl)) hlen hret hr]
    refine ⟨by simp [Ty.Support], fun cons ι η us o => ?_⟩
    obtain ⟨x, hx⟩ := regexPatternTerm_boolean ι (η.withSelf o) (.var 0)
    rw [hx]
    refine MathMeaning.subst_refined_iff.mpr ⟨MathMeaning.base_boolean hts us _, ?_⟩
    have hx' : (regexPatternTerm (.var 1)).interpret ι ((η.withSelf o).withSelf (some (.boolean x))) =
        some (.boolean x) := by
      rw [← hx]; simp [regexPatternTerm, Term.interpret, symArgs, ObservationEnvModel.withSelf]
    simp [Pred.conjuncts, Pred.interpret, predicateIff, boolCond, regexPatternAtom, regexPatternAtomForm,
      RegexAtomForm.comparison, RegexAtomForm.constant, Pred.atomValue, observeAs, Term.interpret,
      ObservationEnvModel.withSelf, Observation.sort, hx']

/-- 全体の一致の値は、判定を通る署名の結果の型の意味を満たす。 -/
theorem primRet_matches_meaning {q : CheckFormation.Input} {sg : PrimSig} {ts : List Ty} {t : BaseTy}
    (hlen : sg.params.length = 2) (hts : (Ty.base t).sort? = some .boolean)
    (hshape : sg.ret = .base t ∨
      sg.ret = .refined (.base t) (predicateIff (boolCond (.var 0) true) (regexMatchAtom (.var 2) (.var 1)))) :
    ∀ r, opRetTy2 q sg ts = some r → r.Support (· ∈ q.atoms) ∧
      ∀ (cons : ConName → Option ConDecl) (ι : SymbolModel) (η : ObservationEnvModel) (us : List Ty)
        (ol or : Option Observation),
        MathMeaning cons ι ((η.withSelf ol).withSelf or) (r.subst us [])
          ((regexMatchTerm (.var 1) (.var 0)).interpret ι ((η.withSelf ol).withSelf or)) := by
  intro r hr
  rcases hshape with hret | hret
  · rw [opRetTy2_base hret hr]
    refine ⟨by simp [Ty.Support], fun cons ι η us ol or => ?_⟩
    obtain ⟨x, hx⟩ := regexMatchTerm_boolean ι ((η.withSelf ol).withSelf or) (.var 1) (.var 0)
    rw [hx]
    exact MathMeaning.base_boolean hts us x
  · rw [opRetTy2_matches hlen hret hr]
    refine ⟨by simp [Ty.Support], fun cons ι η us ol or => ?_⟩
    obtain ⟨x, hx⟩ := regexMatchTerm_boolean ι ((η.withSelf ol).withSelf or) (.var 1) (.var 0)
    rw [hx]
    refine MathMeaning.subst_refined_iff.mpr ⟨MathMeaning.base_boolean hts us _, ?_⟩
    have hx' : (regexMatchTerm (.var 2) (.var 1)).interpret ι
        (((η.withSelf ol).withSelf or).withSelf (some (.boolean x))) = some (.boolean x) := by
      rw [← hx]; simp [regexMatchTerm, Term.interpret, symArgs, ObservationEnvModel.withSelf]
    simp [Pred.conjuncts, Pred.interpret, predicateIff, boolCond, regexMatchAtom, regexMatchAtomForm,
      RegexAtomForm.comparison, RegexAtomForm.constant, Pred.atomValue, observeAs, Term.interpret,
      ObservationEnvModel.withSelf, Observation.sort, hx']


/-- 写しの組込みの呼出しの値が、署名の結果の型の意味を満たすことの対応。`String.matches` は二項（前の引数の値が `ol`、
後の引数の値が `or`）、ほかは単項（引数の値が `o`）。幅を広げる変換の引数の値は整数であること。 -/
def ReflectPrimRetMeaning (q : CheckFormation.Input) (b : PrimName) (sg : PrimSig) (ts : List Ty) : Prop :=
  ∀ v, reflectPrimValueTerm b = some v →
  if b = "String.matches" then
    ∀ r, opRetTy2 q sg ts = some r → r.Support (· ∈ q.atoms) ∧
      ∀ (cons : ConName → Option ConDecl) (ι : SymbolModel) (η : ObservationEnvModel) (us : List Ty)
        (ol or : Option Observation),
        MathMeaning cons ι ((η.withSelf ol).withSelf or) (r.subst us []) (v.interpret ι ((η.withSelf ol).withSelf or))
  else
    ∀ r, opRetTy1 q sg ts = some r → r.Support (· ∈ q.atoms) ∧
      ∀ (cons : ConName → Option ConDecl) (ι : SymbolModel) (η : ObservationEnvModel) (us : List Ty)
        (o : Option Observation), (reflectWideningPrims.contains b = true → ∃ n, o = some (.integer n)) →
        MathMeaning cons ι (η.withSelf o) (r.subst us []) (v.interpret ι (η.withSelf o))

set_option maxHeartbeats 4000000 in
/-- 結果の型の形の判定を通る署名は、写しの組込みの呼出しの値の数学の意味の対応を満たす。 -/
theorem reflectPrimRetOk_meaning {q : CheckFormation.Input} {b : PrimName} {sg : PrimSig} {ts : List Ty}
    {slot : SortSlot} (hb : reflectPrimResultSlot b = some slot) (h : reflectPrimRetOk b sg = true) :
    ReflectPrimRetMeaning q b sg ts := by
  have hm := ScopeSignatures.lookup_mem hb
  simp only [reflectPrimResultSlots, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  intro v hv
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩
  all_goals
    obtain ⟨hps, t, hts, hshape⟩ := reflectPrimRetOk_shape hb h
    have hlen := congrArg List.length hps
    simp only [List.length_map] at hlen
    simp [reflectPrimParamSorts, reflectWideningPrims, reflectMeasurePrim] at hlen
    simp [reflectPrimRetPred, reflectWideningPrims, reflectMeasurePrim] at hshape
    simp [reflectPrimValueTerm, reflectWideningPrims, reflectMeasurePrim] at hv
  all_goals subst hv
  all_goals split
  all_goals first
    | (rename_i hc; exact absurd hc (by decide))
    | exact primRet_matches_meaning hlen hts hshape
    | (exact fun r hr => ⟨(primRet_widen_meaning hlen hts hshape r hr).1, fun cons ι η us o hw =>
         (primRet_widen_meaning hlen hts hshape r hr).2 cons ι η us o (hw (by decide))⟩)
    | (exact fun r hr => ⟨(primRet_measure_meaning hlen hts hshape r hr).1, fun cons ι η us o _ =>
         (primRet_measure_meaning hlen hts hshape r hr).2 cons ι η us o⟩)
    | (exact fun r hr => ⟨(primRet_isPattern_meaning hlen hts hshape r hr).1, fun cons ι η us o _ =>
         (primRet_isPattern_meaning hlen hts hshape r hr).2 cons ι η us o⟩)

/-- 写しの扱う組込みの署名の、数学の意味の対応。 -/
def ReflectPrimMathAgree (q : Check.Input) : Prop :=
  ∀ b slot sg ts, reflectPrimResultSlot b = some slot → q.B.sig b = some sg → ReflectPrimRetMeaning q.formation b sg ts

/-- 署名の形の対応から、数学の意味の対応が従う。 -/
theorem ReflectPrimRetInputsAgree.math {q : Check.Input} (h : ReflectPrimRetInputsAgree q) : ReflectPrimMathAgree q :=
  fun _ _ _ _ hb hs => reflectPrimRetOk_meaning hb (h _ _ _ hb hs)

end Benitoite.Release.Refinement.Surface
