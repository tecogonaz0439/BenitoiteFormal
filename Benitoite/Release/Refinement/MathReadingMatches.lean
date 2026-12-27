import Benitoite.Release.Refinement.MathReadingPrimCalls

/-! # 全体の一致（`String.matches`）の呼出しの、数学の意味の部品

全体の一致は二つの仮引数（文字列とパターン）を持つ。写しはパターンの位置（仮引数の位置 1）の定数の式を、その文字列の
リテラルの項に置き換える（`reflectArgPlans`）。ここでは、呼出しの腕が使う部品を置く。

- 二つの値の依存列の読み: 二つの値（値の項 `u1`・`u2`）で読んだ結果の型は、署名の篩の述語の引数の位置に `u1`・`u2` を
  置いた型である（`valueSelfEnv2`・`primRetTyAt2_value_eq`）。評価した引数の読み `opRetTy2` の結果の型の意味を、二つの
  値の項の解釈を自己に置いた環境で満たせば、値で読んだ型の意味を満たす（`primRetTyAt2_value_meaning`）。
- 定数のパターンの値: 値の引数の定数のパターンの式は、その文字列の定数である（`Expr.reflectPatternConstant?_value`。
  `PatternValues.constantString?_shape` による）。
- 写しの項: 全体の一致の写しの項の分解（`ReflectTermEnv.primCallObserved?_matches`）と、その解釈
  （`regexMatchTerm_interpret_withSelf`）。 -/

namespace Benitoite.Release.Refinement.Surface


/-- 篩の述語の二つの引数の位置（`.var 2` に一つ目、`.var 1` に二つ目）に値の項 `u1`・`u2` を置く代入。 -/
def valueSelfEnv2 (u1 u2 : Term) : ObservationEnv
  | 0 => some (.var 0)
  | 1 => some (termBind (fun j => some (.var (j + 1))) u2)
  | 2 => some (termBind (fun j => some (.var (j + 1))) u1)
  | j + 3 => some (.var (j + 1))

/-- 依存列の具体化を `k` だけずらし、二つの仮引数に値 `w1`・`w2` を当てた結果の型（`primRetTyAt` の二つの値の版）。 -/
def primRetTyAt2 (q : CheckFormation.Input) (sg : PrimSig) (rs : List RangeExpr) (ts : List Ty) (es : List Eff)
    (k : Nat) (w1 w2 : Val) : Option Ty :=
  match Tel.shiftV k 0 (CheckFormation.instTel q (CheckFormation.instRangeTel q rs sg.tel) ts es) with
  | .param _ _ rest => match CheckFormation.bindValueTel q w1 rest with
    | .param _ _ rest' => match CheckFormation.bindValueTel q w2 rest' with
      | .done a _ => some a
      | _ => none
    | _ => none
  | _ => none

/-- 全ての添字に項を持つ代入では、`termBind?` は `termBind` の値を返す。 -/
theorem termBind?_of_total {σ : ObservationEnv} (hσ : ∀ i, (σ i).isSome) (t : Term) :
    termBind? σ t = some (termBind σ t) := by
  cases t with
  | var i =>
    cases h : σ i with
    | none =>
      have hi := hσ i
      simp [h] at hi
    | some v => simp [termBind?, termBind, h]
  | _ => rfl

/-- 二つずらした項に、先頭に値を置き残りを一つ下げる代入を一つの束縛の下で当てた項は、一つずらした項である。 -/
theorem termBind?_upValues_shift2 {ν : ObservationEnv} (hν0 : (ν 0).isSome) (hν : ∀ j, ν (j + 1) = some (.var j))
    (u : Term) :
    termBind? (upValues ν)
      ((termBind? (fun j => some (Term.var (j + 1))) ((termBind? (fun j => some (Term.var (j + 1))) u).getD
        (Term.integer 0))).getD (Term.integer 0)) =
      some ((termBind? (fun j => some (Term.var (j + 1))) u).getD (Term.integer 0)) := by
  have hσ : ∀ i, ((upValues ν) i).isSome := by
    intro i
    rcases i with _ | _ | i <;> simp [upValues, hν, hν0]
  show termBind? _ (termBind _ (termBind _ u)) = some (termBind _ u)
  rw [termBind?_of_total hσ, termBind_comp, termBind_comp]
  congr 2
  funext i
  simp [termBind?, upValues, hν, termBind]

set_option maxHeartbeats 4000000 in
/-- 全体の一致の結果の型を二つの値で読んだ型は、署名の篩の述語の引数の位置に値の項を置いた型である（`valueSelfEnv2`）。 -/
theorem primRetTyAt2_value_eq {q : CheckFormation.Input} {sg : PrimSig} {rs : List RangeExpr} {ts' : List Ty}
    {es : List Eff} {t : BaseTy}
    (hlen : sg.params.length = 2) {w1 w2 : Val} {u1 u2 : Term} (hv1 : w1.toTerm? = some u1)
    (hv2 : w2.toTerm? = some u2) {a' : Ty}
    (ha : primRetTyAt2 q sg rs ts' es 0 w1 w2 = some a') :
    (sg.ret = .base t → a' = .base t) ∧
    (sg.ret = .refined (.base t) (predicateIff (boolCond (.var 0) true) (regexMatchAtom (.var 2) (.var 1))) →
      a' = .refined (.base t) (predBind (valueSelfEnv2 u1 u2)
        (predicateIff (boolCond (.var 0) true) (regexMatchAtom (.var 2) (.var 1))))) := by
  unfold primRetTyAt2 at ha
  rw [PrimSig.tel] at ha
  rcases hp : sg.params with _ | ⟨p, _ | ⟨p', _ | ⟨p'', ps⟩⟩⟩ <;> rw [hp] at hlen <;> simp at hlen
  rw [hp] at ha
  refine ⟨fun hr => ?_, fun hr => ?_⟩ <;> rw [hr] at ha <;>
  rcases hn : sg.names with _ | ⟨n, _ | ⟨n', ns⟩⟩ <;> rw [hn] at ha <;>
    simp [signatureTel, CheckFormation.instTel, CheckFormation.instRangeTel, CheckFormation.bindValueTel, Tel.rawBind,
      Tel.normWith, Tel.shiftV, Ty.rawBind, Ty.normWith, Ty.shiftV, Ty.refineNorm, Ty.packRefinements, Ty.core,
      Ty.refinementPredicates, Pred.conjuncts, Pred.ofConjuncts, predBind, termBind, termBind?, upValues, hv1, hv2,
      typeEnvAt, SubstEnv.rangesOnly, SubstEnv.up, Tel.argumentsEnv, valEnv, predicateIff, boolCond,
      bindSlots, slotBind, valueSelfEnv2,
      regexMatchAtom, regexMatchAtomForm, regexMatchTerm, RegexAtomForm.comparison, RegexAtomForm.constant] at ha ⊢
  all_goals first | exact ha.symm | (rw [termBind?_upValues_shift2 (by simp [hv2]) (fun j => by simp [Val.toTerm?])] at ha; exact ha.symm)

/-- 二つの値の項を置いた述語の解釈は、値の項の解釈を引数の位置の自己に置いた環境での解釈である。 -/
theorem Pred.interpret_valueSelfEnv2 (ι : SymbolModel) (η : ObservationEnvModel) (r : Option Observation)
    (u1 u2 : Term) (P : Pred) :
    (predBind (valueSelfEnv2 u1 u2) P).interpret ι (η.withSelf r) =
      P.interpret ι (((η.withSelf (u1.interpret ι η)).withSelf (u2.interpret ι η)).withSelf r) := by
  rw [Pred.interpret_bind (Pred.readVarsIn_all (fun i => by rcases i with _ | _ | _ | i <;> rfl) P)]
  congr 1
  funext i
  rcases i with _ | _ | _ | i
  · simp [ObservationEnv.imageModel, valueSelfEnv2, Term.interpret, ObservationEnvModel.withSelf]
  · simp only [ObservationEnv.imageModel, valueSelfEnv2, Option.bind_some, Term.interpret_succ_withSelf]
    simp [ObservationEnvModel.withSelf]
  · simp only [ObservationEnv.imageModel, valueSelfEnv2, Option.bind_some, Term.interpret_succ_withSelf]
    simp [ObservationEnvModel.withSelf]
  · simp [ObservationEnv.imageModel, valueSelfEnv2, Term.interpret, ObservationEnvModel.withSelf]

/-- `opRetTy2` の結果の型の意味を二つの値の項の解釈を自己に置いた環境で満たせば、値で読んだ型の意味を満たす。 -/
theorem primRetTyAt2_value_meaning {q : CheckFormation.Input} {sg : PrimSig} {rs : List RangeExpr} {ts' : List Ty}
    {es : List Eff} {t : BaseTy} (hlen : sg.params.length = 2)
    (hr : sg.ret = .base t ∨
      sg.ret = .refined (.base t) (predicateIff (boolCond (.var 0) true) (regexMatchAtom (.var 2) (.var 1))))
    {w1 w2 : Val} {u1 u2 : Term} (hv1 : w1.toTerm? = some u1) (hv2 : w2.toTerm? = some u2) {a' rt : Ty}
    (ha : primRetTyAt2 q sg rs ts' es 0 w1 w2 = some a') (hrt : opRetTy2 q sg ts' = some rt)
    {cons : ConName → Option ConDecl} {ι : SymbolModel} {ηΓ : ObservationEnvModel} {ts : List Ty}
    {r : Option Observation}
    (hm : MathMeaning cons ι ((ηΓ.withSelf (u1.interpret ι ηΓ)).withSelf (u2.interpret ι ηΓ)) (rt.subst ts []) r) :
    MathMeaning cons ι ηΓ (a'.subst ts []) r := by
  have hA := primRetTyAt2_value_eq (t := t) hlen hv1 hv2 ha
  rcases hr with hr | hr
  · rw [hA.1 hr]
    rw [opRetTy2_base hr hrt] at hm
    rw [Ty.subst_base] at hm ⊢
    exact MathMeaning.unshift_withSelf _ (MathMeaning.unshift_withSelf _ (by simpa [Ty.shiftV] using hm))
  · rw [hA.2 hr]
    rw [opRetTy2_matches hlen hr hrt] at hm
    rw [MathMeaning.subst_refined_iff] at hm ⊢
    obtain ⟨hb, hq⟩ := hm
    refine ⟨?_, ?_⟩
    · rw [Ty.subst_base] at hb ⊢
      exact MathMeaning.unshift_withSelf _ (MathMeaning.unshift_withSelf _ (by simpa [Ty.shiftV] using hb))
    · refine (Pred.interpret_conjuncts _ _).mp ?_
      rw [Pred.interpret_valueSelfEnv2]
      exact (Pred.interpret_conjuncts _ _).mpr hq

set_option maxHeartbeats 4000000 in
/-- 二つの値で読んだ結果の型があれば、評価した引数の読みの結果の型もある。 -/
theorem primRetTyAt2_value_opRetTy2 {q : CheckFormation.Input} {sg : PrimSig} {rs : List RangeExpr} {ts' : List Ty}
    {es : List Eff} {t : BaseTy} (hlen : sg.params.length = 2)
    (hr : sg.ret = .base t ∨
      sg.ret = .refined (.base t) (predicateIff (boolCond (.var 0) true) (regexMatchAtom (.var 2) (.var 1))))
    {w1 w2 : Val} {a' : Ty} (ha : primRetTyAt2 q sg rs ts' es 0 w1 w2 = some a') :
    ∃ rt, opRetTy2 q sg ts' = some rt := by
  unfold primRetTyAt2 at ha
  unfold opRetTy2
  rw [PrimSig.tel] at ha ⊢
  rcases hp : sg.params with _ | ⟨p, _ | ⟨p', _ | ⟨p'', ps⟩⟩⟩ <;> rw [hp] at hlen <;> simp at hlen
  rw [hp] at ha
  rcases hn : sg.names with _ | ⟨n, _ | ⟨n', ns⟩⟩ <;> rw [hn] at ha <;>
    rcases hr with hr | hr <;> rw [hr] at ha ⊢ <;>
    simp [signatureTel, CheckFormation.instTel, CheckFormation.instRangeTel, CheckFormation.bindValueTel, Tel.rawBind,
      Tel.normWith, Tel.shiftV, Ty.rawBind, Ty.normWith, Ty.shiftV, Ty.refineNorm, Ty.packRefinements, Ty.core,
      Ty.refinementPredicates, Pred.conjuncts, Pred.ofConjuncts, predBind, termBind, termBind?, upValues,
      typeEnvAt, SubstEnv.rangesOnly, SubstEnv.up, Tel.argumentsEnv, valEnv, Val.toTerm?, predicateIff, boolCond,
      bindSlots, slotBind,
      regexMatchAtom, regexMatchAtomForm, regexMatchTerm, RegexAtomForm.comparison, RegexAtomForm.constant] at ha ⊢


/-- 文字列の定数の形の式が値なら、値は文字列の定数である。 -/
theorem Expr.argValueOf_stringShape {s : String} {e : Expr} (hs : PatternValues.StringConstantShape s e) :
    ∀ {v : Val}, e.argValueOf? = some v → v = .const (.string s) := by
  induction hs with
  | literal => intro v hv; simp [Expr.argValueOf?, Expr.valueOf?, Literal.toConst] at hv; exact hv.symm
  | paren _ ih => intro v hv; exact ih (by simpa [Expr.argValueOf?] using hv)
  | _ => intro v hv; simp [Expr.argValueOf?, Expr.valueOf?] at hv

/-- 値の引数の定数のパターンの式は、その文字列の定数である。 -/
theorem Expr.reflectPatternConstant?_value {e : Expr} {str : String} {v : Val}
    (hpc : e.reflectPatternConstant? = some str) (hv : e.argValueOf? = some v) : v = .const (.string str) := by
  unfold Expr.reflectPatternConstant? at hpc
  split at hpc
  · exact Expr.argValueOf_stringShape (PatternValues.constantString?_shape hpc) hv
  · cases hpc

/-- 全体の一致の組込みの写しの項の分解。 -/
theorem ReflectTermEnv.primCallObserved?_matches {E : ReflectTermEnv} {ts : List Ty} {positions : List Nat}
    {srcs : List Expr} {ys : List (Term × ErasedTy)} {t : Term} {a : ErasedTy}
    (h : E.primCallObserved? "String.matches" ts positions srcs ys = some (t, a)) :
    ts = [] ∧ ∃ x p, reflectArgsInOrder 2 positions ys = some [x, p] ∧ t = regexMatchTerm x.1 p.1 ∧
      a = .sort .boolean := by
  unfold ReflectTermEnv.primCallObserved? at h
  split at h
  · cases h
  simp only [show (reflectWideningPrims.contains "String.matches") = false from by decide,
    show ("String.matches" == "String.matches") = true from rfl, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hc
    split at h
    · rename_i x p hxp
      split at h
      · cases h
        exact ⟨hc.1, x, p, hxp, rfl, rfl⟩
      · cases h
    · cases h
  · cases h

/-- 全体の一致の写しの項の解釈は、二つの引数の項の解釈を自己に置いた環境での `regexMatchTerm (.var 1) (.var 0)` の解釈
である。 -/
theorem regexMatchTerm_interpret_withSelf (ι : SymbolModel) (η η' : ObservationEnvModel) (x p : Term) :
    (regexMatchTerm x p).interpret ι η =
      (regexMatchTerm (.var 1) (.var 0)).interpret ι
        ((η'.withSelf (x.interpret ι η)).withSelf (p.interpret ι η)) := by
  simp [regexMatchTerm, Term.interpret, symArgs, ObservationEnvModel.withSelf]

end Benitoite.Release.Refinement.Surface
