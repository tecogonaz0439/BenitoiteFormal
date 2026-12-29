import Benitoite.Release.Refinement.MathReadingPrimCalls

/-! # 全体の一致（`String.matches`）の呼出しの、数学の意味の部品

全体の一致は二つの仮引数（文字列とパターン）を持つ。写しはパターンの位置（仮引数の位置 1）の定数の式を、その文字列の
リテラルの項に置き換える（`reflectArgPlans`）。ここでは、呼出しの腕が使う部品を置く。

- 二つの値の依存列の読み: 二つの値（値の項 `u1`・`u2`）で読んだ結果の型は、署名の篩の述語の引数の位置に `u1`・`u2` を
  置いた型である（`valueSelfEnv2`・`primRetTyAt2_value_eq`）。評価した引数の読み `opRetTy2` の結果の型の意味を、二つの
  値の項の解釈を自己に置いた環境で満たせば、値で読んだ型の意味を満たす（`primRetTyAt2_value_meaning`）。
- 定数のパターンの値: 値の引数の定数のパターンの式は、その文字列の定数である（`Expr.reflectPatternConstant?_value`。
  `PatternValues.constantString?_eval` による）。
- 写しの項: 全体の一致の写しの項の分解（`ReflectTermEnv.primCallObserved?_matches`）と、その解釈
  （`regexMatchTerm_interpret_withSelf`）。写しが通れば、位置の列は `[0, 1]` か `[1, 0]` である
  （`ReflectTermEnv.primCall?_matches_positions`）。
- 引数の写し: 二つの値の引数の列の写しは、引数ごとの扱い（写すか、定数のパターンの文字列の項に置くか。`MatchesPlanOk`）
  の写しの列である（`Exprs.reflectCasesList?_values2`・`reflectArgPlans_matches_heads`）。どちらの扱いの場合の列も、
  引数の値の項の解釈に等しい観測を持つ（`Expr.valueArg_translate_meaning`・`Expr.patternConst_value_meaning`）。
- 腕: 二つの引数がどちらも値の呼出し（`E_CallDirectValues`）の言明（`Expr.MathMeaningAtIn.callMatchesValues`）。
- 評価する定数のパターン: 写しが定数のパターンと読む式の検査の型の意味（`Check.checkExprAt_patternConst_math`）。
- 腕: 評価する引数のある呼出し（`E_CallDirect`）の言明（`Expr.MathMeaningAtIn.callMatchesDirect`）。依存列の深さ `k` で
  値の引数を `· + k` だけずらして当てた検査から、値の局所の変数が外の文脈を指すこと（`CheckArguments.arg_localsIn_shift`）、
  評価した引数の観測の列を前に置いた環境が仮引数を足した文脈の意味を満たすこと
  （`ObservationEnvModel.MathCtxSubst.bindParams`）を使い、二つの値の読み（`Check.matchesValsTel_math`）を外の環境に
  戻す（`Check.matchesDirect_math`）。
- 腕: 右辺が引数のある全体の一致の呼出しのパイプ（`E_PipeCallDirect`。`s |> String.matches("a.c")`）の言明
  （`Expr.MathMeaningAtIn.pipeCallMatches`）。左辺と引数を依存列に束縛し、結果の型は案内の二つ目の型である。 -/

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
    {es : List Eff} {k : Nat} {t : BaseTy}
    (hlen : sg.params.length = 2) {w1 w2 : Val} {u1 u2 : Term} (hv1 : w1.toTerm? = some u1)
    (hv2 : w2.toTerm? = some u2) {a' : Ty}
    (ha : primRetTyAt2 q sg rs ts' es k w1 w2 = some a') :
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
    {es : List Eff} {k : Nat} {t : BaseTy} (hlen : sg.params.length = 2)
    (hr : sg.ret = .base t ∨
      sg.ret = .refined (.base t) (predicateIff (boolCond (.var 0) true) (regexMatchAtom (.var 2) (.var 1))))
    {w1 w2 : Val} {u1 u2 : Term} (hv1 : w1.toTerm? = some u1) (hv2 : w2.toTerm? = some u2) {a' rt : Ty}
    (ha : primRetTyAt2 q sg rs ts' es k w1 w2 = some a') (hrt : opRetTy2 q sg ts' = some rt)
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
    {es : List Eff} {k : Nat} {t : BaseTy} (hlen : sg.params.length = 2)
    (hr : sg.ret = .base t ∨
      sg.ret = .refined (.base t) (predicateIff (boolCond (.var 0) true) (regexMatchAtom (.var 2) (.var 1))))
    {w1 w2 : Val} {a' : Ty} (ha : primRetTyAt2 q sg rs ts' es k w1 w2 = some a') :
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


/-- 文字列の定数の計算の形の式が値なら、値は文字列の定数である。 -/
theorem Expr.argValueOf_stringEval {s : String} {e : Expr} (hs : PatternValues.StringConstantEval s e) :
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
  · exact Expr.argValueOf_stringEval (PatternValues.constantString?_eval hpc) hv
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


/-- 署名の形の対応の下で、全体の一致の署名は二つの仮引数を持ち、結果の型は真偽値の基本型か、正規表現の所属の篩の型である。 -/
theorem ReflectPrimRetAgree.matches_shape {B : Builtins} (hpa : ReflectPrimRetAgree B) {sg : PrimSig}
    (hsg : B.sig "String.matches" = some sg) :
    sg.params.length = 2 ∧ ∃ t, (Ty.base t).sort? = some .boolean ∧
      (sg.ret = .base t ∨
        sg.ret = .refined (.base t) (predicateIff (boolCond (.var 0) true) (regexMatchAtom (.var 2) (.var 1)))) := by
  have hb : reflectPrimResultSlot "String.matches" = some (.fixed .boolean) := by rfl
  obtain ⟨hn, t, hs, hr⟩ := reflectPrimRetOk_shape hb (hpa _ _ sg hb hsg)
  have hl : sg.params.length = 2 := by
    have := congrArg List.length hn
    have h2 : (reflectPrimParamSorts "String.matches").length = 2 := by decide
    simpa [h2] using this
  refine ⟨hl, t, hs, ?_⟩
  rcases hr with hr | ⟨P, hP, hr⟩
  · exact .inl hr
  · have hP' : reflectPrimRetPred "String.matches" =
        some (predicateIff (boolCond (.var 0) true) (regexMatchAtom (.var 2) (.var 1))) := by rfl
    rw [hP'] at hP
    cases hP
    exact .inr hr

/-- 二つの引数を宣言の順に並べ直せる位置の列は、`[0, 1]` か `[1, 0]` である。 -/
theorem reflectArgsInOrder_two_positions {α : Type} {positions : List Nat} {ys zs : List α}
    (h : reflectArgsInOrder 2 positions ys = some zs) : positions = [0, 1] ∨ positions = [1, 0] := by
  unfold reflectArgsInOrder at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨hp, hy⟩ := hc
    rcases positions with _ | ⟨a, _ | ⟨b, _ | ⟨c, ps⟩⟩⟩ <;> simp at hp
    rcases ys with _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, ys⟩⟩⟩ <;> simp at hy
    rcases a with _ | _ | a <;> rcases b with _ | _ | b <;>
      simp [List.range, List.range.loop, List.mapM, List.mapM.loop, List.idxOf?, List.findIdx?, List.findIdx?.go]
        at h ⊢
  · cases h

/-- 二つの子の直積の写しが通れば、二つの子の場合のどの組にも作る関数が値を返す。 -/
theorem reflectCombine_two_mem {bd : List ReflectValue → Option ReflectValue} {cs1 cs2 cs : List ReflectSlotCase}
    (h : reflectCombine [cs1, cs2] bd = some cs) {c1 c2 : ReflectSlotCase} (h1 : c1 ∈ cs1) (h2 : c2 ∈ cs2) :
    ∃ z, bd [c1.2, c2.2] = some z := by
  unfold reflectCombine reflectCombineProd at h
  obtain ⟨ys, hys, -⟩ := Option.map_eq_some_iff.mp h
  have hin : (reflectAnd c1.1 (reflectAnd c2.1 .truth), [c1.2, c2.2]) ∈ reflectProduct [cs1, cs2] := by
    simp only [reflectProduct, List.mem_flatMap, List.map_cons, List.map_nil, List.mem_map, List.mem_singleton]
    exact ⟨c1, h1, _, ⟨c2, h2, rfl⟩, rfl⟩
  obtain ⟨y, hy⟩ := List.mapM_some_mem' hys _ hin
  obtain ⟨y', hy', -⟩ := Option.map_eq_some_iff.mp hy
  exact ⟨y', hy'⟩

section
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}

/-- 写す値の引数の写しの場合の列は、引数の値の項の解釈に等しい観測を持つ。 -/
theorem Expr.valueArg_translate_meaning {cons : ConName → Option ConDecl} {Q : CallCond} {E : ReflectTermEnv}
    {path : List Pred} {ηΓ : ObservationEnvModel} {Γ : Ctx}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hL : E.MathLocals ι η ηΓ Γ)
    (hQ : E.LocalsCallsAll ι η Q path) (hp : ∀ x ∈ path, x.interpret ι η = true)
    {e : Expr} {v : Val} {u : Term} (hev : e.argValueOf? = some v) (hu : v.toTerm? = some u) (hlv : v.LocalsIn Γ)
    {o : ReflectSlotOut} (ho : reflectTermOut? E e = some o) :
    ReflectCasesMeaning ι η Q (· = u.interpret ι ηΓ) o.cases := by
  unfold reflectTermOut? at ho
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp ho
  have hfv := Expr.fieldValueOf_eq_of_argValueOf e hev
  have hxi : x.1.bind (Term.interpret ι η) = u.interpret ι ηΓ := by
    rw [Expr.reflectValue?_argValue_interpret hL hev hx hlv, hu, Option.bind_some]
  refine ⟨reflectTermCases_callsAll (by simp [Pred.CallsAll, Pred.atomCallsAll])
    (fun _ t ht => Expr.reflectValue?_callsAll_of_fieldValue (hQ hp) e
      (Expr.fieldValueOf_isSome_of_argValueOf e (by simp [hev])) x hx t ht), ?_⟩
  have hmt := reflectTermCases_meaning (ι := ι) (η := η) (M := (· = u.interpret ι ηΓ)) (g := .truth) (x := x)
    (fun _ => ⟨hxi, fun hb t ht =>
      Expr.reflectValue?_fieldValue_boolean hη hL e hfv hx hlv (by simpa using hb) t ht⟩)
  exact ⟨hmt.1 rfl, hmt.2⟩

/-- 定数のパターンに置いた文字列の項の場合の列は、パターンの値の項の解釈に等しい観測を持つ。 -/
theorem Expr.patternConst_value_meaning {Q : CallCond} {e : Expr} {v : Val} {u : Term} {str : String}
    {ηΓ : ObservationEnvModel}
    (hev : e.argValueOf? = some v) (hu : v.toTerm? = some u) (hpc : e.reflectPatternConstant? = some str) :
    ReflectCasesMeaning ι η Q (· = u.interpret ι ηΓ) (reflectTermCases .truth (some (.string str), .sort .string)) := by
  have hv := Expr.reflectPatternConstant?_value hpc hev
  subst hv
  simp only [Val.toTerm?, Option.some.injEq] at hu
  subst hu
  refine ⟨reflectTermCases_callsAll (by simp [Pred.CallsAll, Pred.atomCallsAll])
    (fun _ t ht => by simp at ht; subst ht; simp [Term.CallsAll]), ?_⟩
  have hmt := reflectTermCases_meaning (ι := ι) (η := η) (M := (· = (Term.string str).interpret ι ηΓ)) (g := .truth)
    (x := (some (.string str), .sort .string))
    (fun _ => ⟨by simp [Term.interpret], fun hb => by simp at hb⟩)
  exact ⟨hmt.1 rfl, hmt.2⟩

end


/-- 二つの値の依存列の具体化の検査の分解（`valsTel_two_args`）に、二つ目の値を当てた結果の型と検査の型の一致を足した版。 -/
theorem CheckArguments.valsTel_two_args_done {q : CheckFormation.Input} {D : Declarations} {B : Builtins}
    {sat : SatDec} {C : TypeCtx} {Γ0 : Ctx} {k : Nat} {Γ : Ctx} {Φ : List Pred} {limit : Nat} {path : List Nat}
    {v w : Val} {T : Tel} {r : Ty} {e : Eff} {gs : List ElemGuide}
    (h : CheckArguments.valsTel q D B sat C Γ0 k Γ Φ limit path [v, w] T r e gs = true) :
    ∃ n a rest n' a'' rest' b g c b' g' c' a' e', T = .param n a rest ∧ gs = [.mk b g c, .mk b' g' c'] ∧
      CheckArguments.arg q D B sat C Γ0 k Γ Φ limit (path ++ [1]) v b g = true ∧
      CheckSubtyping.LeCertificate.checkAs (r := q.reading) q.atoms D.core Γ Φ limit b a c = true ∧
      CheckFormation.bindValueTel q v rest = .param n' a'' rest' ∧
      CheckArguments.arg q D B sat C Γ0 k Γ Φ limit (path ++ [2] ++ [1]) w b' g' = true ∧
      CheckSubtyping.LeCertificate.checkAs (r := q.reading) q.atoms D.core Γ Φ limit b' a'' c' = true ∧
      CheckFormation.bindValueTel q w rest' = .done a' e' ∧ CheckCompare.rawTyEq q.atoms a' r = true := by
  match T, gs, h with
  | .param n a rest, .mk b g c :: gs, h =>
    simp only [CheckArguments.valsTel, Bool.and_eq_true] at h
    obtain ⟨-, ha1, hc1, h⟩ := h
    match hb : CheckFormation.bindValueTel q v rest, gs, h with
    | .param n' a'' rest', .mk b' g' c' :: gs', h =>
      simp only [CheckArguments.valsTel, Bool.and_eq_true] at h
      obtain ⟨-, ha2, hc2, h⟩ := h
      match hb' : CheckFormation.bindValueTel q w rest', gs', h with
      | .done a' e', [], h =>
        simp only [CheckArguments.valsTel, Bool.and_eq_true] at h
        exact ⟨n, a, rest, n', a'', rest', b, g, c, b', g', c', a', e', rfl, rfl, ha1, hc1, hb, ha2, hc2, hb', h.1⟩
      | .done _ _, _ :: _, h => simp [CheckArguments.valsTel] at h
      | .param .., _, h => simp [CheckArguments.valsTel] at h
    | .param .., [], h => simp [CheckArguments.valsTel] at h
    | .done .., _, h => simp [CheckArguments.valsTel] at h
  | .done .., _, h => simp [CheckArguments.valsTel] at h
  | .param .., [], h => simp [CheckArguments.valsTel] at h


/-- 引数の扱いの一つの写し（`Exprs.reflectCasesList?` の値の引数の一つ分）。 -/
def reflectPlanOut? (E : ReflectTermEnv) (pl : ReflectArgPlan) (e : Expr) : Option ReflectSlotOut :=
  match pl with
  | .fixed t a => some { cases := reflectTermCases .truth (some t, a) }
  | .translate => reflectTermOut? E e

/-- 引数の扱いの一つの写しの場合の列は、真の guard の一つの値の場合の列である。 -/
theorem reflectPlanOut?_cases {E : ReflectTermEnv} {pl : ReflectArgPlan} {e : Expr} {o : ReflectSlotOut}
    (h : reflectPlanOut? E pl e = some o) : ∃ x, o.cases = reflectTermCases .truth x := by
  unfold reflectPlanOut? at h
  cases pl with
  | fixed t a => cases h; exact ⟨(some t, a), rfl⟩
  | translate =>
    unfold reflectTermOut? at h
    obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨x, rfl⟩

/-- 真の guard の一つの値の場合の列は空でない。 -/
theorem reflectTermCases_truth_nonempty (x : ReflectValue) : ∃ c, c ∈ reflectTermCases .truth x := by
  obtain ⟨t?, a⟩ := x
  cases t? with
  | none => exact ⟨(.truth, none, a), by simp [reflectTermCases]⟩
  | some t =>
    by_cases hb : (a == .sort .boolean) = true
    · simp only [reflectTermCases, hb, ↓reduceIte]
      cases reflectBoolAtom t <;> simp [reflectPredCases, reflectLive, reflectAnd, reflectNot]
    · exact ⟨(.truth, some t, a), by simp [reflectTermCases, hb]⟩

/-- 二つの値の引数の列の写しは、引数ごとの扱いの写しの列である。 -/
theorem Exprs.reflectCasesList?_values2 {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred}
    {plans : List ReflectArgPlan} {e1 e2 : Expr} {g : Check.Guide} {os : List ReflectSlotOut} {v1 v2 : Val}
    (hev1 : e1.argValueOf? = some v1) (hev2 : e2.argValueOf? = some v2)
    (h : Exprs.reflectCasesList? B E path true plans (.cons e1 (.cons e2 .nil)) g = some os) :
    ∃ o1 o2, os = [o1, o2] ∧ reflectPlanOut? E (ReflectArgPlan.headOf plans) e1 = some o1 ∧
      reflectPlanOut? E (ReflectArgPlan.headOf plans.tail) e2 = some o2 := by
  unfold Exprs.reflectCasesList? at h
  simp only [hev1, Option.isSome_some, Bool.and_self, ↓reduceIte] at h
  obtain ⟨o1, ho1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨os', hos', rfl⟩ := Option.map_eq_some_iff.mp h
  unfold Exprs.reflectCasesList? at hos'
  simp only [hev2, Option.isSome_some, Bool.and_self, ↓reduceIte] at hos'
  obtain ⟨o2, ho2, hos'⟩ := Option.bind_eq_some_iff.mp hos'
  obtain ⟨os'', hnil, rfl⟩ := Option.map_eq_some_iff.mp hos'
  unfold Exprs.reflectCasesList? at hnil
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hnil
  refine ⟨o1, o2, rfl, ?_, ?_⟩
  · unfold reflectPlanOut?
    exact ho1
  · unfold reflectPlanOut?
    exact ho2

/-- 網羅の判定で飛ばす引数の列は、引数の扱いの列で定数を置く位置の列である。 -/
theorem reflectPatternSkips_eq_plans (f : Expr) (positions : List Nat) (srcs : List Expr) :
    reflectPatternSkips f positions srcs =
      (reflectArgPlans f positions srcs).map (fun pl => match pl with | .translate => false | .fixed _ _ => true) := by
  cases f
  case primName b tys effs ranges =>
    simp only [reflectPatternSkips, reflectArgPlans]
    split
    · rw [List.map_map]
      congr 1
      funext ⟨k, e⟩
      simp only [Function.comp]
      by_cases hk : (k == 1) = true
      · simp only [hk, Bool.true_and, ↓reduceIte]
        cases e.reflectPatternConstant? <;> rfl
      · simp [hk]
    · simp [List.map_map, Function.comp_def]
  all_goals simp [reflectPatternSkips, reflectArgPlans, List.map_map, Function.comp_def]

/-- 先頭の引数を写すなら、網羅の判定は先頭の引数を飛ばさない。 -/
theorem reflectPatternSkips_head_of_translate {f : Expr} {positions : List Nat} {srcs : List Expr}
    (h : ReflectArgPlan.headOf (reflectArgPlans f positions srcs) = .translate) :
    ((reflectPatternSkips f positions srcs).head? == some true) = false := by
  rw [reflectPatternSkips_eq_plans]
  cases hl : reflectArgPlans f positions srcs with
  | nil => rfl
  | cons pl _ =>
    rw [hl] at h
    simp only [ReflectArgPlan.headOf] at h
    subst h
    rfl

/-- 二つ目の引数を写すなら、網羅の判定は二つ目の引数を飛ばさない。 -/
theorem reflectPatternSkips_second_of_translate {f : Expr} {positions : List Nat} {srcs : List Expr}
    (h : ReflectArgPlan.headOf (reflectArgPlans f positions srcs).tail = .translate) :
    ((reflectPatternSkips f positions srcs).tail.head? == some true) = false := by
  rw [reflectPatternSkips_eq_plans, ← List.map_tail]
  cases hl : (reflectArgPlans f positions srcs).tail with
  | nil => rfl
  | cons pl _ =>
    rw [hl] at h
    simp only [ReflectArgPlan.headOf] at h
    subst h
    rfl

theorem reflectPatternSkips_length_le (f : Expr) (positions : List Nat) (srcs : List Expr) :
    (reflectPatternSkips f positions srcs).length ≤ srcs.length := by
  unfold reflectPatternSkips
  split
  · split
    · simp [List.length_zip]; omega
    · simp
  · simp

/-- 二つの引数が共に評価する引数なら、網羅の判定で飛ばす評価する引数の列は、飛ばす引数の列そのものである。 -/
theorem reflectEvaluatedSkips_two_none {f : Expr} {positions : List Nat} {e1 e2 : Expr}
    (h1 : e1.argValueOf? = none) (h2 : e2.argValueOf? = none) :
    reflectEvaluatedSkips f positions (.cons e1 (.cons e2 .nil)) = reflectPatternSkips f positions [e1, e2] := by
  have hlen := reflectPatternSkips_length_le f positions [e1, e2]
  unfold reflectEvaluatedSkips
  simp only [Exprs.reflectList]
  generalize reflectPatternSkips f positions [e1, e2] = sk at hlen ⊢
  match sk, hlen with
  | [], _ => rfl
  | [s0], _ => simp [h1]
  | [s0, s1], _ => simp [h1, h2]

/-- 二つ目の引数が値の引数なら、飛ばす評価する引数の列は、先頭の引数の分だけである。 -/
theorem reflectEvaluatedSkips_second_value {f : Expr} {positions : List Nat} {e1 e2 : Expr} {v : Val}
    (h1 : e1.argValueOf? = none) (h2 : e2.argValueOf? = some v) :
    reflectEvaluatedSkips f positions (.cons e1 (.cons e2 .nil)) = (reflectPatternSkips f positions [e1, e2]).take 1 := by
  have hlen := reflectPatternSkips_length_le f positions [e1, e2]
  unfold reflectEvaluatedSkips
  simp only [Exprs.reflectList]
  generalize reflectPatternSkips f positions [e1, e2] = sk at hlen ⊢
  match sk, hlen with
  | [], _ => rfl
  | [s0], _ => simp [h1]
  | [s0, s1], _ => simp [h1, h2]

/-- 先頭の引数が値の引数なら、飛ばす評価する引数の列は、二つ目の引数の分だけである。 -/
theorem reflectEvaluatedSkips_first_value {f : Expr} {positions : List Nat} {e1 e2 : Expr} {v : Val}
    (h1 : e1.argValueOf? = some v) (h2 : e2.argValueOf? = none) :
    reflectEvaluatedSkips f positions (.cons e1 (.cons e2 .nil)) = (reflectPatternSkips f positions [e1, e2]).drop 1 := by
  have hlen := reflectPatternSkips_length_le f positions [e1, e2]
  unfold reflectEvaluatedSkips
  simp only [Exprs.reflectList]
  generalize reflectPatternSkips f positions [e1, e2] = sk at hlen ⊢
  match sk, hlen with
  | [], _ => rfl
  | [s0], _ => simp [h1]
  | [s0, s1], _ => simp [h1, h2]

theorem List.head?_take_one_bool (l : List Bool) : (l.take 1).head? = l.head? := by cases l <;> rfl

theorem List.head?_drop_one_bool (l : List Bool) : (l.drop 1).head? = l.tail.head? := by cases l <;> rfl

/-- 飛ばす位置の無い列の網羅の判定は、飛ばさない判定である。 -/
theorem Exprs.reflectCoveredSkip_of_false {q : Check.Input} :
    (es : Exprs) → (skips : List Bool) → (g : Check.Guide) → (∀ b ∈ skips, b = false) →
      Exprs.reflectCoveredSkip q es skips g = Exprs.reflectCoveredWith q es g
  | .nil, skips, g, _ => by
    unfold Exprs.reflectCoveredSkip Exprs.reflectCoveredWith
    split <;> simp_all
  | .cons e es, skips, g, h => by
    have hhd : (skips.head? == some true) = false := by
      cases skips with
      | nil => rfl
      | cons b _ => simp [h b List.mem_cons_self]
    have ih' := fun gs => Exprs.reflectCoveredSkip_of_false (q := q) es skips.tail gs
      (fun b hb => h b (List.mem_of_mem_tail hb))
    unfold Exprs.reflectCoveredSkip Exprs.reflectCoveredWith
    split <;> (try (rw [hhd, Bool.false_or])) <;> simp_all

/-- 評価する引数の飛ばす列の要素は、引数の飛ばす列の要素である。 -/
theorem reflectEvaluatedSkips_mem {f : Expr} {positions : List Nat} {args : Exprs} {b : Bool}
    (h : b ∈ reflectEvaluatedSkips f positions args) : b ∈ reflectPatternSkips f positions args.reflectList := by
  unfold reflectEvaluatedSkips at h
  obtain ⟨⟨e, b'⟩, hm, rfl⟩ := List.mem_map.mp h
  exact (List.of_mem_zip (List.mem_filter.mp hm).1).2

/-- 全ての引数を写す呼出しの評価する引数の網羅の判定は、飛ばさない判定である。 -/
theorem reflectCoveredSkip_evaluated_of_translate {q : Check.Input} {f : Expr} {positions : List Nat} {args : Exprs}
    {g : Check.Guide} (h : ∀ pl ∈ reflectArgPlans f positions args.reflectList, pl = .translate) :
    Exprs.reflectCoveredSkip q args.evaluated (reflectEvaluatedSkips f positions args) g =
      args.evaluated.reflectCoveredWith q g := by
  refine Exprs.reflectCoveredSkip_of_false _ _ _ fun b hb => ?_
  have hb' := reflectEvaluatedSkips_mem hb
  rw [reflectPatternSkips_eq_plans] at hb'
  obtain ⟨pl, hpl, rfl⟩ := List.mem_map.mp hb'
  rw [h pl hpl]

/-- 全体の一致の引数の扱いの一つは、写すか、定数のパターンの文字列の項に置くかである。 -/
def MatchesPlanOk (e : Expr) (pl : ReflectArgPlan) : Prop :=
  pl = .translate ∨ ∃ str, e.reflectPatternConstant? = some str ∧ pl = .fixed (.string str) (.sort .string)

/-- 全体の一致の引数の扱いの列の先頭の二つは、それぞれの引数について写すか定数のパターンに置くかである。 -/
theorem reflectArgPlans_matches_heads (ts : List Ty) (es : List Eff) (xs : List RangeIx) (positions : List Nat)
    (e1 e2 : Expr) :
    MatchesPlanOk e1 (ReflectArgPlan.headOf (reflectArgPlans (.primName "String.matches" ts es xs) positions [e1, e2])) ∧
    MatchesPlanOk e2
      (ReflectArgPlan.headOf (reflectArgPlans (.primName "String.matches" ts es xs) positions [e1, e2]).tail) := by
  have hk : ∀ (k : Nat) (e : Expr), MatchesPlanOk e (if k == 1 then
      match e.reflectPatternConstant? with
      | some str => .fixed (.string str) (.sort .string)
      | none => .translate
    else .translate) := by
    intro k e
    split
    · split
      · rename_i str hstr
        exact .inr ⟨str, hstr, rfl⟩
      · exact .inl rfl
    · exact .inl rfl
  have hm : ("String.matches" == "String.matches") = true := rfl
  rcases positions with _ | ⟨a, _ | ⟨b, ps⟩⟩
  · exact ⟨.inl rfl, .inl rfl⟩
  · simp only [reflectArgPlans, hm, ↓reduceIte, List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil,
      ReflectArgPlan.headOf, List.tail_cons]
    exact ⟨hk a e1, .inl rfl⟩
  · simp only [reflectArgPlans, hm, ↓reduceIte, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil,
      ReflectArgPlan.headOf, List.tail_cons]
    exact ⟨hk a e1, hk b e2⟩

/-- 全体の一致の組込みの写しの呼出しが通れば、位置の列は `[0, 1]` か `[1, 0]` である。 -/
theorem ReflectTermEnv.primCall?_matches_positions {E : ReflectTermEnv} {ts : List Ty} {positions : List Nat}
    {srcs : List Expr} {xs : List ReflectValue} {z : ReflectValue}
    (h : E.primCall? "String.matches" ts positions srcs xs = some z) : positions = [0, 1] ∨ positions = [1, 0] := by
  unfold ReflectTermEnv.primCall? at h
  obtain ⟨ys, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨t, a⟩, hpo, -⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨-, x, p, hxp, -⟩ := ReflectTermEnv.primCallObserved?_matches hpo
  exact reflectArgsInOrder_two_positions hxp

/-- 二つの値を当てた依存列の結果の型。 -/
theorem primRetTyAt2_of_bind {q : CheckFormation.Input} {sg : PrimSig} {rs : List RangeExpr} {ts : List Ty}
    {es : List Eff} {w1 w2 : Val} {n n' : String} {a a'' a' : Ty} {rest rest' : Tel} {e' : Eff}
    (hT : CheckFormation.instTel q (CheckFormation.instRangeTel q rs sg.tel) ts es = .param n a rest)
    (hb1 : CheckFormation.bindValueTel q w1 rest = .param n' a'' rest')
    (hb2 : CheckFormation.bindValueTel q w2 rest' = .done a' e') :
    primRetTyAt2 q sg rs ts es 0 w1 w2 = some a' := by
  simp only [primRetTyAt2, Tel.shiftV_zero, hT, hb1, hb2]

section
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}

set_option maxHeartbeats 4000000 in
/-- 二つの値の引数の全体の一致の呼出し（`"abc".matches("a.c")` の形。二つの引数がどちらも値）: 局所の列の対応の下で、
呼出しの式の言明が成り立つ。型付けは値だけの直接の呼出しの規則（`E_CallDirectValues`）で、位置の列は `[0, 1]` か
`[1, 0]`（名前付きの引数）である。写しのパターンの位置は、写すか、定数のパターンの文字列の項に置く。写しの項は宣言の順に
並べた二つの引数の正規表現の所属の項であり、その解釈は、二つの値で読んだ署名の結果の型の意味を満たす。 -/
theorem Expr.MathMeaningAtIn.callMatchesValues {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {ts' : List Ty} {es : List Eff} {xs : List RangeIx}
    {labels : List (Option String)} {positions : List Nat} {e1 e2 : Expr} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hpa : ReflectPrimRetAgree q.B)
    {v1 v2 : Val} (hev1 : e1.argValueOf? = some v1) (hev2 : e2.argValueOf? = some v2) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hL : E.MathLocals ι η ηΓ Γ) (hQ : E.LocalsCallsAll ι η Q path) (hp : ∀ x ∈ path, x.interpret ι η = true) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B
      (.call (.primName "String.matches" ts' es xs) labels positions (.cons e1 (.cons e2 .nil))) q rows Δ C Γ Φ R p E
      path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_call B _ labels _ _)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨os, hos, hout⟩ := Option.bind_eq_some_iff.mp ho
  have hcv : callValues? (.primName "String.matches" ts' es xs) (.cons e1 (.cons e2 .nil)) = some [v1, v2] := by
    simp [callValues?, directCallee, Exprs.values?, Exprs.argPlan, hev1, hev2, planValues?]
  have hrl : (Exprs.cons e1 (.cons e2 .nil)).reflectList = [e1, e2] := rfl
  rw [hrl] at hos hout
  obtain ⟨o1, o2, rfl, ho1, ho2⟩ := Exprs.reflectCasesList?_values2 hev1 hev2 hos
  have hci' : ("String.matches" == "String.charactersIn") = false := rfl
  simp only [reflectCallOut?, reflectOuts, hci', Bool.false_eq_true, ↓reduceIte, List.map_cons,
    List.map_nil] at hout
  obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hout
  have hpos : positions = [0, 1] ∨ positions = [1, 0] := by
    obtain ⟨x1, hx1⟩ := reflectPlanOut?_cases ho1
    obtain ⟨x2, hx2⟩ := reflectPlanOut?_cases ho2
    obtain ⟨c1, hc1⟩ := reflectTermCases_truth_nonempty x1
    obtain ⟨c2, hc2⟩ := reflectTermCases_truth_nonempty x2
    rw [← hx1] at hc1
    rw [← hx2] at hc2
    obtain ⟨z, hz⟩ := reflectCombine_two_mem hcs hc1 hc2
    exact ReflectTermEnv.primCall?_matches_positions hz
  obtain ⟨hok1, hok2⟩ := reflectArgPlans_matches_heads ts' es xs positions e1 e2
  rcases reflectCallGuide?_cases hgs with hd | ⟨_, hv', rfl⟩ | ⟨ts0, effs, rs, hh, hf, hpc, rfl⟩ |
      ⟨ts0, effs, rs, hh, gt, hf, hpc, rfl⟩
  · rcases Check.Guide.reflectChildren_eq_some hd with hu | ⟨r, hh, hr', hn, hl⟩
    · rw [hgp] at hu
      subst hu
      rw [Check.checkExprAt.eq_def] at hc
      simp at hc
    · rw [hgp] at hn
      subst hn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl
      · have hnone := Check.checkExprAt_callDirect_callValues_none hc
        rw [hcv] at hnone
        cases hnone
      · rw [Check.checkExprAt_call_external (.inl rfl) (.inr ⟨_, _, _, _, rfl⟩)] at hc
        cases hc
  · obtain ⟨gs0, hgs0⟩ := Option.isSome_iff_exists.mp hv'
    rcases Check.Guide.reflectChildren_eq_some hgs0 with hu | ⟨r, hh, hr', hn, hl⟩
    · rw [hgp] at hu
      subst hu
      rw [Check.checkExprAt.eq_def] at hc
      simp at hc
    · rw [hgp] at hn
      subst hn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl
      · have hhs : hh.Support q.formation.atoms := by
          simp only [Check.Guide.Support] at hg
          exact hg.1
        obtain ⟨-, t, ds, vs, hhd, hcv', hvt, hsub⟩ := Check.checkExprAt_callDirectValues_vals hc
        rw [hcv] at hcv'
        cases hcv'
        unfold Check.head at hhd
        obtain ⟨rfl, rs, sg, hsg, rfl⟩ := CheckArguments.head_primName_tel_nil hhd
        obtain ⟨hl2, t0, hbt, hret⟩ := hpa.matches_shape hsg
        have hfv1 := Expr.fieldValueOf_eq_of_argValueOf e1 hev1
        obtain ⟨u1, hu1⟩ := Option.isSome_iff_exists.mp (Expr.fieldValueOf_toTerm_isSome e1 hfv1)
        have hfv2 := Expr.fieldValueOf_eq_of_argValueOf e2 hev2
        obtain ⟨u2, hu2⟩ := Option.isSome_iff_exists.mp (Expr.fieldValueOf_toTerm_isSome e2 hfv2)
        have hslot : reflectPrimResultSlot "String.matches" = some (.fixed .boolean) := rfl
        have hpm' := ReflectPrimRetInputsAgree.math (q := q) hpa "String.matches" _ sg ts' hslot hsg
          (regexMatchTerm (.var 1) (.var 0)) rfl
        simp only [ite_true] at hpm'
        simp only [Check.subtype, hr] at hsub
        rcases hpos with rfl | rfl
        all_goals
          first
            | (have hvals : DictEv.toValList [] ++ recordFields [0, 1].length [0, 1] [v1, v2] (.const .unit) =
                  [v1, v2] := by first | rfl | simp [DictEv.toValList, recordFields, fieldAt, List.range, List.range.loop]
               rw [hvals] at hvt)
            | (have hvals : DictEv.toValList [] ++ recordFields [1, 0].length [1, 0] [v1, v2] (.const .unit) =
                  [v2, v1] := by first | rfl | simp [DictEv.toValList, recordFields, fieldAt, List.range, List.range.loop]
               rw [hvals] at hvt)
          unfold Check.valsTel at hvt
          obtain ⟨n, a0, rest, n', a'', rest', b1, g1, c1, b2, g2, c2, a', e', hT, -, harg1, -, hb1, harg2, -, hb2,
            heq⟩ := CheckArguments.valsTel_two_args_done hvt
          have hat := primRetTyAt2_of_bind hT hb1 hb2
          have hlw1 := CheckArguments.arg_localsIn0 g1 _ _ b1 harg1
          have hlw2 := CheckArguments.arg_localsIn0 g2 _ _ b2 harg2
          have hlv1 : v1.LocalsIn Γ := by assumption
          have hlv2 : v2.LocalsIn Γ := by assumption
          have hA := primRetTyAt2_value_eq (t := t0) hl2 (by assumption) (by assumption) hat
          have hsa' : a'.Support (· ∈ q.formation.atoms) := by
            rcases hret with h0 | h0
            · rw [hA.1 h0]
              trivial
            · rw [hA.2 h0]
              simp [Ty.Support]
          obtain ⟨rt, hrt⟩ := primRetTyAt2_value_opRetTy2 hl2 hret hat
          obtain ⟨-, hmm⟩ := hpm' rt hrt
          have hrts : rt.sort? = some .boolean := by
            rcases hret with h0 | h0
            · rw [opRetTy2_base h0 hrt]
              exact hbt
            · rw [opRetTy2_matches hl2 h0 hrt]
              simpa [Ty.sort?] using hbt
          have hty' : a' = hh.ty 0 := (CheckCompare.rawTyEq_spec hsa' (hhs.ty 0)).mp heq
          subst hty'
          have hme1 : ReflectCasesMeaning ι η Q (· = u1.interpret ι ηΓ) o1.cases := by
            rcases hok1 with hpl | ⟨str, hpc, hpl⟩ <;> rw [hpl] at ho1 <;> unfold reflectPlanOut? at ho1
            · exact Expr.valueArg_translate_meaning hη hL hQ hp hev1 hu1 hlv1 ho1
            · cases ho1
              exact Expr.patternConst_value_meaning hev1 hu1 hpc
          have hme2 : ReflectCasesMeaning ι η Q (· = u2.interpret ι ηΓ) o2.cases := by
            rcases hok2 with hpl | ⟨str, hpc, hpl⟩ <;> rw [hpl] at ho2 <;> unfold reflectPlanOut? at ho2
            · exact Expr.valueArg_translate_meaning hη hL hQ hp hev2 hu2 hlv2 ho2
            · cases ho2
              exact Expr.patternConst_value_meaning hev2 hu2 hpc
          refine reflectCombine_meaning (Ms := [(· = u1.interpret ι ηΓ), (· = u2.interpret ι ηΓ)])
            (.cons hme1 (.cons hme2 .nil)) ?_ ?_ hcs
          · intro xs w hx hb
            exact ReflectTermEnv.primCall?_callsAll hx hb
          · intro xs w hx hb
            rcases xs with _ | ⟨⟨ox1, ax1⟩, _ | ⟨⟨ox2, ax2⟩, _ | ⟨x3, xs⟩⟩⟩
            · cases hx
            · cases hx with
              | cons _ h => cases h
            · cases hx with
              | cons hx1 hx' =>
              cases hx' with
              | cons hx2 _ =>
              cases ox1 with
              | none => simp [ReflectTermEnv.primCall?, ReflectValue.observed?] at hb
              | some t1 =>
              cases ox2 with
              | none => simp [ReflectTermEnv.primCall?, ReflectValue.observed?] at hb
              | some t2 =>
              simp only [ReflectTermEnv.primCall?, List.mapM_cons, List.mapM_nil, ReflectValue.observed?,
                Option.pure_def, Option.bind_eq_bind, Option.bind_some] at hb
              obtain ⟨⟨tt, aa⟩, hpo, rfl⟩ := Option.map_eq_some_iff.mp hb
              obtain ⟨-, x, pp, hxp, rfl, rfl⟩ := ReflectTermEnv.primCallObserved?_matches hpo
              simp [reflectArgsInOrder, List.range, List.range.loop, List.mapM, List.mapM.loop, List.idxOf?,
                List.findIdx?, List.findIdx?.go] at hxp
              obtain ⟨rfl, rfl⟩ := hxp
              have hm1 : t1.interpret ι η = u1.interpret ι ηΓ := by simpa using hx1
              have hm2 : t2.interpret ι η = u2.interpret ι ηΓ := by simpa using hx2
              refine ⟨?_, fun _ t' ht' => ?_⟩
              · simp only [Option.bind_some]
                rw [regexMatchTerm_interpret_withSelf ι η ηΓ]
                try dsimp only
                rw [hm1, hm2]
                exact LeCertificate.checkAs_math_transfer_subst hD (hhs.ty 0) ha (hhs.le 0) hsub hη hΦ _
                  (primRetTyAt2_value_meaning hl2 hret (by assumption) (by assumption) hat hrt (hmm cons ι ηΓ ts _ _))
              · cases ht'
                rw [regexMatchTerm_interpret_withSelf ι η ηΓ]
                dsimp only
                rw [hm1, hm2]
                exact MathMeaning.subst_boolean hrts (hmm cons ι ηΓ ts _ _)
            · cases hx with
              | cons _ h => cases h with
                | cons _ h' => cases h'
      · rw [Check.checkExprAt_call_external (.inr rfl) (.inr ⟨_, _, _, _, rfl⟩)] at hc
        cases hc
  · simp only [Expr.primName.injEq] at hf
    exact absurd hf.1 (by decide)
  · simp only [Expr.primName.injEq] at hf
    exact absurd hf.1 (by decide)

end

/-! ## 評価する定数のパターン -/

/-- 基本型の sort と同じ sort を持つ型は、どの原子の条件でも支持を持つ（基本型か、基本型の篩）。 -/
theorem Ty.support_of_sort_eq_base (P : Atom → Prop) (a : Ty) (b : BaseTy) (h : a.sort? = (Ty.base b).sort?) :
    a.Support P := by
  cases a
  case refined a p =>
    simp only [Ty.sort?] at h
    exact Ty.support_of_sort_eq_base P a b h
  all_goals first | (simp [Ty.Support]; done) | (cases b <;> simp [Ty.sort?] at h; done) | skip
termination_by a

private theorem guideSupport_one' {s : List Atom} {r : Check.Rule} {h : Check.Hints} {g' : Check.Guide}
    (hs : (Check.Guide.node r h [g']).Support s) : h.Support s ∧ g'.Support s := by
  simp only [Check.Guide.Support, Check.GuidesSupport] at hs
  exact ⟨hs.1, hs.2.1⟩

private theorem guideSupport_two' {s : List Atom} {r : Check.Rule} {h : Check.Hints} {g1 g2 : Check.Guide}
    (hs : (Check.Guide.node r h [g1, g2]).Support s) : h.Support s ∧ g1.Support s ∧ g2.Support s := by
  simp only [Check.Guide.Support, Check.GuidesSupport] at hs
  exact ⟨hs.1, hs.2.1, hs.2.2.1⟩

set_option hygiene false in
local macro "peeled_two_tac" : tactic => `(tactic| (
  cases g with
  | unknown => rw [Check.checkExprAt.eq_def] at hc; simp at hc
  | failure _ => rw [Check.checkExprAt.eq_def] at hc; simp at hc
  | node r hh cs =>
    rw [Check.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨_, hc⟩ := hc
    cases r
    all_goals first | (simp at hc; done) | (simp [dictValueSig] at hc; done) | skip
    all_goals first
      | (match cs with
          | [g1, g2] => exact ⟨hh, g1, g2, rfl⟩
          | [] => simp at hc
          | [_] => simp at hc
          | _ :: _ :: _ :: _ => simp at hc)
      | (match cs with
          | [g'] =>
            exfalso
            simp only [Check.Guide.reflectPeel] at hp
            have h1 := Check.Guide.reflectPeel_sizeOf g'
            rw [hp] at h1
            simp only [Check.Guide.node.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec] at h1
            omega
          | [] => simp at hc
          | _ :: _ :: _ => simp at hc)))

/-- 層を外した案内で二項演算の式を検査に通せば、案内は二項演算の規則の節点で、子は二つである。 -/
theorem Check.checkExprAt_binary_peeled_inv {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {op : BinOp} {t : Ty} {l r : Expr}
    {a : Ty} {ε : Eff} {g : Check.Guide} (hp : g.reflectPeel = g)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.binary op t l r) a ε g = true) :
    ∃ hh gl gr, g = .node .E_Binary hh [gl, gr] := by
  peeled_two_tac

/-- 層を外した案内で文字列の補間の式を検査に通せば、案内は補間の規則の節点で、子は二つである。 -/
theorem Check.checkExprAt_interpolation_peeled_inv {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx}
    {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {parts : List InterpPart}
    {es fs : Exprs} {a : Ty} {ε : Eff} {g : Check.Guide} (hp : g.reflectPeel = g)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.interpolation parts es fs) a ε g = true) :
    ∃ hh g1 g2, g = .node .E_Interpolation hh [g1, g2] := by
  peeled_two_tac

/-- 補間の規則（`E_Interpolation`）の検査は、検査の型を篩の無い文字列の型と照らす。 -/
theorem Check.checkExprAt_interpolation_ty {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {parts : List InterpPart}
    {es fs : Exprs} {a : Ty} {ε : Eff} {hh : Check.Hints} {cs : List Check.Guide}
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.interpolation parts es fs) a ε (.node .E_Interpolation hh cs)
      = true) :
    CheckCompare.rawTyEq q.formation.atoms (.base .string) a = true := by
  rw [Check.checkExprAt.eq_def] at hc
  dsimp only at hc
  replace hc := (Bool.and_eq_true_iff.mp hc).2
  split at hc
  · simp only [Check.allChecks, Bool.and_eq_true, and_true] at hc
    exact hc.1
  · cases hc

/-- 部分型の証明書の検査（`checkAs`）が通り、目標の型が sort を持てば、元の型の意味を満たす観測は、その sort の観測で
ある。目標の型の支持は要らない（証明書の目標の型は目標の型と構造が等しく、同じ sort を持つ）。 -/
theorem LeCertificate.checkAs_math_sort {s : List Atom} {P : Refinement.Program} {Γ : Ctx}
    {Φ : List Pred} {limit : Nat} {a b : Ty} {cons : ConName → Option ConDecl} {ι : SymbolModel}
    (hD : DataTransport cons ι P) {c : CheckSubtyping.LeCertificate} (ha : a.Support (· ∈ s))
    (hs : c.Supported s) (h : c.checkAs s P Γ Φ limit a b .math = true) {ts : List Ty} {η : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts η Γ) (hΦ : ∀ q ∈ Φ, q.interpret ι η = true)
    {sr : «Sort»} (hb : b.sort? = some sr) (o : Option Observation) (hm : MathMeaning cons ι η (a.subst ts []) o) :
    ∃ ob, o = some ob ∧ ob.sort = sr := by
  have h' := h
  simp only [CheckSubtyping.LeCertificate.checkAs, Bool.and_eq_true] at h'
  have ht := CheckSubtyping.LeCertificate.target_supported hs
  have hst : c.target.sort? = some sr := by
    rw [← hb]
    exact Ty.sort?_of_reflectSlot_eq (tyEqWith_reflectSlot s b c.target h'.1.2)
  have hct : c.checkAs s P Γ Φ limit a c.target .math = true := by
    simp only [CheckSubtyping.LeCertificate.checkAs, Bool.and_eq_true]
    exact ⟨⟨h'.1.1, (CheckCompare.rawTyEq_spec ht ht).mpr rfl⟩, h'.2⟩
  exact MathMeaning.subst_observed (LeCertificate.checkAs_math_transfer_subst hD ha ht hs hct hη hΦ o hm) hst

/-- 二項演算の規則（`E_Binary`）の検査の成功: 署名の一つ目の仮引数の型が sort を持つなら、左の被演算子の観測は、
被演算子の型の意味を満たすとき、その sort の観測である（依存列の具体化の検査が、仮引数に当てた変数を案内の型で検査し、
仮引数の型への証明書を照らす）。 -/
theorem Check.checkExprAt_binary_firstBase {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {op : BinOp} {t : Ty} {l r : Expr} {a : Ty} {ε : Eff} {hh : Check.Hints}
    {gl gr : Check.Guide}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) (hhs : hh.Support q.formation.atoms)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.binary op t l r) a ε (.node .E_Binary hh [gl, gr]) = true)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    ∃ b ts' sg lt ut, q.opPrim (.binary op) t = some (b, ts') ∧ q.B.sig b = some sg ∧
      hh.operatorTypes [t, t] = [lt, ut] ∧
      (lt.Support (· ∈ q.formation.atoms) → ut.Support (· ∈ q.formation.atoms) →
        ∀ ol or, MathMeaning cons ι ηΓ (lt.subst ts []) ol → MathMeaning cons ι ηΓ (ut.subst ts []) or →
          ∀ p0 rest, sg.params = p0 :: rest → ∀ s, p0.sort? = some s →
            ∃ ob, ol = some ob ∧ ob.sort = s) := by
  obtain ⟨b, ts', sg, ds, lt, ut, hop, hhd, hlu, -, -, hv, -⟩ := Check.checkExprAt_binary (p := p) hc
  unfold Check.head at hhd
  obtain ⟨psig, hpsig, rfl⟩ := CheckArguments.head_primName_nil_tel hhd
  unfold Check.valsTel at hv
  obtain ⟨n, a0, rest, n', a1, rest', bb, g, c, bb', g', c', hT, hgs, harg1, hcs1, hb1, harg2, hcs2⟩ :=
    CheckArguments.valsTel_two_args hv
  refine ⟨b, ts', psig, lt, ut, hop, hpsig, hlu, fun hls hus ol or hml hmu => ?_⟩
  have hmu' : MathMeaning cons ι (ηΓ.withSelf ol) ((ut.shiftV 1 0).subst ts []) or := by
    rw [Ty.subst_shiftV_one_closed hη.1]
    exact hmu.shift_withSelf ol
  have hη' : ObservationEnvModel.MathCtxSubst cons ι ts ((ηΓ.withSelf ol).withSelf or) (bindParams Γ [lt, ut]) := by
    rw [bindParams_two]
    exact (hη.extend hml).extend hmu'
  have hΦ' : ∀ x ∈ liftMany 2 Φ, x.interpret ι ((ηΓ.withSelf ol).withSelf or) = true := by
    intro x hx'
    have hx2 : x ∈ (Φ.map Pred.lift).map Pred.lift := hx'
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx2
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    rw [Pred.interpret_lift_withSelf, Pred.interpret_lift_withSelf]
    exact hΦ z hz
  have hctx' : CheckFormation.CtxSupport q.formation.atoms (bindParams Γ [lt, ut]) := by
    rw [bindParams_two]
    exact (hctx.extend hls).extend ((Ty.support_shiftV_iff _ _ _ _).mpr hus)
  have hga : CheckArguments.ElemGuidesSupport q.formation.atoms (hh.args 0) := by
    unfold Check.Hints.args
    cases h0 : hh.arguments[0]? with
    | none => simp [CheckArguments.ElemGuidesSupport]
    | some gs0 => exact hhs.arguments gs0 (List.mem_of_getElem? h0)
  rw [hgs] at hga
  simp only [CheckArguments.ElemGuidesSupport, CheckArguments.ElemGuide.Support] at hga
  obtain ⟨⟨hbb, hg, hc1⟩, -, -⟩ := hga
  simp only [hr] at hcs1
  have hm1 := CheckArguments.arg_var_math (cons := cons) (ts := ts) hr (by decide : 1 < 2) hctx' hη' hΦ' g _ bb hbb hg
    harg1
  simp only [PrimSig.tel] at hT
  intro p0 rest0 hps0 s hs0
  cases hns : psig.names with
  | nil => simp [hns, hps0, signatureTel, CheckFormation.instTel, CheckFormation.instRangeTel, Tel.rawBind,
      Tel.normWith, Tel.shiftV] at hT
  | cons n0 ns =>
  simp only [hns, hps0, signatureTel, CheckFormation.instTel, CheckFormation.instRangeTel, Tel.rawBind, Tel.normWith,
    Tel.shiftV, Tel.param.injEq] at hT
  obtain ⟨-, rfl, rfl⟩ := hT
  have hsa := Ty.sort?_inst_chain q.formation.atoms (SubstEnv.rangesOnly []) (typeEnvAt 0 ts' []) 2 0 p0
    (by rw [hs0]; rfl)
  rw [hs0] at hsa
  exact LeCertificate.checkAs_math_sort hD hbb hc1 hcs1 hη' hΦ' hsa _ hm1

/-- 文字列の連結の検査（`E_Binary` の加算）の数学の意味: 演算子の表と組込みの表が文字列の連結の対応を満たせば、二つの
被演算子の文字列の観測が被演算子の型の意味を満たすとき、連結した文字列の観測は検査の型の意味を満たす。署名の一つ目の
仮引数の型の sort は、左の被演算子の観測の sort（文字列）である（`Check.checkExprAt_binary_firstBase`）。文字列でない sort の
仮引数の型を持つ署名は、この等しさと矛盾する。 -/
theorem Check.checkExprAt_strAdd_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {t : Ty} {l r : Expr} {a : Ty} {ε : Eff} {hh : Check.Hints}
    {gl gr : Check.Guide}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hstr : ReflectStrAddInputsAgree q)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) (ha : a.Support (· ∈ q.formation.atoms))
    (hhs : hh.Support q.formation.atoms)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.binary .add t l r) a ε (.node .E_Binary hh [gl, gr]) = true)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    ∃ lt ut, hh.operatorTypes [t, t] = [lt, ut] ∧
      Check.checkExprAt q rows Δ C Γ Φ R .other (Check.child path 0) l lt ε gl = true ∧
      Check.checkExprAt q rows Δ C Γ Φ R .other (Check.child path 1) r ut ε gr = true ∧
      (lt.Support (· ∈ q.formation.atoms) → ut.Support (· ∈ q.formation.atoms) →
        ∀ sl sr, MathMeaning cons ι ηΓ (lt.subst ts []) (some (.string sl)) →
          MathMeaning cons ι ηΓ (ut.subst ts []) (some (.string sr)) →
          MathMeaning cons ι ηΓ (a.subst ts []) (some (.string (sl ++ sr)))) := by
  obtain ⟨b, ts', sg, lt, ut, hop, hsg, hlu, hl, hr', rt, hrt, hfin⟩ :=
    Check.checkExprAt_binary_math (p := p) hr hD ha hhs hc hη hΦ
  obtain ⟨b2, ts2, sg2, lt2, ut2, hop2, hsg2, hlu2, hfb⟩ :=
    Check.checkExprAt_binary_firstBase (p := p) hr hD hctx hhs hc hη hΦ
  rw [hop] at hop2
  simp only [Option.some.injEq, Prod.mk.injEq] at hop2
  obtain ⟨rfl, rfl⟩ := hop2
  rw [hsg] at hsg2
  simp only [Option.some.injEq] at hsg2
  subst hsg2
  rw [hlu] at hlu2
  simp only [List.cons.injEq, and_true] at hlu2
  obtain ⟨rfl, rfl⟩ := hlu2
  refine ⟨lt, ut, hlu, hl, hr', fun hls hus sl sr hml hmu => ?_⟩
  obtain ⟨-, hsig⟩ := hstr t b ts' hop
  obtain ⟨p0, rest, hps, s0, hs0, hstr0⟩ := hsig sg hsg
  obtain ⟨ob, hob, hobs⟩ := hfb hls hus _ _ hml hmu p0 rest hps s0 hs0
  simp only [Option.some.injEq] at hob
  subst hob
  obtain ⟨bt, hret, hbt⟩ := hstr0 hobs.symm
  have hrt' := opRetTy2_base hret hrt
  subst hrt'
  refine hfin (by simp [Ty.Support]) _ _ _ hml hmu ?_
  exact MathMeaning.subst_of_base (MathMeaning.base_value (o := .string (sl ++ sr)) (by simpa [Observation.sort] using hbt)
    (by simp [Observation.sort]) (by simp [Observation.sort]))

/-- 文字列の定数の式が値を持てば、値の項の解釈は定数の文字列の観測である（値を持つのは括弧で包んだリテラルだけ）。 -/
theorem Expr.stringConstantEval_value {ι : SymbolModel} (η : ObservationEnvModel) {s : String} {e : Expr}
    (hs : PatternValues.StringConstantEval s e) {v : Val} {t : Term} (hv : e.valueOf? = some v)
    (ht : v.toTerm? = some t) : t.interpret ι η = some (.string s) := by
  induction hs generalizing v with
  | literal s =>
    simp only [Expr.valueOf?, Option.some.injEq] at hv
    subst hv
    simp [Literal.toConst, Val.toTerm?] at ht
    subst ht
    simp [Term.interpret]
  | paren _ ih => exact ih (by simpa [Expr.valueOf?] using hv) ht
  | constE => simp [Expr.valueOf?] at hv
  | add => simp [Expr.valueOf?] at hv
  | interpolation => simp [Expr.valueOf?] at hv

/-- 文字列の定数の式の検査の型の数学の意味: 値の計算の形（`PatternValues.StringConstantEval`）の式の検査が通れば、定数の
文字列の観測は検査の型の意味を満たす。定数の式（`E_Const`）の中は、局所を全て隠した文脈と事実の無い前提で検査する。
文字列の連結は、演算子の表と組込みの表の文字列の連結の対応（`ReflectStrAddInputsAgree`）から得る。 -/
theorem Check.checkExprAt_stringConst_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    (x : Expr) {s : String} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    {path : List Nat} {a : Ty} {ε : Eff} {g : Check.Guide} {ηΓ : ObservationEnvModel}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hstr : ReflectStrAddInputsAgree q)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ)
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ y ∈ Φ, y.interpret ι ηΓ = true)
    (hs : PatternValues.StringConstantEval s x) (hes : Check.ExprSupport q x) (ha : a.Support (· ∈ q.formation.atoms))
    (hg : g.Support q.formation.atoms) (hc : Check.checkExprAt q rows Δ C Γ Φ R p path x a ε g = true) :
    MathMeaning cons ι ηΓ (a.subst ts []) (some (.string s)) := by
  refine Check.checkExprAt_layers_math hr hD hη hΦ
    (fun v t hv ht => Expr.stringConstantEval_value ηΓ hs hv ht) ?_ g a ε ha hg hc
  intro g' a' ε' hp ha' hg' hc'
  clear hc hg
  cases hs with
  | literal s =>
    have h2 := Check.checkExprAt_leaf_mathValue (cons := cons) (t := .string s) rfl hr hD hη hΦ rfl g' a' ε' ha' hg' hc'
    simpa [Term.interpret] using h2
  | paren hs' =>
    obtain ⟨hh, ge, rfl, hce⟩ := Check.checkExprAt_paren_peeled_inv hp hc'
    exact Check.checkExprAt_stringConst_math _ hr hD hstr hctx hη hΦ hs' hes ha' (guideSupport_one' hg').2 hce
  | constE ty hs' =>
    obtain ⟨hh, gb, rfl⟩ := Check.checkExprAt_constE_peeled_inv hp hc'
    obtain ⟨hta, hcb⟩ := Check.reflectChecker_const (Δ := Δ) (Φ := Φ) (p := p) (hh := hh) (gb := gb) hc'
    have hta := (CheckCompare.rawTyEq_spec hes.1 ha').mp hta
    subst hta
    exact Check.checkExprAt_stringConst_math _ (q := q.forConstant path) hr hD (hstr.forConstant path)
      (fun i b h => by simp at h) (ObservationEnvModel.MathCtxSubst.hide hη) (fun _ hy => by cases hy) hs' hes.2
      hes.1 (guideSupport_one' hg').2 hcb
  | add ty hl hr2 =>
    obtain ⟨hh, gl, gr, rfl⟩ := Check.checkExprAt_binary_peeled_inv hp hc'
    have hs := guideSupport_two' hg'
    obtain ⟨lt, ut, hlu, hcl, hcr, hfin⟩ := Check.checkExprAt_strAdd_math hr hD hstr hctx ha' hs.1 hc' hη hΦ
    have hlus : lt.Support (· ∈ q.formation.atoms) ∧ ut.Support (· ∈ q.formation.atoms) := by
      have h1 := hs.1.operatorTypes (show Ty.SupportList (· ∈ q.formation.atoms) [ty, ty] from ⟨hes.1, hes.1, trivial⟩)
      rw [hlu] at h1
      exact ⟨h1.1, h1.2.1⟩
    exact hfin hlus.1 hlus.2 _ _
      (Check.checkExprAt_stringConst_math _ hr hD hstr hctx hη hΦ hl hes.2.1 hlus.1 hs.2.1 hcl)
      (Check.checkExprAt_stringConst_math _ hr hD hstr hctx hη hΦ hr2 hes.2.2 hlus.2 hs.2.2 hcr)
  | interpolation s parts es fs =>
    obtain ⟨hh, g1, g2, rfl⟩ := Check.checkExprAt_interpolation_peeled_inv hp hc'
    have h1 := Check.checkExprAt_interpolation_ty hc'
    have h2 := (CheckCompare.rawTyEq_spec (show (Ty.base .string).Support (· ∈ q.formation.atoms) by simp [Ty.Support])
      ha').mp h1
    subst h2
    exact MathMeaning.subst_of_base (MathMeaning.base_value (o := .string s) rfl (by simp [Observation.sort])
      (by simp [Observation.sort]))
termination_by x

/-- 写しが定数のパターンと読む式（`Expr.reflectPatternConstant?`）の検査の型の数学の意味。 -/
theorem Check.checkExprAt_patternConst_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {x : Expr} {str : String} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    {path : List Nat} {a : Ty} {ε : Eff} {g : Check.Guide} {ηΓ : ObservationEnvModel}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hstr : ReflectStrAddInputsAgree q)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ)
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ y ∈ Φ, y.interpret ι ηΓ = true)
    (hpc : x.reflectPatternConstant? = some str) (hes : Check.ExprSupport q x)
    (ha : a.Support (· ∈ q.formation.atoms))
    (hg : g.Support q.formation.atoms) (hc : Check.checkExprAt q rows Δ C Γ Φ R p path x a ε g = true) :
    MathMeaning cons ι ηΓ (a.subst ts []) (some (.string str)) := by
  unfold Expr.reflectPatternConstant? at hpc
  split at hpc
  · exact Check.checkExprAt_stringConst_math x hr hD hstr hctx hη hΦ (PatternValues.constantString?_eval hpc) hes ha
      hg hc
  · cases hpc


section
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}

/-! ## 値と式が混ざる `String.matches` の呼出し -/

mutual
  /-- 依存列の深さ `k`（評価した引数の型の列 `tys` の長さ）の実引数の検査に、値を `· + k` だけずらして当てて通れば、
  元の値の中の局所の変数は全て、外の文脈の型を持つ位置を指す。 -/
  theorem CheckArguments.arg_localsIn_shift {q : CheckFormation.Input} {D : Declarations} {B : Builtins}
      {sat : SatDec} {C : TypeCtx} {Γ0 : Ctx} {tys : List Ty} {Φ : List Pred} {limit : Nat} :
      (g : CheckArguments.ArgGuide) → (path : List Nat) → (v : Val) → (b : Ty) →
      CheckArguments.arg q D B sat C Γ0 tys.length (bindParams Γ0 tys) Φ limit path (v.rename (· + tys.length)) b g =
        true → v.LocalsIn Γ0
    | .var, path, v, b, h => by
      cases v <;> simp [CheckArguments.arg, Val.rename] at h <;> try trivial
      rename_i j
      split at h
      · rename_i b' hb'
        rw [bindParams_getElem?_ge (by omega), Nat.add_sub_cancel] at hb'
        obtain ⟨o, ho, ho'⟩ := Option.map_eq_some_iff.mp hb'
        cases o with
        | none => cases ho'
        | some a => exact ⟨a, ho⟩
      · cases h
    | .dictionary d b0 g0, path, v, b, h => by
      simp only [CheckArguments.arg, Bool.and_eq_true] at h
      obtain ⟨h1, -, h3⟩ := h
      cases v
      case var j =>
        cases d with
        | «local» j' =>
          simp [DictEv.toVal, Val.rename, CheckArguments.valueEq] at h1
          subst h1
          cases g0 <;> simp only [CheckArguments.dict] at h3 <;> try cases h3
          split at h3
          · rename_i cl t' hj
            exact ⟨_, hj⟩
          · cases h3
        | clause s i depth =>
          simp [DictEv.toVal, Val.rename, CheckArguments.valueEq] at h1
          subst h1
          cases g0 <;> simp only [CheckArguments.dict] at h3 <;> try cases h3
          split at h3
          · rename_i cl t' hj
            exact ⟨_, hj⟩
          · cases h3
        | impl => simp [DictEv.toVal, Val.rename, CheckArguments.valueEq] at h1
        | super => simp [DictEv.toVal, Val.rename, CheckArguments.valueEq] at h1
      case con => simp [Val.rename, CheckArguments.valueEq] at h1
      case list => cases d <;> simp [DictEv.toVal, Val.rename, CheckArguments.valueEq] at h1
      all_goals simp [Val.LocalsIn]
    | .const, path, v, b, h => by
      cases v <;> simp [CheckArguments.arg, Val.rename] at h <;> simp [Val.LocalsIn]
    | .con, path, v, b, h => by
      cases v
      case con c ts ws =>
        cases ws with
        | nil => simp [Val.LocalsIn, Val.LocalsInList]
        | cons => simp [CheckArguments.arg, Val.rename, Val.renameList] at h
      all_goals first | (simp [CheckArguments.arg, Val.rename] at h; done) | simp [Val.LocalsIn]
    | .conFields record gs, path, v, b, h => by
      cases v
      case con c ts ws =>
        cases ws with
        | nil => simp [CheckArguments.arg, Val.rename, Val.renameList] at h
        | cons w ws =>
          simp only [CheckArguments.arg, Val.rename, Val.renameList] at h
          split at h
          · simp only [Bool.and_eq_true] at h
            simp only [Val.LocalsIn]
            exact CheckArguments.fields_localsIn_shift _ (w :: ws) _ _ (by simpa [Val.renameList] using h.2.2.2.2.2.1)
          · cases h
      all_goals first | (simp [CheckArguments.arg, Val.rename] at h; done) | simp [Val.LocalsIn]
    | .list gs, path, v, b, h => by
      cases v
      case list vs =>
        cases b
        all_goals first | (simp [CheckArguments.arg, Val.rename] at h; done) | skip
        simp only [Val.LocalsIn]
        simp only [CheckArguments.arg, Val.rename, Bool.and_eq_true] at h
        exact CheckArguments.elems_localsIn_shift _ vs _ _ h.2
      all_goals first | (simp [CheckArguments.arg, Val.rename] at h; done) | simp [Val.LocalsIn]
    | .refine base pred s proof g, path, v, b, h => by
      simp only [CheckArguments.arg] at h
      split at h
      · cases h
      · simp only [Bool.and_eq_true] at h
        exact CheckArguments.arg_localsIn_shift g _ v base h.2.1
  theorem CheckArguments.elems_localsIn_shift {q : CheckFormation.Input} {D : Declarations} {B : Builtins}
      {sat : SatDec} {C : TypeCtx} {Γ0 : Ctx} {tys : List Ty} {Φ : List Pred} {limit : Nat} :
      (path : List Nat) → (vs : List Val) → (a : Ty) → (gs : List CheckArguments.ElemGuide) →
      CheckArguments.elems q D B sat C Γ0 tys.length (bindParams Γ0 tys) Φ limit path
        (Val.renameList (· + tys.length) vs) a gs = true → Val.LocalsInList Γ0 vs
    | _, [], _, _, _ => by simp [Val.LocalsInList]
    | path, v :: vs, a, .mk b g c :: gs, h => by
      simp only [Val.renameList, CheckArguments.elems, Bool.and_eq_true] at h
      exact ⟨CheckArguments.arg_localsIn_shift g _ v b h.1, CheckArguments.elems_localsIn_shift _ vs a gs h.2.2⟩
    | _, _ :: _, _, [], h => by simp [Val.renameList, CheckArguments.elems] at h
  theorem CheckArguments.fields_localsIn_shift {q : CheckFormation.Input} {D : Declarations} {B : Builtins}
      {sat : SatDec} {C : TypeCtx} {Γ0 : Ctx} {tys : List Ty} {Φ : List Pred} {limit : Nat} :
      (path : List Nat) → (vs : List Val) → (as : List Ty) → (gs : List CheckArguments.ElemGuide) →
      CheckArguments.fields q D B sat C Γ0 tys.length (bindParams Γ0 tys) Φ limit path
        (Val.renameList (· + tys.length) vs) as gs = true → Val.LocalsInList Γ0 vs
    | _, [], _, _, _ => by simp [Val.LocalsInList]
    | path, v :: vs, a :: as, .mk b g c :: gs, h => by
      simp only [Val.renameList, CheckArguments.fields, Bool.and_eq_true] at h
      exact ⟨CheckArguments.arg_localsIn_shift g _ v b h.2.1, CheckArguments.fields_localsIn_shift _ vs as gs h.2.2.2⟩
    | _, _ :: _, [], _, h => by simp [Val.renameList, CheckArguments.fields] at h
    | _, _ :: _, _ :: _, [], h => by simp [Val.renameList, CheckArguments.fields] at h
end

/-- 欄の位置の値の名前を付け替えた値も、項を持つ。 -/
theorem Expr.fieldValueOf_rename_toTerm_isSome (ξ : Nat → Nat) :
    (e : Expr) → {v : Val} → e.fieldValueOf? = some v → (v.rename ξ).toTerm?.isSome = true
  | e, v, h => by
    cases e
    case paren e =>
      simp only [Expr.fieldValueOf?] at h
      exact Expr.fieldValueOf_rename_toTerm_isSome ξ e h
    case literal l =>
      simp only [Expr.fieldValueOf?, Option.some.injEq] at h
      subst h
      cases l <;> rfl
    case list a es =>
      simp only [Expr.fieldValueOf?] at h
      obtain ⟨vs, -, rfl⟩ := Option.map_eq_some_iff.mp h
      rfl
    case conCall c ts args =>
      simp only [Expr.fieldValueOf?] at h
      obtain ⟨vs, -, rfl⟩ := Option.map_eq_some_iff.mp h
      rfl
    case record c ts positions args =>
      simp only [Expr.fieldValueOf?] at h
      obtain ⟨vs, -, rfl⟩ := Option.map_eq_some_iff.mp h
      rfl
    all_goals first
      | (simp [Expr.fieldValueOf?] at h; done)
      | (simp only [Expr.fieldValueOf?, Option.some.injEq] at h; subst h; rfl)

/-- 依存列を `k` だけずらして二つの値を当てた結果の型（`primRetTyAt2_of_bind` のずらした版）。 -/
theorem primRetTyAt2_of_bind_shift {q : CheckFormation.Input} {sg : PrimSig} {rs : List RangeExpr} {ts : List Ty}
    {es : List Eff} {k : Nat} {w1 w2 : Val} {n n' : String} {a a'' a' : Ty} {rest rest' : Tel} {e' : Eff}
    (hT : Tel.shiftV k 0 (CheckFormation.instTel q (CheckFormation.instRangeTel q rs sg.tel) ts es) = .param n a rest)
    (hb1 : CheckFormation.bindValueTel q w1 rest = .param n' a'' rest')
    (hb2 : CheckFormation.bindValueTel q w2 rest' = .done a' e') :
    primRetTyAt2 q sg rs ts es k w1 w2 = some a' := by
  simp only [primRetTyAt2, hT, hb1, hb2]

/-- 全体の一致の組込みの依存列を `k` だけずらして二つの値を当てる検査（`valsTel`）と、結果の型から照らす型への部分型の
検査が通れば、照らす型の意味は、二つの値の項の解釈を引数に置いた正規表現の所属の項の解釈で満たされる。直接の呼出しの
三つの形（全て値・混在・全て式）に共通の部分である。 -/
theorem Check.matchesValsTel_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {C : TypeCtx} {Γ0 Γ' : Ctx} {k : Nat} {Φ' : List Pred} {path : List Nat}
    {hh : Check.Hints} {j : Nat} {sg : PrimSig} {rs : List RangeExpr} {ts' : List Ty} {es : List Eff} {w1 w2 : Val}
    {u1 u2 : Term} {A : Ty}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hpa : ReflectPrimRetAgree q.B)
    (hsg : q.B.sig "String.matches" = some sg) (hhs : hh.Support q.formation.atoms)
    (hA : A.Support (· ∈ q.formation.atoms)) (hu1 : w1.toTerm? = some u1) (hu2 : w2.toTerm? = some u2)
    (hvt : Check.valsTel q C Γ0 k Γ' Φ' path [w1, w2]
      (Tel.shiftV k 0 (CheckFormation.instTel q.formation (CheckFormation.instRangeTel q.formation rs sg.tel) ts' es))
      (hh.ty j) (hh.eff 0) hh 0 = true)
    (hsub : Check.subtype q Γ' Φ' hh 0 (hh.ty j) A = true)
    {ηk : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηk Γ')
    (hΦ : ∀ x ∈ Φ', x.interpret ι ηk = true) :
    MathMeaning cons ι ηk (A.subst ts [])
      ((regexMatchTerm (.var 1) (.var 0)).interpret ι
        ((ηk.withSelf (u1.interpret ι ηk)).withSelf (u2.interpret ι ηk))) ∧
      ∃ b, (regexMatchTerm (.var 1) (.var 0)).interpret ι
        ((ηk.withSelf (u1.interpret ι ηk)).withSelf (u2.interpret ι ηk)) = some (.boolean b) := by
  unfold Check.valsTel at hvt
  obtain ⟨n, a0, rest, n', a'', rest', b1, g1, c1, b2, g2, c2, a', e', hT, -, -, -, hb1, -, -, hb2,
    heq⟩ := CheckArguments.valsTel_two_args_done hvt
  have hat := primRetTyAt2_of_bind_shift hT hb1 hb2
  obtain ⟨hl2, t0, hbt, hret⟩ := hpa.matches_shape hsg
  have hslot : reflectPrimResultSlot "String.matches" = some (.fixed .boolean) := rfl
  have hpm' := ReflectPrimRetInputsAgree.math (q := q) hpa "String.matches" _ sg ts' hslot hsg
    (regexMatchTerm (.var 1) (.var 0)) rfl
  simp only [ite_true] at hpm'
  simp only [Check.subtype, hr] at hsub
  have hA' := primRetTyAt2_value_eq (t := t0) hl2 hu1 hu2 hat
  have hsa' : a'.Support (· ∈ q.formation.atoms) := by
    rcases hret with h0 | h0
    · rw [hA'.1 h0]
      trivial
    · rw [hA'.2 h0]
      simp [Ty.Support]
  obtain ⟨rt, hrt⟩ := primRetTyAt2_value_opRetTy2 hl2 hret hat
  obtain ⟨-, hmm⟩ := hpm' rt hrt
  have hrts : rt.sort? = some .boolean := by
    rcases hret with h0 | h0
    · rw [opRetTy2_base h0 hrt]
      exact hbt
    · rw [opRetTy2_matches hl2 h0 hrt]
      simpa [Ty.sort?] using hbt
  have hty' : a' = hh.ty j := (CheckCompare.rawTyEq_spec hsa' (hhs.ty j)).mp heq
  subst hty'
  refine ⟨?_, MathMeaning.subst_boolean hrts (hmm cons ι ηk ts _ _)⟩
  exact LeCertificate.checkAs_math_transfer_subst hD (hhs.ty j) hA (hhs.le 0) hsub hη hΦ _
    (primRetTyAt2_value_meaning hl2 hret hu1 hu2 hat hrt (hmm cons ι ηk ts _ _))
/-- 型を `k` だけずらすことと、閉じた型引数を代入することは入れ替わる。 -/
theorem Ty.subst_shiftV_closed {ts : List Ty} (hts : ∀ t ∈ ts, t.WF 0 0 0) (a : Ty) (k : Nat) :
    (a.shiftV k 0).subst ts [] = (a.subst ts []).shiftV k 0 :=
  substAt_shiftV_closed hts (by simp) a 0 k


/-- 全体の一致の呼出しの写しの二つの引数の場合の列の組合せの意味: 二つの引数の場合の列がそれぞれ `M1`・`M2` の意味を
持ち、宣言の順に並べた二つの観測を自己に置いた正規表現の所属の項の解釈が型 `A` の意味を満たす真偽値なら、組み合わせた
場合の列は `A` の意味を持つ。位置の列 `[1, 0]`（名前付きの引数）では、宣言の順は書いた順の逆である。 -/
theorem matches_combine_meaning {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {η : ObservationEnvModel} {Q : CallCond} {E : ReflectTermEnv} {ts' : List Ty} {positions : List Nat}
    {srcs : List Expr} {c1 c2 cs : List ReflectSlotCase} {M1 M2 : Option Observation → Prop} {A : Ty}
    {ηΓ : ObservationEnvModel}
    (hme1 : ReflectCasesMeaning ι η Q M1 c1) (hme2 : ReflectCasesMeaning ι η Q M2 c2)
    (hcs : reflectCombine [c1, c2] (E.primCall? "String.matches" ts' positions srcs) = some cs)
        (h01 : positions = [0, 1] → ∀ y1 y2, M1 y1 → M2 y2 →
      MathMeaning cons ι ηΓ (A.subst ts [])
          ((regexMatchTerm (.var 1) (.var 0)).interpret ι ((ηΓ.withSelf y1).withSelf y2)) ∧
        ∃ b, (regexMatchTerm (.var 1) (.var 0)).interpret ι ((ηΓ.withSelf y1).withSelf y2) = some (.boolean b))
    (h10 : positions = [1, 0] → ∀ y1 y2, M1 y1 → M2 y2 →
      MathMeaning cons ι ηΓ (A.subst ts [])
          ((regexMatchTerm (.var 1) (.var 0)).interpret ι ((ηΓ.withSelf y2).withSelf y1)) ∧
        ∃ b, (regexMatchTerm (.var 1) (.var 0)).interpret ι ((ηΓ.withSelf y2).withSelf y1) = some (.boolean b)) :
    ReflectCasesMeaning ι η Q (MathMeaning cons ι ηΓ (A.subst ts [])) cs := by
  refine reflectCombine_meaning (Ms := [M1, M2]) (.cons hme1 (.cons hme2 .nil)) ?_ ?_ hcs
  · intro xs w hx hb
    exact ReflectTermEnv.primCall?_callsAll hx hb
  · intro xs w hx hb
    rcases xs with _ | ⟨⟨ox1, ax1⟩, _ | ⟨⟨ox2, ax2⟩, _ | ⟨x3, xs⟩⟩⟩
    · cases hx
    · cases hx with
      | cons _ h => cases h
    · cases hx with
      | cons hx1 hx' =>
      cases hx' with
      | cons hx2 _ =>
      cases ox1 with
      | none => simp [ReflectTermEnv.primCall?, ReflectValue.observed?] at hb
      | some t1 =>
      cases ox2 with
      | none => simp [ReflectTermEnv.primCall?, ReflectValue.observed?] at hb
      | some t2 =>
      have hpos := ReflectTermEnv.primCall?_matches_positions hb
      simp only [ReflectTermEnv.primCall?, List.mapM_cons, List.mapM_nil, ReflectValue.observed?,
        Option.pure_def, Option.bind_eq_bind, Option.bind_some] at hb
      obtain ⟨⟨tt, aa⟩, hpo, rfl⟩ := Option.map_eq_some_iff.mp hb
      obtain ⟨-, x, pp, hxp, rfl, rfl⟩ := ReflectTermEnv.primCallObserved?_matches hpo
      have hm1 : M1 (t1.interpret ι η) := by simpa using hx1
      have hm2 : M2 (t2.interpret ι η) := by simpa using hx2
      rcases hpos with rfl | rfl
      · simp [reflectArgsInOrder, List.range, List.range.loop, List.mapM, List.mapM.loop, List.idxOf?,
          List.findIdx?, List.findIdx?.go] at hxp
        obtain ⟨rfl, rfl⟩ := hxp
        obtain ⟨hA, hb⟩ := h01 rfl _ _ hm1 hm2
        refine ⟨?_, fun _ t' ht' => ?_⟩
        · simp only [Option.bind_some]
          rw [regexMatchTerm_interpret_withSelf ι η ηΓ]
          exact hA
        · cases ht'
          rw [regexMatchTerm_interpret_withSelf ι η ηΓ]
          exact hb
      · simp [reflectArgsInOrder, List.range, List.range.loop, List.mapM, List.mapM.loop, List.idxOf?,
          List.findIdx?, List.findIdx?.go] at hxp
        obtain ⟨rfl, rfl⟩ := hxp
        obtain ⟨hA, hb⟩ := h10 rfl _ _ hm1 hm2
        refine ⟨?_, fun _ t' ht' => ?_⟩
        · simp only [Option.bind_some]
          rw [regexMatchTerm_interpret_withSelf ι η ηΓ]
          exact hA
        · cases ht'
          rw [regexMatchTerm_interpret_withSelf ι η ηΓ]
          exact hb
    · cases hx with
      | cons _ h => cases h with
        | cons _ h' => cases h'

/-- 型引数を代入した文脈の意味を満たす環境に、仮引数の型の列の意味を満たす観測の列を前に置けば、仮引数を足した文脈の
意味を満たす（`MathCtx.bindParams` の型引数を代入した版）。 -/
theorem ObservationEnvModel.MathCtxSubst.bindParams {cons ι ts} {η : ObservationEnvModel} {Γ : Ctx} {ps : List Ty}
    {os : List (Option Observation)} (hΓ : ObservationEnvModel.MathCtxSubst cons ι ts η Γ)
    (hps : MathMeanings cons ι η (ps.map (·.subst ts [])) os) :
    ObservationEnvModel.MathCtxSubst cons ι ts (η.bindArgs os) (bindParams Γ ps) := by
  have hl : os.length = ps.length := by simpa using hps.length_eq
  have hsh : ∀ i, (η.bindArgs os) (shiftIndex ps.length 0 i) = η i := by
    rw [← hl]; exact ObservationEnvModel.bindArgs_shift η os
  refine ⟨hΓ.1, fun i b hb => ?_⟩
  unfold Benitoite.Release.Refinement.bindParams at hb
  by_cases hi : i < ps.length
  · rw [List.getElem?_append_left (by simpa using hi), List.getElem?_map,
      List.getElem?_reverse hi] at hb
    cases hp : ps[ps.length - 1 - i]? with
    | none => simp [hp] at hb
    | some a =>
      simp only [hp, Option.map_some, Option.some.injEq] at hb
      subst hb
      have hp' : (ps.map (·.subst ts []))[ps.length - 1 - i]? = some (a.subst ts []) := by simp [hp]
      obtain ⟨o, ho, hm⟩ := MathMeanings.get? hps hp'
      have hv : (η.bindArgs os) i = o := by
        have hi' : i < os.length := by omega
        unfold ObservationEnvModel.bindArgs
        rw [ite_eq_left hi', List.getElem?_reverse hi', hl, ho, Option.join_some]
      rw [hv, Ty.subst_shiftV_closed hΓ.1 a ps.length]
      exact hm.shiftV hsh
  · rw [List.getElem?_append_right (by simp; omega), List.length_map, List.length_reverse,
      List.getElem?_map] at hb
    cases hg : Γ[i - ps.length]? with
    | none => simp [hg] at hb
    | some x =>
      cases x with
      | none => simp [hg] at hb
      | some a' =>
        simp only [hg, Option.map_some, Option.some.injEq] at hb
        subst hb
        have hv : (η.bindArgs os) i = η (i - ps.length) := by
          have hi' : ¬ i < os.length := by omega
          unfold ObservationEnvModel.bindArgs
          rw [ite_eq_right hi', hl]
        rw [hv, Ty.subst_shiftV_closed hΓ.1 a' ps.length]
        exact (hΓ.2 _ a' hg).shiftV hsh

/-- 持ち上げた事実の列は、観測の列を前に置いた環境で真である。 -/
theorem liftMany_interpret_bindArgs {ι : SymbolModel} {η : ObservationEnvModel} {Φ : List Pred}
    (hΦ : ∀ x ∈ Φ, x.interpret ι η = true) (os : List (Option Observation)) :
    ∀ x ∈ liftMany os.length Φ, x.interpret ι (η.bindArgs os) = true := by
  intro x hx
  rw [liftMany_eq] at hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  have hf : (fun i => (η.bindArgs os) (shiftIndex os.length 0 i)) = η := by
    funext i
    exact ObservationEnvModel.bindArgs_shift η os i
  rw [Pred.shiftV, Pred.interpret_rename_model, hf]
  exact hΦ y hy

/-- 自己を二つ置いた正規表現の所属の項の解釈は、外の環境に依らない。 -/
theorem regexMatchTerm_interpret_base (ι : SymbolModel) (η1 η2 : ObservationEnvModel) (x p : Option Observation) :
    (regexMatchTerm (.var 1) (.var 0)).interpret ι ((η1.withSelf x).withSelf p) =
      (regexMatchTerm (.var 1) (.var 0)).interpret ι ((η2.withSelf x).withSelf p) := by
  simp [regexMatchTerm, Term.interpret, symArgs, ObservationEnvModel.withSelf]

/-- 評価する引数のある全体の一致の直接の呼出し（`E_CallDirect`）の検査の成功: 評価した引数の観測の列 `os` が案内の
型の列 `tys` の意味を満たせば、検査の型の意味は、`os` を前に置いた環境で読んだ二つの値の項の解釈を自己に置いた正規表現の
所属の項の解釈で満たされる。 -/
theorem Check.matchesDirect_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {path : List Nat}
    {hh : Check.Hints} {j : Nat} {sg : PrimSig} {rs : List RangeExpr} {ts' : List Ty} {es : List Eff} {tys : List Ty}
    {w1 w2 : Val} {u1 u2 : Term} {a : Ty}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hpa : ReflectPrimRetAgree q.B)
    (hsg : q.B.sig "String.matches" = some sg) (hhs : hh.Support q.formation.atoms)
    (ha : a.Support (· ∈ q.formation.atoms)) (hu1 : w1.toTerm? = some u1) (hu2 : w2.toTerm? = some u2)
    (hvt : Check.valsTel q C Γ tys.length (bindParams Γ tys) (liftMany tys.length Φ) path [w1, w2]
      (Tel.shiftV tys.length 0
        (CheckFormation.instTel q.formation (CheckFormation.instRangeTel q.formation rs sg.tel) ts' es))
      (hh.ty j) (hh.eff 0) hh 0 = true)
    (hsub : Check.subtype q (bindParams Γ tys) (liftMany tys.length Φ) hh 0 (hh.ty j) (a.shiftV tys.length 0) = true)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) {os : List (Option Observation)}
    (hms : MathMeanings cons ι ηΓ (tys.map (·.subst ts [])) os) :
    MathMeaning cons ι ηΓ (a.subst ts [])
        ((regexMatchTerm (.var 1) (.var 0)).interpret ι
          ((ηΓ.withSelf (u1.interpret ι (ηΓ.bindArgs os))).withSelf (u2.interpret ι (ηΓ.bindArgs os)))) ∧
      ∃ b, (regexMatchTerm (.var 1) (.var 0)).interpret ι
          ((ηΓ.withSelf (u1.interpret ι (ηΓ.bindArgs os))).withSelf (u2.interpret ι (ηΓ.bindArgs os))) =
        some (.boolean b) := by
  have hl : os.length = tys.length := by simpa using hms.length_eq
  have hη' := ObservationEnvModel.MathCtxSubst.bindParams hη hms
  have hΦ' := liftMany_interpret_bindArgs hΦ os
  rw [hl] at hΦ'
  have ha' : (a.shiftV tys.length 0).Support (· ∈ q.formation.atoms) := (Ty.support_shiftV_iff _ _ _ _).mpr ha
  obtain ⟨hm, hb⟩ := Check.matchesValsTel_math hr hD hpa hsg hhs ha' hu1 hu2 hvt hsub hη' hΦ'
  rw [Ty.subst_shiftV_closed hη.1 a tys.length, ← hl] at hm
  have hm' := hm.unshiftV (ObservationEnvModel.bindArgs_shift ηΓ os) rfl
  rw [regexMatchTerm_interpret_base ι _ ηΓ] at hm' hb
  exact ⟨hm', hb⟩

/-- 評価する引数の観測を置く環境で、評価する引数の位置の変数の値の項の解釈は、その観測である（一つの評価する引数）。 -/
theorem bindArgs_single_var0 (ι : SymbolModel) (η : ObservationEnvModel) (o : Option Observation) :
    (Term.var 0).interpret ι (η.bindArgs [o]) = o := by
  simp [Term.interpret, ObservationEnvModel.bindArgs]

/-- 依存列の深さだけずらした値の項の、評価した引数の観測を前に置いた環境での解釈は、元の値の項の解釈である。 -/
theorem Expr.argValue_shift_interpret {ι : SymbolModel} {ηΓ : ObservationEnvModel} {e : Expr} {v : Val} {u u' : Term}
    (hev : e.argValueOf? = some v) (hu : v.toTerm? = some u) (os : List (Option Observation))
    (hu' : (v.rename (· + os.length)).toTerm? = some u') :
    u'.interpret ι (ηΓ.bindArgs os) = u.interpret ι ηΓ := by
  have h := Expr.fieldValue_rename_interpret (ι := ι) (ηA := ηΓ.bindArgs os) (ηΓ := ηΓ) (ξ := (· + os.length))
    (fun i => by simpa [shiftIndex] using ObservationEnvModel.bindArgs_shift ηΓ os i) e
    (Expr.fieldValueOf_eq_of_argValueOf e hev)
  rw [hu', hu] at h
  simpa using h

/-- 評価する定数のパターンの写しの場合の列は、検査の型の意味を持つ。 -/
theorem patternConst_eval_meaning {Q : CallCond} {M : Option Observation → Prop} {str : String}
    (hM : M (some (.string str))) :
    ReflectCasesMeaning ι η Q M (reflectTermCases .truth (some (.string str), .sort .string)) := by
  refine ⟨reflectTermCases_callsAll (by simp [Pred.CallsAll, Pred.atomCallsAll])
    (fun _ t ht => by simp at ht; subst ht; simp [Term.CallsAll]), ?_⟩
  have hmt := reflectTermCases_meaning (ι := ι) (η := η) (M := M) (g := .truth)
    (x := (some (.string str), .sort .string))
    (fun _ => ⟨by simpa [Term.interpret] using hM, fun hb => by simp at hb⟩)
  exact ⟨hmt.1 rfl, hmt.2⟩

/-- 自己を二つ置いた環境の、評価する二つの引数の位置の変数の解釈。 -/
theorem bindArgs_two_vars (ι : SymbolModel) (η : ObservationEnvModel) (o1 o2 : Option Observation) :
    (Term.var 1).interpret ι (η.bindArgs [o1, o2]) = o1 ∧ (Term.var 0).interpret ι (η.bindArgs [o1, o2]) = o2 := by
  simp [Term.interpret, ObservationEnvModel.bindArgs]

set_option maxHeartbeats 4000000 in
/-- 評価する引数のある全体の一致の呼出し（`f(x).matches("a.c")`・`s.matches("a" + "b")` の形。少なくとも一つの引数が
値でない）: 評価する引数の式の言明から、呼出しの式の言明を得る。型付けは直接の呼出しの規則（`E_CallDirect`）で、評価する
引数は依存列に束縛し、値の引数は束縛した数だけずらして当てる。写しのパターンの位置は、写すか、定数のパターンの文字列の項
に置く。評価する引数の式の言明は、その引数の写しの計画が写す（`.translate`）ときだけ求める。評価する定数のパターンの観測は、検査の型の意味を満たす文字列の定数である
（`Check.checkExprAt_patternConst_math`）。 -/
theorem Expr.MathMeaningAtIn.callMatchesDirect {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {ts' : List Ty} {es : List Eff} {xs : List RangeIx}
    {labels : List (Option String)} {positions : List Nat} {e1 e2 : Expr} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hpa : ReflectPrimRetAgree q.B)
    (hstr : ReflectStrAddInputsAgree q) (hctx : CheckFormation.CtxSupport q.formation.atoms Γ)
    (hes : Check.ExprSupport q
      (.call (.primName "String.matches" ts' es xs) labels positions (.cons e1 (.cons e2 .nil))))
    (hmix : e1.argValueOf? = none ∨ e2.argValueOf? = none) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hL : E.MathLocals ι η ηΓ Γ) (hQ : E.LocalsCallsAll ι η Q path) (hp : ∀ x ∈ path, x.interpret ι η = true)
    (ih1 : e1.argValueOf? = none →
      ReflectArgPlan.headOf (reflectArgPlans (.primName "String.matches" ts' es xs) positions [e1, e2]) = .translate →
      Expr.MathMeaningAtIn Obs cons ι ts η Q B e1 q rows Δ C Γ Φ R .other E path ηΓ)
    (ih2 : e2.argValueOf? = none →
      ReflectArgPlan.headOf (reflectArgPlans (.primName "String.matches" ts' es xs) positions [e1, e2]).tail = .translate →
      Expr.MathMeaningAtIn Obs cons ι ts η Q B e2 q rows Δ C Γ Φ R .other E path ηΓ) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B
      (.call (.primName "String.matches" ts' es xs) labels positions (.cons e1 (.cons e2 .nil))) q rows Δ C Γ Φ R p E
      path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_call B _ labels _ _)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨os, hos, hout⟩ := Option.bind_eq_some_iff.mp ho
  have hrl : (Exprs.cons e1 (.cons e2 .nil)).reflectList = [e1, e2] := rfl
  rw [hrl] at hos hout
  have hci' : ("String.matches" == "String.charactersIn") = false := rfl
  simp only [reflectCallOut?, reflectOuts, hci', Bool.false_eq_true, ↓reduceIte] at hout
  obtain ⟨hok1, hok2⟩ := reflectArgPlans_matches_heads ts' es xs positions e1 e2
  have hes1 : Check.ExprSupport q e1 := hes.2.1
  have hes2 : Check.ExprSupport q e2 := hes.2.2.1
  rcases reflectCallGuide?_cases hgs with hd | ⟨_, hv', rfl⟩ | ⟨ts0, effs, rs, hh, hf, hpc, rfl⟩ |
      ⟨ts0, effs, rs, hh, gt, hf, hpc, rfl⟩
  · rcases Check.Guide.reflectChildren_eq_some hd with hu | ⟨r, hh, hr', hn, hl⟩
    · rw [hgp] at hu
      subst hu
      rw [Check.checkExprAt.eq_def] at hc
      simp at hc
    · rw [hgp] at hn
      subst hn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl
      · have hhs : hh.Support q.formation.atoms := by
          simp only [Check.Guide.Support] at hg
          exact hg.1
        obtain ⟨ga, t, ds, rfl, hhd, -, hty, hvt, hsub⟩ := Check.checkExprAt_callDirect_vals hc
        unfold Check.head at hhd
        obtain ⟨rfl, rs, sg, hsg, rfl⟩ := CheckArguments.head_primName_tel_nil hhd
        have hga : ga.Support q.formation.atoms := by
          simp only [Check.Guide.Support, Check.GuidesSupport] at hg
          exact hg.2.1
        simp only [reflectChild, List.getElem?_cons_zero, Option.getD_some] at hos
        cases hev1 : e1.argValueOf? with
        | none =>
          cases hev2 : e2.argValueOf? with
          | none =>
            -- 二つとも評価する引数
            have hevl : (Exprs.cons e1 (.cons e2 .nil)).evaluated = .cons e1 (.cons e2 .nil) := by simp [hev1, hev2]
            rw [hevl] at hty
            obtain ⟨l1, as1, hh1, ge1, gs1, has1, rfl, hce1, hrest1⟩ := Check.checkTypesAt_cons hty
            obtain ⟨l2, as2, hh2, ge2, gs2, has2, rfl, hce2, hrest2⟩ := Check.checkTypesAt_cons hrest1
            obtain rfl := Check.checkTypesAt_nil_tys hrest2
            rw [has2] at has1
            rw [has1] at hvt hsub
            have hlts : Ty.SupportList (· ∈ q.formation.atoms) [l1, l2] := by
              have h1 := hhs.tys 0
              rwa [has1] at h1
            have hl1 : l1.Support (· ∈ q.formation.atoms) := (Ty.SupportList.iff.mp hlts) l1 (by simp)
            have hl2 : l2.Support (· ∈ q.formation.atoms) := (Ty.SupportList.iff.mp hlts) l2 (by simp)
            have hge1 : ge1.Support q.formation.atoms := by
              simp only [Check.Guide.Support, Check.GuidesSupport] at hga
              exact hga.2.1
            have hge2 : ge2.Support q.formation.atoms := by
              simp only [Check.Guide.Support, Check.GuidesSupport] at hga
              exact hga.2.2.1.2.1
            have hch1 : (Check.Guide.node .Types_cons hh1 [ge1, Check.Guide.node .Types_cons hh2 [ge2, gs2]]).reflectChildren
                [.Types_cons, .Each_cons] 2 = some [ge1, Check.Guide.node .Types_cons hh2 [ge2, gs2]] := rfl
            have hch2 : (Check.Guide.node .Types_cons hh2 [ge2, gs2]).reflectChildren [.Types_cons, .Each_cons] 2 =
                some [ge2, gs2] := rfl
            unfold Exprs.reflectCasesList? at hos
            simp only [hev1, Option.isSome_none, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hch1,
              Option.bind_some, reflectChild, List.getElem?_cons_zero, Option.getD_some,
              List.getElem?_cons_succ] at hos
            obtain ⟨o1, ho1, hos⟩ := Option.bind_eq_some_iff.mp hos
            obtain ⟨os', hos', rfl⟩ := Option.map_eq_some_iff.mp hos
            unfold Exprs.reflectCasesList? at hos'
            simp only [hev2, Option.isSome_none, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hch2,
              Option.bind_some, reflectChild, List.getElem?_cons_zero, Option.getD_some,
              List.getElem?_cons_succ] at hos'
            obtain ⟨o2, ho2, hos'⟩ := Option.bind_eq_some_iff.mp hos'
            obtain ⟨os'', hnil, rfl⟩ := Option.map_eq_some_iff.mp hos'
            have hnil' : os'' = [] := by
              unfold Exprs.reflectCasesList? at hnil
              obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hnil
              rfl
            subst hnil'
            simp only [List.map_cons, List.map_nil] at hout
            obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hout
            have hm1 : ReflectCasesMeaning ι η Q (MathMeaning cons ι ηΓ (l1.subst ts [])) o1.cases := by
              rcases hok1 with hpl | ⟨str, hpc, hpl⟩ <;> rw [hpl] at ho1 <;> dsimp only at ho1
              · refine ih1 hev1 hpl _ ge1 l1 ε o1 hl1 hge1 hce1 ho1 (hObs.of_sub (fun _ hm => by simp [hm])) ?_
                have hk := reflectPatternSkips_head_of_translate hpl
                simp only [Expr.reflectCoveredWith, reflectEvaluatedSkips_two_none hev1 hev2, Exprs.evaluated_cons,
                  hev1, hev2, Exprs.evaluated_nil, Exprs.reflectCoveredSkip, hk, Bool.false_or,
                  Bool.and_eq_true] at hcvr
                exact hcvr.1
              · cases ho1
                exact patternConst_eval_meaning
                  (Check.checkExprAt_patternConst_math hr hD hstr hctx hη hΦ hpc hes1 hl1 hge1 hce1)
            have hm2 : ReflectCasesMeaning ι η Q (MathMeaning cons ι ηΓ (l2.subst ts [])) o2.cases := by
              rcases hok2 with hpl | ⟨str, hpc, hpl⟩ <;> rw [hpl] at ho2 <;> dsimp only at ho2
              · refine ih2 hev2 hpl _ ge2 l2 ε o2 hl2 hge2 hce2 ho2 (hObs.of_sub (fun _ hm => by simp [hm])) ?_
                have hk := reflectPatternSkips_second_of_translate hpl
                simp only [Expr.reflectCoveredWith, reflectEvaluatedSkips_two_none hev1 hev2, Exprs.evaluated_cons,
                  hev1, hev2, Exprs.evaluated_nil, Exprs.reflectCoveredSkip, hk, Bool.false_or,
                  Bool.and_eq_true] at hcvr
                exact hcvr.2.1
              · cases ho2
                exact patternConst_eval_meaning
                  (Check.checkExprAt_patternConst_math hr hD hstr hctx hη hΦ hpc hes2 hl2 hge2 hce2)
            obtain ⟨c1, hc1⟩ := hm1.2.1
            obtain ⟨c2, hc2⟩ := hm2.2.1
            obtain ⟨z, hz⟩ := reflectCombine_two_mem hcs hc1.1 hc2.1
            rcases ReflectTermEnv.primCall?_matches_positions hz with rfl | rfl
            · have hvals : (([] : List DictEv).map fun d => d.toVal.rename (· + [l1, l2].length)) ++
                  recordFields [0, 1].length [0, 1] (argValues [l1, l2].length (Exprs.cons e1 (.cons e2 .nil)).argPlan)
                    (.const .unit) = [.var 1, .var 0] := by
                simp [Exprs.argPlan, hev1, hev2, argValues, argEvals, recordFields, fieldAt, List.range,
                  List.range.loop]
              rw [hvals] at hvt
              refine matches_combine_meaning hm1 hm2 hcs (fun _ y1 y2 hy1 hy2 => ?_) (fun h => absurd h (by decide))
              have hms : MathMeanings cons ι ηΓ ([l1, l2].map (·.subst ts [])) [y1, y2] := .cons hy1 (.cons hy2 .nil)
              have h := Check.matchesDirect_math hr hD hpa hsg hhs ha rfl rfl hvt hsub hη hΦ hms
              rw [(bindArgs_two_vars ι ηΓ y1 y2).1, (bindArgs_two_vars ι ηΓ y1 y2).2] at h
              exact h
            · have hvals : (([] : List DictEv).map fun d => d.toVal.rename (· + [l1, l2].length)) ++
                  recordFields [1, 0].length [1, 0] (argValues [l1, l2].length (Exprs.cons e1 (.cons e2 .nil)).argPlan)
                    (.const .unit) = [.var 0, .var 1] := by
                simp [Exprs.argPlan, hev1, hev2, argValues, argEvals, recordFields, fieldAt, List.range,
                  List.range.loop]
              rw [hvals] at hvt
              refine matches_combine_meaning hm1 hm2 hcs (fun h => absurd h (by decide)) (fun _ y1 y2 hy1 hy2 => ?_)
              have hms : MathMeanings cons ι ηΓ ([l1, l2].map (·.subst ts [])) [y1, y2] := .cons hy1 (.cons hy2 .nil)
              have h := Check.matchesDirect_math hr hD hpa hsg hhs ha rfl rfl hvt hsub hη hΦ hms
              rw [(bindArgs_two_vars ι ηΓ y1 y2).1, (bindArgs_two_vars ι ηΓ y1 y2).2] at h
              exact h
          | some v2 =>
            -- 一つ目が評価する引数、二つ目が値
            have hevl : (Exprs.cons e1 (.cons e2 .nil)).evaluated = .cons e1 .nil := by simp [hev1, hev2]
            rw [hevl] at hty
            obtain ⟨lt, as', hh1, ge1, gs1, has, rfl, hce1, hrest⟩ := Check.checkTypesAt_cons hty
            obtain rfl := Check.checkTypesAt_nil_tys hrest
            rw [has] at hvt hsub
            have hlt : lt.Support (· ∈ q.formation.atoms) := by
              have h1 := hhs.tys 0
              rw [has] at h1
              exact (Ty.SupportList.iff.mp h1) lt (by simp)
            have hge1 : ge1.Support q.formation.atoms := by
              simp only [Check.Guide.Support, Check.GuidesSupport] at hga
              exact hga.2.1
            have hch1 : (Check.Guide.node .Types_cons hh1 [ge1, gs1]).reflectChildren [.Types_cons, .Each_cons] 2 =
                some [ge1, gs1] := rfl
            unfold Exprs.reflectCasesList? at hos
            simp only [hev1, Option.isSome_none, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hch1,
              Option.bind_some, reflectChild, List.getElem?_cons_zero, Option.getD_some,
              List.getElem?_cons_succ] at hos
            obtain ⟨o1, ho1, hos⟩ := Option.bind_eq_some_iff.mp hos
            obtain ⟨os', hos', rfl⟩ := Option.map_eq_some_iff.mp hos
            unfold Exprs.reflectCasesList? at hos'
            simp only [hev2, Option.isSome_some, Bool.and_self, ↓reduceIte] at hos'
            obtain ⟨o2, ho2, hos'⟩ := Option.bind_eq_some_iff.mp hos'
            obtain ⟨os'', hnil, rfl⟩ := Option.map_eq_some_iff.mp hos'
            have hnil' : os'' = [] := by
              unfold Exprs.reflectCasesList? at hnil
              obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hnil
              rfl
            subst hnil'
            have ho2' : reflectPlanOut? E (ReflectArgPlan.headOf
                (reflectArgPlans (.primName "String.matches" ts' es xs) positions [e1, e2]).tail) e2 = some o2 := by
              unfold reflectPlanOut?
              exact ho2
            simp only [List.map_cons, List.map_nil] at hout
            obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hout
            have hm1 : ReflectCasesMeaning ι η Q (MathMeaning cons ι ηΓ (lt.subst ts [])) o1.cases := by
              rcases hok1 with hpl | ⟨str, hpc, hpl⟩ <;> rw [hpl] at ho1 <;> dsimp only at ho1
              · refine ih1 hev1 hpl _ ge1 lt ε o1 hlt hge1 hce1 ho1 (hObs.of_sub (fun _ hm => by simp [hm])) ?_
                have hk := reflectPatternSkips_head_of_translate hpl
                simp only [Expr.reflectCoveredWith, reflectEvaluatedSkips_second_value hev1 hev2, Exprs.evaluated_cons,
                  hev1, hev2, Exprs.evaluated_nil, Exprs.reflectCoveredSkip, List.head?_take_one_bool, hk,
                  Bool.false_or, Bool.and_eq_true] at hcvr
                exact hcvr.1
              · cases ho1
                exact patternConst_eval_meaning
                  (Check.checkExprAt_patternConst_math hr hD hstr hctx hη hΦ hpc hes1 hlt hge1 hce1)
            have hfv2 := Expr.fieldValueOf_eq_of_argValueOf e2 hev2
            obtain ⟨u2, hu2⟩ := Option.isSome_iff_exists.mp (Expr.fieldValueOf_toTerm_isSome e2 hfv2)
            obtain ⟨u2', hu2'⟩ :=
              Option.isSome_iff_exists.mp (Expr.fieldValueOf_rename_toTerm_isSome (· + [lt].length) e2 hfv2)
            obtain ⟨c1, hc1⟩ := hm1.2.1
            obtain ⟨x2, hx2⟩ := reflectPlanOut?_cases ho2'
            obtain ⟨c2, hc2⟩ := reflectTermCases_truth_nonempty x2
            rw [← hx2] at hc2
            obtain ⟨z, hz⟩ := reflectCombine_two_mem hcs hc1.1 hc2
            rcases ReflectTermEnv.primCall?_matches_positions hz with rfl | rfl
            · have hvals : (([] : List DictEv).map fun d => d.toVal.rename (· + [lt].length)) ++
                  recordFields [0, 1].length [0, 1] (argValues [lt].length (Exprs.cons e1 (.cons e2 .nil)).argPlan)
                    (.const .unit) = [.var 0, v2.rename (· + [lt].length)] := by
                simp [Exprs.argPlan, hev1, hev2, argValues, argEvals, recordFields, fieldAt, List.range,
                  List.range.loop]
              rw [hvals] at hvt
              have hvt' := hvt
              unfold Check.valsTel at hvt'
              obtain ⟨n, a0, rest, n', a'', rest', b1, g1, c1', b2, g2, c2', a', e', -, -, -, -, -, harg2, -, -,
                -⟩ := CheckArguments.valsTel_two_args_done hvt'
              have hlv2 : v2.LocalsIn Γ := CheckArguments.arg_localsIn_shift g2 _ _ b2 harg2
              have hm2 : ReflectCasesMeaning ι η Q (· = u2.interpret ι ηΓ) o2.cases := by
                rcases hok2 with hpl | ⟨str, hpc, hpl⟩ <;> rw [hpl] at ho2' <;> unfold reflectPlanOut? at ho2'
                · exact Expr.valueArg_translate_meaning hη hL hQ hp hev2 hu2 hlv2 ho2'
                · cases ho2'
                  exact Expr.patternConst_value_meaning hev2 hu2 hpc
              refine matches_combine_meaning hm1 hm2 hcs (fun _ y1 y2 hy1 hy2 => ?_) (fun h => absurd h (by decide))
              subst hy2
              have hms : MathMeanings cons ι ηΓ ([lt].map (·.subst ts [])) [y1] := .cons hy1 .nil
              have h := Check.matchesDirect_math hr hD hpa hsg hhs ha rfl hu2' hvt hsub hη hΦ hms
              rw [bindArgs_single_var0, Expr.argValue_shift_interpret hev2 hu2 [y1] hu2'] at h
              exact h
            · have hvals : (([] : List DictEv).map fun d => d.toVal.rename (· + [lt].length)) ++
                  recordFields [1, 0].length [1, 0] (argValues [lt].length (Exprs.cons e1 (.cons e2 .nil)).argPlan)
                    (.const .unit) = [v2.rename (· + [lt].length), .var 0] := by
                simp [Exprs.argPlan, hev1, hev2, argValues, argEvals, recordFields, fieldAt, List.range,
                  List.range.loop]
              rw [hvals] at hvt
              have hvt' := hvt
              unfold Check.valsTel at hvt'
              obtain ⟨n, a0, rest, n', a'', rest', b1, g1, c1', b2, g2, c2', a', e', -, -, harg1, -, -, -, -, -,
                -⟩ := CheckArguments.valsTel_two_args_done hvt'
              have hlv2 : v2.LocalsIn Γ := CheckArguments.arg_localsIn_shift g1 _ _ b1 harg1
              have hm2 : ReflectCasesMeaning ι η Q (· = u2.interpret ι ηΓ) o2.cases := by
                rcases hok2 with hpl | ⟨str, hpc, hpl⟩ <;> rw [hpl] at ho2' <;> unfold reflectPlanOut? at ho2'
                · exact Expr.valueArg_translate_meaning hη hL hQ hp hev2 hu2 hlv2 ho2'
                · cases ho2'
                  exact Expr.patternConst_value_meaning hev2 hu2 hpc
              refine matches_combine_meaning hm1 hm2 hcs (fun h => absurd h (by decide)) (fun _ y1 y2 hy1 hy2 => ?_)
              subst hy2
              have hms : MathMeanings cons ι ηΓ ([lt].map (·.subst ts [])) [y1] := .cons hy1 .nil
              have h := Check.matchesDirect_math hr hD hpa hsg hhs ha hu2' rfl hvt hsub hη hΦ hms
              rw [bindArgs_single_var0, Expr.argValue_shift_interpret hev2 hu2 [y1] hu2'] at h
              exact h
        | some v1 =>
          cases hev2 : e2.argValueOf? with
          | some v2 =>
            rw [hev1, hev2] at hmix
            simp at hmix
          | none =>
            -- 一つ目が値、二つ目が評価する引数
            have hevl : (Exprs.cons e1 (.cons e2 .nil)).evaluated = .cons e2 .nil := by simp [hev1, hev2]
            rw [hevl] at hty
            obtain ⟨lt, as', hh1, ge2, gs2, has, rfl, hce2, hrest⟩ := Check.checkTypesAt_cons hty
            obtain rfl := Check.checkTypesAt_nil_tys hrest
            rw [has] at hvt hsub
            have hlt : lt.Support (· ∈ q.formation.atoms) := by
              have h1 := hhs.tys 0
              rw [has] at h1
              exact (Ty.SupportList.iff.mp h1) lt (by simp)
            have hge2 : ge2.Support q.formation.atoms := by
              simp only [Check.Guide.Support, Check.GuidesSupport] at hga
              exact hga.2.1
            have hch2 : (Check.Guide.node .Types_cons hh1 [ge2, gs2]).reflectChildren [.Types_cons, .Each_cons] 2 =
                some [ge2, gs2] := rfl
            unfold Exprs.reflectCasesList? at hos
            simp only [hev1, Option.isSome_some, Bool.and_self, ↓reduceIte] at hos
            obtain ⟨o1, ho1, hos⟩ := Option.bind_eq_some_iff.mp hos
            obtain ⟨os', hos', rfl⟩ := Option.map_eq_some_iff.mp hos
            unfold Exprs.reflectCasesList? at hos'
            simp only [hev2, Option.isSome_none, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hch2,
              Option.bind_some, reflectChild, List.getElem?_cons_zero, Option.getD_some,
              List.getElem?_cons_succ] at hos'
            obtain ⟨o2, ho2, hos'⟩ := Option.bind_eq_some_iff.mp hos'
            obtain ⟨os'', hnil, rfl⟩ := Option.map_eq_some_iff.mp hos'
            have hnil' : os'' = [] := by
              unfold Exprs.reflectCasesList? at hnil
              obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hnil
              rfl
            subst hnil'
            have ho1' : reflectPlanOut? E (ReflectArgPlan.headOf
                (reflectArgPlans (.primName "String.matches" ts' es xs) positions [e1, e2])) e1 = some o1 := by
              unfold reflectPlanOut?
              exact ho1
            simp only [List.map_cons, List.map_nil] at hout
            obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hout
            have hm2 : ReflectCasesMeaning ι η Q (MathMeaning cons ι ηΓ (lt.subst ts [])) o2.cases := by
              rcases hok2 with hpl | ⟨str, hpc, hpl⟩ <;> rw [hpl] at ho2 <;> dsimp only at ho2
              · refine ih2 hev2 hpl _ ge2 lt ε o2 hlt hge2 hce2 ho2 (hObs.of_sub (fun _ hm => by simp [hm])) ?_
                have hk := reflectPatternSkips_second_of_translate hpl
                simp only [Expr.reflectCoveredWith, reflectEvaluatedSkips_first_value hev1 hev2, Exprs.evaluated_cons,
                  hev1, hev2, Exprs.evaluated_nil, Exprs.reflectCoveredSkip, List.head?_drop_one_bool, hk,
                  Bool.false_or, Bool.and_eq_true] at hcvr
                exact hcvr.1
              · cases ho2
                exact patternConst_eval_meaning
                  (Check.checkExprAt_patternConst_math hr hD hstr hctx hη hΦ hpc hes2 hlt hge2 hce2)
            have hfv1 := Expr.fieldValueOf_eq_of_argValueOf e1 hev1
            obtain ⟨u1, hu1⟩ := Option.isSome_iff_exists.mp (Expr.fieldValueOf_toTerm_isSome e1 hfv1)
            obtain ⟨u1', hu1'⟩ :=
              Option.isSome_iff_exists.mp (Expr.fieldValueOf_rename_toTerm_isSome (· + [lt].length) e1 hfv1)
            obtain ⟨x1, hx1⟩ := reflectPlanOut?_cases ho1'
            obtain ⟨c1, hc1⟩ := reflectTermCases_truth_nonempty x1
            rw [← hx1] at hc1
            obtain ⟨c2, hc2⟩ := hm2.2.1
            obtain ⟨z, hz⟩ := reflectCombine_two_mem hcs hc1 hc2.1
            rcases ReflectTermEnv.primCall?_matches_positions hz with rfl | rfl
            · have hvals : (([] : List DictEv).map fun d => d.toVal.rename (· + [lt].length)) ++
                  recordFields [0, 1].length [0, 1] (argValues [lt].length (Exprs.cons e1 (.cons e2 .nil)).argPlan)
                    (.const .unit) = [v1.rename (· + [lt].length), .var 0] := by
                simp [Exprs.argPlan, hev1, hev2, argValues, argEvals, recordFields, fieldAt, List.range,
                  List.range.loop]
              rw [hvals] at hvt
              have hvt' := hvt
              unfold Check.valsTel at hvt'
              obtain ⟨n, a0, rest, n', a'', rest', b1, g1, c1', b2, g2, c2', a', e', -, -, harg1, -, -, -, -, -,
                -⟩ := CheckArguments.valsTel_two_args_done hvt'
              have hlv1 : v1.LocalsIn Γ := CheckArguments.arg_localsIn_shift g1 _ _ b1 harg1
              have hm1 : ReflectCasesMeaning ι η Q (· = u1.interpret ι ηΓ) o1.cases := by
                rcases hok1 with hpl | ⟨str, hpc, hpl⟩ <;> rw [hpl] at ho1' <;> unfold reflectPlanOut? at ho1'
                · exact Expr.valueArg_translate_meaning hη hL hQ hp hev1 hu1 hlv1 ho1'
                · cases ho1'
                  exact Expr.patternConst_value_meaning hev1 hu1 hpc
              refine matches_combine_meaning hm1 hm2 hcs (fun _ y1 y2 hy1 hy2 => ?_) (fun h => absurd h (by decide))
              subst hy1
              have hms : MathMeanings cons ι ηΓ ([lt].map (·.subst ts [])) [y2] := .cons hy2 .nil
              have h := Check.matchesDirect_math hr hD hpa hsg hhs ha hu1' rfl hvt hsub hη hΦ hms
              rw [bindArgs_single_var0, Expr.argValue_shift_interpret hev1 hu1 [y2] hu1'] at h
              exact h
            · have hvals : (([] : List DictEv).map fun d => d.toVal.rename (· + [lt].length)) ++
                  recordFields [1, 0].length [1, 0] (argValues [lt].length (Exprs.cons e1 (.cons e2 .nil)).argPlan)
                    (.const .unit) = [.var 0, v1.rename (· + [lt].length)] := by
                simp [Exprs.argPlan, hev1, hev2, argValues, argEvals, recordFields, fieldAt, List.range,
                  List.range.loop]
              rw [hvals] at hvt
              have hvt' := hvt
              unfold Check.valsTel at hvt'
              obtain ⟨n, a0, rest, n', a'', rest', b1, g1, c1', b2, g2, c2', a', e', -, -, -, -, -, harg2, -, -,
                -⟩ := CheckArguments.valsTel_two_args_done hvt'
              have hlv1 : v1.LocalsIn Γ := CheckArguments.arg_localsIn_shift g2 _ _ b2 harg2
              have hm1 : ReflectCasesMeaning ι η Q (· = u1.interpret ι ηΓ) o1.cases := by
                rcases hok1 with hpl | ⟨str, hpc, hpl⟩ <;> rw [hpl] at ho1' <;> unfold reflectPlanOut? at ho1'
                · exact Expr.valueArg_translate_meaning hη hL hQ hp hev1 hu1 hlv1 ho1'
                · cases ho1'
                  exact Expr.patternConst_value_meaning hev1 hu1 hpc
              refine matches_combine_meaning hm1 hm2 hcs (fun h => absurd h (by decide)) (fun _ y1 y2 hy1 hy2 => ?_)
              subst hy1
              have hms : MathMeanings cons ι ηΓ ([lt].map (·.subst ts [])) [y2] := .cons hy2 .nil
              have h := Check.matchesDirect_math hr hD hpa hsg hhs ha rfl hu1' hvt hsub hη hΦ hms
              rw [bindArgs_single_var0, Expr.argValue_shift_interpret hev1 hu1 [y2] hu1'] at h
              exact h
      · rw [Check.checkExprAt_call_external (.inl rfl) (.inr ⟨_, _, _, _, rfl⟩)] at hc
        cases hc
  · cases hev1 : e1.argValueOf? <;> cases hev2 : e2.argValueOf? <;> simp only [hev1, hev2, reduceCtorEq,
      or_self] at hmix <;>
      (unfold Exprs.reflectCasesList? at hos
       simp [hev1, hev2, reflectChild, Check.Guide.reflectChildren, Check.Guide.reflectPeel,
         Exprs.reflectCasesList?] at hos)
  · simp only [Expr.primName.injEq] at hf
    exact absurd hf.1 (by decide)
  · simp only [Expr.primName.injEq] at hf
    exact absurd hf.1 (by decide)

/-- 右辺が呼出しのパイプの規則（`E_PipeCallDirect`）の検査の成功の形（引数のある形）。左辺と全ての引数を依存列に
束縛し、依存列に当てる値は辞書の列と、宣言の順に並べた左辺と引数の変数である。 -/
theorem Check.checkExprAt_pipeCallDirect_vals {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {l f : Expr}
    {labels : List (Option String)} {positions : List Nat} {args : Exprs} {a : Ty} {ε : Eff} {h : Check.Hints}
    {gs : List Check.Guide}
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.pipe l (.call f labels positions args)) a ε
      (.node .E_PipeCallDirect h gs) = true) :
    ∃ gl ga t ds, gs = [gl, ga] ∧ Check.head q rows C Γ path f h 0 = some (t, ds) ∧
      Check.checkExprAt q rows Δ C Γ Φ R .other (Check.child path 0) l (h.ty 0) ε gl = true ∧
      Check.checkTypesAt q rows Δ C Γ Φ R (Check.child path 1) args (h.tys 0) ε ga = true ∧
      Check.valsTel q C Γ ((h.tys 0).length + 1) (bindParams Γ (h.ty 0 :: h.tys 0))
        (liftMany ((h.tys 0).length + 1) Φ) path
        (ds.map (fun d => d.toVal.rename (· + ((h.tys 0).length + 1))) ++
          recordFields ((h.tys 0).length + 1) (0 :: positions)
            (.var (h.tys 0).length :: boundVars (h.tys 0).length) (.const .unit))
        (Tel.shiftV ((h.tys 0).length + 1) 0 t) (h.ty 1) (h.eff 0) h 0 = true ∧
      Check.subtype q (bindParams Γ (h.ty 0 :: h.tys 0)) (liftMany ((h.tys 0).length + 1) Φ) h 0 (h.ty 1)
        (a.shiftV ((h.tys 0).length + 1) 0) = true := by
  rw [Check.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · rename_i l' f' labels' positions' args' gl ga heq
    simp only [Expr.pipe.injEq, Expr.call.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := heq
    split at hc
    · rename_i t ds hh
      simp only [Bool.and_eq_true, Check.allChecks] at hc
      exact ⟨gl, ga, t, ds, rfl, hh, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1⟩
    · cases hc
  · cases hc

/-- 全体の一致の一つの引数の扱いは、写すか定数のパターンに置くかである。 -/
theorem reflectArgPlans_matches_head1 (ts : List Ty) (es : List Eff) (xs : List RangeIx) (positions : List Nat)
    (e : Expr) :
    MatchesPlanOk e (ReflectArgPlan.headOf (reflectArgPlans (.primName "String.matches" ts es xs) positions [e])) := by
  have hk : ∀ (k : Nat) (e : Expr), MatchesPlanOk e (if k == 1 then
      match e.reflectPatternConstant? with
      | some str => .fixed (.string str) (.sort .string)
      | none => .translate
    else .translate) := by
    intro k e
    split
    · split
      · rename_i str hstr
        exact .inr ⟨str, hstr, rfl⟩
      · exact .inl rfl
    · exact .inl rfl
  have hm : ("String.matches" == "String.matches") = true := rfl
  rcases positions with _ | ⟨a, ps⟩
  · exact .inl rfl
  · simp only [reflectArgPlans, hm, ↓reduceIte, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil,
      ReflectArgPlan.headOf]
    exact hk a e

set_option maxHeartbeats 4000000 in
/-- 右辺が引数のある全体の一致の呼出しのパイプ（`s |> String.matches("a.c")` の形。`E_PipeCallDirect`）: 左辺と引数の
式の言明から、パイプの式の言明を得る。左辺と引数はどちらも依存列に束縛する。写しの位置の列は `0 :: positions` で、
全体の一致の写しが通れば `positions = [1]` である。引数の式の言明は、引数の写しの計画が写す（`.translate`）ときだけ
求める。 -/
theorem Expr.MathMeaningAtIn.pipeCallMatches {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {ts' : List Ty} {es : List Eff} {xs : List RangeIx}
    {l : Expr} {labels : List (Option String)} {positions : List Nat} {e2 : Expr} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hpa : ReflectPrimRetAgree q.B)
    (hstr : ReflectStrAddInputsAgree q) (hctx : CheckFormation.CtxSupport q.formation.atoms Γ)
    (hes : Check.ExprSupport q e2) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ihl : Expr.MathMeaningAtIn Obs cons ι ts η Q B l q rows Δ C Γ Φ R .other E path ηΓ)
    (ih2 : ReflectArgPlan.headOf (reflectArgPlans (.primName "String.matches" ts' es xs) positions [e2]) = .translate →
      Expr.MathMeaningAtIn Obs cons ι ts η Q B e2 q rows Δ C Γ Φ R .other E path ηΓ) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B
      (.pipe l (.call (.primName "String.matches" ts' es xs) labels positions (.cons e2 .nil))) q rows Δ C Γ Φ R p E
      path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_pipe B _ _)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨ol, hol, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨os, hos, hout⟩ := Option.bind_eq_some_iff.mp ho
  have hrl : (Exprs.cons e2 .nil).reflectList = [e2] := rfl
  rw [hrl] at hos hout
  have hok2 := reflectArgPlans_matches_head1 ts' es xs positions e2
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
  · rw [hgp] at hu
    subst hu
    rw [Check.checkExprAt.eq_def] at hc
    simp at hc
  · rw [hgp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    have hhs : hh.Support q.formation.atoms := by
      simp only [Check.Guide.Support] at hg
      exact hg.1
    obtain ⟨gl, ga, t, ds, rfl, hhd, hcl, hty, hvt, hsub⟩ := Check.checkExprAt_pipeCallDirect_vals hc
    unfold Check.head at hhd
    obtain ⟨rfl, rs, sg, hsg, rfl⟩ := CheckArguments.head_primName_tel_nil hhd
    have hgl : gl.Support q.formation.atoms := by
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      exact hg.2.1
    have hga : ga.Support q.formation.atoms := by
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      exact hg.2.2.1
    obtain ⟨lt, as', hh1, ge2, gs2, has, rfl, hce2, hrest⟩ := Check.checkTypesAt_cons hty
    obtain rfl := Check.checkTypesAt_nil_tys hrest
    rw [has] at hvt hsub
    have hlt : lt.Support (· ∈ q.formation.atoms) := by
      have h1 := hhs.tys 0
      rw [has] at h1
      exact (Ty.SupportList.iff.mp h1) lt (by simp)
    have hge2 : ge2.Support q.formation.atoms := by
      simp only [Check.Guide.Support, Check.GuidesSupport] at hga
      exact hga.2.1
    have hch2 : (Check.Guide.node .Types_cons hh1 [ge2, gs2]).reflectChildren [.Types_cons, .Each_cons] 2 =
        some [ge2, gs2] := rfl
    simp only [reflectChild, List.getElem?_cons_zero, Option.getD_some, List.getElem?_cons_succ] at hol hos
    unfold Exprs.reflectCasesList? at hos
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, hch2, Option.bind_some, reflectChild,
      List.getElem?_cons_zero, Option.getD_some, List.getElem?_cons_succ] at hos
    obtain ⟨o2, ho2, hos⟩ := Option.bind_eq_some_iff.mp hos
    obtain ⟨os', hnil, rfl⟩ := Option.map_eq_some_iff.mp hos
    have hnil' : os' = [] := by
      unfold Exprs.reflectCasesList? at hnil
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hnil
      rfl
    subst hnil'
    have hci' : ("String.matches" == "String.charactersIn") = false := rfl
    simp only [reflectCallOut?, reflectOuts, hci', Bool.false_eq_true, ↓reduceIte, List.map_cons,
      List.map_nil] at hout
    obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hout
    have hml := ihl (Check.child path' 0) gl (hh.ty 0) ε ol (hhs.ty 0) hgl hcl hol
      (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
    have hm2 : ReflectCasesMeaning ι η Q (MathMeaning cons ι ηΓ (lt.subst ts [])) o2.cases := by
      rcases hok2 with hpl | ⟨str, hpc, hpl⟩ <;> rw [hpl] at ho2 <;> dsimp only at ho2
      · refine ih2 hpl _ ge2 lt ε o2 hlt hge2 hce2 ho2 (hObs.of_sub (fun _ hm => by simp [hm])) ?_
        have hk := reflectPatternSkips_head_of_translate hpl
        have hrl2 : (Exprs.cons e2 .nil).reflectList = [e2] := rfl
        simp only [Expr.reflectCoveredWith, Exprs.reflectCoveredSkip, hrl2, hk, Bool.false_or,
          Bool.and_eq_true] at hcvr
        exact hcvr.2.1
      · cases ho2
        exact patternConst_eval_meaning
          (Check.checkExprAt_patternConst_math hr hD hstr hctx hη hΦ hpc hes hlt hge2 hce2)
    obtain ⟨c1, hc1⟩ := hml.2.1
    obtain ⟨c2, hc2⟩ := hm2.2.1
    obtain ⟨z, hz⟩ := reflectCombine_two_mem hcs hc1.1 hc2.1
    rcases ReflectTermEnv.primCall?_matches_positions hz with hp01 | hp10
    · simp only [List.cons.injEq, true_and] at hp01
      subst hp01
      have hvals : (([] : List DictEv).map fun d => d.toVal.rename (· + ([lt].length + 1))) ++
          recordFields ([lt].length + 1) [0, 1] (.var [lt].length :: boundVars [lt].length) (.const .unit) =
            [.var 1, .var 0] := by
        simp [recordFields, fieldAt, boundVars, List.range, List.range.loop]
      rw [hvals] at hvt
      refine matches_combine_meaning hml hm2 hcs (fun _ y1 y2 hy1 hy2 => ?_) (fun h => absurd h (by decide))
      have hms : MathMeanings cons ι ηΓ ([hh.ty 0, lt].map (·.subst ts [])) [y1, y2] := .cons hy1 (.cons hy2 .nil)
      have h := Check.matchesDirect_math (tys := [hh.ty 0, lt]) hr hD hpa hsg hhs ha rfl rfl hvt hsub hη hΦ hms
      rw [(bindArgs_two_vars ι ηΓ y1 y2).1, (bindArgs_two_vars ι ηΓ y1 y2).2] at h
      exact h
    · simp at hp10

end

end Benitoite.Release.Refinement.Surface
