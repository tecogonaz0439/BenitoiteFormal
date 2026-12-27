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
  （`regexMatchTerm_interpret_withSelf`）。写しが通れば、位置の列は `[0, 1]` か `[1, 0]` である
  （`ReflectTermEnv.primCall?_matches_positions`）。
- 引数の写し: 二つの値の引数の列の写しは、引数ごとの扱い（写すか、定数のパターンの文字列の項に置くか。`MatchesPlanOk`）
  の写しの列である（`Exprs.reflectCasesList?_values2`・`reflectArgPlans_matches_heads`）。どちらの扱いの場合の列も、
  引数の値の項の解釈に等しい観測を持つ（`Expr.valueArg_translate_meaning`・`Expr.patternConst_value_meaning`）。
- 腕: 二つの引数がどちらも値の呼出し（`E_CallDirectValues`）の言明（`Expr.MathMeaningAt.callMatchesValues`）。 -/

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
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty}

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
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty}

set_option maxHeartbeats 4000000 in
/-- 二つの値の引数の全体の一致の呼出し（`"abc".matches("a.c")` の形。二つの引数がどちらも値）: 局所の列の対応の下で、
呼出しの式の言明が成り立つ。型付けは値だけの直接の呼出しの規則（`E_CallDirectValues`）で、位置の列は `[0, 1]` か
`[1, 0]`（名前付きの引数）である。写しのパターンの位置は、写すか、定数のパターンの文字列の項に置く。写しの項は宣言の順に
並べた二つの引数の正規表現の所属の項であり、その解釈は、二つの値で読んだ署名の結果の型の意味を満たす。 -/
theorem Expr.MathMeaningAt.callMatchesValues {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {ts' : List Ty} {es : List Eff} {xs : List RangeIx}
    {labels : List (Option String)} {positions : List Nat} {e1 e2 : Expr} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hpa : ReflectPrimRetAgree q.B)
    {v1 v2 : Val} (hev1 : e1.argValueOf? = some v1) (hev2 : e2.argValueOf? = some v2) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hL : E.MathLocals ι η ηΓ Γ) (hQ : E.LocalsCallsAll ι η Q path) (hp : ∀ x ∈ path, x.interpret ι η = true) :
    Expr.MathMeaningAt cons ι ts η Q B
      (.call (.primName "String.matches" ts' es xs) labels positions (.cons e1 (.cons e2 .nil))) q rows Δ C Γ Φ R p E
      path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_call B _ labels _ _)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hgp ha hg hc ho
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

end Benitoite.Release.Refinement.Surface
