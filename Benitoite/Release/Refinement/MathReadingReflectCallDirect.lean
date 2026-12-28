import Benitoite.Release.Refinement.MathReadingCallParams
import Benitoite.Release.Refinement.MathReadingMatches
import Benitoite.Release.Refinement.MathReadingRecords
import Benitoite.Release.Refinement.MathReadingValueArgs

/-!
# 直接の呼出しで `@reflect` の関数を呼ぶ検査の、呼ばれる側の前提と結果の型の意味

直接の呼出しの規則（`E_CallDirect`）は、評価する引数を依存列の仮引数に束縛し、値の引数を束縛の数だけずらして当て、書いた
順の値の列を宣言の順に並べる（`recordFields`）。写しは、書いた順の写しの値の列を仮引数の順に並べる（`reflectArgsInOrder`）。

- `argObs`: 書いた順の写しの値の列から、評価する引数の位置の値の解釈を並べた列。評価した引数の観測はこの列とする。
- `ArgValuesAgree`: 値の引数の位置で、写しの値の解釈が値の項の解釈であること。
- `recordFields_argValues_interpret`: 依存列に当てる値の列の解釈は、写しの引数を仮引数の順に並べた列の解釈である。
- `Check.checkExprAt_callDirect_plain`: 辞書・範囲・行の仮引数を持たない名前付き関数の直接の呼出しの検査の成功の形。
- `Check.reflectCallDirect_math`: 写しの引数の解釈の列が、署名を閉じた証人の列で呼ばれる側の前提を満たし、結果の篩の行から
  適用の値が呼ぶ側の検査の型の意味を満たす。
- `reflectCall_symArgs_eq`・`reflectCall_res_sort`・`reflectCall_app_interpret`: 写しの記号の適用の解釈を、写しの引数の解釈の
  列での適用の値に戻す（引数と結果の値を署名の位置の sort へそろえても変わらない）。
- `Check.reflectCallDirect_value_math`: 写しの値の解釈は、呼ぶ側の検査の型の意味を満たす。
- `Exprs.reflectCasesList?_argMeaningsExact`・`argMeaningsExact_agree`: 引数の列の写しの場合から、値の引数の位置の値の一致
  （`ArgValuesAgree`）と、評価する引数の観測の意味（`MathMeanings`）を導く。
- `CheckArguments.arg_valueK_math`・`Check.callDirect_valueArgs_math`: 値の引数が局所の変数か定数なら、宣言の順に並べた
  引数の値の検査から、値の項の解釈が検査の型の意味を満たす。
-/
namespace Benitoite.Release.Refinement.Surface

/-- 書いた順の引数の写しの値の列から、評価する引数（値でない引数）の位置の値の解釈だけを並べた列。 -/
def argObs (ι : SymbolModel) (η : ObservationEnvModel) : Exprs → List ReflectValue → List (Option Observation)
  | .cons e rest, x :: xs => match e.argValueOf? with
    | some _ => argObs ι η rest xs
    | none => x.1.bind (Term.interpret ι η) :: argObs ι η rest xs
  | _, _ => []

/-- 書いた順の引数と写しの値の列の対応: 長さが同じで、値の引数の位置では、写しの値の解釈が値の項の解釈（局所の環境）である。 -/
def ArgValuesAgree (ι : SymbolModel) (η ηΓ : ObservationEnvModel) : Exprs → List ReflectValue → Prop
  | .nil, [] => True
  | .cons e rest, x :: xs => (∀ v, e.argValueOf? = some v →
      x.1.bind (Term.interpret ι η) = v.toTerm?.bind (Term.interpret ι ηΓ)) ∧ ArgValuesAgree ι η ηΓ rest xs
  | .nil, _ :: _ => False
  | .cons _ _, [] => False

theorem argEvals_length_argObs {ι : SymbolModel} {η ηΓ : ObservationEnvModel} :
    (args : Exprs) → (xs : List ReflectValue) → ArgValuesAgree ι η ηΓ args xs →
    (argEvals args.argPlan).length = (argObs ι η args xs).length
  | .nil, [], _ => rfl
  | .cons e rest, x :: xs, h => by
    cases hv : e.argValueOf? with
    | some v =>
      simp only [Exprs.argPlan, hv, argEvals, argObs]
      exact argEvals_length_argObs rest xs h.2
    | none =>
      simp only [Exprs.argPlan, hv, argEvals, argObs, List.length_cons]
      rw [argEvals_length_argObs rest xs h.2]

/-- 評価した引数の観測を前に置いた環境で、後に `R` の観測が続く位置の変数の値は、その位置の観測である。 -/
theorem ObservationEnvModel.bindArgs_mid (η : ObservationEnvModel) (pre R : List (Option Observation))
    (o : Option Observation) : (η.bindArgs (pre ++ o :: R)) R.length = o := by
  have h1 : R.length < (pre ++ o :: R).length := by simp; omega
  simp only [ObservationEnvModel.bindArgs, h1, ↓reduceIte, List.reverse_append, List.reverse_cons]
  rw [List.append_assoc, List.getElem?_append_right (by simp)]
  simp

/-- 依存列に当てる値の列（評価する引数は束縛の変数、値の引数は束縛の数だけずらした値）の、評価した引数の観測を前に置いた
環境での解釈は、写しの値の解釈の列である（前の引数の観測 `pre` を含む一般の形）。 -/
theorem argValues_interpret_gen {ι : SymbolModel} {η ηΓ : ObservationEnvModel} (L : List (Option Observation)) :
    (args : Exprs) → (xs : List ReflectValue) → ArgValuesAgree ι η ηΓ args xs →
    (∀ e ∈ args.reflectList, ∀ v, e.argValueOf? = some v → e.fieldValueOf? = some v) →
    ∀ pre : List (Option Observation), L = pre ++ argObs ι η args xs →
    (argValues L.length args.argPlan).map (fun v => (v.toTerm?).bind (Term.interpret ι (ηΓ.bindArgs L))) =
      xs.map (·.1.bind (Term.interpret ι η))
  | .nil, [], _, _, _, _ => rfl
  | .cons e rest, x :: xs, h, hf, pre, hL => by
    have hf' : ∀ e' ∈ rest.reflectList, ∀ v, e'.argValueOf? = some v → e'.fieldValueOf? = some v :=
      fun e' he' => hf e' (by simp [Exprs.reflectList, he'])
    cases hv : e.argValueOf? with
    | some v =>
      simp only [argObs, hv] at hL
      simp only [Exprs.argPlan, hv, argValues, List.map_cons]
      rw [argValues_interpret_gen L rest xs h.2 hf' pre hL, h.1 v hv]
      have he := hf e (by simp [Exprs.reflectList]) v hv
      rw [Expr.fieldValue_rename_interpret (ηΓ := ηΓ)
        (fun i => by simpa [shiftIndex] using ObservationEnvModel.bindArgs_shift ηΓ L i) e he]
    | none =>
      simp only [argObs, hv] at hL
      simp only [Exprs.argPlan, hv, argValues, List.map_cons]
      rw [argValues_interpret_gen L rest xs h.2 hf' (pre ++ [x.1.bind (Term.interpret ι η)]) (by simp [hL])]
      congr 1
      have hlen := argEvals_length_argObs rest xs h.2
      simp only [Val.toTerm?, Option.bind_some, Term.interpret, hlen, hL]
      exact ObservationEnvModel.bindArgs_mid ηΓ pre _ _

/-- 依存列に当てる値の列の解釈は、写しの値の解釈の列である。 -/
theorem argValues_interpret {ι : SymbolModel} {η ηΓ : ObservationEnvModel} {args : Exprs} {xs : List ReflectValue}
    (h : ArgValuesAgree ι η ηΓ args xs) :
    (argValues (argObs ι η args xs).length args.argPlan).map
        (fun v => (v.toTerm?).bind (Term.interpret ι (ηΓ.bindArgs (argObs ι η args xs)))) =
      xs.map (·.1.bind (Term.interpret ι η)) :=
  argValues_interpret_gen _ args xs h (fun e _ _ hv => Expr.fieldValueOf_eq_of_argValueOf e hv) [] rfl

/-- 直接の呼出しで依存列に当てる値の列（書いた順の値の列を宣言の順に並べた列）の解釈は、写しの引数を仮引数の順に並べた列
（`reflectArgsInOrder`）の解釈である。 -/
theorem recordFields_argValues_interpret {ι : SymbolModel} {η ηΓ : ObservationEnvModel} {args : Exprs}
    {xs : List ReflectValue} (h : ArgValuesAgree ι η ηΓ args xs) {n : Nat} {positions : List Nat}
    {ordered : List ReflectValue} (ho : reflectArgsInOrder n positions xs = some ordered) :
    (recordFields positions.length positions (argValues (argObs ι η args xs).length args.argPlan) (.const .unit)).map
        (fun v => (v.toTerm?).bind (Term.interpret ι (ηΓ.bindArgs (argObs ι η args xs)))) =
      ordered.map (·.1.bind (Term.interpret ι η)) := by
  have hn : positions.length = n := by
    unfold reflectArgsInOrder at ho
    split at ho
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact hc.1
    · cases ho
  rw [recordFields_map_eq, argValues_interpret h, hn,
    reflectArgsInOrder_map (fun x : ReflectValue => x.1.bind (Term.interpret ι η)) _ ho]

/-- 依存列に当てる値の列の値は、全て項を持つ。 -/
theorem argValues_toTerm_isSome (k : Nat) : (args : Exprs) → ∀ v ∈ argValues k args.argPlan, (v.toTerm?).isSome = true
  | .nil, v, hv => by simp [Exprs.argPlan, argValues] at hv
  | .cons e rest, w, hw => by
    cases hv : e.argValueOf? with
    | some _ =>
      simp only [Exprs.argPlan, hv, argValues, List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact Expr.fieldValueOf_rename_toTerm_isSome _ e (Expr.fieldValueOf_eq_of_argValueOf e hv)
      · exact argValues_toTerm_isSome k rest w hw
    | none =>
      simp only [Exprs.argPlan, hv, argValues, List.mem_cons] at hw
      rcases hw with rfl | hw
      · rfl
      · exact argValues_toTerm_isSome k rest w hw

theorem recordFields_argValues_toTerm_isSome (k n : Nat) (positions : List Nat) (args : Exprs) :
    ∀ v ∈ recordFields n positions (argValues k args.argPlan) (.const .unit), (v.toTerm?).isSome = true := by
  intro v hv
  simp only [recordFields, List.mem_map] at hv
  obtain ⟨i, -, rfl⟩ := hv
  cases h : fieldAt i positions (argValues k args.argPlan) with
  | none => rfl
  | some w =>
    simp only [Option.getD_some]
    rw [fieldAt_eq_idxOf?] at h
    obtain ⟨j, -, hj⟩ := Option.bind_eq_some_iff.mp h
    exact argValues_toTerm_isSome k args w (List.mem_of_getElem? hj)


/-- 名前付き関数の頭（辞書を持たない形）: 前置する辞書は無く、辞書の仮引数も無く、依存列は宣言の依存列（範囲の実引数を
当てた形）を型引数で具体化したものである。範囲の仮引数が無ければ範囲の実引数も無く、行の仮引数が無ければ行の実引数も無い。 -/
theorem CheckArguments.head_funName_plain {q : CheckFormation.Input} {D : Declarations} {B : Builtins}
    {sat : SatDec} {admits : AdmitsDec} {admitsR : RangeAdmitsDec} {caller : List Bool} {C : TypeCtx} {Γ : Ctx}
    {path : List Nat} {f : FunName} {ts : List Ty} {es : List Eff} {xs : List RangeIx} {g : HeadGuide} {t : Tel}
    {ds : List DictEv} {fd : FunDecl} (hf : D.funs f = some fd) (hnr : fd.rangeParams = []) (hne : fd.neffs = 0)
    (h : CheckArguments.head q D B sat admits admitsR caller C Γ path (.funName f ts es xs) g = some (t, ds)) :
    ds = [] ∧ es = [] ∧ fd.dictParams = [] ∧
      t = CheckFormation.instTel q (CheckArguments.functionRangeTel q [] fd.tel) ts [] := by
  cases g <;> simp only [CheckArguments.head, reduceCtorEq] at h
  cases hrs : closedRanges xs with
  | none => simp [hrs] at h
  | some rs =>
    simp only [hrs, hf, Option.bind_eq_bind, Option.bind_some] at h
    have h2 : (if (_ : Bool) = true then some ((_ : Tel), ([] : List DictEv)) else none) = some (t, ds) := h
    split at h2
    · next hok =>
      cases h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨hfit, hdict, -, -, hinst, -⟩ := hok
      have hrs0 : rs = [] := by
        cases rs with
        | nil => rfl
        | cons r rs => simp [CheckArguments.rangesFit, CheckArguments.rangeKinds, hnr] at hfit
      have hes0 : es = [] := by
        simp only [CheckAdmissible.instantiationCheck, Bool.and_eq_true, decide_eq_true_eq] at hinst
        exact List.eq_nil_of_length_eq_zero (by rw [hinst.1.1.1.1.2, hne])
      subst hrs0 hes0
      exact ⟨rfl, rfl, hdict, rfl⟩
    · cases h2

/-- 直接の呼出しの規則（`E_CallDirect`）で、辞書・範囲・行の仮引数を持たない名前付き関数を呼ぶ検査の成功の形: 依存列は
宣言の引数の名前と型の列から作る依存列を型引数で具体化したもので、当てる値の列は書いた順の値の列（評価する引数は束縛の
変数、値の引数は束縛の数だけずらした値）を宣言の順に並べた列である。 -/
theorem Check.checkExprAt_callDirect_plain {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {f : FunName} {ts' : List Ty}
    {es : List Eff} {xs : List RangeIx} {labels : List (Option String)} {positions : List Nat} {args : Exprs}
    {a : Ty} {ε : Eff} {hh : Check.Hints} {gs : List Check.Guide} {fd : FunDecl}
    (hfd : q.D.funs f = some fd) (hnr : fd.rangeParams = []) (hne : fd.neffs = 0)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.call (.funName f ts' es xs) labels positions args) a ε
      (.node .E_CallDirect hh gs) = true) :
    ∃ ga, gs = [ga] ∧ es = [] ∧ fd.dictParams = [] ∧ args.length = positions.length ∧
      Check.checkTypesAt q rows Δ C Γ Φ R (Check.child path 0) args.evaluated (hh.tys 0) ε ga = true ∧
      Check.valsTel q C Γ (hh.tys 0).length (bindParams Γ (hh.tys 0)) (liftMany (hh.tys 0).length Φ) path
        (recordFields positions.length positions (argValues (hh.tys 0).length args.argPlan) (.const .unit))
        (Tel.shiftV (hh.tys 0).length 0
          (CheckFormation.instTel q.formation (signatureTel fd.names fd.params fd.ret fd.eff) ts' []))
        (hh.ty 0) (hh.eff 0) hh 0 = true ∧
      Check.subtype q (bindParams Γ (hh.tys 0)) (liftMany (hh.tys 0).length Φ) hh 0 (hh.ty 0)
        (a.shiftV (hh.tys 0).length 0) = true := by
  obtain ⟨ga, t, ds, rfl, hhd, hlen, hty, hv, hsub⟩ := Check.checkExprAt_callDirect_vals hc
  unfold Check.head at hhd
  obtain ⟨rfl, rfl, hdict, rfl⟩ := CheckArguments.head_funName_plain hfd hnr hne hhd
  rw [CheckArguments.functionRangeTel, FunDecl.tel_of_dictParams_nil hdict] at hv
  simp only [List.map_nil, List.nil_append] at hv
  exact ⟨ga, rfl, rfl, hdict, hlen, hty, hv, hsub⟩

/-- 直接の呼出しの規則（`E_CallDirect`）で `@reflect` の関数を呼ぶ検査の成功から、呼ばれる側の前提と結果の型の意味を得る。
写しの引数（書いた順の写しの値の列 `xs` を仮引数の順に並べた列 `ordered`）の解釈の列は、依存列に当てる値の列の解釈の列で
ある（値の引数の位置では、写しの値の解釈が値の項の解釈であること `ArgValuesAgree` を前提に置く）。評価する引数の観測は、
評価する引数の位置の写しの値の解釈の列（`argObs`）である。

- 呼ばれる側の前提: 写しの引数の解釈の列は、署名を閉じた証人の列で `LogicDefs.ArgsPre` を満たす。
- 結果: 署名を閉じた証人の列で結果の篩の行が成り立ち、表の行の結果の型の意味が検査の依存列の結果の型の意味に移れば、
  写しの引数の解釈の列での適用の値は、呼ぶ側の検査の型の意味を満たす。 -/
theorem Check.reflectCallDirect_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {f : FunName} {ts' : List Ty} {es : List Eff} {xs : List RangeIx}
    {labels : List (Option String)} {positions : List Nat} {args : Exprs} {a : Ty} {ε : Eff} {hh : Check.Hints}
    {gs : List Check.Guide} {fd : FunDecl} {nv' : Nat}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : ConsFieldsNoTVar cons)
    (hread : ConsFieldsReadable cons) (hpar : ∀ τs os, ι.apply (.param 0) τs os = none)
    (hhs : hh.Support q.formation.atoms) (ha : a.Support (· ∈ q.formation.atoms))
    (hfd : q.D.funs f = some fd) (hnr : fd.rangeParams = []) (hne : fd.neffs = 0)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.call (.funName f ts' es xs) labels positions args) a ε
      (.node .E_CallDirect hh gs) = true)
    (hT : (signatureTel fd.names fd.params fd.ret fd.eff).Support (· ∈ q.formation.atoms))
    (has : Ty.SupportList (· ∈ q.formation.atoms) ts') (hasw : ∀ a ∈ ts', (a.subst ts []).WF 0 0 nv')
    (hnl : fd.params.length ≤ fd.names.length) {nt : Nat}
    (hw : (Ty.dependentFn (signatureTel fd.names fd.params fd.ret fd.eff)).WF 0 nt 0) (hn : nt ≤ ts'.length)
    (hrw : (signatureTel fd.names fd.params fd.ret fd.eff).RowsIn (· < 0))
    (hps : ∀ a ∈ fd.params, a.ReadPredsAt (fun _ _ => True))
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) {η : ObservationEnvModel} {xsR : List ReflectValue}
    (hX : ArgValuesAgree ι η ηΓ args xsR)
    (hos : MathMeanings cons ι ηΓ ((hh.tys 0).map (·.subst ts [])) (argObs ι η args xsR))
    (hval : ∀ v ∈ recordFields positions.length positions (argValues (hh.tys 0).length args.argPlan) (.const .unit),
      ∀ path b g, b.Support (· ∈ q.formation.atoms) → g.Support q.formation.atoms →
      CheckArguments.arg q.formation q.D q.B q.satDec C Γ (argObs ι η args xsR).length (bindParams Γ (hh.tys 0))
        (liftMany (hh.tys 0).length Φ) q.proofSteps path v b g = true →
      MathMeaning cons ι (ηΓ.bindArgs (argObs ι η args xsR)) (b.subst ts [])
        ((v.toTerm?).bind (Term.interpret ι (ηΓ.bindArgs (argObs ι η args xsR)))))
    {ordered : List ReflectValue} (hord : reflectArgsInOrder fd.params.length positions xsR = some ordered)
    {L : LogicDefs} (hwf : LogicDefs.reflectWellFormedOk L = true) {d : LogicDef} (hd : L.lookup f = some d)
    (hap : ι.apply = L.standardModel.apply) (hdp : d.params = fd.params)
    (hdr : d.argumentRefinements = ((List.range fd.params.length).zip fd.params).map (fun x : Nat × Ty =>
      Pred.ofConjuncts (x.2.refinementPredicates.map (predBind (argumentRefinementEnv fd.params.length x.1)))))
    (hl : ((ts'.map (·.subst ts [])).map (Ty.closeValues ηΓ.closeEnv)).length = d.tparams) :
    L.ArgsPre cons L.standardModel f
        (((ts'.map (·.subst ts [])).map (Ty.closeValues ηΓ.closeEnv)).map (Ty.closeSigs ι))
        (ordered.map (·.1.bind (Term.interpret ι η))) ∧
      (MathArgs cons ι (d.params.map (·.subst ((ts'.map (·.subst ts [])).map (Ty.closeValues ηΓ.closeEnv)) []))
          (ordered.map (·.1.bind (Term.interpret ι η))) ∧
        ∀ p ∈ d.argumentRefinements,
          p.interpret ι (ObservationEnvModel.ofArgs (ordered.map (·.1.bind (Term.interpret ι η)))) = true) ∧
      ((hf : fd.ret.ReadPredsAt (fun _ _ => True)) → (hrr : d.ret.ReadPredsAt (fun _ _ => True)) →
        ∀ {nr nt₂ : Nat}, d.ret.WF nr nt₂ fd.params.length →
        L.ResultHoldsAt cons L.standardModel f
          (((ts'.map (·.subst ts [])).map (Ty.closeValues ηΓ.closeEnv)).map (Ty.closeSigs ι))
          (ordered.map (·.1.bind (Term.interpret ι η))) →
        (∀ w, MathMeaning cons ι (ηΓ.bindArgs (ordered.map (·.1.bind (Term.interpret ι η))))
            (d.ret.subst ((ts'.map (·.subst ts [])).map (Ty.closeValues ηΓ.closeEnv)) []) w →
          MathMeaning cons ι (ηΓ.bindArgs (ordered.map (·.1.bind (Term.interpret ι η))))
            (fd.ret.subst ((ts'.map (·.subst ts [])).map (Ty.closeValues ηΓ.closeEnv)) []) w) →
        MathMeaning cons ι ηΓ (a.subst ts [])
          (ι.apply (.defined f) (Ty.typeArgSorts ((ts'.map (·.subst ts [])).map (Ty.closeValues ηΓ.closeEnv)))
            (ordered.map (·.1.bind (Term.interpret ι η))))) := by
  obtain ⟨ga, -, rfl, -, hlen, -, hv, hsub⟩ := Check.checkExprAt_callDirect_plain hfd hnr hne hc
  have hol : (argObs ι η args xsR).length = (hh.tys 0).length := by simpa using hos.length_eq
  have heq := recordFields_argValues_interpret hX hord
  rw [hol] at heq
  have hvs := recordFields_argValues_toTerm_isSome (hh.tys 0).length positions.length positions args
  have hpl : fd.params.length = positions.length := by
    unfold reflectArgsInOrder at hord
    split at hord
    · rename_i hc'
      simp only [Bool.and_eq_true, beq_iff_eq] at hc'
      exact hc'.1.symm
    · cases hord
  have hlv : fd.params.length =
      (recordFields positions.length positions (argValues (hh.tys 0).length args.argPlan) (.const .unit)).length := by
    simp [recordFields, hpl]
  have hpre := Check.reflectCall_argsPre hr hD hcons hread hpar hhs hT has hasw hv hvs hη hΦ _ hos hval hlv hnl
    hw hn hrw hps hwf hd hap hdp (by rw [hdr]) hl
  rw [heq] at hpre
  obtain ⟨hW, hWs, -, -, -⟩ := reflectCallWitness_facts ι ηΓ hasw
  have hargs := Check.callTel_args_math hr hD hread hpar hhs hT has hasw hv hvs hη hΦ _ hos hval hlv hnl hw hn hrw
    hps hW
  have hrefs := MathArgs.argumentRefinements_interpret hargs (Tel.signatureTel_param_wf hw hnl)
  rw [← hdr] at hrefs
  rw [← hdp] at hargs hps
  rw [heq] at hargs hrefs
  refine ⟨hpre, ⟨hargs, hrefs⟩, fun hf hrr nr nt₂ hretw hres hdecl => ?_⟩
  have h := Check.reflectCall_result_math (T := signatureTel fd.names fd.params fd.ret fd.eff)
    (os := argObs ι η args xsR) hr hD hcons hread hpar ha hhs hT has hw hn hrw hasw hv hsub hvs hη hΦ hos hwf hd
    hap (by rw [Tel.result_signatureTel]; exact hf) (by rw [← hlv]; exact hretw) hl hW hWs hps hrr
    (by rw [heq]; exact hargs) (by rw [heq]; exact hrefs) (by rw [heq]; exact hres)
    (by rw [heq, Tel.result_signatureTel]; exact hdecl)
  rw [heq] at h
  exact h


/-- 最上位が型の適用でない型の、型の代入の後の位置は、型変数の位置を代入の像の位置に替えた位置である。 -/
theorem Ty.reflectSlot_subst_noTopApp {a : Ty} (h : a.NoTopApp) (W : List Ty) :
    (a.subst W []).reflectSlot = a.reflectSlot.mapTVar fun i => ((typeEnvAt 0 W []).types i).reflectSlot := by
  rw [Ty.subst_eq_rawBind_norm, Ty.reflectSlot_norm, Ty.reflectSlot_rawBind _ a h]

/-- `@reflect` の関数の呼出しの写しの仮引数の型（篩を消して呼出しの型引数で具体化した型）の見方が sort `s` なら、宣言の
仮引数の型に閉じた証人の列を代入した型の sort も `s` である。 -/
theorem reflectCall_want_sort {p : Ty} (hna : p.NoTopApp) {ts' : List Ty} {w : ErasedTy}
    (hw : p.erase.inst (ts'.map Ty.erase) = some w) (ts : List Ty) (ν : ObservationEnv) {s : «Sort»}
    (hs : w.reflectSlot.viewSort = some s) :
    (p.subst ((ts'.map (·.subst ts [])).map (Ty.closeValues ν)) []).sort? = some s := by
  have h1 := ErasedTy.reflectSlot_of_inst hw
  have hf := SortSlot.eq_fixed_of_viewSort hs
  rw [hf] at h1
  refine (Ty.reflectSlot_fixed_iff _).mp ?_
  rw [Ty.reflectSlot_subst_noTopApp hna]
  cases hp : p.reflectSlot with
  | fixed s' =>
    rw [hp] at h1
    simpa [SortSlot.instTypes, SortSlot.mapTVar] using h1.symm
  | unobserved =>
    rw [hp] at h1
    simp [SortSlot.instTypes, SortSlot.mapTVar] at h1
  | tvar i =>
    rw [hp] at h1
    simp only [SortSlot.instTypes, SortSlot.mapTVar] at h1
    cases ht : ts'[i]? with
    | none => rw [ht] at h1; cases h1
    | some t =>
      rw [ht] at h1
      have hts : t.sort? = some s := (Ty.reflectSlot_fixed_iff t).mp h1.symm
      have hi : i < ts'.length := (List.getElem?_eq_some_iff.mp ht).1
      simp only [SortSlot.mapTVar, typeEnvAt, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, List.length_map, hi,
        List.getElem?_map, ht, Option.map_some, Option.getD_some, shiftTypes_zero]
      exact (Ty.reflectSlot_fixed_iff _).mpr (by rw [Ty.sort?_closeValues]; exact Ty.sort?_subst_of hts ts)


/-- 写しの引数の列の記号の引数の観測: 各位置の型の見方が sort なら、項の値をその sort へそろえても変わらず、項を持たない
位置の型は観測を持たない（`ReflectValue.Fits`）なら、記号の引数の観測の列は、写しの値の解釈の列である。 -/
theorem symArgs_reflectValues_eq {ι : SymbolModel} {η : ObservationEnvModel} :
    (xs : List ReflectValue) → (∀ x ∈ xs, x.Fits = true) →
    (∀ (i : Nat) (x : ReflectValue), xs[i]? = some x → ∀ (t : Term) (s : «Sort»), x.1 = some t →
      x.2.reflectSlot.viewSort = some s →
      Observation.alignTo (some s) (t.interpret ι η) = t.interpret ι η) →
    symArgs ι η ((xs.map Prod.snd).map ErasedTy.reflectSlot) (xs.map Prod.fst) =
      xs.map (·.1.bind (Term.interpret ι η))
  | [], _, _ => rfl
  | (t?, ty) :: xs, hf, ha => by
    have ih := symArgs_reflectValues_eq (ι := ι) (η := η) xs (fun x hx => hf x (List.mem_cons_of_mem _ hx))
      (fun i x hx => ha (i + 1) x (by simpa using hx))
    simp only [List.map_cons]
    rw [symArgs_cons]
    simp only [List.head?_cons, Option.bind_some, List.tail_cons, ih]
    congr 1
    cases t? with
    | none =>
      have h0 := hf _ List.mem_cons_self
      simp only [ReflectValue.Fits, Option.isSome_none, Bool.false_or, beq_iff_eq] at h0
      simp [h0, SortSlot.viewSort]
    | some t =>
      cases hv : ty.reflectSlot.viewSort with
      | none => rfl
      | some s => exact ha 0 _ rfl t s rfl hv

/-- `mapM` が成功すれば、各位置の値の像は結果の同じ位置にある。 -/
theorem mapM_getElem?_some {α β : Type} {f : α → Option β} :
    (l : List α) → {ys : List β} → l.mapM f = some ys → ∀ (i : Nat) (a : α), l[i]? = some a →
      ∃ b, ys[i]? = some b ∧ f a = some b
  | [], _, _, i, a, h => by simp at h
  | x :: l, ys, h, i, a, hi => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      exact ⟨b, rfl, hb⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi ⊢
      exact mapM_getElem?_some l hbs i a hi

/-- `@reflect` の関数の呼出しの写しの記号の引数の観測: 写しの引数の列 `ordered` の型の列が仮引数の型を具体化した列
`want` で、写しの引数の解釈の列が、仮引数の型に閉じた証人の列を代入した型の列の意味（`MathArgs`）を満たせば、記号の
引数の観測の列は、写しの引数の解釈の列である。 -/
theorem reflectCall_symArgs_eq {cons : ConName → Option ConDecl} {ι ι' : SymbolModel} {η : ObservationEnvModel}
    {ps : List Ty} (hna : ∀ p ∈ ps, p.NoTopApp) {ts' : List Ty} {want : List ErasedTy}
    (hwant : ps.mapM (fun a => a.erase.inst (ts'.map Ty.erase)) = some want) (ts : List Ty) (ν : ObservationEnv)
    {ordered : List ReflectValue} (hsnd : ordered.map Prod.snd = want) (hfit : ∀ x ∈ ordered, x.Fits = true)
    (hargs : MathArgs cons ι' (ps.map (·.subst ((ts'.map (·.subst ts [])).map (Ty.closeValues ν)) []))
      (ordered.map (·.1.bind (Term.interpret ι η)))) :
    symArgs ι η (want.map ErasedTy.reflectSlot) (ordered.map Prod.fst) =
      ordered.map (·.1.bind (Term.interpret ι η)) := by
  rw [← hsnd]
  refine symArgs_reflectValues_eq ordered hfit fun i x hx t s ht hs => ?_
  have hlen : ps.length = ordered.length := by simpa using hargs.1
  have hi : i < ordered.length := (List.getElem?_eq_some_iff.mp hx).1
  obtain ⟨p, hp⟩ : ∃ p, ps[i]? = some p := ⟨ps[i]'(by omega), List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨w, hw, hwi⟩ := mapM_getElem?_some ps hwant i p hp
  have hwx : w = x.2 := by
    rw [← hsnd] at hw
    simp only [List.getElem?_map, hx, Option.map_some, Option.some.injEq] at hw
    exact hw.symm
  subst hwx
  have hm := hargs.2 i (p.subst ((ts'.map (·.subst ts [])).map (Ty.closeValues ν)) []) (t.interpret ι η)
    (by simp only [List.getElem?_map, hp, Option.map_some]) (by simp only [List.getElem?_map, hx, Option.map_some, ht,
      Option.bind_some])
  exact MathMeaning.alignTo_eq hm fun s' hs' => by
    cases hs'
    exact reflectCall_want_sort (hna p (List.mem_of_getElem? hp)) hwi ts ν hs


/-- `@reflect` の関数の呼出しの写しの結果の型（篩を消して呼出しの型引数で具体化した型）の位置が記号の意味 `ι` の下で
sort `s` に読めるなら、宣言の結果の型に証人の列 `W` を代入した型の sort も `s` である。証人の列の各位置の sort は、呼出しの
型引数の位置を `ι` で読んだ sort とする（`Surface.HasTypeQ.reflect_typeArgs_closeValues_witness` の形）。 -/
theorem reflectCall_res_sort {p : Ty} (hna : p.NoTopApp) {ts' W : List Ty} {w : ErasedTy}
    (hw : p.erase.inst (ts'.map Ty.erase) = some w) {ι : SymbolModel}
    (hτ : ∀ (j : Nat) (t : Ty), ts'[j]? = some t → t.reflectSlot.resolve ι = (W[j]?).bind Ty.sort?)
    (hl : W.length = ts'.length) (hpt : ∀ i, p.reflectSlot = .tvar i → i < ts'.length) {s : «Sort»}
    (hs : w.reflectSlot.resolve ι = some s) : (p.subst W []).sort? = some s := by
  have h1 := ErasedTy.reflectSlot_of_inst hw
  rw [h1] at hs
  refine (Ty.reflectSlot_fixed_iff _).mp ?_
  rw [Ty.reflectSlot_subst_noTopApp hna]
  cases hp : p.reflectSlot with
  | fixed s' =>
    rw [hp] at hs
    simp only [SortSlot.instTypes, SortSlot.mapTVar, SortSlot.resolve, Option.some.injEq] at hs
    subst hs
    rfl
  | unobserved =>
    rw [hp] at hs
    simp [SortSlot.instTypes, SortSlot.mapTVar, SortSlot.resolve] at hs
  | tvar i =>
    have hi := hpt i hp
    rw [hp] at hs
    simp only [SortSlot.instTypes, SortSlot.mapTVar] at hs
    obtain ⟨t, ht⟩ : ∃ t, ts'[i]? = some t := ⟨ts'[i], List.getElem?_eq_getElem hi⟩
    rw [ht] at hs
    rw [hτ i t ht] at hs
    have hiW : i < W.length := by omega
    obtain ⟨u, hu, hus⟩ := Option.bind_eq_some_iff.mp hs
    simp only [SortSlot.mapTVar, typeEnvAt, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, hiW, hu, Option.getD_some,
      shiftTypes_zero]
    exact (Ty.reflectSlot_fixed_iff _).mpr hus

/-- `@reflect` の関数の呼出しの写しの項の解釈は、記号の引数の観測の列での適用の値を、結果の型の位置の sort へそろえた値で
ある。 -/
theorem reflectCall_app_interpret (ι : SymbolModel) (η : ObservationEnvModel) (f : FunName) (es want : List ErasedTy)
    (res : ErasedTy) (args : List (Option Term)) :
    (Term.app (.defined f) (reflectInstSig es want res) args).interpret ι η =
      Observation.alignTo (res.reflectSlot.resolve ι)
        (ι.apply (.defined f) ((reflectInstSig es want res).resolvedTypeArgs ι)
          (symArgs ι η (want.map ErasedTy.reflectSlot) args)) := by
  simp [Term.interpret, SymbolModel.applyRef, reflectInstSig]


/-- `@reflect` の関数の呼出しの写しの形（`ReflectTermEnv.call?_app` に、写しの引数の型の列が具体化した仮引数の型の列で
あることと、各引数が `ReflectValue.Fits` であることを加えた形）。 -/
theorem ReflectTermEnv.call?_app_fits {E : ReflectTermEnv} {fn : FunName} {ts : List Ty} {positions : List Nat}
    {xs : List ReflectValue} {v : ReflectValue} (h : E.call? fn ts positions xs = some v) :
    ∃ sig ordered want res, E.sigOf fn = some sig ∧
      reflectArgsInOrder sig.params.length positions xs = some ordered ∧
      sig.params.mapM (fun a => a.erase.inst (ts.map Ty.erase)) = some want ∧
      sig.ret.erase.inst (ts.map Ty.erase) = some res ∧ ordered.map Prod.snd = want ∧
      (∀ x ∈ ordered, x.Fits = true) ∧
      v = (some (.app (.defined fn) (reflectInstSig (ts.map Ty.erase) want res) (ordered.map Prod.fst)), res) := by
  unfold ReflectTermEnv.call? at h
  obtain ⟨sig, hs, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · obtain ⟨ordered, ho, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨want, hw, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨res, hr, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hc
      exact ⟨sig, ordered, want, res, hs, ho, hw, hr, hc.1, hc.2, rfl⟩
    · cases h
  · cases h

/-- 直接の呼出しの規則（`E_CallDirect`）で `@reflect` の関数を呼ぶ式の写しの値の意味: 写しの値の解釈は、呼ぶ側の検査の型の
意味を満たす。前提は `Check.reflectCallDirect_math` の前提に、写しの署名と宣言の対応（`hsp`・`hsr`・`hdret`）、仮引数と
結果の型の最上位が型の適用でないこと、結果の型の位置の型変数が型引数の範囲にあること、証人の列の sort が写しの署名の型引数の
sort であること（`hτW`。`Surface.HasTypeQ.reflect_typeArgs_closeValues_witness` の形）、署名を閉じた証人の列で結果の篩の行が
成り立つことを加えたものである。 -/
theorem Check.reflectCallDirect_value_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {f : FunName} {ts' : List Ty} {es : List Eff} {xs : List RangeIx}
    {labels : List (Option String)} {positions : List Nat} {args : Exprs} {a : Ty} {ε : Eff} {hh : Check.Hints}
    {gs : List Check.Guide} {fd : FunDecl} {nv' : Nat}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : ConsFieldsNoTVar cons)
    (hread : ConsFieldsReadable cons) (hpar : ∀ τs os, ι.apply (.param 0) τs os = none)
    (hhs : hh.Support q.formation.atoms) (ha : a.Support (· ∈ q.formation.atoms))
    (hfd : q.D.funs f = some fd) (hnr : fd.rangeParams = []) (hne : fd.neffs = 0)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.call (.funName f ts' es xs) labels positions args) a ε
      (.node .E_CallDirect hh gs) = true)
    (hT : (signatureTel fd.names fd.params fd.ret fd.eff).Support (· ∈ q.formation.atoms))
    (has : Ty.SupportList (· ∈ q.formation.atoms) ts') (hasw : ∀ a ∈ ts', (a.subst ts []).WF 0 0 nv')
    (hnl : fd.params.length ≤ fd.names.length) {nt : Nat}
    (hw : (Ty.dependentFn (signatureTel fd.names fd.params fd.ret fd.eff)).WF 0 nt 0) (hn : nt ≤ ts'.length)
    (hrw : (signatureTel fd.names fd.params fd.ret fd.eff).RowsIn (· < 0))
    (hps : ∀ a ∈ fd.params, a.ReadPredsAt (fun _ _ => True))
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) {η : ObservationEnvModel} {xsR : List ReflectValue}
    (hX : ArgValuesAgree ι η ηΓ args xsR)
    (hos : MathMeanings cons ι ηΓ ((hh.tys 0).map (·.subst ts [])) (argObs ι η args xsR))
    (hval : ∀ v ∈ recordFields positions.length positions (argValues (hh.tys 0).length args.argPlan) (.const .unit),
      ∀ path b g, b.Support (· ∈ q.formation.atoms) → g.Support q.formation.atoms →
      CheckArguments.arg q.formation q.D q.B q.satDec C Γ (argObs ι η args xsR).length (bindParams Γ (hh.tys 0))
        (liftMany (hh.tys 0).length Φ) q.proofSteps path v b g = true →
      MathMeaning cons ι (ηΓ.bindArgs (argObs ι η args xsR)) (b.subst ts [])
        ((v.toTerm?).bind (Term.interpret ι (ηΓ.bindArgs (argObs ι η args xsR)))))
    {E : ReflectTermEnv} {sig : ReflectCallSig} (hsig : E.sigOf f = some sig) (hsp : sig.params = fd.params)
    (hsr : sig.ret = fd.ret) {v : ReflectValue} (hcall : E.call? f ts' positions xsR = some v)
    {L : LogicDefs} (hwf : LogicDefs.reflectWellFormedOk L = true) {d : LogicDef} (hd : L.lookup f = some d)
    (hap : ι.apply = L.standardModel.apply) (hdp : d.params = fd.params) (hdret : d.ret = fd.ret.eraseRanges)
    (hdr : d.argumentRefinements = ((List.range fd.params.length).zip fd.params).map (fun x : Nat × Ty =>
      Pred.ofConjuncts (x.2.refinementPredicates.map (predBind (argumentRefinementEnv fd.params.length x.1)))))
    (hl : ((ts'.map (·.subst ts [])).map (Ty.closeValues ηΓ.closeEnv)).length = d.tparams)
    (hnaP : ∀ p ∈ fd.params, p.NoTopApp) (hnaR : d.ret.NoTopApp)
    (hptR : ∀ i, d.ret.reflectSlot = .tvar i → i < ts'.length)
    (hτW : ∀ (args : List ErasedTy) (res : ErasedTy),
      Ty.typeArgSorts ((ts'.map (·.subst ts [])).map (Ty.closeValues ηΓ.closeEnv)) =
        (reflectInstSig (ts'.map Ty.erase) args res).resolvedTypeArgs ι)
    (hf : fd.ret.ReadPredsAt (fun _ _ => True)) (hrr : d.ret.ReadPredsAt (fun _ _ => True))
    {nr nt₂ : Nat} (hretw : d.ret.WF nr nt₂ fd.params.length)
    (hres : ∀ ordered : List ReflectValue, reflectArgsInOrder fd.params.length positions xsR = some ordered →
      L.ResultHoldsAt cons L.standardModel f
        (((ts'.map (·.subst ts [])).map (Ty.closeValues ηΓ.closeEnv)).map (Ty.closeSigs ι))
        (ordered.map (·.1.bind (Term.interpret ι η))))
    (hdecl : ∀ (us : List (Option Observation)) w, MathMeaning cons ι (ηΓ.bindArgs us)
        (d.ret.subst ((ts'.map (·.subst ts [])).map (Ty.closeValues ηΓ.closeEnv)) []) w →
      MathMeaning cons ι (ηΓ.bindArgs us)
        (fd.ret.subst ((ts'.map (·.subst ts [])).map (Ty.closeValues ηΓ.closeEnv)) []) w) :
    MathMeaning cons ι ηΓ (a.subst ts []) (v.1.bind (Term.interpret ι η)) := by
  obtain ⟨sig', ordered, want, res, hs', hord, hwant, hres', hsnd, hfit, rfl⟩ := ReflectTermEnv.call?_app_fits hcall
  rw [hsig] at hs'
  cases hs'
  rw [hsp] at hord hwant
  rw [hsr] at hres'
  obtain ⟨-, ⟨hargs, hrefs⟩, hR⟩ := Check.reflectCallDirect_math hr hD hcons hread hpar hhs ha hfd hnr hne hc hT
    has hasw hnl hw hn hrw hps hη hΦ hX hos hval hord hwf hd hap hdp hdr hl
  have hm := hR hf hrr hretw (hres ordered hord) (hdecl _)
  obtain ⟨-, hWs, ho, -, -⟩ := reflectCallWitness_facts ι ηΓ hasw
  have hps' : ∀ a ∈ d.params, a.ReadPredsAt (fun _ _ => True) := by rw [hdp]; exact hps
  have h1 := LogicDefs.ResultHoldsAt.closeSigs_math hcons hread hwf hd hap (hres ordered hord) hl hWs ho hps' hrr
    hargs hrefs
  have hτ : ∀ (j : Nat) (t : Ty), ts'[j]? = some t →
      t.reflectSlot.resolve ι = (((ts'.map (·.subst ts [])).map (Ty.closeValues ηΓ.closeEnv))[j]?).bind Ty.sort? := by
    intro j t ht
    have h2 := congrArg (·[j]?) (hτW want res)
    simp only [Ty.typeArgSorts, SymbolSig.resolvedTypeArgs, reflectInstSig, List.getElem?_map, ht,
      Option.map_some, ErasedTy.reflectSlot_erase, Option.some.injEq] at h2
    simp only [List.getElem?_map, ht, Option.map_some, Option.bind_some]
    exact h2.symm
  have hdw : d.ret.erase.inst (ts'.map Ty.erase) = some res := by rw [hdret, Ty.erase_eraseRanges]; exact hres'
  rw [hdp] at hargs
  simp only [Option.bind_some]
  rw [reflectCall_app_interpret, ← hτW want res,
    reflectCall_symArgs_eq hnaP hwant ts ηΓ.closeEnv hsnd hfit hargs,
    MathMeaning.alignTo_eq h1 (fun s hs => reflectCall_res_sort hnaR hdw hτ (by simp) hptR hs)]
  exact hm

section
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty}

/-- 引数の列の各引数の値の条件（値の引数は値の項の解釈そのもの）: 評価する引数は案内の型の列の型の意味、値の引数は
値の項の局所の環境での解釈に等しいこと。 -/
def argMeaningsExact (cons : ConName → Option ConDecl) (ι : SymbolModel) (ηΓ : ObservationEnvModel) (ts : List Ty) :
    Exprs → List Ty → List (Option Observation → Prop)
  | .nil, _ => []
  | .cons e rest, tys => match e.argValueOf?, tys with
    | some v, tys => (· = v.toTerm?.bind (Term.interpret ι ηΓ)) :: argMeaningsExact cons ι ηΓ ts rest tys
    | none, l :: tys' => MathMeaning cons ι ηΓ (l.subst ts []) :: argMeaningsExact cons ι ηΓ ts rest tys'
    | none, [] => (fun _ => True) :: argMeaningsExact cons ι ηΓ ts rest []

/-- 値の引数を飛ばし全てを写す引数の列の写しで、評価する引数が式の言明を満たし、値の引数の局所の変数が文脈にあれば、各引数の
写しの場合の列は、引数の値の条件の列（`argMeaningsExact`）の意味を満たす。 -/
theorem Exprs.reflectCasesList?_argMeaningsExact {cons : ConName → Option ConDecl} {Q : CallCond}
    {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hL : E.MathLocals ι η ηΓ Γ)
    (hQ : E.LocalsCallsAll ι η Q path) (hp : ∀ x ∈ path, x.interpret ι η = true) :
    (args : Exprs) → (plans : List ReflectArgPlan) → (∀ pl ∈ plans, pl = .translate) → (tys : List Ty) →
    (path' : List Nat) → (gl : Check.Guide) → (ε : Eff) → (os : List ReflectSlotOut) →
    Ty.SupportList (· ∈ q.formation.atoms) tys → gl.Support q.formation.atoms →
    Check.checkTypesAt q rows Δ C Γ Φ R path' args.evaluated tys ε gl = true →
    (∀ e ∈ args.reflectList, e.argValueOf? = none →
      Expr.MathMeaningAt cons ι ts η Q B e q rows Δ C Γ Φ R .other E path ηΓ) →
    (∀ e ∈ args.reflectList, ∀ v, e.argValueOf? = some v → v.LocalsIn Γ) →
    args.reflectCasesList? B E path true plans gl = some os →
    ListForall₂ (fun cs M => ReflectCasesMeaning ι η Q M cs) (os.map (·.cases))
      (argMeaningsExact cons ι ηΓ ts args tys)
  | .nil, _, _, tys, _, gl, _, os, _, _, _, _, _, h => by
    unfold Exprs.reflectCasesList? at h
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact .nil
  | .cons e rest, plans, hpl, tys, path', gl, ε, os, hts, hgl, hty, ih, hlv, h => by
    have hhead : ReflectArgPlan.headOf plans = .translate := by
      cases plans with
      | nil => rfl
      | cons pl _ => exact hpl pl List.mem_cons_self
    have hpl' : ∀ pl ∈ plans.tail, pl = .translate := fun pl h' => hpl pl (List.mem_of_mem_tail h')
    have ihr : ∀ e' ∈ rest.reflectList, e'.argValueOf? = none →
        Expr.MathMeaningAt cons ι ts η Q B e' q rows Δ C Γ Φ R .other E path ηΓ :=
      fun e' he' => ih e' (by simp [Exprs.reflectList, he'])
    have hlvr : ∀ e' ∈ rest.reflectList, ∀ v, e'.argValueOf? = some v → v.LocalsIn Γ :=
      fun e' he' => hlv e' (by simp [Exprs.reflectList, he'])
    unfold Exprs.reflectCasesList? at h
    cases hv : e.argValueOf? with
    | some v =>
      simp only [hv, Option.isSome_some, Bool.and_self, ↓reduceIte, hhead] at h
      obtain ⟨o, ho, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨os', hos', rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [Exprs.evaluated_cons, hv] at hty
      have hsome : (v.toTerm?).isSome = true := by
        have := Expr.fieldValueOf_rename_toTerm_isSome id e (Expr.fieldValueOf_eq_of_argValueOf e hv)
        rwa [Val.rename_identity] at this
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hsome
      have hm := Expr.valueArg_translate_meaning hη hL hQ hp hv hu (hlv e (by simp [Exprs.reflectList]) v hv) ho
      simp only [argMeaningsExact, hv, List.map_cons, hu, Option.bind_some]
      exact .cons hm (Exprs.reflectCasesList?_argMeaningsExact hη hL hQ hp rest _ hpl' tys path' gl ε os' hts hgl
        hty ihr hlvr hos')
    | none =>
      simp only [hv, Option.isSome_none, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h
      simp only [Exprs.evaluated_cons, hv] at hty
      obtain ⟨l, tys', hh, ge, gs, rfl, rfl, hce, hrest⟩ := Check.checkTypesAt_cons hty
      have hch : (Check.Guide.node .Types_cons hh [ge, gs]).reflectChildren [.Types_cons, .Each_cons] 2 =
          some [ge, gs] := rfl
      simp only [hch, Option.bind_some, hhead, reflectChild, List.getElem?_cons_zero, Option.getD_some,
        List.getElem?_cons_succ] at h
      obtain ⟨o, ho, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨os', hos', rfl⟩ := Option.map_eq_some_iff.mp h
      have hl : l.Support (· ∈ q.formation.atoms) := (Ty.SupportList.iff.mp hts) l (by simp)
      have hts' : Ty.SupportList (· ∈ q.formation.atoms) tys' :=
        Ty.SupportList.iff.mpr fun t ht => (Ty.SupportList.iff.mp hts) t (by simp [ht])
      have hge : ge.Support q.formation.atoms := by
        simp only [Check.Guide.Support, Check.GuidesSupport] at hgl
        exact hgl.2.1
      have hgs : gs.Support q.formation.atoms := by
        simp only [Check.Guide.Support, Check.GuidesSupport] at hgl
        exact hgl.2.2.1
      have hm := ih e (by simp [Exprs.reflectList]) hv _ ge l ε o hl hge hce ho
      simp only [argMeaningsExact, hv, List.map_cons]
      exact .cons hm (Exprs.reflectCasesList?_argMeaningsExact hη hL hQ hp rest _ hpl' tys' _ gs ε os' hts' hgs
        hrest ihr hlvr hos')

/-- 値の条件の列（`argMeaningsExact`）を満たす写しの値の列は、値の引数の位置で値の項の解釈に等しく（`ArgValuesAgree`）、
評価する引数の位置の値の解釈の列（`argObs`）は、案内の型の列の意味を満たす。 -/
theorem argMeaningsExact_agree {cons : ConName → Option ConDecl} {ηΓ : ObservationEnvModel}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred}
    {R : Option Ty} {ε : Eff} :
    (args : Exprs) → (tys : List Ty) → (path : List Nat) → (gl : Check.Guide) → (xs : List ReflectValue) →
    Check.checkTypesAt q rows Δ C Γ Φ R path args.evaluated tys ε gl = true →
    ListForall₂ (fun (x : ReflectValue) (M : Option Observation → Prop) => M (x.1.bind (Term.interpret ι η))) xs
      (argMeaningsExact cons ι ηΓ ts args tys) →
    ArgValuesAgree ι η ηΓ args xs ∧ MathMeanings cons ι ηΓ (tys.map (·.subst ts [])) (argObs ι η args xs)
  | .nil, tys, _, _, xs, hty, hx => by
    obtain rfl := Check.checkTypesAt_nil_tys hty
    cases hx
    exact ⟨trivial, .nil⟩
  | .cons e rest, tys, path, gl, xs, hty, hx => by
    cases hv : e.argValueOf? with
    | some v =>
      simp only [Exprs.evaluated_cons, hv] at hty
      simp only [argMeaningsExact, hv] at hx
      cases hx with
      | cons hx1 hx' =>
        obtain ⟨ha, hm⟩ := argMeaningsExact_agree rest tys path gl _ hty hx'
        refine ⟨?_, ?_⟩
        · rw [ArgValuesAgree]
          refine ⟨fun w hw => ?_, ha⟩
          rw [hv, Option.some.injEq] at hw
          subst hw
          exact hx1
        · simpa only [argObs, hv] using hm
    | none =>
      simp only [Exprs.evaluated_cons, hv] at hty
      obtain ⟨l, tys', hh, ge, gs, rfl, rfl, -, hrest⟩ := Check.checkTypesAt_cons hty
      simp only [argMeaningsExact, hv] at hx
      cases hx with
      | cons hx1 hx' =>
        obtain ⟨ha, hm⟩ := argMeaningsExact_agree rest tys' _ gs _ hrest hx'
        refine ⟨?_, ?_⟩
        · rw [ArgValuesAgree]
          exact ⟨fun w hw => (by rw [hv] at hw; cases hw), ha⟩
        simp only [argObs, hv, List.map_cons]
        exact .cons hx1 hm

end


/-- 依存列の深さ `k` の値の実引数（局所の変数か定数）の検査が数学の読みで通れば、値の項の解釈は案内の型の意味を満たす
（`CheckArguments.arg_value0_math` の深さを一般にした形）。検査の文脈 `Γ` は環境 `η` で、辞書を読む文脈 `Γ0` は環境 `η0` で
意味を満たし、`η` は `η0` を `k` だけずらした環境である。 -/
theorem CheckArguments.arg_valueK_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : CheckFormation.Input} {D : Declarations} {B : Builtins} {sat : SatDec}
    {C : TypeCtx} {Γ0 Γ : Ctx} {k : Nat} {Φ : List Pred} {limit : Nat} {η0 η : ObservationEnvModel}
    (hr : q.reading = .math) (hctx0 : CheckFormation.CtxSupport q.atoms Γ0)
    (hctx : CheckFormation.CtxSupport q.atoms Γ) (hη0 : ObservationEnvModel.MathCtxSubst cons ι ts η0 Γ0)
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts η Γ) (hsh : ∀ i, η (shiftIndex k 0 i) = η0 i)
    (hΦ : ∀ x ∈ Φ, x.interpret ι η = true) :
    (g : CheckArguments.ArgGuide) → (path : List Nat) → (v : Val) → (b : Ty) →
    ((∃ j, v = .var j) ∨ (∃ c, v = .const c)) → b.Support (· ∈ q.atoms) → g.Support q.atoms →
    CheckArguments.arg q D B sat C Γ0 k Γ Φ limit path v b g = true →
    ∀ u, v.toTerm? = some u → MathMeaning cons ι η (b.subst ts []) (u.interpret ι η)
  | .var, path, v, b, hv, hb, _, h, u, hu => by
    rcases hv with ⟨j, rfl⟩ | ⟨c, rfl⟩
    · simp only [Val.toTerm?, Option.some.injEq] at hu
      subst hu
      simp only [CheckArguments.arg] at h
      split at h
      · rename_i b' hb'
        simp only [Bool.and_eq_true] at h
        have heq := (CheckCompare.rawTyEq_spec (hctx j b' hb') hb).mp h.1
        subst heq
        simpa [Term.interpret] using hη.2 j b' hb'
      · cases h
    · simp [CheckArguments.arg] at h
  | .dictionary d b0 g0, path, v, b, hv, hb, hg, h, u, hu => by
    simp only [CheckArguments.arg, Bool.and_eq_true] at h
    obtain ⟨h1, h2, h3⟩ := h
    simp only [CheckArguments.ArgGuide.Support] at hg
    have hb0 := (CheckCompare.rawTyEq_spec ((Ty.support_shiftV_iff _ b0 k 0).mpr hg.2.1) hb).mp h2
    subst hb0
    have hmv : ∀ j', Γ0[j']? = some (some b0) →
        MathMeaning cons ι η ((b0.shiftV k 0).subst ts []) (η (j' + k)) := by
      intro j' hj
      have hs : η (j' + k) = η0 j' := by simpa [shiftIndex] using hsh j'
      rw [hs, Ty.subst_shiftV_closed hη0.1 b0 k]
      exact (hη0.2 _ b0 hj).shiftV hsh
    rcases hv with ⟨j, rfl⟩ | ⟨c, rfl⟩
    · simp only [Val.toTerm?, Option.some.injEq] at hu
      subst hu
      cases d with
      | «local» j' =>
        simp [DictEv.toVal, Val.rename, CheckArguments.valueEq] at h1
        subst h1
        cases g0 <;> simp only [CheckArguments.dict] at h3 <;> try cases h3
        split at h3
        · rename_i cl t' hj
          have heq := (CheckCompare.rawTyEq_spec (hctx0 _ _ hj) hg.2.1).mp h3
          subst heq
          simpa [Term.interpret] using hmv _ hj
        · cases h3
      | clause s i depth =>
        simp [DictEv.toVal, Val.rename, CheckArguments.valueEq] at h1
        subst h1
        cases g0 <;> simp only [CheckArguments.dict] at h3 <;> try cases h3
        split at h3
        · rename_i cl t' hj
          have heq := (CheckCompare.rawTyEq_spec (hctx0 _ _ hj) hg.2.1).mp h3
          subst heq
          simpa [Term.interpret] using hmv _ hj
        · cases h3
      | impl => simp [DictEv.toVal, Val.rename, CheckArguments.valueEq] at h1
      | super => simp [DictEv.toVal, Val.rename, CheckArguments.valueEq] at h1
    · cases d <;> simp [DictEv.toVal, Val.rename, CheckArguments.valueEq] at h1
  | .const, path, v, b, hv, hb, _, h, u, hu => by
    rcases hv with ⟨j, rfl⟩ | ⟨c, rfl⟩
    · simp [CheckArguments.arg] at h
    · simp only [CheckArguments.arg, Bool.and_eq_true] at h
      cases c <;> simp only [Val.toTerm?, Option.some.injEq, reduceCtorEq] at hu <;> subst hu <;>
        (have heq := (CheckCompare.rawTyEq_spec (by simp [Const.type, Ty.Support]) hb).mp h.1
         subst heq
         simp only [Const.type, Ty.subst_base, Term.interpret]
         exact MathMeaning.base_value (by rfl) (by simp [Observation.sort]) (by simp [Observation.sort]))
  | .refine base pred s proof g, path, v, b, hv, hb, hg, h, u, hu => by
    simp only [CheckArguments.arg, hu, Bool.and_eq_true] at h
    obtain ⟨heq, hin, -, -, -, hpf, -⟩ := h
    have hbase : (Ty.refined base pred).Support (· ∈ q.atoms) := hg.1
    have heq := (CheckCompare.rawTyEq_spec hbase hb).mp heq
    subst heq
    have ih := CheckArguments.arg_valueK_math hr hctx0 hctx hη0 hη hsh hΦ g (path ++ [0]) v base hv hg.1 hg.2 hin u hu
    rw [hr] at hpf
    have hgoal := LogicCertificate.checkAt_math_holds_subst hpf hη hΦ
    rw [Pred.interpret_open] at hgoal
    exact MathMeaning.subst_refined_iff.mpr ⟨ih, (Pred.interpret_conjuncts _ _).mp hgoal⟩
  | .con, _, v, _, hv, _, _, h, _, _ => by
    rcases hv with ⟨j, rfl⟩ | ⟨c, rfl⟩ <;> simp [CheckArguments.arg] at h
  | .list _, _, v, _, hv, _, _, h, _, _ => by
    rcases hv with ⟨j, rfl⟩ | ⟨c, rfl⟩ <;> simp [CheckArguments.arg] at h
  | .conFields _ _, _, v, _, hv, _, _, h, _, _ => by
    rcases hv with ⟨j, rfl⟩ | ⟨c, rfl⟩ <;> simp [CheckArguments.arg] at h


/-- 値の引数が全て局所の変数か定数なら、引数の値の列（値の引数をずらし、評価する引数を束縛の変数で指す列）の各値も、局所の
変数か定数である。 -/
theorem argValues_varOrConst (k : Nat) : (args : Exprs) →
    (∀ e ∈ args.reflectList, ∀ v, e.argValueOf? = some v → (∃ j, v = .var j) ∨ (∃ c, v = .const c)) →
    ∀ v ∈ argValues k args.argPlan, (∃ j, v = .var j) ∨ (∃ c, v = .const c)
  | .nil, _, v, hv => by simp [Exprs.argPlan, argValues] at hv
  | .cons e rest, h, v, hv => by
    have ih := argValues_varOrConst k rest (fun e' he' => h e' (by simp [Exprs.reflectList, he']))
    cases he : e.argValueOf? with
    | some w =>
      simp only [Exprs.argPlan, he, argValues, List.mem_cons] at hv
      rcases hv with rfl | hv
      · rcases h e (by simp [Exprs.reflectList]) w he with ⟨j, rfl⟩ | ⟨c, rfl⟩
        · exact .inl ⟨j + k, by simp [Val.rename]⟩
        · exact .inr ⟨c, by simp [Val.rename]⟩
      · exact ih v hv
    | none =>
      simp only [Exprs.argPlan, he, argValues, List.mem_cons] at hv
      rcases hv with rfl | hv
      · exact .inl ⟨_, rfl⟩
      · exact ih v hv

/-- 直接の呼出しの値の実引数の意味: 値の引数が全て局所の変数か定数で、評価する引数の観測の列が案内の型の列の意味を満たせば、
宣言の順に並べた引数の値の各値の検査（仮引数を足した文脈、深さは評価する引数の数）から、値の項の解釈は検査の型の意味を
満たす。 -/
theorem Check.callDirect_valueArgs_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {ηΓ : ObservationEnvModel} {tys : List Ty}
    {os : List (Option Observation)} {positions : List Nat} {args : Exprs}
    (hr : q.reading = .math) (hctx : CheckFormation.CtxSupport q.formation.atoms Γ)
    (htys : ∀ a ∈ tys, a.Support (· ∈ q.formation.atoms))
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hos : MathMeanings cons ι ηΓ (tys.map (·.subst ts [])) os)
    (hvc : ∀ e ∈ args.reflectList, ∀ v, e.argValueOf? = some v → (∃ j, v = .var j) ∨ (∃ c, v = .const c)) :
    ∀ v ∈ recordFields positions.length positions (argValues tys.length args.argPlan) (.const .unit),
      ∀ path b g, b.Support (· ∈ q.formation.atoms) → g.Support q.formation.atoms →
      CheckArguments.arg q.formation q.D q.B q.satDec C Γ os.length (bindParams Γ tys) (liftMany tys.length Φ)
        q.proofSteps path v b g = true →
      MathMeaning cons ι (ηΓ.bindArgs os) (b.subst ts []) ((v.toTerm?).bind (Term.interpret ι (ηΓ.bindArgs os))) := by
  intro v hv path b g hb hg h
  have hl : os.length = tys.length := by simpa using hos.length_eq
  have hvc' : (∃ j, v = .var j) ∨ (∃ c, v = .const c) := by
    rcases mem_recordFields_values hv with hv | rfl
    · exact argValues_varOrConst _ args hvc v hv
    · exact .inr ⟨_, rfl⟩
  have hΦ' : ∀ x ∈ liftMany tys.length Φ, x.interpret ι (ηΓ.bindArgs os) = true := by
    rw [← hl]; exact liftMany_interpret_bindArgs hΦ os
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp
    (recordFields_argValues_toTerm_isSome tys.length positions.length positions args v hv)
  rw [hu, Option.bind_some]
  exact CheckArguments.arg_valueK_math hr hctx (hctx.bindParams htys) hη
    (ObservationEnvModel.MathCtxSubst.bindParams hη hos)
    (ObservationEnvModel.bindArgs_shift ηΓ os) hΦ' g path v b hvc' hb hg h u hu

end Benitoite.Release.Refinement.Surface
