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
  `Check.checkExprAt_callDirect_plain_effs` は、効果の仮引数を持つ関数の形（効果の引数の数は効果の仮引数の数）。
  `Check.checkExprAt_callDirect_effs` は、範囲の仮引数も持つ関数の形（依存列は範囲の実引数で具体化した形）。
- `Check.checkExprAt_callDirect_typeArgs`・`Check.checkExprAt_callDirectValues_typeArgs`: 名前付き関数の直接の呼出しの検査の
  成功から、型引数の数と kind の検査を得る。`CheckFormation.argsKinded_noTapp` は、全て値の kind の文脈で kind の検査に通る
  型引数が型変数の適用を持たないことを示す。
- `Check.reflectCallDirect_math`: 写しの引数の解釈の列が、署名を閉じた証人の列で呼ばれる側の前提を満たし、結果の篩の行から
  適用の値が呼ぶ側の検査の型の意味を満たす。
- `reflectCall_symArgs_eq`・`reflectCall_res_sort`・`reflectCall_app_interpret`: 写しの記号の適用の解釈を、写しの引数の解釈の
  列での適用の値に戻す（引数と結果の値を署名の位置の sort へそろえても変わらない）。
- `Check.reflectCallDirect_value_math`: 写しの値の解釈は、呼ぶ側の検査の型の意味を満たす。
- `Exprs.reflectCasesList?_argMeaningsExact`・`argMeaningsExact_agree`: 引数の列の写しの場合から、値の引数の位置の値の一致
  （`ArgValuesAgree`）と、評価する引数の観測の意味（`MathMeanings`）を導く。
- `CheckArguments.arg_valueK_math`: 局所の変数か定数の値の検査から、値の項の解釈が検査の型の意味を満たす。
  `Check.callDirect_valueArgs_math`: 宣言の順に並べた引数の値の検査から、値の項の解釈が検査の型の意味を満たす（値の形は
  問わない。`CheckArguments.arg_termForm_math`）。
- `Check.reflectCallDirect_callsAll`: 呼ばれる側の前提（`LogicDefs.CallArgsPre`）が呼出しの条件 `Q` を導くなら、写しの適用の
  項は `Q` を満たす。本体の意味（`Program.reflectDefsWith_bodyMeaning_of_cases`）の `Q` は呼ばれる側の前提そのものである。
- `reflectCombine_meaning_of_guarded`・`Check.reflectCallDirect_cases_meaning`: 呼出しの写しの場合の列の意味。呼ばれる側の
  結果の篩の行は、場合の列が満たす呼出しの条件 `Qr` から受ける（`reflectCombineProd_term_callsAll` で、guard が真の組の
  値の項の条件を取り出す）。
- `Check.reflectCallDirect_math_vals` など `_vals` の付く四つの補題: 上の補題の、依存列の検査に当てる値の列を一般にした形。
  値の列の解釈が並べ替えた写しの値の解釈に等しいことと、値の数が位置の数であることを前提に置く。パイプの形の呼出しの腕も
  この形を使う。`_vals_effs` の付く補題は、依存列を効果の引数でも具体化した形である。`_vals_rng` などの付く補題は、
  依存列の仮引数の型の列と結果の型を、宣言の型を範囲の実引数で写したものとして別に取る形である。
- `CheckArguments.arg_termForm_math`・`CheckArguments.elems_termForm_math`・`CheckArguments.fields_termForm_math`:
  値の項を持つ値の形（`Val.TermForm`。局所の変数・定数・構成子の値・リストの値）の値の検査が通れば、値の項の解釈は検査の
  型の意味を満たす。呼出しの引数の位置の値はこの形である（`Expr.argValueOf_termForm`）。
- `Expr.MathMeaningAtIn.callReflect`: 直接の呼出しの規則（評価する引数のある形と、全て値の形）で `@reflect` の関数を呼ぶ
  式の腕。
- `Expr.MathMeaningAtIn.callReflect_ofAgree`: 同じ腕の、宣言の対応・呼出しの依存列の整形式・宣言の結果の型の述語から出せる
  前提（写しの署名と宣言の型の一致、結果の型の最上位と型変数の範囲、表の行の結果の型の述語）を除いた形。
-/
namespace Benitoite.Release.Refinement

mutual
  /-- 値の項を持つ値の形: 局所の変数、項を持つ定数、欄と要素が全てこの形の構成子の値とリストの値。呼出しの引数の位置と欄の
  位置の値（`Surface.Expr.argValueOf?`・`Surface.Expr.fieldValueOf?`）はこの形である。 -/
  def Val.TermForm : Val → Prop
    | .var _ => True
    | .const c => ((Val.const c).toTerm?).isSome = true
    | .con _ _ vs => Val.TermFormList vs
    | .list vs => Val.TermFormList vs
    | _ => False
  def Val.TermFormList : List Val → Prop
    | [] => True
    | v :: vs => v.TermForm ∧ Val.TermFormList vs
end

theorem Val.termFormList_iff : (vs : List Val) → Val.TermFormList vs ↔ ∀ v ∈ vs, v.TermForm
  | [] => by simp [Val.TermFormList]
  | v :: vs => by simp [Val.TermFormList, Val.termFormList_iff vs]

mutual
  /-- 値の項を持つ値の形は、変数の付け替えで保たれる。 -/
  theorem Val.TermForm.rename (ξ : Nat → Nat) : (v : Val) → v.TermForm → (v.rename ξ).TermForm
    | .var _, _ => by simp [Val.rename, Val.TermForm]
    | .const c, h => by simpa [Val.rename, Val.TermForm] using h
    | .con c ts vs, h => by
      simp only [Val.rename, Val.TermForm] at h ⊢
      exact Val.TermFormList.rename ξ vs h
    | .list vs, h => by
      simp only [Val.rename, Val.TermForm] at h ⊢
      exact Val.TermFormList.rename ξ vs h
    | .fnRef .., h | .prim .., h | .lam .., h | .dependentLam .., h | .closure .., h | .op .., h | .raise .., h
    | .loc _, h | .mapV .., h | .setV _, h | .bytesV _, h | .dict .., h | .super .., h | .externalRef .., h
    | .externalHandle .., h | .pathBases _, h | .scopePattern _, h | .checkedAt .., h | .atError _, h
    | .checked _, h | .checkedRequest .., h => by simp [Val.TermForm] at h
  theorem Val.TermFormList.rename (ξ : Nat → Nat) : (vs : List Val) → Val.TermFormList vs →
      Val.TermFormList (Val.renameList ξ vs)
    | [], _ => by simp [Val.renameList, Val.TermFormList]
    | v :: vs, h => by
      simp only [Val.renameList, Val.TermFormList] at h ⊢
      exact ⟨Val.TermForm.rename ξ v h.1, Val.TermFormList.rename ξ vs h.2⟩
end

end Benitoite.Release.Refinement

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


/-- `CheckArguments.head_funName_plain` の効果の仮引数を持つ版: 効果の引数の数は効果の仮引数の数で、依存列は効果の引数でも
具体化する。 -/
theorem CheckArguments.head_funName_plain_effs {q : CheckFormation.Input} {D : Declarations} {B : Builtins}
    {sat : SatDec} {admits : AdmitsDec} {admitsR : RangeAdmitsDec} {caller : List Bool} {C : TypeCtx} {Γ : Ctx}
    {path : List Nat} {f : FunName} {ts : List Ty} {es : List Eff} {xs : List RangeIx} {g : HeadGuide} {t : Tel}
    {ds : List DictEv} {fd : FunDecl} (hf : D.funs f = some fd) (hnr : fd.rangeParams = [])
    (h : CheckArguments.head q D B sat admits admitsR caller C Γ path (.funName f ts es xs) g = some (t, ds)) :
    ds = [] ∧ es.length = fd.neffs ∧ fd.dictParams = [] ∧
      t = CheckFormation.instTel q (CheckArguments.functionRangeTel q [] fd.tel) ts es := by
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
      have hes0 : es.length = fd.neffs := by
        simp only [CheckAdmissible.instantiationCheck, Bool.and_eq_true, decide_eq_true_eq] at hinst
        exact hinst.1.1.1.1.2
      subst hrs0
      exact ⟨rfl, hes0, hdict, rfl⟩
    · cases h2

/-- 名前付き関数の頭（辞書を持たない形）: 前置する辞書は無く、辞書の仮引数も無く、依存列は宣言の依存列（範囲の実引数を
当てた形）を型引数で具体化したものである。範囲の仮引数が無ければ範囲の実引数も無く、行の仮引数が無ければ行の実引数も無い。 -/
theorem CheckArguments.head_funName_plain {q : CheckFormation.Input} {D : Declarations} {B : Builtins}
    {sat : SatDec} {admits : AdmitsDec} {admitsR : RangeAdmitsDec} {caller : List Bool} {C : TypeCtx} {Γ : Ctx}
    {path : List Nat} {f : FunName} {ts : List Ty} {es : List Eff} {xs : List RangeIx} {g : HeadGuide} {t : Tel}
    {ds : List DictEv} {fd : FunDecl} (hf : D.funs f = some fd) (hnr : fd.rangeParams = []) (hne : fd.neffs = 0)
    (h : CheckArguments.head q D B sat admits admitsR caller C Γ path (.funName f ts es xs) g = some (t, ds)) :
    ds = [] ∧ es = [] ∧ fd.dictParams = [] ∧
      t = CheckFormation.instTel q (CheckArguments.functionRangeTel q [] fd.tel) ts [] := by
  obtain ⟨h1, h2, h3, h4⟩ := CheckArguments.head_funName_plain_effs hf hnr h
  obtain rfl : es = [] := List.eq_nil_of_length_eq_zero (by rw [h2, hne])
  exact ⟨h1, rfl, h3, h4⟩

/-- 名前付き関数の頭（辞書を持たない形）の、範囲の仮引数を持ってよい版: 前置する辞書は無く、辞書の仮引数も無く、範囲の
実引数は閉じた範囲の列で宣言の範囲の仮引数に合い（`rangesFit`）、依存列は宣言の依存列をその列で具体化した形を型引数と
効果の引数で具体化したものである。効果の引数の数は効果の仮引数の数である。 -/
theorem CheckArguments.head_funName_effs {q : CheckFormation.Input} {D : Declarations} {B : Builtins}
    {sat : SatDec} {admits : AdmitsDec} {admitsR : RangeAdmitsDec} {caller : List Bool} {C : TypeCtx} {Γ : Ctx}
    {path : List Nat} {f : FunName} {ts : List Ty} {es : List Eff} {xs : List RangeIx} {g : HeadGuide} {t : Tel}
    {ds : List DictEv} {fd : FunDecl} (hf : D.funs f = some fd)
    (h : CheckArguments.head q D B sat admits admitsR caller C Γ path (.funName f ts es xs) g = some (t, ds)) :
    ds = [] ∧ es.length = fd.neffs ∧ fd.dictParams = [] ∧ ∃ rs, closedRanges xs = some rs ∧
      CheckArguments.rangesFit rs fd.rangeParams = true ∧
      t = CheckFormation.instTel q (CheckArguments.functionRangeTel q rs fd.tel) ts es := by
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
      have hes0 : es.length = fd.neffs := by
        simp only [CheckAdmissible.instantiationCheck, Bool.and_eq_true, decide_eq_true_eq] at hinst
        exact hinst.1.1.1.1.2
      exact ⟨rfl, hes0, hdict, rs, rfl, hfit, rfl⟩
    · cases h2

/-- 型引数の制約の検査（`CheckArguments.satAll`）が通れば、型引数の列と型パラメータの列の長さは等しい。 -/
theorem CheckArguments.satAll_length {s : List Atom} {sat : SatDec} {C : TypeCtx} {as : List Ty}
    {ps : List Benitoite.Release.TParam} (h : CheckArguments.satAll s sat C as ps = true) : as.length = ps.length := by
  induction as generalizing ps with
  | nil =>
    cases ps with
    | nil => rfl
    | cons _ _ => simp [CheckArguments.satAll] at h
  | cons a as ih =>
    cases ps with
    | nil => simp [CheckArguments.satAll] at h
    | cons p ps =>
      simp only [CheckArguments.satAll, Bool.and_eq_true] at h
      simp [ih h.2]

mutual
  /-- 全て値の kind の文脈で kind の検査に通る型は、型変数の適用を持たない。 -/
  theorem CheckFormation.kindTy_noTapp {q : CheckFormation.Input} {P : Refinement.Program} {n : Nat} {a : Ty}
      {k : TyKind} (h : CheckFormation.kindTy q P (List.replicate n .value) a k = true) : a.NoTapp := by
    cases k with
    | constructor m =>
      cases a <;> simp only [CheckFormation.kindTy, Bool.false_eq_true] at h <;> trivial
    | value =>
      cases a <;> simp only [CheckFormation.kindTy, Bool.and_eq_true] at h <;> simp only [Ty.NoTapp]
      all_goals first | trivial | exact CheckFormation.kindTy_noTapp h | exact CheckFormation.kindTys_noTapp h | exact CheckFormation.kindTel_noTapp h | skip
      case data _ _ => exact CheckFormation.kindTys_noTapp h.2
      case fn _ _ _ _ =>
        exact ⟨CheckFormation.kindTys_noTapp h.2.1, CheckFormation.kindTy_noTapp h.2.2.1,
          CheckFormation.kindEff_noTapp h.2.2.2⟩
      case cont _ _ _ =>
        exact ⟨CheckFormation.kindTy_noTapp h.1, CheckFormation.kindTy_noTapp h.2.1, CheckFormation.kindEff_noTapp h.2.2⟩
      case map _ _ => exact ⟨CheckFormation.kindTy_noTapp h.1, CheckFormation.kindTy_noTapp h.2⟩
      case dict _ _ =>
        split at h
        · exact CheckFormation.kindTy_noTapp h
        · cases h
      case refined _ _ => exact CheckFormation.kindTy_noTapp h.1
      case tapp _ _ =>
        simp only [decide_eq_true_eq, List.getElem?_replicate] at h
        split at h <;> simp_all
  theorem CheckFormation.kindTys_noTapp {q : CheckFormation.Input} {P : Refinement.Program} {n : Nat}
      {as : List Ty} (h : CheckFormation.kindTys q P (List.replicate n .value) as = true) : noTappTys as := by
    cases as with
    | nil => trivial
    | cons a as =>
      simp only [CheckFormation.kindTys, Bool.and_eq_true] at h
      exact ⟨CheckFormation.kindTy_noTapp h.1, CheckFormation.kindTys_noTapp h.2⟩
  theorem CheckFormation.kindEff_noTapp {q : CheckFormation.Input} {P : Refinement.Program} {n : Nat} {e : Eff}
      (h : CheckFormation.kindEff q P (List.replicate n .value) e = true) : noTappEff e := by
    cases e with
    | mk _ fs =>
      simp only [CheckFormation.kindEff] at h
      exact CheckFormation.kindTys_noTapp h
  theorem CheckFormation.kindTel_noTapp {q : CheckFormation.Input} {P : Refinement.Program} {n : Nat} {t : Tel}
      (h : CheckFormation.kindTel q P (List.replicate n .value) t = true) : noTappTel t := by
    cases t with
    | done r e =>
      simp only [CheckFormation.kindTel, Bool.and_eq_true] at h
      exact ⟨CheckFormation.kindTy_noTapp h.1, CheckFormation.kindEff_noTapp h.2⟩
    | param _ a t =>
      simp only [CheckFormation.kindTel, Bool.and_eq_true] at h
      exact ⟨CheckFormation.kindTy_noTapp h.1, CheckFormation.kindTel_noTapp h.2⟩
end

/-- 全て値の kind の呼ぶ側の型文脈で、型引数の kind の検査（`CheckFormation.argsKinded`）に通る型引数は、型変数の適用を
持たない。 -/
theorem CheckFormation.argsKinded_noTapp {q : CheckFormation.Input} {P : Refinement.Program} {C : TypeCtx}
    (hC : ∀ p ∈ C, p.kind = .value) : (as : List Ty) → (ks : List TyKind) →
      CheckFormation.argsKinded q P C as ks = true → ∀ a ∈ as, a.NoTapp
  | [], [], _ => by simp
  | a :: as, k :: ks, h => by
    simp only [CheckFormation.argsKinded, Bool.and_eq_true] at h
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · rw [TypeCtx.kinds_eq_replicate_of_values hC] at h
      exact CheckFormation.kindTy_noTapp h.1
    · exact CheckFormation.argsKinded_noTapp hC as ks h.2.2 b hb
  | [], _ :: _, h | _ :: _, [], h => by simp [CheckFormation.argsKinded] at h

/-- 名前付き関数の頭（辞書を持たない形）の検査の成功: 書いた型引数の数は宣言の型パラメータの数で、型引数は宣言の型
パラメータの kind の検査に通る。 -/
theorem CheckArguments.head_funName_typeArgs {q : CheckFormation.Input} {D : Declarations} {B : Builtins}
    {sat : SatDec} {admits : AdmitsDec} {admitsR : RangeAdmitsDec} {caller : List Bool} {C : TypeCtx} {Γ : Ctx}
    {path : List Nat} {f : FunName} {ts : List Ty} {es : List Eff} {xs : List RangeIx} {g : HeadGuide} {t : Tel}
    {ds : List DictEv} {fd : FunDecl} (hf : D.funs f = some fd)
    (h : CheckArguments.head q D B sat admits admitsR caller C Γ path (.funName f ts es xs) g = some (t, ds)) :
    ts.length = fd.tparams.length ∧ CheckFormation.argsKinded q D.core C ts (TypeCtx.kinds fd.tparams) = true := by
  cases g <;> simp only [CheckArguments.head, reduceCtorEq] at h
  cases hrs : closedRanges xs with
  | none => simp [hrs] at h
  | some rs =>
    simp only [hrs, hf, Option.bind_eq_bind, Option.bind_some] at h
    have h2 : (if (_ : Bool) = true then some ((_ : Tel), ([] : List DictEv)) else none) = some (t, ds) := h
    split at h2
    · next hok =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨-, -, -, hsat, -, hsig⟩ := hok
      refine ⟨by simpa [TypeCtx.constraints] using CheckArguments.satAll_length hsat, ?_⟩
      simp only [CheckFormation.signatureInstance, Bool.and_eq_true] at hsig
      exact hsig.1.2.2.1
    · cases h2

/-- 直接の呼出しの規則（`E_CallDirect`）で名前付き関数を呼ぶ検査の成功から、型引数の数と kind の検査を得る。 -/
theorem Check.checkExprAt_callDirect_typeArgs {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {f : FunName} {ts' : List Ty}
    {es : List Eff} {xs : List RangeIx} {labels : List (Option String)} {positions : List Nat} {args : Exprs}
    {a : Ty} {ε : Eff} {hh : Check.Hints} {gs : List Check.Guide} {fd : FunDecl}
    (hfd : q.D.funs f = some fd)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.call (.funName f ts' es xs) labels positions args) a ε
      (.node .E_CallDirect hh gs) = true) :
    ts'.length = fd.tparams.length ∧
      CheckFormation.argsKinded q.formation q.D.core C ts' (TypeCtx.kinds fd.tparams) = true := by
  obtain ⟨_, _, _, _, hhd, _⟩ := Check.checkExprAt_callDirect_vals hc
  unfold Check.head at hhd
  exact CheckArguments.head_funName_typeArgs hfd hhd

/-- 全て値の引数の呼出しの規則（`E_CallDirectValues`）で名前付き関数を呼ぶ検査の成功から、型引数の数と kind の検査を
得る。 -/
theorem Check.checkExprAt_callDirectValues_typeArgs {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx}
    {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {f : FunName}
    {ts' : List Ty} {es : List Eff} {xs : List RangeIx} {labels : List (Option String)} {positions : List Nat}
    {args : Exprs} {a : Ty} {ε : Eff} {hh : Check.Hints} {gs : List Check.Guide} {fd : FunDecl}
    (hfd : q.D.funs f = some fd)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.call (.funName f ts' es xs) labels positions args) a ε
      (.node .E_CallDirectValues hh gs) = true) :
    ts'.length = fd.tparams.length ∧
      CheckFormation.argsKinded q.formation q.D.core C ts' (TypeCtx.kinds fd.tparams) = true := by
  obtain ⟨_, _, _, _, hhd, _⟩ := Check.checkExprAt_callDirectValues_vals hc
  unfold Check.head at hhd
  exact CheckArguments.head_funName_typeArgs hfd hhd

/-- `Check.checkExprAt_callDirect_plain` の効果の仮引数を持つ版。 -/
theorem Check.checkExprAt_callDirect_plain_effs {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {f : FunName} {ts' : List Ty}
    {es : List Eff} {xs : List RangeIx} {labels : List (Option String)} {positions : List Nat} {args : Exprs}
    {a : Ty} {ε : Eff} {hh : Check.Hints} {gs : List Check.Guide} {fd : FunDecl}
    (hfd : q.D.funs f = some fd) (hnr : fd.rangeParams = [])
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.call (.funName f ts' es xs) labels positions args) a ε
      (.node .E_CallDirect hh gs) = true) :
    ∃ ga, gs = [ga] ∧ es.length = fd.neffs ∧ fd.dictParams = [] ∧ args.length = positions.length ∧
      Check.checkTypesAt q rows Δ C Γ Φ R (Check.child path 0) args.evaluated (hh.tys 0) ε ga = true ∧
      Check.valsTel q C Γ (hh.tys 0).length (bindParams Γ (hh.tys 0)) (liftMany (hh.tys 0).length Φ) path
        (recordFields positions.length positions (argValues (hh.tys 0).length args.argPlan) (.const .unit))
        (Tel.shiftV (hh.tys 0).length 0
          (CheckFormation.instTel q.formation (signatureTel fd.names fd.params fd.ret fd.eff) ts' es))
        (hh.ty 0) (hh.eff 0) hh 0 = true ∧
      Check.subtype q (bindParams Γ (hh.tys 0)) (liftMany (hh.tys 0).length Φ) hh 0 (hh.ty 0)
        (a.shiftV (hh.tys 0).length 0) = true := by
  obtain ⟨ga, t, ds, rfl, hhd, hlen, hty, hv, hsub⟩ := Check.checkExprAt_callDirect_vals hc
  unfold Check.head at hhd
  obtain ⟨rfl, hel, hdict, rfl⟩ := CheckArguments.head_funName_plain_effs hfd hnr hhd
  rw [CheckArguments.functionRangeTel, FunDecl.tel_of_dictParams_nil hdict] at hv
  simp only [List.map_nil, List.nil_append] at hv
  exact ⟨ga, rfl, hel, hdict, hlen, hty, hv, hsub⟩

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
  obtain ⟨ga, h1, h2, h3⟩ := Check.checkExprAt_callDirect_plain_effs hfd hnr hc
  obtain rfl : es = [] := List.eq_nil_of_length_eq_zero (by rw [h2, hne])
  exact ⟨ga, h1, rfl, h3⟩

/-- `Check.checkExprAt_callDirect_plain_effs` の範囲の仮引数を持ってよい版: 範囲の実引数は閉じた範囲の列 `rs` で宣言の範囲の
仮引数に合い、依存列は宣言の依存列を `rs` で具体化した形（`CheckArguments.functionRangeTel`）を型引数と効果の引数で
具体化したものである。 -/
theorem Check.checkExprAt_callDirect_effs {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {f : FunName} {ts' : List Ty}
    {es : List Eff} {xs : List RangeIx} {labels : List (Option String)} {positions : List Nat} {args : Exprs}
    {a : Ty} {ε : Eff} {hh : Check.Hints} {gs : List Check.Guide} {fd : FunDecl}
    (hfd : q.D.funs f = some fd)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.call (.funName f ts' es xs) labels positions args) a ε
      (.node .E_CallDirect hh gs) = true) :
    ∃ ga rs, gs = [ga] ∧ closedRanges xs = some rs ∧ CheckArguments.rangesFit rs fd.rangeParams = true ∧
      es.length = fd.neffs ∧ fd.dictParams = [] ∧ args.length = positions.length ∧
      Check.checkTypesAt q rows Δ C Γ Φ R (Check.child path 0) args.evaluated (hh.tys 0) ε ga = true ∧
      Check.valsTel q C Γ (hh.tys 0).length (bindParams Γ (hh.tys 0)) (liftMany (hh.tys 0).length Φ) path
        (recordFields positions.length positions (argValues (hh.tys 0).length args.argPlan) (.const .unit))
        (Tel.shiftV (hh.tys 0).length 0
          (CheckFormation.instTel q.formation
            (CheckArguments.functionRangeTel q.formation rs (signatureTel fd.names fd.params fd.ret fd.eff)) ts' es))
        (hh.ty 0) (hh.eff 0) hh 0 = true ∧
      Check.subtype q (bindParams Γ (hh.tys 0)) (liftMany (hh.tys 0).length Φ) hh 0 (hh.ty 0)
        (a.shiftV (hh.tys 0).length 0) = true := by
  obtain ⟨ga, t, ds, rfl, hhd, hlen, hty, hv, hsub⟩ := Check.checkExprAt_callDirect_vals hc
  unfold Check.head at hhd
  obtain ⟨rfl, hel, hdict, rs, hrs, hfit, rfl⟩ := CheckArguments.head_funName_effs hfd hhd
  rw [FunDecl.tel_of_dictParams_nil hdict] at hv
  simp only [List.map_nil, List.nil_append] at hv
  exact ⟨ga, rs, rfl, hrs, hfit, hel, hdict, hlen, hty, hv, hsub⟩

/-- 書いた順の引数を仮引数の順に並べ替えられるなら、仮引数の数は位置の列の長さである。 -/
theorem reflectArgsInOrder_length_eq {α : Type} {n : Nat} {positions : List Nat} {xs o : List α}
    (h : reflectArgsInOrder n positions xs = some o) : n = positions.length := by
  unfold reflectArgsInOrder at h
  split at h
  · rename_i hc'
    simp only [Bool.and_eq_true, beq_iff_eq] at hc'
    exact hc'.1.symm
  · cases h

/-- 書いた順の引数を仮引数の順に並べ替えられるなら、実引数の数は仮引数の数である。 -/
theorem reflectArgsInOrder_args_length {α : Type} {n : Nat} {positions : List Nat} {xs o : List α}
    (h : reflectArgsInOrder n positions xs = some o) : xs.length = n := by
  unfold reflectArgsInOrder at h
  split at h
  · rename_i hc'
    simp only [Bool.and_eq_true, beq_iff_eq] at hc'
    exact hc'.2
  · cases h

/-- `Check.reflectCallDirect_math_vals_effs` の範囲の引数の版: 依存列の仮引数の型の列 `ps₀` と結果の型 `r₀` を、宣言の型の列と結果の型を写像 `g₀` で写した
ものとして別に取る。`g₀` は型引数を代入した型の数学の意味と読む位置の条件を保ち、宣言の仮引数の型は整形式である。 -/
theorem Check.reflectCallDirect_math_vals_rng {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {path : List Nat} {f : FunName} {ts' : List Ty} {es : List Eff}
    {vals : List Val} {a : Ty} {hh : Check.Hints} {tys : List Ty} {fd : FunDecl} {ps₀ : List Ty} {r₀ : Ty} {e₀ : Eff} {g₀ : Ty → Ty} {nr₀ nt₀ : Nat} {nv' : Nat}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : ConsFieldsNoTVar cons)
    (hread : ConsFieldsReadable cons) (hpar : ∀ τs os, ι.apply (.param 0) τs os = none)
    (hhs : hh.Support q.formation.atoms) (ha : a.Support (· ∈ q.formation.atoms))
    (hv : Check.valsTel q C Γ tys.length (bindParams Γ tys) (liftMany tys.length Φ) path
      vals
      (Tel.shiftV tys.length 0
        (CheckFormation.instTel q.formation (signatureTel fd.names ps₀ r₀ e₀) ts' es))
      (hh.ty 0) (hh.eff 0) hh 0 = true)
    (hsub : Check.subtype q (bindParams Γ tys) (liftMany tys.length Φ) hh 0 (hh.ty 0)
      (a.shiftV tys.length 0) = true)
    (hT : (signatureTel fd.names ps₀ r₀ e₀).Support (· ∈ q.formation.atoms))
    (has : Ty.SupportList (· ∈ q.formation.atoms) ts') (hasw : ∀ a ∈ ts', ((a.subst ts []).eraseRanges).WF 0 0 nv') (hesp : ∀ e ∈ es, e.Support (· ∈ q.formation.atoms))
    (hnl : ps₀.length ≤ fd.names.length) {nt : Nat}
    (hw : (Ty.dependentFn (signatureTel fd.names ps₀ r₀ e₀)).WF 0 nt 0) (hn : nt ≤ ts'.length)
    (hrw : (signatureTel fd.names ps₀ r₀ e₀).RowsIn (· < es.length))
    (hps : ∀ a ∈ fd.params, a.ReadPredsAt (fun _ _ => True))
    (hgP : ps₀ = fd.params.map g₀) (hgr : r₀ = g₀ fd.ret)
    (hgM : ∀ (η' : ObservationEnvModel) (W : List Ty) (b : Ty) (o : Option Observation),
      MathMeaning cons ι η' ((g₀ b).subst W []) o ↔ MathMeaning cons ι η' (b.subst W []) o)
    (hgR : ∀ b : Ty, b.ReadPredsAt (fun _ _ => True) → (g₀ b).ReadPredsAt (fun _ _ => True))
    (hgW : ∀ (i : Nat) (b : Ty), fd.params[i]? = some b → b.WF nr₀ nt₀ i)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) {η : ObservationEnvModel} {os : List (Option Observation)}
    (hos : MathMeanings cons ι ηΓ (tys.map (·.subst ts [])) (os))
    (hval : ∀ v ∈ vals,
      ∀ path b g, b.Support (· ∈ q.formation.atoms) → g.Support q.formation.atoms →
      CheckArguments.arg q.formation q.D q.B q.satDec C Γ (os).length (bindParams Γ tys)
        (liftMany tys.length Φ) q.proofSteps path v b g = true →
      MathMeaning cons ι (ηΓ.bindArgs (os)) (b.subst ts [])
        ((v.toTerm?).bind (Term.interpret ι (ηΓ.bindArgs (os)))))
    {ordered : List ReflectValue}
    (heq : vals.map (fun v => (v.toTerm?).bind (Term.interpret ι (ηΓ.bindArgs os))) =
      ordered.map (·.1.bind (Term.interpret ι η)))
    (hvs : ∀ v ∈ vals, (v.toTerm?).isSome = true) (hlv : fd.params.length = vals.length)
    {L : LogicDefs} (hwf : LogicDefs.reflectWellFormedOk L = true) {d : LogicDef} (hd : L.lookup f = some d)
    (hap : ι.apply = L.standardModel.apply) (hdp : d.params = fd.params.map Ty.eraseRanges)
    (hdr : d.argumentRefinements = ((List.range fd.params.length).zip fd.params).map (fun x : Nat × Ty =>
      Pred.ofConjuncts (x.2.refinementPredicates.map (predBind (argumentRefinementEnv fd.params.length x.1)))))
    (hl : (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)).length = d.tparams) :
    L.ArgsPre cons L.standardModel f
        ((((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)).map (Ty.closeSigs ι))
        (ordered.map (·.1.bind (Term.interpret ι η))) ∧
      (MathArgs cons ι (d.params.map (·.subst (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)) []))
          (ordered.map (·.1.bind (Term.interpret ι η))) ∧
        ∀ p ∈ d.argumentRefinements,
          p.interpret ι (ObservationEnvModel.ofArgs (ordered.map (·.1.bind (Term.interpret ι η)))) = true) ∧
      ((hf : fd.ret.ReadPredsAt (fun _ _ => True)) → (hrr : d.ret.ReadPredsAt (fun _ _ => True)) →
        ∀ {nr nt₂ : Nat}, d.ret.WF nr nt₂ fd.params.length →
        L.ResultHoldsAt cons L.standardModel f
          ((((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)).map (Ty.closeSigs ι))
          (ordered.map (·.1.bind (Term.interpret ι η))) →
        (∀ w, MathMeaning cons ι (ηΓ.bindArgs (ordered.map (·.1.bind (Term.interpret ι η))))
            (d.ret.subst (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)) []) w →
          MathMeaning cons ι (ηΓ.bindArgs (ordered.map (·.1.bind (Term.interpret ι η))))
            (fd.ret.subst (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)) []) w) →
        MathMeaning cons ι ηΓ (a.subst ts [])
          (ι.apply (.defined f) (Ty.typeArgSorts (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)))
            (ordered.map (·.1.bind (Term.interpret ι η))))) := by
  subst hgP hgr
  have hps₀ : ∀ b ∈ fd.params.map g₀, b.ReadPredsAt (fun _ _ => True) := by
    intro b hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
    exact hgR c (hps c hc)
  obtain ⟨hW, hWs, ho, -, -⟩ := reflectCallWitness_facts ι ηΓ hasw
  have hargs0 := Check.callTel_args_math_effs hr hD hread hpar hhs hT has hasw hesp hv hvs hη hΦ _ hos hval
    (by rw [List.length_map]; exact hlv) hnl hw hn hrw hps₀ hW
  have hargs := (MathArgs.map_subst_iff hgM fd.params _).mp hargs0
  have hrefs := MathArgs.argumentRefinements_interpret hargs hgW
  rw [← hdr] at hrefs
  have hpsd : ∀ a ∈ d.params, a.ReadPredsAt (fun _ _ => True) := by
    rw [hdp]
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact Ty.readPredsAt_eraseRanges_true (hps b hb)
  have hargsd := hargs
  rw [← MathArgs.eraseRanges_iff hread, ← hdp] at hargsd
  have hpre := LogicDefs.argsPre_closeSigs hcons hread hwf hd hap hl hWs ho hpsd hargsd hrefs
  rw [heq] at hpre hargsd hrefs
  refine ⟨hpre, ⟨hargsd, hrefs⟩, fun hf hrr nr nt₂ hretw hres hdecl => ?_⟩
  have h := Check.reflectCall_result_math_effs (T := signatureTel fd.names (fd.params.map g₀) (g₀ fd.ret) e₀)
    (os := os) hr hD hcons hread hpar ha hhs hT has hw hn hrw hasw hesp hv hsub hvs hη hΦ hos hwf hd
    hap (by rw [Tel.result_signatureTel]; exact hgR _ hf) (by rw [← hlv]; exact hretw) hl hW hWs hpsd hrr
    (by rw [heq]; exact hargsd) (by rw [heq]; exact hrefs) (by rw [heq]; exact hres)
    (by rw [heq, Tel.result_signatureTel]; intro w hw'; exact (hgM _ _ _ _).mpr (hdecl w hw'))
  rw [heq] at h
  exact h

/-- `Check.reflectCallDirect_math_vals` の効果の引数の版: 依存列を効果の引数の列 `es` でも具体化し、依存列の行は `es` の範囲にある。 -/
theorem Check.reflectCallDirect_math_vals_effs {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {path : List Nat} {f : FunName} {ts' : List Ty} {es : List Eff}
    {vals : List Val} {a : Ty} {hh : Check.Hints} {tys : List Ty} {fd : FunDecl} {nv' : Nat}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : ConsFieldsNoTVar cons)
    (hread : ConsFieldsReadable cons) (hpar : ∀ τs os, ι.apply (.param 0) τs os = none)
    (hhs : hh.Support q.formation.atoms) (ha : a.Support (· ∈ q.formation.atoms))
    (hv : Check.valsTel q C Γ tys.length (bindParams Γ tys) (liftMany tys.length Φ) path
      vals
      (Tel.shiftV tys.length 0
        (CheckFormation.instTel q.formation (signatureTel fd.names fd.params fd.ret fd.eff) ts' es))
      (hh.ty 0) (hh.eff 0) hh 0 = true)
    (hsub : Check.subtype q (bindParams Γ tys) (liftMany tys.length Φ) hh 0 (hh.ty 0)
      (a.shiftV tys.length 0) = true)
    (hT : (signatureTel fd.names fd.params fd.ret fd.eff).Support (· ∈ q.formation.atoms))
    (has : Ty.SupportList (· ∈ q.formation.atoms) ts') (hasw : ∀ a ∈ ts', ((a.subst ts []).eraseRanges).WF 0 0 nv') (hesp : ∀ e ∈ es, e.Support (· ∈ q.formation.atoms))
    (hnl : fd.params.length ≤ fd.names.length) {nt : Nat}
    (hw : (Ty.dependentFn (signatureTel fd.names fd.params fd.ret fd.eff)).WF 0 nt 0) (hn : nt ≤ ts'.length)
    (hrw : (signatureTel fd.names fd.params fd.ret fd.eff).RowsIn (· < es.length))
    (hps : ∀ a ∈ fd.params, a.ReadPredsAt (fun _ _ => True))
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) {η : ObservationEnvModel} {os : List (Option Observation)}
    (hos : MathMeanings cons ι ηΓ (tys.map (·.subst ts [])) (os))
    (hval : ∀ v ∈ vals,
      ∀ path b g, b.Support (· ∈ q.formation.atoms) → g.Support q.formation.atoms →
      CheckArguments.arg q.formation q.D q.B q.satDec C Γ (os).length (bindParams Γ tys)
        (liftMany tys.length Φ) q.proofSteps path v b g = true →
      MathMeaning cons ι (ηΓ.bindArgs (os)) (b.subst ts [])
        ((v.toTerm?).bind (Term.interpret ι (ηΓ.bindArgs (os)))))
    {ordered : List ReflectValue}
    (heq : vals.map (fun v => (v.toTerm?).bind (Term.interpret ι (ηΓ.bindArgs os))) =
      ordered.map (·.1.bind (Term.interpret ι η)))
    (hvs : ∀ v ∈ vals, (v.toTerm?).isSome = true) (hlv : fd.params.length = vals.length)
    {L : LogicDefs} (hwf : LogicDefs.reflectWellFormedOk L = true) {d : LogicDef} (hd : L.lookup f = some d)
    (hap : ι.apply = L.standardModel.apply) (hdp : d.params = fd.params.map Ty.eraseRanges)
    (hdr : d.argumentRefinements = ((List.range fd.params.length).zip fd.params).map (fun x : Nat × Ty =>
      Pred.ofConjuncts (x.2.refinementPredicates.map (predBind (argumentRefinementEnv fd.params.length x.1)))))
    (hl : (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)).length = d.tparams) :
    L.ArgsPre cons L.standardModel f
        ((((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)).map (Ty.closeSigs ι))
        (ordered.map (·.1.bind (Term.interpret ι η))) ∧
      (MathArgs cons ι (d.params.map (·.subst (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)) []))
          (ordered.map (·.1.bind (Term.interpret ι η))) ∧
        ∀ p ∈ d.argumentRefinements,
          p.interpret ι (ObservationEnvModel.ofArgs (ordered.map (·.1.bind (Term.interpret ι η)))) = true) ∧
      ((hf : fd.ret.ReadPredsAt (fun _ _ => True)) → (hrr : d.ret.ReadPredsAt (fun _ _ => True)) →
        ∀ {nr nt₂ : Nat}, d.ret.WF nr nt₂ fd.params.length →
        L.ResultHoldsAt cons L.standardModel f
          ((((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)).map (Ty.closeSigs ι))
          (ordered.map (·.1.bind (Term.interpret ι η))) →
        (∀ w, MathMeaning cons ι (ηΓ.bindArgs (ordered.map (·.1.bind (Term.interpret ι η))))
            (d.ret.subst (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)) []) w →
          MathMeaning cons ι (ηΓ.bindArgs (ordered.map (·.1.bind (Term.interpret ι η))))
            (fd.ret.subst (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)) []) w) →
        MathMeaning cons ι ηΓ (a.subst ts [])
          (ι.apply (.defined f) (Ty.typeArgSorts (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)))
            (ordered.map (·.1.bind (Term.interpret ι η))))) :=
  Check.reflectCallDirect_math_vals_rng hr hD hcons hread hpar hhs ha hv hsub hT has hasw hesp hnl hw hn hrw hps
    (List.map_id _).symm rfl (fun _ _ _ _ => Iff.rfl) (fun _ h => h) (Tel.signatureTel_param_wf hw hnl) hη hΦ hos hval
    heq hvs hlv hwf hd hap hdp hdr hl

/-- 直接の呼出しの規則で `@reflect` の関数を呼ぶ式の前提と結果の意味（値の列を一般にした形）: 依存列の検査の値の列 `vals` と、
仮引数の束縛の観測の列 `os` について、値の列の解釈が並べ替えた写しの値の解釈に等しく（`heq`）、値が項を持ち（`hvs`）、
値の数が仮引数の数なら（`hlv`）、`Check.reflectCallDirect_math` と同じ結論を得る。パイプの形の呼出しでも使う。 -/
theorem Check.reflectCallDirect_math_vals {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {path : List Nat} {f : FunName} {ts' : List Ty}
    {vals : List Val} {a : Ty} {hh : Check.Hints} {tys : List Ty} {fd : FunDecl} {nv' : Nat}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : ConsFieldsNoTVar cons)
    (hread : ConsFieldsReadable cons) (hpar : ∀ τs os, ι.apply (.param 0) τs os = none)
    (hhs : hh.Support q.formation.atoms) (ha : a.Support (· ∈ q.formation.atoms))
    (hv : Check.valsTel q C Γ tys.length (bindParams Γ tys) (liftMany tys.length Φ) path
      vals
      (Tel.shiftV tys.length 0
        (CheckFormation.instTel q.formation (signatureTel fd.names fd.params fd.ret fd.eff) ts' []))
      (hh.ty 0) (hh.eff 0) hh 0 = true)
    (hsub : Check.subtype q (bindParams Γ tys) (liftMany tys.length Φ) hh 0 (hh.ty 0)
      (a.shiftV tys.length 0) = true)
    (hT : (signatureTel fd.names fd.params fd.ret fd.eff).Support (· ∈ q.formation.atoms))
    (has : Ty.SupportList (· ∈ q.formation.atoms) ts') (hasw : ∀ a ∈ ts', ((a.subst ts []).eraseRanges).WF 0 0 nv')
    (hnl : fd.params.length ≤ fd.names.length) {nt : Nat}
    (hw : (Ty.dependentFn (signatureTel fd.names fd.params fd.ret fd.eff)).WF 0 nt 0) (hn : nt ≤ ts'.length)
    (hrw : (signatureTel fd.names fd.params fd.ret fd.eff).RowsIn (· < 0))
    (hps : ∀ a ∈ fd.params, a.ReadPredsAt (fun _ _ => True))
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) {η : ObservationEnvModel} {os : List (Option Observation)}
    (hos : MathMeanings cons ι ηΓ (tys.map (·.subst ts [])) (os))
    (hval : ∀ v ∈ vals,
      ∀ path b g, b.Support (· ∈ q.formation.atoms) → g.Support q.formation.atoms →
      CheckArguments.arg q.formation q.D q.B q.satDec C Γ (os).length (bindParams Γ tys)
        (liftMany tys.length Φ) q.proofSteps path v b g = true →
      MathMeaning cons ι (ηΓ.bindArgs (os)) (b.subst ts [])
        ((v.toTerm?).bind (Term.interpret ι (ηΓ.bindArgs (os)))))
    {ordered : List ReflectValue}
    (heq : vals.map (fun v => (v.toTerm?).bind (Term.interpret ι (ηΓ.bindArgs os))) =
      ordered.map (·.1.bind (Term.interpret ι η)))
    (hvs : ∀ v ∈ vals, (v.toTerm?).isSome = true) (hlv : fd.params.length = vals.length)
    {L : LogicDefs} (hwf : LogicDefs.reflectWellFormedOk L = true) {d : LogicDef} (hd : L.lookup f = some d)
    (hap : ι.apply = L.standardModel.apply) (hdp : d.params = fd.params.map Ty.eraseRanges)
    (hdr : d.argumentRefinements = ((List.range fd.params.length).zip fd.params).map (fun x : Nat × Ty =>
      Pred.ofConjuncts (x.2.refinementPredicates.map (predBind (argumentRefinementEnv fd.params.length x.1)))))
    (hl : (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)).length = d.tparams) :
    L.ArgsPre cons L.standardModel f
        ((((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)).map (Ty.closeSigs ι))
        (ordered.map (·.1.bind (Term.interpret ι η))) ∧
      (MathArgs cons ι (d.params.map (·.subst (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)) []))
          (ordered.map (·.1.bind (Term.interpret ι η))) ∧
        ∀ p ∈ d.argumentRefinements,
          p.interpret ι (ObservationEnvModel.ofArgs (ordered.map (·.1.bind (Term.interpret ι η)))) = true) ∧
      ((hf : fd.ret.ReadPredsAt (fun _ _ => True)) → (hrr : d.ret.ReadPredsAt (fun _ _ => True)) →
        ∀ {nr nt₂ : Nat}, d.ret.WF nr nt₂ fd.params.length →
        L.ResultHoldsAt cons L.standardModel f
          ((((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)).map (Ty.closeSigs ι))
          (ordered.map (·.1.bind (Term.interpret ι η))) →
        (∀ w, MathMeaning cons ι (ηΓ.bindArgs (ordered.map (·.1.bind (Term.interpret ι η))))
            (d.ret.subst (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)) []) w →
          MathMeaning cons ι (ηΓ.bindArgs (ordered.map (·.1.bind (Term.interpret ι η))))
            (fd.ret.subst (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)) []) w) →
        MathMeaning cons ι ηΓ (a.subst ts [])
          (ι.apply (.defined f) (Ty.typeArgSorts (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)))
            (ordered.map (·.1.bind (Term.interpret ι η))))) :=
  Check.reflectCallDirect_math_vals_effs hr hD hcons hread hpar hhs ha hv hsub hT has hasw (by simp) hnl hw hn hrw hps
    hη hΦ hos hval heq hvs hlv hwf hd hap hdp hdr hl

/-- 直接の呼出しの規則（`E_CallDirect`）で `@reflect` の関数を呼ぶ検査の成功から、呼ばれる側の前提と結果の型の意味を得る。
写しの引数（書いた順の写しの値の列 `xs` を仮引数の順に並べた列 `ordered`）の解釈の列は、依存列に当てる値の列の解釈の列で
ある（値の引数の位置では、写しの値の解釈が値の項の解釈であること `ArgValuesAgree` を前提に置く）。評価する引数の観測は、
評価する引数の位置の写しの値の解釈の列（`argObs`）である。

- 呼ばれる側の前提: 写しの引数の解釈の列は、署名を閉じた証人の列で `LogicDefs.ArgsPre` を満たす。
- 結果: 署名を閉じた証人の列で結果の篩の行が成り立ち、表の行の結果の型の意味が検査の依存列の結果の型の意味に移れば、
  写しの引数の解釈の列での適用の値は、呼ぶ側の検査の型の意味を満たす。 -/
theorem Check.reflectCallDirect_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {path : List Nat} {f : FunName} {ts' : List Ty}
    {positions : List Nat} {args : Exprs} {a : Ty} {hh : Check.Hints} {tys : List Ty} {fd : FunDecl} {nv' : Nat}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : ConsFieldsNoTVar cons)
    (hread : ConsFieldsReadable cons) (hpar : ∀ τs os, ι.apply (.param 0) τs os = none)
    (hhs : hh.Support q.formation.atoms) (ha : a.Support (· ∈ q.formation.atoms))
    (hv : Check.valsTel q C Γ tys.length (bindParams Γ tys) (liftMany tys.length Φ) path
      (recordFields positions.length positions (argValues tys.length args.argPlan) (.const .unit))
      (Tel.shiftV tys.length 0
        (CheckFormation.instTel q.formation (signatureTel fd.names fd.params fd.ret fd.eff) ts' []))
      (hh.ty 0) (hh.eff 0) hh 0 = true)
    (hsub : Check.subtype q (bindParams Γ tys) (liftMany tys.length Φ) hh 0 (hh.ty 0)
      (a.shiftV tys.length 0) = true)
    (hT : (signatureTel fd.names fd.params fd.ret fd.eff).Support (· ∈ q.formation.atoms))
    (has : Ty.SupportList (· ∈ q.formation.atoms) ts') (hasw : ∀ a ∈ ts', ((a.subst ts []).eraseRanges).WF 0 0 nv')
    (hnl : fd.params.length ≤ fd.names.length) {nt : Nat}
    (hw : (Ty.dependentFn (signatureTel fd.names fd.params fd.ret fd.eff)).WF 0 nt 0) (hn : nt ≤ ts'.length)
    (hrw : (signatureTel fd.names fd.params fd.ret fd.eff).RowsIn (· < 0))
    (hps : ∀ a ∈ fd.params, a.ReadPredsAt (fun _ _ => True))
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) {η : ObservationEnvModel} {xsR : List ReflectValue}
    (hX : ArgValuesAgree ι η ηΓ args xsR)
    (hos : MathMeanings cons ι ηΓ (tys.map (·.subst ts [])) (argObs ι η args xsR))
    (hval : ∀ v ∈ recordFields positions.length positions (argValues tys.length args.argPlan) (.const .unit),
      ∀ path b g, b.Support (· ∈ q.formation.atoms) → g.Support q.formation.atoms →
      CheckArguments.arg q.formation q.D q.B q.satDec C Γ (argObs ι η args xsR).length (bindParams Γ tys)
        (liftMany tys.length Φ) q.proofSteps path v b g = true →
      MathMeaning cons ι (ηΓ.bindArgs (argObs ι η args xsR)) (b.subst ts [])
        ((v.toTerm?).bind (Term.interpret ι (ηΓ.bindArgs (argObs ι η args xsR)))))
    {ordered : List ReflectValue} (hord : reflectArgsInOrder fd.params.length positions xsR = some ordered)
    {L : LogicDefs} (hwf : LogicDefs.reflectWellFormedOk L = true) {d : LogicDef} (hd : L.lookup f = some d)
    (hap : ι.apply = L.standardModel.apply) (hdp : d.params = fd.params.map Ty.eraseRanges)
    (hdr : d.argumentRefinements = ((List.range fd.params.length).zip fd.params).map (fun x : Nat × Ty =>
      Pred.ofConjuncts (x.2.refinementPredicates.map (predBind (argumentRefinementEnv fd.params.length x.1)))))
    (hl : (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)).length = d.tparams) :
    L.ArgsPre cons L.standardModel f
        ((((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)).map (Ty.closeSigs ι))
        (ordered.map (·.1.bind (Term.interpret ι η))) ∧
      (MathArgs cons ι (d.params.map (·.subst (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)) []))
          (ordered.map (·.1.bind (Term.interpret ι η))) ∧
        ∀ p ∈ d.argumentRefinements,
          p.interpret ι (ObservationEnvModel.ofArgs (ordered.map (·.1.bind (Term.interpret ι η)))) = true) ∧
      ((hf : fd.ret.ReadPredsAt (fun _ _ => True)) → (hrr : d.ret.ReadPredsAt (fun _ _ => True)) →
        ∀ {nr nt₂ : Nat}, d.ret.WF nr nt₂ fd.params.length →
        L.ResultHoldsAt cons L.standardModel f
          ((((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)).map (Ty.closeSigs ι))
          (ordered.map (·.1.bind (Term.interpret ι η))) →
        (∀ w, MathMeaning cons ι (ηΓ.bindArgs (ordered.map (·.1.bind (Term.interpret ι η))))
            (d.ret.subst (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)) []) w →
          MathMeaning cons ι (ηΓ.bindArgs (ordered.map (·.1.bind (Term.interpret ι η))))
            (fd.ret.subst (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)) []) w) →
        MathMeaning cons ι ηΓ (a.subst ts [])
          (ι.apply (.defined f) (Ty.typeArgSorts (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)))
            (ordered.map (·.1.bind (Term.interpret ι η))))) := by
  have hol : (argObs ι η args xsR).length = tys.length := by simpa using hos.length_eq
  have heq := recordFields_argValues_interpret hX hord
  rw [hol] at heq
  have hlv : fd.params.length =
      (recordFields positions.length positions (argValues tys.length args.argPlan) (.const .unit)).length := by
    rw [reflectArgsInOrder_length_eq hord]; simp [recordFields]
  exact Check.reflectCallDirect_math_vals hr hD hcons hread hpar hhs ha hv hsub hT has hasw hnl hw hn hrw hps hη hΦ
    hos hval heq (recordFields_argValues_toTerm_isSome _ _ _ args) hlv hwf hd hap hdp hdr hl


/-- 最上位が型の適用でない型の、型の代入の後の位置は、型変数の位置を代入の像の位置に替えた位置である。 -/
theorem Ty.reflectSlot_subst_noTopApp {a : Ty} (h : a.NoTopApp) (W : List Ty) :
    (a.subst W []).reflectSlot = a.reflectSlot.mapTVar fun i => ((typeEnvAt 0 W []).types i).reflectSlot := by
  rw [Ty.subst_eq_rawBind_norm, Ty.reflectSlot_norm, Ty.reflectSlot_rawBind _ a h]

/-- `@reflect` の関数の呼出しの写しの仮引数の型（篩を消して呼出しの型引数で具体化した型）の見方が sort `s` なら、宣言の
仮引数の型に閉じた証人の列を代入した型の sort も `s` である。 -/
theorem reflectCall_want_sort {p : Ty} (hna : p.NoTopApp) {ts' : List Ty} {w : ErasedTy}
    (hw : p.erase.inst (ts'.map Ty.erase) = some w) (ts : List Ty) (ν : ObservationEnv) {s : «Sort»}
    (hs : w.reflectSlot.viewSort = some s) :
    (p.subst (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ν)) []).sort? = some s := by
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
      exact (Ty.reflectSlot_fixed_iff _).mpr (by rw [Ty.sort?_closeValues, Ty.sort?_eraseRanges]; exact Ty.sort?_subst_of hts ts)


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
    (hargs : MathArgs cons ι' (ps.map (·.subst (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ν)) []))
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
  have hm := hargs.2 i (p.subst (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ν)) []) (t.interpret ι η)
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

/-- `Check.reflectCallDirect_value_math_vals_effs` の範囲の引数の版: 依存列の仮引数の型の列 `ps₀` と結果の型 `r₀` を、宣言の型の列と結果の型を写像 `g₀` で写した
ものとして別に取る。`g₀` は型引数を代入した型の数学の意味と読む位置の条件を保ち、宣言の仮引数の型は整形式である。 -/
theorem Check.reflectCallDirect_value_math_vals_rng {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {path : List Nat} {f : FunName} {ts' : List Ty} {es : List Eff}
    {positions : List Nat} {vals : List Val} {a : Ty} {hh : Check.Hints} {tys : List Ty} {fd : FunDecl} {ps₀ : List Ty} {r₀ : Ty} {e₀ : Eff} {g₀ : Ty → Ty} {nr₀ nt₀ : Nat} {nv' : Nat}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : ConsFieldsNoTVar cons)
    (hread : ConsFieldsReadable cons) (hpar : ∀ τs os, ι.apply (.param 0) τs os = none)
    (hhs : hh.Support q.formation.atoms) (ha : a.Support (· ∈ q.formation.atoms))
    (hv : Check.valsTel q C Γ tys.length (bindParams Γ tys) (liftMany tys.length Φ) path
      vals
      (Tel.shiftV tys.length 0
        (CheckFormation.instTel q.formation (signatureTel fd.names ps₀ r₀ e₀) ts' es))
      (hh.ty 0) (hh.eff 0) hh 0 = true)
    (hsub : Check.subtype q (bindParams Γ tys) (liftMany tys.length Φ) hh 0 (hh.ty 0)
      (a.shiftV tys.length 0) = true)
    (hT : (signatureTel fd.names ps₀ r₀ e₀).Support (· ∈ q.formation.atoms))
    (has : Ty.SupportList (· ∈ q.formation.atoms) ts') (hasw : ∀ a ∈ ts', ((a.subst ts []).eraseRanges).WF 0 0 nv') (hesp : ∀ e ∈ es, e.Support (· ∈ q.formation.atoms))
    (hnl : ps₀.length ≤ fd.names.length) {nt : Nat}
    (hw : (Ty.dependentFn (signatureTel fd.names ps₀ r₀ e₀)).WF 0 nt 0) (hn : nt ≤ ts'.length)
    (hrw : (signatureTel fd.names ps₀ r₀ e₀).RowsIn (· < es.length))
    (hps : ∀ a ∈ fd.params, a.ReadPredsAt (fun _ _ => True))
    (hgP : ps₀ = fd.params.map g₀) (hgr : r₀ = g₀ fd.ret)
    (hgM : ∀ (η' : ObservationEnvModel) (W : List Ty) (b : Ty) (o : Option Observation),
      MathMeaning cons ι η' ((g₀ b).subst W []) o ↔ MathMeaning cons ι η' (b.subst W []) o)
    (hgR : ∀ b : Ty, b.ReadPredsAt (fun _ _ => True) → (g₀ b).ReadPredsAt (fun _ _ => True))
    (hgW : ∀ (i : Nat) (b : Ty), fd.params[i]? = some b → b.WF nr₀ nt₀ i)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) {η : ObservationEnvModel} {xsR : List ReflectValue}
    {os : List (Option Observation)}
    (hos : MathMeanings cons ι ηΓ (tys.map (·.subst ts [])) (os))
    (hval : ∀ v ∈ vals,
      ∀ path b g, b.Support (· ∈ q.formation.atoms) → g.Support q.formation.atoms →
      CheckArguments.arg q.formation q.D q.B q.satDec C Γ (os).length (bindParams Γ tys)
        (liftMany tys.length Φ) q.proofSteps path v b g = true →
      MathMeaning cons ι (ηΓ.bindArgs (os)) (b.subst ts [])
        ((v.toTerm?).bind (Term.interpret ι (ηΓ.bindArgs (os)))))
    (heq : ∀ ordered, reflectArgsInOrder fd.params.length positions xsR = some ordered →
      vals.length = positions.length ∧ vals.map (fun v => (v.toTerm?).bind (Term.interpret ι (ηΓ.bindArgs os))) =
        ordered.map (·.1.bind (Term.interpret ι η)))
    (hvs : ∀ v ∈ vals, (v.toTerm?).isSome = true)
    {E : ReflectTermEnv} {sig : ReflectCallSig} (hsig : E.sigOf f = some sig) (hsp : sig.params = fd.params)
    (hsr : sig.ret = fd.ret) {v : ReflectValue} (hcall : E.call? f ts' positions xsR = some v)
    {L : LogicDefs} (hwf : LogicDefs.reflectWellFormedOk L = true) {d : LogicDef} (hd : L.lookup f = some d)
    (hap : ι.apply = L.standardModel.apply) (hdp : d.params = fd.params.map Ty.eraseRanges) (hdret : d.ret = fd.ret.eraseRanges)
    (hdr : d.argumentRefinements = ((List.range fd.params.length).zip fd.params).map (fun x : Nat × Ty =>
      Pred.ofConjuncts (x.2.refinementPredicates.map (predBind (argumentRefinementEnv fd.params.length x.1)))))
    (hl : (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)).length = d.tparams)
    (hnaP : ∀ p ∈ fd.params, p.NoTopApp) (hnaR : d.ret.NoTopApp)
    (hptR : ∀ i, d.ret.reflectSlot = .tvar i → i < ts'.length)
    (hτW : ∀ (args : List ErasedTy) (res : ErasedTy),
      Ty.typeArgSorts (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)) =
        (reflectInstSig (ts'.map Ty.erase) args res).resolvedTypeArgs ι)
    (hf : fd.ret.ReadPredsAt (fun _ _ => True)) (hrr : d.ret.ReadPredsAt (fun _ _ => True))
    {nr nt₂ : Nat} (hretw : d.ret.WF nr nt₂ fd.params.length)
    (hres : ∀ (s : SymbolSig) (args' : List (Option Term)), v.1 = some (.app (.defined f) s args') →
      L.ResultHoldsAt cons L.standardModel f
        ((((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)).map (Ty.closeSigs ι))
        (symArgs ι η s.arguments args'))
    (hdecl : ∀ (us : List (Option Observation)) w, MathMeaning cons ι (ηΓ.bindArgs us)
        (d.ret.subst (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)) []) w →
      MathMeaning cons ι (ηΓ.bindArgs us)
        (fd.ret.subst (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)) []) w) :
    MathMeaning cons ι ηΓ (a.subst ts []) (v.1.bind (Term.interpret ι η)) := by
  obtain ⟨sig', ordered, want, res, hs', hord, hwant, hres', hsnd, hfit, rfl⟩ := ReflectTermEnv.call?_app_fits hcall
  rw [hsig] at hs'
  cases hs'
  rw [hsp] at hord hwant
  have hlv : fd.params.length = vals.length := by rw [(heq _ hord).1]; exact reflectArgsInOrder_length_eq hord
  rw [hsr] at hres'
  obtain ⟨-, ⟨hargs, hrefs⟩, hR⟩ := Check.reflectCallDirect_math_vals_rng hr hD hcons hread hpar hhs ha hv hsub hT
    has hasw hesp hnl hw hn hrw hps hgP hgr hgM hgR hgW hη hΦ hos hval (heq _ hord).2 hvs hlv hwf hd hap hdp hdr hl
  have hres0 : L.ResultHoldsAt cons L.standardModel f
      ((((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)).map (Ty.closeSigs ι))
      (ordered.map (·.1.bind (Term.interpret ι η))) := by
    have h0 := hres _ _ rfl
    have hargs' := hargs
    rw [hdp, MathArgs.eraseRanges_iff hread] at hargs'
    have hsym := reflectCall_symArgs_eq hnaP hwant ts ηΓ.closeEnv hsnd hfit hargs'
    have harg : (reflectInstSig (ts'.map Ty.erase) want res).arguments = want.map ErasedTy.reflectSlot := rfl
    rw [harg, hsym] at h0
    exact h0
  have hm := hR hf hrr hretw hres0 (hdecl _)
  obtain ⟨-, hWs, ho, -, -⟩ := reflectCallWitness_facts ι ηΓ hasw
  have hps' : ∀ a ∈ d.params, a.ReadPredsAt (fun _ _ => True) := by
    rw [hdp]
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact Ty.readPredsAt_eraseRanges_true (hps b hb)
  have h1 := LogicDefs.ResultHoldsAt.closeSigs_math hcons hread hwf hd hap hres0 hl hWs ho hps' hrr
    hargs hrefs
  have hτ : ∀ (j : Nat) (t : Ty), ts'[j]? = some t →
      t.reflectSlot.resolve ι = ((((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv))[j]?).bind Ty.sort? := by
    intro j t ht
    have h2 := congrArg (·[j]?) (hτW want res)
    simp only [Ty.typeArgSorts, SymbolSig.resolvedTypeArgs, reflectInstSig, List.getElem?_map, ht,
      Option.map_some, ErasedTy.reflectSlot_erase, Option.some.injEq] at h2
    simp only [List.getElem?_map, ht, Option.map_some, Option.bind_some]
    exact h2.symm
  have hdw : d.ret.erase.inst (ts'.map Ty.erase) = some res := by rw [hdret, Ty.erase_eraseRanges]; exact hres'
  rw [hdp, MathArgs.eraseRanges_iff hread] at hargs
  simp only [Option.bind_some]
  rw [reflectCall_app_interpret, ← hτW want res,
    reflectCall_symArgs_eq hnaP hwant ts ηΓ.closeEnv hsnd hfit hargs,    MathMeaning.alignTo_eq h1 (fun s hs => reflectCall_res_sort hnaR hdw hτ (by simp) hptR hs)]
  exact hm

/-- `Check.reflectCallDirect_value_math_vals` の効果の引数の版: 依存列を効果の引数の列 `es` でも具体化し、依存列の行は `es` の範囲にある。 -/
theorem Check.reflectCallDirect_value_math_vals_effs {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {path : List Nat} {f : FunName} {ts' : List Ty} {es : List Eff}
    {positions : List Nat} {vals : List Val} {a : Ty} {hh : Check.Hints} {tys : List Ty} {fd : FunDecl} {nv' : Nat}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : ConsFieldsNoTVar cons)
    (hread : ConsFieldsReadable cons) (hpar : ∀ τs os, ι.apply (.param 0) τs os = none)
    (hhs : hh.Support q.formation.atoms) (ha : a.Support (· ∈ q.formation.atoms))
    (hv : Check.valsTel q C Γ tys.length (bindParams Γ tys) (liftMany tys.length Φ) path
      vals
      (Tel.shiftV tys.length 0
        (CheckFormation.instTel q.formation (signatureTel fd.names fd.params fd.ret fd.eff) ts' es))
      (hh.ty 0) (hh.eff 0) hh 0 = true)
    (hsub : Check.subtype q (bindParams Γ tys) (liftMany tys.length Φ) hh 0 (hh.ty 0)
      (a.shiftV tys.length 0) = true)
    (hT : (signatureTel fd.names fd.params fd.ret fd.eff).Support (· ∈ q.formation.atoms))
    (has : Ty.SupportList (· ∈ q.formation.atoms) ts') (hasw : ∀ a ∈ ts', ((a.subst ts []).eraseRanges).WF 0 0 nv') (hesp : ∀ e ∈ es, e.Support (· ∈ q.formation.atoms))
    (hnl : fd.params.length ≤ fd.names.length) {nt : Nat}
    (hw : (Ty.dependentFn (signatureTel fd.names fd.params fd.ret fd.eff)).WF 0 nt 0) (hn : nt ≤ ts'.length)
    (hrw : (signatureTel fd.names fd.params fd.ret fd.eff).RowsIn (· < es.length))
    (hps : ∀ a ∈ fd.params, a.ReadPredsAt (fun _ _ => True))
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) {η : ObservationEnvModel} {xsR : List ReflectValue}
    {os : List (Option Observation)}
    (hos : MathMeanings cons ι ηΓ (tys.map (·.subst ts [])) (os))
    (hval : ∀ v ∈ vals,
      ∀ path b g, b.Support (· ∈ q.formation.atoms) → g.Support q.formation.atoms →
      CheckArguments.arg q.formation q.D q.B q.satDec C Γ (os).length (bindParams Γ tys)
        (liftMany tys.length Φ) q.proofSteps path v b g = true →
      MathMeaning cons ι (ηΓ.bindArgs (os)) (b.subst ts [])
        ((v.toTerm?).bind (Term.interpret ι (ηΓ.bindArgs (os)))))
    (heq : ∀ ordered, reflectArgsInOrder fd.params.length positions xsR = some ordered →
      vals.length = positions.length ∧ vals.map (fun v => (v.toTerm?).bind (Term.interpret ι (ηΓ.bindArgs os))) =
        ordered.map (·.1.bind (Term.interpret ι η)))
    (hvs : ∀ v ∈ vals, (v.toTerm?).isSome = true)
    {E : ReflectTermEnv} {sig : ReflectCallSig} (hsig : E.sigOf f = some sig) (hsp : sig.params = fd.params)
    (hsr : sig.ret = fd.ret) {v : ReflectValue} (hcall : E.call? f ts' positions xsR = some v)
    {L : LogicDefs} (hwf : LogicDefs.reflectWellFormedOk L = true) {d : LogicDef} (hd : L.lookup f = some d)
    (hap : ι.apply = L.standardModel.apply) (hdp : d.params = fd.params.map Ty.eraseRanges) (hdret : d.ret = fd.ret.eraseRanges)
    (hdr : d.argumentRefinements = ((List.range fd.params.length).zip fd.params).map (fun x : Nat × Ty =>
      Pred.ofConjuncts (x.2.refinementPredicates.map (predBind (argumentRefinementEnv fd.params.length x.1)))))
    (hl : (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)).length = d.tparams)
    (hnaP : ∀ p ∈ fd.params, p.NoTopApp) (hnaR : d.ret.NoTopApp)
    (hptR : ∀ i, d.ret.reflectSlot = .tvar i → i < ts'.length)
    (hτW : ∀ (args : List ErasedTy) (res : ErasedTy),
      Ty.typeArgSorts (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)) =
        (reflectInstSig (ts'.map Ty.erase) args res).resolvedTypeArgs ι)
    (hf : fd.ret.ReadPredsAt (fun _ _ => True)) (hrr : d.ret.ReadPredsAt (fun _ _ => True))
    {nr nt₂ : Nat} (hretw : d.ret.WF nr nt₂ fd.params.length)
    (hres : ∀ (s : SymbolSig) (args' : List (Option Term)), v.1 = some (.app (.defined f) s args') →
      L.ResultHoldsAt cons L.standardModel f
        ((((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)).map (Ty.closeSigs ι))
        (symArgs ι η s.arguments args'))
    (hdecl : ∀ (us : List (Option Observation)) w, MathMeaning cons ι (ηΓ.bindArgs us)
        (d.ret.subst (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)) []) w →
      MathMeaning cons ι (ηΓ.bindArgs us)
        (fd.ret.subst (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)) []) w) :
    MathMeaning cons ι ηΓ (a.subst ts []) (v.1.bind (Term.interpret ι η)) :=
  Check.reflectCallDirect_value_math_vals_rng hr hD hcons hread hpar hhs ha hv hsub hT has hasw hesp hnl hw hn hrw hps
    (List.map_id _).symm rfl (fun _ _ _ _ => Iff.rfl) (fun _ h => h) (Tel.signatureTel_param_wf hw hnl) hη hΦ hos hval
    heq hvs hsig hsp hsr hcall hwf hd hap hdp hdret hdr hl hnaP hnaR hptR hτW hf hrr hretw hres hdecl

/-- `Check.reflectCallDirect_value_math` の、依存列の検査の値の列を一般にした形（値の数が位置の数であることと値の列の解釈の
対応 `heq` を前提に置く）。 -/
theorem Check.reflectCallDirect_value_math_vals {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {path : List Nat} {f : FunName} {ts' : List Ty}
    {positions : List Nat} {vals : List Val} {a : Ty} {hh : Check.Hints} {tys : List Ty} {fd : FunDecl} {nv' : Nat}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : ConsFieldsNoTVar cons)
    (hread : ConsFieldsReadable cons) (hpar : ∀ τs os, ι.apply (.param 0) τs os = none)
    (hhs : hh.Support q.formation.atoms) (ha : a.Support (· ∈ q.formation.atoms))
    (hv : Check.valsTel q C Γ tys.length (bindParams Γ tys) (liftMany tys.length Φ) path
      vals
      (Tel.shiftV tys.length 0
        (CheckFormation.instTel q.formation (signatureTel fd.names fd.params fd.ret fd.eff) ts' []))
      (hh.ty 0) (hh.eff 0) hh 0 = true)
    (hsub : Check.subtype q (bindParams Γ tys) (liftMany tys.length Φ) hh 0 (hh.ty 0)
      (a.shiftV tys.length 0) = true)
    (hT : (signatureTel fd.names fd.params fd.ret fd.eff).Support (· ∈ q.formation.atoms))
    (has : Ty.SupportList (· ∈ q.formation.atoms) ts') (hasw : ∀ a ∈ ts', ((a.subst ts []).eraseRanges).WF 0 0 nv')
    (hnl : fd.params.length ≤ fd.names.length) {nt : Nat}
    (hw : (Ty.dependentFn (signatureTel fd.names fd.params fd.ret fd.eff)).WF 0 nt 0) (hn : nt ≤ ts'.length)
    (hrw : (signatureTel fd.names fd.params fd.ret fd.eff).RowsIn (· < 0))
    (hps : ∀ a ∈ fd.params, a.ReadPredsAt (fun _ _ => True))
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) {η : ObservationEnvModel} {xsR : List ReflectValue}
    {os : List (Option Observation)}
    (hos : MathMeanings cons ι ηΓ (tys.map (·.subst ts [])) (os))
    (hval : ∀ v ∈ vals,
      ∀ path b g, b.Support (· ∈ q.formation.atoms) → g.Support q.formation.atoms →
      CheckArguments.arg q.formation q.D q.B q.satDec C Γ (os).length (bindParams Γ tys)
        (liftMany tys.length Φ) q.proofSteps path v b g = true →
      MathMeaning cons ι (ηΓ.bindArgs (os)) (b.subst ts [])
        ((v.toTerm?).bind (Term.interpret ι (ηΓ.bindArgs (os)))))
    (heq : ∀ ordered, reflectArgsInOrder fd.params.length positions xsR = some ordered →
      vals.length = positions.length ∧ vals.map (fun v => (v.toTerm?).bind (Term.interpret ι (ηΓ.bindArgs os))) =
        ordered.map (·.1.bind (Term.interpret ι η)))
    (hvs : ∀ v ∈ vals, (v.toTerm?).isSome = true)
    {E : ReflectTermEnv} {sig : ReflectCallSig} (hsig : E.sigOf f = some sig) (hsp : sig.params = fd.params)
    (hsr : sig.ret = fd.ret) {v : ReflectValue} (hcall : E.call? f ts' positions xsR = some v)
    {L : LogicDefs} (hwf : LogicDefs.reflectWellFormedOk L = true) {d : LogicDef} (hd : L.lookup f = some d)
    (hap : ι.apply = L.standardModel.apply) (hdp : d.params = fd.params.map Ty.eraseRanges) (hdret : d.ret = fd.ret.eraseRanges)
    (hdr : d.argumentRefinements = ((List.range fd.params.length).zip fd.params).map (fun x : Nat × Ty =>
      Pred.ofConjuncts (x.2.refinementPredicates.map (predBind (argumentRefinementEnv fd.params.length x.1)))))
    (hl : (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)).length = d.tparams)
    (hnaP : ∀ p ∈ fd.params, p.NoTopApp) (hnaR : d.ret.NoTopApp)
    (hptR : ∀ i, d.ret.reflectSlot = .tvar i → i < ts'.length)
    (hτW : ∀ (args : List ErasedTy) (res : ErasedTy),
      Ty.typeArgSorts (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)) =
        (reflectInstSig (ts'.map Ty.erase) args res).resolvedTypeArgs ι)
    (hf : fd.ret.ReadPredsAt (fun _ _ => True)) (hrr : d.ret.ReadPredsAt (fun _ _ => True))
    {nr nt₂ : Nat} (hretw : d.ret.WF nr nt₂ fd.params.length)
    (hres : ∀ (s : SymbolSig) (args' : List (Option Term)), v.1 = some (.app (.defined f) s args') →
      L.ResultHoldsAt cons L.standardModel f
        ((((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)).map (Ty.closeSigs ι))
        (symArgs ι η s.arguments args'))
    (hdecl : ∀ (us : List (Option Observation)) w, MathMeaning cons ι (ηΓ.bindArgs us)
        (d.ret.subst (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)) []) w →
      MathMeaning cons ι (ηΓ.bindArgs us)
        (fd.ret.subst (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)) []) w) :
    MathMeaning cons ι ηΓ (a.subst ts []) (v.1.bind (Term.interpret ι η)) :=
  Check.reflectCallDirect_value_math_vals_effs hr hD hcons hread hpar hhs ha hv hsub hT has hasw (by simp) hnl hw hn
    hrw hps hη hΦ hos hval heq hvs hsig hsp hsr hcall hwf hd hap hdp hdret hdr hl hnaP hnaR hptR hτW hf hrr hretw hres
    hdecl

/-- 直接の呼出しの規則（`E_CallDirect`）で `@reflect` の関数を呼ぶ式の写しの値の意味: 写しの値の解釈は、呼ぶ側の検査の型の
意味を満たす。前提は `Check.reflectCallDirect_math` の前提に、写しの署名と宣言の対応（`hsp`・`hsr`・`hdret`）、仮引数と
結果の型の最上位が型の適用でないこと、結果の型の位置の型変数が型引数の範囲にあること、証人の列の sort が写しの署名の型引数の
sort であること（`hτW`。`Surface.HasTypeQ.reflect_typeArgs_closeValues_witness` の形）、写しの適用の項の署名と引数の項で
読む引数の列と、署名を閉じた証人の列で結果の篩の行が成り立つこと（`hres`）を加えたものである。 -/
theorem Check.reflectCallDirect_value_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {path : List Nat} {f : FunName} {ts' : List Ty}
    {positions : List Nat} {args : Exprs} {a : Ty} {hh : Check.Hints} {tys : List Ty} {fd : FunDecl} {nv' : Nat}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : ConsFieldsNoTVar cons)
    (hread : ConsFieldsReadable cons) (hpar : ∀ τs os, ι.apply (.param 0) τs os = none)
    (hhs : hh.Support q.formation.atoms) (ha : a.Support (· ∈ q.formation.atoms))
    (hv : Check.valsTel q C Γ tys.length (bindParams Γ tys) (liftMany tys.length Φ) path
      (recordFields positions.length positions (argValues tys.length args.argPlan) (.const .unit))
      (Tel.shiftV tys.length 0
        (CheckFormation.instTel q.formation (signatureTel fd.names fd.params fd.ret fd.eff) ts' []))
      (hh.ty 0) (hh.eff 0) hh 0 = true)
    (hsub : Check.subtype q (bindParams Γ tys) (liftMany tys.length Φ) hh 0 (hh.ty 0)
      (a.shiftV tys.length 0) = true)
    (hT : (signatureTel fd.names fd.params fd.ret fd.eff).Support (· ∈ q.formation.atoms))
    (has : Ty.SupportList (· ∈ q.formation.atoms) ts') (hasw : ∀ a ∈ ts', ((a.subst ts []).eraseRanges).WF 0 0 nv')
    (hnl : fd.params.length ≤ fd.names.length) {nt : Nat}
    (hw : (Ty.dependentFn (signatureTel fd.names fd.params fd.ret fd.eff)).WF 0 nt 0) (hn : nt ≤ ts'.length)
    (hrw : (signatureTel fd.names fd.params fd.ret fd.eff).RowsIn (· < 0))
    (hps : ∀ a ∈ fd.params, a.ReadPredsAt (fun _ _ => True))
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) {η : ObservationEnvModel} {xsR : List ReflectValue}
    (hX : ArgValuesAgree ι η ηΓ args xsR)
    (hos : MathMeanings cons ι ηΓ (tys.map (·.subst ts [])) (argObs ι η args xsR))
    (hval : ∀ v ∈ recordFields positions.length positions (argValues tys.length args.argPlan) (.const .unit),
      ∀ path b g, b.Support (· ∈ q.formation.atoms) → g.Support q.formation.atoms →
      CheckArguments.arg q.formation q.D q.B q.satDec C Γ (argObs ι η args xsR).length (bindParams Γ tys)
        (liftMany tys.length Φ) q.proofSteps path v b g = true →
      MathMeaning cons ι (ηΓ.bindArgs (argObs ι η args xsR)) (b.subst ts [])
        ((v.toTerm?).bind (Term.interpret ι (ηΓ.bindArgs (argObs ι η args xsR)))))
    {E : ReflectTermEnv} {sig : ReflectCallSig} (hsig : E.sigOf f = some sig) (hsp : sig.params = fd.params)
    (hsr : sig.ret = fd.ret) {v : ReflectValue} (hcall : E.call? f ts' positions xsR = some v)
    {L : LogicDefs} (hwf : LogicDefs.reflectWellFormedOk L = true) {d : LogicDef} (hd : L.lookup f = some d)
    (hap : ι.apply = L.standardModel.apply) (hdp : d.params = fd.params.map Ty.eraseRanges) (hdret : d.ret = fd.ret.eraseRanges)
    (hdr : d.argumentRefinements = ((List.range fd.params.length).zip fd.params).map (fun x : Nat × Ty =>
      Pred.ofConjuncts (x.2.refinementPredicates.map (predBind (argumentRefinementEnv fd.params.length x.1)))))
    (hl : (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)).length = d.tparams)
    (hnaP : ∀ p ∈ fd.params, p.NoTopApp) (hnaR : d.ret.NoTopApp)
    (hptR : ∀ i, d.ret.reflectSlot = .tvar i → i < ts'.length)
    (hτW : ∀ (args : List ErasedTy) (res : ErasedTy),
      Ty.typeArgSorts (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)) =
        (reflectInstSig (ts'.map Ty.erase) args res).resolvedTypeArgs ι)
    (hf : fd.ret.ReadPredsAt (fun _ _ => True)) (hrr : d.ret.ReadPredsAt (fun _ _ => True))
    {nr nt₂ : Nat} (hretw : d.ret.WF nr nt₂ fd.params.length)
    (hres : ∀ (s : SymbolSig) (args' : List (Option Term)), v.1 = some (.app (.defined f) s args') →
      L.ResultHoldsAt cons L.standardModel f
        ((((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)).map (Ty.closeSigs ι))
        (symArgs ι η s.arguments args'))
    (hdecl : ∀ (us : List (Option Observation)) w, MathMeaning cons ι (ηΓ.bindArgs us)
        (d.ret.subst (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)) []) w →
      MathMeaning cons ι (ηΓ.bindArgs us)
        (fd.ret.subst (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)) []) w) :
    MathMeaning cons ι ηΓ (a.subst ts []) (v.1.bind (Term.interpret ι η)) := by
  have hol : (argObs ι η args xsR).length = tys.length := by simpa using hos.length_eq
  refine Check.reflectCallDirect_value_math_vals hr hD hcons hread hpar hhs ha hv hsub hT has hasw hnl hw hn hrw
    hps hη hΦ hos hval (fun ordered hord => ⟨by simp [recordFields], ?_⟩)
    (recordFields_argValues_toTerm_isSome _ _ _ args) hsig hsp hsr hcall hwf hd hap hdp hdret hdr hl hnaP hnaR hptR hτW hf hrr hretw hres hdecl
  have heq := recordFields_argValues_interpret hX hord
  rwa [hol] at heq

section
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}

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
      Expr.MathMeaningAtIn Obs cons ι ts η Q B e q rows Δ C Γ Φ R .other E path ηΓ) →
    (∀ e ∈ args.reflectList, ∀ v, e.argValueOf? = some v → v.LocalsIn Γ) →
    args.reflectCasesList? B E path true plans gl = some os → (∀ o ∈ os, o.ObligationsAll Obs) →
    args.evaluated.reflectCoveredWith q gl = true →
    ListForall₂ (fun cs M => ReflectCasesMeaning ι η Q M cs) (os.map (·.cases))
      (argMeaningsExact cons ι ηΓ ts args tys)
  | .nil, _, _, tys, _, gl, _, os, _, _, _, _, _, h, _, _ => by
    unfold Exprs.reflectCasesList? at h
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact .nil
  | .cons e rest, plans, hpl, tys, path', gl, ε, os, hts, hgl, hty, ih, hlv, h, hobs, hcvr => by
    have hhead : ReflectArgPlan.headOf plans = .translate := by
      cases plans with
      | nil => rfl
      | cons pl _ => exact hpl pl List.mem_cons_self
    have hpl' : ∀ pl ∈ plans.tail, pl = .translate := fun pl h' => hpl pl (List.mem_of_mem_tail h')
    have ihr : ∀ e' ∈ rest.reflectList, e'.argValueOf? = none →
        Expr.MathMeaningAtIn Obs cons ι ts η Q B e' q rows Δ C Γ Φ R .other E path ηΓ :=
      fun e' he' => ih e' (by simp [Exprs.reflectList, he'])
    have hlvr : ∀ e' ∈ rest.reflectList, ∀ v, e'.argValueOf? = some v → v.LocalsIn Γ :=
      fun e' he' => hlv e' (by simp [Exprs.reflectList, he'])
    unfold Exprs.reflectCasesList? at h
    cases hv : e.argValueOf? with
    | some v =>
      simp only [hv, Option.isSome_some, Bool.and_self, ↓reduceIte, hhead] at h
      obtain ⟨o, ho, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨os', hos', rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [Exprs.evaluated_cons, hv] at hty hcvr
      have hsome : (v.toTerm?).isSome = true := by
        have := Expr.fieldValueOf_rename_toTerm_isSome id e (Expr.fieldValueOf_eq_of_argValueOf e hv)
        rwa [Val.rename_identity] at this
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hsome
      have hm := Expr.valueArg_translate_meaning hη hL hQ hp hv hu (hlv e (by simp [Exprs.reflectList]) v hv) ho
      simp only [argMeaningsExact, hv, List.map_cons, hu, Option.bind_some]
      exact .cons hm (Exprs.reflectCasesList?_argMeaningsExact hη hL hQ hp rest _ hpl' tys path' gl ε os' hts hgl
        hty ihr hlvr hos' (fun x hx => hobs x (List.mem_cons_of_mem _ hx)) hcvr)
    | none =>
      simp only [hv, Option.isSome_none, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h
      simp only [Exprs.evaluated_cons, hv] at hty hcvr
      obtain ⟨l, tys', hh, ge, gs, rfl, rfl, hce, hrest⟩ := Check.checkTypesAt_cons hty
      simp only [Exprs.reflectCoveredWith, Bool.and_eq_true] at hcvr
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
      have hm := ih e (by simp [Exprs.reflectList]) hv _ ge l ε o hl hge hce ho (hobs o List.mem_cons_self) hcvr.1
      simp only [argMeaningsExact, hv, List.map_cons]
      exact .cons hm (Exprs.reflectCasesList?_argMeaningsExact hη hL hQ hp rest _ hpl' tys' _ gs ε os' hts' hgs
        hrest ihr hlvr hos' (fun x hx => hobs x (List.mem_cons_of_mem _ hx)) hcvr.2)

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

mutual
  /-- 欄の位置の値は、値の項を持つ値の形である。 -/
  theorem Expr.fieldValueOf_termForm : (e : Expr) → {v : Val} → e.fieldValueOf? = some v → v.TermForm
    | e, v, hv => by
      cases e with
      | paren e =>
        simp only [Expr.fieldValueOf?] at hv
        exact Expr.fieldValueOf_termForm e hv
      | conCall c ts args =>
        simp only [Expr.fieldValueOf?, Option.map_eq_some_iff] at hv
        obtain ⟨vs, hvs, rfl⟩ := hv
        exact Exprs.fieldValues_termForm args hvs
      | record c ts positions args =>
        simp only [Expr.fieldValueOf?, Option.map_eq_some_iff] at hv
        obtain ⟨vs, hvs, rfl⟩ := hv
        simp only [Val.TermForm]
        rw [Val.termFormList_iff]
        intro w hw
        rcases mem_recordFields_values hw with hw | rfl
        · exact (Val.termFormList_iff vs).mp (Exprs.fieldValues_termForm args hvs) w hw
        · simp [Val.TermForm, Val.toTerm?]
      | list a es =>
        simp only [Expr.fieldValueOf?, Option.map_eq_some_iff] at hv
        obtain ⟨vs, hvs, rfl⟩ := hv
        exact Exprs.elementValues_termForm es hvs
      | literal l =>
        simp only [Expr.fieldValueOf?, Option.some.injEq] at hv
        subst hv
        cases l <;> simp [Val.TermForm, Val.toTerm?, Literal.toConst]
      | nullCon c ts =>
        simp only [Expr.fieldValueOf?, Option.some.injEq] at hv
        subst hv
        simp [Val.TermForm, Val.TermFormList]
      | _ =>
        simp only [Expr.fieldValueOf?] at hv <;> (try cases hv) <;> simp [Val.TermForm, Val.toTerm?]
  termination_by e => sizeOf e

  theorem Exprs.fieldValues_termForm : (es : Exprs) → {vs : List Val} → es.fieldValues? = some vs →
      Val.TermFormList vs
    | .nil, vs, hv => by
      cases hv
      simp [Val.TermFormList]
    | .cons e es, vs, hv => by
      cases he : e.fieldValueOf? with
      | none => simp [Exprs.fieldValues?, he] at hv
      | some v =>
        cases hr : es.fieldValues? with
        | none => simp [Exprs.fieldValues?, he, hr] at hv
        | some rest =>
          simp [Exprs.fieldValues?, he, hr] at hv
          subst hv
          exact ⟨Expr.fieldValueOf_termForm e he, Exprs.fieldValues_termForm es hr⟩
  termination_by es => sizeOf es

  theorem Exprs.elementValues_termForm : (es : Exprs) → {vs : List Val} → es.elementValues? = some vs →
      Val.TermForm (.list vs)
    | .nil, vs, hv => by
      cases hv
      simp [Val.TermForm, Val.TermFormList]
    | .cons e es, vs, hv => by
      cases he : e.valueOf? with
      | none => simp [Exprs.elementValues?, he] at hv
      | some v =>
        cases hr : es.elementValues? with
        | none => simp [Exprs.elementValues?, he, hr] at hv
        | some rest =>
          simp [Exprs.elementValues?, he, hr] at hv
          subst hv
          have h2 := Exprs.elementValues_termForm es hr
          simp only [Val.TermForm, Val.TermFormList] at h2 ⊢
          exact ⟨Expr.fieldValueOf_termForm e (Expr.fieldValueOf_of_valueOf he), h2⟩
  termination_by es => sizeOf es
end

/-- 呼出しの引数の位置の値は、値の項を持つ値の形である。 -/
theorem Expr.argValueOf_termForm {e : Expr} {v : Val} (hv : e.argValueOf? = some v) : v.TermForm := by
  cases e
  case paren e =>
    simp only [Expr.argValueOf?] at hv
    exact Expr.argValueOf_termForm hv
  case list a es =>
    simp only [Expr.argValueOf?, Option.map_eq_some_iff] at hv
    obtain ⟨vs, hvs, rfl⟩ := hv
    exact Exprs.elementValues_termForm es hvs
  case conCall => simp [Expr.argValueOf?] at hv
  case record => simp [Expr.argValueOf?] at hv
  all_goals exact Expr.fieldValueOf_termForm _ (Expr.fieldValueOf_of_valueOf (by simpa only [Expr.argValueOf?] using hv))

/-- 引数の計画の値の列（`argValues`）の値は、値の項を持つ値の形である。 -/
theorem argValues_termForm (k : Nat) : (args : Exprs) → ∀ v ∈ argValues k args.argPlan, v.TermForm
  | .nil, v, hv => by simp [Exprs.argPlan, argValues] at hv
  | .cons e rest, v, hv => by
    have ih := argValues_termForm k rest
    cases he : e.argValueOf? with
    | some w =>
      simp only [Exprs.argPlan, he, argValues, List.mem_cons] at hv
      rcases hv with rfl | hv
      · exact Val.TermForm.rename _ w (Expr.argValueOf_termForm he)
      · exact ih v hv
    | none =>
      simp only [Exprs.argPlan, he, argValues, List.mem_cons] at hv
      rcases hv with rfl | hv
      · simp [Val.TermForm]
      · exact ih v hv

section
variable {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : CheckFormation.Input} {D : Declarations} {B : Builtins} {sat : SatDec}
    {C : TypeCtx} {Γ0 Γ : Ctx} {k : Nat} {Φ : List Pred} {limit : Nat} {η0 η : ObservationEnvModel}

mutual
  /-- 値の項を持つ値の形（`Val.TermForm`）の値の検査の意味: 値に現れる型が有限支持を持ち、値の検査（引数の束縛の下、辞書は
  元の文脈で読む）が通れば、値の項の解釈は検査の型の意味を満たす。構成子の値は欄の検査から data の型の意味を、リストの値は
  要素の検査と包摂の証明書から要素の型の意味を得る。 -/
  theorem CheckArguments.arg_termForm_math
      (hr : q.reading = .math) (hDt : DataTransport cons ι D.core) (hcons : cons = D.core.cons)
      (hfs : ∀ c cd, D.cons c = some cd → Ty.SupportList (· ∈ q.atoms) cd.args)
      (hctx0 : CheckFormation.CtxSupport q.atoms Γ0)
      (hctx : CheckFormation.CtxSupport q.atoms Γ) (hη0 : ObservationEnvModel.MathCtxSubst cons ι ts η0 Γ0)
      (hη : ObservationEnvModel.MathCtxSubst cons ι ts η Γ) (hsh : ∀ i, η (shiftIndex k 0 i) = η0 i)
      (hΦ : ∀ x ∈ Φ, x.interpret ι η = true) :
      (g : CheckArguments.ArgGuide) → (path : List Nat) → (v : Val) → (b : Ty) →
      v.TermForm → CheckArguments.ValueSupport q.atoms v → b.Support (· ∈ q.atoms) → g.Support q.atoms →
      CheckArguments.arg q D B sat C Γ0 k Γ Φ limit path v b g = true →
      MathMeaning cons ι η (b.subst ts []) ((v.toTerm?).bind (Term.interpret ι η))
    | .var, path, v, b, hv, _, hb, hg, h => by
      cases v with
      | var j =>
        exact CheckArguments.arg_valueK_math hr hctx0 hctx hη0 hη hsh hΦ .var path _ b (.inl ⟨j, rfl⟩) hb hg h _ rfl
      | _ => simp [CheckArguments.arg] at h
    | .const, path, v, b, hv, _, hb, hg, h => by
      cases v with
      | const c =>
        obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (show ((Val.const c).toTerm?).isSome = true from hv)
        rw [hu, Option.bind_some]
        exact CheckArguments.arg_valueK_math hr hctx0 hctx hη0 hη hsh hΦ .const path _ b (.inr ⟨c, rfl⟩) hb hg h u hu
      | _ => simp [CheckArguments.arg] at h
    | .dictionary d b0 g0, path, v, b, hv, _, hb, hg, h => by
      have hvc : (∃ j, v = .var j) ∨ (∃ c, v = .const c) := by
        cases v with
        | var j => exact .inl ⟨j, rfl⟩
        | const c => exact .inr ⟨c, rfl⟩
        | con c us vs =>
          simp only [CheckArguments.arg, Bool.and_eq_true] at h
          have h0 : CheckArguments.valueEq q.atoms (.con c us vs) (d.toVal.rename (· + k)) = false := by
            cases d <;> rfl
          rw [h0] at h
          exact absurd h.1 (by simp)
        | list vs =>
          simp only [CheckArguments.arg, Bool.and_eq_true] at h
          have h0 : CheckArguments.valueEq q.atoms (.list vs) (d.toVal.rename (· + k)) = false := by
            cases d <;> rfl
          rw [h0] at h
          exact absurd h.1 (by simp)
        | _ => simp [Val.TermForm] at hv
      have hsome : (v.toTerm?).isSome = true := by
        rcases hvc with ⟨j, rfl⟩ | ⟨c, rfl⟩
        · rfl
        · exact hv
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hsome
      rw [hu, Option.bind_some]
      exact CheckArguments.arg_valueK_math hr hctx0 hctx hη0 hη hsh hΦ _ path v b hvc hb hg h u hu
    | .refine base pred s proof g, path, v, b, hv, hvs, hb, hg, h => by
      cases htv : v.toTerm? with
      | none => simp [CheckArguments.arg, htv] at h
      | some u =>
        simp only [CheckArguments.arg, htv, Bool.and_eq_true] at h
        obtain ⟨heq, hin, -, -, -, hpf, -⟩ := h
        have hbase : (Ty.refined base pred).Support (· ∈ q.atoms) := hg.1
        have heq := (CheckCompare.rawTyEq_spec hbase hb).mp heq
        subst heq
        have ih := CheckArguments.arg_termForm_math hr hDt hcons hfs hctx0 hctx hη0 hη hsh hΦ g (path ++ [0]) v base
          hv hvs hg.1 hg.2 hin
        rw [htv, Option.bind_some] at ih
        simp only [Option.bind_some]
        rw [hr] at hpf
        have hgoal := LogicCertificate.checkAt_math_holds_subst hpf hη hΦ
        rw [Pred.interpret_open] at hgoal
        exact MathMeaning.subst_refined_iff.mpr ⟨ih, (Pred.interpret_conjuncts _ _).mp hgoal⟩
    | .con, path, v, b, hv, hvs, hb, hg, h => by
      cases v with
      | con c us vs =>
        cases vs with
        | cons => simp [CheckArguments.arg] at h
        | nil =>
          simp only [CheckArguments.arg] at h
          split at h
          · rename_i cd hcd
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            obtain ⟨heq, ⟨hn, hargs⟩, -⟩ := h
            have hus : Ty.SupportList (· ∈ q.atoms) us := hvs.1
            have hdat := (CheckCompare.rawTyEq_spec (a := .data cd.data us) (by simpa [Ty.Support] using hus) hb).mp heq
            subst hdat
            rw [Ty.subst_data_map]
            simp only [Val.toTerm?, Val.toTermSlots, Option.bind_some]
            exact MathMeaning.dataValue_interpret ι η (by rw [hcons]; exact hcd) rfl (by simp; omega)
              (by simp [hargs]) (by simp [hargs, interpretSlots]; exact .nil)
          · cases h
      | _ => simp [CheckArguments.arg] at h
    | .conFields record gs, path, v, b, hv, hvs, hb, hg, h => by
      cases v with
      | con c us vs =>
        cases vs with
        | nil => simp [CheckArguments.arg] at h
        | cons w ws =>
          simp only [CheckArguments.arg] at h
          split at h
          · rename_i cd hcd
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            obtain ⟨heq, hn, -, hwf, -, hfl, -⟩ := h
            have hus : Ty.SupportList (· ∈ q.atoms) us := hvs.1
            have hdat := (CheckCompare.rawTyEq_spec (a := .data cd.data us) (by simpa [Ty.Support] using hus) hb).mp heq
            subst hdat
            have hfsup := hfs c cd hcd
            have hw : ∀ f ∈ cd.args, f.WF 0 cd.ntys 0 := fun f hf =>
              CheckFormation.wfTy_sound (Ty.SupportList.iff.mp hfsup f hf) (List.all_eq_true.mp hwf f hf)
            have hsubS : ∀ f ∈ cd.args.map (CheckFormation.substTy q us []), f.Support (· ∈ q.atoms) := by
              intro f hf
              obtain ⟨f0, hf0, rfl⟩ := List.mem_map.mp hf
              exact CheckFormation.substTy_support (Ty.SupportList.iff.mp hfsup f0 hf0) hus (by simp)
            have hm := CheckArguments.fields_termForm_math hr hDt hcons hfs hctx0 hctx hη0 hη hsh hΦ gs (path ++ [1])
              (w :: ws) _ hv hvs.2 hsubS hg hfl
            have hmap : (cd.args.map (CheckFormation.substTy q us [])).map (·.subst ts []) =
                cd.args.map (·.subst (us.map (·.subst ts [])) []) := by
              rw [List.map_map]
              apply List.map_congr_left
              intro f hf
              have hfS := Ty.SupportList.iff.mp hfsup f hf
              simp only [Function.comp]
              rw [CheckFormation.substTy_eq hfS hus (by simp)]
              exact Ty.subst_subst_typeArgs_of_support (hw f hf) (by omega) hfS ts
            rw [hmap] at hm
            rw [Ty.subst_data_map]
            simp only [Val.toTerm?, Option.bind_some]
            refine MathMeaning.dataValue_interpret ι η (by rw [hcons]; exact hcd) rfl (by simp; omega) hw ?_
            rw [interpretSlots_eq_map_bind, Val.toTermSlots_eq_map, List.map_map]
            exact hm
          · cases h
      | _ => simp [CheckArguments.arg] at h
    | .list gs, path, v, b, hv, hvs, hb, hg, h => by
      cases v with
      | list vs =>
        cases b with
        | list a =>
          simp only [CheckArguments.arg, Bool.and_eq_true] at h
          have ha : a.Support (· ∈ q.atoms) := by simpa [Ty.Support] using hb
          have hm := CheckArguments.elems_termForm_math hr hDt hcons hfs hctx0 hctx hη0 hη hsh hΦ gs (path ++ [0]) vs a
            hv hvs ha hg h.2
          rw [Ty.subst_list]
          simp only [Val.toTerm?, Option.bind_some]
          refine MathMeaning.listValue_interpret ι η fun x hx => hm x ?_
          rwa [interpretSlots_eq_map_bind, Val.toTermSlots_eq_map, List.map_map] at hx
        | _ => simp [CheckArguments.arg] at h
      | _ => simp [CheckArguments.arg] at h

  theorem CheckArguments.elems_termForm_math
      (hr : q.reading = .math) (hDt : DataTransport cons ι D.core) (hcons : cons = D.core.cons)
      (hfs : ∀ c cd, D.cons c = some cd → Ty.SupportList (· ∈ q.atoms) cd.args)
      (hctx0 : CheckFormation.CtxSupport q.atoms Γ0)
      (hctx : CheckFormation.CtxSupport q.atoms Γ) (hη0 : ObservationEnvModel.MathCtxSubst cons ι ts η0 Γ0)
      (hη : ObservationEnvModel.MathCtxSubst cons ι ts η Γ) (hsh : ∀ i, η (shiftIndex k 0 i) = η0 i)
      (hΦ : ∀ x ∈ Φ, x.interpret ι η = true) :
      (gs : List CheckArguments.ElemGuide) → (path : List Nat) → (vs : List Val) → (a : Ty) →
      Val.TermFormList vs → CheckArguments.ValuesSupport q.atoms vs → a.Support (· ∈ q.atoms) →
      CheckArguments.ElemGuidesSupport q.atoms gs →
      CheckArguments.elems q D B sat C Γ0 k Γ Φ limit path vs a gs = true →
      ∀ x ∈ vs.map (fun v => (v.toTerm?).bind (Term.interpret ι η)), MathMeaning cons ι η (a.subst ts []) x
    | [], _, [], _, _, _, _, _, _ => by simp
    | .mk b g c :: gs, path, v :: vs, a, hv, hvs, ha, hg, h => by
      simp only [CheckArguments.elems, Bool.and_eq_true] at h
      obtain ⟨harg, hle, hrest⟩ := h
      obtain ⟨⟨hb, hg1, hc⟩, hgs⟩ := hg
      have hm := CheckArguments.arg_termForm_math hr hDt hcons hfs hctx0 hctx hη0 hη hsh hΦ g (path ++ [0]) v b
        hv.1 hvs.1 hb hg1 harg
      rw [hr] at hle
      have hm' := LeCertificate.checkAs_math_transfer_subst hDt hb ha hc hle hη hΦ _ hm
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hm'
      · exact CheckArguments.elems_termForm_math hr hDt hcons hfs hctx0 hctx hη0 hη hsh hΦ gs (path ++ [1]) vs a
          hv.2 hvs.2 ha hgs hrest x hx
    | [], _, _ :: _, _, _, _, _, _, h => by simp [CheckArguments.elems] at h
    | _ :: _, _, [], _, _, _, _, _, h => by simp [CheckArguments.elems] at h

  theorem CheckArguments.fields_termForm_math
      (hr : q.reading = .math) (hDt : DataTransport cons ι D.core) (hcons : cons = D.core.cons)
      (hfs : ∀ c cd, D.cons c = some cd → Ty.SupportList (· ∈ q.atoms) cd.args)
      (hctx0 : CheckFormation.CtxSupport q.atoms Γ0)
      (hctx : CheckFormation.CtxSupport q.atoms Γ) (hη0 : ObservationEnvModel.MathCtxSubst cons ι ts η0 Γ0)
      (hη : ObservationEnvModel.MathCtxSubst cons ι ts η Γ) (hsh : ∀ i, η (shiftIndex k 0 i) = η0 i)
      (hΦ : ∀ x ∈ Φ, x.interpret ι η = true) :
      (gs : List CheckArguments.ElemGuide) → (path : List Nat) → (vs : List Val) → (as : List Ty) →
      Val.TermFormList vs → CheckArguments.ValuesSupport q.atoms vs → (∀ a ∈ as, a.Support (· ∈ q.atoms)) →
      CheckArguments.ElemGuidesSupport q.atoms gs →
      CheckArguments.fields q D B sat C Γ0 k Γ Φ limit path vs as gs = true →
      MathMeanings cons ι η (as.map (·.subst ts [])) (vs.map fun v => (v.toTerm?).bind (Term.interpret ι η))
    | [], _, [], [], _, _, _, _, _ => .nil
    | .mk b g c :: gs, path, v :: vs, a :: as, hv, hvs, has, hg, h => by
      simp only [CheckArguments.fields, Bool.and_eq_true] at h
      obtain ⟨-, harg, hle, hrest⟩ := h
      obtain ⟨⟨hb, hg1, hc⟩, hgs⟩ := hg
      have hm := CheckArguments.arg_termForm_math hr hDt hcons hfs hctx0 hctx hη0 hη hsh hΦ g (path ++ [0]) v b
        hv.1 hvs.1 hb hg1 harg
      rw [hr] at hle
      have hm' := LeCertificate.checkAs_math_transfer_subst hDt hb (has a (by simp)) hc hle hη hΦ _ hm
      simp only [List.map_cons]
      exact .cons hm' (CheckArguments.fields_termForm_math hr hDt hcons hfs hctx0 hctx hη0 hη hsh hΦ gs (path ++ [1])
        vs as hv.2 hvs.2 (fun a' ha' => has a' (by simp [ha'])) hgs hrest)
    | _, _, [], _ :: _, _, _, _, _, h => by simp [CheckArguments.fields] at h
    | _, _, _ :: _, [], _, _, _, _, h => by simp [CheckArguments.fields] at h
    | [], _, _ :: _, _ :: _, _, _, _, _, h => by simp [CheckArguments.fields] at h
    | _ :: _, _, [], [], _, _, _, _, h => by simp [CheckArguments.fields] at h
end

end

/-- 直接の呼出しの値の実引数の意味: 引数の型が有限支持を持ち、評価する引数の観測の列が案内の型の列の意味を満たせば、
宣言の順に並べた引数の値の各値の検査（仮引数を足した文脈、深さは評価する引数の数）から、値の項の解釈は検査の型の意味を
満たす。 -/
theorem Check.callDirect_valueArgs_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {ηΓ : ObservationEnvModel} {tys : List Ty}
    {os : List (Option Observation)} {positions : List Nat} {args : Exprs}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcq : cons = q.D.core.cons)
    (hsound : q.formation.Sound q.D.core) (hctx : CheckFormation.CtxSupport q.formation.atoms Γ)
    (htys : ∀ a ∈ tys, a.Support (· ∈ q.formation.atoms))
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hos : MathMeanings cons ι ηΓ (tys.map (·.subst ts [])) os) (hes : Check.ExprsSupport q args) :
    ∀ v ∈ recordFields positions.length positions (argValues tys.length args.argPlan) (.const .unit),
      ∀ path b g, b.Support (· ∈ q.formation.atoms) → g.Support q.formation.atoms →
      CheckArguments.arg q.formation q.D q.B q.satDec C Γ os.length (bindParams Γ tys) (liftMany tys.length Φ)
        q.proofSteps path v b g = true →
      MathMeaning cons ι (ηΓ.bindArgs os) (b.subst ts []) ((v.toTerm?).bind (Term.interpret ι (ηΓ.bindArgs os))) := by
  intro v hv path b g hb hg h
  have hl : os.length = tys.length := by simpa using hos.length_eq
  have hvT : v.TermForm := by
    rcases mem_recordFields_values hv with hv | rfl
    · exact argValues_termForm _ args v hv
    · simp [Val.TermForm, Val.toTerm?]
  have hvS : CheckArguments.ValueSupport q.formation.atoms v :=
    Check.value_support_member (Check.recordFields_support (fallback := .const .unit)
      (Check.source_argValues_support hes _) (by simp [CheckArguments.ValueSupport])) hv
  have hΦ' : ∀ x ∈ liftMany tys.length Φ, x.interpret ι (ηΓ.bindArgs os) = true := by
    rw [← hl]; exact liftMany_interpret_bindArgs hΦ os
  exact CheckArguments.arg_termForm_math hr hD hcq (fun c cd hcd => hsound.fields c cd hcd) hctx
    (hctx.bindParams htys) hη (ObservationEnvModel.MathCtxSubst.bindParams hη hos)
    (ObservationEnvModel.bindArgs_shift ηΓ os) hΦ' g path v b hvT hvS hb hg h


/-- `Check.reflectCallDirect_callsAll_vals_effs` の範囲の引数の版: 依存列の仮引数の型の列 `ps₀` と結果の型 `r₀` を、宣言の型の列と結果の型を写像 `g₀` で写した
ものとして別に取る。`g₀` は型引数を代入した型の数学の意味と読む位置の条件を保ち、宣言の仮引数の型は整形式である。 -/
theorem Check.reflectCallDirect_callsAll_vals_rng {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {path : List Nat} {f : FunName} {ts' : List Ty} {es : List Eff}
    {positions : List Nat} {vals : List Val} {a : Ty} {hh : Check.Hints} {tys : List Ty} {fd : FunDecl} {ps₀ : List Ty} {r₀ : Ty} {e₀ : Eff} {g₀ : Ty → Ty} {nr₀ nt₀ : Nat} {nv' : Nat}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : ConsFieldsNoTVar cons)
    (hread : ConsFieldsReadable cons) (hpar : ∀ τs os, ι.apply (.param 0) τs os = none)
    (hhs : hh.Support q.formation.atoms) (ha : a.Support (· ∈ q.formation.atoms))
    (hv : Check.valsTel q C Γ tys.length (bindParams Γ tys) (liftMany tys.length Φ) path
      vals
      (Tel.shiftV tys.length 0
        (CheckFormation.instTel q.formation (signatureTel fd.names ps₀ r₀ e₀) ts' es))
      (hh.ty 0) (hh.eff 0) hh 0 = true)
    (hsub : Check.subtype q (bindParams Γ tys) (liftMany tys.length Φ) hh 0 (hh.ty 0)
      (a.shiftV tys.length 0) = true)
    (hT : (signatureTel fd.names ps₀ r₀ e₀).Support (· ∈ q.formation.atoms))
    (has : Ty.SupportList (· ∈ q.formation.atoms) ts') (hasw : ∀ a ∈ ts', ((a.subst ts []).eraseRanges).WF 0 0 nv') (hesp : ∀ e ∈ es, e.Support (· ∈ q.formation.atoms))
    (hnl : ps₀.length ≤ fd.names.length) {nt : Nat}
    (hw : (Ty.dependentFn (signatureTel fd.names ps₀ r₀ e₀)).WF 0 nt 0) (hn : nt ≤ ts'.length)
    (hrw : (signatureTel fd.names ps₀ r₀ e₀).RowsIn (· < es.length))
    (hps : ∀ a ∈ fd.params, a.ReadPredsAt (fun _ _ => True))
    (hgP : ps₀ = fd.params.map g₀) (hgr : r₀ = g₀ fd.ret)
    (hgM : ∀ (η' : ObservationEnvModel) (W : List Ty) (b : Ty) (o : Option Observation),
      MathMeaning cons ι η' ((g₀ b).subst W []) o ↔ MathMeaning cons ι η' (b.subst W []) o)
    (hgR : ∀ b : Ty, b.ReadPredsAt (fun _ _ => True) → (g₀ b).ReadPredsAt (fun _ _ => True))
    (hgW : ∀ (i : Nat) (b : Ty), fd.params[i]? = some b → b.WF nr₀ nt₀ i)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) {η : ObservationEnvModel} {xsR : List ReflectValue}
    {os : List (Option Observation)}
    (hos : MathMeanings cons ι ηΓ (tys.map (·.subst ts [])) (os))
    (hval : ∀ v ∈ vals,
      ∀ path b g, b.Support (· ∈ q.formation.atoms) → g.Support q.formation.atoms →
      CheckArguments.arg q.formation q.D q.B q.satDec C Γ (os).length (bindParams Γ tys)
        (liftMany tys.length Φ) q.proofSteps path v b g = true →
      MathMeaning cons ι (ηΓ.bindArgs (os)) (b.subst ts [])
        ((v.toTerm?).bind (Term.interpret ι (ηΓ.bindArgs (os)))))
    (heq : ∀ ordered, reflectArgsInOrder fd.params.length positions xsR = some ordered →
      vals.length = positions.length ∧ vals.map (fun v => (v.toTerm?).bind (Term.interpret ι (ηΓ.bindArgs os))) =
        ordered.map (·.1.bind (Term.interpret ι η)))
    (hvs : ∀ v ∈ vals, (v.toTerm?).isSome = true)
    {E : ReflectTermEnv} {sig : ReflectCallSig} (hsig : E.sigOf f = some sig) (hsp : sig.params = fd.params)
    {v : ReflectValue} (hcall : E.call? f ts' positions xsR = some v)
    {L : LogicDefs} (hwf : LogicDefs.reflectWellFormedOk L = true) {d : LogicDef} (hd : L.lookup f = some d)
    (hap : ι.apply = L.standardModel.apply) (hdp : d.params = fd.params.map Ty.eraseRanges)
    (hdr : d.argumentRefinements = ((List.range fd.params.length).zip fd.params).map (fun x : Nat × Ty =>
      Pred.ofConjuncts (x.2.refinementPredicates.map (predBind (argumentRefinementEnv fd.params.length x.1)))))
    (hl : (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)).length = d.tparams)
    (hnaP : ∀ p ∈ fd.params, p.NoTopApp)
    (hτW : ∀ (args : List ErasedTy) (res : ErasedTy),
      Ty.typeArgSorts (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)) =
        (reflectInstSig (ts'.map Ty.erase) args res).resolvedTypeArgs ι) {Q : CallCond}
    {Qr : CallCond} (hQ : ∀ rsig targs, L.CallArgsPre cons ι η f rsig targs → Qr f rsig targs → Q f rsig targs)
    (hQr : ∀ t, v.1 = some t → t.CallsAll Qr)
    (hxs : ∀ x ∈ xsR, ∀ t, x.1 = some t → t.CallsAll Q) :
    ∀ t, v.1 = some t → t.CallsAll Q := by
  obtain ⟨sig', ordered, want, res, hs', hord, hwant, hres', hsnd, hfit, rfl⟩ := ReflectTermEnv.call?_app_fits hcall
  rw [hsig] at hs'
  cases hs'
  rw [hsp] at hord hwant
  have hlv : fd.params.length = vals.length := by rw [(heq _ hord).1]; exact reflectArgsInOrder_length_eq hord
  obtain ⟨hpre, ⟨hargs, -⟩, -⟩ := Check.reflectCallDirect_math_vals_rng hr hD hcons hread hpar hhs ha hv hsub hT
    has hasw hesp hnl hw hn hrw hps hgP hgr hgM hgR hgW hη hΦ hos hval (heq _ hord).2 hvs hlv hwf hd hap hdp hdr hl
  have hqr := hQr _ rfl
  simp only [Term.CallsAll] at hqr
  intro t ht
  cases ht
  refine ⟨Term.slotsCallsAll_of_values ordered (fun x hx => hxs x (reflectArgsInOrder_mem hord x hx)), ?_⟩
  refine hQ _ _ ?_ hqr.2
  refine ⟨(((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)).map (Ty.closeSigs ι),
    by rw [Ty.typeArgSorts_closeSigs]; exact hτW want res, ?_⟩
  rw [hdp, MathArgs.eraseRanges_iff hread] at hargs
  have hsym := reflectCall_symArgs_eq hnaP hwant ts ηΓ.closeEnv hsnd hfit hargs
  simp only [reflectInstSig]
  rw [hsym]
  exact hpre

/-- `Check.reflectCallDirect_callsAll_vals` の効果の引数の版: 依存列を効果の引数の列 `es` でも具体化し、依存列の行は `es` の範囲にある。 -/
theorem Check.reflectCallDirect_callsAll_vals_effs {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {path : List Nat} {f : FunName} {ts' : List Ty} {es : List Eff}
    {positions : List Nat} {vals : List Val} {a : Ty} {hh : Check.Hints} {tys : List Ty} {fd : FunDecl} {nv' : Nat}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : ConsFieldsNoTVar cons)
    (hread : ConsFieldsReadable cons) (hpar : ∀ τs os, ι.apply (.param 0) τs os = none)
    (hhs : hh.Support q.formation.atoms) (ha : a.Support (· ∈ q.formation.atoms))
    (hv : Check.valsTel q C Γ tys.length (bindParams Γ tys) (liftMany tys.length Φ) path
      vals
      (Tel.shiftV tys.length 0
        (CheckFormation.instTel q.formation (signatureTel fd.names fd.params fd.ret fd.eff) ts' es))
      (hh.ty 0) (hh.eff 0) hh 0 = true)
    (hsub : Check.subtype q (bindParams Γ tys) (liftMany tys.length Φ) hh 0 (hh.ty 0)
      (a.shiftV tys.length 0) = true)
    (hT : (signatureTel fd.names fd.params fd.ret fd.eff).Support (· ∈ q.formation.atoms))
    (has : Ty.SupportList (· ∈ q.formation.atoms) ts') (hasw : ∀ a ∈ ts', ((a.subst ts []).eraseRanges).WF 0 0 nv') (hesp : ∀ e ∈ es, e.Support (· ∈ q.formation.atoms))
    (hnl : fd.params.length ≤ fd.names.length) {nt : Nat}
    (hw : (Ty.dependentFn (signatureTel fd.names fd.params fd.ret fd.eff)).WF 0 nt 0) (hn : nt ≤ ts'.length)
    (hrw : (signatureTel fd.names fd.params fd.ret fd.eff).RowsIn (· < es.length))
    (hps : ∀ a ∈ fd.params, a.ReadPredsAt (fun _ _ => True))
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) {η : ObservationEnvModel} {xsR : List ReflectValue}
    {os : List (Option Observation)}
    (hos : MathMeanings cons ι ηΓ (tys.map (·.subst ts [])) (os))
    (hval : ∀ v ∈ vals,
      ∀ path b g, b.Support (· ∈ q.formation.atoms) → g.Support q.formation.atoms →
      CheckArguments.arg q.formation q.D q.B q.satDec C Γ (os).length (bindParams Γ tys)
        (liftMany tys.length Φ) q.proofSteps path v b g = true →
      MathMeaning cons ι (ηΓ.bindArgs (os)) (b.subst ts [])
        ((v.toTerm?).bind (Term.interpret ι (ηΓ.bindArgs (os)))))
    (heq : ∀ ordered, reflectArgsInOrder fd.params.length positions xsR = some ordered →
      vals.length = positions.length ∧ vals.map (fun v => (v.toTerm?).bind (Term.interpret ι (ηΓ.bindArgs os))) =
        ordered.map (·.1.bind (Term.interpret ι η)))
    (hvs : ∀ v ∈ vals, (v.toTerm?).isSome = true)
    {E : ReflectTermEnv} {sig : ReflectCallSig} (hsig : E.sigOf f = some sig) (hsp : sig.params = fd.params)
    {v : ReflectValue} (hcall : E.call? f ts' positions xsR = some v)
    {L : LogicDefs} (hwf : LogicDefs.reflectWellFormedOk L = true) {d : LogicDef} (hd : L.lookup f = some d)
    (hap : ι.apply = L.standardModel.apply) (hdp : d.params = fd.params.map Ty.eraseRanges)
    (hdr : d.argumentRefinements = ((List.range fd.params.length).zip fd.params).map (fun x : Nat × Ty =>
      Pred.ofConjuncts (x.2.refinementPredicates.map (predBind (argumentRefinementEnv fd.params.length x.1)))))
    (hl : (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)).length = d.tparams)
    (hnaP : ∀ p ∈ fd.params, p.NoTopApp)
    (hτW : ∀ (args : List ErasedTy) (res : ErasedTy),
      Ty.typeArgSorts (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)) =
        (reflectInstSig (ts'.map Ty.erase) args res).resolvedTypeArgs ι) {Q : CallCond}
    {Qr : CallCond} (hQ : ∀ rsig targs, L.CallArgsPre cons ι η f rsig targs → Qr f rsig targs → Q f rsig targs)
    (hQr : ∀ t, v.1 = some t → t.CallsAll Qr)
    (hxs : ∀ x ∈ xsR, ∀ t, x.1 = some t → t.CallsAll Q) :
    ∀ t, v.1 = some t → t.CallsAll Q :=
  Check.reflectCallDirect_callsAll_vals_rng hr hD hcons hread hpar hhs ha hv hsub hT has hasw hesp hnl hw hn hrw hps
    (List.map_id _).symm rfl (fun _ _ _ _ => Iff.rfl) (fun _ h => h) (Tel.signatureTel_param_wf hw hnl) hη hΦ hos hval
    heq hvs hsig hsp hcall hwf hd hap hdp hdr hl hnaP hτW hQ hQr hxs

/-- `Check.reflectCallDirect_callsAll` の、依存列の検査の値の列を一般にした形。 -/
theorem Check.reflectCallDirect_callsAll_vals {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {path : List Nat} {f : FunName} {ts' : List Ty}
    {positions : List Nat} {vals : List Val} {a : Ty} {hh : Check.Hints} {tys : List Ty} {fd : FunDecl} {nv' : Nat}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : ConsFieldsNoTVar cons)
    (hread : ConsFieldsReadable cons) (hpar : ∀ τs os, ι.apply (.param 0) τs os = none)
    (hhs : hh.Support q.formation.atoms) (ha : a.Support (· ∈ q.formation.atoms))
    (hv : Check.valsTel q C Γ tys.length (bindParams Γ tys) (liftMany tys.length Φ) path
      vals
      (Tel.shiftV tys.length 0
        (CheckFormation.instTel q.formation (signatureTel fd.names fd.params fd.ret fd.eff) ts' []))
      (hh.ty 0) (hh.eff 0) hh 0 = true)
    (hsub : Check.subtype q (bindParams Γ tys) (liftMany tys.length Φ) hh 0 (hh.ty 0)
      (a.shiftV tys.length 0) = true)
    (hT : (signatureTel fd.names fd.params fd.ret fd.eff).Support (· ∈ q.formation.atoms))
    (has : Ty.SupportList (· ∈ q.formation.atoms) ts') (hasw : ∀ a ∈ ts', ((a.subst ts []).eraseRanges).WF 0 0 nv')
    (hnl : fd.params.length ≤ fd.names.length) {nt : Nat}
    (hw : (Ty.dependentFn (signatureTel fd.names fd.params fd.ret fd.eff)).WF 0 nt 0) (hn : nt ≤ ts'.length)
    (hrw : (signatureTel fd.names fd.params fd.ret fd.eff).RowsIn (· < 0))
    (hps : ∀ a ∈ fd.params, a.ReadPredsAt (fun _ _ => True))
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) {η : ObservationEnvModel} {xsR : List ReflectValue}
    {os : List (Option Observation)}
    (hos : MathMeanings cons ι ηΓ (tys.map (·.subst ts [])) (os))
    (hval : ∀ v ∈ vals,
      ∀ path b g, b.Support (· ∈ q.formation.atoms) → g.Support q.formation.atoms →
      CheckArguments.arg q.formation q.D q.B q.satDec C Γ (os).length (bindParams Γ tys)
        (liftMany tys.length Φ) q.proofSteps path v b g = true →
      MathMeaning cons ι (ηΓ.bindArgs (os)) (b.subst ts [])
        ((v.toTerm?).bind (Term.interpret ι (ηΓ.bindArgs (os)))))
    (heq : ∀ ordered, reflectArgsInOrder fd.params.length positions xsR = some ordered →
      vals.length = positions.length ∧ vals.map (fun v => (v.toTerm?).bind (Term.interpret ι (ηΓ.bindArgs os))) =
        ordered.map (·.1.bind (Term.interpret ι η)))
    (hvs : ∀ v ∈ vals, (v.toTerm?).isSome = true)
    {E : ReflectTermEnv} {sig : ReflectCallSig} (hsig : E.sigOf f = some sig) (hsp : sig.params = fd.params)
    {v : ReflectValue} (hcall : E.call? f ts' positions xsR = some v)
    {L : LogicDefs} (hwf : LogicDefs.reflectWellFormedOk L = true) {d : LogicDef} (hd : L.lookup f = some d)
    (hap : ι.apply = L.standardModel.apply) (hdp : d.params = fd.params.map Ty.eraseRanges)
    (hdr : d.argumentRefinements = ((List.range fd.params.length).zip fd.params).map (fun x : Nat × Ty =>
      Pred.ofConjuncts (x.2.refinementPredicates.map (predBind (argumentRefinementEnv fd.params.length x.1)))))
    (hl : (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)).length = d.tparams)
    (hnaP : ∀ p ∈ fd.params, p.NoTopApp)
    (hτW : ∀ (args : List ErasedTy) (res : ErasedTy),
      Ty.typeArgSorts (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)) =
        (reflectInstSig (ts'.map Ty.erase) args res).resolvedTypeArgs ι) {Q : CallCond}
    {Qr : CallCond} (hQ : ∀ rsig targs, L.CallArgsPre cons ι η f rsig targs → Qr f rsig targs → Q f rsig targs)
    (hQr : ∀ t, v.1 = some t → t.CallsAll Qr)
    (hxs : ∀ x ∈ xsR, ∀ t, x.1 = some t → t.CallsAll Q) :
    ∀ t, v.1 = some t → t.CallsAll Q :=
  Check.reflectCallDirect_callsAll_vals_effs hr hD hcons hread hpar hhs ha hv hsub hT has hasw (by simp) hnl hw hn hrw
    hps hη hΦ hos hval heq hvs hsig hsp hcall hwf hd hap hdp hdr hl hnaP hτW hQ hQr hxs

/-- 直接の呼出しの規則で `@reflect` の関数を呼ぶ式の写しの項の呼出しの条件: 写しの引数の項が条件 `Q` を満たし、写しの
適用の項が別の条件 `Qr` を満たし（`hQr`）、呼ばれる側の前提（`LogicDefs.CallArgsPre`）と `Qr` が `Q` を導くなら、写しの
適用の項も `Q` を満たす。呼ばれる側の前提は、検査から出す（`Check.reflectCallDirect_math`）。本体の意味の導出では、`Q` を
呼ばれる側の前提と読む位置の同じ成分の呼出しの対応（`LogicDefs.CallCovered`）の連言にし、`Qr` を後者にする。 -/
theorem Check.reflectCallDirect_callsAll {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {path : List Nat} {f : FunName} {ts' : List Ty}
    {positions : List Nat} {args : Exprs} {a : Ty} {hh : Check.Hints} {tys : List Ty} {fd : FunDecl} {nv' : Nat}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : ConsFieldsNoTVar cons)
    (hread : ConsFieldsReadable cons) (hpar : ∀ τs os, ι.apply (.param 0) τs os = none)
    (hhs : hh.Support q.formation.atoms) (ha : a.Support (· ∈ q.formation.atoms))
    (hv : Check.valsTel q C Γ tys.length (bindParams Γ tys) (liftMany tys.length Φ) path
      (recordFields positions.length positions (argValues tys.length args.argPlan) (.const .unit))
      (Tel.shiftV tys.length 0
        (CheckFormation.instTel q.formation (signatureTel fd.names fd.params fd.ret fd.eff) ts' []))
      (hh.ty 0) (hh.eff 0) hh 0 = true)
    (hsub : Check.subtype q (bindParams Γ tys) (liftMany tys.length Φ) hh 0 (hh.ty 0)
      (a.shiftV tys.length 0) = true)
    (hT : (signatureTel fd.names fd.params fd.ret fd.eff).Support (· ∈ q.formation.atoms))
    (has : Ty.SupportList (· ∈ q.formation.atoms) ts') (hasw : ∀ a ∈ ts', ((a.subst ts []).eraseRanges).WF 0 0 nv')
    (hnl : fd.params.length ≤ fd.names.length) {nt : Nat}
    (hw : (Ty.dependentFn (signatureTel fd.names fd.params fd.ret fd.eff)).WF 0 nt 0) (hn : nt ≤ ts'.length)
    (hrw : (signatureTel fd.names fd.params fd.ret fd.eff).RowsIn (· < 0))
    (hps : ∀ a ∈ fd.params, a.ReadPredsAt (fun _ _ => True))
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) {η : ObservationEnvModel} {xsR : List ReflectValue}
    (hX : ArgValuesAgree ι η ηΓ args xsR)
    (hos : MathMeanings cons ι ηΓ (tys.map (·.subst ts [])) (argObs ι η args xsR))
    (hval : ∀ v ∈ recordFields positions.length positions (argValues tys.length args.argPlan) (.const .unit),
      ∀ path b g, b.Support (· ∈ q.formation.atoms) → g.Support q.formation.atoms →
      CheckArguments.arg q.formation q.D q.B q.satDec C Γ (argObs ι η args xsR).length (bindParams Γ tys)
        (liftMany tys.length Φ) q.proofSteps path v b g = true →
      MathMeaning cons ι (ηΓ.bindArgs (argObs ι η args xsR)) (b.subst ts [])
        ((v.toTerm?).bind (Term.interpret ι (ηΓ.bindArgs (argObs ι η args xsR)))))
    {E : ReflectTermEnv} {sig : ReflectCallSig} (hsig : E.sigOf f = some sig) (hsp : sig.params = fd.params)
    {v : ReflectValue} (hcall : E.call? f ts' positions xsR = some v)
    {L : LogicDefs} (hwf : LogicDefs.reflectWellFormedOk L = true) {d : LogicDef} (hd : L.lookup f = some d)
    (hap : ι.apply = L.standardModel.apply) (hdp : d.params = fd.params.map Ty.eraseRanges)
    (hdr : d.argumentRefinements = ((List.range fd.params.length).zip fd.params).map (fun x : Nat × Ty =>
      Pred.ofConjuncts (x.2.refinementPredicates.map (predBind (argumentRefinementEnv fd.params.length x.1)))))
    (hl : (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)).length = d.tparams)
    (hnaP : ∀ p ∈ fd.params, p.NoTopApp)
    (hτW : ∀ (args : List ErasedTy) (res : ErasedTy),
      Ty.typeArgSorts (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)) =
        (reflectInstSig (ts'.map Ty.erase) args res).resolvedTypeArgs ι) {Q : CallCond}
    {Qr : CallCond} (hQ : ∀ rsig targs, L.CallArgsPre cons ι η f rsig targs → Qr f rsig targs → Q f rsig targs)
    (hQr : ∀ t, v.1 = some t → t.CallsAll Qr)
    (hxs : ∀ x ∈ xsR, ∀ t, x.1 = some t → t.CallsAll Q) :
    ∀ t, v.1 = some t → t.CallsAll Q := by
  have hol : (argObs ι η args xsR).length = tys.length := by simpa using hos.length_eq
  refine Check.reflectCallDirect_callsAll_vals hr hD hcons hread hpar hhs ha hv hsub hT has hasw hnl hw hn hrw hps hη hΦ
    hos hval (fun ordered hord => ⟨by simp [recordFields], ?_⟩) (recordFields_argValues_toTerm_isSome _ _ _ args)
    hsig hsp hcall hwf hd hap hdp hdr hl hnaP hτW hQ hQr hxs
  have heq := recordFields_argValues_interpret hX hord
  rwa [hol] at heq

/-- 子の場合の列の直積から節点の項を作る段の意味（呼出しの条件を、子の値の意味の下で示す形）: 子の場合の列が意味を満たし、
guard が真の組（`reflectProduct` の組）で子の値が意味を満たすとき、作った項が、子の項の呼出しの条件から呼出しの条件を満たし、値の条件 `M` を
満たせば、節点の場合の列は意味を満たす（`reflectCombine_meaning` の `hbc` を、子の値の意味の下で求める形）。 -/
theorem reflectCombine_meaning_of_guarded {ι : SymbolModel} {η : ObservationEnvModel} {Q : CallCond}
    {M : Option Observation → Prop} {children : List (List ReflectSlotCase)} {Ms : List (Option Observation → Prop)}
    {build : List ReflectValue → Option ReflectValue} {cs : List ReflectSlotCase}
    (hcs : ListForall₂ (fun cs M => ReflectCasesMeaning ι η Q M cs) children Ms)
    (hb : ∀ g xs v, (g, xs) ∈ reflectProduct children → g.interpret ι η = true →
      ListForall₂ (fun (x : ReflectValue) (M' : Option Observation → Prop) => M' (x.1.bind (Term.interpret ι η)))
        xs Ms →
      build xs = some v →
      ((∀ x ∈ xs, ∀ t, x.1 = some t → t.CallsAll Q) → ∀ t, v.1 = some t → t.CallsAll Q) ∧
      M (v.1.bind (Term.interpret ι η)) ∧
        ((v.2 == ErasedTy.sort .boolean) = true → ∀ t, v.1 = some t → ∃ b, t.interpret ι η = some (.boolean b)))
    (h : reflectCombine children build = some cs) : ReflectCasesMeaning ι η Q M cs := by
  have hp := reflectProduct_meaning hcs
  have hprod := reflectProduct_callsAll children (forall₂_casesCallsAll hcs)
  have hcall : ReflectCasesCallsAll ι η Q cs :=
    reflectCombineProd_callsAll hprod
      (fun g xs v hx hg hxs hv => (hb g xs v hx hg (hp.2 (g, xs) hx hg) hv).1 hxs) h
  exact reflectCombineProd_meaning hcall hp.1 (fun g xs v hx hg hv => (hb g xs v hx hg (hp.2 (g, xs) hx hg) hv).2) h

/-- `@reflect` の関数の呼出しの写しの値の型が真偽値なら、写しの項の解釈は真偽値である（結果の型の位置の sort へそろえる）。 -/
theorem ReflectTermEnv.call?_boolean {E : ReflectTermEnv} {fn : FunName} {ts : List Ty} {positions : List Nat}
    {xs : List ReflectValue} {v : ReflectValue} (h : E.call? fn ts positions xs = some v) (ι : SymbolModel)
    (η : ObservationEnvModel) :
    (v.2 == ErasedTy.sort .boolean) = true → ∀ t, v.1 = some t → ∃ b, t.interpret ι η = some (.boolean b) := by
  obtain ⟨sig, ordered, want, res, -, -, -, -, -, -, rfl⟩ := ReflectTermEnv.call?_app_fits h
  intro hb t ht
  cases ht
  have hres : res = .sort .boolean := by simpa using hb
  subst hres
  rw [reflectCall_app_interpret]
  exact alignTo_boolean _

/-- 連言の写しの読む位置の呼出しの条件から、左が真のとき、右の述語の読む位置の呼出しの条件を取り出す（右が真偽の定数で
ない場合）。 -/
theorem reflectAnd_callsAll_right {ι : SymbolModel} {η : ObservationEnvModel} {Q : CallCond} {p q : Pred}
    (h : (reflectAnd p q).CallsAll ι η Q) (hp : p.interpret ι η = true) (hq : q ≠ .truth) (hqf : q ≠ .falsity) :
    q.CallsAll ι η Q := by
  unfold reflectAnd at h
  split at h
  · exact h
  · exact absurd rfl hq
  · simp [Pred.interpret, Pred.atomValue] at hp
  · exact absurd rfl hqf
  · simp only [Pred.CallsAll] at h
    exact h.2 hp

/-- 左が真の連言の写しは偽の定数でない（右が偽の定数でない場合）。 -/
theorem reflectAnd_ne_falsity {ι : SymbolModel} {η : ObservationEnvModel} {p q : Pred} (hp : p.interpret ι η = true)
    (hqf : q ≠ .falsity) : reflectAnd p q ≠ .falsity := by
  unfold reflectAnd
  split
  · exact hqf
  · rintro rfl
    simp [Pred.interpret, Pred.atomValue] at hp
  · simp [Pred.interpret, Pred.atomValue] at hp
  · exact absurd rfl hqf
  · exact fun h => Pred.noConfusion h

/-- 直積の組から作る写しの場合の列が読む位置の呼出しの条件を満たせば、guard が真の組から作った値の項も条件を満たす。 -/
theorem reflectCombineProd_term_callsAll {ι : SymbolModel} {η : ObservationEnvModel} {Q : CallCond}
    {prod : List (Pred × List ReflectValue)} {build : List ReflectValue → Option ReflectValue}
    {cs : List ReflectSlotCase} (h : reflectCombineProd prod build = some cs) (hc : ReflectCasesCallsAll ι η Q cs)
    {g : Pred} {xs : List ReflectValue} {v : ReflectValue} (hx : (g, xs) ∈ prod) (hg : g.interpret ι η = true)
    (hb : build xs = some v) : ∀ t, v.1 = some t → t.CallsAll Q := by
  unfold reflectCombineProd at h
  obtain ⟨ls, hls, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨l, hl, hl'⟩ := mapM_some_of_mem hls (g, xs) hx
  simp only [hb, Option.map_some, Option.some.injEq] at hl'
  have hcl : ∀ c ∈ reflectTermCases g v, c.1.CallsAll ι η Q ∧
      (c.1.interpret ι η = true → ∀ t, c.2.1 = some t → t.CallsAll Q) :=
    fun c hc' => hc c (List.mem_flatten.mpr ⟨l, hl, hl' ▸ hc'⟩)
  intro t ht
  obtain ⟨t0, a⟩ := v
  simp only at ht
  subst ht
  by_cases hbool : (a == ErasedTy.sort .boolean) = true
  · simp only [reflectTermCases, hbool, ↓reduceIte] at hcl
    unfold reflectBoolAtom at hcl
    split at hcl
    · simp [Term.CallsAll]
    · simp [Term.CallsAll]
    · have hne := reflectAnd_ne_falsity (q := .compare .boolean .eq t (.boolean true)) hg (fun h => Pred.noConfusion h)
      have hmem : (reflectAnd g (.compare .boolean .eq t (.boolean true)), some (Term.boolean true),
          ErasedTy.sort .boolean) ∈ reflectPredCases g (.compare .boolean .eq t (.boolean true)) := by
        unfold reflectPredCases reflectLive
        refine List.mem_filter.mpr ⟨List.mem_cons_self, ?_⟩
        revert hne
        generalize reflectAnd g (.compare .boolean .eq t (.boolean true)) = r
        intro hne
        cases r <;> simp_all
      have h1 := reflectAnd_callsAll_right (hcl _ hmem).1 hg (fun h => Pred.noConfusion h)
        (fun h => Pred.noConfusion h)
      simp only [Pred.CallsAll, Pred.atomCallsAll] at h1
      exact h1.1
  · simp only [reflectTermCases, hbool, Bool.false_eq_true, ↓reduceIte] at hcl
    exact (hcl _ List.mem_cons_self).2 hg t rfl

/-- `Check.reflectCallDirect_cases_meaning_vals_effs` の範囲の引数の版: 依存列の仮引数の型の列 `ps₀` と結果の型 `r₀` を、宣言の型の列と結果の型を写像 `g₀` で写した
ものとして別に取る。`g₀` は型引数を代入した型の数学の意味と読む位置の条件を保ち、宣言の仮引数の型は整形式である。 -/
theorem Check.reflectCallDirect_cases_meaning_vals_rng {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred}
    {path : List Nat} {f : FunName} {ts' : List Ty} {es : List Eff} {positions : List Nat} {vals : List Val} {a : Ty}
    {hh : Check.Hints} {tys : List Ty} {fd : FunDecl} {ps₀ : List Ty} {r₀ : Ty} {e₀ : Eff} {g₀ : Ty → Ty} {nr₀ nt₀ : Nat} {nv' : Nat}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : ConsFieldsNoTVar cons)
    (hread : ConsFieldsReadable cons) (hpar : ∀ τs os, ι.apply (.param 0) τs os = none)
    (hhs : hh.Support q.formation.atoms) (ha : a.Support (· ∈ q.formation.atoms))
    (hv : Check.valsTel q C Γ tys.length (bindParams Γ tys) (liftMany tys.length Φ) path
      vals
      (Tel.shiftV tys.length 0
        (CheckFormation.instTel q.formation (signatureTel fd.names ps₀ r₀ e₀) ts' es))
      (hh.ty 0) (hh.eff 0) hh 0 = true)
    (hsub : Check.subtype q (bindParams Γ tys) (liftMany tys.length Φ) hh 0 (hh.ty 0)
      (a.shiftV tys.length 0) = true)
    (hT : (signatureTel fd.names ps₀ r₀ e₀).Support (· ∈ q.formation.atoms))
    (has : Ty.SupportList (· ∈ q.formation.atoms) ts') (hasw : ∀ a ∈ ts', ((a.subst ts []).eraseRanges).WF 0 0 nv') (hesp : ∀ e ∈ es, e.Support (· ∈ q.formation.atoms))
    (hnl : ps₀.length ≤ fd.names.length) {nt : Nat}
    (hw : (Ty.dependentFn (signatureTel fd.names ps₀ r₀ e₀)).WF 0 nt 0) (hn : nt ≤ ts'.length)
    (hrw : (signatureTel fd.names ps₀ r₀ e₀).RowsIn (· < es.length))
    (hps : ∀ a ∈ fd.params, a.ReadPredsAt (fun _ _ => True))
    (hgP : ps₀ = fd.params.map g₀) (hgr : r₀ = g₀ fd.ret)
    (hgM : ∀ (η' : ObservationEnvModel) (W : List Ty) (b : Ty) (o : Option Observation),
      MathMeaning cons ι η' ((g₀ b).subst W []) o ↔ MathMeaning cons ι η' (b.subst W []) o)
    (hgR : ∀ b : Ty, b.ReadPredsAt (fun _ _ => True) → (g₀ b).ReadPredsAt (fun _ _ => True))
    (hgW : ∀ (i : Nat) (b : Ty), fd.params[i]? = some b → b.WF nr₀ nt₀ i)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) {η : ObservationEnvModel}
    {Q : CallCond} {children : List (List ReflectSlotCase)} {Ms : List (Option Observation → Prop)}
    (hcs : ListForall₂ (fun cs M => ReflectCasesMeaning ι η Q M cs) children Ms)
    (hagree : ∀ xsR : List ReflectValue,
      ListForall₂ (fun (x : ReflectValue) (M' : Option Observation → Prop) => M' (x.1.bind (Term.interpret ι η))) xsR Ms →
      ∃ os : List (Option Observation), MathMeanings cons ι ηΓ (tys.map (·.subst ts [])) os ∧
        (∀ v ∈ vals, ∀ path b g, b.Support (· ∈ q.formation.atoms) → g.Support q.formation.atoms →
          CheckArguments.arg q.formation q.D q.B q.satDec C Γ os.length (bindParams Γ tys)
            (liftMany tys.length Φ) q.proofSteps path v b g = true →
          MathMeaning cons ι (ηΓ.bindArgs os) (b.subst ts [])
            ((v.toTerm?).bind (Term.interpret ι (ηΓ.bindArgs os)))) ∧
        (∀ ordered, reflectArgsInOrder fd.params.length positions xsR = some ordered →
          vals.length = positions.length ∧ vals.map (fun v => (v.toTerm?).bind (Term.interpret ι (ηΓ.bindArgs os))) =
            ordered.map (·.1.bind (Term.interpret ι η))))
    (hvs : ∀ v ∈ vals, (v.toTerm?).isSome = true)
    {E : ReflectTermEnv} {sig : ReflectCallSig} (hsig : E.sigOf f = some sig) (hsp : sig.params = fd.params)
    (hsr : sig.ret = fd.ret) {cs : List ReflectSlotCase}
    (hcomb : reflectCombine children (E.call? f ts' positions) = some cs)
    {L : LogicDefs} (hwf : LogicDefs.reflectWellFormedOk L = true) {d : LogicDef} (hd : L.lookup f = some d)
    (hap : ι.apply = L.standardModel.apply) (hdp : d.params = fd.params.map Ty.eraseRanges) (hdret : d.ret = fd.ret.eraseRanges)
    (hdr : d.argumentRefinements = ((List.range fd.params.length).zip fd.params).map (fun x : Nat × Ty =>
      Pred.ofConjuncts (x.2.refinementPredicates.map (predBind (argumentRefinementEnv fd.params.length x.1)))))
    (hl : (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)).length = d.tparams)
    (hnaP : ∀ p ∈ fd.params, p.NoTopApp) (hnaR : d.ret.NoTopApp)
    (hptR : ∀ i, d.ret.reflectSlot = .tvar i → i < ts'.length)
    (hτW : ∀ (args : List ErasedTy) (res : ErasedTy),
      Ty.typeArgSorts (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)) =
        (reflectInstSig (ts'.map Ty.erase) args res).resolvedTypeArgs ι)
    (hf : fd.ret.ReadPredsAt (fun _ _ => True)) (hrr : d.ret.ReadPredsAt (fun _ _ => True))
    {Qr : CallCond} (hQ : ∀ rsig targs, L.CallArgsPre cons ι η f rsig targs → Qr f rsig targs → Q f rsig targs)
    {nr nt₂ : Nat} (hretw : d.ret.WF nr nt₂ fd.params.length)
    (hcov : ReflectCasesCallsAll ι η Qr cs)
    (hres : ∀ (s : SymbolSig) (args' : List (Option Term)), Qr f s args' → ∀ ts'' : List Ty,
      Ty.typeArgSorts ts'' = s.resolvedTypeArgs ι →
      L.ResultHoldsAt cons L.standardModel f ts'' (symArgs ι η s.arguments args'))
    (hdecl : ∀ (us : List (Option Observation)) w, MathMeaning cons ι (ηΓ.bindArgs us)
        (d.ret.subst (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)) []) w →
      MathMeaning cons ι (ηΓ.bindArgs us)
        (fd.ret.subst (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)) []) w) :
    ReflectCasesMeaning ι η Q (MathMeaning cons ι ηΓ (a.subst ts [])) cs := by
  refine reflectCombine_meaning_of_guarded hcs (fun g xsR v hx hg hm hcall => ?_) hcomb
  obtain ⟨os, hos, hval, heq⟩ := hagree xsR hm
  refine ⟨fun hxs => Check.reflectCallDirect_callsAll_vals_rng hr hD hcons hread hpar hhs ha hv hsub hT has hasw hesp hnl
    hw hn hrw hps hgP hgr hgM hgR hgW hη hΦ hos hval heq hvs hsig hsp hcall hwf hd hap hdp hdr hl hnaP hτW hQ
    (reflectCombineProd_term_callsAll hcomb hcov hx hg hcall) hxs, ?_,
    ReflectTermEnv.call?_boolean hcall ι η⟩
  refine Check.reflectCallDirect_value_math_vals_rng hr hD hcons hread hpar hhs ha hv hsub hT has hasw hesp hnl hw hn hrw
    hps hgP hgr hgM hgR hgW hη hΦ hos hval heq hvs hsig hsp hsr hcall hwf hd hap hdp hdret hdr hl hnaP hnaR hptR hτW hf hrr hretw
    (fun s args' hv1 => ?_) hdecl
  have htc := reflectCombineProd_term_callsAll hcomb hcov hx hg hcall _ hv1
  simp only [Term.CallsAll] at htc
  obtain ⟨sig', ordered, want, res, -, -, -, -, hvv⟩ := ReflectTermEnv.call?_app hcall
  rw [hvv] at hv1
  simp only [Option.some.injEq, Term.app.injEq] at hv1
  obtain ⟨-, rfl, rfl⟩ := hv1
  exact hres _ _ htc.2 _ (by rw [Ty.typeArgSorts_closeSigs]; exact hτW want res)

/-- `Check.reflectCallDirect_cases_meaning_vals` の効果の引数の版: 依存列を効果の引数の列 `es` でも具体化し、依存列の行は `es` の範囲にある。 -/
theorem Check.reflectCallDirect_cases_meaning_vals_effs {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred}
    {path : List Nat} {f : FunName} {ts' : List Ty} {es : List Eff} {positions : List Nat} {vals : List Val} {a : Ty}
    {hh : Check.Hints} {tys : List Ty} {fd : FunDecl} {nv' : Nat}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : ConsFieldsNoTVar cons)
    (hread : ConsFieldsReadable cons) (hpar : ∀ τs os, ι.apply (.param 0) τs os = none)
    (hhs : hh.Support q.formation.atoms) (ha : a.Support (· ∈ q.formation.atoms))
    (hv : Check.valsTel q C Γ tys.length (bindParams Γ tys) (liftMany tys.length Φ) path
      vals
      (Tel.shiftV tys.length 0
        (CheckFormation.instTel q.formation (signatureTel fd.names fd.params fd.ret fd.eff) ts' es))
      (hh.ty 0) (hh.eff 0) hh 0 = true)
    (hsub : Check.subtype q (bindParams Γ tys) (liftMany tys.length Φ) hh 0 (hh.ty 0)
      (a.shiftV tys.length 0) = true)
    (hT : (signatureTel fd.names fd.params fd.ret fd.eff).Support (· ∈ q.formation.atoms))
    (has : Ty.SupportList (· ∈ q.formation.atoms) ts') (hasw : ∀ a ∈ ts', ((a.subst ts []).eraseRanges).WF 0 0 nv') (hesp : ∀ e ∈ es, e.Support (· ∈ q.formation.atoms))
    (hnl : fd.params.length ≤ fd.names.length) {nt : Nat}
    (hw : (Ty.dependentFn (signatureTel fd.names fd.params fd.ret fd.eff)).WF 0 nt 0) (hn : nt ≤ ts'.length)
    (hrw : (signatureTel fd.names fd.params fd.ret fd.eff).RowsIn (· < es.length))
    (hps : ∀ a ∈ fd.params, a.ReadPredsAt (fun _ _ => True))
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) {η : ObservationEnvModel}
    {Q : CallCond} {children : List (List ReflectSlotCase)} {Ms : List (Option Observation → Prop)}
    (hcs : ListForall₂ (fun cs M => ReflectCasesMeaning ι η Q M cs) children Ms)
    (hagree : ∀ xsR : List ReflectValue,
      ListForall₂ (fun (x : ReflectValue) (M' : Option Observation → Prop) => M' (x.1.bind (Term.interpret ι η))) xsR Ms →
      ∃ os : List (Option Observation), MathMeanings cons ι ηΓ (tys.map (·.subst ts [])) os ∧
        (∀ v ∈ vals, ∀ path b g, b.Support (· ∈ q.formation.atoms) → g.Support q.formation.atoms →
          CheckArguments.arg q.formation q.D q.B q.satDec C Γ os.length (bindParams Γ tys)
            (liftMany tys.length Φ) q.proofSteps path v b g = true →
          MathMeaning cons ι (ηΓ.bindArgs os) (b.subst ts [])
            ((v.toTerm?).bind (Term.interpret ι (ηΓ.bindArgs os)))) ∧
        (∀ ordered, reflectArgsInOrder fd.params.length positions xsR = some ordered →
          vals.length = positions.length ∧ vals.map (fun v => (v.toTerm?).bind (Term.interpret ι (ηΓ.bindArgs os))) =
            ordered.map (·.1.bind (Term.interpret ι η))))
    (hvs : ∀ v ∈ vals, (v.toTerm?).isSome = true)
    {E : ReflectTermEnv} {sig : ReflectCallSig} (hsig : E.sigOf f = some sig) (hsp : sig.params = fd.params)
    (hsr : sig.ret = fd.ret) {cs : List ReflectSlotCase}
    (hcomb : reflectCombine children (E.call? f ts' positions) = some cs)
    {L : LogicDefs} (hwf : LogicDefs.reflectWellFormedOk L = true) {d : LogicDef} (hd : L.lookup f = some d)
    (hap : ι.apply = L.standardModel.apply) (hdp : d.params = fd.params.map Ty.eraseRanges) (hdret : d.ret = fd.ret.eraseRanges)
    (hdr : d.argumentRefinements = ((List.range fd.params.length).zip fd.params).map (fun x : Nat × Ty =>
      Pred.ofConjuncts (x.2.refinementPredicates.map (predBind (argumentRefinementEnv fd.params.length x.1)))))
    (hl : (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)).length = d.tparams)
    (hnaP : ∀ p ∈ fd.params, p.NoTopApp) (hnaR : d.ret.NoTopApp)
    (hptR : ∀ i, d.ret.reflectSlot = .tvar i → i < ts'.length)
    (hτW : ∀ (args : List ErasedTy) (res : ErasedTy),
      Ty.typeArgSorts (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)) =
        (reflectInstSig (ts'.map Ty.erase) args res).resolvedTypeArgs ι)
    (hf : fd.ret.ReadPredsAt (fun _ _ => True)) (hrr : d.ret.ReadPredsAt (fun _ _ => True))
    {Qr : CallCond} (hQ : ∀ rsig targs, L.CallArgsPre cons ι η f rsig targs → Qr f rsig targs → Q f rsig targs)
    {nr nt₂ : Nat} (hretw : d.ret.WF nr nt₂ fd.params.length)
    (hcov : ReflectCasesCallsAll ι η Qr cs)
    (hres : ∀ (s : SymbolSig) (args' : List (Option Term)), Qr f s args' → ∀ ts'' : List Ty,
      Ty.typeArgSorts ts'' = s.resolvedTypeArgs ι →
      L.ResultHoldsAt cons L.standardModel f ts'' (symArgs ι η s.arguments args'))
    (hdecl : ∀ (us : List (Option Observation)) w, MathMeaning cons ι (ηΓ.bindArgs us)
        (d.ret.subst (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)) []) w →
      MathMeaning cons ι (ηΓ.bindArgs us)
        (fd.ret.subst (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)) []) w) :
    ReflectCasesMeaning ι η Q (MathMeaning cons ι ηΓ (a.subst ts [])) cs :=
  Check.reflectCallDirect_cases_meaning_vals_rng hr hD hcons hread hpar hhs ha hv hsub hT has hasw hesp hnl hw hn hrw
    hps (List.map_id _).symm rfl (fun _ _ _ _ => Iff.rfl) (fun _ h => h) (Tel.signatureTel_param_wf hw hnl) hη hΦ hcs
    hagree hvs hsig hsp hsr hcomb hwf hd hap hdp hdret hdr hl hnaP hnaR hptR hτW hf hrr hQ hretw hcov hres hdecl

/-- `Check.reflectCallDirect_cases_meaning` の、依存列の検査の値の列を一般にした形: 子の場合の列の意味の列 `Ms` を満たす写しの
値の列ごとに、仮引数の束縛の観測の列と、値の列の意味と、値の列の解釈の対応が得られれば（`hagree`）、呼出しの写しの場合の列は
意味を満たす。 -/
theorem Check.reflectCallDirect_cases_meaning_vals {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred}
    {path : List Nat} {f : FunName} {ts' : List Ty} {positions : List Nat} {vals : List Val} {a : Ty}
    {hh : Check.Hints} {tys : List Ty} {fd : FunDecl} {nv' : Nat}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : ConsFieldsNoTVar cons)
    (hread : ConsFieldsReadable cons) (hpar : ∀ τs os, ι.apply (.param 0) τs os = none)
    (hhs : hh.Support q.formation.atoms) (ha : a.Support (· ∈ q.formation.atoms))
    (hv : Check.valsTel q C Γ tys.length (bindParams Γ tys) (liftMany tys.length Φ) path
      vals
      (Tel.shiftV tys.length 0
        (CheckFormation.instTel q.formation (signatureTel fd.names fd.params fd.ret fd.eff) ts' []))
      (hh.ty 0) (hh.eff 0) hh 0 = true)
    (hsub : Check.subtype q (bindParams Γ tys) (liftMany tys.length Φ) hh 0 (hh.ty 0)
      (a.shiftV tys.length 0) = true)
    (hT : (signatureTel fd.names fd.params fd.ret fd.eff).Support (· ∈ q.formation.atoms))
    (has : Ty.SupportList (· ∈ q.formation.atoms) ts') (hasw : ∀ a ∈ ts', ((a.subst ts []).eraseRanges).WF 0 0 nv')
    (hnl : fd.params.length ≤ fd.names.length) {nt : Nat}
    (hw : (Ty.dependentFn (signatureTel fd.names fd.params fd.ret fd.eff)).WF 0 nt 0) (hn : nt ≤ ts'.length)
    (hrw : (signatureTel fd.names fd.params fd.ret fd.eff).RowsIn (· < 0))
    (hps : ∀ a ∈ fd.params, a.ReadPredsAt (fun _ _ => True))
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) {η : ObservationEnvModel}
    {Q : CallCond} {children : List (List ReflectSlotCase)} {Ms : List (Option Observation → Prop)}
    (hcs : ListForall₂ (fun cs M => ReflectCasesMeaning ι η Q M cs) children Ms)
    (hagree : ∀ xsR : List ReflectValue,
      ListForall₂ (fun (x : ReflectValue) (M' : Option Observation → Prop) => M' (x.1.bind (Term.interpret ι η))) xsR Ms →
      ∃ os : List (Option Observation), MathMeanings cons ι ηΓ (tys.map (·.subst ts [])) os ∧
        (∀ v ∈ vals, ∀ path b g, b.Support (· ∈ q.formation.atoms) → g.Support q.formation.atoms →
          CheckArguments.arg q.formation q.D q.B q.satDec C Γ os.length (bindParams Γ tys)
            (liftMany tys.length Φ) q.proofSteps path v b g = true →
          MathMeaning cons ι (ηΓ.bindArgs os) (b.subst ts [])
            ((v.toTerm?).bind (Term.interpret ι (ηΓ.bindArgs os)))) ∧
        (∀ ordered, reflectArgsInOrder fd.params.length positions xsR = some ordered →
          vals.length = positions.length ∧ vals.map (fun v => (v.toTerm?).bind (Term.interpret ι (ηΓ.bindArgs os))) =
            ordered.map (·.1.bind (Term.interpret ι η))))
    (hvs : ∀ v ∈ vals, (v.toTerm?).isSome = true)
    {E : ReflectTermEnv} {sig : ReflectCallSig} (hsig : E.sigOf f = some sig) (hsp : sig.params = fd.params)
    (hsr : sig.ret = fd.ret) {cs : List ReflectSlotCase}
    (hcomb : reflectCombine children (E.call? f ts' positions) = some cs)
    {L : LogicDefs} (hwf : LogicDefs.reflectWellFormedOk L = true) {d : LogicDef} (hd : L.lookup f = some d)
    (hap : ι.apply = L.standardModel.apply) (hdp : d.params = fd.params.map Ty.eraseRanges) (hdret : d.ret = fd.ret.eraseRanges)
    (hdr : d.argumentRefinements = ((List.range fd.params.length).zip fd.params).map (fun x : Nat × Ty =>
      Pred.ofConjuncts (x.2.refinementPredicates.map (predBind (argumentRefinementEnv fd.params.length x.1)))))
    (hl : (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)).length = d.tparams)
    (hnaP : ∀ p ∈ fd.params, p.NoTopApp) (hnaR : d.ret.NoTopApp)
    (hptR : ∀ i, d.ret.reflectSlot = .tvar i → i < ts'.length)
    (hτW : ∀ (args : List ErasedTy) (res : ErasedTy),
      Ty.typeArgSorts (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)) =
        (reflectInstSig (ts'.map Ty.erase) args res).resolvedTypeArgs ι)
    (hf : fd.ret.ReadPredsAt (fun _ _ => True)) (hrr : d.ret.ReadPredsAt (fun _ _ => True))
    {Qr : CallCond} (hQ : ∀ rsig targs, L.CallArgsPre cons ι η f rsig targs → Qr f rsig targs → Q f rsig targs)
    {nr nt₂ : Nat} (hretw : d.ret.WF nr nt₂ fd.params.length)
    (hcov : ReflectCasesCallsAll ι η Qr cs)
    (hres : ∀ (s : SymbolSig) (args' : List (Option Term)), Qr f s args' → ∀ ts'' : List Ty,
      Ty.typeArgSorts ts'' = s.resolvedTypeArgs ι →
      L.ResultHoldsAt cons L.standardModel f ts'' (symArgs ι η s.arguments args'))
    (hdecl : ∀ (us : List (Option Observation)) w, MathMeaning cons ι (ηΓ.bindArgs us)
        (d.ret.subst (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)) []) w →
      MathMeaning cons ι (ηΓ.bindArgs us)
        (fd.ret.subst (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)) []) w) :
    ReflectCasesMeaning ι η Q (MathMeaning cons ι ηΓ (a.subst ts [])) cs :=
  Check.reflectCallDirect_cases_meaning_vals_effs hr hD hcons hread hpar hhs ha hv hsub hT has hasw (by simp) hnl hw
    hn hrw hps hη hΦ hcs hagree hvs hsig hsp hsr hcomb hwf hd hap hdp hdret hdr hl hnaP hnaR hptR hτW hf hrr hQ hretw
    hcov hres hdecl

/-- `Check.reflectCallDirect_cases_meaning_effs` の範囲の引数の版: 依存列の仮引数の型の列 `ps₀` と結果の型 `r₀` を、宣言の型の列と結果の型を写像 `g₀` で写した
ものとして別に取る。`g₀` は型引数を代入した型の数学の意味と読む位置の条件を保ち、宣言の仮引数の型は整形式である。 -/
theorem Check.reflectCallDirect_cases_meaning_rng {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {path : List Nat} {f : FunName} {ts' : List Ty} {es : List Eff} {positions : List Nat} {args : Exprs} {a : Ty} {ε : Eff}
    {hh : Check.Hints} {tys : List Ty} {fd : FunDecl} {ps₀ : List Ty} {r₀ : Ty} {e₀ : Eff} {g₀ : Ty → Ty} {nr₀ nt₀ : Nat} {nv' : Nat}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : ConsFieldsNoTVar cons)
    (hread : ConsFieldsReadable cons) (hpar : ∀ τs os, ι.apply (.param 0) τs os = none)
    (hhs : hh.Support q.formation.atoms) (ha : a.Support (· ∈ q.formation.atoms))
    (hv : Check.valsTel q C Γ tys.length (bindParams Γ tys) (liftMany tys.length Φ) path
      (recordFields positions.length positions (argValues tys.length args.argPlan) (.const .unit))
      (Tel.shiftV tys.length 0
        (CheckFormation.instTel q.formation (signatureTel fd.names ps₀ r₀ e₀) ts' es))
      (hh.ty 0) (hh.eff 0) hh 0 = true)
    (hsub : Check.subtype q (bindParams Γ tys) (liftMany tys.length Φ) hh 0 (hh.ty 0)
      (a.shiftV tys.length 0) = true)
    {path₀ : List Nat} {ga : Check.Guide}
    (hty : Check.checkTypesAt q rows Δ C Γ Φ R path₀ args.evaluated tys ε ga = true)
    (hT : (signatureTel fd.names ps₀ r₀ e₀).Support (· ∈ q.formation.atoms))
    (has : Ty.SupportList (· ∈ q.formation.atoms) ts') (hasw : ∀ a ∈ ts', ((a.subst ts []).eraseRanges).WF 0 0 nv') (hesp : ∀ e ∈ es, e.Support (· ∈ q.formation.atoms))
    (hnl : ps₀.length ≤ fd.names.length) {nt : Nat}
    (hw : (Ty.dependentFn (signatureTel fd.names ps₀ r₀ e₀)).WF 0 nt 0) (hn : nt ≤ ts'.length)
    (hrw : (signatureTel fd.names ps₀ r₀ e₀).RowsIn (· < es.length))
    (hps : ∀ a ∈ fd.params, a.ReadPredsAt (fun _ _ => True))
    (hgP : ps₀ = fd.params.map g₀) (hgr : r₀ = g₀ fd.ret)
    (hgM : ∀ (η' : ObservationEnvModel) (W : List Ty) (b : Ty) (o : Option Observation),
      MathMeaning cons ι η' ((g₀ b).subst W []) o ↔ MathMeaning cons ι η' (b.subst W []) o)
    (hgR : ∀ b : Ty, b.ReadPredsAt (fun _ _ => True) → (g₀ b).ReadPredsAt (fun _ _ => True))
    (hgW : ∀ (i : Nat) (b : Ty), fd.params[i]? = some b → b.WF nr₀ nt₀ i)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) (htys : ∀ a ∈ tys, a.Support (· ∈ q.formation.atoms))
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) {η : ObservationEnvModel}
    (hcq : cons = q.D.core.cons) (hsound : q.formation.Sound q.D.core)
    (hes : Check.ExprsSupport q args)
    {Q : CallCond} {children : List (List ReflectSlotCase)}
    (hcs : ListForall₂ (fun cs M => ReflectCasesMeaning ι η Q M cs) children
      (argMeaningsExact cons ι ηΓ ts args tys))
    {E : ReflectTermEnv} {sig : ReflectCallSig} (hsig : E.sigOf f = some sig) (hsp : sig.params = fd.params)
    (hsr : sig.ret = fd.ret) {cs : List ReflectSlotCase}
    (hcomb : reflectCombine children (E.call? f ts' positions) = some cs)
    {L : LogicDefs} (hwf : LogicDefs.reflectWellFormedOk L = true) {d : LogicDef} (hd : L.lookup f = some d)
    (hap : ι.apply = L.standardModel.apply) (hdp : d.params = fd.params.map Ty.eraseRanges) (hdret : d.ret = fd.ret.eraseRanges)
    (hdr : d.argumentRefinements = ((List.range fd.params.length).zip fd.params).map (fun x : Nat × Ty =>
      Pred.ofConjuncts (x.2.refinementPredicates.map (predBind (argumentRefinementEnv fd.params.length x.1)))))
    (hl : (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)).length = d.tparams)
    (hnaP : ∀ p ∈ fd.params, p.NoTopApp) (hnaR : d.ret.NoTopApp)
    (hptR : ∀ i, d.ret.reflectSlot = .tvar i → i < ts'.length)
    (hτW : ∀ (args : List ErasedTy) (res : ErasedTy),
      Ty.typeArgSorts (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)) =
        (reflectInstSig (ts'.map Ty.erase) args res).resolvedTypeArgs ι)
    (hf : fd.ret.ReadPredsAt (fun _ _ => True)) (hrr : d.ret.ReadPredsAt (fun _ _ => True))
    {Qr : CallCond} (hQ : ∀ rsig targs, L.CallArgsPre cons ι η f rsig targs → Qr f rsig targs → Q f rsig targs)
    {nr nt₂ : Nat} (hretw : d.ret.WF nr nt₂ fd.params.length)
    (hcov : ReflectCasesCallsAll ι η Qr cs)
    (hres : ∀ (s : SymbolSig) (args' : List (Option Term)), Qr f s args' → ∀ ts'' : List Ty,
      Ty.typeArgSorts ts'' = s.resolvedTypeArgs ι →
      L.ResultHoldsAt cons L.standardModel f ts'' (symArgs ι η s.arguments args'))
    (hdecl : ∀ (us : List (Option Observation)) w, MathMeaning cons ι (ηΓ.bindArgs us)
        (d.ret.subst (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)) []) w →
      MathMeaning cons ι (ηΓ.bindArgs us)
        (fd.ret.subst (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)) []) w) :
    ReflectCasesMeaning ι η Q (MathMeaning cons ι ηΓ (a.subst ts [])) cs := by
  refine Check.reflectCallDirect_cases_meaning_vals_rng hr hD hcons hread hpar hhs ha hv hsub hT has hasw hesp hnl hw hn hrw
    hps hgP hgr hgM hgR hgW hη hΦ hcs (fun xsR hm => ?_) (recordFields_argValues_toTerm_isSome _ _ _ args) hsig hsp hsr hcomb hwf hd hap hdp hdret hdr hl hnaP hnaR hptR hτW hf hrr hQ hretw hcov hres hdecl
  obtain ⟨hX, hos⟩ := argMeaningsExact_agree args tys _ ga xsR hty hm
  have hol : (argObs ι η args xsR).length = tys.length := by simpa using hos.length_eq
  refine ⟨argObs ι η args xsR, hos, Check.callDirect_valueArgs_math (C := C) (positions := positions) hr hD hcq hsound
    hctx htys hη hΦ hos hes, fun ordered hord => ⟨by simp [recordFields], ?_⟩⟩
  have heq := recordFields_argValues_interpret hX hord
  rwa [hol] at heq

/-- `Check.reflectCallDirect_cases_meaning` の効果の引数の版: 依存列を効果の引数の列 `es` でも具体化し、依存列の行は `es` の範囲にある。 -/
theorem Check.reflectCallDirect_cases_meaning_effs {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {path : List Nat} {f : FunName} {ts' : List Ty} {es : List Eff} {positions : List Nat} {args : Exprs} {a : Ty} {ε : Eff}
    {hh : Check.Hints} {tys : List Ty} {fd : FunDecl} {nv' : Nat}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : ConsFieldsNoTVar cons)
    (hread : ConsFieldsReadable cons) (hpar : ∀ τs os, ι.apply (.param 0) τs os = none)
    (hhs : hh.Support q.formation.atoms) (ha : a.Support (· ∈ q.formation.atoms))
    (hv : Check.valsTel q C Γ tys.length (bindParams Γ tys) (liftMany tys.length Φ) path
      (recordFields positions.length positions (argValues tys.length args.argPlan) (.const .unit))
      (Tel.shiftV tys.length 0
        (CheckFormation.instTel q.formation (signatureTel fd.names fd.params fd.ret fd.eff) ts' es))
      (hh.ty 0) (hh.eff 0) hh 0 = true)
    (hsub : Check.subtype q (bindParams Γ tys) (liftMany tys.length Φ) hh 0 (hh.ty 0)
      (a.shiftV tys.length 0) = true)
    {path₀ : List Nat} {ga : Check.Guide}
    (hty : Check.checkTypesAt q rows Δ C Γ Φ R path₀ args.evaluated tys ε ga = true)
    (hT : (signatureTel fd.names fd.params fd.ret fd.eff).Support (· ∈ q.formation.atoms))
    (has : Ty.SupportList (· ∈ q.formation.atoms) ts') (hasw : ∀ a ∈ ts', ((a.subst ts []).eraseRanges).WF 0 0 nv') (hesp : ∀ e ∈ es, e.Support (· ∈ q.formation.atoms))
    (hnl : fd.params.length ≤ fd.names.length) {nt : Nat}
    (hw : (Ty.dependentFn (signatureTel fd.names fd.params fd.ret fd.eff)).WF 0 nt 0) (hn : nt ≤ ts'.length)
    (hrw : (signatureTel fd.names fd.params fd.ret fd.eff).RowsIn (· < es.length))
    (hps : ∀ a ∈ fd.params, a.ReadPredsAt (fun _ _ => True))
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) (htys : ∀ a ∈ tys, a.Support (· ∈ q.formation.atoms))
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) {η : ObservationEnvModel}
    (hcq : cons = q.D.core.cons) (hsound : q.formation.Sound q.D.core)
    (hes : Check.ExprsSupport q args)
    {Q : CallCond} {children : List (List ReflectSlotCase)}
    (hcs : ListForall₂ (fun cs M => ReflectCasesMeaning ι η Q M cs) children
      (argMeaningsExact cons ι ηΓ ts args tys))
    {E : ReflectTermEnv} {sig : ReflectCallSig} (hsig : E.sigOf f = some sig) (hsp : sig.params = fd.params)
    (hsr : sig.ret = fd.ret) {cs : List ReflectSlotCase}
    (hcomb : reflectCombine children (E.call? f ts' positions) = some cs)
    {L : LogicDefs} (hwf : LogicDefs.reflectWellFormedOk L = true) {d : LogicDef} (hd : L.lookup f = some d)
    (hap : ι.apply = L.standardModel.apply) (hdp : d.params = fd.params.map Ty.eraseRanges) (hdret : d.ret = fd.ret.eraseRanges)
    (hdr : d.argumentRefinements = ((List.range fd.params.length).zip fd.params).map (fun x : Nat × Ty =>
      Pred.ofConjuncts (x.2.refinementPredicates.map (predBind (argumentRefinementEnv fd.params.length x.1)))))
    (hl : (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)).length = d.tparams)
    (hnaP : ∀ p ∈ fd.params, p.NoTopApp) (hnaR : d.ret.NoTopApp)
    (hptR : ∀ i, d.ret.reflectSlot = .tvar i → i < ts'.length)
    (hτW : ∀ (args : List ErasedTy) (res : ErasedTy),
      Ty.typeArgSorts (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)) =
        (reflectInstSig (ts'.map Ty.erase) args res).resolvedTypeArgs ι)
    (hf : fd.ret.ReadPredsAt (fun _ _ => True)) (hrr : d.ret.ReadPredsAt (fun _ _ => True))
    {Qr : CallCond} (hQ : ∀ rsig targs, L.CallArgsPre cons ι η f rsig targs → Qr f rsig targs → Q f rsig targs)
    {nr nt₂ : Nat} (hretw : d.ret.WF nr nt₂ fd.params.length)
    (hcov : ReflectCasesCallsAll ι η Qr cs)
    (hres : ∀ (s : SymbolSig) (args' : List (Option Term)), Qr f s args' → ∀ ts'' : List Ty,
      Ty.typeArgSorts ts'' = s.resolvedTypeArgs ι →
      L.ResultHoldsAt cons L.standardModel f ts'' (symArgs ι η s.arguments args'))
    (hdecl : ∀ (us : List (Option Observation)) w, MathMeaning cons ι (ηΓ.bindArgs us)
        (d.ret.subst (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)) []) w →
      MathMeaning cons ι (ηΓ.bindArgs us)
        (fd.ret.subst (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)) []) w) :
    ReflectCasesMeaning ι η Q (MathMeaning cons ι ηΓ (a.subst ts [])) cs :=
  Check.reflectCallDirect_cases_meaning_rng hr hD hcons hread hpar hhs ha hv hsub hty hT has hasw hesp hnl hw hn hrw
    hps (List.map_id _).symm rfl (fun _ _ _ _ => Iff.rfl) (fun _ h => h) (Tel.signatureTel_param_wf hw hnl) hctx htys
    hη hΦ hcq hsound hes hcs hsig hsp hsr hcomb hwf hd hap hdp hdret hdr hl hnaP hnaR hptR hτW hf hrr hQ hretw hcov
    hres hdecl

/-- 直接の呼出しの規則（`E_CallDirect`）で `@reflect` の関数を呼ぶ式の写しの場合の列の意味: 引数の写しの場合の列が、値の
引数は値の項の解釈、評価する引数は案内の型の意味、という条件の列（`argMeaningsExact`）の意味を満たせば、呼出しの写しの
場合の列は、呼ぶ側の検査の型の意味を満たす。値の引数は値の項を持つ値の形で（`Val.TermForm`。`Expr.argValueOf_termForm`）、
その型は有限支持を持つ（`hes`）。呼出しの条件 `Q` は、呼ばれる側の
前提（`LogicDefs.CallArgsPre`）から導けるものとする（`hQ`）。呼ばれる側の結果の篩の行は、写しの場合の列が呼出しの条件
`Qr` を満たし（`hcov`）、`Qr` を満たす呼出しの、sort の合う型引数の列と引数の解釈の列で成り立つ（`hres`）として受ける。 -/
theorem Check.reflectCallDirect_cases_meaning {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {path : List Nat} {f : FunName} {ts' : List Ty} {positions : List Nat} {args : Exprs} {a : Ty} {ε : Eff}
    {hh : Check.Hints} {tys : List Ty} {fd : FunDecl} {nv' : Nat}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : ConsFieldsNoTVar cons)
    (hread : ConsFieldsReadable cons) (hpar : ∀ τs os, ι.apply (.param 0) τs os = none)
    (hhs : hh.Support q.formation.atoms) (ha : a.Support (· ∈ q.formation.atoms))
    (hv : Check.valsTel q C Γ tys.length (bindParams Γ tys) (liftMany tys.length Φ) path
      (recordFields positions.length positions (argValues tys.length args.argPlan) (.const .unit))
      (Tel.shiftV tys.length 0
        (CheckFormation.instTel q.formation (signatureTel fd.names fd.params fd.ret fd.eff) ts' []))
      (hh.ty 0) (hh.eff 0) hh 0 = true)
    (hsub : Check.subtype q (bindParams Γ tys) (liftMany tys.length Φ) hh 0 (hh.ty 0)
      (a.shiftV tys.length 0) = true)
    {path₀ : List Nat} {ga : Check.Guide}
    (hty : Check.checkTypesAt q rows Δ C Γ Φ R path₀ args.evaluated tys ε ga = true)
    (hT : (signatureTel fd.names fd.params fd.ret fd.eff).Support (· ∈ q.formation.atoms))
    (has : Ty.SupportList (· ∈ q.formation.atoms) ts') (hasw : ∀ a ∈ ts', ((a.subst ts []).eraseRanges).WF 0 0 nv')
    (hnl : fd.params.length ≤ fd.names.length) {nt : Nat}
    (hw : (Ty.dependentFn (signatureTel fd.names fd.params fd.ret fd.eff)).WF 0 nt 0) (hn : nt ≤ ts'.length)
    (hrw : (signatureTel fd.names fd.params fd.ret fd.eff).RowsIn (· < 0))
    (hps : ∀ a ∈ fd.params, a.ReadPredsAt (fun _ _ => True))
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) (htys : ∀ a ∈ tys, a.Support (· ∈ q.formation.atoms))
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) {η : ObservationEnvModel}
    (hcq : cons = q.D.core.cons) (hsound : q.formation.Sound q.D.core)
    (hes : Check.ExprsSupport q args)
    {Q : CallCond} {children : List (List ReflectSlotCase)}
    (hcs : ListForall₂ (fun cs M => ReflectCasesMeaning ι η Q M cs) children
      (argMeaningsExact cons ι ηΓ ts args tys))
    {E : ReflectTermEnv} {sig : ReflectCallSig} (hsig : E.sigOf f = some sig) (hsp : sig.params = fd.params)
    (hsr : sig.ret = fd.ret) {cs : List ReflectSlotCase}
    (hcomb : reflectCombine children (E.call? f ts' positions) = some cs)
    {L : LogicDefs} (hwf : LogicDefs.reflectWellFormedOk L = true) {d : LogicDef} (hd : L.lookup f = some d)
    (hap : ι.apply = L.standardModel.apply) (hdp : d.params = fd.params.map Ty.eraseRanges) (hdret : d.ret = fd.ret.eraseRanges)
    (hdr : d.argumentRefinements = ((List.range fd.params.length).zip fd.params).map (fun x : Nat × Ty =>
      Pred.ofConjuncts (x.2.refinementPredicates.map (predBind (argumentRefinementEnv fd.params.length x.1)))))
    (hl : (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)).length = d.tparams)
    (hnaP : ∀ p ∈ fd.params, p.NoTopApp) (hnaR : d.ret.NoTopApp)
    (hptR : ∀ i, d.ret.reflectSlot = .tvar i → i < ts'.length)
    (hτW : ∀ (args : List ErasedTy) (res : ErasedTy),
      Ty.typeArgSorts (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)) =
        (reflectInstSig (ts'.map Ty.erase) args res).resolvedTypeArgs ι)
    (hf : fd.ret.ReadPredsAt (fun _ _ => True)) (hrr : d.ret.ReadPredsAt (fun _ _ => True))
    {Qr : CallCond} (hQ : ∀ rsig targs, L.CallArgsPre cons ι η f rsig targs → Qr f rsig targs → Q f rsig targs)
    {nr nt₂ : Nat} (hretw : d.ret.WF nr nt₂ fd.params.length)
    (hcov : ReflectCasesCallsAll ι η Qr cs)
    (hres : ∀ (s : SymbolSig) (args' : List (Option Term)), Qr f s args' → ∀ ts'' : List Ty,
      Ty.typeArgSorts ts'' = s.resolvedTypeArgs ι →
      L.ResultHoldsAt cons L.standardModel f ts'' (symArgs ι η s.arguments args'))
    (hdecl : ∀ (us : List (Option Observation)) w, MathMeaning cons ι (ηΓ.bindArgs us)
        (d.ret.subst (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)) []) w →
      MathMeaning cons ι (ηΓ.bindArgs us)
        (fd.ret.subst (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)) []) w) :
    ReflectCasesMeaning ι η Q (MathMeaning cons ι ηΓ (a.subst ts [])) cs :=
  Check.reflectCallDirect_cases_meaning_effs hr hD hcons hread hpar hhs ha hv hsub hty hT has hasw (by simp) hnl hw hn
    hrw hps hctx htys hη hΦ hcq hsound hes hcs hsig hsp hsr hcomb hwf hd hap hdp hdret hdr hl hnaP hnaR hptR hτW hf
    hrr hQ hretw hcov hres hdecl

/-- 引数が全て値なら、評価する引数の列は空で、深さ 0 の引数の値の列は値の列そのものである。 -/
theorem planValues?_argValues_zero {α : Type} : (ps : List (ArgPlan α)) → {vs : List Val} →
    planValues? ps = some vs → argEvals ps = [] ∧ argValues 0 ps = vs
  | [], vs, h => by
    simp only [planValues?, Option.some.injEq] at h
    subst h
    exact ⟨rfl, rfl⟩
  | .direct v :: ps, vs, h => by
    simp only [planValues?, Option.map_eq_some_iff] at h
    obtain ⟨ws, hws, rfl⟩ := h
    obtain ⟨h1, h2⟩ := planValues?_argValues_zero ps hws
    refine ⟨by simpa [argEvals] using h1, ?_⟩
    have hid : (fun x : Nat => x + 0) = id := funext fun x => rfl
    simp only [argValues, h2, hid, Val.rename_identity]
  | .evaluate _ :: _, _, h => by simp [planValues?] at h

/-- `Check.checkExprAt_callDirectValues_plain` の効果の仮引数を持つ版。 -/
theorem Check.checkExprAt_callDirectValues_plain_effs {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx}
    {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {f : FunName}
    {ts' : List Ty} {es : List Eff} {xs : List RangeIx} {labels : List (Option String)} {positions : List Nat}
    {args : Exprs} {a : Ty} {ε : Eff} {hh : Check.Hints} {gs : List Check.Guide} {fd : FunDecl}
    (hfd : q.D.funs f = some fd) (hnr : fd.rangeParams = [])
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.call (.funName f ts' es xs) labels positions args) a ε
      (.node .E_CallDirectValues hh gs) = true) :
    es.length = fd.neffs ∧ args.evaluated = .nil ∧
      Check.valsTel q C Γ ([] : List Ty).length (bindParams Γ []) (liftMany ([] : List Ty).length Φ) path
        (recordFields positions.length positions (argValues ([] : List Ty).length args.argPlan) (.const .unit))
        (Tel.shiftV ([] : List Ty).length 0
          (CheckFormation.instTel q.formation (signatureTel fd.names fd.params fd.ret fd.eff) ts' es))
        (hh.ty 0) (hh.eff 0) hh 0 = true ∧
      Check.subtype q (bindParams Γ []) (liftMany ([] : List Ty).length Φ) hh 0 (hh.ty 0)
        (a.shiftV ([] : List Ty).length 0) = true := by
  obtain ⟨-, t, ds, vs, hhd, hcv, hv, hsub⟩ := Check.checkExprAt_callDirectValues_vals hc
  unfold Check.head at hhd
  obtain ⟨rfl, hel, hdict, rfl⟩ := CheckArguments.head_funName_plain_effs hfd hnr hhd
  rw [CheckArguments.functionRangeTel, FunDecl.tel_of_dictParams_nil hdict] at hv
  obtain ⟨-, -, hvs⟩ := callValues_eq_some hcv
  obtain ⟨hev, hav⟩ := planValues?_argValues_zero args.argPlan hvs
  have hevn : args.evaluated = .nil := by simp [Exprs.evaluated, hev, Exprs.ofList]
  simp only [List.length_nil, bindParams_nil, Tel.shiftV_zero, Ty.shiftV_zero, hav]
  have h0 : liftMany 0 Φ = Φ := rfl
  rw [h0]
  exact ⟨hel, hevn, by simpa [DictEv.toValList] using hv, hsub⟩

/-- 全て値の引数の呼出しの規則（`E_CallDirectValues`）で、辞書・範囲・効果の仮引数を持たない名前付き関数を呼ぶ式の検査の
成功の形（`Check.checkExprAt_callDirect_plain` の形で、仮引数を足さない文脈）。 -/
theorem Check.checkExprAt_callDirectValues_plain {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx}
    {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {f : FunName}
    {ts' : List Ty} {es : List Eff} {xs : List RangeIx} {labels : List (Option String)} {positions : List Nat}
    {args : Exprs} {a : Ty} {ε : Eff} {hh : Check.Hints} {gs : List Check.Guide} {fd : FunDecl}
    (hfd : q.D.funs f = some fd) (hnr : fd.rangeParams = []) (hne : fd.neffs = 0)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.call (.funName f ts' es xs) labels positions args) a ε
      (.node .E_CallDirectValues hh gs) = true) :
    args.evaluated = .nil ∧
      Check.valsTel q C Γ ([] : List Ty).length (bindParams Γ []) (liftMany ([] : List Ty).length Φ) path
        (recordFields positions.length positions (argValues ([] : List Ty).length args.argPlan) (.const .unit))
        (Tel.shiftV ([] : List Ty).length 0
          (CheckFormation.instTel q.formation (signatureTel fd.names fd.params fd.ret fd.eff) ts' []))
        (hh.ty 0) (hh.eff 0) hh 0 = true ∧
      Check.subtype q (bindParams Γ []) (liftMany ([] : List Ty).length Φ) hh 0 (hh.ty 0)
        (a.shiftV ([] : List Ty).length 0) = true := by
  obtain ⟨h1, h2⟩ := Check.checkExprAt_callDirectValues_plain_effs hfd hnr hc
  obtain rfl : es = [] := List.eq_nil_of_length_eq_zero (by rw [h1, hne])
  exact h2

/-- `Check.checkExprAt_callDirectValues_plain_effs` の範囲の仮引数を持ってよい版（`Check.checkExprAt_callDirect_effs` と同じ
依存列の形）。 -/
theorem Check.checkExprAt_callDirectValues_effs {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx}
    {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {f : FunName}
    {ts' : List Ty} {es : List Eff} {xs : List RangeIx} {labels : List (Option String)} {positions : List Nat}
    {args : Exprs} {a : Ty} {ε : Eff} {hh : Check.Hints} {gs : List Check.Guide} {fd : FunDecl}
    (hfd : q.D.funs f = some fd)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.call (.funName f ts' es xs) labels positions args) a ε
      (.node .E_CallDirectValues hh gs) = true) :
    ∃ rs, closedRanges xs = some rs ∧ CheckArguments.rangesFit rs fd.rangeParams = true ∧
      es.length = fd.neffs ∧ args.evaluated = .nil ∧
      Check.valsTel q C Γ ([] : List Ty).length (bindParams Γ []) (liftMany ([] : List Ty).length Φ) path
        (recordFields positions.length positions (argValues ([] : List Ty).length args.argPlan) (.const .unit))
        (Tel.shiftV ([] : List Ty).length 0
          (CheckFormation.instTel q.formation
            (CheckArguments.functionRangeTel q.formation rs (signatureTel fd.names fd.params fd.ret fd.eff)) ts' es))
        (hh.ty 0) (hh.eff 0) hh 0 = true ∧
      Check.subtype q (bindParams Γ []) (liftMany ([] : List Ty).length Φ) hh 0 (hh.ty 0)
        (a.shiftV ([] : List Ty).length 0) = true := by
  obtain ⟨-, t, ds, vs, hhd, hcv, hv, hsub⟩ := Check.checkExprAt_callDirectValues_vals hc
  unfold Check.head at hhd
  obtain ⟨rfl, hel, hdict, rs, hrs, hfit, rfl⟩ := CheckArguments.head_funName_effs hfd hhd
  rw [FunDecl.tel_of_dictParams_nil hdict] at hv
  obtain ⟨-, -, hvs⟩ := callValues_eq_some hcv
  obtain ⟨hev, hav⟩ := planValues?_argValues_zero args.argPlan hvs
  have hevn : args.evaluated = .nil := by simp [Exprs.evaluated, hev, Exprs.ofList]
  simp only [List.length_nil, bindParams_nil, Tel.shiftV_zero, Ty.shiftV_zero, hav]
  have h0 : liftMany 0 Φ = Φ := rfl
  rw [h0]
  exact ⟨rs, hrs, hfit, hel, hevn, by simpa [DictEv.toValList] using hv, hsub⟩

/-- 子の無い案内での空の引数の列の検査は通る。 -/
theorem Check.checkTypesAt_nil_typesNil {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {path : List Nat} {ε : Eff} {hh : Check.Hints} :
    Check.checkTypesAt q rows Δ C Γ Φ R path .nil [] ε (.node .Types_nil hh []) = true := by
  rw [Check.checkTypesAt.eq_def]


set_option maxHeartbeats 4000000 in
/-- 直接の呼出しの規則（`E_CallDirect`・`E_CallDirectValues`）で `@reflect` の関数を呼ぶ式（`f(x, …)` の形。辞書の
仮引数を持たない関数。範囲と効果の仮引数は持ってよく、宣言の依存列は範囲の仮引数の下で整形式で、その行は効果の仮引数の
範囲にある）: 評価する引数の式の言明から、
呼出しの式の言明を得る。
呼出しの条件 `Q` は呼ばれる側の前提と呼出しの条件 `Qr` から導けるものとし（`hQc`）、呼ばれる側の結果の篩の行は、写しの
義務が `Obs` を満たす式の写しの場合の列が `Qr` を満たすこと（`hcov`）と、`Qr` を満たす呼出しで結果の篩の行が成り立つこと
（`hres`）として受ける。書いた型引数の数が宣言の型パラメータの数と同じことと、書いた型引数が型変数の適用を持たないこと
（呼ぶ側の型文脈の型パラメータが全て値の kind であるとき）は、呼出しの検査の成功から出す
（`Check.checkExprAt_callDirect_typeArgs`・`CheckFormation.argsKinded_noTapp`）。 -/
theorem Expr.MathMeaningAtIn.callReflect {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {η : ObservationEnvModel} {Q : CallCond} {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred}
    {f : FunName} {ts' : List Ty} {es : List Eff} {xs : List RangeIx} {labels : List (Option String)}
    {positions : List Nat} {args : Exprs} {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {fd : FunDecl} {nv' : Nat}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : ConsFieldsNoTVar cons)
    (hread : ConsFieldsReadable cons) (hpar : ∀ τs os, ι.apply (.param 0) τs os = none)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ)
    (hfd : q.D.funs f = some fd)
    (hT : (signatureTel fd.names fd.params fd.ret fd.eff).Support (· ∈ q.formation.atoms))
    (has : Ty.SupportList (· ∈ q.formation.atoms) ts') (hasw : ∀ a ∈ ts', ((a.subst ts []).eraseRanges).WF 0 0 nv')
    (hesp : ∀ e ∈ es, e.Support (· ∈ q.formation.atoms)) (hxs : CheckArguments.RangeSupport q.formation.atoms xs)
    (hnl : fd.params.length ≤ fd.names.length) {nt : Nat}
    (hw : (Ty.dependentFn (signatureTel fd.names fd.params fd.ret fd.eff)).WF fd.rangeParams.length nt 0) (hn : nt ≤ fd.tparams.length)
    (hrw : (signatureTel fd.names fd.params fd.ret fd.eff).RowsIn (· < fd.neffs))
    (hps : ∀ a ∈ fd.params, a.ReadPredsAt (fun _ _ => True))
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) (hL : E.MathLocals ι η ηΓ Γ) (hQL : E.LocalsCallsAll ι η Q path)
    (hp : ∀ x ∈ path, x.interpret ι η = true)
    (hcq : cons = q.D.core.cons) (hsound : q.formation.Sound q.D.core)
    (hes : Check.ExprsSupport q args)
    (hlv : ∀ e ∈ args.reflectList, ∀ v, e.argValueOf? = some v → v.LocalsIn Γ)
    (ih : ∀ e ∈ args.reflectList, e.argValueOf? = none →
      Expr.MathMeaningAtIn Obs cons ι ts η Q B e q rows Δ C Γ Φ R .other E path ηΓ)
    {sig : ReflectCallSig} (hsig : E.sigOf f = some sig) (hsp : sig.params = fd.params) (hsr : sig.ret = fd.ret)
    {L : LogicDefs} (hwf : LogicDefs.reflectWellFormedOk L = true) {d : LogicDef} (hd : L.lookup f = some d)
    (hap : ι.apply = L.standardModel.apply) (hdp : d.params = fd.params.map Ty.eraseRanges) (hdret : d.ret = fd.ret.eraseRanges)
    (hdr : d.argumentRefinements = ((List.range fd.params.length).zip fd.params).map (fun x : Nat × Ty =>
      Pred.ofConjuncts (x.2.refinementPredicates.map (predBind (argumentRefinementEnv fd.params.length x.1)))))
    (htp : d.tparams = fd.tparams.length)
    (hnaP : ∀ p ∈ fd.params, p.NoTopApp) (hnaR : d.ret.NoTopApp)
    (hptR : ∀ i, d.ret.reflectSlot = .tvar i → i < fd.tparams.length)
    (hC : ∀ p ∈ C, p.kind = .value)
    (hτW : (∀ a ∈ ts', a.NoTapp) → ∀ (args : List ErasedTy) (res : ErasedTy),
      Ty.typeArgSorts (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)) =
        (reflectInstSig (ts'.map Ty.erase) args res).resolvedTypeArgs ι)
    (hf : fd.ret.ReadPredsAt (fun _ _ => True)) (hrr : d.ret.ReadPredsAt (fun _ _ => True))
    {Qr : CallCond} (hQc : ∀ rsig targs, L.CallArgsPre cons ι η f rsig targs → Qr f rsig targs → Q f rsig targs)
    {nr nt₂ : Nat} (hretw : d.ret.WF nr nt₂ fd.params.length)
    (hcov : ∀ (g₀ : Check.Guide) (o₀ : ReflectSlotOut),
      (Expr.call (.funName f ts' es xs) labels positions args).reflectCases? B E path g₀ = some o₀ →
      o₀.ObligationsAll Obs → ReflectCasesCallsAll ι η Qr o₀.cases)
    (hres : ∀ (s : SymbolSig) (args' : List (Option Term)), Qr f s args' → ∀ ts'' : List Ty,
      Ty.typeArgSorts ts'' = s.resolvedTypeArgs ι →
      L.ResultHoldsAt cons L.standardModel f ts'' (symArgs ι η s.arguments args'))
    (hdecl : ∀ (us : List (Option Observation)) w, MathMeaning cons ι (ηΓ.bindArgs us)
        (d.ret.subst (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)) []) w →
      MathMeaning cons ι (ηΓ.bindArgs us)
        (fd.ret.subst (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)) []) w) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.call (.funName f ts' es xs) labels positions args) q rows Δ C Γ Φ R p E
      path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_call B _ labels _ _)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  have hcovo := hcov g o ho hObs
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨os, hos, hout⟩ := Option.bind_eq_some_iff.mp ho
  have hpl : reflectArgPlans (.funName f ts' es xs) positions args.reflectList =
      args.reflectList.map fun _ => .translate := by
    simp [reflectArgPlans]
  rw [hpl] at hos
  have hplt : ∀ pl ∈ args.reflectList.map (fun _ => ReflectArgPlan.translate), pl = .translate := by
    intro pl hpl'
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp hpl'
    rfl
  rcases reflectCallGuide?_cases hgs with hdg | ⟨-, hsome, rfl⟩ | ⟨ts0, effs, rs, hh, hf', hpc, rfl⟩ |
      ⟨ts0, effs, rs, hh, gt, hf', hpc, rfl⟩
  · rcases Check.Guide.reflectChildren_eq_some hdg with hu | ⟨r, hh, hr', hn, hl'⟩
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
        have hk := Check.checkExprAt_callDirect_typeArgs hfd hc
        have hlT : (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)).length = d.tparams := by
          simp [htp, hk.1]
        have hτW' := hτW (CheckFormation.argsKinded_noTapp hC _ _ hk.2)
        have hn' : nt ≤ ts'.length := by rw [hk.1]; exact hn
        have hptR' : ∀ i, d.ret.reflectSlot = .tvar i → i < ts'.length := fun i h => by
          rw [hk.1]; exact hptR i h
        obtain ⟨ga, rs, rfl, hrs, hfit, hel, -, -, hty, hv, hsub⟩ := Check.checkExprAt_callDirect_effs hfd hc
        obtain ⟨g₀, e₀, hTeq, hgM, hgR⟩ := CheckArguments.functionRangeTel_signatureTel_cases q.formation rs fd.names
          fd.params fd.ret fd.eff
        obtain ⟨hT', hw', hrw'⟩ := CheckArguments.functionRangeTel_facts hT (hxs rs hrs) hfit hw hrw
        rw [hTeq] at hv hT' hw' hrw'
        have hga : ga.Support q.formation.atoms := by
          simp only [Check.Guide.Support, Check.GuidesSupport] at hg
          exact hg.2.1
        have htys : ∀ a ∈ hh.tys 0, a.Support (· ∈ q.formation.atoms) := Ty.SupportList.iff.mp (hhs.tys 0)
        simp only [reflectChild, List.getElem?_cons_zero, Option.getD_some] at hos
        have hcs := Exprs.reflectCasesList?_argMeaningsExact hη hL hQL hp args _ hplt (hh.tys 0) _ ga ε os
          (hhs.tys 0) hga hty ih hlv hos (fun o' ho' => hObs.of_sub (reflectCallOut?_obligations_sub hout o' ho'))
          (by
            simp only [Expr.reflectCoveredWith] at hcvr
            rwa [reflectCoveredSkip_evaluated_of_translate (fun pl hm => by rw [hpl] at hm; exact hplt pl hm)]
              at hcvr)
        simp only [reflectCallOut?, reflectOuts] at hout
        split at hout
        · rename_i hsig'
          rw [hsig] at hsig'
          cases hsig'
        · rename_i sig' hsig'
          rw [hsig] at hsig'
          cases hsig'
          obtain ⟨out, hcomb, hout⟩ := Option.bind_eq_some_iff.mp hout
          obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hout
          exact Check.reflectCallDirect_cases_meaning_rng hr hD hcons hread hpar hhs ha hv hsub hty hT' has hasw hesp
            (by rw [List.length_map]; exact hnl) hw' hn' (by rw [hel]; exact hrw') hps rfl rfl (hgM hread) hgR
            (Tel.signatureTel_param_wf hw hnl) hctx htys hη hΦ hcq hsound hes hcs hsig hsp hsr hcomb hwf hd hap hdp hdret hdr hlT hnaP hnaR hptR' hτW'
            hf hrr hQc hretw hcovo hres hdecl
        · rename_i hsig'
          rw [hsig] at hsig'
          cases hsig'
      · rw [Check.checkExprAt_call_external (.inl rfl) (.inl ⟨_, _, _, _, rfl⟩)] at hc
        cases hc
  · obtain ⟨cs0, hcs0⟩ := Option.isSome_iff_exists.mp hsome
    rcases Check.Guide.reflectChildren_eq_some hcs0 with hu | ⟨r, hh, hr', hn, -⟩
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
        have hk := Check.checkExprAt_callDirectValues_typeArgs hfd hc
        have hlT : (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)).length = d.tparams := by
          simp [htp, hk.1]
        have hτW' := hτW (CheckFormation.argsKinded_noTapp hC _ _ hk.2)
        have hn' : nt ≤ ts'.length := by rw [hk.1]; exact hn
        have hptR' : ∀ i, d.ret.reflectSlot = .tvar i → i < ts'.length := fun i h => by
          rw [hk.1]; exact hptR i h
        obtain ⟨rs, hrs, hfit, hel, hevn, hv, hsub⟩ := Check.checkExprAt_callDirectValues_effs hfd hc
        obtain ⟨g₀, e₀, hTeq, hgM, hgR⟩ := CheckArguments.functionRangeTel_signatureTel_cases q.formation rs fd.names
          fd.params fd.ret fd.eff
        obtain ⟨hT', hw', hrw'⟩ := CheckArguments.functionRangeTel_facts hT (hxs rs hrs) hfit hw hrw
        rw [hTeq] at hv hT' hw' hrw'
        have hty : Check.checkTypesAt q rows Δ C Γ Φ R (Check.child path' 0) args.evaluated [] ε
            (.node .Types_nil {} []) = true := by
          rw [hevn]
          exact Check.checkTypesAt_nil_typesNil
        have hnil : Ty.SupportList (· ∈ q.formation.atoms) ([] : List Ty) := Ty.SupportList.iff.mpr (by simp)
        have hgn : (Check.Guide.node .Types_nil {} []).Support q.formation.atoms := by
          simp only [Check.Guide.Support, Check.GuidesSupport, and_true]
          exact ⟨hnil, by simp, by simp, by simp, by simp, by simp, by simp⟩
        simp only [reflectChild, List.getElem?_cons_zero, Option.getD_some] at hos
        have hcs := Exprs.reflectCasesList?_argMeaningsExact hη hL hQL hp args _ hplt [] _ _ ε os hnil hgn hty ih
          hlv hos (fun o' ho' => hObs.of_sub (reflectCallOut?_obligations_sub hout o' ho')) (by rw [hevn]; rfl)
        simp only [reflectCallOut?, reflectOuts] at hout
        split at hout
        · rename_i hsig'
          rw [hsig] at hsig'
          cases hsig'
        · rename_i sig' hsig'
          rw [hsig] at hsig'
          cases hsig'
          obtain ⟨out, hcomb, hout⟩ := Option.bind_eq_some_iff.mp hout
          obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hout
          exact Check.reflectCallDirect_cases_meaning_rng hr hD hcons hread hpar hhs ha hv hsub hty hT' has hasw hesp
            (by rw [List.length_map]; exact hnl) hw' hn' (by rw [hel]; exact hrw') hps rfl rfl (hgM hread) hgR
            (Tel.signatureTel_param_wf hw hnl) hctx (by simp) hη hΦ hcq hsound hes hcs hsig hsp hsr hcomb hwf hd hap hdp hdret hdr hlT hnaP hnaR
            hptR' hτW' hf hrr hQc hretw hcovo hres hdecl
        · rename_i hsig'
          rw [hsig] at hsig'
          cases hsig'
      · rw [Check.checkExprAt_call_external (.inr rfl) (.inl ⟨_, _, _, _, rfl⟩)] at hc
        cases hc
  · cases hf'
  · cases hf'

/-- 型の sort の見方は型変数でない。 -/
theorem Ty.sortSlot_ne_tvar (a : Ty) (i : Nat) : a.sortSlot ≠ .tvar i := by
  unfold Ty.sortSlot
  split <;> simp

/-- 整形式の型の見方が型変数なら、その型変数は型変数の範囲の中にある。 -/
theorem Ty.lt_of_reflectSlot_tvar {nr nt nv i : Nat} : (a : Ty) → a.WF nr nt nv → a.reflectSlot = .tvar i → i < nt
  | .tvar j, h, hs => by
    have hj : j = i := by simpa [Ty.reflectSlot] using hs
    subst hj
    simpa [Ty.WF] using h
  | .refined a _, h, hs => by
    simp only [Ty.WF] at h
    exact Ty.lt_of_reflectSlot_tvar a h.1 hs
  | .base _, _, hs | .bytes, _, hs | .ctor _, _, hs | .pathBases, _, hs | .scopePattern _, _, hs
  | .opaque _ _, _, hs | .scoped _ _ _, _, hs | .data _ _, _, hs | .external _ _, _, hs | .list _, _, hs
  | .reference _, _, hs | .lazy _, _, hs | .set _, _, hs | .dict _ _, _, hs | .fn _ _ _ _, _, hs
  | .cont _ _ _, _, hs | .map _ _, _, hs | .tapp _ _, _, hs | .dependentFn _, _, hs =>
    absurd hs (Ty.sortSlot_ne_tvar _ _)

/-- 整形式の依存列の結果の型は、ある値の変数の数で整形式である。 -/
theorem Tel.result_wf_exists {nr nt : Nat} : {nv : Nat} → (t : Tel) → Tel.WF nr nt nv t →
    ∃ k, t.result.WF nr nt k
  | nv, .done _ _, h => ⟨nv, by simp only [Tel.WF] at h; exact h.1⟩
  | _, .param _ _ t, h => by
    simp only [Tel.WF] at h
    exact Tel.result_wf_exists t h.2

set_option maxHeartbeats 4000000 in
/-- `Expr.MathMeaningAtIn.callReflect` の、宣言の対応（`ReflectInputsAgree`）から出せる前提を除いた形: 写しの署名の仮引数と
結果の型が宣言の型であること、表の行の結果の型の最上位が型の適用でないこと、結果の位置の型変数が型引数の範囲の中に
あること、表の行の結果の型の述語が読めることは、宣言の対応・呼出しの依存列の整形式・宣言の結果の型の述語から出す。 -/
theorem Expr.MathMeaningAtIn.callReflect_ofAgree {cons : ConName → Option ConDecl} {ι : SymbolModel}
    {ts : List Ty} {η : ObservationEnvModel} {Q : CallCond} {B : ReflectBodyEnv} {E : ReflectTermEnv}
    {Renv : ReflectEnv} {path : List Pred}
    {f : FunName} {ts' : List Ty} {es : List Eff} {xs : List RangeIx} {labels : List (Option String)}
    {positions : List Nat} {args : Exprs} {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {fd : FunDecl} {nv' : Nat}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : ConsFieldsNoTVar cons)
    (hread : ConsFieldsReadable cons) (hpar : ∀ τs os, ι.apply (.param 0) τs os = none)
    (hagree : ReflectInputsAgree q B E Renv)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ)
    (hfd : q.D.funs f = some fd)
    (hT : (signatureTel fd.names fd.params fd.ret fd.eff).Support (· ∈ q.formation.atoms))
    (has : Ty.SupportList (· ∈ q.formation.atoms) ts') (hasw : ∀ a ∈ ts', ((a.subst ts []).eraseRanges).WF 0 0 nv')
    (hesp : ∀ e ∈ es, e.Support (· ∈ q.formation.atoms)) (hxs : CheckArguments.RangeSupport q.formation.atoms xs)
    (hnl : fd.params.length ≤ fd.names.length) {nt : Nat}
    (hw : (Ty.dependentFn (signatureTel fd.names fd.params fd.ret fd.eff)).WF fd.rangeParams.length nt 0) (hn : nt ≤ fd.tparams.length)
    (hrw : (signatureTel fd.names fd.params fd.ret fd.eff).RowsIn (· < fd.neffs))
    (hps : ∀ a ∈ fd.params, a.ReadPredsAt (fun _ _ => True))
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) (hL : E.MathLocals ι η ηΓ Γ) (hQL : E.LocalsCallsAll ι η Q path)
    (hp : ∀ x ∈ path, x.interpret ι η = true)
    (hcq : cons = q.D.core.cons) (hsound : q.formation.Sound q.D.core)
    (hes : Check.ExprsSupport q args)
    (hlv : ∀ e ∈ args.reflectList, ∀ v, e.argValueOf? = some v → v.LocalsIn Γ)
    (ih : ∀ e ∈ args.reflectList, e.argValueOf? = none →
      Expr.MathMeaningAtIn Obs cons ι ts η Q B e q rows Δ C Γ Φ R .other E path ηΓ)
    {sig : ReflectCallSig} (hsig : E.sigOf f = some sig)
    {L : LogicDefs} (hwf : LogicDefs.reflectWellFormedOk L = true) {d : LogicDef} (hd : L.lookup f = some d)
    (hap : ι.apply = L.standardModel.apply) (hdp : d.params = fd.params.map Ty.eraseRanges) (hdret : d.ret = fd.ret.eraseRanges)
    (hdr : d.argumentRefinements = ((List.range fd.params.length).zip fd.params).map (fun x : Nat × Ty =>
      Pred.ofConjuncts (x.2.refinementPredicates.map (predBind (argumentRefinementEnv fd.params.length x.1)))))
    (htp : d.tparams = fd.tparams.length)
    (hnaP : ∀ p ∈ fd.params, p.NoTopApp)
    (hC : ∀ p ∈ C, p.kind = .value)
    (hτW : (∀ a ∈ ts', a.NoTapp) → ∀ (args : List ErasedTy) (res : ErasedTy),
      Ty.typeArgSorts (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)) =
        (reflectInstSig (ts'.map Ty.erase) args res).resolvedTypeArgs ι)
    (hf : fd.ret.ReadPredsAt (fun _ _ => True))
    {Qr : CallCond} (hQc : ∀ rsig targs, L.CallArgsPre cons ι η f rsig targs → Qr f rsig targs → Q f rsig targs)
    {nr nt₂ : Nat} (hretw : d.ret.WF nr nt₂ fd.params.length)
    (hcov : ∀ (g₀ : Check.Guide) (o₀ : ReflectSlotOut),
      (Expr.call (.funName f ts' es xs) labels positions args).reflectCases? B E path g₀ = some o₀ →
      o₀.ObligationsAll Obs → ReflectCasesCallsAll ι η Qr o₀.cases)
    (hres : ∀ (s : SymbolSig) (args' : List (Option Term)), Qr f s args' → ∀ ts'' : List Ty,
      Ty.typeArgSorts ts'' = s.resolvedTypeArgs ι →
      L.ResultHoldsAt cons L.standardModel f ts'' (symArgs ι η s.arguments args'))
    (hdecl : ∀ (us : List (Option Observation)) w, MathMeaning cons ι (ηΓ.bindArgs us)
        (d.ret.subst (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)) []) w →
      MathMeaning cons ι (ηΓ.bindArgs us)
        (fd.ret.subst (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)) []) w) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.call (.funName f ts' es xs) labels positions args) q rows Δ C Γ Φ R p E
      path ηΓ := by
  obtain ⟨fd', hfd', -, hsp, hsr⟩ := hagree.decls.sigs f sig hsig
  rw [hfd] at hfd'
  cases hfd'
  have hnaR : d.ret.NoTopApp := by
    rw [hdret, Ty.noTopApp_eraseRanges, hsr]
    exact hagree.noTopApp.1 f sig hsig
  have hptR : ∀ i, d.ret.reflectSlot = .tvar i → i < fd.tparams.length := by
    intro i hs
    rw [hdret, Ty.reflectSlot_eraseRanges] at hs
    have hwT : Tel.WF fd.rangeParams.length nt 0 (signatureTel fd.names fd.params fd.ret fd.eff) := by
      simpa only [Ty.WF] using hw
    obtain ⟨k, hk⟩ := Tel.result_wf_exists _ hwT
    rw [Tel.result_signatureTel] at hk
    exact Nat.lt_of_lt_of_le (Ty.lt_of_reflectSlot_tvar _ hk hs) hn
  have hrr : d.ret.ReadPredsAt (fun _ _ => True) := by
    rw [hdret]
    exact Ty.readPredsAt_eraseRanges_true hf
  exact Expr.MathMeaningAtIn.callReflect hr hD hcons hread hpar hctx hfd hT has hasw hesp hxs hnl hw hn hrw hps hη hΦ
    hL hQL hp hcq hsound hes hlv ih hsig hsp.symm hsr.symm hwf hd hap hdp hdret hdr htp hnaP hnaR hptR hC hτW hf hrr hQc hretw hcov
    hres hdecl

end Benitoite.Release.Refinement.Surface
