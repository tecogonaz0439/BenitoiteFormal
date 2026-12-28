import Benitoite.Release.Refinement.MathReadingExprControl
import Benitoite.Release.Refinement.Surface.ReflectTypedOperators
import Benitoite.Release.Refinement.Surface.ReflectOpRet

/-!
# 演算子の写しの値と、組込みの署名の結果の型の数学の意味

符号の反転（`E_Neg`）と二項演算（`E_Binary`）の検査は、結果の型を、演算子の表（`q.opPrim`）が選んだ組込みの署名
（`q.B.sig`）から作る。頭の探索が署名の依存列を型引数で具体化し（範囲の実引数は無い）、被演算子の型を足した文脈へずらし、
仮引数に被演算子の値の変数を当てた結果の型（`Surface.opRetTy1`・`Surface.opRetTy2`）を、検査器は案内の型と構造等号で照らす
（`Surface.CheckArguments.valsTel_one`・`Surface.CheckArguments.valsTel_two`）。

- 数学の意味の対応（`Surface.ReflectOpMathAgree`）: 写しの扱う演算子と被演算子の型について、表が選ぶ組込みの全ての署名で、
  写しの値の項（単項は被演算子を `.var 0` に、二項は左を `.var 1`、右を `.var 0` に置いた形）は、その結果の型の意味を
  満たす（`Surface.ReflectOpRetMeaning`）。符号の反転・加算・減算・乗算・商と余り・比較の分を置く。商と余りは、署名の
  仮引数の型の sort が全て整数であることも含む。比較は、被演算子の型の sort で作った比較の述語の真偽の観測が結果の型の意味を
  満たすこと（`Surface.ReflectCmpRetMeaning`）。
- 構文の判定からの帰結（`Surface.reflectOpRetOk_meaning`・`Surface.ReflectOpRetInputsAgree.math`）: 結果の型の形の判定
  （`Surface.reflectOpRetOk`）を通る署名は、意味の対応を満たす。篩の無い基本型と、整数の等式の篩の型は、依存列の具体化と
  値の代入で変わらない（`Surface.opRetTy1_base`・`Surface.opRetTy1_neg`・`Surface.opRetTy2_base`・`Surface.opRetTy2_addSub`・
  `Surface.opRetTy2_divMod`）。仮引数の型の sort は、判定の仮引数の照らし（`Surface.reflectOpParamsOk`）から得る。
- 規則の検査の成功（`Surface.Check.checkExprAt_neg_math`・`Surface.Check.checkExprAt_binary_math`）: 子は被演算子の型で検査
  され、被演算子の観測がその型の意味を満たせば、被演算子を置いた環境で結果の型の意味を満たす値は、部分型の証明書で
  検査の型の意味へ移る。
- 加算と減算の腕（`Surface.Expr.MathMeaningAtIn.binary_addSub`）: 二つの子の言明から式の言明を得る。
- 整数の定数の式（`Surface.Check.checkExprAt_intConst_math`）: 符号の反転・乗算・商と余りの写しは、被演算子が整数の定数の式
  （`Surface.Expr.reflectIntegerConstant?`）のとき、その子を写さず定数の値を使う。そのような式の検査が通れば、定数の整数の観測は
  検査の型の意味を満たす。括弧・定数の式（`E_Const`。局所を全て隠した文脈で検査する）・符号の反転の中へ、式の大きさで
  再帰する。篩の層と部分型の層は `Surface.Check.checkExprAt_layers_math` で外す。固定幅の整数の文字の値の項も整数の項
  （`Val.toTerm?`）なので、観測は整数である。
- 符号の反転と乗算の腕（`Surface.Expr.MathMeaningAtIn.neg`・`Surface.Expr.MathMeaningAtIn.binary_mul`）: 子の言明と、定数の側の
  整数の定数の式の意味から、式の言明を得る。
- 束ねた値の変数の実引数の検査（`Surface.CheckArguments.arg_var_math`）: 変数の観測は案内の型の意味を満たす。
- 被演算子の観測の sort（`Surface.Check.checkExprAt_binary_operands`）: 二項演算の検査は、仮引数に当てた被演算子の変数を
  案内の型で検査し、その型から仮引数の型への部分型の証明書を照らす（`Surface.CheckArguments.valsTel_two_args`）。依存列の
  具体化と正規化と値のずらしは sort を持つ型の sort を保つので、署名の仮引数の型の sort が整数なら、被演算子の観測は整数である。
- 比較の腕（`Surface.Expr.MathMeaningAtIn.binary_cmp`）: 二つの子の言明から式の言明を得る。写しは被演算子の型の sort で比較の
  述語を作り、署名の結果の型の篩は仮引数の型の sort で作る。篩を持つ署名では二つの sort が等しいことを、演算子の項目の照らし
  （`Surface.reflectOpOperandOk`）から得る（`Surface.ReflectOpOperandFits`）。述語の解釈は二つの項の解釈だけで決まる
  （`Surface.reflectCompare_interpret`）。
- 商と余りの腕（`Surface.Expr.MathMeaningAtIn.binary_divMod`）: 左の子の言明と、右の 0 でない整数の定数の式の意味から、式の言明を
  得る。左の観測が整数であることは、上の被演算子の観測の sort から得る。
-/
namespace Benitoite.Release.Refinement.Surface

/-- 演算子の規則が照らす単項の結果の型: 組込みの依存列を具体化し、被演算子を足した文脈へずらし、仮引数に被演算子の値の
変数を当てた依存列の結果の型。 -/
def opRetTy1 (q : CheckFormation.Input) (sg : PrimSig) (ts : List Ty) : Option Ty :=
  match Tel.shiftV 1 0 (CheckFormation.instTel q (CheckFormation.instRangeTel q [] sg.tel) ts []) with
  | .param _ _ rest => match CheckFormation.bindValueTel q (.var 0) rest with
    | .done a _ => some a
    | _ => none
  | _ => none

/-- 二項の結果の型: 左の仮引数に `.var 1`、右の仮引数に `.var 0` を当てる。 -/
def opRetTy2 (q : CheckFormation.Input) (sg : PrimSig) (ts : List Ty) : Option Ty :=
  match Tel.shiftV 2 0 (CheckFormation.instTel q (CheckFormation.instRangeTel q [] sg.tel) ts []) with
  | .param _ _ rest => match CheckFormation.bindValueTel q (.var 1) rest with
    | .param _ _ rest' => match CheckFormation.bindValueTel q (.var 0) rest' with
      | .done a _ => some a
      | _ => none
    | _ => none
  | _ => none

set_option maxHeartbeats 1000000 in
theorem opRetTy1_base {q : CheckFormation.Input} {sg : PrimSig} {ts : List Ty} {b : BaseTy} {r : Ty}
    (hr : sg.ret = .base b) (h : opRetTy1 q sg ts = some r) : r = .base b := by
  unfold opRetTy1 at h
  rw [PrimSig.tel, hr] at h
  rcases hn : sg.names with _ | ⟨n, ns⟩ <;> rcases hp : sg.params with _ | ⟨p, ps⟩ <;> rw [hn, hp] at h
  · simp [signatureTel, CheckFormation.instTel, CheckFormation.instRangeTel, Tel.rawBind, Tel.normWith, Tel.shiftV] at h
  · simp [signatureTel, CheckFormation.instTel, CheckFormation.instRangeTel, Tel.rawBind, Tel.normWith, Tel.shiftV] at h
  · simp [signatureTel, CheckFormation.instTel, CheckFormation.instRangeTel, Tel.rawBind, Tel.normWith, Tel.shiftV] at h
  · rcases ns with _ | ⟨n', ns'⟩ <;> rcases ps with _ | ⟨p', ps'⟩ <;>
      simp [signatureTel, CheckFormation.instTel, CheckFormation.instRangeTel, CheckFormation.bindValueTel, Tel.rawBind,
        Tel.normWith, Tel.shiftV, Ty.rawBind, Ty.normWith, Ty.shiftV] at h <;> exact h.symm

set_option maxHeartbeats 1000000 in
theorem opRetTy1_neg {q : CheckFormation.Input} {sg : PrimSig} {ts : List Ty} {b : BaseTy} {P : Pred} {r : Ty}
    (hP : reflectOpRetPred .neg sg.params = some P) (hr : sg.ret = .refined (.base b) P)
    (h : opRetTy1 q sg ts = some r) : r = .refined (.base b) P := by
  unfold opRetTy1 at h
  rw [PrimSig.tel, hr] at h
  rcases hp : sg.params with _ | ⟨p, _ | ⟨p', ps⟩⟩ <;> rw [hp] at hP <;> simp [reflectOpRetPred] at hP
  subst hP
  rw [hp] at h
  rcases hn : sg.names with _ | ⟨n, ns⟩ <;> rw [hn] at h
  · simp [signatureTel, CheckFormation.instTel, CheckFormation.instRangeTel, Tel.rawBind, Tel.normWith, Tel.shiftV] at h
  · simp [signatureTel, CheckFormation.instTel, CheckFormation.instRangeTel, CheckFormation.bindValueTel, Tel.rawBind,
      Tel.normWith, Tel.shiftV, Ty.rawBind, Ty.normWith, Ty.shiftV, Ty.refineNorm, Ty.packRefinements, Ty.core,
      Ty.refinementPredicates, Pred.conjuncts, Pred.ofConjuncts, predBind, termBind, termBind?, upValues,
      Tel.argumentsEnv, valEnv, typeEnvAt, SubstEnv.rangesOnly, Val.toTerm?, SubstEnv.up] at h
    exact h.symm

set_option maxHeartbeats 1000000 in
theorem opRetTy2_base {q : CheckFormation.Input} {sg : PrimSig} {ts : List Ty} {b : BaseTy} {r : Ty}
    (hr : sg.ret = .base b) (h : opRetTy2 q sg ts = some r) : r = .base b := by
  unfold opRetTy2 at h
  rw [PrimSig.tel, hr] at h
  rcases hn : sg.names with _ | ⟨n, _ | ⟨n', ns⟩⟩ <;> rcases hp : sg.params with _ | ⟨p, _ | ⟨p', ps⟩⟩ <;> rw [hn, hp] at h <;>
    (try rcases ns with _ | ⟨n'', ns'⟩) <;> (try rcases ps with _ | ⟨p'', ps'⟩) <;>
    simp [signatureTel, CheckFormation.instTel, CheckFormation.instRangeTel, CheckFormation.bindValueTel, Tel.rawBind,
      Tel.normWith, Tel.shiftV, Ty.rawBind, Ty.normWith, Ty.shiftV] at h <;> exact h.symm

set_option maxHeartbeats 1000000 in
/-- 加減の結果の型は、依存列の具体化と値の代入で変わらない。 -/
theorem opRetTy2_addSub {q : CheckFormation.Input} {sg : PrimSig} {ts : List Ty} {b : BaseTy} {P : Pred} {r : Ty}
    (hP : P = .eq (.var 0) (.add (.var 2) (.var 1)) ∨ P = .eq (.var 0) (.add (.var 2) (.neg (.var 1))))
    (hlen : sg.params.length = 2) (hr : sg.ret = .refined (.base b) P)
    (h : opRetTy2 q sg ts = some r) : r = .refined (.base b) P := by
  unfold opRetTy2 at h
  rw [PrimSig.tel, hr] at h
  rcases hp : sg.params with _ | ⟨p, _ | ⟨p', _ | ⟨p'', ps⟩⟩⟩ <;> rw [hp] at hlen <;> simp at hlen
  rw [hp] at h
  rcases hn : sg.names with _ | ⟨n, _ | ⟨n', ns⟩⟩ <;> rw [hn] at h <;>
    rcases hP with rfl | rfl <;>
    simp [signatureTel, CheckFormation.instTel, CheckFormation.instRangeTel, CheckFormation.bindValueTel, Tel.rawBind,
      Tel.normWith, Tel.shiftV, Ty.rawBind, Ty.normWith, Ty.shiftV, Ty.refineNorm, Ty.packRefinements, Ty.core,
      Ty.refinementPredicates, Pred.conjuncts, Pred.ofConjuncts, predBind, termBind, termBind?, upValues,
      Tel.argumentsEnv, valEnv, typeEnvAt, SubstEnv.rangesOnly, Val.toTerm?, SubstEnv.up] at h <;> exact h.symm

set_option maxHeartbeats 1000000 in
/-- 商と余りの結果の型は、依存列の具体化と値の代入で変わらない。 -/
theorem opRetTy2_divMod {q : CheckFormation.Input} {sg : PrimSig} {ts : List Ty} {b : BaseTy} {P : Pred} {r : Ty}
    (hP : P = .eq (.var 0) (.app (.builtin .intDiv) LogicBuiltin.intDiv.signature [some (.var 2), some (.var 1)]) ∨
      P = .eq (.var 0) (.app (.builtin .intMod) LogicBuiltin.intMod.signature [some (.var 2), some (.var 1)]))
    (hlen : sg.params.length = 2) (hr : sg.ret = .refined (.base b) P)
    (h : opRetTy2 q sg ts = some r) : r = .refined (.base b) P := by
  unfold opRetTy2 at h
  rw [PrimSig.tel, hr] at h
  rcases hp : sg.params with _ | ⟨p, _ | ⟨p', _ | ⟨p'', ps⟩⟩⟩ <;> rw [hp] at hlen <;> simp at hlen
  rw [hp] at h
  rcases hn : sg.names with _ | ⟨n, _ | ⟨n', ns⟩⟩ <;> rw [hn] at h <;>
    rcases hP with rfl | rfl <;>
    simp [signatureTel, CheckFormation.instTel, CheckFormation.instRangeTel, CheckFormation.bindValueTel, Tel.rawBind,
      Tel.normWith, Tel.shiftV, Ty.rawBind, Ty.normWith, Ty.shiftV, Ty.refineNorm, Ty.packRefinements, Ty.core,
      Ty.refinementPredicates, Pred.conjuncts, Pred.ofConjuncts, predBind, termBind, termBind?, upValues,
      Tel.argumentsEnv, valEnv, typeEnvAt, SubstEnv.rangesOnly, SubstEnv.up] at h <;> exact h.symm

/-- 比較の述語の解釈は、二つの項の解釈だけで決まる。 -/
theorem reflectCompare_interpret {o : BinOp} {s : ErasedTy} {a b a' b' : Term} {P P' : Pred} {ι : SymbolModel}
    {η η' : ObservationEnvModel} (h : reflectCompare o s a b = some P) (h' : reflectCompare o s a' b' = some P')
    (ha : a.interpret ι η = a'.interpret ι η') (hb : b.interpret ι η = b'.interpret ι η') :
    P.interpret ι η = P'.interpret ι η' := by
  have hA : ∀ s0, observeAs ι η s0 a = observeAs ι η' s0 a' := fun s0 => by simp only [observeAs, ha]
  have hB : ∀ s0, observeAs ι η s0 b = observeAs ι η' s0 b' := fun s0 => by simp only [observeAs, hb]
  have hIa : integerAs ι η a = integerAs ι η' a' := by simp only [integerAs, hA]
  have hIb : integerAs ι η b = integerAs ι η' b' := by simp only [integerAs, hB]
  cases o <;> cases s <;> (try rename_i s0; cases s0) <;>
    simp [reflectCompare, reflectComparison?, reflectScalarSort] at h h' <;> (try subst h h') <;>
    simp [Pred.interpret, Pred.atomValue, hA, hB, hIa, hIb]

/-- 消去が sort の型は、その sort を持つ。 -/
theorem Ty.sort?_of_erase {t : Ty} {s : «Sort»} (h : t.erase = .sort s) : t.sort? = some s := by
  cases t
  case refined a p =>
    simp only [Ty.erase] at h
    simp only [Ty.sort?]
    exact Ty.sort?_of_erase h
  case base b => cases b <;> simp [Ty.erase, Ty.sort?] at h ⊢ <;> exact h
  all_goals simp [Ty.erase, Ty.sort?] at h ⊢
  all_goals first | exact h | skip
termination_by t

set_option maxHeartbeats 4000000 in
/-- 比較の結果の型（真偽値と比較の述語の同値の篩）は、依存列の具体化と値の代入で変わらない。 -/
theorem opRetTy2_cmp {q : CheckFormation.Input} {sg : PrimSig} {ts : List Ty} {b : BaseTy} {o : BinOp}
    {s : «Sort»} {Pc : Pred} {r : Ty}
    (hPc : reflectCompare o (.sort s) (.var 2) (.var 1) = some Pc)
    (hlen : sg.params.length = 2) (hr : sg.ret = .refined (.base b) (predicateIff (boolCond (.var 0) true) Pc))
    (h : opRetTy2 q sg ts = some r) : r = .refined (.base b) (predicateIff (boolCond (.var 0) true) Pc) := by
  unfold opRetTy2 at h
  rw [PrimSig.tel, hr] at h
  rcases hp : sg.params with _ | ⟨p, _ | ⟨p', _ | ⟨p'', ps⟩⟩⟩ <;> rw [hp] at hlen <;> simp at hlen
  rw [hp] at h
  cases o <;> cases s <;>
    simp [reflectCompare, reflectComparison?, reflectScalarSort] at hPc <;> subst hPc <;>
    rcases hn : sg.names with _ | ⟨n, _ | ⟨n', ns⟩⟩ <;> rw [hn] at h <;>
    simp [signatureTel, CheckFormation.instTel, CheckFormation.instRangeTel, CheckFormation.bindValueTel, Tel.rawBind,
      Tel.normWith, Tel.shiftV, Ty.rawBind, Ty.normWith, Ty.shiftV, Ty.refineNorm, Ty.packRefinements, Ty.core,
      Ty.refinementPredicates, Pred.conjuncts, Pred.ofConjuncts, predBind, termBind, termBind?, upValues,
      Tel.argumentsEnv, valEnv, typeEnvAt, SubstEnv.rangesOnly, SubstEnv.up, predicateIff, boolCond] at h <;>
    exact h.symm

/-- 真偽値の sort の基本型は、真偽値の観測で意味を満たす。 -/
theorem MathMeaning.base_boolean {cons : ConName → Option ConDecl} {ι : SymbolModel} {η : ObservationEnvModel}
    {b : BaseTy} (hb : (Ty.base b).sort? = some .boolean) (us : List Ty) (x : Bool) :
    MathMeaning cons ι η ((Ty.base b).subst us []) (some (.boolean x)) :=
  MathMeaning.subst_of_base (MathMeaning.base_value (o := .boolean x) (by simpa [Observation.sort] using hb)
    (by simp [Observation.sort]) (by simp [Observation.sort]))


/-- 比較の写しの値の数学の意味の対応: 被演算子の型 `t` の消去が sort `s` なら、比較の述語（左を `.var 1`、右を `.var 0` に
置いたもの）の真偽の観測は、結果の型の意味を満たす。 -/
def ReflectCmpRetMeaning (q : CheckFormation.Input) (o : BinOp) (t : Ty) (sg : PrimSig) (ts : List Ty) : Prop :=
  ∀ r, opRetTy2 q sg ts = some r → r.Support (· ∈ q.atoms) ∧
    ∀ (s : «Sort») (P : Pred) (cons : ConName → Option ConDecl) (ι : SymbolModel) (η : ObservationEnvModel)
      (us : List Ty) (ol or : Option Observation),
      t.erase = .sort s → reflectCompare o (.sort s) (.var 1) (.var 0) = some P →
      MathMeaning cons ι ((η.withSelf ol).withSelf or) (r.subst us [])
        (some (.boolean (P.interpret ι ((η.withSelf ol).withSelf or))))

/-- 結果の型の形の判定を通り、篩の結果の型では仮引数の型の sort が被演算子の型の sort である比較の署名は、比較の写しの値の
数学の意味の対応を満たす。 -/
theorem reflectOpRetOk_cmp_meaning {q : CheckFormation.Input} {o : BinOp} {sg : PrimSig} {ts : List Ty} {t : Ty}
    (h : reflectOpRetOk (.binary o) sg = true)
    (hfit : (∃ x p, sg.ret = .refined x p) → ∀ a ∈ sg.params, a.sort? = t.sort?)
    (hcmp : (reflectComparison? o).isSome = true) : ReflectCmpRetMeaning q o t sg ts := by
  intro r hr
  have hsort : reflectOpRetSort (.binary o) = .boolean := by simp [reflectOpRetSort, hcmp]
  obtain ⟨b, hb, hshape⟩ := reflectOpRetOk_shape h
  rw [hsort] at hb
  rcases hshape with hret | ⟨P', hP', hret⟩
  · rw [opRetTy2_base hret hr]
    exact ⟨by simp [Ty.Support], fun s P cons ι η us ol or _ _ => MathMeaning.base_boolean hb us _⟩
  · have hfit' := hfit ⟨_, _, hret⟩
    rcases hp : sg.params with _ | ⟨p, _ | ⟨p2, _ | ⟨p3, ps⟩⟩⟩ <;> rw [hp] at hP' hfit'
    all_goals cases o <;> simp [reflectComparison?] at hcmp
    all_goals first
      | (simp [reflectOpRetPred] at hP'; done)
      | skip
    all_goals
      simp only [reflectOpRetPred] at hP'
      cases hs : p.sort? with
      | none => simp [hs] at hP'
      | some s' =>
        simp only [hs] at hP'
        obtain ⟨Pc, hPc, rfl⟩ := Option.map_eq_some_iff.mp hP'
        have hlen : sg.params.length = 2 := by rw [hp]; rfl
        rw [opRetTy2_cmp hPc hlen hret hr]
        refine ⟨by simp [Ty.Support], fun s P cons ι η us ol or herase hP => ?_⟩
        have hss : s' = s := by
          have h1 := hfit' p (by simp)
          rw [hs, Ty.sort?_of_erase herase] at h1
          exact Option.some.inj h1
        subst hss
        refine MathMeaning.subst_refined_iff.mpr ⟨MathMeaning.base_boolean hb us _, ?_⟩
        have hi := reflectCompare_interpret (ι := ι)
          (η := ((η.withSelf ol).withSelf or).withSelf (some (.boolean (P.interpret ι ((η.withSelf ol).withSelf or)))))
          (η' := (η.withSelf ol).withSelf or) hPc hP
          (by simp [Term.interpret, ObservationEnvModel.withSelf]) (by simp [Term.interpret, ObservationEnvModel.withSelf])
        simp [Pred.conjuncts, Pred.interpret, predicateIff, boolCond, Pred.atomValue, observeAs, Term.interpret,
          ObservationEnvModel.withSelf, Observation.sort, hi]
        cases Pred.interpret ι ((η.withSelf ol).withSelf or) P <;> simp [Observation.compare, Comparison.fromEqLt]


/-- 演算子の写しの値の項（単項は被演算子を `.var 0` に、二項は左を `.var 1`、右を `.var 0` に置いた形）が、演算子の規則の
照らす結果の型（`opRetTy1`・`opRetTy2`）の数学の意味を満たすこと。結果の型は型付けの原子の支持を持つ。乗算は、写しが
定数の側を係数にした値の項（`.scale`）である。商と余りは、署名の仮引数の型の sort が全て整数であることと、左の被演算子が整数
`n`、右が 0 でない整数 `k` の観測のとき、`n.tdiv k`・`n.tmod k` の整数の観測が結果の型の意味を満たすことである。比較は、被演算子の
型 `t` の消去の sort で作った比較の述語の真偽の観測が結果の型の意味を満たすこと（`ReflectCmpRetMeaning`）である。`/` は写しが
扱わない。 -/
def ReflectOpRetMeaning (q : CheckFormation.Input) (op : Operator) (t : Ty) (sg : PrimSig) (ts : List Ty) : Prop :=
  match op with
  | .neg => ∀ r, opRetTy1 q sg ts = some r → r.Support (· ∈ q.atoms) ∧
      ∀ (cons : ConName → Option ConDecl) (ι : SymbolModel) (η : ObservationEnvModel) (us : List Ty)
        (o : Option Observation),
        MathMeaning cons ι (η.withSelf o) (r.subst us []) ((Term.neg (.var 0)).interpret ι (η.withSelf o))
  | .binary .add => ∀ r, opRetTy2 q sg ts = some r → r.Support (· ∈ q.atoms) ∧
      ∀ (cons : ConName → Option ConDecl) (ι : SymbolModel) (η : ObservationEnvModel) (us : List Ty)
        (ol or : Option Observation),
        MathMeaning cons ι ((η.withSelf ol).withSelf or) (r.subst us [])
          ((Term.add (.var 1) (.var 0)).interpret ι ((η.withSelf ol).withSelf or))
  | .binary .sub => ∀ r, opRetTy2 q sg ts = some r → r.Support (· ∈ q.atoms) ∧
      ∀ (cons : ConName → Option ConDecl) (ι : SymbolModel) (η : ObservationEnvModel) (us : List Ty)
        (ol or : Option Observation),
        MathMeaning cons ι ((η.withSelf ol).withSelf or) (r.subst us [])
          ((Term.add (.var 1) (.neg (.var 0))).interpret ι ((η.withSelf ol).withSelf or))
  | .binary .mul => ∀ r, opRetTy2 q sg ts = some r → r.Support (· ∈ q.atoms) ∧
      ∀ (cons : ConName → Option ConDecl) (ι : SymbolModel) (η : ObservationEnvModel) (us : List Ty)
        (ol or : Option Observation) (k : Int),
        MathMeaning cons ι ((η.withSelf ol).withSelf or) (r.subst us [])
            ((Term.scale k (.var 0)).interpret ι ((η.withSelf ol).withSelf or)) ∧
          MathMeaning cons ι ((η.withSelf ol).withSelf or) (r.subst us [])
            ((Term.scale k (.var 1)).interpret ι ((η.withSelf ol).withSelf or))
  | .binary .intDiv => (∀ p ∈ sg.params, p.sort? = some .integer) ∧
      ∀ r, opRetTy2 q sg ts = some r → r.Support (· ∈ q.atoms) ∧
      ∀ (cons : ConName → Option ConDecl) (ι : SymbolModel) (η : ObservationEnvModel) (us : List Ty) (n k : Int),
        k ≠ 0 → MathMeaning cons ι ((η.withSelf (some (.integer n))).withSelf (some (.integer k))) (r.subst us [])
          (some (.integer (n.tdiv k)))
  | .binary .mod => (∀ p ∈ sg.params, p.sort? = some .integer) ∧
      ∀ r, opRetTy2 q sg ts = some r → r.Support (· ∈ q.atoms) ∧
      ∀ (cons : ConName → Option ConDecl) (ι : SymbolModel) (η : ObservationEnvModel) (us : List Ty) (n k : Int),
        k ≠ 0 → MathMeaning cons ι ((η.withSelf (some (.integer n))).withSelf (some (.integer k))) (r.subst us [])
          (some (.integer (n.tmod k)))
  | .binary o => (reflectComparison? o).isSome = true → ReflectCmpRetMeaning q o t sg ts

/-- 演算子の表と組込みの表の数学の意味の対応: 写しの扱う演算子と被演算子の型について、表が選ぶ組込みの全ての署名で、
写しの値の項は演算子の規則の照らす結果の型の意味を満たす。 -/
def ReflectOpMathAgree (q : Check.Input) : Prop :=
  ∀ op t slot b ts sg, reflectOpResultSlot op t = some slot → q.opPrim op t = some (b, ts) → q.B.sig b = some sg →
    ReflectOpRetMeaning q.formation op t sg ts

/-- 整数の sort の基本型は、整数の観測で意味を満たす。 -/
theorem MathMeaning.base_integer {cons : ConName → Option ConDecl} {ι : SymbolModel} {η : ObservationEnvModel}
    {b : BaseTy} (hb : (Ty.base b).sort? = some .integer) (us : List Ty) (n : Int) :
    MathMeaning cons ι η ((Ty.base b).subst us []) (some (.integer n)) :=
  MathMeaning.subst_of_base (MathMeaning.base_value (o := .integer n) (by simpa [Observation.sort] using hb)
    (by simp [Observation.sort]) (by simp [Observation.sort]))

/-- 結果の型の形の判定を通る署名は、演算子の写しの値の数学の意味の対応を満たす。 -/
theorem reflectOpRetOk_meaning {q : CheckFormation.Input} {op : Operator} {t : Ty} {sg : PrimSig} {ts : List Ty}
    (h : reflectOpRetOk op sg = true) (hfit : ReflectOpOperandFits op t sg) : ReflectOpRetMeaning q op t sg ts := by
  have hpar := reflectOpRetOk_params h
  obtain ⟨b, hb, hshape⟩ := reflectOpRetOk_shape h
  cases op with
  | neg =>
    intro r hr
    rcases hshape with hret | ⟨P, hP, hret⟩
    · rw [opRetTy1_base hret hr]
      refine ⟨by simp [Ty.Support], fun cons ι η us o => ?_⟩
      exact MathMeaning.base_integer hb us _
    · rw [opRetTy1_neg hP hret hr]
      refine ⟨by simp [Ty.Support], fun cons ι η us o => ?_⟩
      rcases hp : sg.params with _ | ⟨p, _ | ⟨p', ps⟩⟩ <;> rw [hp] at hP <;> simp [reflectOpRetPred] at hP
      subst hP
      refine MathMeaning.subst_refined_iff.mpr ⟨MathMeaning.base_integer hb us _, ?_⟩
      simp [Pred.conjuncts, Pred.interpret, Pred.atomValue, integerAs, observeAs, Term.interpret,
        ObservationEnvModel.withSelf, Observation.sort]
  | binary o =>
    cases o with
    | add =>
      intro r hr
      rcases hshape with hret | ⟨P, hP, hret⟩
      · rw [opRetTy2_base hret hr]
        exact ⟨by simp [Ty.Support], fun cons ι η us ol or => MathMeaning.base_integer hb us _⟩
      · have hlen : sg.params.length = 2 := by
          rcases hp : sg.params with _ | ⟨p, _ | ⟨p', _ | ⟨p'', ps⟩⟩⟩ <;> rw [hp] at hP <;> simp [reflectOpRetPred] at hP ⊢
        have hP' : P = .eq (.var 0) (.add (.var 2) (.var 1)) := by
          rcases hp : sg.params with _ | ⟨p, _ | ⟨p', _ | ⟨p'', ps⟩⟩⟩ <;> rw [hp] at hP <;> simp [reflectOpRetPred] at hP
          exact hP.symm
        rw [opRetTy2_addSub (.inl hP') hlen hret hr]
        refine ⟨by simp [Ty.Support], fun cons ι η us ol or => ?_⟩
        subst hP'
        refine MathMeaning.subst_refined_iff.mpr ⟨MathMeaning.base_integer hb us _, ?_⟩
        simp [Pred.conjuncts, Pred.interpret, Pred.atomValue, integerAs, observeAs, Term.interpret,
          ObservationEnvModel.withSelf, Observation.sort]
    | sub =>
      intro r hr
      rcases hshape with hret | ⟨P, hP, hret⟩
      · rw [opRetTy2_base hret hr]
        exact ⟨by simp [Ty.Support], fun cons ι η us ol or => MathMeaning.base_integer hb us _⟩
      · have hlen : sg.params.length = 2 := by
          rcases hp : sg.params with _ | ⟨p, _ | ⟨p', _ | ⟨p'', ps⟩⟩⟩ <;> rw [hp] at hP <;> simp [reflectOpRetPred] at hP ⊢
        have hP' : P = .eq (.var 0) (.add (.var 2) (.neg (.var 1))) := by
          rcases hp : sg.params with _ | ⟨p, _ | ⟨p', _ | ⟨p'', ps⟩⟩⟩ <;> rw [hp] at hP <;> simp [reflectOpRetPred] at hP
          exact hP.symm
        rw [opRetTy2_addSub (.inr hP') hlen hret hr]
        refine ⟨by simp [Ty.Support], fun cons ι η us ol or => ?_⟩
        subst hP'
        refine MathMeaning.subst_refined_iff.mpr ⟨MathMeaning.base_integer hb us _, ?_⟩
        simp [Pred.conjuncts, Pred.interpret, Pred.atomValue, integerAs, observeAs, Term.interpret,
          ObservationEnvModel.withSelf, Observation.sort]
    | mul =>
      intro r hr
      rcases hshape with hret | ⟨P, hP, hret⟩
      · rw [opRetTy2_base hret hr]
        exact ⟨by simp [Ty.Support], fun cons ι η us ol or k =>
          ⟨MathMeaning.base_integer hb us _, MathMeaning.base_integer hb us _⟩⟩
      · rcases hp : sg.params with _ | ⟨p, _ | ⟨p', _ | ⟨p'', ps⟩⟩⟩ <;> rw [hp] at hP <;>
          simp [reflectOpRetPred, reflectCompare] at hP
        split at hP <;> simp [reflectComparison?] at hP
    | intDiv =>
      refine ⟨reflectOpParamsOk_integer (by rfl) hpar, ?_⟩
      intro r hr
      rcases hshape with hret | ⟨P, hP, hret⟩
      · rw [opRetTy2_base hret hr]
        exact ⟨by simp [Ty.Support], fun cons ι η us n k _ => MathMeaning.base_integer hb us _⟩
      · have hlen : sg.params.length = 2 := by
          rcases hp : sg.params with _ | ⟨p, _ | ⟨p', _ | ⟨p'', ps⟩⟩⟩ <;> rw [hp] at hP <;> simp [reflectOpRetPred] at hP ⊢
        have hP' : P = .eq (.var 0) (.app (.builtin .intDiv) LogicBuiltin.intDiv.signature
            [some (.var 2), some (.var 1)]) := by
          rcases hp : sg.params with _ | ⟨p, _ | ⟨p', _ | ⟨p'', ps⟩⟩⟩ <;> rw [hp] at hP <;> simp [reflectOpRetPred] at hP
          exact hP.symm
        rw [opRetTy2_divMod (.inl hP') hlen hret hr]
        refine ⟨by simp [Ty.Support], fun cons ι η us n k hk => ?_⟩
        subst hP'
        refine MathMeaning.subst_refined_iff.mpr ⟨MathMeaning.base_integer hb us _, ?_⟩
        simp [Pred.conjuncts, Pred.interpret, Pred.atomValue, integerAs, observeAs, Term.interpret,
          ObservationEnvModel.withSelf, Observation.sort, symArgs, LogicBuiltin.signature, SymbolModel.applyRef,
          LogicBuiltin.eval, hk, Observation.alignTo, SortSlot.viewSort, SortSlot.resolve]
    | mod =>
      refine ⟨reflectOpParamsOk_integer (by rfl) hpar, ?_⟩
      intro r hr
      rcases hshape with hret | ⟨P, hP, hret⟩
      · rw [opRetTy2_base hret hr]
        exact ⟨by simp [Ty.Support], fun cons ι η us n k _ => MathMeaning.base_integer hb us _⟩
      · have hlen : sg.params.length = 2 := by
          rcases hp : sg.params with _ | ⟨p, _ | ⟨p', _ | ⟨p'', ps⟩⟩⟩ <;> rw [hp] at hP <;> simp [reflectOpRetPred] at hP ⊢
        have hP' : P = .eq (.var 0) (.app (.builtin .intMod) LogicBuiltin.intMod.signature
            [some (.var 2), some (.var 1)]) := by
          rcases hp : sg.params with _ | ⟨p, _ | ⟨p', _ | ⟨p'', ps⟩⟩⟩ <;> rw [hp] at hP <;> simp [reflectOpRetPred] at hP
          exact hP.symm
        rw [opRetTy2_divMod (.inr hP') hlen hret hr]
        refine ⟨by simp [Ty.Support], fun cons ι η us n k hk => ?_⟩
        subst hP'
        refine MathMeaning.subst_refined_iff.mpr ⟨MathMeaning.base_integer hb us _, ?_⟩
        simp [Pred.conjuncts, Pred.interpret, Pred.atomValue, integerAs, observeAs, Term.interpret,
          ObservationEnvModel.withSelf, Observation.sort, symArgs, LogicBuiltin.signature, SymbolModel.applyRef,
          LogicBuiltin.eval, hk, Observation.alignTo, SortSlot.viewSort, SortSlot.resolve]
    | _ => exact fun hcmp => reflectOpRetOk_cmp_meaning h (hfit (by simp [reflectOpRetSort, hcmp])) hcmp

/-- 結果の型の形の対応は、数学の意味の対応を与える。 -/
theorem ReflectOpRetInputsAgree.math {q : Check.Input} (h : ReflectOpRetInputsAgree q) : ReflectOpMathAgree q :=
  fun op t slot b ts sg hs hop hsg =>
    reflectOpRetOk_meaning (h op t slot b ts hs hop sg hsg).1 (h op t slot b ts hs hop sg hsg).2

/-- 範囲の実引数の無い組込みの名前の頭の探索が返す依存列は、組込みの依存列を型引数で具体化したもの。 -/
theorem CheckArguments.head_primName_nil_tel {q : CheckFormation.Input} {D : Declarations} {B : Builtins}
    {sat : SatDec} {admits : AdmitsDec} {admitsR : RangeAdmitsDec} {caller : List Bool} {C : TypeCtx} {Γ : Ctx}
    {path : List Nat} {b : PrimName} {ts : List Ty} {es : List Eff} {g : HeadGuide} {t : Tel} {ds : List DictEv}
    (h : CheckArguments.head q D B sat admits admitsR caller C Γ path (.primName b ts es []) g = some (t, ds)) :
    ∃ sg, B.sig b = some sg ∧ t = CheckFormation.instTel q (CheckFormation.instRangeTel q [] sg.tel) ts es := by
  cases g <;> simp only [CheckArguments.head, reduceCtorEq] at h
  simp only [closedRanges] at h
  cases hb : B.sig b with
  | none => simp [hb] at h
  | some sg =>
    simp only [hb, Option.bind_eq_bind, Option.bind_some] at h
    have h2 : (if (_ : Bool) = true then some ((_ : Tel), ([] : List DictEv)) else none) = some (t, ds) := h
    split at h2
    · cases h2; exact ⟨sg, rfl, rfl⟩
    · cases h2

/-- 一つの値で依存列を具体化する検査が通れば、依存列は仮引数を一つ持ち、値を当てた続きは結果の型で終わり、その型は照らす
型と構造等号で等しい。 -/
theorem CheckArguments.valsTel_one {q : CheckFormation.Input} {D : Declarations} {B : Builtins} {sat : SatDec}
    {C : TypeCtx} {Γ0 : Ctx} {k : Nat} {Γ : Ctx} {Φ : List Pred} {limit : Nat} {path : List Nat} {v : Val}
    {T : Tel} {r : Ty} {e : Eff} {gs : List ElemGuide}
    (h : CheckArguments.valsTel q D B sat C Γ0 k Γ Φ limit path [v] T r e gs = true) :
    ∃ n a rest a' e', T = .param n a rest ∧ CheckFormation.bindValueTel q v rest = .done a' e' ∧
      CheckCompare.rawTyEq q.atoms a' r = true := by
  match T, gs, h with
  | .param n a rest, .mk b g c :: gs, h =>
    simp only [CheckArguments.valsTel, Bool.and_eq_true] at h
    obtain ⟨-, -, -, h⟩ := h
    match hb : CheckFormation.bindValueTel q v rest, gs, h with
    | .done a' e', [], h =>
      simp only [CheckArguments.valsTel, Bool.and_eq_true] at h
      exact ⟨n, a, rest, a', e', rfl, hb, h.1⟩
    | .done _ _, _ :: _, h => simp [CheckArguments.valsTel] at h
    | .param .., _, h => simp [CheckArguments.valsTel] at h
  | .done .., _, h => simp [CheckArguments.valsTel] at h
  | .param .., [], h => simp [CheckArguments.valsTel] at h

/-- 符号の反転の規則（`E_Neg`）の数学の読みの検査の成功: 子は被演算子の型 `lt`（案内の演算子の型）で検査され、被演算子の観測 `o` が `lt` の
意味を満たせば、写しの値（`o` の整数の符号を反転した観測）は検査の型の意味を満たす。 -/
theorem Check.checkExprAt_neg_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {t : Ty} {x : Expr} {a : Ty} {ε : Eff} {hh : Check.Hints} {gx : Check.Guide}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hops : ReflectOpMathAgree q)
    (hint : t.reflectInteger = true) (ha : a.Support (· ∈ q.formation.atoms)) (hhs : hh.Support q.formation.atoms)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.neg t x) a ε (.node .E_Neg hh [gx]) = true)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    ∃ lt, hh.operatorTypes [t] = [lt] ∧ Check.checkExprAt q rows Δ C Γ Φ R .other (Check.child path 0) x lt ε gx = true ∧
      ∀ o, MathMeaning cons ι ηΓ (lt.subst ts []) o →
        MathMeaning cons ι ηΓ (a.subst ts []) (some (.integer (-Observation.integerD o))) := by
  obtain ⟨b, ts', sg, ds, lt, hop, hhd, hlt, hx, hv, hsub⟩ := Check.checkExprAt_neg (p := p) hc
  refine ⟨lt, hlt, hx, fun o hm => ?_⟩
  unfold Check.head at hhd
  obtain ⟨psig, hpsig, rfl⟩ := CheckArguments.head_primName_nil_tel hhd
  unfold Check.valsTel at hv
  obtain ⟨n, a0, rest, a', e', hT, hbind, heq⟩ := CheckArguments.valsTel_one hv
  have hret : opRetTy1 q.formation psig ts' = some a' := by
    simp only [opRetTy1, hT, hbind]
  have hslot : reflectOpResultSlot .neg t = some (.fixed .integer) := by simp [reflectOpResultSlot, hint]
  have hmean := hops .neg t _ b ts' psig hslot hop hpsig
  obtain ⟨hsa, hmm⟩ := hmean a' hret
  have hty : a' = hh.ty 0 := (CheckCompare.rawTyEq_spec hsa (hhs.ty 0)).mp heq
  subst hty
  have hη' : ObservationEnvModel.MathCtxSubst cons ι ts (ηΓ.withSelf o) (bindParams Γ [lt]) :=
    hη.extend hm
  have hΦ' : ∀ x ∈ liftMany 1 Φ, x.interpret ι (ηΓ.withSelf o) = true := by
    intro x hx'
    have hx2 : x ∈ Φ.map Pred.lift := hx'
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx2
    rw [Pred.interpret_lift_withSelf]
    exact hΦ y hy
  have hval := hmm cons ι ηΓ ts o
  have hv' : (Term.neg (.var 0)).interpret ι (ηΓ.withSelf o) = some (.integer (-Observation.integerD o)) := by
    simp [Term.interpret, ObservationEnvModel.withSelf]
  rw [hv'] at hval
  simp only [Check.subtype, hr] at hsub
  have ha' : (a.shiftV 1 0).Support (· ∈ q.formation.atoms) := (Ty.support_shiftV_iff _ _ _ _).mpr ha
  have hm' := LeCertificate.checkAs_math_transfer_subst hD (hhs.ty 0) ha' (hhs.le 0) hsub hη' hΦ' _ hval
  exact MathMeaning.unshift_withSelf_subst hη.1 hm'

/-- 二つの値で依存列を具体化する検査が通れば、依存列は仮引数を二つ持ち、値を順に当てた続きは結果の型で終わり、その型は照らす
型と構造等号で等しい。 -/
theorem CheckArguments.valsTel_two {q : CheckFormation.Input} {D : Declarations} {B : Builtins} {sat : SatDec}
    {C : TypeCtx} {Γ0 : Ctx} {k : Nat} {Γ : Ctx} {Φ : List Pred} {limit : Nat} {path : List Nat} {v w : Val}
    {T : Tel} {r : Ty} {e : Eff} {gs : List ElemGuide}
    (h : CheckArguments.valsTel q D B sat C Γ0 k Γ Φ limit path [v, w] T r e gs = true) :
    ∃ n a rest n' a'' rest' a' e', T = .param n a rest ∧ CheckFormation.bindValueTel q v rest = .param n' a'' rest' ∧
      CheckFormation.bindValueTel q w rest' = .done a' e' ∧ CheckCompare.rawTyEq q.atoms a' r = true := by
  match T, gs, h with
  | .param n a rest, .mk b g c :: gs, h =>
    simp only [CheckArguments.valsTel, Bool.and_eq_true] at h
    obtain ⟨-, -, -, h⟩ := h
    match hb : CheckFormation.bindValueTel q v rest, gs, h with
    | .param n' a'' rest', .mk b' g' c' :: gs', h =>
      simp only [CheckArguments.valsTel, Bool.and_eq_true] at h
      obtain ⟨-, -, -, h⟩ := h
      match hb' : CheckFormation.bindValueTel q w rest', gs', h with
      | .done a' e', [], h =>
        simp only [CheckArguments.valsTel, Bool.and_eq_true] at h
        exact ⟨n, a, rest, n', a'', rest', a', e', rfl, hb, hb', h.1⟩
      | .done _ _, _ :: _, h => simp [CheckArguments.valsTel] at h
      | .param .., _, h => simp [CheckArguments.valsTel] at h
    | .param .., [], h => simp [CheckArguments.valsTel] at h
    | .done .., _, h => simp [CheckArguments.valsTel] at h
  | .done .., _, h => simp [CheckArguments.valsTel] at h
  | .param .., [], h => simp [CheckArguments.valsTel] at h

/-- 二項演算の規則（`E_Binary`）の数学の読みの検査の成功: 子は被演算子の型 `lt`・`ut` で検査され、被演算子の観測
`ol`・`or` がその意味を満たせば、検査の型の意味は、二つの観測を置いた環境で結果の型の意味を満たす値から得られる。 -/
theorem Check.checkExprAt_binary_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {op : BinOp} {t : Ty} {l r : Expr} {a : Ty} {ε : Eff} {hh : Check.Hints}
    {gl gr : Check.Guide}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (ha : a.Support (· ∈ q.formation.atoms)) (hhs : hh.Support q.formation.atoms)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.binary op t l r) a ε (.node .E_Binary hh [gl, gr]) = true)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    ∃ b ts' sg lt ut, q.opPrim (.binary op) t = some (b, ts') ∧ q.B.sig b = some sg ∧ hh.operatorTypes [t, t] = [lt, ut] ∧
      Check.checkExprAt q rows Δ C Γ Φ R .other (Check.child path 0) l lt ε gl = true ∧
      Check.checkExprAt q rows Δ C Γ Φ R .other (Check.child path 1) r ut ε gr = true ∧
      ∃ rt, opRetTy2 q.formation sg ts' = some rt ∧
        ((rt.Support (· ∈ q.formation.atoms)) →
        ∀ ol or v, MathMeaning cons ι ηΓ (lt.subst ts []) ol → MathMeaning cons ι ηΓ (ut.subst ts []) or →
          MathMeaning cons ι ((ηΓ.withSelf ol).withSelf or) (rt.subst ts []) v →
          MathMeaning cons ι ηΓ (a.subst ts []) v) := by
  obtain ⟨b, ts', sg, ds, lt, ut, hop, hhd, hlu, hl, hr', hv, hsub⟩ := Check.checkExprAt_binary (p := p) hc
  unfold Check.head at hhd
  obtain ⟨psig, hpsig, rfl⟩ := CheckArguments.head_primName_nil_tel hhd
  unfold Check.valsTel at hv
  obtain ⟨n, a0, rest, n', a1, rest', a', e', hT, hb1, hb2, heq⟩ := CheckArguments.valsTel_two hv
  have hret : opRetTy2 q.formation psig ts' = some a' := by
    simp only [opRetTy2, hT, hb1, hb2]
  refine ⟨b, ts', psig, lt, ut, hop, hpsig, hlu, hl, hr', a', hret, fun hsa ol or v hml hmu hval => ?_⟩
  have hty : a' = hh.ty 0 := (CheckCompare.rawTyEq_spec hsa (hhs.ty 0)).mp heq
  subst hty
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
  simp only [Check.subtype, hr] at hsub
  have ha' : (a.shiftV 2 0).Support (· ∈ q.formation.atoms) := (Ty.support_shiftV_iff _ _ _ _).mpr ha
  have hm' := LeCertificate.checkAs_math_transfer_subst hD (hhs.ty 0) ha' (hhs.le 0) hsub hη' hΦ' _ hval
  rw [← Ty.shiftV_add a 1 1] at hm'
  exact MathMeaning.unshift_withSelf_subst hη.1 (MathMeaning.unshift_withSelf_subst
    (fun t ht => hη.1 t ht) hm')

section
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}

/-- 加算と減算（`E_Binary`）: 二つの子の言明から、式の言明を得る。写しの値は二つの被演算子の値の項の和（減算は右の符号を
反転した和）であり、その解釈は、演算子の表が選んだ組込みの署名の結果の型の意味を満たす（`ReflectOpMathAgree`）。 -/
theorem Expr.MathMeaningAtIn.binary_addSub {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {op : BinOp} {t : Ty} {l r : Expr} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hop : op = .add ∨ op = .sub) (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (hops : ReflectOpMathAgree q) (hes : Check.ExprSupport q (.binary op t l r)) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ihl : Expr.MathMeaningAtIn Obs cons ι ts η Q B l q rows Δ C Γ Φ R .other E path ηΓ)
    (ihr : Expr.MathMeaningAtIn Obs cons ι ts η Q B r q rows Δ C Γ Φ R .other E path ηΓ) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.binary op t l r) q rows Δ C Γ Φ R p E path ηΓ := by
  have ht : t.Support (· ∈ q.formation.atoms) := hes.1
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_binary B op t l r)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hp ha hg hc ho hObs hcvr
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  have hcmp : reflectComparison? op = none := by rcases hop with rfl | rfl <;> rfl
  have ho' : (if !t.reflectInteger then none
      else (l.reflectCases? B E path (reflectChild gs 0)).bind fun ol =>
        (r.reflectCases? B E path (reflectChild gs 1)).bind fun or =>
        (reflectCombine [ol.cases, or.cases] fun
          | [(some a, sa), (some b, sb)] => if sa == .sort .integer && sb == .sort .integer then
              some (some (if op == .add then .add a b else .add a (.neg b)), .sort .integer) else none
          | _ => none).map fun cs => { cases := cs, obligations := ol.obligations ++ or.obligations }) = some o := by
    rcases hop with rfl | rfl <;> exact ho
  clear ho
  split at ho'
  · cases ho'
  rename_i hint
  have hint : t.reflectInteger = true := by simpa using hint
  obtain ⟨ol, hol, ho'⟩ := Option.bind_eq_some_iff.mp ho'
  obtain ⟨or, hor, ho'⟩ := Option.bind_eq_some_iff.mp ho'
  obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp ho'
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨rr, hh, hrr, hn, hl⟩
  · rw [hp] at hu
    subst hu
    rw [Check.checkExprAt.eq_def] at hc
    simp at hc
  · rw [hp] at hn
    subst hn
    simp only [List.mem_singleton] at hrr
    subst hrr
    match gs, hl with
    | [gl, gr], _ =>
      have hs : hh.Support q.formation.atoms ∧ gl.Support q.formation.atoms ∧ gr.Support q.formation.atoms := by
        simp only [Check.Guide.Support, Check.GuidesSupport] at hg
        exact ⟨hg.1, hg.2.1, hg.2.2.1⟩
      obtain ⟨b, ts', sg, lt, ut, hopr, hsg, hlu, hcl, hcr, rt, hrt, hfin⟩ :=
        Check.checkExprAt_binary_math (p := p) hr hD ha hs.1 hc hη hΦ
      have hlus : lt.Support (· ∈ q.formation.atoms) ∧ ut.Support (· ∈ q.formation.atoms) := by
        have h1 := hs.1.operatorTypes (show Ty.SupportList (· ∈ q.formation.atoms) [t, t] from ⟨ht, ht, trivial⟩)
        rw [hlu] at h1
        exact ⟨h1.1, h1.2.1⟩
      have hml := ihl (Check.child path' 0) gl lt ε ol hlus.1 hs.2.1 hcl hol (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
      have hmr := ihr (Check.child path' 1) gr ut ε or hlus.2 hs.2.2 hcr hor (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
      have hslot : reflectOpResultSlot (.binary op) t = some (.fixed .integer) := by
        rcases hop with rfl | rfl <;> simp [reflectOpResultSlot, hint]
      have hmean := hops (.binary op) t _ b ts' sg hslot hopr hsg
      refine reflectCombine_meaning
        (Ms := [MathMeaning cons ι ηΓ (lt.subst ts []), MathMeaning cons ι ηΓ (ut.subst ts [])])
        (.cons hml (.cons hmr .nil)) ?_ ?_ hcs
      · intro xs v hx hb t' ht'
        rcases xs with _ | ⟨⟨oa, sa⟩, _ | ⟨⟨ob, sb⟩, _ | ⟨_, _⟩⟩⟩ <;> (try simp at hb)
        rcases oa with _ | a1 <;> rcases ob with _ | b1 <;> simp at hb
        obtain ⟨-, rfl⟩ := hb
        have h1 := hx (some a1, sa) (by simp) a1 rfl
        have h2 := hx (some b1, sb) (by simp) b1 rfl
        simp only [Option.some.injEq] at ht'
        subst ht'
        split <;> simp [Term.CallsAll, h1, h2]
      · intro xs v hx hb
        rcases xs with _ | ⟨⟨oa, sa⟩, _ | ⟨⟨ob, sb⟩, _ | ⟨_, _⟩⟩⟩ <;> (try simp at hb)
        rcases oa with _ | a1 <;> rcases ob with _ | b1 <;> simp at hb
        obtain ⟨-, rfl⟩ := hb
        obtain ⟨h1, h2⟩ : MathMeaning cons ι ηΓ (lt.subst ts []) (a1.interpret ι η) ∧
            MathMeaning cons ι ηΓ (ut.subst ts []) (b1.interpret ι η) := by
          cases hx with
          | cons h1 hx => cases hx with
            | cons h2 _ => exact ⟨by simpa using h1, by simpa using h2⟩
        refine ⟨?_, by simp⟩
        rcases hop with rfl | rfl
        · obtain ⟨hsa, hmm⟩ := hmean rt hrt
          have hv := hmm cons ι ηΓ ts (a1.interpret ι η) (b1.interpret ι η)
          refine hfin hsa _ _ _ h1 h2 ?_
          simpa [Term.interpret, ObservationEnvModel.withSelf] using hv
        · obtain ⟨hsa, hmm⟩ := hmean rt hrt
          have hv := hmm cons ι ηΓ ts (a1.interpret ι η) (b1.interpret ι η)
          refine hfin hsa _ _ _ h1 h2 ?_
          simpa [Term.interpret, ObservationEnvModel.withSelf] using hv
    | [], h => cases h
    | [_], h => cases h
    | _ :: _ :: _ :: _, h => cases h

end

section
variable {ι : SymbolModel} {ts : List Ty} {Obs : MetricObligation → Prop}

/-- 整数の定数の式が値を持てば、値の項の解釈は定数の整数の観測である。 -/
theorem Expr.reflectIntegerConstant?_value (η : ObservationEnvModel) (x : Expr) {k : Int}
    (h : x.reflectIntegerConstant? = some k) (v : Val) (t : Term) (hv : x.valueOf? = some v)
    (ht : v.toTerm? = some t) : t.interpret ι η = some (.integer k) := by
  cases x
  all_goals first | (simp [Expr.reflectIntegerConstant?] at h; done) | skip
  case paren e =>
    exact Expr.reflectIntegerConstant?_value η e (by simpa [Expr.reflectIntegerConstant?] using h) v t
      (by simpa [Expr.valueOf?] using hv) ht
  case constE => simp [Expr.valueOf?] at hv
  case neg => simp [Expr.valueOf?] at hv
  case literal l =>
    cases l <;> simp [Expr.reflectIntegerConstant?] at h <;>
      simp [Expr.valueOf?, Literal.toConst] at hv <;> subst hv <;> simp [Val.toTerm?] at ht <;> subst ht <;>
      simp [Term.interpret, ← h, Integer64Literal.toValue, Integer64Value.toInt]
  case negInt m =>
    simp [Expr.reflectIntegerConstant?] at h
    simp [Expr.valueOf?] at hv
    subst hv
    simp [Val.toTerm?] at ht
    subst ht
    simp [Term.interpret, ← h, Integer64Magnitude.negValue, Integer64Value.toInt]
  all_goals
    simp [Expr.reflectIntegerConstant?] at h
    simp [Expr.valueOf?] at hv
    subst hv
    simp [Val.toTerm?] at ht
    subst ht
    simp [Term.interpret, ← h]
termination_by x

private theorem guideSupport_one {s : List Atom} {r : Check.Rule} {h : Check.Hints} {g' : Check.Guide}
    (hs : (Check.Guide.node r h [g']).Support s) : h.Support s ∧ g'.Support s := by
  simp only [Check.Guide.Support, Check.GuidesSupport] at hs
  exact ⟨hs.1, hs.2.1⟩

set_option hygiene false in
local macro "peeled_inv_tac" : tactic => `(tactic| (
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
          | [g'] =>
            first
              | exact ⟨hh, g', rfl, by simpa using hc⟩
              | exact ⟨hh, g', rfl⟩
              | (exfalso
                 simp only [Check.Guide.reflectPeel] at hp
                 have h1 := Check.Guide.reflectPeel_sizeOf g'
                 rw [hp] at h1
                 simp only [Check.Guide.node.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec] at h1
                 omega)
          | [] => simp at hc
          | _ :: _ :: _ => simp at hc)))

/-- 層を外した案内で括弧の式を検査に通せば、案内は括弧の規則の節点で、中の式を同じ型で検査に通す。 -/
theorem Check.checkExprAt_paren_peeled_inv {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {x : Expr} {a : Ty} {ε : Eff}
    {g : Check.Guide} (hp : g.reflectPeel = g)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.paren x) a ε g = true) :
    ∃ hh ge, g = .node .E_Paren hh [ge] ∧ Check.checkExprAt q rows Δ C Γ Φ R p (Check.child path 0) x a ε ge = true := by
  peeled_inv_tac

/-- 層を外した案内で定数の式を検査に通せば、案内は定数の式の規則の節点である。 -/
theorem Check.checkExprAt_constE_peeled_inv {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {t : Ty} {x : Expr} {a : Ty} {ε : Eff}
    {g : Check.Guide} (hp : g.reflectPeel = g)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.constE t x) a ε g = true) :
    ∃ hh ge, g = .node .E_Const hh [ge] := by
  peeled_inv_tac

/-- 層を外した案内で符号の反転の式を検査に通せば、案内は符号の反転の規則の節点である。 -/
theorem Check.checkExprAt_neg_peeled_inv {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {t : Ty} {x : Expr} {a : Ty} {ε : Eff}
    {g : Check.Guide} (hp : g.reflectPeel = g)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.neg t x) a ε g = true) :
    ∃ hh ge, g = .node .E_Neg hh [ge] := by
  peeled_inv_tac


/-- 篩の層（`E_Refine`）と部分型の層（`E_Sub`）を外す: 層を外した案内での検査が観測 `obs` で検査の型の意味を満たし、式の値の
項の解釈が `obs` であれば、全ての案内での検査が `obs` で検査の型の意味を満たす。 -/
theorem Check.checkExprAt_layers_math {cons : ConName → Option ConDecl} {e : Expr} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    {path' : List Nat} (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) {obs : Option Observation}
    (hval : ∀ v t, e.valueOf? = some v → v.toTerm? = some t → t.interpret ι ηΓ = obs)
    (hnode : ∀ (g : Check.Guide) (a : Ty) (ε : Eff), g.reflectPeel = g → a.Support (· ∈ q.formation.atoms) →
      g.Support q.formation.atoms → Check.checkExprAt q rows Δ C Γ Φ R p path' e a ε g = true →
      MathMeaning cons ι ηΓ (a.subst ts []) obs) :
    (g : Check.Guide) → (a : Ty) → (ε : Eff) → a.Support (· ∈ q.formation.atoms) →
    g.Support q.formation.atoms → Check.checkExprAt q rows Δ C Γ Φ R p path' e a ε g = true →
    MathMeaning cons ι ηΓ (a.subst ts []) obs
  | g, a, ε, ha, hg, hc => by
    rcases Check.Guide.reflectPeel_cases g with he | ⟨r, h, g', hr', hgeq, he⟩
    · exact hnode g a ε he ha hg hc
    · rw [hgeq] at hc hg
      obtain ⟨hh, hg'⟩ := guideSupport_one hg
      rcases hr' with rfl | rfl | rfl
      · rw [Check.checkExprAt.eq_def] at hc
        simp only [Bool.and_eq_true, Check.allChecks] at hc
        obtain ⟨_, hc⟩ := hc
        split at hc
        · rename_i v hv
          split at hc
          · rename_i t' s ht' hs
            simp only [Bool.and_eq_true] at hc
            have hv' : t'.interpret ι ηΓ = obs := by
              first
                | exact hval v t' hv ht'
                | exact hval v t' hv.symm ht'.symm
                | exact hval v t' hv ht'.symm
                | exact hval v t' hv.symm ht'
            have heq := (CheckCompare.rawTyEq_spec
              (show (Ty.refined (h.ty 0) (h.pred 0)).Support (· ∈ q.formation.atoms) from hh.ty 0) ha).mp hc.1
            subst heq
            have ih := Check.checkExprAt_layers_math hr hD hη hΦ hval hnode g' (h.ty 0) ε (hh.ty 0) hg' hc.2.1
            have hpf := hc.2.2.2.1
            rw [hr] at hpf
            have hgoal := LogicCertificate.checkAt_math_holds_subst hpf hη hΦ
            rw [Pred.interpret_open] at hgoal
            rw [← hv'] at ih ⊢
            exact MathMeaning.subst_refined_iff.mpr ⟨ih, (Pred.interpret_conjuncts _ _).mp hgoal⟩
          · simp at hc
        · simp at hc
      · obtain ⟨hc', htr⟩ := Check.checkExprAt_sub_math hr hD ha hh hc hη hΦ
        exact htr _ (Check.checkExprAt_layers_math hr hD hη hΦ hval hnode g' (h.ty 0) (h.eff 0) (hh.ty 0) hg' hc')
      · rw [Check.checkExprAt.eq_def] at hc
        simp at hc
termination_by g => sizeOf g
decreasing_by
  all_goals simp_wf
  all_goals subst hgeq
  all_goals (try simp)
  all_goals (try omega)

/-- 局所を全て隠した文脈は、どの環境でも型引数を代入した文脈の意味を満たす（型のある位置が無い）。 -/
theorem ObservationEnvModel.MathCtxSubst.hide {cons ι ts} {η : ObservationEnvModel} {Γ : Ctx}
    (h : ObservationEnvModel.MathCtxSubst cons ι ts η Γ) :
    ObservationEnvModel.MathCtxSubst cons ι ts η (Γ.map fun _ => none) :=
  ⟨h.1, fun i a hi => by simp at hi⟩

/-- 整数の定数の式の検査の型の数学の意味: 写しが整数の定数と読む式（`Expr.reflectIntegerConstant?`）の検査が通れば、定数の
整数の観測は検査の型の意味を満たす。定数の式（`E_Const`）の中は、局所を全て隠した文脈と事実の無い前提で検査する。 -/
theorem Check.checkExprAt_intConst_math {cons : ConName → Option ConDecl} (x : Expr) {k : Int} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    {path : List Nat} {a : Ty} {ε : Eff} {g : Check.Guide} {ηΓ : ObservationEnvModel}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hops : ReflectOpMathAgree q)
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ y ∈ Φ, y.interpret ι ηΓ = true)
    (hk : x.reflectIntegerConstant? = some k) (hes : Check.ExprSupport q x) (ha : a.Support (· ∈ q.formation.atoms))
    (hg : g.Support q.formation.atoms) (hc : Check.checkExprAt q rows Δ C Γ Φ R p path x a ε g = true) :
    MathMeaning cons ι ηΓ (a.subst ts []) (some (.integer k)) := by
  refine Check.checkExprAt_layers_math hr hD hη hΦ
    (fun v t hv ht => Expr.reflectIntegerConstant?_value ηΓ x hk v t hv ht) ?_ g a ε ha hg hc
  intro g' a' ε' hp ha' hg' hc'
  clear hc hg
  have hk0 := hk
  cases x
  all_goals first | (simp [Expr.reflectIntegerConstant?] at hk; done) | skip
  case paren e =>
    obtain ⟨hh, ge, rfl, hce⟩ := Check.checkExprAt_paren_peeled_inv hp hc'
    exact Check.checkExprAt_intConst_math e hr hD hops hη hΦ (by simpa [Expr.reflectIntegerConstant?] using hk)
      hes ha' (guideSupport_one hg').2 hce
  case constE t body =>
    obtain ⟨hh, gb, rfl⟩ := Check.checkExprAt_constE_peeled_inv hp hc'
    obtain ⟨hta, hcb⟩ := Check.reflectChecker_const (Δ := Δ) (Φ := Φ) (p := p) (hh := hh) (gb := gb) hc'
    have hta := (CheckCompare.rawTyEq_spec hes.1 ha').mp hta
    subst hta
    simp only [Expr.reflectIntegerConstant?] at hk
    split at hk
    · exact Check.checkExprAt_intConst_math body (q := q.forConstant path) hr hD hops (ObservationEnvModel.MathCtxSubst.hide hη) (fun _ hy => by cases hy) hk hes.2
        hes.1 (guideSupport_one hg').2 hcb
    · cases hk
  case neg t y =>
    obtain ⟨hh, gy, rfl⟩ := Check.checkExprAt_neg_peeled_inv hp hc'
    simp only [Expr.reflectIntegerConstant?] at hk
    split at hk
    · rename_i hint
      obtain ⟨k', hk', rfl⟩ := Option.map_eq_some_iff.mp hk
      have hs := guideSupport_one hg'
      obtain ⟨lt, hlt, hcy, hfin⟩ := Check.checkExprAt_neg_math hr hD hops hint ha' hs.1 hc' hη hΦ
      have hlts : lt.Support (· ∈ q.formation.atoms) := by
        have h1 := hs.1.operatorTypes (show Ty.SupportList (· ∈ q.formation.atoms) [t] from ⟨hes.1, trivial⟩)
        rw [hlt] at h1
        exact h1.1
      have hm := Check.checkExprAt_intConst_math y hr hD hops hη hΦ hk' hes.2 hlts hs.2 hcy
      simpa [Observation.integerD] using hfin _ hm
    · cases hk
  case literal l =>
    cases l <;> simp only [Expr.reflectIntegerConstant?, reduceCtorEq] at hk <;>
    · have h1 := Expr.reflectIntegerConstant?_value (ι := ι) ηΓ _ hk0 _ _ rfl rfl
      have h2 := Check.checkExprAt_leaf_mathValue (cons := cons) rfl hr hD hη hΦ rfl g' a' ε' ha' hg' hc'
      first | (rw [h1] at h2; exact h2) | simpa [h1] using h2
  all_goals
    have h1 := Expr.reflectIntegerConstant?_value (ι := ι) ηΓ _ hk0 _ _ rfl rfl
    have h2 := Check.checkExprAt_leaf_mathValue (cons := cons) rfl hr hD hη hΦ rfl g' a' ε' ha' hg' hc'
    first | (rw [h1] at h2; exact h2) | simpa [h1] using h2
termination_by x

/-- 一つの真の場合の列の意味: 値の項の解釈が `M` を満たし、項が呼出しを持たなければ、場合の列は意味を満たす。 -/
theorem reflectCasesMeaning_single {η : ObservationEnvModel} {Q : CallCond} {M : Option Observation → Prop}
    {t : Term} {s : ErasedTy} (hc : t.CallsAll Q) (hm : M (t.interpret ι η)) :
    ReflectCasesMeaning ι η Q M [(.truth, some t, s)] := by
  refine ⟨?_, ⟨_, List.mem_singleton_self _, by simp [Pred.interpret, Pred.atomValue]⟩, ?_⟩
  · intro c hc'
    simp only [List.mem_singleton] at hc'
    subst hc'
    exact ⟨by simp [Pred.CallsAll, Pred.atomCallsAll], fun _ t' ht' => by simp only [Option.some.injEq] at ht'; subst ht'; exact hc⟩
  · intro c hc' _
    simp only [List.mem_singleton] at hc'
    subst hc'
    simpa using hm

/-- 符号の反転（`E_Neg`）: 子の言明から、式の言明を得る。被演算子が整数の定数の式なら、写しは定数の符号を反転した値で、
その観測は整数の定数の式の検査の型の意味（`Check.checkExprAt_intConst_math`）から得る。 -/
theorem Expr.MathMeaningAtIn.neg {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {t : Ty} {x : Expr} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {η : ObservationEnvModel}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (hops : ReflectOpMathAgree q) (hes : Check.ExprSupport q (.neg t x)) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ihx : Expr.MathMeaningAtIn Obs cons ι ts η Q B x q rows Δ C Γ Φ R .other E path ηΓ) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.neg t x) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_neg B t x)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hp ha hg hc ho hObs hcvr
  obtain ⟨hh, gx, rfl⟩ := Check.checkExprAt_neg_peeled_inv hp hc
  have hs := guideSupport_one hg
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  have hgs' : gs = [gx] := by
    rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨rr, hh', -, hn, -⟩
    · rw [hp] at hu
      cases hu
    · rw [hp] at hn
      cases hn
      rfl
  subst hgs'
  split at ho
  · cases ho
  rename_i hint
  have hint : t.reflectInteger = true := by simpa using hint
  obtain ⟨lt, hlt, hcx, hfin⟩ := Check.checkExprAt_neg_math hr hD hops hint ha hs.1 hc hη hΦ
  have hlts : lt.Support (· ∈ q.formation.atoms) := by
    have h1 := hs.1.operatorTypes (show Ty.SupportList (· ∈ q.formation.atoms) [t] from ⟨hes.1, trivial⟩)
    rw [hlt] at h1
    exact h1.1
  split at ho
  · rename_i k hk
    cases ho
    have hm := Check.checkExprAt_intConst_math x hr hD hops hη hΦ hk hes.2 hlts hs.2 hcx
    exact reflectCasesMeaning_single (by simp [Term.CallsAll])
      (by simpa [Term.interpret, Observation.integerD] using hfin _ hm)
  · obtain ⟨ox, hox, ho⟩ := Option.bind_eq_some_iff.mp ho
    obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp ho
    have hmx := ihx (Check.child path' 0) gx lt ε ox hlts hs.2 hcx hox (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
    refine reflectCombine_meaning (Ms := [MathMeaning cons ι ηΓ (lt.subst ts [])]) (.cons hmx .nil) ?_ ?_ hcs
    · intro xs v hx hb t' ht'
      rcases xs with _ | ⟨⟨oa, sa⟩, _ | ⟨_, _⟩⟩ <;> (try simp at hb)
      rcases oa with _ | a1 <;> simp at hb
      obtain ⟨-, rfl⟩ := hb
      have h1 := hx (some a1, sa) (by simp) a1 rfl
      simp only [Option.some.injEq] at ht'
      subst ht'
      simp [Term.CallsAll, h1]
    · intro xs v hx hb
      rcases xs with _ | ⟨⟨oa, sa⟩, _ | ⟨_, _⟩⟩ <;> (try simp at hb)
      rcases oa with _ | a1 <;> simp at hb
      obtain ⟨-, rfl⟩ := hb
      have h1 : MathMeaning cons ι ηΓ (lt.subst ts []) (a1.interpret ι η) := by
        cases hx with
        | cons h1 _ => simpa using h1
      exact ⟨by simpa [Term.interpret] using hfin _ h1, by simp⟩

/-- 乗算（`E_Binary`）: 二つの子の言明から、式の言明を得る。写しは、整数の定数の被演算子の側を係数にした、他方の被演算子の
値の項の倍（`Term.scale`）である。定数の側の観測は、整数の定数の式の検査の型の意味（`Check.checkExprAt_intConst_math`）から
得る。 -/
theorem Expr.MathMeaningAtIn.binary_mul {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {t : Ty} {l r : Expr} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {η : ObservationEnvModel}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (hops : ReflectOpMathAgree q) (hes : Check.ExprSupport q (.binary .mul t l r)) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ihl : Expr.MathMeaningAtIn Obs cons ι ts η Q B l q rows Δ C Γ Φ R .other E path ηΓ)
    (ihr : Expr.MathMeaningAtIn Obs cons ι ts η Q B r q rows Δ C Γ Φ R .other E path ηΓ) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.binary .mul t l r) q rows Δ C Γ Φ R p E path ηΓ := by
  have ht : t.Support (· ∈ q.formation.atoms) := hes.1
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_binary B .mul t l r)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hp ha hg hc ho hObs hcvr
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  have ho' : (if !t.reflectInteger then none
      else match l.reflectIntegerConstant?, r.reflectIntegerConstant? with
        | some k, _ => (r.reflectCases? B E path (reflectChild gs 1)).bind fun or =>
            (reflectCombine [or.cases] fun
              | [(some b, sb)] => if sb == .sort .integer then some (some (.scale k b), .sort .integer) else none
              | _ => none).map fun cs => { cases := cs, obligations := or.obligations }
        | none, some k => (l.reflectCases? B E path (reflectChild gs 0)).bind fun ol =>
            (reflectCombine [ol.cases] fun
              | [(some a, sa)] => if sa == .sort .integer then some (some (.scale k a), .sort .integer) else none
              | _ => none).map fun cs => { cases := cs, obligations := ol.obligations }
        | none, none => none) = some o := ho
  clear ho
  split at ho'
  · cases ho'
  rename_i hint
  have hint : t.reflectInteger = true := by simpa using hint
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨rr, hh, hrr, hn, hl⟩
  · rw [hp] at hu
    subst hu
    rw [Check.checkExprAt.eq_def] at hc
    simp at hc
  rw [hp] at hn
  subst hn
  simp only [List.mem_singleton] at hrr
  subst hrr
  match gs, hl with
  | [gl, gr], _ =>
    have hs : hh.Support q.formation.atoms ∧ gl.Support q.formation.atoms ∧ gr.Support q.formation.atoms := by
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      exact ⟨hg.1, hg.2.1, hg.2.2.1⟩
    obtain ⟨b, ts', sg, lt, ut, hopr, hsg, hlu, hcl, hcr, rt, hrt, hfin⟩ :=
      Check.checkExprAt_binary_math (p := p) hr hD ha hs.1 hc hη hΦ
    have hlus : lt.Support (· ∈ q.formation.atoms) ∧ ut.Support (· ∈ q.formation.atoms) := by
      have h1 := hs.1.operatorTypes (show Ty.SupportList (· ∈ q.formation.atoms) [t, t] from ⟨ht, ht, trivial⟩)
      rw [hlu] at h1
      exact ⟨h1.1, h1.2.1⟩
    have hslot : reflectOpResultSlot (.binary .mul) t = some (.fixed .integer) := by
      simp [reflectOpResultSlot, hint]
    obtain ⟨hsa, hmm⟩ := hops (.binary .mul) t _ b ts' sg hslot hopr hsg rt hrt
    have hcalls : ∀ (k : Int) (xs : List ReflectValue) (v : ReflectValue),
        (∀ x ∈ xs, ∀ t, x.1 = some t → t.CallsAll Q) →
        ((fun
          | [(some b, sb)] => if sb == .sort .integer then some (some (Term.scale k b), ErasedTy.sort .integer) else none
          | _ => none) : List ReflectValue → Option ReflectValue) xs = some v →
        ∀ t, v.1 = some t → t.CallsAll Q := by
      intro k xs v hx hb t' ht'
      rcases xs with _ | ⟨⟨oa, sa⟩, _ | ⟨_, _⟩⟩ <;> (try simp at hb)
      rcases oa with _ | a1 <;> simp at hb
      obtain ⟨-, rfl⟩ := hb
      have h1 := hx (some a1, sa) (by simp) a1 rfl
      simp only [Option.some.injEq] at ht'
      subst ht'
      simp [Term.CallsAll, h1]
    cases hk : l.reflectIntegerConstant? with
    | some k =>
      rw [hk] at ho'
      obtain ⟨or, hor, ho'⟩ := Option.bind_eq_some_iff.mp ho'
      obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp ho'
      have hml := Check.checkExprAt_intConst_math l hr hD hops hη hΦ hk hes.2.1 hlus.1 hs.2.1 hcl
      have hmr := ihr (Check.child path' 1) gr ut ε or hlus.2 hs.2.2 hcr hor (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
      refine reflectCombine_meaning (Ms := [MathMeaning cons ι ηΓ (ut.subst ts [])]) (.cons hmr .nil)
        (hcalls k) ?_ hcs
      intro xs v hx hb
      rcases xs with _ | ⟨⟨oa, sa⟩, _ | ⟨_, _⟩⟩ <;> (try simp at hb)
      rcases oa with _ | a1 <;> simp at hb
      obtain ⟨-, rfl⟩ := hb
      have h2 : MathMeaning cons ι ηΓ (ut.subst ts []) (a1.interpret ι η) := by
        cases hx with
        | cons h2 _ => simpa using h2
      refine ⟨?_, by simp⟩
      have hv := (hmm cons ι ηΓ ts (some (.integer k)) (a1.interpret ι η) k).1
      refine hfin hsa _ _ _ hml h2 ?_
      simpa [Term.interpret, ObservationEnvModel.withSelf] using hv
    | none =>
    cases hk2 : r.reflectIntegerConstant? with
    | none => rw [hk, hk2] at ho'; cases ho'
    | some k =>
      rw [hk, hk2] at ho'
      obtain ⟨ol, hol, ho'⟩ := Option.bind_eq_some_iff.mp ho'
      obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp ho'
      have hml := ihl (Check.child path' 0) gl lt ε ol hlus.1 hs.2.1 hcl hol (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
      have hmr := Check.checkExprAt_intConst_math r hr hD hops hη hΦ hk2 hes.2.2 hlus.2 hs.2.2 hcr
      refine reflectCombine_meaning (Ms := [MathMeaning cons ι ηΓ (lt.subst ts [])]) (.cons hml .nil)
        (hcalls k) ?_ hcs
      intro xs v hx hb
      rcases xs with _ | ⟨⟨oa, sa⟩, _ | ⟨_, _⟩⟩ <;> (try simp at hb)
      rcases oa with _ | a1 <;> simp at hb
      obtain ⟨-, rfl⟩ := hb
      have h1 : MathMeaning cons ι ηΓ (lt.subst ts []) (a1.interpret ι η) := by
        cases hx with
        | cons h1 _ => simpa using h1
      refine ⟨?_, by simp⟩
      have hv := (hmm cons ι ηΓ ts (a1.interpret ι η) (some (.integer k)) k).2
      refine hfin hsa _ _ _ h1 hmr ?_
      simpa [Term.interpret, ObservationEnvModel.withSelf] using hv
  | [], h => cases h
  | [_], h => cases h
  | _ :: _ :: _ :: _, h => cases h

end

/-- 束ねた値の変数（番号が `k` より小さい）の実引数の検査が数学の読みで通れば、変数の観測は案内の型の意味を満たす。案内は
変数（文脈の型と構造等号）か篩の証明（中の案内の型の意味と篩の証明）で、辞書の案内は、辞書の値が `k` だけずれた変数か変数で
ない値なので当たらない。 -/
theorem CheckArguments.arg_var_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : CheckFormation.Input} {D : Declarations} {B : Builtins} {sat : SatDec}
    {C : TypeCtx} {Γ0 : Ctx} {k : Nat} {Γ : Ctx} {Φ : List Pred} {limit : Nat} {j : Nat} {η : ObservationEnvModel}
    (hr : q.reading = .math) (hj : j < k) (hctx : CheckFormation.CtxSupport q.atoms Γ)
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts η Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι η = true) :
    (g : ArgGuide) → (path : List Nat) → (b : Ty) → b.Support (· ∈ q.atoms) → g.Support q.atoms →
    CheckArguments.arg q D B sat C Γ0 k Γ Φ limit path (.var j) b g = true →
    MathMeaning cons ι η (b.subst ts []) (η j)
  | .var, path, b, hb, _, h => by
    simp only [CheckArguments.arg] at h
    split at h
    · rename_i b' hb'
      simp only [Bool.and_eq_true] at h
      have heq := (CheckCompare.rawTyEq_spec (hctx j b' hb') hb).mp h.1
      subst heq
      exact hη.2 j b' hb'
    · cases h
  | .dictionary d b0 g0, path, b, _, _, h => by
    simp only [CheckArguments.arg, Bool.and_eq_true] at h
    have h1 := h.1
    cases d <;> simp [DictEv.toVal, Val.rename, CheckArguments.valueEq] at h1 <;> omega
  | .refine base pred s proof g, path, b, hb, hg, h => by
    simp only [CheckArguments.arg, Val.toTerm?, Bool.and_eq_true] at h
    obtain ⟨heq, hin, -, -, -, hpf, -⟩ := h
    have hbase : (Ty.refined base pred).Support (· ∈ q.atoms) := hg.1
    have heq := (CheckCompare.rawTyEq_spec hbase hb).mp heq
    subst heq
    have ih := CheckArguments.arg_var_math hr hj hctx hη hΦ g (path ++ [0]) base hg.1 hg.2 hin
    rw [hr] at hpf
    have hgoal := LogicCertificate.checkAt_math_holds_subst hpf hη hΦ
    rw [Pred.interpret_open] at hgoal
    have hv : (Term.var j).interpret ι η = η j := by simp [Term.interpret]
    rw [← hv] at ih ⊢
    exact MathMeaning.subst_refined_iff.mpr ⟨ih, (Pred.interpret_conjuncts _ _).mp hgoal⟩
  | .const, _, _, _, _, h => by simp [CheckArguments.arg] at h
  | .con, _, _, _, _, h => by simp [CheckArguments.arg] at h
  | .list _, _, _, _, _, h => by simp [CheckArguments.arg] at h
  | .conFields _ _, _, _, _, _, h => by simp [CheckArguments.arg] at h

/-- 型の正規化は、sort を持つ型の sort を保つ。 -/
theorem Ty.sort?_normWith_of_isSome (s : List Atom) (a : Ty) (h : a.sort?.isSome = true) :
    (Ty.normWith s a).sort? = a.sort? := by
  cases a
  case refined a p =>
    simp only [Ty.normWith, Ty.sort?_refineNorm]
    simp only [Ty.sort?] at h ⊢
    exact Ty.sort?_normWith_of_isSome s a h
  case dependentFn => simp [Ty.sort?] at h
  all_goals first | rfl | simp [Ty.normWith, Ty.sort?] at h ⊢
termination_by a

/-- 整数の sort の型は、どの原子の条件でも支持を持つ（基本型と、その篩の型だけ）。 -/
theorem Ty.support_of_sort_integer (P : Atom → Prop) (a : Ty) (h : a.sort? = some .integer) : a.Support P := by
  cases a
  case refined a p =>
    simp only [Ty.sort?] at h
    exact Ty.support_of_sort_integer P a h
  all_goals first | (simp [Ty.Support]; done) | (simp [Ty.sort?] at h; done) | skip
termination_by a

/-- 二つの値で依存列を具体化する検査の、値ごとの実引数の検査と、案内の型から仮引数の型への証明書。 -/
theorem CheckArguments.valsTel_two_args {q : CheckFormation.Input} {D : Declarations} {B : Builtins} {sat : SatDec}
    {C : TypeCtx} {Γ0 : Ctx} {k : Nat} {Γ : Ctx} {Φ : List Pred} {limit : Nat} {path : List Nat} {v w : Val}
    {T : Tel} {r : Ty} {e : Eff} {gs : List ElemGuide}
    (h : CheckArguments.valsTel q D B sat C Γ0 k Γ Φ limit path [v, w] T r e gs = true) :
    ∃ n a rest n' a'' rest' b g c b' g' c', T = .param n a rest ∧ gs = [.mk b g c, .mk b' g' c'] ∧
      CheckArguments.arg q D B sat C Γ0 k Γ Φ limit (path ++ [1]) v b g = true ∧
      CheckSubtyping.LeCertificate.checkAs (r := q.reading) q.atoms D.core Γ Φ limit b a c = true ∧
      CheckFormation.bindValueTel q v rest = .param n' a'' rest' ∧
      CheckArguments.arg q D B sat C Γ0 k Γ Φ limit (path ++ [2] ++ [1]) w b' g' = true ∧
      CheckSubtyping.LeCertificate.checkAs (r := q.reading) q.atoms D.core Γ Φ limit b' a'' c' = true := by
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
        exact ⟨n, a, rest, n', a'', rest', b, g, c, b', g', c', rfl, rfl, ha1, hc1, hb, ha2, hc2⟩
      | .done _ _, _ :: _, h => simp [CheckArguments.valsTel] at h
      | .param .., _, h => simp [CheckArguments.valsTel] at h
    | .param .., [], h => simp [CheckArguments.valsTel] at h
    | .done .., _, h => simp [CheckArguments.valsTel] at h
  | .done .., _, h => simp [CheckArguments.valsTel] at h
  | .param .., [], h => simp [CheckArguments.valsTel] at h

/-- 代入と正規化は、sort を持つ型の sort を保つ。 -/
theorem Ty.sort?_normWith_rawBind {s : List Atom} {θ : SubstEnv} {a : Ty} {srt : «Sort»} (h : a.sort? = some srt) :
    (Ty.normWith s (Ty.rawBind θ a)).sort? = some srt := by
  have h1 : (Ty.rawBind θ a).sort? = some srt := by rw [Ty.sort?_rawBind_of_isSome _ _ (by rw [h]; rfl), h]
  rw [Ty.sort?_normWith_of_isSome _ _ (by rw [h1]; rfl), h1]

theorem Observation.eq_integer_of_sort {ob : Observation} (h : ob.sort = .integer) : ∃ n, ob = .integer n := by
  cases ob <;> simp [Observation.sort] at h
  exact ⟨_, rfl⟩

/-- 観測が整数の sort の型の意味を満たせば、観測は整数である。 -/
theorem MathMeaning.integer_of_sort {cons : ConName → Option ConDecl} {ι : SymbolModel} {η : ObservationEnvModel}
    {a : Ty} {ts : List Ty} {o : Option Observation} (h : MathMeaning cons ι η (a.subst ts []) o)
    (hs : a.sort? = some .integer) : ∃ n, o = some (.integer n) := by
  obtain ⟨ob, rfl, hob⟩ := MathMeaning.subst_observed h hs
  obtain ⟨n, rfl⟩ := Observation.eq_integer_of_sort hob
  exact ⟨n, rfl⟩

/-- 具体化と正規化と値のずらしは、sort を持つ型の sort を保つ。 -/
theorem Ty.sort?_inst_chain (s : List Atom) (θ0 θ1 : SubstEnv) (k c : Nat) (p : Ty) (hp : p.sort?.isSome = true) :
    (Ty.shiftV k c (Ty.normWith s (Ty.rawBind θ1 (Ty.normWith s (Ty.rawBind θ0 p))))).sort? = p.sort? := by
  have h1 : (Ty.rawBind θ0 p).sort? = p.sort? := Ty.sort?_rawBind_of_isSome _ _ hp
  have h2 : (Ty.normWith s (Ty.rawBind θ0 p)).sort? = p.sort? := by
    rw [Ty.sort?_normWith_of_isSome _ _ (by rw [h1]; exact hp), h1]
  have h3 : (Ty.rawBind θ1 (Ty.normWith s (Ty.rawBind θ0 p))).sort? = p.sort? := by
    rw [Ty.sort?_rawBind_of_isSome _ _ (by rw [h2]; exact hp), h2]
  rw [Ty.sort?_shiftV, Ty.sort?_normWith_of_isSome _ _ (by rw [h3]; exact hp), h3]

/-- 二項演算の規則（`E_Binary`）の数学の読みの検査の成功: 被演算子の観測が被演算子の型の意味を満たせば、署名の仮引数の型が
全て整数の sort なら、二つの観測は整数である（依存列の具体化の検査が、仮引数に当てた変数を案内の型で検査し、仮引数の型への証明書を
照らす）。 -/
theorem Check.checkExprAt_binary_operands {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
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
          (∀ p ∈ sg.params, p.sort? = some .integer) → (∃ n, ol = some (.integer n)) ∧ ∃ n, or = some (.integer n)) := by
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
  obtain ⟨⟨hbb, hg, hc1⟩, ⟨hbb', hg', hc2⟩, -⟩ := hga
  simp only [hr] at hcs1 hcs2
  have hm1 := CheckArguments.arg_var_math (cons := cons) (ts := ts) hr (by decide : 1 < 2) hctx' hη' hΦ' g _ bb hbb hg
    harg1
  have hm2 := CheckArguments.arg_var_math (cons := cons) (ts := ts) hr (by decide : 0 < 2) hctx' hη' hΦ' g' _ bb' hbb' hg'
    harg2
  simp only [PrimSig.tel] at hT hb1
  cases hns : psig.names with
  | nil => simp [hns, signatureTel, CheckFormation.instTel, CheckFormation.instRangeTel, Tel.rawBind, Tel.normWith,
      Tel.shiftV] at hT
  | cons n0 ns =>
  cases hps : psig.params with
  | nil => simp [hns, hps, signatureTel, CheckFormation.instTel, CheckFormation.instRangeTel, Tel.rawBind,
      Tel.normWith, Tel.shiftV] at hT
  | cons p0 ps =>
  simp only [hns, hps, signatureTel, CheckFormation.instTel, CheckFormation.instRangeTel, Tel.rawBind, Tel.normWith,
    Tel.shiftV, Tel.param.injEq] at hT
  obtain ⟨-, rfl, rfl⟩ := hT
  intro hall
  refine ⟨?_, ?_⟩
  · have hs0 : p0.sort? = some .integer := hall p0 (by simp)
    have hsa := Ty.sort?_inst_chain q.formation.atoms (SubstEnv.rangesOnly []) (typeEnvAt 0 ts' []) 2 0 p0
      (by rw [hs0]; rfl)
    rw [hs0] at hsa
    have hm := LeCertificate.checkAs_math_transfer_subst hD hbb (Ty.support_of_sort_integer _ _ hsa) hc1 hcs1 hη' hΦ'
      _ hm1
    exact MathMeaning.integer_of_sort hm hsa
  · cases ns with
    | nil => simp [signatureTel, Tel.rawBind, Tel.normWith, Tel.shiftV, CheckFormation.bindValueTel] at hb1
    | cons n1 ns' =>
    cases ps with
    | nil => simp [signatureTel, Tel.rawBind, Tel.normWith, Tel.shiftV, CheckFormation.bindValueTel] at hb1
    | cons p1 ps' =>
    have hs1 : p1.sort? = some .integer := hall p1 (by simp)
    simp only [signatureTel, Tel.rawBind, Tel.normWith, Tel.shiftV, CheckFormation.bindValueTel,
      Tel.param.injEq] at hb1
    obtain ⟨-, ha1, -⟩ := hb1
    have hsb : a1.sort? = some .integer := by
      first | rw [← ha1] | rw [ha1]
      apply Ty.sort?_normWith_rawBind
      rw [Ty.sort?_shiftV]
      apply Ty.sort?_normWith_rawBind
      apply Ty.sort?_normWith_rawBind
      exact hs1
    have hm := LeCertificate.checkAs_math_transfer_subst hD hbb' (Ty.support_of_sort_integer _ _ hsb) hc2 hcs2 hη' hΦ'
      _ hm2
    exact MathMeaning.integer_of_sort hm hsb

/-- 商と余りの組込みの適用の項の解釈: 左が整数 `n` の観測、右が 0 でない整数 `k` の観測なら、`tdiv`・`tmod` の整数。 -/
theorem Term.interpret_intDiv {ι : SymbolModel} {η : ObservationEnvModel} {a c : Term} {n k : Int}
    (ha : a.interpret ι η = some (.integer n)) (hc : c.interpret ι η = some (.integer k)) (hk : k ≠ 0) :
    (Term.app (.builtin .intDiv) LogicBuiltin.intDiv.signature [some a, some c]).interpret ι η =
      some (.integer (n.tdiv k)) := by
  simp [Term.interpret, symArgs, ha, hc, LogicBuiltin.signature, SymbolModel.applyRef, LogicBuiltin.eval, hk,
    Observation.alignTo, SortSlot.viewSort, SortSlot.resolve, Observation.sort]

theorem Term.interpret_intMod {ι : SymbolModel} {η : ObservationEnvModel} {a c : Term} {n k : Int}
    (ha : a.interpret ι η = some (.integer n)) (hc : c.interpret ι η = some (.integer k)) (hk : k ≠ 0) :
    (Term.app (.builtin .intMod) LogicBuiltin.intMod.signature [some a, some c]).interpret ι η =
      some (.integer (n.tmod k)) := by
  simp [Term.interpret, symArgs, ha, hc, LogicBuiltin.signature, SymbolModel.applyRef, LogicBuiltin.eval, hk,
    Observation.alignTo, SortSlot.viewSort, SortSlot.resolve, Observation.sort]

section
variable {ι : SymbolModel} {ts : List Ty} {Obs : MetricObligation → Prop}

/-- 商と余り（`E_Binary`）: 左の子の言明と、右の 0 でない整数の定数の式の意味から、式の言明を得る。写しは、左の
値の項と定数への組込みの `intDiv`・`intMod` の適用である。左の観測が整数であることは、署名の仮引数の型の sort が整数である
こと（`ReflectOpMathAgree`）と、被演算子の観測の sort（`Check.checkExprAt_binary_operands`）から得る。 -/
theorem Expr.MathMeaningAtIn.binary_divMod {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {op : BinOp} {t : Ty} {l r : Expr} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {η : ObservationEnvModel}
    (hop : op = .intDiv ∨ op = .mod) (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (hops : ReflectOpMathAgree q)
    (hes : Check.ExprSupport q (.binary op t l r))
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ihl : Expr.MathMeaningAtIn Obs cons ι ts η Q B l q rows Δ C Γ Φ R .other E path ηΓ) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.binary op t l r) q rows Δ C Γ Φ R p E path ηΓ := by
  have ht : t.Support (· ∈ q.formation.atoms) := hes.1
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_binary B op t l r)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hp ha hg hc ho hObs hcvr
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  have ho' : (if !t.reflectInteger then none
      else match r.reflectIntegerConstant? with
        | some k => if k == 0 then none else (l.reflectCases? B E path (reflectChild gs 0)).bind fun ol =>
            let b : LogicBuiltin := if op == .intDiv then .intDiv else .intMod
            (reflectCombine [ol.cases] fun
              | [(some a, sa)] => if sa == .sort .integer then
                  some (some (.app (.builtin b) b.signature [some a, some (.integer k)]), .sort .integer) else none
              | _ => none).map fun cs => { cases := cs, obligations := ol.obligations }
        | none => none) = some o := by
    rcases hop with rfl | rfl <;> exact ho
  clear ho
  split at ho'
  · cases ho'
  rename_i hint
  have hint : t.reflectInteger = true := by simpa using hint
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨rr, hh, hrr, hn, hl⟩
  · rw [hp] at hu
    subst hu
    rw [Check.checkExprAt.eq_def] at hc
    simp at hc
  rw [hp] at hn
  subst hn
  simp only [List.mem_singleton] at hrr
  subst hrr
  match gs, hl with
  | [gl, gr], _ =>
    have hs : hh.Support q.formation.atoms ∧ gl.Support q.formation.atoms ∧ gr.Support q.formation.atoms := by
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      exact ⟨hg.1, hg.2.1, hg.2.2.1⟩
    obtain ⟨b, ts', sg, lt, ut, hopr, hsg, hlu, hcl, hcr, rt, hrt, hfin⟩ :=
      Check.checkExprAt_binary_math (p := p) hr hD ha hs.1 hc hη hΦ
    obtain ⟨b2, ts2, sg2, lt2, ut2, hopr2, hsg2, hlu2, hint2⟩ :=
      Check.checkExprAt_binary_operands (p := p) hr hD hctx hs.1 hc hη hΦ
    rw [hopr] at hopr2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hopr2)
    rw [hsg] at hsg2
    obtain rfl := Option.some.inj hsg2
    rw [hlu] at hlu2
    simp only [List.cons.injEq, and_true] at hlu2
    obtain ⟨rfl, rfl⟩ := hlu2
    have hlus : lt.Support (· ∈ q.formation.atoms) ∧ ut.Support (· ∈ q.formation.atoms) := by
      have h1 := hs.1.operatorTypes (show Ty.SupportList (· ∈ q.formation.atoms) [t, t] from ⟨ht, ht, trivial⟩)
      rw [hlu] at h1
      exact ⟨h1.1, h1.2.1⟩
    have hslot : reflectOpResultSlot (.binary op) t = some (.fixed .integer) := by
      rcases hop with rfl | rfl <;> simp [reflectOpResultSlot, hint]
    have hmean := hops (.binary op) t _ b ts' sg hslot hopr hsg
    cases hk : r.reflectIntegerConstant? with
    | none => rw [hk] at ho'; cases ho'
    | some k =>
    rw [hk] at ho'
    dsimp only at ho'
    have hk0 : k ≠ 0 := by rintro rfl; simp at ho'
    rw [ite_eq_right_iff.mpr (fun h => absurd (by simpa using h) hk0)] at ho'
    obtain ⟨ol, hol, ho'⟩ := Option.bind_eq_some_iff.mp ho'
    obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp ho'
    have hmr := Check.checkExprAt_intConst_math r hr hD hops hη hΦ hk hes.2.2 hlus.2 hs.2.2 hcr
    have hml := ihl (Check.child path' 0) gl lt ε ol hlus.1 hs.2.1 hcl hol (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
    refine reflectCombine_meaning (Ms := [MathMeaning cons ι ηΓ (lt.subst ts [])]) (.cons hml .nil) ?_ ?_ hcs
    · intro xs v hx hb t' ht'
      rcases xs with _ | ⟨⟨oa, sa⟩, _ | ⟨_, _⟩⟩ <;> (try simp at hb)
      rcases oa with _ | a1 <;> simp at hb
      obtain ⟨-, rfl⟩ := hb
      have h1 := hx (some a1, sa) (by simp) a1 rfl
      simp only [Option.some.injEq] at ht'
      subst ht'
      split <;> simp [Term.CallsAll, Term.SlotsCallsAll, h1]
    · intro xs v hx hb
      rcases xs with _ | ⟨⟨oa, sa⟩, _ | ⟨_, _⟩⟩ <;> (try simp at hb)
      rcases oa with _ | a1 <;> simp at hb
      obtain ⟨-, rfl⟩ := hb
      have h1 : MathMeaning cons ι ηΓ (lt.subst ts []) (a1.interpret ι η) := by
        cases hx with
        | cons h1 _ => simpa using h1
      refine ⟨?_, by simp⟩
      have hall : ∀ p ∈ sg.params, p.sort? = some .integer := by
        rcases hop with rfl | rfl
        · exact hmean.1
        · exact hmean.1
      obtain ⟨⟨n, hn⟩, -⟩ := hint2 hlus.1 hlus.2 _ _ h1 hmr hall
      refine hfin (by rcases hop with rfl | rfl <;> exact (hmean.2 rt hrt).1) _ _ _ h1 hmr ?_
      rw [hn]
      rcases hop with rfl | rfl
      · simp only [ite_true, Option.bind_some]
        rw [Term.interpret_intDiv hn rfl hk0]
        exact (hmean.2 rt hrt).2 cons ι ηΓ ts n k hk0
      · simp only [reduceCtorEq, ite_false, Option.bind_some]
        rw [Term.interpret_intMod hn rfl hk0]
        exact (hmean.2 rt hrt).2 cons ι ηΓ ts n k hk0

end


/-- sort を持つ型の sort の位置は、その sort の固定の位置。 -/
theorem Ty.reflectSlot_of_sort {t : Ty} {s : «Sort»} (h : t.sort? = some s) : t.reflectSlot = .fixed s := by
  rw [Ty.sort?_eq_slot] at h
  split at h
  · cases h; assumption
  · cases h

/-- 比較の述語を作れる消去の型は、等号と順序を書けるスカラーの sort。 -/
theorem reflectCompare_sort {op : BinOp} {e : ErasedTy} {a b : Term} {P : Pred} (h : reflectCompare op e a b = some P) :
    ∃ s, e = .sort s ∧ reflectScalarSort s = true := by
  cases op <;> cases e <;> (try rename_i s0; cases s0) <;>
    simp [reflectCompare, reflectComparison?, reflectScalarSort] at h ⊢

/-- 比較の述語を作れるかは、二つの項に依らない。 -/
theorem reflectCompare_isSome (op : BinOp) (e : ErasedTy) (a b a' b' : Term) :
    (reflectCompare op e a b).isSome = (reflectCompare op e a' b').isSome := by
  cases op <;> cases e <;> (try rename_i s0; cases s0) <;> simp [reflectCompare, reflectComparison?, reflectScalarSort]

/-- 比較の演算子の意味の対応の読み出し。 -/
theorem ReflectOpRetMeaning.cmp {q : CheckFormation.Input} {op : BinOp} {t : Ty} {sg : PrimSig} {ts : List Ty}
    (h : ReflectOpRetMeaning q (.binary op) t sg ts) (hcmp : (reflectComparison? op).isSome = true) :
    ReflectCmpRetMeaning q op t sg ts := by
  cases op <;> first | (simp [reflectComparison?] at hcmp; done) | exact h rfl

section
variable {ι : SymbolModel} {ts : List Ty} {Obs : MetricObligation → Prop}

/-- 比較（`E_Binary`）: 二つの子の言明から、式の言明を得る。写しの値は、二つの被演算子の値の項に被演算子の型の sort で作った
比較の述語の真偽である。署名の結果の型の篩の述語は仮引数の型の sort で作り、篩を持つ署名の仮引数の型の sort は被演算子の型の
sort である（`ReflectOpMathAgree`）。被演算子の型は等号と順序を書けるスカラーの sort を持つので、写しの扱う比較である。 -/
theorem Expr.MathMeaningAtIn.binary_cmp {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {op : BinOp} {t : Ty} {l r : Expr} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {η : ObservationEnvModel}
    (hcmp : (reflectComparison? op).isSome = true) (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (hops : ReflectOpMathAgree q)
    (hes : Check.ExprSupport q (.binary op t l r)) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ihl : Expr.MathMeaningAtIn Obs cons ι ts η Q B l q rows Δ C Γ Φ R .other E path ηΓ)
    (ihr : Expr.MathMeaningAtIn Obs cons ι ts η Q B r q rows Δ C Γ Φ R .other E path ηΓ) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.binary op t l r) q rows Δ C Γ Φ R p E path ηΓ := by
  have ht : t.Support (· ∈ q.formation.atoms) := hes.1
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_binary B op t l r)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hp ha hg hc ho hObs hcvr
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  have ho' : ((l.reflectCases? B E path (reflectChild gs 0)).bind fun ol =>
      (r.reflectCases? B E path (reflectChild gs 1)).bind fun or =>
      (reflectCombinePred [ol.cases, or.cases] fun
        | [(some a, sa), (some b, sb)] =>
          if sa == t.erase && sb == t.erase then reflectCompare op t.erase a b else none
        | _ => none).map fun cs => { cases := cs, obligations := ol.obligations ++ or.obligations }) = some o := by
    cases op <;> simp [reflectComparison?] at hcmp <;> exact ho
  clear ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨rr, hh, hrr, hn, hl⟩
  · rw [hp] at hu
    subst hu
    rw [Check.checkExprAt.eq_def] at hc
    simp at hc
  rw [hp] at hn
  subst hn
  simp only [List.mem_singleton] at hrr
  subst hrr
  match gs, hl with
  | [gl, gr], _ =>
    have hs : hh.Support q.formation.atoms ∧ gl.Support q.formation.atoms ∧ gr.Support q.formation.atoms := by
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      exact ⟨hg.1, hg.2.1, hg.2.2.1⟩
    obtain ⟨b, ts', sg, lt, ut, hopr, hsg, hlu, hcl, hcr, rt, hrt, hfin⟩ :=
      Check.checkExprAt_binary_math (p := p) hr hD ha hs.1 hc hη hΦ
    obtain ⟨ol, hol, ho'⟩ := Option.bind_eq_some_iff.mp ho'
    obtain ⟨or, hor, ho'⟩ := Option.bind_eq_some_iff.mp ho'
    obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp ho'
    have hlus : lt.Support (· ∈ q.formation.atoms) ∧ ut.Support (· ∈ q.formation.atoms) := by
      have h1 := hs.1.operatorTypes (show Ty.SupportList (· ∈ q.formation.atoms) [t, t] from ⟨ht, ht, trivial⟩)
      rw [hlu] at h1
      exact ⟨h1.1, h1.2.1⟩
    have hml := ihl (Check.child path' 0) gl lt ε ol hlus.1 hs.2.1 hcl hol (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
    have hmr := ihr (Check.child path' 1) gr ut ε or hlus.2 hs.2.2 hcr hor (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
    refine reflectCombinePred_meaning
      (Ms := [MathMeaning cons ι ηΓ (lt.subst ts []), MathMeaning cons ι ηΓ (ut.subst ts [])])
      (.cons hml (.cons hmr .nil)) ?_ ?_ hcs
    · intro xs P hx hb
      rcases xs with _ | ⟨⟨oa, sa⟩, _ | ⟨⟨ob, sb⟩, _ | ⟨_, _⟩⟩⟩ <;> (try simp at hb)
      rcases oa with _ | a1 <;> rcases ob with _ | b1 <;> simp at hb
      have h1 := hx (some a1, sa) (by simp) a1 rfl
      have h2 := hx (some b1, sb) (by simp) b1 rfl
      exact reflectCompare_callsAll h1 h2 hb.2
    · intro xs P hx hb
      rcases xs with _ | ⟨⟨oa, sa⟩, _ | ⟨⟨ob, sb⟩, _ | ⟨_, _⟩⟩⟩ <;> (try simp at hb)
      rcases oa with _ | a1 <;> rcases ob with _ | b1 <;> simp at hb
      have hP := hb.2
      obtain ⟨h1, h2⟩ : MathMeaning cons ι ηΓ (lt.subst ts []) (a1.interpret ι η) ∧
          MathMeaning cons ι ηΓ (ut.subst ts []) (b1.interpret ι η) := by
        cases hx with
        | cons h1 hx => cases hx with
          | cons h2 _ => exact ⟨by simpa using h1, by simpa using h2⟩
      obtain ⟨s, hse, hsc⟩ := reflectCompare_sort hP
      have hts : t.sort? = some s := Ty.sort?_of_erase hse
      have hslot : reflectOpResultSlot (.binary op) t = some (.fixed .boolean) := by
        have hsc' : t.reflectScalar = true := by simp [Ty.reflectScalar, Ty.reflectSlot_of_sort hts, hsc]
        cases op <;> simp [reflectComparison?] at hcmp <;> simp [reflectOpResultSlot, hsc']
      have hmean := hops (.binary op) t _ b ts' sg hslot hopr hsg
      have hsome := reflectCompare_isSome op t.erase a1 b1 (.var 1) (.var 0)
      rw [hP, hse] at hsome
      obtain ⟨P', hP'⟩ := Option.isSome_iff_exists.mp hsome.symm
      obtain ⟨hsa, hmm⟩ := ReflectOpRetMeaning.cmp hmean hcmp rt hrt
      have hv := hmm s P' cons ι ηΓ ts (a1.interpret ι η) (b1.interpret ι η) hse hP'
      rw [hse] at hP
      have hi := reflectCompare_interpret (ι := ι) (η := η)
        (η' := (ηΓ.withSelf (a1.interpret ι η)).withSelf (b1.interpret ι η)) hP hP'
        (by simp [Term.interpret, ObservationEnvModel.withSelf]) (by simp [Term.interpret, ObservationEnvModel.withSelf])
      rw [← hi] at hv
      exact hfin hsa _ _ _ h1 h2 hv

end

end Benitoite.Release.Refinement.Surface
