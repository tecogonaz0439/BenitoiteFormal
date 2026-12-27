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
  満たす（`Surface.ReflectOpRetMeaning`）。符号の反転・加算・減算・乗算の分を置く。商と余り・比較は、それぞれの腕を入れる
  ときに足す。
- 構文の判定からの帰結（`Surface.reflectOpRetOk_meaning`・`Surface.ReflectOpRetInputsAgree.math`）: 結果の型の形の判定
  （`Surface.reflectOpRetOk`）を通る署名は、意味の対応を満たす。篩の無い基本型と、整数の等式の篩の型は、依存列の具体化と
  値の代入で変わらない（`Surface.opRetTy1_base`・`Surface.opRetTy1_neg`・`Surface.opRetTy2_base`・`Surface.opRetTy2_addSub`）。
- 規則の検査の成功（`Surface.Check.checkExprAt_neg_math`・`Surface.Check.checkExprAt_binary_math`）: 子は被演算子の型で検査
  され、被演算子の観測がその型の意味を満たせば、被演算子を置いた環境で結果の型の意味を満たす値は、部分型の証明書で
  検査の型の意味へ移る。
- 加算と減算の腕（`Surface.Expr.MathMeaningAt.binary_addSub`）: 二つの子の言明から式の言明を得る。

符号の反転・乗算・商と余りの写しは、被演算子が整数の定数の式のとき、その子を写さず定数の値を使う。その場合の腕には、
整数の定数の式の検査の型の意味（定数の値の観測が満たすこと）が要り、まだ置いていない。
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

/-- 演算子の写しの値の項（単項は被演算子を `.var 0` に、二項は左を `.var 1`、右を `.var 0` に置いた形）が、演算子の規則の
照らす結果の型（`opRetTy1`・`opRetTy2`）の数学の意味を満たすこと。結果の型は型付けの原子の支持を持つ。乗算は、写しが
定数の側を係数にした値の項（`.scale`）である。商と余り・比較・`/` は、それぞれの腕を入れるときに足す。 -/
def ReflectOpRetMeaning (q : CheckFormation.Input) (op : Operator) (sg : PrimSig) (ts : List Ty) : Prop :=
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
  | _ => True

/-- 演算子の表と組込みの表の数学の意味の対応: 写しの扱う演算子と被演算子の型について、表が選ぶ組込みの全ての署名で、
写しの値の項は演算子の規則の照らす結果の型の意味を満たす。 -/
def ReflectOpMathAgree (q : Check.Input) : Prop :=
  ∀ op t slot b ts sg, reflectOpResultSlot op t = some slot → q.opPrim op t = some (b, ts) → q.B.sig b = some sg →
    ReflectOpRetMeaning q.formation op sg ts

/-- 整数の sort の基本型は、整数の観測で意味を満たす。 -/
private theorem MathMeaning.base_integer {cons : ConName → Option ConDecl} {ι : SymbolModel} {η : ObservationEnvModel}
    {b : BaseTy} (hb : (Ty.base b).sort? = some .integer) (us : List Ty) (n : Int) :
    MathMeaning cons ι η ((Ty.base b).subst us []) (some (.integer n)) :=
  MathMeaning.subst_of_base (MathMeaning.base_value (o := .integer n) (by simpa [Observation.sort] using hb)
    (by simp [Observation.sort]) (by simp [Observation.sort]))

/-- 結果の型の形の判定を通る署名は、演算子の写しの値の数学の意味の対応を満たす。 -/
theorem reflectOpRetOk_meaning {q : CheckFormation.Input} {op : Operator} {sg : PrimSig} {ts : List Ty}
    (h : reflectOpRetOk op sg = true) : ReflectOpRetMeaning q op sg ts := by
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
    | _ => trivial

/-- 結果の型の形の対応は、数学の意味の対応を与える。 -/
theorem ReflectOpRetInputsAgree.math {q : Check.Input} (h : ReflectOpRetInputsAgree q) : ReflectOpMathAgree q :=
  fun op t slot b ts sg hs hop hsg => reflectOpRetOk_meaning (h op t slot b ts hs hop sg hsg)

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

/-- 符号の反転の規則（`E_Neg`）の数学の読みの検査の成功: 子は被演算子の型 `lt` で検査され、被演算子の観測 `o` が `lt` の
意味を満たせば、写しの値（`o` の整数の符号を反転した観測）は検査の型の意味を満たす。 -/
theorem Check.checkExprAt_neg_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {t : Ty} {x : Expr} {a : Ty} {ε : Eff} {hh : Check.Hints} {gx : Check.Guide}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hops : ReflectOpMathAgree q)
    (hint : t.reflectInteger = true) (ha : a.Support (· ∈ q.formation.atoms)) (hhs : hh.Support q.formation.atoms)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.neg t x) a ε (.node .E_Neg hh [gx]) = true)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    ∃ lt, Check.checkExprAt q rows Δ C Γ Φ R .other (Check.child path 0) x lt ε gx = true ∧
      ∀ o, MathMeaning cons ι ηΓ (lt.subst ts []) o →
        MathMeaning cons ι ηΓ (a.subst ts []) (some (.integer (-Observation.integerD o))) := by
  obtain ⟨b, ts', sg, ds, lt, hop, hhd, -, hx, hv, hsub⟩ := Check.checkExprAt_neg (p := p) hc
  refine ⟨lt, hx, fun o hm => ?_⟩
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
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty}

/-- 加算と減算（`E_Binary`）: 二つの子の言明から、式の言明を得る。写しの値は二つの被演算子の値の項の和（減算は右の符号を
反転した和）であり、その解釈は、演算子の表が選んだ組込みの署名の結果の型の意味を満たす（`ReflectOpMathAgree`）。 -/
theorem Expr.MathMeaningAt.binary_addSub {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {op : BinOp} {t : Ty} {l r : Expr} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hop : op = .add ∨ op = .sub) (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (hops : ReflectOpMathAgree q) (hes : Check.ExprSupport q (.binary op t l r)) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ihl : Expr.MathMeaningAt cons ι ts η Q B l q rows Δ C Γ Φ R .other E path ηΓ)
    (ihr : Expr.MathMeaningAt cons ι ts η Q B r q rows Δ C Γ Φ R .other E path ηΓ) :
    Expr.MathMeaningAt cons ι ts η Q B (.binary op t l r) q rows Δ C Γ Φ R p E path ηΓ := by
  have ht : t.Support (· ∈ q.formation.atoms) := hes.1
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_binary B op t l r)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hp ha hg hc ho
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
      have hml := ihl (Check.child path' 0) gl lt ε ol hlus.1 hs.2.1 hcl hol
      have hmr := ihr (Check.child path' 1) gr ut ε or hlus.2 hs.2.2 hcr hor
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
end Benitoite.Release.Refinement.Surface
