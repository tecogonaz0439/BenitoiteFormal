import Benitoite.Release.Refinement.MathReadingPrims
import Benitoite.Release.Refinement.MathReadingCallsCovered
import Benitoite.Release.Refinement.MathReadingValueArgs

/-! # 組込みの呼出しの、数学の意味の帰結

本体の写しが扱う組込みの呼出し（`reflectPrimNames`）のうち、一つの仮引数を持つ幅を広げる変換・measure・正規表現の所属
（`String.isPattern`）の直接の呼出し（`E_CallDirect`）と、幅を広げる変換の名前の関数の直接の呼出しを扱う。型付けは、
組込みの表の署名（`q.B.sig`）の依存列を範囲・型引数・エフェクトで具体化し、引数を評価した変数（`.var 0`）を当てた
結果の型から、検査の型への部分型を照らす（関数の名前は宣言の表の宣言の依存列）。

ここでは次を置く。

- 検査の読み: 頭の探索が組込みの名前に返す辞書の列は空であること（`CheckArguments.head_primName_tel_nil`）、依存列に当てる
  値の列を書いた形の規則の分解（`Check.checkExprAt_callDirect_vals`）、一つの値の依存列の具体化の検査の分解
  （`CheckArguments.valsTel_one_args`）、評価した引数で読む結果の型が範囲とエフェクトの具体化によらず `opRetTy1` の結果の型と
  同じであること（`primRetTyAt_one_eq`）。これらから、検査の型の意味が結果の型の意味から得られ、仮引数の型が整数の sort なら
  引数の観測が整数であること（`Check.checkExprAt_callPrim1_math`）。
- 写しの読み: 一つの引数の組込みの項の解釈は、写しの値の項（`reflectPrimValueTerm`）を、自己に引数の項の解釈を置いた環境で
  解釈した値であること（`ReflectTermEnv.primCallObserved?_one`）。
- 腕: 引数が評価する式一つで位置が `[0]` の組込みの呼出しの式の言明（`Expr.MathMeaningAtIn.callPrim1`）。
- 幅を広げる変換の関数: 呼ぶ関数の宣言の形の判定（`reflectWidenDeclOk`）から、同じ形の呼出しの式の言明
  （`Expr.MathMeaningAtIn.callWiden1`）。
- パイプ: 右辺が同じ組込みか幅を広げる変換の関数の名前のパイプ（`E_PipeApplyDirect`）の言明（`Expr.MathMeaningAtIn.pipePrim`・
  `Expr.MathMeaningAtIn.pipeWiden`）と、右辺が引数の無いそれらの呼出しのパイプ（`E_PipeCallDirect`）の言明
  （`Expr.MathMeaningAtIn.pipeCallPrim`・`Expr.MathMeaningAtIn.pipeCallWiden`）。二つのパイプの規則は、検査の読みを共に使う
  （`Check.pipePrimVals_math`・`Check.pipeWidenVals_math`）。
- 値の引数: 引数が値一つ（`Expr.argValueOf?` が値を返す式）の組込みの呼出しと幅を広げる変換の関数の呼出し
  （`E_CallDirectValues`）の言明（`Expr.MathMeaningAtIn.callPrim1Value`・`Expr.MathMeaningAtIn.callWiden1Value`）。幅を広げる
  変換の引数の観測が整数であることは、写しが引数の型を整数と照らすこと（`reflectCombine_one_integer`）と、写しの値の型が
  整数なら解釈が整数であること（`Expr.reflectValue?_fieldValue_integer`）から得る。

二つの仮引数の `String.matches` の読みは `MathReadingMatches` に置く。引数のある呼出しへのパイプはここで扱わない。 -/

namespace Benitoite.Release.Refinement.Surface

/-- 依存列の具体化（範囲 `rs`・型引数 `ts`・エフェクト `es`）を `k` だけずらし、一つ目の仮引数に値 `w` を当てた結果の型。 -/
def primRetTyAt (q : CheckFormation.Input) (sg : PrimSig) (rs : List RangeExpr) (ts : List Ty) (es : List Eff) (k : Nat)
    (w : Val) : Option Ty :=
  match Tel.shiftV k 0 (CheckFormation.instTel q (CheckFormation.instRangeTel q rs sg.tel) ts es) with
  | .param _ _ rest => match CheckFormation.bindValueTel q w rest with
    | .done a _ => some a
    | _ => none
  | _ => none

/-- 一つの仮引数の写しの扱う組込みの篩の述語は、幅を広げる変換・measure・正規表現の所属の三つの形のどれかである。 -/
theorem reflectPrimRetPred_one {b : PrimName} {P : Pred} (h : reflectPrimRetPred b = some P)
    (hm : b ≠ "String.matches") :
    P = .eq (.var 0) (.var 1) ∨ (∃ m, P = .eq (.var 0) (.measure m (.var 1))) ∨
      P = predicateIff (boolCond (.var 0) true) (regexPatternAtom (.var 1)) := by
  unfold reflectPrimRetPred at h
  split at h
  · cases h; exact .inl rfl
  · split at h
    · rename_i m _; cases h; exact .inr (.inl ⟨m, rfl⟩)
    · split at h
      · cases h; exact .inr (.inr rfl)
      · split at h
        · rename_i hb; exact absurd (by simpa using hb) hm
        · cases h

set_option maxHeartbeats 2000000 in
/-- 一つの仮引数の組込みの結果の型を、評価した引数（`.var 0`、一つずらす）で読むと、範囲とエフェクトの具体化に
よらず `opRetTy1` の結果の型と同じである。 -/
theorem primRetTyAt_one_eq {q : CheckFormation.Input} {sg : PrimSig} {rs : List RangeExpr} {ts : List Ty}
    {es : List Eff} {b : BaseTy} {P : Pred}
    (hP : P = .eq (.var 0) (.var 1) ∨ (∃ m, P = .eq (.var 0) (.measure m (.var 1))) ∨
      P = predicateIff (boolCond (.var 0) true) (regexPatternAtom (.var 1)))
    (hlen : sg.params.length = 1) (hr : sg.ret = .base b ∨ sg.ret = .refined (.base b) P) :
    primRetTyAt q sg rs ts es 1 (.var 0) = opRetTy1 q sg ts := by
  unfold primRetTyAt opRetTy1
  rw [PrimSig.tel]
  rcases hp : sg.params with _ | ⟨p, _ | ⟨p', ps⟩⟩ <;> rw [hp] at hlen <;> simp at hlen
  rcases hn : sg.names with _ | ⟨n, ns⟩ <;>
    rcases hr with hr | hr <;> rw [hr] <;> (try rcases hP with rfl | ⟨m, rfl⟩ | rfl) <;>
    simp [signatureTel, CheckFormation.instTel, CheckFormation.instRangeTel, CheckFormation.bindValueTel, Tel.rawBind,
      Tel.normWith, Tel.shiftV, Ty.rawBind, Ty.normWith, Ty.shiftV, Ty.refineNorm, Ty.packRefinements, Ty.core,
      Ty.refinementPredicates, Pred.conjuncts, Pred.ofConjuncts, predBind, termBind, termBind?, upValues,
      Tel.argumentsEnv, valEnv, typeEnvAt, SubstEnv.rangesOnly, Val.toTerm?, SubstEnv.up, predicateIff, boolCond,
      regexPatternAtom, regexPatternAtomForm, regexPatternTerm, RegexAtomForm.comparison, RegexAtomForm.constant]

/-- 直接の頭の探索が組込みの名前に返す辞書の列は空で、依存列は署名の依存列の具体化である。 -/
theorem CheckArguments.head_primName_tel_nil {q : CheckFormation.Input} {D : Declarations} {B : Builtins}
    {sat : SatDec} {admits : AdmitsDec} {admitsR : RangeAdmitsDec} {caller : List Bool} {C : TypeCtx} {Γ : Ctx}
    {path : List Nat} {b : PrimName} {ts : List Ty} {es : List Eff} {xs : List RangeIx} {g : HeadGuide} {t : Tel}
    {ds : List DictEv}
    (h : CheckArguments.head q D B sat admits admitsR caller C Γ path (.primName b ts es xs) g = some (t, ds)) :
    ds = [] ∧ ∃ rs sg, B.sig b = some sg ∧
      t = CheckFormation.instTel q (CheckFormation.instRangeTel q rs sg.tel) ts es := by
  cases g <;> simp only [CheckArguments.head, reduceCtorEq] at h
  cases hrs : closedRanges xs with
  | none => simp [hrs] at h
  | some rs =>
    simp only [hrs] at h
    cases hb : B.sig b with
    | none => simp [hb] at h
    | some sg =>
      simp only [hb, Option.bind_eq_bind, Option.bind_some] at h
      have h2 : (if (_ : Bool) = true then some ((_ : Tel), ([] : List DictEv)) else none) = some (t, ds) := h
      split at h2
      · cases h2; exact ⟨rfl, rs, sg, rfl, rfl⟩
      · cases h2

/-- 直接の呼出しの規則（`E_CallDirect`）の検査の成功の形（依存列に当てる値の列を書いた形）。 -/
theorem Check.checkExprAt_callDirect_vals {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {f : Expr}
    {labels : List (Option String)} {positions : List Nat} {args : Exprs} {a : Ty} {ε : Eff} {h : Check.Hints}
    {gs : List Check.Guide}
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.call f labels positions args) a ε (.node .E_CallDirect h gs) =
      true) :
    ∃ ga t ds, gs = [ga] ∧ Check.head q rows C Γ path f h 0 = some (t, ds) ∧
      args.length = positions.length ∧
      Check.checkTypesAt q rows Δ C Γ Φ R (Check.child path 0) args.evaluated (h.tys 0) ε ga = true ∧
      Check.valsTel q C Γ (h.tys 0).length (bindParams Γ (h.tys 0)) (liftMany (h.tys 0).length Φ) path
        (ds.map (fun d => d.toVal.rename (· + (h.tys 0).length)) ++
          recordFields positions.length positions (argValues (h.tys 0).length args.argPlan) (.const .unit))
        (Tel.shiftV (h.tys 0).length 0 t) (h.ty 0) (h.eff 0) h 0 = true ∧
      Check.subtype q (bindParams Γ (h.tys 0)) (liftMany (h.tys 0).length Φ) h 0 (h.ty 0)
        (a.shiftV (h.tys 0).length 0) = true := by
  rw [Check.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · rename_i f' labels' positions' args' ga heq
    simp only [Expr.call.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    split at hc
    · rename_i t ds hh
      simp only [Bool.and_eq_true, Check.allChecks, decide_eq_true_eq] at hc
      exact ⟨ga, t, ds, rfl, hh, hc.1.2, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1⟩
    · cases hc
  · cases hc

/-- 空の式の列の型の検査が通れば、型の列は空である。 -/
theorem Check.checkTypesAt_nil_tys {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx}
    {Φ : List Pred} {R : Option Ty} {path : List Nat} {as : List Ty} {ε : Eff} {g : Check.Guide}
    (h : Check.checkTypesAt q rows Δ C Γ Φ R path .nil as ε g = true) : as = [] := by
  rw [Check.checkTypesAt.eq_def] at h
  split at h <;> simp_all

/-- 判定を通る一つの仮引数の組込みの署名の形（`reflectPrimRetOk_shape` の一つの仮引数の版。篩の無い結果の型では
述語を幅を広げる変換の形に置く）。 -/
theorem reflectPrimRetOk_one_shape {b : PrimName} {sg : PrimSig} {s : «Sort»}
    (hb : reflectPrimResultSlot b = some (.fixed s)) (hlen : (reflectPrimParamSorts b).length = 1)
    (hm : b ≠ "String.matches") (h : reflectPrimRetOk b sg = true) :
    sg.params.length = 1 ∧ ∃ t P, (Ty.base t).sort? = some s ∧
      (P = .eq (.var 0) (.var 1) ∨ (∃ m, P = .eq (.var 0) (.measure m (.var 1))) ∨
        P = predicateIff (boolCond (.var 0) true) (regexPatternAtom (.var 1))) ∧
      (sg.ret = .base t ∨ sg.ret = .refined (.base t) P) := by
  obtain ⟨hn, t, hs, hr⟩ := reflectPrimRetOk_shape hb h
  have hl : sg.params.length = 1 := by
    have := congrArg List.length hn
    simpa [hlen] using this
  refine ⟨hl, ?_⟩
  rcases hr with hr | ⟨P, hP, hr⟩
  · exact ⟨t, _, hs, .inl rfl, .inl hr⟩
  · exact ⟨t, P, hs, reflectPrimRetPred_one hP hm, .inr hr⟩

/-- 一つの引数の組込みの呼出しの項（`primCallObserved?`）: 項の解釈は、写しの値の項（`reflectPrimValueTerm`）を、
自己に引数の項の解釈を置いた環境で解釈した値であり、結果の型が真偽値なら項の解釈は真偽値である。 -/
theorem ReflectTermEnv.primCallObserved?_one {E : ReflectTermEnv} {b : PrimName} {ts : List Ty} {srcs : List Expr}
    {t1 : Term} {a1 : ErasedTy} {t : Term} {a : ErasedTy} (hm : b ≠ "String.matches")
    (h : E.primCallObserved? b ts [0] srcs [(t1, a1)] = some (t, a)) :
    ∃ v, reflectPrimValueTerm b = some v ∧
      (∀ ι η η', t.interpret ι η = v.interpret ι (ObservationEnvModel.withSelf η' (t1.interpret ι η))) ∧
      ((a == .sort .boolean) = true → ∀ ι η, ∃ x, t.interpret ι η = some (.boolean x)) := by
  unfold ReflectTermEnv.primCallObserved? at h
  split at h
  · cases h
  split at h
  · rename_i hw
    split at h
    · simp only [reflectWidenTerm?] at h
      split at h
      · cases h
        refine ⟨.var 0, by simp only [reflectPrimValueTerm, hw, ↓reduceIte], fun ι η η' => by
          simp [Term.interpret, ObservationEnvModel.withSelf], fun hb => absurd hb (by decide)⟩
      · cases h
    · cases h
  split at h
  · rename_i hmm; exact absurd (by simpa using hmm) hm
  split at h
  · rename_i hip
    have hip' : b = "String.isPattern" := by simpa using hip
    subst hip'
    cases ts with
    | cons _ _ => simp at h
    | nil =>
      simp only [Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      refine ⟨regexPatternTerm (.var 0), rfl, fun ι η η' => ?_, fun _ ι η => regexPatternTerm_boolean ι η _⟩
      simp [regexPatternTerm, Term.interpret, symArgs, ObservationEnvModel.withSelf]
  · rename_i hw hmm hip
    unfold reflectMeasureTerm? at h
    cases hrm : reflectMeasurePrim b with
    | none => simp [hrm] at h
    | some m =>
      simp only [hrm, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      refine ⟨.measure m (.var 0), ?_, fun ι η η' => ?_, fun hb => absurd hb (by decide)⟩
      · simp only [reflectPrimValueTerm, hw, hrm, Bool.false_eq_true, ↓reduceIte]
      · simp [Term.interpret, ObservationEnvModel.withSelf]


/-- 一つの値で依存列を具体化する検査が通れば、依存列は仮引数を一つ持ち、値は案内の型で検査され、その型から仮引数の
型への証明書が通り、値を当てた続きは結果の型で終わり、その型は照らす型と構造等号で等しい。 -/
theorem CheckArguments.valsTel_one_args {q : CheckFormation.Input} {D : Declarations} {B : Builtins} {sat : SatDec}
    {C : TypeCtx} {Γ0 : Ctx} {k : Nat} {Γ : Ctx} {Φ : List Pred} {limit : Nat} {path : List Nat} {v : Val}
    {T : Tel} {r : Ty} {e : Eff} {gs : List ElemGuide}
    (h : CheckArguments.valsTel q D B sat C Γ0 k Γ Φ limit path [v] T r e gs = true) :
    ∃ n a rest b g c a' e' path', T = .param n a rest ∧ gs = [.mk b g c] ∧
      CheckArguments.arg q D B sat C Γ0 k Γ Φ limit path' v b g = true ∧
      CheckSubtyping.LeCertificate.checkAs (r := q.reading) q.atoms D.core Γ Φ limit b a c = true ∧
      CheckFormation.bindValueTel q v rest = .done a' e' ∧ CheckCompare.rawTyEq q.atoms a' r = true := by
  match T, gs, h with
  | .param n a rest, .mk b g c :: gs, h =>
    simp only [CheckArguments.valsTel, Bool.and_eq_true] at h
    obtain ⟨-, ha1, hc1, h⟩ := h
    match hb : CheckFormation.bindValueTel q v rest, gs, h with
    | .done a' e', [], h =>
      simp only [CheckArguments.valsTel, Bool.and_eq_true] at h
      exact ⟨n, a, rest, b, g, c, a', e', _, rfl, rfl, ha1, hc1, hb, h.1⟩
    | .done _ _, _ :: _, h => simp [CheckArguments.valsTel] at h
    | .param .., _, h => simp [CheckArguments.valsTel] at h
  | .done .., _, h => simp [CheckArguments.valsTel] at h
  | .param .., [], h => simp [CheckArguments.valsTel] at h

/-- 一つの評価する引数の組込みの呼出し（`E_CallDirect`）の数学の読みの検査の成功: 引数は案内の型 `lt` で検査され、
引数の観測 `o` が `lt` の意味を満たせば、検査の型の意味は、観測を置いた環境で `opRetTy1` の結果の型の意味を満たす
値から得られる。署名の仮引数の型が整数の sort なら、引数の観測は整数である。 -/
theorem Check.checkExprAt_callPrim1_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {b : PrimName} {ts' : List Ty} {es : List Eff} {xs : List RangeIx}
    {labels : List (Option String)} {e : Expr} {a : Ty} {ε : Eff} {hh : Check.Hints} {gs : List Check.Guide}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (ha : a.Support (· ∈ q.formation.atoms)) (hhs : hh.Support q.formation.atoms) (hev : e.argValueOf? = none)
    (hshape : ∀ sg, q.B.sig b = some sg → sg.params.length = 1 ∧ ∃ t P,
      (P = .eq (.var 0) (.var 1) ∨ (∃ m, P = .eq (.var 0) (.measure m (.var 1))) ∨
        P = predicateIff (boolCond (.var 0) true) (regexPatternAtom (.var 1))) ∧
      (sg.ret = .base t ∨ sg.ret = .refined (.base t) P))
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.call (.primName b ts' es xs) labels [0] (.cons e .nil)) a ε
      (.node .E_CallDirect hh gs) = true)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    ∃ ga sg lt, gs = [ga] ∧ q.B.sig b = some sg ∧ hh.tys 0 = [lt] ∧
      Check.checkTypesAt q rows Δ C Γ Φ R (Check.child path 0) (.cons e .nil) [lt] ε ga = true ∧
      ∃ rt, opRetTy1 q.formation sg ts' = some rt ∧
        (rt.Support (· ∈ q.formation.atoms) → ∀ o v, MathMeaning cons ι ηΓ (lt.subst ts []) o →
          MathMeaning cons ι (ηΓ.withSelf o) (rt.subst ts []) v → MathMeaning cons ι ηΓ (a.subst ts []) v) ∧
        (lt.Support (· ∈ q.formation.atoms) → (∀ p ∈ sg.params, p.sort? = some .integer) →
          ∀ o, MathMeaning cons ι ηΓ (lt.subst ts []) o → ∃ n, o = some (.integer n)) := by
  obtain ⟨ga, t, ds, rfl, hhd, -, hty, hv, hsub⟩ := Check.checkExprAt_callDirect_vals hc
  unfold Check.head at hhd
  obtain ⟨rfl, rs, sg, hsg, rfl⟩ := CheckArguments.head_primName_tel_nil hhd
  have hevl : (Exprs.cons e .nil).evaluated = .cons e .nil := by simp [hev]
  rw [hevl] at hty
  obtain ⟨lt, as', hh1, ge1, gs1, has, hg1, hce1, hrest⟩ := Check.checkTypesAt_cons hty
  obtain rfl := Check.checkTypesAt_nil_tys hrest
  rw [has] at hty hv hsub
  have hvals : (([] : List DictEv).map fun d => d.toVal.rename (· + [lt].length)) ++
      recordFields [0].length [0] (argValues [lt].length (Exprs.cons e .nil).argPlan) (.const .unit) = [.var 0] := by
    simp [Exprs.argPlan, hev, argValues, argEvals, recordFields, fieldAt]
  rw [hvals] at hv
  simp only [List.length_singleton] at hv hsub
  unfold Check.valsTel at hv
  obtain ⟨n, a0, rest, bb, g, c, a', e', path'', hT, hgs, harg, hcs, hbind, heq⟩ := CheckArguments.valsTel_one_args hv
  have hat : primRetTyAt q.formation sg rs ts' es 1 (.var 0) = some a' := by
    simp only [primRetTyAt, hT, hbind]
  obtain ⟨hl1, t0, P, hP, hret⟩ := hshape sg hsg
  have hret1 : opRetTy1 q.formation sg ts' = some a' := by
    rw [← primRetTyAt_one_eq (rs := rs) (es := es) hP hl1 hret]; exact hat
  have hΦ1 : ∀ o, ∀ x ∈ liftMany 1 Φ, x.interpret ι (ηΓ.withSelf o) = true := by
    intro o x hx'
    have hx2 : x ∈ Φ.map Pred.lift := hx'
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx2
    rw [Pred.interpret_lift_withSelf]
    exact hΦ y hy
  refine ⟨ga, sg, lt, rfl, hsg, has, hty, a', hret1, fun hsa o v hm hval => ?_, fun hls hall o hm => ?_⟩
  · have hty' : a' = hh.ty 0 := (CheckCompare.rawTyEq_spec hsa (hhs.ty 0)).mp heq
    subst hty'
    have hη' : ObservationEnvModel.MathCtxSubst cons ι ts (ηΓ.withSelf o) (bindParams Γ [lt]) :=
      hη.extend hm
    simp only [Check.subtype, hr] at hsub
    have ha' : (a.shiftV 1 0).Support (· ∈ q.formation.atoms) := (Ty.support_shiftV_iff _ _ _ _).mpr ha
    have hm' := LeCertificate.checkAs_math_transfer_subst hD (hhs.ty 0) ha' (hhs.le 0) hsub hη' (hΦ1 o) _ hval
    exact MathMeaning.unshift_withSelf_subst hη.1 hm'
  · have hη' : ObservationEnvModel.MathCtxSubst cons ι ts (ηΓ.withSelf o) (bindParams Γ [lt]) :=
      hη.extend hm
    have hctx' : CheckFormation.CtxSupport q.formation.atoms (bindParams Γ [lt]) := hctx.extend hls
    have hga : CheckArguments.ElemGuidesSupport q.formation.atoms (hh.args 0) := by
      unfold Check.Hints.args
      cases h0 : hh.arguments[0]? with
      | none => simp [CheckArguments.ElemGuidesSupport]
      | some gs0 => exact hhs.arguments gs0 (List.mem_of_getElem? h0)
    rw [hgs] at hga
    simp only [CheckArguments.ElemGuidesSupport, CheckArguments.ElemGuide.Support] at hga
    obtain ⟨⟨hbb, hg, hc1⟩, -⟩ := hga
    simp only [hr] at hcs
    have hm1 := CheckArguments.arg_var_math (cons := cons) (ts := ts) hr (by decide : 0 < 1) hctx' hη' (hΦ1 o) g _ bb
      hbb hg harg
    simp only [PrimSig.tel] at hT
    cases hns : sg.names with
    | nil => simp [hns, signatureTel, CheckFormation.instTel, CheckFormation.instRangeTel, Tel.rawBind, Tel.normWith,
        Tel.shiftV] at hT
    | cons n0 ns =>
    cases hps : sg.params with
    | nil => simp [hns, hps, signatureTel, CheckFormation.instTel, CheckFormation.instRangeTel, Tel.rawBind,
        Tel.normWith, Tel.shiftV] at hT
    | cons p0 ps =>
    simp only [hns, hps, signatureTel, CheckFormation.instTel, CheckFormation.instRangeTel, Tel.rawBind, Tel.normWith,
      Tel.shiftV, Tel.param.injEq] at hT
    obtain ⟨-, rfl, rfl⟩ := hT
    have hs0 : p0.sort? = some .integer := hall p0 (by simp [hps])
    have hsa := Ty.sort?_inst_chain q.formation.atoms (SubstEnv.rangesOnly rs) (typeEnvAt 0 ts' es) 1 0 p0
      (by rw [hs0]; rfl)
    rw [hs0] at hsa
    have hm2 := LeCertificate.checkAs_math_transfer_subst hD hbb (Ty.support_of_sort_integer _ _ hsa) hc1 hcs hη'
      (hΦ1 o) _ hm1
    exact MathMeaning.integer_of_sort hm2 hsa

section
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}

/-- 写しの扱う一つの仮引数の組込みの署名は、引数の型の一つの形を持つ（`Check.checkExprAt_callPrim1_math` の前提の形）。 -/
theorem ReflectPrimRetAgree.one_shape {B : Builtins} (hpa : ReflectPrimRetAgree B) {b : PrimName} {s : «Sort»}
    (hslot : reflectPrimResultSlot b = some (.fixed s)) (hlen : (reflectPrimParamSorts b).length = 1)
    (hm : b ≠ "String.matches") :
    ∀ sg, B.sig b = some sg → sg.params.length = 1 ∧ ∃ t P,
      (P = .eq (.var 0) (.var 1) ∨ (∃ m, P = .eq (.var 0) (.measure m (.var 1))) ∨
        P = predicateIff (boolCond (.var 0) true) (regexPatternAtom (.var 1))) ∧
      (sg.ret = .base t ∨ sg.ret = .refined (.base t) P) := by
  intro sg hsg
  obtain ⟨hl, t, P, -, hP, hr⟩ := reflectPrimRetOk_one_shape hslot hlen hm (hpa b _ sg hslot hsg)
  exact ⟨hl, t, P, hP, hr⟩

/-- 幅を広げる変換の署名の仮引数の型は、全て整数の sort である。 -/
theorem ReflectPrimRetAgree.widen_params {B : Builtins} (hpa : ReflectPrimRetAgree B) {b : PrimName} {s : «Sort»}
    (hslot : reflectPrimResultSlot b = some (.fixed s)) (hw : reflectWideningPrims.contains b = true)
    {sg : PrimSig} (hsg : B.sig b = some sg) : ∀ p ∈ sg.params, p.sort? = some .integer := by
  obtain ⟨hn, -⟩ := reflectPrimRetOk_shape hslot (hpa b _ sg hslot hsg)
  have hps : reflectPrimParamSorts b = [.integer] := by simp only [reflectPrimParamSorts, hw, ↓reduceIte]
  rw [hps] at hn
  intro p hp
  have : p.sort? ∈ sg.params.map Ty.sort? := List.mem_map_of_mem hp
  rw [hn] at this
  simpa using this

/-- 写しの扱う引数の sort が一つの組込みは、正規表現の所属（`String.matches`）でない。 -/
theorem reflectPrimParamSorts_one_ne_matches {b : PrimName} (hlen : (reflectPrimParamSorts b).length = 1) :
    b ≠ "String.matches" :=
  fun h => by subst h; revert hlen; decide

/-- 写しの扱う引数の sort が一つの組込みは、範囲の文字の判定（`String.charactersIn`）でない。 -/
theorem reflectPrimParamSorts_one_ne_charactersIn {b : PrimName} (hlen : (reflectPrimParamSorts b).length = 1) :
    b ≠ "String.charactersIn" :=
  fun h => by subst h; revert hlen; decide

/-- 一つの評価する引数の組込みの呼出し（幅を広げる変換・measure・正規表現の所属）: 引数の式の言明から、呼出しの式の
言明を得る。写しの値は、引数の値の項に組込みの値の項（`reflectPrimValueTerm`）を当てた項であり、その解釈は、組込みの
表の署名の結果の型の意味を満たす（署名の形の対応 `ReflectPrimRetAgree` から `ReflectPrimRetInputsAgree.math` で得る）。 -/
theorem Expr.MathMeaningAtIn.callPrim1 {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {b : PrimName} {ts' : List Ty} {es : List Eff} {xs : List RangeIx}
    {labels : List (Option String)} {e : Expr} {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hpa : ReflectPrimRetAgree q.B)
    {s : «Sort»} (hslot : reflectPrimResultSlot b = some (.fixed s))
    (hlen : (reflectPrimParamSorts b).length = 1)
    (hev : e.argValueOf? = none) (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ih : Expr.MathMeaningAtIn Obs cons ι ts η Q B e q rows Δ C Γ Φ R .other E path ηΓ) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.call (.primName b ts' es xs) labels [0] (.cons e .nil)) q rows Δ C Γ Φ R p E
      path ηΓ := by
  have hm := reflectPrimParamSorts_one_ne_matches hlen
  have hci := reflectPrimParamSorts_one_ne_charactersIn hlen
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_call B _ labels _ _)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hp ha hg hc ho hObs hcvr
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨os, hos, hout⟩ := Option.bind_eq_some_iff.mp ho
  have hpl : reflectArgPlans (.primName b ts' es xs) [0] (Exprs.cons e .nil).reflectList = [.translate] := by
    have hm' : (b == "String.matches") = false := by simpa using hm
    simp [reflectArgPlans, hm', Exprs.reflectList]
  rw [hpl] at hos
  rcases reflectCallGuide?_cases hgs with hd | ⟨_, hv, rfl⟩ | ⟨ts0, effs, rs, hh, hf, hpc, rfl⟩ |
      ⟨ts0, effs, rs, hh, gt, hf, hpc, rfl⟩
  · rcases Check.Guide.reflectChildren_eq_some hd with hu | ⟨r, hh, hr', hn, hl⟩
    · rw [hp] at hu
      subst hu
      rw [Check.checkExprAt.eq_def] at hc
      simp at hc
    · rw [hp] at hn
      subst hn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl
      · have hhs : hh.Support q.formation.atoms := by
          simp only [Check.Guide.Support] at hg
          exact hg.1
        obtain ⟨ga, sg, lt, rfl, hsg, hlt, hty, rt, hrt, hfin, hint⟩ :=
          Check.checkExprAt_callPrim1_math hr hD ha hhs hev (hpa.one_shape hslot hlen hm) hctx hc hη hΦ
        have hga : ga.Support q.formation.atoms := by
          simp only [Check.Guide.Support, Check.GuidesSupport] at hg
          exact hg.2.1
        have hlts : lt.Support (· ∈ q.formation.atoms) := by
          have h1 := hhs.tys 0
          rw [hlt] at h1
          exact (Ty.SupportList.iff.mp h1) lt (by simp)
        obtain ⟨lt', as', hh1, ge1, gs1, has, rfl, hce, hrest⟩ := Check.checkTypesAt_cons hty
        simp only [List.cons.injEq] at has
        obtain ⟨rfl, rfl⟩ := has
        have hge1 : ge1.Support q.formation.atoms := by
          simp only [Check.Guide.Support, Check.GuidesSupport] at hga
          exact hga.2.1
        have hch : (Check.Guide.node .Types_cons hh1 [ge1, gs1]).reflectChildren [.Types_cons, .Each_cons] 2 =
            some [ge1, gs1] := by rfl
        unfold Exprs.reflectCasesList? at hos
        simp only [hev, Option.isSome_none, Bool.and_false, Bool.false_eq_true, ↓reduceIte, reflectChild,
          List.getElem?_cons_zero, Option.getD_some, hch, Option.bind_some, ReflectArgPlan.headOf,
          List.getElem?_cons_succ] at hos
        obtain ⟨oe, hoe, hos⟩ := Option.bind_eq_some_iff.mp hos
        obtain ⟨os', hos', rfl⟩ := Option.map_eq_some_iff.mp hos
        have hnil : os' = [] := by
          unfold Exprs.reflectCasesList? at hos'
          obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hos'
          rfl
        subst hnil
        have hme := ih (Check.child (Check.child path' 0) 0) ge1 lt ε oe hlts hge1 hce hoe
          (hObs.of_sub (reflectCallOut?_obligations_sub hout oe (by simp)))
          (by reflect_cov_child [hev])
        have hci' : (b == "String.charactersIn") = false := by simpa using hci
        simp only [reflectCallOut?, reflectOuts, hci', Bool.false_eq_true, ↓reduceIte, List.map_cons,
          List.map_nil] at hout
        obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hout
        refine reflectCombine_meaning (Ms := [MathMeaning cons ι ηΓ (lt.subst ts [])]) (.cons hme .nil) ?_ ?_ hcs
        · intro xs v hx hb
          exact ReflectTermEnv.primCall?_callsAll hx hb
        · intro xs v hx hb
          cases hx with
          | cons hx1 hnil =>
          cases hnil
          rename_i x
          obtain ⟨ox, ax⟩ := x
          cases ox with
          | none => simp [ReflectTermEnv.primCall?, ReflectValue.observed?] at hb
          | some t1 =>
          simp only [ReflectTermEnv.primCall?, List.mapM_cons, List.mapM_nil, ReflectValue.observed?,
            Option.pure_def] at hb
          obtain ⟨⟨t, a'⟩, hpo, rfl⟩ := Option.map_eq_some_iff.mp hb
          obtain ⟨vt, hvt, hint', hbool⟩ := ReflectTermEnv.primCallObserved?_one hm hpo
          have hmo : MathMeaning cons ι ηΓ (lt.subst ts []) (t1.interpret ι η) := by simpa using hx1
          have hpm' := ReflectPrimRetInputsAgree.math (q := q) hpa b _ sg ts' hslot hsg vt hvt
          simp only [hm, ↓reduceIte] at hpm'
          obtain ⟨hsa, hmm⟩ := hpm' rt hrt
          have hwi : reflectWideningPrims.contains b = true → ∃ n, t1.interpret ι η = some (.integer n) :=
            fun hw => hint hlts (hpa.widen_params hslot hw hsg) _ hmo
          have hv := hmm cons ι ηΓ ts (t1.interpret ι η) hwi
          refine ⟨?_, fun hb' u hu => ?_⟩
          · simp only [Option.bind_some]
            rw [hint' ι η ηΓ]
            exact hfin hsa _ _ hmo hv
          · cases hu
            exact hbool hb' ι η
      · rw [Check.checkExprAt_call_external (.inl rfl) (.inr ⟨_, _, _, _, rfl⟩)] at hc
        cases hc
  · unfold Exprs.reflectCasesList? at hos
    simp [hev, reflectChild, Check.Guide.reflectChildren, Check.Guide.reflectPeel] at hos
  · simp only [Expr.primName.injEq] at hf
    exact absurd hf.1 hci
  · simp only [Expr.primName.injEq] at hf
    exact absurd hf.1 hci

end

/-! ## 幅を広げる変換の関数の呼出し

幅を広げる変換の名前（`reflectWideningNames`）の関数の呼出しは、`@reflect` の関数でも欄の参照でも構成子の判定でもなければ、
写しで引数の項そのものになる（`ReflectTermEnv.funCall?`）。型付けは宣言の表の宣言の依存列を読む。呼ぶ関数の宣言の形
の判定（`reflectWidenDeclOk`。宣言の表の全体の `ReflectWidenDeclsAgree` は十分条件）から、結果の型は宣言の結果の型
（`funRetTyAt_widen`）、仮引数の型は整数の sort
（`funTel_widen_param_sort`）であり、整数の観測は結果の型の意味を持つ（`widenDeclRet_meaning`）。 -/

/-- 依存列の具体化（関数の範囲の具体化 `functionRangeTel`）を `k` だけずらし、一つ目の仮引数に値 `w` を当てた結果の型。 -/
def funRetTyAt (q : CheckFormation.Input) (d : FunDecl) (rs : List RangeExpr) (ts : List Ty) (es : List Eff) (k : Nat)
    (w : Val) : Option Ty :=
  match Tel.shiftV k 0 (CheckFormation.instTel q (CheckArguments.functionRangeTel q rs d.tel) ts es) with
  | .param _ _ rest => match CheckFormation.bindValueTel q w rest with
    | .done a _ => some a
    | _ => none
  | _ => none

set_option maxHeartbeats 2000000 in
/-- 幅を広げる変換の宣言の結果の型は、評価した引数で読むと、範囲・型引数・エフェクトの具体化によらず宣言の結果の型である。 -/
theorem funRetTyAt_widen {q : CheckFormation.Input} {d : FunDecl} {rs : List RangeExpr} {ts : List Ty}
    {es : List Eff} {r : Ty} (hd : reflectWidenDeclOk d = true) (h : funRetTyAt q d rs ts es 1 (.var 0) = some r) :
    r = d.ret := by
  obtain ⟨p0, hcp, -, t, -, hret⟩ := reflectWidenDeclOk_spec hd
  unfold funRetTyAt at h
  rw [FunDecl.tel, hcp] at h
  rcases hn : d.coreNames with _ | ⟨n, ns⟩ <;> rw [hn] at h <;>
    rcases hret with hret | hret <;> rw [hret] at h <;> rw [hret] <;> cases rs <;>
    simp [signatureTel, CheckFormation.instTel, CheckArguments.functionRangeTel, CheckFormation.instRangeTel,
      CheckFormation.bindValueTel, Tel.rawBind, Tel.normWith, Tel.shiftV, Ty.rawBind, Ty.normWith, Ty.shiftV,
      Ty.refineNorm, Ty.packRefinements, Ty.core, Ty.refinementPredicates, Pred.conjuncts, Pred.ofConjuncts, predBind,
      termBind, termBind?, upValues, Tel.argumentsEnv, valEnv, typeEnvAt, SubstEnv.rangesOnly, Val.toTerm?,
      SubstEnv.up] at h <;> exact h.symm

/-- 幅を広げる変換の宣言の依存列の仮引数の型は、具体化とずらしの後も整数の sort である。 -/
theorem funTel_widen_param_sort {q : CheckFormation.Input} {d : FunDecl} {rs : List RangeExpr} {ts : List Ty}
    {es : List Eff} {n : String} {a0 : Ty} {rest : Tel} (hd : reflectWidenDeclOk d = true)
    (hT : Tel.shiftV 1 0 (CheckFormation.instTel q (CheckArguments.functionRangeTel q rs d.tel) ts es) =
      .param n a0 rest) : a0.sort? = some .integer := by
  obtain ⟨p0, hcp, hs0, -⟩ := reflectWidenDeclOk_spec hd
  have hp : p0.sort?.isSome = true := by rw [hs0]; rfl
  rw [FunDecl.tel, hcp] at hT
  cases hns : d.coreNames with
  | nil => cases rs <;> simp [hns, signatureTel, CheckFormation.instTel, CheckArguments.functionRangeTel,
      CheckFormation.instRangeTel, Tel.rawBind, Tel.normWith, Tel.shiftV] at hT
  | cons n0 ns =>
  cases rs with
  | nil =>
    simp only [hns, signatureTel, CheckFormation.instTel, CheckArguments.functionRangeTel, Tel.rawBind, Tel.normWith,
      Tel.shiftV, Tel.param.injEq] at hT
    obtain ⟨-, rfl, -⟩ := hT
    have h1 : (Ty.rawBind (typeEnvAt 0 ts es) p0).sort? = p0.sort? := Ty.sort?_rawBind_of_isSome _ _ hp
    rw [Ty.sort?_shiftV, Ty.sort?_normWith_of_isSome _ _ (by rw [h1]; exact hp), h1, hs0]
  | cons r rs =>
    simp only [hns, signatureTel, CheckFormation.instTel, CheckArguments.functionRangeTel,
      CheckFormation.instRangeTel, Tel.rawBind, Tel.normWith, Tel.shiftV, Tel.param.injEq] at hT
    obtain ⟨-, rfl, -⟩ := hT
    rw [Ty.sort?_inst_chain _ _ _ 1 0 p0 hp, hs0]

/-- 幅を広げる変換の宣言の結果の型は、整数の観測を自己に置いた環境で、その観測の意味を持つ。 -/
theorem widenDeclRet_meaning {cons : ConName → Option ConDecl} {ι : SymbolModel} {d : FunDecl}
    (hd : reflectWidenDeclOk d = true) (η : ObservationEnvModel) (us : List Ty) (o : Option Observation)
    (ho : ∃ n, o = some (.integer n)) : MathMeaning cons ι (η.withSelf o) (d.ret.subst us []) o := by
  obtain ⟨-, -, -, t, hts, hret⟩ := reflectWidenDeclOk_spec hd
  obtain ⟨n, rfl⟩ := ho
  rcases hret with hret | hret <;> rw [hret]
  · exact MathMeaning.base_integer hts us n
  · refine MathMeaning.subst_refined_iff.mpr ⟨MathMeaning.base_integer hts us _, ?_⟩
    simp [Pred.conjuncts, Pred.interpret, Pred.atomValue, integerAs, observeAs, Term.interpret,
      ObservationEnvModel.withSelf, Observation.sort]


/-- 写しが幅を広げる変換として扱う名前（`E.widening`）の関数の宣言は、形の判定（`reflectWidenDeclOk`）を通る。条件は写しが
幅を広げる変換として読む名前だけに置く。宣言の表の全体の条件（`ReflectWidenDeclsAgree`）は十分条件である
（`ReflectWidenDeclsAgree.on`）。腕は、呼ぶ一つの関数の条件（`∀ fd, q.D.funs f = some fd → reflectWidenDeclOk fd = true`）を
受け、相互の帰納のまとめでは、この条件から `ReflectWidenDeclsAgreeOn.decl` で渡す。 -/
def ReflectWidenDeclsAgreeOn (E : ReflectTermEnv) (D : Declarations) : Prop :=
  ∀ f, E.widening f = true → ∀ d, D.funs f = some d → reflectWidenDeclOk d = true

/-- 写しが幅を広げる変換として読む名前の関数の宣言は、形の判定を通る。 -/
theorem ReflectWidenDeclsAgreeOn.decl {E : ReflectTermEnv} {D : Declarations} (h : ReflectWidenDeclsAgreeOn E D)
    {f : FunName} (hw : E.widening f = true) : ∀ d, D.funs f = some d → reflectWidenDeclOk d = true :=
  h f hw

/-- 写しが幅を広げる変換として読む名前が全て幅を広げる変換の名前の表に入るなら、宣言の表の全体の条件から、写しの読む名前の
条件が従う。 -/
theorem ReflectWidenDeclsAgree.on {E : ReflectTermEnv} {D : Declarations} (h : ReflectWidenDeclsAgree D)
    (hE : ∀ f, E.widening f = true → f ∈ reflectWideningNames) : ReflectWidenDeclsAgreeOn E D :=
  fun f hw => h f (hE f hw)

/-- 直接の頭の探索が関数の名前に返す辞書の列は空で、依存列は宣言の依存列の具体化である。 -/
theorem CheckArguments.head_funName_tel_nil {q : CheckFormation.Input} {D : Declarations} {B : Builtins}
    {sat : SatDec} {admits : AdmitsDec} {admitsR : RangeAdmitsDec} {caller : List Bool} {C : TypeCtx} {Γ : Ctx}
    {path : List Nat} {f : FunName} {ts : List Ty} {es : List Eff} {xs : List RangeIx} {g : HeadGuide} {t : Tel}
    {ds : List DictEv}
    (h : CheckArguments.head q D B sat admits admitsR caller C Γ path (.funName f ts es xs) g = some (t, ds)) :
    ds = [] ∧ ∃ rs fd, D.funs f = some fd ∧
      t = CheckFormation.instTel q (CheckArguments.functionRangeTel q rs fd.tel) ts es := by
  cases g <;> simp only [CheckArguments.head, reduceCtorEq] at h
  cases hrs : closedRanges xs with
  | none => simp [hrs] at h
  | some rs =>
    simp only [hrs] at h
    cases hf : D.funs f with
    | none => simp [hf] at h
    | some fd =>
      simp only [hf, Option.bind_eq_bind, Option.bind_some] at h
      have h2 : (if (_ : Bool) = true then some ((_ : Tel), ([] : List DictEv)) else none) = some (t, ds) := h
      split at h2
      · cases h2; exact ⟨rfl, rs, fd, rfl, rfl⟩
      · cases h2

/-- 一つの評価する引数の幅を広げる変換の呼出し（`E_CallDirect`）の数学の読みの検査の成功: 引数は案内の型 `lt` で検査され、
引数の観測 `o` は整数で、`o` を自己に置いた環境で `o` が宣言の結果の型の意味を満たせば、`o` は検査の型の意味を満たす。 -/
theorem Check.checkExprAt_callWiden1_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {f : FunName} {ts' : List Ty} {es : List Eff} {xs : List RangeIx}
    {labels : List (Option String)} {e : Expr} {a : Ty} {ε : Eff} {hh : Check.Hints} {gs : List Check.Guide}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (ha : a.Support (· ∈ q.formation.atoms)) (hhs : hh.Support q.formation.atoms) (hev : e.argValueOf? = none)
    (hwd : ∀ fd, q.D.funs f = some fd → reflectWidenDeclOk fd = true)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.call (.funName f ts' es xs) labels [0] (.cons e .nil)) a ε
      (.node .E_CallDirect hh gs) = true)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    ∃ ga lt, gs = [ga] ∧ hh.tys 0 = [lt] ∧
      Check.checkTypesAt q rows Δ C Γ Φ R (Check.child path 0) (.cons e .nil) [lt] ε ga = true ∧
      (lt.Support (· ∈ q.formation.atoms) → ∀ o, MathMeaning cons ι ηΓ (lt.subst ts []) o →
        MathMeaning cons ι ηΓ (a.subst ts []) o) := by
  obtain ⟨ga, t, ds, rfl, hhd, -, hty, hv, hsub⟩ := Check.checkExprAt_callDirect_vals hc
  unfold Check.head at hhd
  obtain ⟨rfl, rs, fd, hfd, rfl⟩ := CheckArguments.head_funName_tel_nil hhd
  have hok := hwd fd hfd
  have hevl : (Exprs.cons e .nil).evaluated = .cons e .nil := by simp [hev]
  rw [hevl] at hty
  obtain ⟨lt, as', hh1, ge1, gs1, has, hg1, hce1, hrest⟩ := Check.checkTypesAt_cons hty
  obtain rfl := Check.checkTypesAt_nil_tys hrest
  rw [has] at hty hv hsub
  have hvals : (([] : List DictEv).map fun d => d.toVal.rename (· + [lt].length)) ++
      recordFields [0].length [0] (argValues [lt].length (Exprs.cons e .nil).argPlan) (.const .unit) = [.var 0] := by
    simp [Exprs.argPlan, hev, argValues, argEvals, recordFields, fieldAt]
  rw [hvals] at hv
  simp only [List.length_singleton] at hv hsub
  unfold Check.valsTel at hv
  obtain ⟨n, a0, rest, bb, g, c, a', e', path'', hT, hgs, harg, hcs, hbind, heq⟩ := CheckArguments.valsTel_one_args hv
  have hat : funRetTyAt q.formation fd rs ts' es 1 (.var 0) = some a' := by
    simp only [funRetTyAt, hT, hbind]
  have ha' := funRetTyAt_widen hok hat
  subst ha'
  have hΦ1 : ∀ o, ∀ x ∈ liftMany 1 Φ, x.interpret ι (ηΓ.withSelf o) = true := by
    intro o x hx'
    have hx2 : x ∈ Φ.map Pred.lift := hx'
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx2
    rw [Pred.interpret_lift_withSelf]
    exact hΦ y hy
  refine ⟨ga, lt, rfl, has, hty, fun hls o hm => ?_⟩
  have hη' : ObservationEnvModel.MathCtxSubst cons ι ts (ηΓ.withSelf o) (bindParams Γ [lt]) := hη.extend hm
  -- 引数の観測は整数
  have hint : ∃ n, o = some (.integer n) := by
    have hctx' : CheckFormation.CtxSupport q.formation.atoms (bindParams Γ [lt]) := hctx.extend hls
    have hga : CheckArguments.ElemGuidesSupport q.formation.atoms (hh.args 0) := by
      unfold Check.Hints.args
      cases h0 : hh.arguments[0]? with
      | none => simp [CheckArguments.ElemGuidesSupport]
      | some gs0 => exact hhs.arguments gs0 (List.mem_of_getElem? h0)
    rw [hgs] at hga
    simp only [CheckArguments.ElemGuidesSupport, CheckArguments.ElemGuide.Support] at hga
    obtain ⟨⟨hbb, hg, hc1⟩, -⟩ := hga
    simp only [hr] at hcs
    have hm1 := CheckArguments.arg_var_math (cons := cons) (ts := ts) hr (by decide : 0 < 1) hctx' hη' (hΦ1 o) g _ bb
      hbb hg harg
    have hsa := funTel_widen_param_sort hok hT
    have hm2 := LeCertificate.checkAs_math_transfer_subst hD hbb (Ty.support_of_sort_integer _ _ hsa) hc1 hcs hη'
      (hΦ1 o) _ hm1
    exact MathMeaning.integer_of_sort hm2 hsa
  have hval := widenDeclRet_meaning (cons := cons) (ι := ι) hok ηΓ ts o hint
  have hsa : fd.ret.Support (· ∈ q.formation.atoms) := by
    obtain ⟨-, -, -, t0, -, hret⟩ := reflectWidenDeclOk_spec hok
    rcases hret with hret | hret <;> rw [hret] <;> simp [Ty.Support]
  have hty' : fd.ret = hh.ty 0 := (CheckCompare.rawTyEq_spec hsa (hhs.ty 0)).mp heq
  rw [hty'] at hval
  simp only [Check.subtype, hr] at hsub
  have ha' : (a.shiftV 1 0).Support (· ∈ q.formation.atoms) := (Ty.support_shiftV_iff _ _ _ _).mpr ha
  have hm' := LeCertificate.checkAs_math_transfer_subst hD (hhs.ty 0) ha' (hhs.le 0) hsub hη' (hΦ1 o) _ hval
  exact MathMeaning.unshift_withSelf_subst hη.1 hm'

section
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}

/-- 一つの評価する引数の幅を広げる変換の呼出し（関数の名前の呼出し。`@reflect` の関数でも欄の参照でも構成子の判定でもない）:
引数の式の言明から、呼出しの式の言明を得る。写しの値は引数の値の項そのものであり、呼ぶ関数の宣言の形の判定
（`reflectWidenDeclOk`）から、その解釈は検査の型の意味を満たす。 -/
theorem Expr.MathMeaningAtIn.callWiden1 {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {f : FunName} {ts' : List Ty} {es : List Eff} {xs : List RangeIx}
    {labels : List (Option String)} {e : Expr} {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (hwd : ∀ fd, q.D.funs f = some fd → reflectWidenDeclOk fd = true)
    (htest : B.testerOf f = none) (hsig : E.sigOf f = none)
    (hacc : E.accessorOf f = none)
    (hev : e.argValueOf? = none) (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ih : Expr.MathMeaningAtIn Obs cons ι ts η Q B e q rows Δ C Γ Φ R .other E path ηΓ) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.call (.funName f ts' es xs) labels [0] (.cons e .nil)) q rows Δ C Γ Φ R p E
      path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_call B _ labels _ _)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hp ha hg hc ho hObs hcvr
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨os, hos, hout⟩ := Option.bind_eq_some_iff.mp ho
  have hpl : reflectArgPlans (.funName f ts' es xs) [0] (Exprs.cons e .nil).reflectList = [.translate] := by
    simp [reflectArgPlans, Exprs.reflectList]
  rw [hpl] at hos
  rcases reflectCallGuide?_cases hgs with hd | ⟨_, hv, rfl⟩ | ⟨ts0, effs, rs, hh, hf, hpc, rfl⟩ |
      ⟨ts0, effs, rs, hh, gt, hf, hpc, rfl⟩
  · rcases Check.Guide.reflectChildren_eq_some hd with hu | ⟨r, hh, hr', hn, hl⟩
    · rw [hp] at hu
      subst hu
      rw [Check.checkExprAt.eq_def] at hc
      simp at hc
    · rw [hp] at hn
      subst hn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl
      · have hhs : hh.Support q.formation.atoms := by
          simp only [Check.Guide.Support] at hg
          exact hg.1
        obtain ⟨ga, lt, rfl, hlt, hty, hfin⟩ :=
          Check.checkExprAt_callWiden1_math hr hD ha hhs hev hwd hctx hc hη hΦ
        have hga : ga.Support q.formation.atoms := by
          simp only [Check.Guide.Support, Check.GuidesSupport] at hg
          exact hg.2.1
        have hlts : lt.Support (· ∈ q.formation.atoms) := by
          have h1 := hhs.tys 0
          rw [hlt] at h1
          exact (Ty.SupportList.iff.mp h1) lt (by simp)
        obtain ⟨lt', as', hh1, ge1, gs1, has, rfl, hce, hrest⟩ := Check.checkTypesAt_cons hty
        simp only [List.cons.injEq] at has
        obtain ⟨rfl, rfl⟩ := has
        have hge1 : ge1.Support q.formation.atoms := by
          simp only [Check.Guide.Support, Check.GuidesSupport] at hga
          exact hga.2.1
        have hch : (Check.Guide.node .Types_cons hh1 [ge1, gs1]).reflectChildren [.Types_cons, .Each_cons] 2 =
            some [ge1, gs1] := by rfl
        unfold Exprs.reflectCasesList? at hos
        simp only [hev, Option.isSome_none, Bool.and_false, Bool.false_eq_true, ↓reduceIte, reflectChild,
          List.getElem?_cons_zero, Option.getD_some, hch, Option.bind_some, ReflectArgPlan.headOf,
          List.getElem?_cons_succ] at hos
        obtain ⟨oe, hoe, hos⟩ := Option.bind_eq_some_iff.mp hos
        obtain ⟨os', hos', rfl⟩ := Option.map_eq_some_iff.mp hos
        have hnil : os' = [] := by
          unfold Exprs.reflectCasesList? at hos'
          obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hos'
          rfl
        subst hnil
        have hme := ih (Check.child (Check.child path' 0) 0) ge1 lt ε oe hlts hge1 hce hoe
          (hObs.of_sub (reflectCallOut?_obligations_sub hout oe (by simp)))
          (by reflect_cov_child [hev])
        simp only [reflectCallOut?, reflectOuts, htest, hsig, List.map_cons, List.map_nil] at hout
        obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hout
        refine reflectCombine_meaning (Ms := [MathMeaning cons ι ηΓ (lt.subst ts [])]) (.cons hme .nil) ?_ ?_ hcs
        · intro xs v hx hb
          exact ReflectTermEnv.funCall?_callsAll_of_sigOf_none hsig hx hb
        · intro xs v hx hb
          cases hx with
          | cons hx1 hnil =>
          cases hnil
          rename_i x
          obtain ⟨ox, ax⟩ := x
          simp only [ReflectTermEnv.funCall?, ReflectTermEnv.call?, hsig, Option.bind_none,
            ReflectTermEnv.accessor?, hacc] at hb
          split at hb
          · cases ox with
            | none => simp [ReflectValue.observed?] at hb
            | some t1 =>
            simp only [List.mapM_cons, List.mapM_nil, ReflectValue.observed?, Option.pure_def] at hb
            obtain ⟨⟨t, a'⟩, hpo, rfl⟩ := Option.map_eq_some_iff.mp hb
            simp only [reflectWidenTerm?] at hpo
            split at hpo
            · cases hpo
              have hmo : MathMeaning cons ι ηΓ (lt.subst ts []) (t1.interpret ι η) := by simpa using hx1
              refine ⟨by simpa using hfin hlts _ hmo, fun hb' => by dsimp only at hb'; exact absurd hb' (by decide)⟩
            · cases hpo
          · cases hb
      · rw [Check.checkExprAt_call_external (.inl rfl) (.inl ⟨_, _, _, _, rfl⟩)] at hc
        cases hc
  · unfold Exprs.reflectCasesList? at hos
    simp [hev, reflectChild, Check.Guide.reflectChildren, Check.Guide.reflectPeel] at hos
  · cases hf
  · cases hf

end

/-! ## 右辺が名前のパイプ

右辺が組込みか幅を広げる変換の関数の名前のパイプ（`E_PipeApplyDirect`）は、左辺を案内の型 `h.ty 0` で検査し、左辺の変数
（`.var 0`）を当てた依存列の結果の型 `h.ty 1` から検査の型への部分型を照らす。写しは左辺の写し一つを引数の列にした呼出しの
写し（`reflectCallOut? B E path rhs [0] [l] [ol]`）である。腕は直接の呼出しの腕と同じ形で閉じる。 -/

/-- 右辺が名前のパイプの規則（`E_PipeApplyDirect`）の検査の成功の形（依存列に当てる値の列を書いた形）。 -/
theorem Check.checkExprAt_pipeApplyDirect_vals {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {l rhs : Expr} {a : Ty} {ε : Eff}
    {h : Check.Hints} {gs : List Check.Guide}
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.pipe l rhs) a ε (.node .E_PipeApplyDirect h gs) = true) :
    ∃ gl t ds, gs = [gl] ∧ Check.head q rows C Γ path rhs h 0 = some (t, ds) ∧
      Check.checkExprAt q rows Δ C Γ Φ R .other (Check.child path 0) l (h.ty 0) ε gl = true ∧
      Check.valsTel q C Γ 1 (bindParams Γ [h.ty 0]) (liftMany 1 Φ) path
        (ds.map (fun d => d.toVal.rename (· + 1)) ++ [.var 0]) (Tel.shiftV 1 0 t) (h.ty 1) (h.eff 0) h 0 = true ∧
      Check.subtype q (bindParams Γ [h.ty 0]) (liftMany 1 Φ) h 0 (h.ty 1) (a.shiftV 1 0) = true := by
  rw [Check.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · rename_i l' rhs' gl heq
    simp only [Expr.pipe.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    split at hc
    · rename_i t ds hh
      simp only [Bool.and_eq_true, Check.allChecks] at hc
      exact ⟨gl, t, ds, rfl, hh, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩
    · cases hc
  · cases hc

/-- 右辺が引数の無い呼出しのパイプの規則（`E_PipeCallDirect`）の検査の成功の形を、右辺が名前のパイプ
（`Check.checkExprAt_pipeApplyDirect_vals`）と同じ形で述べる。引数の型の列は空で、依存列に当てる値は辞書の列と左辺
（`.var 0`）である。 -/
theorem Check.checkExprAt_pipeCallDirectNil_vals {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {l f : Expr}
    {labels : List (Option String)} {a : Ty} {ε : Eff} {h : Check.Hints} {gs : List Check.Guide}
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.pipe l (.call f labels [] .nil)) a ε
      (.node .E_PipeCallDirect h gs) = true) :
    ∃ gl ga t ds, gs = [gl, ga] ∧ Check.head q rows C Γ path f h 0 = some (t, ds) ∧
      Check.checkExprAt q rows Δ C Γ Φ R .other (Check.child path 0) l (h.ty 0) ε gl = true ∧
      Check.valsTel q C Γ 1 (bindParams Γ [h.ty 0]) (liftMany 1 Φ) path
        (ds.map (fun d => d.toVal.rename (· + 1)) ++ [.var 0]) (Tel.shiftV 1 0 t) (h.ty 1) (h.eff 0) h 0 = true ∧
      Check.subtype q (bindParams Γ [h.ty 0]) (liftMany 1 Φ) h 0 (h.ty 1) (a.shiftV 1 0) = true := by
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
      have hnil := Check.checkTypesAt_nil_tys hc.2.2.1
      rw [hnil] at hc
      simp only [List.length_nil, Nat.zero_add, List.map_nil,
        recordFields, List.range_one, List.map_cons, fieldAt] at hc
      exact ⟨gl, ga, t, ds, rfl, hh, hc.2.1, by simpa using hc.2.2.2.1, hc.2.2.2.2.1⟩
    · cases hc
  · cases hc

/-- 右辺が一つの仮引数の組込みのパイプの数学の読みの検査の成功を、頭の探索・依存列の具体化の検査・部分型の検査から述べる
（`E_PipeApplyDirect` と、引数の無い呼出しの `E_PipeCallDirect` に共通）。 -/
theorem Check.pipePrimVals_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {rows : List Bool} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred}
    {path : List Nat} {b : PrimName} {ts' : List Ty} {es : List Eff} {xs : List RangeIx}
    {a : Ty} {hh : Check.Hints} {t : Tel} {ds : List DictEv}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (ha : a.Support (· ∈ q.formation.atoms)) (hhs : hh.Support q.formation.atoms)
    (hshape : ∀ sg, q.B.sig b = some sg → sg.params.length = 1 ∧ ∃ t P,
      (P = .eq (.var 0) (.var 1) ∨ (∃ m, P = .eq (.var 0) (.measure m (.var 1))) ∨
        P = predicateIff (boolCond (.var 0) true) (regexPatternAtom (.var 1))) ∧
      (sg.ret = .base t ∨ sg.ret = .refined (.base t) P))
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ)
    (hhd : Check.head q rows C Γ path (.primName b ts' es xs) hh 0 = some (t, ds))
    (hv : Check.valsTel q C Γ 1 (bindParams Γ [hh.ty 0]) (liftMany 1 Φ) path
        (ds.map (fun d => d.toVal.rename (· + 1)) ++ [.var 0]) (Tel.shiftV 1 0 t) (hh.ty 1) (hh.eff 0) hh 0 = true)
    (hsub : Check.subtype q (bindParams Γ [hh.ty 0]) (liftMany 1 Φ) hh 0 (hh.ty 1) (a.shiftV 1 0) = true)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    ∃ sg, q.B.sig b = some sg ∧
      ∃ rt, opRetTy1 q.formation sg ts' = some rt ∧
        (rt.Support (· ∈ q.formation.atoms) → ∀ o v, MathMeaning cons ι ηΓ ((hh.ty 0).subst ts []) o →
          MathMeaning cons ι (ηΓ.withSelf o) (rt.subst ts []) v → MathMeaning cons ι ηΓ (a.subst ts []) v) ∧
        ((∀ p ∈ sg.params, p.sort? = some .integer) →
          ∀ o, MathMeaning cons ι ηΓ ((hh.ty 0).subst ts []) o → ∃ n, o = some (.integer n)) := by
  unfold Check.head at hhd
  obtain ⟨rfl, rs, sg, hsg, rfl⟩ := CheckArguments.head_primName_tel_nil hhd
  simp only [List.map_nil, List.nil_append] at hv
  unfold Check.valsTel at hv
  obtain ⟨n, a0, rest, bb, g, c, a', e', path'', hT, hgs, harg, hcs, hbind, heq⟩ := CheckArguments.valsTel_one_args hv
  have hat : primRetTyAt q.formation sg rs ts' es 1 (.var 0) = some a' := by
    simp only [primRetTyAt, hT, hbind]
  obtain ⟨hl1, t0, P, hP, hret⟩ := hshape sg hsg
  have hret1 : opRetTy1 q.formation sg ts' = some a' := by
    rw [← primRetTyAt_one_eq (rs := rs) (es := es) hP hl1 hret]; exact hat
  have hΦ1 : ∀ o, ∀ x ∈ liftMany 1 Φ, x.interpret ι (ηΓ.withSelf o) = true := by
    intro o x hx'
    have hx2 : x ∈ Φ.map Pred.lift := hx'
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx2
    rw [Pred.interpret_lift_withSelf]
    exact hΦ y hy
  refine ⟨sg, hsg, a', hret1, fun hsa o v hm hval => ?_, fun hall o hm => ?_⟩
  · have hty' : a' = hh.ty 1 := (CheckCompare.rawTyEq_spec hsa (hhs.ty 1)).mp heq
    subst hty'
    have hη' : ObservationEnvModel.MathCtxSubst cons ι ts (ηΓ.withSelf o) (bindParams Γ [hh.ty 0]) :=
      hη.extend hm
    simp only [Check.subtype, hr] at hsub
    have ha' : (a.shiftV 1 0).Support (· ∈ q.formation.atoms) := (Ty.support_shiftV_iff _ _ _ _).mpr ha
    have hm' := LeCertificate.checkAs_math_transfer_subst hD (hhs.ty 1) ha' (hhs.le 0) hsub hη' (hΦ1 o) _ hval
    exact MathMeaning.unshift_withSelf_subst hη.1 hm'
  · have hη' : ObservationEnvModel.MathCtxSubst cons ι ts (ηΓ.withSelf o) (bindParams Γ [hh.ty 0]) :=
      hη.extend hm
    have hctx' : CheckFormation.CtxSupport q.formation.atoms (bindParams Γ [hh.ty 0]) := hctx.extend (hhs.ty 0)
    have hga : CheckArguments.ElemGuidesSupport q.formation.atoms (hh.args 0) := by
      unfold Check.Hints.args
      cases h0 : hh.arguments[0]? with
      | none => simp [CheckArguments.ElemGuidesSupport]
      | some gs0 => exact hhs.arguments gs0 (List.mem_of_getElem? h0)
    rw [hgs] at hga
    simp only [CheckArguments.ElemGuidesSupport, CheckArguments.ElemGuide.Support] at hga
    obtain ⟨⟨hbb, hg, hc1⟩, -⟩ := hga
    simp only [hr] at hcs
    have hm1 := CheckArguments.arg_var_math (cons := cons) (ts := ts) hr (by decide : 0 < 1) hctx' hη' (hΦ1 o) g _ bb
      hbb hg harg
    simp only [PrimSig.tel] at hT
    cases hns : sg.names with
    | nil => simp [hns, signatureTel, CheckFormation.instTel, CheckFormation.instRangeTel, Tel.rawBind, Tel.normWith,
        Tel.shiftV] at hT
    | cons n0 ns =>
    cases hps : sg.params with
    | nil => simp [hns, hps, signatureTel, CheckFormation.instTel, CheckFormation.instRangeTel, Tel.rawBind,
        Tel.normWith, Tel.shiftV] at hT
    | cons p0 ps =>
    simp only [hns, hps, signatureTel, CheckFormation.instTel, CheckFormation.instRangeTel, Tel.rawBind, Tel.normWith,
      Tel.shiftV, Tel.param.injEq] at hT
    obtain ⟨-, rfl, rfl⟩ := hT
    have hs0 : p0.sort? = some .integer := hall p0 (by simp [hps])
    have hsa := Ty.sort?_inst_chain q.formation.atoms (SubstEnv.rangesOnly rs) (typeEnvAt 0 ts' es) 1 0 p0
      (by rw [hs0]; rfl)
    rw [hs0] at hsa
    have hm2 := LeCertificate.checkAs_math_transfer_subst hD hbb (Ty.support_of_sort_integer _ _ hsa) hc1 hcs hη'
      (hΦ1 o) _ hm1
    exact MathMeaning.integer_of_sort hm2 hsa

/-- 右辺が幅を広げる変換の関数のパイプの数学の読みの検査の成功を、頭の探索・依存列の具体化の検査・部分型の検査から述べる
（`E_PipeApplyDirect` と、引数の無い呼出しの `E_PipeCallDirect` に共通）。 -/
theorem Check.pipeWidenVals_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {rows : List Bool} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred}
    {path : List Nat} {f : FunName} {ts' : List Ty} {es : List Eff} {xs : List RangeIx}
    {a : Ty} {hh : Check.Hints} {t : Tel} {ds : List DictEv}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (ha : a.Support (· ∈ q.formation.atoms)) (hhs : hh.Support q.formation.atoms)
    (hwd : ∀ fd, q.D.funs f = some fd → reflectWidenDeclOk fd = true)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ)
    (hhd : Check.head q rows C Γ path (.funName f ts' es xs) hh 0 = some (t, ds))
    (hv : Check.valsTel q C Γ 1 (bindParams Γ [hh.ty 0]) (liftMany 1 Φ) path
        (ds.map (fun d => d.toVal.rename (· + 1)) ++ [.var 0]) (Tel.shiftV 1 0 t) (hh.ty 1) (hh.eff 0) hh 0 = true)
    (hsub : Check.subtype q (bindParams Γ [hh.ty 0]) (liftMany 1 Φ) hh 0 (hh.ty 1) (a.shiftV 1 0) = true)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    ∀ o, MathMeaning cons ι ηΓ ((hh.ty 0).subst ts []) o → MathMeaning cons ι ηΓ (a.subst ts []) o := by
  unfold Check.head at hhd
  obtain ⟨rfl, rs, fd, hfd, rfl⟩ := CheckArguments.head_funName_tel_nil hhd
  have hok := hwd fd hfd
  simp only [List.map_nil, List.nil_append] at hv
  unfold Check.valsTel at hv
  obtain ⟨n, a0, rest, bb, g, c, a', e', path'', hT, hgs, harg, hcs, hbind, heq⟩ := CheckArguments.valsTel_one_args hv
  have hat : funRetTyAt q.formation fd rs ts' es 1 (.var 0) = some a' := by
    simp only [funRetTyAt, hT, hbind]
  have ha' := funRetTyAt_widen hok hat
  subst ha'
  have hΦ1 : ∀ o, ∀ x ∈ liftMany 1 Φ, x.interpret ι (ηΓ.withSelf o) = true := by
    intro o x hx'
    have hx2 : x ∈ Φ.map Pred.lift := hx'
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx2
    rw [Pred.interpret_lift_withSelf]
    exact hΦ y hy
  intro o hm
  have hη' : ObservationEnvModel.MathCtxSubst cons ι ts (ηΓ.withSelf o) (bindParams Γ [hh.ty 0]) := hη.extend hm
  have hint : ∃ n, o = some (.integer n) := by
    have hctx' : CheckFormation.CtxSupport q.formation.atoms (bindParams Γ [hh.ty 0]) := hctx.extend (hhs.ty 0)
    have hga : CheckArguments.ElemGuidesSupport q.formation.atoms (hh.args 0) := by
      unfold Check.Hints.args
      cases h0 : hh.arguments[0]? with
      | none => simp [CheckArguments.ElemGuidesSupport]
      | some gs0 => exact hhs.arguments gs0 (List.mem_of_getElem? h0)
    rw [hgs] at hga
    simp only [CheckArguments.ElemGuidesSupport, CheckArguments.ElemGuide.Support] at hga
    obtain ⟨⟨hbb, hg, hc1⟩, -⟩ := hga
    simp only [hr] at hcs
    have hm1 := CheckArguments.arg_var_math (cons := cons) (ts := ts) hr (by decide : 0 < 1) hctx' hη' (hΦ1 o) g _ bb
      hbb hg harg
    have hsa := funTel_widen_param_sort hok hT
    have hm2 := LeCertificate.checkAs_math_transfer_subst hD hbb (Ty.support_of_sort_integer _ _ hsa) hc1 hcs hη'
      (hΦ1 o) _ hm1
    exact MathMeaning.integer_of_sort hm2 hsa
  have hval := widenDeclRet_meaning (cons := cons) (ι := ι) hok ηΓ ts o hint
  have hsa : fd.ret.Support (· ∈ q.formation.atoms) := by
    obtain ⟨-, -, -, t0, -, hret⟩ := reflectWidenDeclOk_spec hok
    rcases hret with hret | hret <;> rw [hret] <;> simp [Ty.Support]
  have hty' : fd.ret = hh.ty 1 := (CheckCompare.rawTyEq_spec hsa (hhs.ty 1)).mp heq
  rw [hty'] at hval
  simp only [Check.subtype, hr] at hsub
  have ha' : (a.shiftV 1 0).Support (· ∈ q.formation.atoms) := (Ty.support_shiftV_iff _ _ _ _).mpr ha
  have hm' := LeCertificate.checkAs_math_transfer_subst hD (hhs.ty 1) ha' (hhs.le 0) hsub hη' (hΦ1 o) _ hval
  exact MathMeaning.unshift_withSelf_subst hη.1 hm'

/-- 右辺が一つの仮引数の組込みの名前のパイプ（`E_PipeApplyDirect`）の数学の読みの検査の成功（`Check.checkExprAt_callPrim1_math`
のパイプの版。左辺の型は案内の型 `h.ty 0`）。 -/
theorem Check.checkExprAt_pipePrim_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {b : PrimName} {ts' : List Ty} {es : List Eff} {xs : List RangeIx}
    {l : Expr} {a : Ty} {ε : Eff} {hh : Check.Hints} {gs : List Check.Guide}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (ha : a.Support (· ∈ q.formation.atoms)) (hhs : hh.Support q.formation.atoms)
    (hshape : ∀ sg, q.B.sig b = some sg → sg.params.length = 1 ∧ ∃ t P,
      (P = .eq (.var 0) (.var 1) ∨ (∃ m, P = .eq (.var 0) (.measure m (.var 1))) ∨
        P = predicateIff (boolCond (.var 0) true) (regexPatternAtom (.var 1))) ∧
      (sg.ret = .base t ∨ sg.ret = .refined (.base t) P))
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.pipe l (.primName b ts' es xs)) a ε
      (.node .E_PipeApplyDirect hh gs) = true)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    ∃ gl sg, gs = [gl] ∧ q.B.sig b = some sg ∧
      Check.checkExprAt q rows Δ C Γ Φ R .other (Check.child path 0) l (hh.ty 0) ε gl = true ∧
      ∃ rt, opRetTy1 q.formation sg ts' = some rt ∧
        (rt.Support (· ∈ q.formation.atoms) → ∀ o v, MathMeaning cons ι ηΓ ((hh.ty 0).subst ts []) o →
          MathMeaning cons ι (ηΓ.withSelf o) (rt.subst ts []) v → MathMeaning cons ι ηΓ (a.subst ts []) v) ∧
        ((∀ p ∈ sg.params, p.sort? = some .integer) →
          ∀ o, MathMeaning cons ι ηΓ ((hh.ty 0).subst ts []) o → ∃ n, o = some (.integer n)) := by
  obtain ⟨gl, t, ds, rfl, hhd, hcl, hv, hsub⟩ := Check.checkExprAt_pipeApplyDirect_vals hc
  obtain ⟨sg, hsg, rt, hrt, hfin, hint⟩ := Check.pipePrimVals_math hr hD ha hhs hshape hctx hhd hv hsub hη hΦ
  exact ⟨gl, sg, rfl, hsg, hcl, rt, hrt, hfin, hint⟩

/-- 右辺が幅を広げる変換の関数の名前のパイプ（`E_PipeApplyDirect`）の数学の読みの検査の成功（`Check.checkExprAt_callWiden1_math`
のパイプの版）。 -/
theorem Check.checkExprAt_pipeWiden_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {f : FunName} {ts' : List Ty} {es : List Eff} {xs : List RangeIx}
    {l : Expr} {a : Ty} {ε : Eff} {hh : Check.Hints} {gs : List Check.Guide}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (ha : a.Support (· ∈ q.formation.atoms)) (hhs : hh.Support q.formation.atoms)
    (hwd : ∀ fd, q.D.funs f = some fd → reflectWidenDeclOk fd = true)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.pipe l (.funName f ts' es xs)) a ε
      (.node .E_PipeApplyDirect hh gs) = true)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    ∃ gl, gs = [gl] ∧ Check.checkExprAt q rows Δ C Γ Φ R .other (Check.child path 0) l (hh.ty 0) ε gl = true ∧
      ∀ o, MathMeaning cons ι ηΓ ((hh.ty 0).subst ts []) o → MathMeaning cons ι ηΓ (a.subst ts []) o := by
  obtain ⟨gl, t, ds, rfl, hhd, hcl, hv, hsub⟩ := Check.checkExprAt_pipeApplyDirect_vals hc
  exact ⟨gl, rfl, hcl, Check.pipeWidenVals_math hr hD ha hhs hwd hctx hhd hv hsub hη hΦ⟩

section
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}

/-- 右辺が一つの仮引数の組込み（幅を広げる変換・measure・正規表現の所属）の名前のパイプ: 左辺の式の言明から、パイプの式の
言明を得る（`Expr.MathMeaningAtIn.callPrim1` のパイプの版）。 -/
theorem Expr.MathMeaningAtIn.pipePrim {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {b : PrimName} {ts' : List Ty} {es : List Eff} {xs : List RangeIx}
    {l : Expr} {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hpa : ReflectPrimRetAgree q.B)
    {s : «Sort»} (hslot : reflectPrimResultSlot b = some (.fixed s))
    (hlen : (reflectPrimParamSorts b).length = 1)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ih : Expr.MathMeaningAtIn Obs cons ι ts η Q B l q rows Δ C Γ Φ R .other E path ηΓ) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.pipe l (.primName b ts' es xs)) q rows Δ C Γ Φ R p E path ηΓ := by
  have hm := reflectPrimParamSorts_one_ne_matches hlen
  have hci := reflectPrimParamSorts_one_ne_charactersIn hlen
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_pipe B _ _)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hp ha hg hc ho hObs hcvr
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨ol, hol, hout⟩ := Option.bind_eq_some_iff.mp ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
  · rw [hp] at hu
    subst hu
    rw [Check.checkExprAt.eq_def] at hc
    simp at hc
  · rw [hp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    have hhs : hh.Support q.formation.atoms := by
      simp only [Check.Guide.Support] at hg
      exact hg.1
    obtain ⟨gl, sg, rfl, hsg, hcl, rt, hrt, hfin, hint⟩ :=
      Check.checkExprAt_pipePrim_math hr hD ha hhs (hpa.one_shape hslot hlen hm) hctx hc hη hΦ
    have hgl : gl.Support q.formation.atoms := by
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      exact hg.2.1
    have hme := ih (Check.child path' 0) gl (hh.ty 0) ε ol (hhs.ty 0) hgl hcl hol
      (hObs.of_sub (reflectCallOut?_obligations_sub hout ol (by simp)))
          (by reflect_cov_child)
    have hci' : (b == "String.charactersIn") = false := by simpa using hci
    simp only [reflectCallOut?, reflectOuts, hci', Bool.false_eq_true, ↓reduceIte, List.map_cons,
      List.map_nil] at hout
    obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hout
    refine reflectCombine_meaning (Ms := [MathMeaning cons ι ηΓ ((hh.ty 0).subst ts [])]) (.cons hme .nil) ?_ ?_ hcs
    · intro xs v hx hb
      exact ReflectTermEnv.primCall?_callsAll hx hb
    · intro xs v hx hb
      cases hx with
      | cons hx1 hnil =>
      cases hnil
      rename_i x
      obtain ⟨ox, ax⟩ := x
      cases ox with
      | none => simp [ReflectTermEnv.primCall?, ReflectValue.observed?] at hb
      | some t1 =>
      simp only [ReflectTermEnv.primCall?, List.mapM_cons, List.mapM_nil, ReflectValue.observed?,
        Option.pure_def] at hb
      obtain ⟨⟨t, a'⟩, hpo, rfl⟩ := Option.map_eq_some_iff.mp hb
      obtain ⟨vt, hvt, hint', hbool⟩ := ReflectTermEnv.primCallObserved?_one hm hpo
      have hmo : MathMeaning cons ι ηΓ ((hh.ty 0).subst ts []) (t1.interpret ι η) := by simpa using hx1
      have hpm' := ReflectPrimRetInputsAgree.math (q := q) hpa b _ sg ts' hslot hsg vt hvt
      simp only [hm, ↓reduceIte] at hpm'
      obtain ⟨hsa, hmm⟩ := hpm' rt hrt
      have hwi : reflectWideningPrims.contains b = true → ∃ n, t1.interpret ι η = some (.integer n) :=
        fun hw => hint (hpa.widen_params hslot hw hsg) _ hmo
      have hv := hmm cons ι ηΓ ts (t1.interpret ι η) hwi
      refine ⟨?_, fun hb' u hu => ?_⟩
      · simp only [Option.bind_some]
        rw [hint' ι η ηΓ]
        exact hfin hsa _ _ hmo hv
      · cases hu
        exact hbool hb' ι η

/-- 右辺が幅を広げる変換の関数の名前のパイプ: 左辺の式の言明から、パイプの式の言明を得る（`Expr.MathMeaningAtIn.callWiden1` の
パイプの版）。 -/
theorem Expr.MathMeaningAtIn.pipeWiden {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {f : FunName} {ts' : List Ty} {es : List Eff} {xs : List RangeIx}
    {l : Expr} {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (hwd : ∀ fd, q.D.funs f = some fd → reflectWidenDeclOk fd = true)
    (htest : B.testerOf f = none) (hsig : E.sigOf f = none)
    (hacc : E.accessorOf f = none) (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ih : Expr.MathMeaningAtIn Obs cons ι ts η Q B l q rows Δ C Γ Φ R .other E path ηΓ) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.pipe l (.funName f ts' es xs)) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_pipe B _ _)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hp ha hg hc ho hObs hcvr
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨ol, hol, hout⟩ := Option.bind_eq_some_iff.mp ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
  · rw [hp] at hu
    subst hu
    rw [Check.checkExprAt.eq_def] at hc
    simp at hc
  · rw [hp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    have hhs : hh.Support q.formation.atoms := by
      simp only [Check.Guide.Support] at hg
      exact hg.1
    obtain ⟨gl, rfl, hcl, hfin⟩ := Check.checkExprAt_pipeWiden_math hr hD ha hhs hwd hctx hc hη hΦ
    have hgl : gl.Support q.formation.atoms := by
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      exact hg.2.1
    have hme := ih (Check.child path' 0) gl (hh.ty 0) ε ol (hhs.ty 0) hgl hcl hol
      (hObs.of_sub (reflectCallOut?_obligations_sub hout ol (by simp)))
          (by reflect_cov_child)
    simp only [reflectCallOut?, reflectOuts, htest, hsig, List.map_cons, List.map_nil] at hout
    obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hout
    refine reflectCombine_meaning (Ms := [MathMeaning cons ι ηΓ ((hh.ty 0).subst ts [])]) (.cons hme .nil) ?_ ?_ hcs
    · intro xs v hx hb
      exact ReflectTermEnv.funCall?_callsAll_of_sigOf_none hsig hx hb
    · intro xs v hx hb
      cases hx with
      | cons hx1 hnil =>
      cases hnil
      rename_i x
      obtain ⟨ox, ax⟩ := x
      simp only [ReflectTermEnv.funCall?, ReflectTermEnv.call?, hsig, Option.bind_none,
        ReflectTermEnv.accessor?, hacc] at hb
      split at hb
      · cases ox with
        | none => simp [ReflectValue.observed?] at hb
        | some t1 =>
        simp only [List.mapM_cons, List.mapM_nil, ReflectValue.observed?, Option.pure_def] at hb
        obtain ⟨⟨t, a'⟩, hpo, rfl⟩ := Option.map_eq_some_iff.mp hb
        simp only [reflectWidenTerm?] at hpo
        split at hpo
        · cases hpo
          have hmo : MathMeaning cons ι ηΓ ((hh.ty 0).subst ts []) (t1.interpret ι η) := by simpa using hx1
          refine ⟨by simpa using hfin _ hmo, fun hb' => by dsimp only at hb'; exact absurd hb' (by decide)⟩
        · cases hpo
      · cases hb

end

/-! ## 値の引数の組込みの呼出し

引数が値（`Expr.argValueOf?`）の一つの仮引数の組込みの呼出しは、値だけの直接の呼出しの規則（`E_CallDirectValues`）で
型付けし、値を依存列に束縛せずに当てる（`primRetTyAt … 0 v`）。写しは値の式を項へ写す（`reflectTermOut?`）。結果の型の
意味は、評価した引数の読み（`opRetTy1`）の結果の型の意味を、引数の位置に値の項の解釈を置いた環境で読んだものから得る
（`primRetTyAt_value_meaning`）。写しの値の項の解釈と値の項の解釈の一致は `Expr.reflectValue?_argValue_interpret` による。 -/

/-- 一つずらした項を、自己を置いた環境で読む値は、もとの項をもとの環境で読む値である（`j + 1` の形）。 -/
theorem Term.interpret_succ_withSelf (ι : SymbolModel) (η : ObservationEnvModel) (o : Option Observation) (u : Term) :
    (termBind (fun j => some (.var (j + 1))) u).interpret ι (η.withSelf o) = u.interpret ι η := by
  have h := Term.interpret_shift_withSelf ι η o u
  simpa [shiftIndex] using h

/-- 篩の述語の中で、自己（`.var 0`）を残し、一つ目の仮引数（`.var 1`）に値の項 `u` を（自己の分だけずらして）置き、
外の変数を一つ詰める置換。 -/
def valueSelfEnv (u : Term) : ObservationEnv
  | 0 => some (.var 0)
  | 1 => some (termBind (fun j => some (.var (j + 1))) u)
  | j + 2 => some (.var (j + 1))

theorem Pred.interpret_valueSelfEnv (ι : SymbolModel) (η : ObservationEnvModel) (r : Option Observation) (u : Term)
    (P : Pred) :
    (predBind (valueSelfEnv u) P).interpret ι (η.withSelf r) =
      P.interpret ι ((η.withSelf (u.interpret ι η)).withSelf r) := by
  rw [Pred.interpret_bind (Pred.readVarsIn_all (fun i => by rcases i with _ | _ | i <;> rfl) P)]
  congr 1
  funext i
  rcases i with _ | _ | i
  · simp [ObservationEnv.imageModel, valueSelfEnv, Term.interpret, ObservationEnvModel.withSelf]
  · simp only [ObservationEnv.imageModel, valueSelfEnv, Option.bind_some, Term.interpret_succ_withSelf]
    simp [ObservationEnvModel.withSelf]
  · simp [ObservationEnv.imageModel, valueSelfEnv, Term.interpret, ObservationEnvModel.withSelf]

set_option maxHeartbeats 2000000 in
/-- 一つの仮引数の組込みの結果の型を値 `v`（値の項 `u`）で読んだ型は、署名の結果の型の篩の述語の引数の位置に `u` を置いた
型である（`valueSelfEnv`）。 -/
theorem primRetTyAt_value_eq {q : CheckFormation.Input} {sg : PrimSig} {rs : List RangeExpr} {ts' : List Ty}
    {es : List Eff} {t : BaseTy} {P : Pred}
    (hP : P = .eq (.var 0) (.var 1) ∨ (∃ m, P = .eq (.var 0) (.measure m (.var 1))) ∨
      P = predicateIff (boolCond (.var 0) true) (regexPatternAtom (.var 1)))
    (hlen : sg.params.length = 1) {v : Val} {u : Term} (hv : v.toTerm? = some u) {a' : Ty}
    (ha : primRetTyAt q sg rs ts' es 0 v = some a') :
    (sg.ret = .base t → a' = .base t) ∧
    (sg.ret = .refined (.base t) P → a' = .refined (.base t) (predBind (valueSelfEnv u) P)) := by
  unfold primRetTyAt at ha
  rw [PrimSig.tel] at ha
  rcases hp : sg.params with _ | ⟨p, _ | ⟨p', ps⟩⟩ <;> rw [hp] at hlen <;> simp at hlen
  rw [hp] at ha
  refine ⟨fun hr => ?_, fun hr => ?_⟩ <;> rw [hr] at ha <;>
  rcases hn : sg.names with _ | ⟨n, ns⟩ <;> rw [hn] at ha <;> (try rcases hP with rfl | ⟨m, rfl⟩ | rfl) <;>
    simp [signatureTel, CheckFormation.instTel, CheckFormation.instRangeTel, CheckFormation.bindValueTel, Tel.rawBind,
      Tel.normWith, Tel.shiftV, Ty.rawBind, Ty.normWith, Ty.shiftV, Ty.refineNorm, Ty.packRefinements, Ty.core,
      Ty.refinementPredicates, Pred.conjuncts, Pred.ofConjuncts, predBind, termBind, termBind?, upValues, hv,
      typeEnvAt, SubstEnv.rangesOnly, SubstEnv.up, Tel.argumentsEnv, valEnv, predicateIff, boolCond,
      bindSlots, slotBind, valueSelfEnv,
      regexPatternAtom, regexPatternAtomForm, regexPatternTerm, RegexAtomForm.comparison, RegexAtomForm.constant] at ha ⊢ <;>
    exact ha.symm

set_option maxHeartbeats 2000000 in
/-- 一つの仮引数の組込みの結果の型（評価した引数の読み `opRetTy1`）は、署名の結果の型である。 -/
theorem opRetTy1_shape {q : CheckFormation.Input} {sg : PrimSig} {ts' : List Ty} {t : BaseTy} {P : Pred}
    (hP : P = .eq (.var 0) (.var 1) ∨ (∃ m, P = .eq (.var 0) (.measure m (.var 1))) ∨
      P = predicateIff (boolCond (.var 0) true) (regexPatternAtom (.var 1)))
    (hlen : sg.params.length = 1) {rt : Ty} (hrt : opRetTy1 q sg ts' = some rt) :
    (sg.ret = .base t → rt = .base t) ∧ (sg.ret = .refined (.base t) P → rt = .refined (.base t) P) := by
  unfold opRetTy1 at hrt
  rw [PrimSig.tel] at hrt
  rcases hp : sg.params with _ | ⟨p, _ | ⟨p', ps⟩⟩ <;> rw [hp] at hlen <;> simp at hlen
  rw [hp] at hrt
  refine ⟨fun hr => ?_, fun hr => ?_⟩ <;> rw [hr] at hrt <;>
  rcases hn : sg.names with _ | ⟨n, ns⟩ <;> rw [hn] at hrt <;> (try rcases hP with rfl | ⟨m, rfl⟩ | rfl) <;>
    simp [signatureTel, CheckFormation.instTel, CheckFormation.instRangeTel, CheckFormation.bindValueTel, Tel.rawBind,
      Tel.normWith, Tel.shiftV, Ty.rawBind, Ty.normWith, Ty.shiftV, Ty.refineNorm, Ty.packRefinements, Ty.core,
      Ty.refinementPredicates, Pred.conjuncts, Pred.ofConjuncts, predBind, termBind, termBind?, upValues,
      typeEnvAt, SubstEnv.rangesOnly, SubstEnv.up, Tel.argumentsEnv, valEnv, Val.toTerm?, predicateIff, boolCond,
      bindSlots, slotBind,
      regexPatternAtom, regexPatternAtomForm, regexPatternTerm, RegexAtomForm.comparison, RegexAtomForm.constant] at hrt ⊢ <;>
    exact hrt.symm

/-- 一つの仮引数の組込みの結果の型を値 `v` で読んだ型（`primRetTyAt … 0 v`）の意味は、評価した引数の読み（`opRetTy1`）の
結果の型の意味を、引数の位置に値の項の解釈を置いた環境で読んだものから得る。 -/
theorem primRetTyAt_value_meaning {q : CheckFormation.Input} {sg : PrimSig} {rs : List RangeExpr} {ts' : List Ty}
    {es : List Eff} {t : BaseTy} {P : Pred}
    (hP : P = .eq (.var 0) (.var 1) ∨ (∃ m, P = .eq (.var 0) (.measure m (.var 1))) ∨
      P = predicateIff (boolCond (.var 0) true) (regexPatternAtom (.var 1)))
    (hlen : sg.params.length = 1) (hr : sg.ret = .base t ∨ sg.ret = .refined (.base t) P)
    {v : Val} {u : Term} (hv : v.toTerm? = some u) {a' rt : Ty}
    (ha : primRetTyAt q sg rs ts' es 0 v = some a') (hrt : opRetTy1 q sg ts' = some rt)
    {cons : ConName → Option ConDecl} {ι : SymbolModel} {ηΓ : ObservationEnvModel} {ts : List Ty}
    {r : Option Observation}
    (hm : MathMeaning cons ι (ηΓ.withSelf (u.interpret ι ηΓ)) (rt.subst ts []) r) :
    MathMeaning cons ι ηΓ (a'.subst ts []) r := by
  have hA := primRetTyAt_value_eq (q := q) (rs := rs) (ts' := ts') (es := es) (t := t) hP hlen hv ha
  have hR := opRetTy1_shape (t := t) hP hlen hrt
  rcases hr with hr | hr
  · rw [hA.1 hr]
    rw [hR.1 hr] at hm
    rw [Ty.subst_base] at hm ⊢
    exact MathMeaning.unshift_withSelf _ (by simpa [Ty.shiftV] using hm)
  · rw [hA.2 hr]
    rw [hR.2 hr] at hm
    rw [MathMeaning.subst_refined_iff] at hm ⊢
    obtain ⟨hb, hq⟩ := hm
    refine ⟨?_, ?_⟩
    · rw [Ty.subst_base] at hb ⊢
      exact MathMeaning.unshift_withSelf _ (by simpa [Ty.shiftV] using hb)
    · refine (Pred.interpret_conjuncts _ _).mp ?_
      rw [Pred.interpret_valueSelfEnv]
      exact (Pred.interpret_conjuncts _ _).mpr hq


set_option maxHeartbeats 2000000 in
/-- 値で読んだ結果の型があれば、評価した引数の読みの結果の型もある。 -/
theorem primRetTyAt_value_opRetTy1 {q : CheckFormation.Input} {sg : PrimSig} {rs : List RangeExpr} {ts' : List Ty}
    {es : List Eff} {t : BaseTy} {P : Pred}
    (hP : P = .eq (.var 0) (.var 1) ∨ (∃ m, P = .eq (.var 0) (.measure m (.var 1))) ∨
      P = predicateIff (boolCond (.var 0) true) (regexPatternAtom (.var 1)))
    (hlen : sg.params.length = 1) (hr : sg.ret = .base t ∨ sg.ret = .refined (.base t) P)
    {v : Val} {a' : Ty}
    (ha : primRetTyAt q sg rs ts' es 0 v = some a') : ∃ rt, opRetTy1 q sg ts' = some rt := by
  unfold primRetTyAt at ha
  unfold opRetTy1
  rw [PrimSig.tel] at ha ⊢
  rcases hp : sg.params with _ | ⟨p, _ | ⟨p', ps⟩⟩ <;> rw [hp] at hlen <;> simp at hlen
  rw [hp] at ha
  rcases hn : sg.names with _ | ⟨n, ns⟩ <;> rw [hn] at ha <;>
    rcases hr with hr | hr <;> rw [hr] at ha ⊢ <;> (try rcases hP with rfl | ⟨m, rfl⟩ | rfl) <;>
    simp [signatureTel, CheckFormation.instTel, CheckFormation.instRangeTel, CheckFormation.bindValueTel, Tel.rawBind,
      Tel.normWith, Tel.shiftV, Ty.rawBind, Ty.normWith, Ty.shiftV, Ty.refineNorm, Ty.packRefinements, Ty.core,
      Ty.refinementPredicates, Pred.conjuncts, Pred.ofConjuncts, predBind, termBind, termBind?, upValues,
      typeEnvAt, SubstEnv.rangesOnly, SubstEnv.up, Tel.argumentsEnv, valEnv, Val.toTerm?, predicateIff, boolCond,
      bindSlots, slotBind,
      regexPatternAtom, regexPatternAtomForm, regexPatternTerm, RegexAtomForm.comparison, RegexAtomForm.constant] at ha ⊢

/-- 直接の呼出しの規則（`E_CallDirect`）の検査が通れば、引数は全てが値ではない（全てが値なら `E_CallDirectValues`）。 -/
theorem Check.checkExprAt_callDirect_callValues_none {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx}
    {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {f : Expr}
    {labels : List (Option String)} {positions : List Nat} {args : Exprs} {a : Ty} {ε : Eff} {h : Check.Hints}
    {gs : List Check.Guide}
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.call f labels positions args) a ε (.node .E_CallDirect h gs) =
      true) :
    callValues? f args = none := by
  rw [Check.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · rename_i f' labels' positions' args' ga heq
    simp only [Expr.call.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    split at hc
    · simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
      exact hc.1.1
    · cases hc
  · cases hc

/-- 値だけの直接の呼出しの規則（`E_CallDirectValues`）の検査の成功の形（依存列に当てる値の列を書いた形）。 -/
theorem Check.checkExprAt_callDirectValues_vals {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {f : Expr}
    {labels : List (Option String)} {positions : List Nat} {args : Exprs} {a : Ty} {ε : Eff} {h : Check.Hints}
    {gs : List Check.Guide}
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.call f labels positions args) a ε
      (.node .E_CallDirectValues h gs) = true) :
    gs = [] ∧ ∃ t ds vs, Check.head q rows C Γ path f h 0 = some (t, ds) ∧ callValues? f args = some vs ∧
      Check.valsTel q C Γ 0 Γ Φ path
        (DictEv.toValList ds ++ recordFields positions.length positions vs (.const .unit)) t (h.ty 0) (h.eff 0) h 0 =
        true ∧
      Check.subtype q Γ Φ h 0 (h.ty 0) a = true := by
  rw [Check.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · rename_i f' labels' positions' args' heq
    simp only [Expr.call.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    split at hc
    · rename_i t ds vs hh hv
      simp only [Bool.and_eq_true, Check.allChecks] at hc
      exact ⟨rfl, t, ds, vs, hh, hv, hc.2.2.1, hc.2.2.2.1⟩
    · cases hc
  · cases hc

/-- 構成子の写しの値の型は、整数の sort でない。 -/
theorem ReflectTermEnv.con?_snd_ne_integer {E : ReflectTermEnv} {c : ConName} {ts : List Ty} {xs : List ReflectValue}
    {x : ReflectValue} (h : E.con? c ts xs = some x) : x.2 ≠ ErasedTy.sort .integer := by
  unfold ReflectTermEnv.con? at h
  obtain ⟨⟨d, n, fields⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
  simp only at h
  split at h
  · obtain ⟨want, -, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h; simp
    · cases h
  · cases h

/-- 定数の葉の写しの値の型が整数の sort なら、写しの値の項は整数の文字の項である。 -/
theorem Expr.reflectValue?_leaf_integer {E : ReflectTermEnv} {e : Expr} (he : e.reflectLeaf = true)
    {x : ReflectValue} (hx : e.reflectValue? E = some x) (hi : x.2 = ErasedTy.sort .integer) :
    ∃ n, x.1 = some (.integer n) := by
  cases e <;> (try (simp [Expr.reflectLeaf] at he; done)) <;> simp only [Expr.reflectValue?] at hx
  case literal l =>
    split at hx
    · cases hx; exact ⟨_, rfl⟩
    · obtain ⟨⟨u, a⟩, hc, rfl⟩ := Option.map_eq_some_iff.mp hx
      obtain ⟨t', ht', hc⟩ := Option.bind_eq_some_iff.mp hc
      have hc' : t'.reflectConstSort?.map (fun s => (t', ErasedTy.sort s)) = some (u, a) := hc
      obtain ⟨s, hs, he⟩ := Option.map_eq_some_iff.mp hc'
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      simp only [ErasedTy.sort.injEq] at hi
      subst hi
      cases t' <;> simp [Term.reflectConstSort?] at hs
      exact ⟨_, rfl⟩
  case unit => cases hx; cases hi
  all_goals first
    | (obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hx
       exact ⟨_, rfl⟩)
    | (obtain ⟨⟨u, a⟩, hc, rfl⟩ := Option.map_eq_some_iff.mp hx
       obtain ⟨t', ht', hc⟩ := Option.bind_eq_some_iff.mp hc
       have hc' : t'.reflectConstSort?.map (fun s => (t', ErasedTy.sort s)) = some (u, a) := hc
       obtain ⟨s, hs, he⟩ := Option.map_eq_some_iff.mp hc'
       simp only [Prod.mk.injEq] at he
       obtain ⟨rfl, rfl⟩ := he
       simp only [ErasedTy.sort.injEq] at hi
       subst hi
       cases t' <;> simp [Term.reflectConstSort?] at hs
       exact ⟨_, rfl⟩)

/-- 欄の位置の値の式の写しの値の型が整数の sort なら、写しの値の項の解釈は整数の観測である（`reflectValue?_fieldValue_boolean`
の整数の版）。 -/
theorem Expr.reflectValue?_fieldValue_integer {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {η ηΓ : ObservationEnvModel} {Γ : Ctx} {E : ReflectTermEnv}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hL : E.MathLocals ι η ηΓ Γ) :
    (e : Expr) → {v : Val} → {x : ReflectValue} → e.fieldValueOf? = some v → e.reflectValue? E = some x →
      v.LocalsIn Γ → x.2 = ErasedTy.sort .integer → ∀ t, x.1 = some t → ∃ n, t.interpret ι η = some (.integer n)
  | e, v, x, hv, hx, hl, hb, t, ht => by
    cases e
    case paren e =>
      simp only [Expr.fieldValueOf?] at hv
      simp only [Expr.reflectValue?] at hx
      exact Expr.reflectValue?_fieldValue_integer hη hL e hv hx hl hb t ht
    case «local» i =>
      simp only [Expr.fieldValueOf?, Option.some.injEq] at hv
      subst hv
      obtain ⟨a, ha⟩ := hl
      obtain ⟨x', hx', hslot, hval⟩ := hL i a ha
      simp only [Expr.reflectValue?, hx', Option.bind_some] at hx
      split at hx
      · cases hx
        have hb' : x'.2.erase = ErasedTy.sort .integer := by simpa using hb
        have hs : a.sort? = some .integer := by
          rw [← Ty.reflectSlot_fixed_iff, ← hslot, ← ErasedTy.reflectSlot_erase, hb']
          rfl
        obtain ⟨ob, hob, hobs⟩ := (hη.2 i a ha).subst_observed hs
        rw [hval] at hob
        simp only at ht
        rw [ht, Option.bind_some] at hob
        cases ob <;> simp [Observation.sort] at hobs
        exact ⟨_, hob⟩
      · cases hx
    case nullCon c ts =>
      simp only [Expr.reflectValue?] at hx
      exact absurd hb (ReflectTermEnv.con?_snd_ne_integer hx)
    case conCall c ts args =>
      simp only [Expr.reflectValue?] at hx
      obtain ⟨xs, -, hx⟩ := Option.bind_eq_some_iff.mp hx
      exact absurd hb (ReflectTermEnv.con?_snd_ne_integer hx)
    case record c ts positions args =>
      simp only [Expr.reflectValue?] at hx
      obtain ⟨xs, -, hx⟩ := Option.bind_eq_some_iff.mp hx
      obtain ⟨⟨d, n, fields⟩, -, hx⟩ := Option.bind_eq_some_iff.mp hx
      obtain ⟨ordered, -, hx⟩ := Option.bind_eq_some_iff.mp hx
      exact absurd hb (ReflectTermEnv.con?_snd_ne_integer hx)
    case list a es =>
      simp only [Expr.reflectValue?] at hx
      obtain ⟨xs, -, hx⟩ := Option.bind_eq_some_iff.mp hx
      split at hx
      · cases hx; cases hb
      · cases hx
    all_goals first
      | (simp [Expr.fieldValueOf?] at hv; done)
      | (obtain ⟨n, hn⟩ := Expr.reflectValue?_leaf_integer (by rfl) hx hb
         rw [hn] at ht
         cases ht
         exact ⟨n, rfl⟩)

/-- `mapM` が通れば、列の各要素で関数が値を返す。 -/
theorem List.mapM_some_mem' {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {ys : List β}, l.mapM f = some ys → ∀ a ∈ l, ∃ y, f a = some y
  | [], _, _, a, ha => by cases ha
  | a0 :: l, ys, h, a, ha => by
    cases hx : f a0 <;> cases hxs : List.mapM f l <;> simp [hx, hxs] at h
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_, hx⟩
    · exact List.mapM_some_mem' hxs a ha

/-- 一つの引数の節点の写しが通り、作る関数が整数の sort の項を持つ引数だけを受けるなら、引数の写しの値は項を持ち、その型は
整数の sort である（真偽値の引数は真偽値の型の場合に分かれるので、作る関数に断られる）。 -/
theorem reflectCombine_one_integer {bd : List ReflectValue → Option ReflectValue} {x : ReflectValue}
    {cs : List ReflectSlotCase}
    (hbd : ∀ y z, bd [y] = some z → y.2 = .sort .integer ∧ ∃ t, y.1 = some t)
    (h : reflectCombine [reflectTermCases .truth x] bd = some cs) :
    x.2 = .sort .integer ∧ ∃ t, x.1 = some t := by
  have hmem : ∀ c ∈ reflectTermCases .truth x, ∃ y, bd [c.2] = some y := by
    intro c hc
    unfold reflectCombine reflectCombineProd at h
    obtain ⟨ys, hys, -⟩ := Option.map_eq_some_iff.mp h
    have hin : (reflectAnd c.1 .truth, [c.2]) ∈ reflectProduct [reflectTermCases .truth x] := by
      simp only [reflectProduct, List.mem_flatMap, List.map_cons, List.map_nil, List.mem_singleton]
      exact ⟨c, hc, rfl⟩
    obtain ⟨y, hy⟩ := List.mapM_some_mem' hys _ hin
    obtain ⟨y', hy', -⟩ := Option.map_eq_some_iff.mp hy
    exact ⟨y', hy'⟩
  obtain ⟨t?, a⟩ := x
  cases t? with
  | none =>
    obtain ⟨y, hy⟩ := hmem (.truth, none, a) (by simp [reflectTermCases])
    exact absurd (hbd _ _ hy).2 (by simp)
  | some t =>
    by_cases hb : (a == .sort .boolean) = true
    · have hex : ∃ c ∈ reflectTermCases .truth (some t, a), c.2.2 = .sort .boolean := by
        simp only [reflectTermCases, hb, ↓reduceIte]
        cases reflectBoolAtom t <;> simp [reflectPredCases, reflectLive, reflectAnd, reflectNot]
      obtain ⟨c, hc, hct⟩ := hex
      obtain ⟨y, hy⟩ := hmem c hc
      have := (hbd _ _ hy).1
      rw [hct] at this
      cases this
    · obtain ⟨y, hy⟩ := hmem (.truth, some t, a) (by simp [reflectTermCases, hb])
      exact ⟨(hbd _ _ hy).1, t, rfl⟩

/-- 幅を広げる変換の組込みの一つの引数の写しの呼出しは、整数の sort の項を持つ引数だけを受ける（`reflectWidenTerm?`）。 -/
theorem ReflectTermEnv.primCall?_widen_arg {E : ReflectTermEnv} {b : PrimName} {ts : List Ty} {srcs : List Expr}
    (hw : reflectWideningPrims.contains b = true) :
    ∀ (y z : ReflectValue), E.primCall? b ts [0] srcs [y] = some z → y.2 = .sort .integer ∧ ∃ t, y.1 = some t := by
  intro y z hz
  obtain ⟨o, a⟩ := y
  cases o with
  | none => simp [ReflectTermEnv.primCall?, ReflectValue.observed?] at hz
  | some t1 =>
    simp only [ReflectTermEnv.primCall?, List.mapM_cons, List.mapM_nil, ReflectValue.observed?,
      Option.pure_def, Option.bind_eq_bind, Option.bind_some] at hz
    obtain ⟨⟨t, a'⟩, hpo, -⟩ := Option.map_eq_some_iff.mp hz
    unfold ReflectTermEnv.primCallObserved? at hpo
    split at hpo
    · cases hpo
    try simp only [hw, ↓reduceIte] at hpo
    split at hpo
    · simp only [reflectWidenTerm?] at hpo
      split at hpo
      · rename_i hint
        have hint' : (a == ErasedTy.sort .integer) = true := hint
        exact ⟨by simpa using hint', t1, rfl⟩
      · cases hpo
    · cases hpo

/-- 欄の参照でも `@reflect` の関数でもない関数の名前の一つの引数の写しの呼出しは、幅を広げる変換として整数の sort の項を
持つ引数だけを受ける（`reflectWidenTerm?`）。 -/
theorem ReflectTermEnv.funCall?_widen_arg {E : ReflectTermEnv} {f : FunName} {ts : List Ty}
    (hsig : E.sigOf f = none) (hacc : E.accessorOf f = none) :
    ∀ (y z : ReflectValue), E.funCall? f ts [0] [y] = some z → y.2 = .sort .integer ∧ ∃ t, y.1 = some t := by
  intro y z hb
  obtain ⟨ox, ax⟩ := y
  simp only [ReflectTermEnv.funCall?, ReflectTermEnv.call?, hsig, Option.bind_none,
    ReflectTermEnv.accessor?, hacc] at hb
  split at hb
  · cases ox with
    | none => simp [ReflectValue.observed?] at hb
    | some t1 =>
    simp only [List.mapM_cons, List.mapM_nil, ReflectValue.observed?, Option.pure_def] at hb
    obtain ⟨⟨t, a'⟩, hpo, -⟩ := Option.map_eq_some_iff.mp hb
    simp only [reflectWidenTerm?] at hpo
    split at hpo
    · rename_i hint
      have hint' : (ax == ErasedTy.sort .integer) = true := hint
      exact ⟨by simpa using hint', t1, rfl⟩
    · cases hpo
  · cases hb

/-- 幅を広げる変換の一つの引数の組込みの呼出しの写しが通れば、引数の写しの値は項を持ち、その型は整数の sort である。 -/
theorem reflectCombine_widen_integer {E : ReflectTermEnv} {b : PrimName} {ts : List Ty} {srcs : List Expr}
    {x : ReflectValue} {cs : List ReflectSlotCase} (hw : reflectWideningPrims.contains b = true)
    (h : reflectCombine [reflectTermCases .truth x] (E.primCall? b ts [0] srcs) = some cs) :
    x.2 = .sort .integer ∧ ∃ t, x.1 = some t :=
  reflectCombine_one_integer (ReflectTermEnv.primCall?_widen_arg hw) h

section
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}

/-- 一つの値の引数の組込みの呼出し（幅を広げる変換・measure・正規表現の所属）: 局所の列の対応の下で、呼出しの式の言明が
成り立つ。型付けは値だけの直接の呼出しの規則（`E_CallDirectValues`）で、直接の呼出しの規則は全てが値の引数では通らない。
写しの値は、引数の値の項に組込みの値の項を当てた項であり、その解釈は、値の項の解釈を引数の位置に置いて読んだ署名の結果の
型の意味を満たす。幅を広げる変換の引数の値の項の解釈が整数であることは、写しが引数の型を整数と照らすこと
（`reflectCombine_widen_integer`）と、写しの値の型が整数なら解釈が整数であること（`Expr.reflectValue?_fieldValue_integer`）
から得る。 -/
theorem Expr.MathMeaningAtIn.callPrim1Value {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {b : PrimName} {ts' : List Ty} {es : List Eff} {xs : List RangeIx}
    {labels : List (Option String)} {e : Expr} {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hpa : ReflectPrimRetAgree q.B)
    {s : «Sort»} (hslot : reflectPrimResultSlot b = some (.fixed s))
    (hlen : (reflectPrimParamSorts b).length = 1)
    {v : Val} (hev : e.argValueOf? = some v) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hL : E.MathLocals ι η ηΓ Γ) (hQ : E.LocalsCallsAll ι η Q path) (hp : ∀ x ∈ path, x.interpret ι η = true) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.call (.primName b ts' es xs) labels [0] (.cons e .nil)) q rows Δ C Γ Φ R p E
      path ηΓ := by
  have hm := reflectPrimParamSorts_one_ne_matches hlen
  have hci := reflectPrimParamSorts_one_ne_charactersIn hlen
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_call B _ labels _ _)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨os, hos, hout⟩ := Option.bind_eq_some_iff.mp ho
  have hpl : reflectArgPlans (.primName b ts' es xs) [0] (Exprs.cons e .nil).reflectList = [.translate] := by
    have hm' : (b == "String.matches") = false := by simpa using hm
    simp [reflectArgPlans, hm', Exprs.reflectList]
  rw [hpl] at hos
  have hcv : callValues? (.primName b ts' es xs) (.cons e .nil) = some [v] := by
    simp [callValues?, directCallee, Exprs.values?, Exprs.argPlan, hev, planValues?]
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
        have hvals : DictEv.toValList [] ++ recordFields [0].length [0] [v] (.const .unit) = [v] := by
          simp [DictEv.toValList, recordFields, fieldAt]
        rw [hvals] at hvt
        unfold Check.valsTel at hvt
        obtain ⟨n, a0, rest, bb, g', c, a', e', path'', hT, -, harg, -, hbind, heq⟩ :=
          CheckArguments.valsTel_one_args hvt
        have hat : primRetTyAt q.formation sg rs ts' es 0 v = some a' := by
          simp only [primRetTyAt, Tel.shiftV_zero, hT, hbind]
        obtain ⟨hl1, t0, P, hP, hret⟩ := hpa.one_shape hslot hlen hm sg hsg
        have hfv := Expr.fieldValueOf_eq_of_argValueOf e hev
        obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (Expr.fieldValueOf_toTerm_isSome e hfv)
        obtain ⟨rt, hrt⟩ := primRetTyAt_value_opRetTy1 hP hl1 hret hat
        have hlv : v.LocalsIn Γ := CheckArguments.arg_localsIn0 g' _ v bb harg
        have hsa' : a'.Support (· ∈ q.formation.atoms) := by
          rcases hret with h0 | h0
          · rw [(primRetTyAt_value_eq hP hl1 hu hat).1 h0]
            trivial
          · rw [(primRetTyAt_value_eq hP hl1 hu hat).2 h0]
            simp [Ty.Support]
        have hfin : ∀ r, MathMeaning cons ι (ηΓ.withSelf (u.interpret ι ηΓ)) (rt.subst ts []) r →
            MathMeaning cons ι ηΓ (a.subst ts []) r := by
          intro r hmr
          have hm1 := primRetTyAt_value_meaning hP hl1 hret hu hat hrt hmr
          have hty' : a' = hh.ty 0 := (CheckCompare.rawTyEq_spec hsa' (hhs.ty 0)).mp heq
          subst hty'
          simp only [Check.subtype, hr] at hsub
          exact LeCertificate.checkAs_math_transfer_subst hD (hhs.ty 0) ha (hhs.le 0) hsub hη hΦ _ hm1
        have hch : (reflectChild [Check.Guide.node .Types_nil {} []] 0).reflectChildren [.Types_nil, .Each_nil] 0 =
            some [] := by rfl
        unfold Exprs.reflectCasesList? at hos
        simp only [hev, Option.isSome_some, Bool.and_self, ↓reduceIte, ReflectArgPlan.headOf] at hos
        obtain ⟨o1, ho1, hos⟩ := Option.bind_eq_some_iff.mp hos
        obtain ⟨os', hos', rfl⟩ := Option.map_eq_some_iff.mp hos
        have hnil : os' = [] := by
          unfold Exprs.reflectCasesList? at hos'
          obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hos'
          rfl
        subst hnil
        unfold reflectTermOut? at ho1
        obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp ho1
        have hxi : x.1.bind (Term.interpret ι η) = u.interpret ι ηΓ := by
          rw [Expr.reflectValue?_argValue_interpret hL hev hx hlv, hu, Option.bind_some]
        have hme : ReflectCasesMeaning ι η Q (· = u.interpret ι ηΓ) (reflectTermCases .truth x) := by
          refine ⟨reflectTermCases_callsAll (by simp [Pred.CallsAll, Pred.atomCallsAll])
            (fun _ t ht => Expr.reflectValue?_callsAll_of_fieldValue (hQ hp) e
              (Expr.fieldValueOf_isSome_of_argValueOf e (by simp [hev])) x hx t ht), ?_⟩
          have hmt := reflectTermCases_meaning (ι := ι) (η := η) (M := (· = u.interpret ι ηΓ)) (g := .truth) (x := x)
            (fun _ => ⟨hxi, fun hb t ht =>
              Expr.reflectValue?_fieldValue_boolean hη hL e hfv hx hlv (by simpa using hb) t ht⟩)
          exact ⟨hmt.1 rfl, hmt.2⟩
        have hci' : (b == "String.charactersIn") = false := by simpa using hci
        simp only [reflectCallOut?, reflectOuts, hci', Bool.false_eq_true, ↓reduceIte, List.map_cons,
          List.map_nil] at hout
        obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hout
        have hwi : reflectWideningPrims.contains b = true → ∃ n, u.interpret ι ηΓ = some (.integer n) := by
          intro hw
          obtain ⟨hxt, t0, ht0⟩ := reflectCombine_widen_integer hw hcs
          obtain ⟨n, hn⟩ := Expr.reflectValue?_fieldValue_integer hη hL e hfv hx hlv hxt t0 ht0
          refine ⟨n, ?_⟩
          rw [← hxi, ht0, Option.bind_some, hn]
        refine reflectCombine_meaning (Ms := [(· = u.interpret ι ηΓ)]) (.cons hme .nil) ?_ ?_ hcs
        · intro xs w hx hb
          exact ReflectTermEnv.primCall?_callsAll hx hb
        · intro xs w hx hb
          cases hx with
          | cons hx1 hnil =>
          cases hnil
          rename_i x'
          obtain ⟨ox, ax⟩ := x'
          cases ox with
          | none => simp [ReflectTermEnv.primCall?, ReflectValue.observed?] at hb
          | some t1 =>
          simp only [ReflectTermEnv.primCall?, List.mapM_cons, List.mapM_nil, ReflectValue.observed?,
            Option.pure_def] at hb
          obtain ⟨⟨t, a''⟩, hpo, rfl⟩ := Option.map_eq_some_iff.mp hb
          obtain ⟨vt, hvt, hint', hbool⟩ := ReflectTermEnv.primCallObserved?_one hm hpo
          have hmo : t1.interpret ι η = u.interpret ι ηΓ := by simpa using hx1
          have hpm' := ReflectPrimRetInputsAgree.math (q := q) hpa b _ sg ts' hslot hsg vt hvt
          simp only [hm, ↓reduceIte] at hpm'
          obtain ⟨-, hmm⟩ := hpm' rt hrt
          have hwi' : reflectWideningPrims.contains b = true → ∃ n, t1.interpret ι η = some (.integer n) :=
            fun hw => hmo ▸ hwi hw
          have hv := hmm cons ι ηΓ ts (t1.interpret ι η) hwi'
          refine ⟨?_, fun hb' u' hu' => ?_⟩
          · simp only [Option.bind_some]
            rw [hint' ι η ηΓ]
            rw [hmo] at hv ⊢
            exact hfin _ hv
          · cases hu'
            exact hbool hb' ι η
      · rw [Check.checkExprAt_call_external (.inr rfl) (.inr ⟨_, _, _, _, rfl⟩)] at hc
        cases hc
  · simp only [Expr.primName.injEq] at hf
    exact absurd hf.1 hci
  · simp only [Expr.primName.injEq] at hf
    exact absurd hf.1 hci


set_option maxHeartbeats 2000000 in
/-- 幅を広げる変換の宣言の結果の型を値の引数 `w`（項 `u`）で読んだ型は、篩の無い整数の型か、自己が `u` に等しい篩の型である。
`u` の解釈が整数の観測なら、その観測はこの型の意味を満たす。 -/
theorem funRetTyAt_widen_value_meaning {cons : ConName → Option ConDecl} {ι : SymbolModel} {q : CheckFormation.Input}
    {d : FunDecl} {rs : List RangeExpr} {ts : List Ty} {es : List Eff} {w : Val} {u : Term} {r : Ty}
    (A : Atom → Prop) (hd : reflectWidenDeclOk d = true) (hu : w.toTerm? = some u)
    (h : funRetTyAt q d rs ts es 0 w = some r) (η : ObservationEnvModel) (us : List Ty) (n : Int)
    (hn : u.interpret ι η = some (.integer n)) :
    r.Support A ∧ MathMeaning cons ι η (r.subst us []) (u.interpret ι η) := by
  obtain ⟨p0, hcp, -, t, hts, hret⟩ := reflectWidenDeclOk_spec hd
  have hr : r = .base t ∨ r = .refined (.base t) (.eq (.var 0) (termBind (fun j => some (.var (j + 1))) u)) := by
    unfold funRetTyAt at h
    rw [FunDecl.tel, hcp] at h
    rcases hcn : d.coreNames with _ | ⟨n0, ns⟩ <;> rw [hcn] at h <;>
      rcases hret with hret | hret <;> rw [hret] at h <;> cases rs <;>
      simp [signatureTel, CheckFormation.instTel, CheckArguments.functionRangeTel, CheckFormation.instRangeTel,
        CheckFormation.bindValueTel, Tel.rawBind, Tel.normWith, Tel.shiftV, Ty.rawBind, Ty.normWith, Ty.shiftV,
        Ty.refineNorm, Ty.packRefinements, Ty.core, Ty.refinementPredicates, Pred.conjuncts, Pred.ofConjuncts,
        predBind, upValues, Tel.argumentsEnv, valEnv, typeEnvAt, SubstEnv.rangesOnly, SubstEnv.up, hu] at h <;>
      first | exact .inl h.symm | exact .inr h.symm
  refine ⟨by rcases hr with rfl | rfl <;> simp [Ty.Support], ?_⟩
  rcases hr with rfl | rfl
  · rw [hn]
    exact MathMeaning.base_integer hts us n
  · refine MathMeaning.subst_refined_iff.mpr ⟨by rw [hn]; exact MathMeaning.base_integer hts us n, ?_⟩
    simp [Pred.conjuncts, Pred.interpret, Pred.atomValue, integerAs, observeAs, Term.interpret,
      ObservationEnvModel.withSelf, Observation.sort, Term.interpret_succ_withSelf, hn]

/-- 一つの値の引数の幅を広げる変換の関数の呼出し（`UnsignedInteger8.toInteger(x)` の `x` が局所の変数や定数の形）: 局所の
列の対応の下で、呼出しの式の言明が成り立つ。型付けは値だけの直接の呼出しの規則（`E_CallDirectValues`）で、結果の型は呼ぶ
関数の宣言の結果の型を値で読んだ型（`funRetTyAt_widen_value_meaning`）。写しの値は引数の値の項そのものであり、写しが引数の型を整数と照らすので
（`ReflectTermEnv.funCall?_widen_arg`）、その解釈は整数の観測で、宣言の結果の型の意味を満たす。 -/
theorem Expr.MathMeaningAtIn.callWiden1Value {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {f : FunName} {ts' : List Ty} {es : List Eff} {xs : List RangeIx}
    {labels : List (Option String)} {e : Expr} {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (hwd : ∀ fd, q.D.funs f = some fd → reflectWidenDeclOk fd = true)
    (htest : B.testerOf f = none) (hsig : E.sigOf f = none) (hacc : E.accessorOf f = none)
    {v : Val} (hev : e.argValueOf? = some v) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hL : E.MathLocals ι η ηΓ Γ) (hQ : E.LocalsCallsAll ι η Q path) (hp : ∀ x ∈ path, x.interpret ι η = true) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.call (.funName f ts' es xs) labels [0] (.cons e .nil)) q rows Δ C Γ Φ R p E
      path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_call B _ labels _ _)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨os, hos, hout⟩ := Option.bind_eq_some_iff.mp ho
  have hpl : reflectArgPlans (.funName f ts' es xs) [0] (Exprs.cons e .nil).reflectList = [.translate] := by
    simp [reflectArgPlans, Exprs.reflectList]
  rw [hpl] at hos
  have hcv : callValues? (.funName f ts' es xs) (.cons e .nil) = some [v] := by
    simp [callValues?, directCallee, Exprs.values?, Exprs.argPlan, hev, planValues?]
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
      · rw [Check.checkExprAt_call_external (.inl rfl) (.inl ⟨_, _, _, _, rfl⟩)] at hc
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
        obtain ⟨rfl, rs, fd, hfd, rfl⟩ := CheckArguments.head_funName_tel_nil hhd
        have hok := hwd fd hfd
        have hvals : DictEv.toValList [] ++ recordFields [0].length [0] [v] (.const .unit) = [v] := by
          simp [DictEv.toValList, recordFields, fieldAt]
        rw [hvals] at hvt
        unfold Check.valsTel at hvt
        obtain ⟨n, a0, rest, bb, g', c, a', e', path'', hT, -, harg, -, hbind, heq⟩ :=
          CheckArguments.valsTel_one_args hvt
        have hat : funRetTyAt q.formation fd rs ts' es 0 v = some a' := by
          simp only [funRetTyAt, Tel.shiftV_zero, hT, hbind]
        have hfv := Expr.fieldValueOf_eq_of_argValueOf e hev
        obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (Expr.fieldValueOf_toTerm_isSome e hfv)
        have hlv : v.LocalsIn Γ := CheckArguments.arg_localsIn0 g' _ v bb harg
        have hfin : (∃ n, u.interpret ι ηΓ = some (.integer n)) →
            MathMeaning cons ι ηΓ (a.subst ts []) (u.interpret ι ηΓ) := by
          rintro ⟨n, hn⟩
          obtain ⟨hsa, hval⟩ := funRetTyAt_widen_value_meaning (cons := cons) (ι := ι) (· ∈ q.formation.atoms) hok hu
            hat ηΓ ts n hn
          have hty' : a' = hh.ty 0 := (CheckCompare.rawTyEq_spec hsa (hhs.ty 0)).mp heq
          subst hty'
          simp only [Check.subtype, hr] at hsub
          exact LeCertificate.checkAs_math_transfer_subst hD (hhs.ty 0) ha (hhs.le 0) hsub hη hΦ _ hval
        unfold Exprs.reflectCasesList? at hos
        simp only [hev, Option.isSome_some, Bool.and_self, ↓reduceIte, ReflectArgPlan.headOf] at hos
        obtain ⟨o1, ho1, hos⟩ := Option.bind_eq_some_iff.mp hos
        obtain ⟨os', hos', rfl⟩ := Option.map_eq_some_iff.mp hos
        have hnil : os' = [] := by
          unfold Exprs.reflectCasesList? at hos'
          obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hos'
          rfl
        subst hnil
        unfold reflectTermOut? at ho1
        obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp ho1
        have hxi : x.1.bind (Term.interpret ι η) = u.interpret ι ηΓ := by
          rw [Expr.reflectValue?_argValue_interpret hL hev hx hlv, hu, Option.bind_some]
        have hme : ReflectCasesMeaning ι η Q (· = u.interpret ι ηΓ) (reflectTermCases .truth x) := by
          refine ⟨reflectTermCases_callsAll (by simp [Pred.CallsAll, Pred.atomCallsAll])
            (fun _ t ht => Expr.reflectValue?_callsAll_of_fieldValue (hQ hp) e
              (Expr.fieldValueOf_isSome_of_argValueOf e (by simp [hev])) x hx t ht), ?_⟩
          have hmt := reflectTermCases_meaning (ι := ι) (η := η) (M := (· = u.interpret ι ηΓ)) (g := .truth) (x := x)
            (fun _ => ⟨hxi, fun hb t ht =>
              Expr.reflectValue?_fieldValue_boolean hη hL e hfv hx hlv (by simpa using hb) t ht⟩)
          exact ⟨hmt.1 rfl, hmt.2⟩
        simp only [reflectCallOut?, reflectOuts, htest, hsig, List.map_cons, List.map_nil] at hout
        obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hout
        have hwi : ∃ n, u.interpret ι ηΓ = some (.integer n) := by
          obtain ⟨hxt, t0, ht0⟩ := reflectCombine_one_integer (ReflectTermEnv.funCall?_widen_arg hsig hacc) hcs
          obtain ⟨n, hn⟩ := Expr.reflectValue?_fieldValue_integer hη hL e hfv hx hlv hxt t0 ht0
          refine ⟨n, ?_⟩
          rw [← hxi, ht0, Option.bind_some, hn]
        refine reflectCombine_meaning (Ms := [(· = u.interpret ι ηΓ)]) (.cons hme .nil) ?_ ?_ hcs
        · intro xs w hx hb
          exact ReflectTermEnv.funCall?_callsAll_of_sigOf_none hsig hx hb
        · intro xs w hx hb
          cases hx with
          | cons hx1 hnil =>
          cases hnil
          rename_i x'
          obtain ⟨ox, ax⟩ := x'
          simp only [ReflectTermEnv.funCall?, ReflectTermEnv.call?, hsig, Option.bind_none,
            ReflectTermEnv.accessor?, hacc] at hb
          split at hb
          · cases ox with
            | none => simp [ReflectValue.observed?] at hb
            | some t1 =>
            simp only [List.mapM_cons, List.mapM_nil, ReflectValue.observed?, Option.pure_def] at hb
            obtain ⟨⟨t, a''⟩, hpo, rfl⟩ := Option.map_eq_some_iff.mp hb
            simp only [reflectWidenTerm?] at hpo
            split at hpo
            · cases hpo
              have hmo : t1.interpret ι η = u.interpret ι ηΓ := by simpa using hx1
              refine ⟨?_, fun hb' => by dsimp only at hb'; exact absurd hb' (by decide)⟩
              simp only [Option.bind_some]
              rw [hmo]
              exact hfin hwi
            · cases hpo
          · cases hb
      · rw [Check.checkExprAt_call_external (.inr rfl) (.inl ⟨_, _, _, _, rfl⟩)] at hc
        cases hc
  · cases hf
  · cases hf

end

section
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}

/-- 右辺が引数の無い一つの仮引数の組込みの呼出しのパイプ（`l |> b()`。`E_PipeCallDirect`）: 左辺の式の言明から、パイプの
式の言明を得る（`Expr.MathMeaningAtIn.pipePrim` の呼出しの形の版）。 -/
theorem Expr.MathMeaningAtIn.pipeCallPrim {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {b : PrimName} {ts' : List Ty} {es : List Eff} {xs : List RangeIx}
    {l : Expr} {labels : List (Option String)} {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hpa : ReflectPrimRetAgree q.B)
    {s : «Sort»} (hslot : reflectPrimResultSlot b = some (.fixed s))
    (hlen : (reflectPrimParamSorts b).length = 1)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ih : Expr.MathMeaningAtIn Obs cons ι ts η Q B l q rows Δ C Γ Φ R .other E path ηΓ) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.pipe l (.call (.primName b ts' es xs) labels [] .nil)) q rows Δ C Γ Φ R p E
      path ηΓ := by
  have hm := reflectPrimParamSorts_one_ne_matches hlen
  have hci := reflectPrimParamSorts_one_ne_charactersIn hlen
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_pipe B _ _)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hp ha hg hc ho hObs hcvr
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨ol, hol, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨os, hos, hout⟩ := Option.bind_eq_some_iff.mp ho
  have hnil : os = [] := by
    unfold Exprs.reflectCasesList? at hos
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hos
    rfl
  subst hnil
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
  · rw [hp] at hu
    subst hu
    rw [Check.checkExprAt.eq_def] at hc
    simp at hc
  · rw [hp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    have hhs : hh.Support q.formation.atoms := by
      simp only [Check.Guide.Support] at hg
      exact hg.1
    obtain ⟨gl, ga, t, ds, rfl, hhd, hcl, hv, hsub⟩ := Check.checkExprAt_pipeCallDirectNil_vals hc
    obtain ⟨sg, hsg, rt, hrt, hfin, hint⟩ :=
      Check.pipePrimVals_math hr hD ha hhs (hpa.one_shape hslot hlen hm) hctx hhd hv hsub hη hΦ
    have hgl : gl.Support q.formation.atoms := by
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      exact hg.2.1
    have hme := ih (Check.child path' 0) gl (hh.ty 0) ε ol (hhs.ty 0) hgl hcl hol
      (hObs.of_sub (reflectCallOut?_obligations_sub hout ol (by simp)))
          (by reflect_cov_child)
    have hci' : (b == "String.charactersIn") = false := by simpa using hci
    simp only [reflectCallOut?, reflectOuts, hci', Bool.false_eq_true, ↓reduceIte, List.map_cons,
      List.map_nil] at hout
    obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hout
    refine reflectCombine_meaning (Ms := [MathMeaning cons ι ηΓ ((hh.ty 0).subst ts [])]) (.cons hme .nil) ?_ ?_ hcs
    · intro xs v hx hb
      exact ReflectTermEnv.primCall?_callsAll hx hb
    · intro xs v hx hb
      cases hx with
      | cons hx1 hnil =>
      cases hnil
      rename_i x
      obtain ⟨ox, ax⟩ := x
      cases ox with
      | none => simp [ReflectTermEnv.primCall?, ReflectValue.observed?] at hb
      | some t1 =>
      simp only [ReflectTermEnv.primCall?, List.mapM_cons, List.mapM_nil, ReflectValue.observed?,
        Option.pure_def] at hb
      obtain ⟨⟨t, a'⟩, hpo, rfl⟩ := Option.map_eq_some_iff.mp hb
      obtain ⟨vt, hvt, hint', hbool⟩ := ReflectTermEnv.primCallObserved?_one hm hpo
      have hmo : MathMeaning cons ι ηΓ ((hh.ty 0).subst ts []) (t1.interpret ι η) := by simpa using hx1
      have hpm' := ReflectPrimRetInputsAgree.math (q := q) hpa b _ sg ts' hslot hsg vt hvt
      simp only [hm, ↓reduceIte] at hpm'
      obtain ⟨hsa, hmm⟩ := hpm' rt hrt
      have hwi : reflectWideningPrims.contains b = true → ∃ n, t1.interpret ι η = some (.integer n) :=
        fun hw => hint (hpa.widen_params hslot hw hsg) _ hmo
      have hv := hmm cons ι ηΓ ts (t1.interpret ι η) hwi
      refine ⟨?_, fun hb' u hu => ?_⟩
      · simp only [Option.bind_some]
        rw [hint' ι η ηΓ]
        exact hfin hsa _ _ hmo hv
      · cases hu
        exact hbool hb' ι η

/-- 右辺が引数の無い幅を広げる変換の関数の呼出しのパイプ（`l |> f()`。`E_PipeCallDirect`）: 左辺の式の言明から、パイプの
式の言明を得る（`Expr.MathMeaningAtIn.pipeWiden` の呼出しの形の版）。 -/
theorem Expr.MathMeaningAtIn.pipeCallWiden {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {f : FunName} {ts' : List Ty} {es : List Eff} {xs : List RangeIx}
    {l : Expr} {labels : List (Option String)} {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (hwd : ∀ fd, q.D.funs f = some fd → reflectWidenDeclOk fd = true)
    (htest : B.testerOf f = none) (hsig : E.sigOf f = none)
    (hacc : E.accessorOf f = none) (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ih : Expr.MathMeaningAtIn Obs cons ι ts η Q B l q rows Δ C Γ Φ R .other E path ηΓ) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.pipe l (.call (.funName f ts' es xs) labels [] .nil)) q rows Δ C Γ Φ R p E
      path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_pipe B _ _)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hp ha hg hc ho hObs hcvr
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨ol, hol, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨os, hos, hout⟩ := Option.bind_eq_some_iff.mp ho
  have hnil : os = [] := by
    unfold Exprs.reflectCasesList? at hos
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hos
    rfl
  subst hnil
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
  · rw [hp] at hu
    subst hu
    rw [Check.checkExprAt.eq_def] at hc
    simp at hc
  · rw [hp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    have hhs : hh.Support q.formation.atoms := by
      simp only [Check.Guide.Support] at hg
      exact hg.1
    obtain ⟨gl, ga, t, ds, rfl, hhd, hcl, hv, hsub⟩ := Check.checkExprAt_pipeCallDirectNil_vals hc
    have hfin := Check.pipeWidenVals_math hr hD ha hhs hwd hctx hhd hv hsub hη hΦ
    have hgl : gl.Support q.formation.atoms := by
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      exact hg.2.1
    have hme := ih (Check.child path' 0) gl (hh.ty 0) ε ol (hhs.ty 0) hgl hcl hol
      (hObs.of_sub (reflectCallOut?_obligations_sub hout ol (by simp)))
          (by reflect_cov_child)
    simp only [reflectCallOut?, reflectOuts, htest, hsig, List.map_cons, List.map_nil] at hout
    obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hout
    refine reflectCombine_meaning (Ms := [MathMeaning cons ι ηΓ ((hh.ty 0).subst ts [])]) (.cons hme .nil) ?_ ?_ hcs
    · intro xs v hx hb
      exact ReflectTermEnv.funCall?_callsAll_of_sigOf_none hsig hx hb
    · intro xs v hx hb
      cases hx with
      | cons hx1 hnil =>
      cases hnil
      rename_i x
      obtain ⟨ox, ax⟩ := x
      simp only [ReflectTermEnv.funCall?, ReflectTermEnv.call?, hsig, Option.bind_none,
        ReflectTermEnv.accessor?, hacc] at hb
      split at hb
      · cases ox with
        | none => simp [ReflectValue.observed?] at hb
        | some t1 =>
        simp only [List.mapM_cons, List.mapM_nil, ReflectValue.observed?, Option.pure_def] at hb
        obtain ⟨⟨t, a'⟩, hpo, rfl⟩ := Option.map_eq_some_iff.mp hb
        simp only [reflectWidenTerm?] at hpo
        split at hpo
        · cases hpo
          have hmo : MathMeaning cons ι ηΓ ((hh.ty 0).subst ts []) (t1.interpret ι η) := by simpa using hx1
          refine ⟨by simpa using hfin _ hmo, fun hb' => by dsimp only at hb'; exact absurd hb' (by decide)⟩
        · cases hpo
      · cases hb

end

end Benitoite.Release.Refinement.Surface
