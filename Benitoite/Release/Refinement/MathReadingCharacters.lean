import Benitoite.Release.Refinement.MathReadingConstructors

/-! # 文字の範囲の述語の呼出しの、数学の意味の部品

文字の範囲の述語の呼出し（`String.charactersIn(text, minimum, maximum)`）の写しは、述語 `Pred.charactersIn` の真偽の場合
である（`reflectCharactersIn?`。二つの端は文字のリテラル）。組込みの表の署名の結果の型は篩の無い真偽値の基本型である
（`ReflectPrimRetAgree.charactersIn_shape`。`reflectPrimRetPred` は `String.charactersIn` に篩を置かない）。そのため、写しの
真偽の値は、引数の値に依らず署名の結果の型の意味を満たし、包摂の証明書で検査の型の意味に移る。

- 依存列: 値の列を順に当てた結果の型（`bindValuesTel`）は、値の列の検査が通れば検査の型に一致し
  （`CheckArguments.valsTel_bindValues`）、三つの仮引数と篩の無い基本型の結果の型の署名では、その基本型である
  （`bindValuesTel_three_base`・`bindValuesTel_three_base_shift`）。
- 位置: 述語が作れれば、位置の列は `[0, 1, 2]` の並べ替えである（`reflectCharactersIn?_positions`）。
- 引数の写し: 値の引数の写しは、値の条件を置かない意味を満たす（`Expr.valueArg_translate_true`）。値の引数を飛ばす写しの
  列は、評価する引数の言明から、引数ごとの値の条件の列（`argMeanings`）の意味を満たし
  （`Exprs.reflectCasesList?_argMeanings`）、その条件を満たす値の列から、評価した引数の観測の列が案内の型の列の意味を
  満たす（`argMeanings_obs`）。
- 束縛した環境の読み: 評価した引数（パイプでは左辺と全ての引数）を依存列に束縛した検査から、どの真偽の値も検査の型の
  意味を満たす（`Check.charactersInDirect_math`）。
- 腕: 三つの値の引数の呼出し（`Expr.MathMeaningAtIn.callCharactersInValues`）、評価する引数のある呼出し
  （`Expr.MathMeaningAtIn.callCharactersInDirect`）、右辺が呼出しのパイプ（`Expr.MathMeaningAtIn.pipeCallCharactersIn`）。
  内部の述語の二つの規則（`E_PredicateCall`・`E_PredicateProject`）は公開の呼出しの式を断る
  （`Check.checkExprAt_call_predicate`）ので、呼出しの二つの腕の中で閉じる。 -/
namespace Benitoite.Release.Refinement.Surface

/-- 値の列を依存列に順に当てた結果の型と効果（`CheckArguments.valsTel` の値を当てる段だけ）。 -/
def bindValuesTel (q : CheckFormation.Input) : List Val → Tel → Option (Ty × Eff)
  | [], .done a e => some (a, e)
  | v :: vs, .param _ _ rest => bindValuesTel q vs (CheckFormation.bindValueTel q v rest)
  | _, _ => none

/-- 値の列の依存列の具体化の検査が通れば、値を順に当てた結果の型は検査の型に一致する。 -/
theorem CheckArguments.valsTel_bindValues {q : CheckFormation.Input} {D : Declarations} {B : Builtins}
    {sat : CheckArguments.SatDec} {C : TypeCtx} {Γ0 : Ctx} {k : Nat} {Γ : Ctx} {Φ : List Pred} {limit : Nat} :
    (path : List Nat) → (ws : List Val) → (T : Tel) → (r : Ty) → (e : Eff) → (gs : List CheckArguments.ElemGuide) →
    CheckArguments.valsTel q D B sat C Γ0 k Γ Φ limit path ws T r e gs = true →
    ∃ a' e', bindValuesTel q ws T = some (a', e') ∧ CheckCompare.rawTyEq q.atoms a' r = true
  | _, [], .done a e, r, f, [], h => by
    simp only [CheckArguments.valsTel, Bool.and_eq_true] at h
    exact ⟨a, e, rfl, h.1⟩
  | path, v :: vs, .param _ a rest, r, e, .mk b g c :: gs, h => by
    simp only [CheckArguments.valsTel, Bool.and_eq_true] at h
    simp only [bindValuesTel]
    exact CheckArguments.valsTel_bindValues _ vs _ r e gs h.2.2.2
  | _, [], .param .., _, _, _, h | _, [], .done .., _, _, _ :: _, h | _, _ :: _, .done .., _, _, _, h
  | _, _ :: _, .param .., _, _, [], h => by simp [CheckArguments.valsTel] at h

/-- 依存列の深さ 0 の値の列の検査が通れば、各値の局所の変数は全て文脈の型を持つ位置を指す。 -/
theorem CheckArguments.valsTel_localsIn0 {q : CheckFormation.Input} {D : Declarations} {B : Builtins}
    {sat : CheckArguments.SatDec} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {limit : Nat} :
    (path : List Nat) → (ws : List Val) → (T : Tel) → (r : Ty) → (e : Eff) → (gs : List CheckArguments.ElemGuide) →
    CheckArguments.valsTel q D B sat C Γ 0 Γ Φ limit path ws T r e gs = true → ∀ w ∈ ws, w.LocalsIn Γ
  | _, [], _, _, _, _, _, _, hw => by cases hw
  | path, v :: vs, .param _ a rest, r, e, .mk b g c :: gs, h, w, hw => by
    simp only [CheckArguments.valsTel, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hw with rfl | hw
    · exact CheckArguments.arg_localsIn0 g _ _ b h.2.1
    · exact CheckArguments.valsTel_localsIn0 _ vs _ r e gs h.2.2.2 w hw
  | _, _ :: _, .done .., _, _, _, h, _, _ | _, _ :: _, .param .., _, _, [], h, _, _ => by
    simp [CheckArguments.valsTel] at h

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
/-- 三つの仮引数と篩の無い基本型の結果の型の署名では、三つの値を当てた結果の型は、その基本型である。 -/
theorem bindValuesTel_three_base {q : CheckFormation.Input} {sg : PrimSig} {rs : List RangeExpr} {ts' : List Ty}
    {es : List Eff} {t : BaseTy} (hlen : sg.params.length = 3) (hret : sg.ret = .base t) {w1 w2 w3 : Val}
    {a' : Ty} {e' : Eff}
    (ha : bindValuesTel q [w1, w2, w3] (CheckFormation.instTel q (CheckFormation.instRangeTel q rs sg.tel) ts' es) =
      some (a', e')) : a' = .base t := by
  rw [PrimSig.tel, hret] at ha
  rcases hp : sg.params with _ | ⟨p, _ | ⟨p', _ | ⟨p'', _ | ⟨p''', ps⟩⟩⟩⟩ <;> rw [hp] at hlen <;> simp at hlen
  rw [hp] at ha
  rcases hn : sg.names with _ | ⟨n, _ | ⟨n', _ | ⟨n'', ns⟩⟩⟩ <;> rw [hn] at ha <;>
    simp [bindValuesTel, signatureTel, CheckFormation.instTel, CheckFormation.instRangeTel,
      CheckFormation.bindValueTel, Tel.rawBind, Tel.normWith, Ty.rawBind, Ty.normWith, Ty.core,
      Ty.refinementPredicates] at ha
  all_goals exact ha.1.symm

/-- 三つの位置の列で並べ替えが通れば、位置の列は `[0, 1, 2]` の並べ替えである。 -/
theorem reflectArgsInOrder_three_positions {α : Type} {positions : List Nat} {ys zs : List α}
    (h : reflectArgsInOrder 3 positions ys = some zs) :
    positions = [0, 1, 2] ∨ positions = [0, 2, 1] ∨ positions = [1, 0, 2] ∨ positions = [1, 2, 0] ∨
      positions = [2, 0, 1] ∨ positions = [2, 1, 0] := by
  unfold reflectArgsInOrder at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨hp, hy⟩ := hc
    rcases positions with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, ps⟩⟩⟩⟩ <;> simp at hp
    rcases ys with _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | ⟨y4, ys⟩⟩⟩⟩ <;> simp at hy
    rcases a with _ | _ | _ | a <;> rcases b with _ | _ | _ | b <;> rcases c with _ | _ | _ | c <;>
      simp [List.range, List.range.loop, List.mapM, List.mapM.loop, List.idxOf?, List.findIdx?, List.findIdx?.go]
        at h ⊢
  · cases h

/-- 三つの値の引数の列の写しは、引数ごとの写しの列である。 -/
theorem Exprs.reflectCasesList?_values3 {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred}
    {plans : List ReflectArgPlan} {e1 e2 e3 : Expr} {g : Check.Guide} {os : List ReflectSlotOut} {v1 v2 v3 : Val}
    (hev1 : e1.argValueOf? = some v1) (hev2 : e2.argValueOf? = some v2) (hev3 : e3.argValueOf? = some v3)
    (h : Exprs.reflectCasesList? B E path true plans (.cons e1 (.cons e2 (.cons e3 .nil))) g = some os) :
    ∃ o1 o2 o3, os = [o1, o2, o3] ∧ reflectPlanOut? E (ReflectArgPlan.headOf plans) e1 = some o1 ∧
      reflectPlanOut? E (ReflectArgPlan.headOf plans.tail) e2 = some o2 ∧
      reflectPlanOut? E (ReflectArgPlan.headOf plans.tail.tail) e3 = some o3 := by
  unfold Exprs.reflectCasesList? at h
  simp only [hev1, Option.isSome_some, Bool.and_self, ↓reduceIte] at h
  obtain ⟨o1, ho1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨os', hos', rfl⟩ := Option.map_eq_some_iff.mp h
  unfold Exprs.reflectCasesList? at hos'
  simp only [hev2, Option.isSome_some, Bool.and_self, ↓reduceIte] at hos'
  obtain ⟨o2, ho2, hos'⟩ := Option.bind_eq_some_iff.mp hos'
  obtain ⟨os'', hos'', rfl⟩ := Option.map_eq_some_iff.mp hos'
  unfold Exprs.reflectCasesList? at hos''
  simp only [hev3, Option.isSome_some, Bool.and_self, ↓reduceIte] at hos''
  obtain ⟨o3, ho3, hos''⟩ := Option.bind_eq_some_iff.mp hos''
  obtain ⟨os''', hnil, rfl⟩ := Option.map_eq_some_iff.mp hos''
  unfold Exprs.reflectCasesList? at hnil
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hnil
  refine ⟨o1, o2, o3, rfl, ?_, ?_, ?_⟩
  · unfold reflectPlanOut?
    exact ho1
  · unfold reflectPlanOut?
    exact ho2
  · unfold reflectPlanOut?
    exact ho3

/-- 三つの子の直積から述語を作る写しが通れば、三つの子の場合のどの組にも述語を作る関数が値を返す。 -/
theorem reflectCombinePred_three_mem {bd : List ReflectValue → Option Pred} {cs1 cs2 cs3 cs : List ReflectSlotCase}
    (h : reflectCombinePred [cs1, cs2, cs3] bd = some cs) {c1 c2 c3 : ReflectSlotCase} (h1 : c1 ∈ cs1)
    (h2 : c2 ∈ cs2) (h3 : c3 ∈ cs3) : ∃ P, bd [c1.2, c2.2, c3.2] = some P := by
  unfold reflectCombinePred at h
  obtain ⟨ys, hys, -⟩ := Option.map_eq_some_iff.mp h
  have hin : (reflectAnd c1.1 (reflectAnd c2.1 (reflectAnd c3.1 .truth)), [c1.2, c2.2, c3.2]) ∈
      reflectProduct [cs1, cs2, cs3] := by
    simp only [reflectProduct, List.mem_flatMap, List.map_cons, List.map_nil, List.mem_map, List.mem_singleton]
    exact ⟨c1, h1, _, ⟨c2, h2, _, ⟨c3, h3, rfl⟩, rfl⟩, rfl⟩
  obtain ⟨y, hy⟩ := List.mapM_some_mem' hys _ hin
  obtain ⟨P, hP, -⟩ := Option.map_eq_some_iff.mp hy
  exact ⟨P, hP⟩

/-- `String.charactersIn` の述語が作れれば、位置の列は `[0, 1, 2]` の並べ替えである。 -/
theorem reflectCharactersIn?_positions {ts : List Ty} {positions : List Nat} {srcs : List Expr}
    {xs : List ReflectValue} {P : Pred} (h : reflectCharactersIn? ts positions srcs xs = some P) :
    positions = [0, 1, 2] ∨ positions = [0, 2, 1] ∨ positions = [1, 0, 2] ∨ positions = [1, 2, 0] ∨
      positions = [2, 0, 1] ∨ positions = [2, 1, 0] := by
  unfold reflectCharactersIn? at h
  split at h
  · cases h
  · split at h
    · next ho _ => exact reflectArgsInOrder_three_positions ho
    · cases h

section
variable {ι : SymbolModel} {η : ObservationEnvModel} {Obs : MetricObligation → Prop}

/-- 真の guard の一つの値の場合の列には、guard が真の場合がある（真偽値の項は二つの場合に分かれ、どちらかの guard が
真である）。 -/
theorem reflectTermCases_truth_exists (x : ReflectValue) :
    ∃ c ∈ reflectTermCases .truth x, c.1.interpret ι η = true := by
  obtain ⟨t?, a⟩ := x
  cases t? with
  | none => exact ⟨(.truth, none, a), by simp [reflectTermCases], by simp [Pred.interpret, Pred.atomValue]⟩
  | some t =>
    simp only [reflectTermCases]
    split
    · exact (reflectPredCases_meaning (ι := ι) (η := η) (M := fun _ => True) (g := .truth)
        (P := reflectBoolAtom t) (fun _ => trivial)).1 (by simp [Pred.interpret, Pred.atomValue])
    · exact ⟨_, List.mem_singleton_self _, by simp [Pred.interpret, Pred.atomValue]⟩

/-- 値の引数の写しの場合の列は、値の条件を置かない意味を満たす（呼出しの条件と、guard が真の場合があること）。 -/
theorem Expr.valueArg_translate_true {Q : CallCond} {E : ReflectTermEnv} {path : List Pred}
    (hQ : E.LocalsCallsAll ι η Q path) (hp : ∀ x ∈ path, x.interpret ι η = true) {e : Expr} {v : Val}
    (hev : e.argValueOf? = some v) {o : ReflectSlotOut} (ho : reflectTermOut? E e = some o) :
    ReflectCasesMeaning ι η Q (fun _ => True) o.cases := by
  unfold reflectTermOut? at ho
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp ho
  exact ⟨reflectTermCases_callsAll (by simp [Pred.CallsAll, Pred.atomCallsAll])
    (fun _ t ht => Expr.reflectValue?_callsAll_of_fieldValue (hQ hp) e
      (Expr.fieldValueOf_isSome_of_argValueOf e (by simp [hev])) x hx t ht),
    reflectTermCases_truth_exists x, fun _ _ _ => trivial⟩

end

/-- 値の列の案内（空の列の節点）で引数の列の写しが通れば、全ての引数は値である。 -/
theorem Exprs.reflectCasesList?_nilGuide_values {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred}
    {h : Check.Hints} : (args : Exprs) → (plans : List ReflectArgPlan) → (os : List ReflectSlotOut) →
    args.reflectCasesList? B E path true plans (.node .Types_nil h []) = some os →
    ∀ e ∈ args.reflectList, e.argValueOf?.isSome = true
  | .nil, _, _, _, _, he => by cases he
  | .cons e rest, plans, os, hr, e', he' => by
    unfold Exprs.reflectCasesList? at hr
    cases hv : e.argValueOf? with
    | none => simp [hv, Check.Guide.reflectChildren, Check.Guide.reflectPeel] at hr
    | some v =>
      simp only [hv, Option.isSome_some, Bool.and_self, ↓reduceIte] at hr
      obtain ⟨o, -, hr⟩ := Option.bind_eq_some_iff.mp hr
      obtain ⟨os', hos', -⟩ := Option.map_eq_some_iff.mp hr
      rcases List.mem_cons.mp he' with rfl | he'
      · simp [hv]
      · exact Exprs.reflectCasesList?_nilGuide_values rest _ os' hos' e' he'
/-- 引数の列の各引数の値の条件: 評価する引数は案内の型の列の型の意味、値の引数は条件を置かない。 -/
def argMeanings (cons : ConName → Option ConDecl) (ι : SymbolModel) (ηΓ : ObservationEnvModel) (ts : List Ty) :
    Exprs → List Ty → List (Option Observation → Prop)
  | .nil, _ => []
  | .cons e rest, tys => match e.argValueOf?, tys with
    | some _, tys => (fun _ => True) :: argMeanings cons ι ηΓ ts rest tys
    | none, l :: tys' => MathMeaning cons ι ηΓ (l.subst ts []) :: argMeanings cons ι ηΓ ts rest tys'
    | none, [] => (fun _ => True) :: argMeanings cons ι ηΓ ts rest []

/-- 値の条件の列を満たす値の列から、評価する引数の観測の列は、案内の型の列の意味を満たす。 -/
theorem argMeanings_obs {cons : ConName → Option ConDecl} {ι : SymbolModel} {ηΓ η : ObservationEnvModel}
    {ts : List Ty} {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred}
    {R : Option Ty} {ε : Eff} :
    (args : Exprs) → (tys : List Ty) → (path : List Nat) → (gl : Check.Guide) → (xs : List ReflectValue) →
    Check.checkTypesAt q rows Δ C Γ Φ R path args.evaluated tys ε gl = true →
    ListForall₂ (fun (x : ReflectValue) (M : Option Observation → Prop) => M (x.1.bind (Term.interpret ι η))) xs
      (argMeanings cons ι ηΓ ts args tys) →
    ∃ os, MathMeanings cons ι ηΓ (tys.map (·.subst ts [])) os
  | .nil, tys, _, _, _, hty, _ => by
    obtain rfl := Check.checkTypesAt_nil_tys hty
    exact ⟨[], .nil⟩
  | .cons e rest, tys, path, gl, xs, hty, hx => by
    cases hv : e.argValueOf? with
    | some v =>
      simp only [Exprs.evaluated_cons, hv] at hty
      simp only [argMeanings, hv] at hx
      cases hx with
      | cons _ hx' => exact argMeanings_obs rest tys path gl _ hty hx'
    | none =>
      simp only [Exprs.evaluated_cons, hv] at hty
      obtain ⟨l, tys', hh, ge, gs, rfl, rfl, -, hrest⟩ := Check.checkTypesAt_cons hty
      simp only [argMeanings, hv] at hx
      cases hx with
      | cons hx1 hx' =>
        obtain ⟨os, hos⟩ := argMeanings_obs rest tys' _ gs _ hrest hx'
        exact ⟨_, .cons hx1 hos⟩

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
/-- 三つの仮引数と篩の無い基本型の結果の型の署名では、ずらした依存列に値の列を順に当てた結果の型は、その基本型である
（当てる値が三つでなければ、結果は無い）。 -/
theorem bindValuesTel_three_base_shift {q : CheckFormation.Input} {sg : PrimSig} {rs : List RangeExpr}
    {ts' : List Ty} {es : List Eff} {t : BaseTy} {k : Nat} (hlen : sg.params.length = 3) (hret : sg.ret = .base t)
    {ws : List Val} {a' : Ty} {e' : Eff}
    (ha : bindValuesTel q ws
      (Tel.shiftV k 0 (CheckFormation.instTel q (CheckFormation.instRangeTel q rs sg.tel) ts' es)) = some (a', e')) :
    a' = .base t := by
  rw [PrimSig.tel, hret] at ha
  rcases hp : sg.params with _ | ⟨p, _ | ⟨p', _ | ⟨p'', _ | ⟨p''', ps⟩⟩⟩⟩ <;> rw [hp] at hlen <;> simp at hlen
  rw [hp] at ha
  rcases ws with _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, ws⟩⟩⟩⟩ <;>
  rcases hn : sg.names with _ | ⟨n, _ | ⟨n', _ | ⟨n'', ns⟩⟩⟩ <;> rw [hn] at ha <;>
    simp [bindValuesTel, signatureTel, CheckFormation.instTel, CheckFormation.instRangeTel,
      CheckFormation.bindValueTel, Tel.rawBind, Tel.normWith, Tel.shiftV, Ty.shiftV, Ty.rawBind, Ty.normWith,
      Ty.core, Ty.refinementPredicates] at ha
  all_goals exact ha.1.symm

/-- 文字の範囲の述語の組込みの、署名の形: 仮引数は三つで、結果の型は真偽値の sort の篩の無い基本型である。 -/
theorem ReflectPrimRetAgree.charactersIn_shape {B : Builtins} (hpa : ReflectPrimRetAgree B) {sg : PrimSig}
    (hsg : B.sig "String.charactersIn" = some sg) :
    sg.params.length = 3 ∧ ∃ t, (Ty.base t).sort? = some .boolean ∧ sg.ret = .base t := by
  have hslot : reflectPrimResultSlot "String.charactersIn" = some (.fixed .boolean) := rfl
  obtain ⟨hps, t0, hts, hshape⟩ := reflectPrimRetOk_shape hslot (hpa _ _ sg hslot hsg)
  refine ⟨?_, t0, hts, ?_⟩
  · have := congrArg List.length hps
    simpa [reflectPrimParamSorts, reflectWideningPrims, reflectMeasurePrim] using this
  · rcases hshape with h0 | ⟨P0, hP0, -⟩
    · exact h0
    · simp [reflectPrimRetPred, reflectWideningPrims, reflectMeasurePrim] at hP0

/-- 評価する引数のある文字の範囲の述語の直接の呼出し（`E_CallDirect`）の検査の成功: 評価した引数の観測の列 `os` が
案内の型の列 `tys` の意味を満たせば、どの真偽の値も検査の型の意味を満たす。 -/
theorem Check.charactersInDirect_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {path : List Nat}
    {hh : Check.Hints} {j : Nat} {sg : PrimSig} {rs : List RangeExpr} {ts' : List Ty} {es : List Eff}
    {tys : List Ty} {ws : List Val} {a : Ty}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hpa : ReflectPrimRetAgree q.B)
    (hsg : q.B.sig "String.charactersIn" = some sg) (hhs : hh.Support q.formation.atoms)
    (ha : a.Support (· ∈ q.formation.atoms))
    (hvt : Check.valsTel q C Γ tys.length (bindParams Γ tys) (liftMany tys.length Φ) path ws
      (Tel.shiftV tys.length 0
        (CheckFormation.instTel q.formation (CheckFormation.instRangeTel q.formation rs sg.tel) ts' es))
      (hh.ty j) (hh.eff 0) hh 0 = true)
    (hsub : Check.subtype q (bindParams Γ tys) (liftMany tys.length Φ) hh 0 (hh.ty j) (a.shiftV tys.length 0) = true)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) {os : List (Option Observation)}
    (hms : MathMeanings cons ι ηΓ (tys.map (·.subst ts [])) os) (x : Bool) :
    MathMeaning cons ι ηΓ (a.subst ts []) (some (.boolean x)) := by
  obtain ⟨hlen, t0, hts, hret⟩ := ReflectPrimRetAgree.charactersIn_shape hpa hsg
  have hl : os.length = tys.length := by simpa using hms.length_eq
  have hη' := ObservationEnvModel.MathCtxSubst.bindParams hη hms
  have hΦ' := liftMany_interpret_bindArgs hΦ os
  rw [hl] at hΦ'
  have ha' : (a.shiftV tys.length 0).Support (· ∈ q.formation.atoms) := (Ty.support_shiftV_iff _ _ _ _).mpr ha
  simp only [Check.subtype, hr] at hsub
  unfold Check.valsTel at hvt
  obtain ⟨a', e', hbv, heq⟩ := CheckArguments.valsTel_bindValues _ _ _ _ _ _ hvt
  have hA := bindValuesTel_three_base_shift hlen hret hbv
  subst hA
  have hty' : Ty.base t0 = hh.ty j := (CheckCompare.rawTyEq_spec (by simp [Ty.Support]) (hhs.ty j)).mp heq
  have hm0 : MathMeaning cons ι (ηΓ.bindArgs os) ((hh.ty j).subst ts []) (some (.boolean x)) := by
    rw [← hty']
    exact MathMeaning.base_boolean hts ts x
  have hm := LeCertificate.checkAs_math_transfer_subst hD (hhs.ty j) ha' (hhs.le 0) hsub hη' hΦ' _ hm0
  rw [Ty.subst_shiftV_closed hη.1 a tys.length, ← hl] at hm
  exact hm.unshiftV (ObservationEnvModel.bindArgs_shift ηΓ os) rfl

section
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}

/-- 値の引数を飛ばし全てを写す引数の列の写しで、評価する引数が式の言明を満たせば、各引数の写しの場合の列は、引数の値の条件の列（`argMeanings`）の意味を満たす。 -/
theorem Exprs.reflectCasesList?_argMeanings {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {ηΓ : ObservationEnvModel}
    (hQ : E.LocalsCallsAll ι η Q path) (hp : ∀ x ∈ path, x.interpret ι η = true) :
    (args : Exprs) → (plans : List ReflectArgPlan) → (∀ pl ∈ plans, pl = .translate) → (tys : List Ty) →
    (path' : List Nat) → (gl : Check.Guide) → (ε : Eff) → (os : List ReflectSlotOut) →
    Ty.SupportList (· ∈ q.formation.atoms) tys → gl.Support q.formation.atoms →
    Check.checkTypesAt q rows Δ C Γ Φ R path' args.evaluated tys ε gl = true →
    (∀ e ∈ args.reflectList, e.argValueOf? = none →
      Expr.MathMeaningAtIn Obs cons ι ts η Q B e q rows Δ C Γ Φ R .other E path ηΓ) →
    args.reflectCasesList? B E path true plans gl = some os → (∀ o ∈ os, o.ObligationsAll Obs) →
    args.evaluated.reflectCoveredWith q gl = true →
    ListForall₂ (fun cs M => ReflectCasesMeaning ι η Q M cs) (os.map (·.cases))
      (argMeanings cons ι ηΓ ts args tys)
  | .nil, _, _, tys, _, gl, _, os, _, _, _, _, h, _, _ => by
    unfold Exprs.reflectCasesList? at h
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact .nil
  | .cons e rest, plans, hpl, tys, path', gl, ε, os, hts, hgl, hty, ih, h, hobs, hcvr => by
    have hhead : ReflectArgPlan.headOf plans = .translate := by
      cases plans with
      | nil => rfl
      | cons pl _ => exact hpl pl List.mem_cons_self
    have hpl' : ∀ pl ∈ plans.tail, pl = .translate := fun pl h' => hpl pl (List.mem_of_mem_tail h')
    have ihr : ∀ e' ∈ rest.reflectList, e'.argValueOf? = none →
        Expr.MathMeaningAtIn Obs cons ι ts η Q B e' q rows Δ C Γ Φ R .other E path ηΓ :=
      fun e' he' => ih e' (by simp [Exprs.reflectList, he'])
    unfold Exprs.reflectCasesList? at h
    cases hv : e.argValueOf? with
    | some v =>
      simp only [hv, Option.isSome_some, Bool.and_self, ↓reduceIte, hhead] at h
      obtain ⟨o, ho, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨os', hos', rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [Exprs.evaluated_cons, hv] at hty hcvr
      have hm := Expr.valueArg_translate_true hQ hp hv ho
      simp only [argMeanings, hv, List.map_cons]
      exact .cons hm (Exprs.reflectCasesList?_argMeanings hQ hp rest _ hpl' tys path' gl ε os' hts hgl hty
        ihr hos' (fun x hx => hobs x (List.mem_cons_of_mem _ hx)) hcvr)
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
      simp only [argMeanings, hv, List.map_cons]
      exact .cons hm (Exprs.reflectCasesList?_argMeanings hQ hp rest _ hpl' tys' _ gs ε os' hts' hgs hrest
        ihr hos' (fun x hx => hobs x (List.mem_cons_of_mem _ hx)) hcvr.2)

end

section
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}

set_option maxHeartbeats 4000000 in
/-- 三つの値の引数の文字の範囲の述語の呼出し（`String.charactersIn("abc", 'a', 'z')` の形。三つの引数がどれも値）:
局所の列の対応の下で、呼出しの式の言明が成り立つ。型付けは値だけの直接の呼出しの規則（`E_CallDirectValues`）である。
内部の述語の二つの規則（`E_PredicateCall`・`E_PredicateProject`）は公開の呼出しの式を断り（`Check.checkExprAt_call_predicate`）、
直接の呼出しの規則（`E_CallDirect`）は全てが値の呼出しを断る。写しは述語 `Pred.charactersIn` の真偽の場合で、署名の結果の
型は篩の無い真偽値の基本型（`ReflectPrimRetAgree`。`String.charactersIn` は篩を持たない）なので、真偽の値は署名の結果の型の
意味を満たし、包摂の証明書で検査の型の意味に移る。 -/
theorem Expr.MathMeaningAtIn.callCharactersInValues {cons : ConName → Option ConDecl} {Q : CallCond}
    {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred} {ts' : List Ty} {es : List Eff} {xs : List RangeIx}
    {labels : List (Option String)} {positions : List Nat} {e1 e2 e3 : Expr} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hpa : ReflectPrimRetAgree q.B)
    {v1 v2 v3 : Val} (hev1 : e1.argValueOf? = some v1) (hev2 : e2.argValueOf? = some v2)
    (hev3 : e3.argValueOf? = some v3) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hL : E.MathLocals ι η ηΓ Γ) (hQ : E.LocalsCallsAll ι η Q path) (hp : ∀ x ∈ path, x.interpret ι η = true) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B
      (.call (.primName "String.charactersIn" ts' es xs) labels positions (.cons e1 (.cons e2 (.cons e3 .nil))))
      q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_call B _ labels _ _)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨os, hos, hout⟩ := Option.bind_eq_some_iff.mp ho
  have hcv : callValues? (.primName "String.charactersIn" ts' es xs) (.cons e1 (.cons e2 (.cons e3 .nil))) =
      some [v1, v2, v3] := by
    simp [callValues?, directCallee, Exprs.values?, Exprs.argPlan, hev1, hev2, hev3, planValues?]
  have hrl : (Exprs.cons e1 (.cons e2 (.cons e3 .nil))).reflectList = [e1, e2, e3] := rfl
  rw [hrl] at hos hout
  obtain ⟨o1, o2, o3, rfl, ho1, ho2, ho3⟩ := Exprs.reflectCasesList?_values3 hev1 hev2 hev3 hos
  have hpl : reflectArgPlans (.primName "String.charactersIn" ts' es xs) positions [e1, e2, e3] =
      [.translate, .translate, .translate] := rfl
  rw [hpl] at ho1 ho2 ho3
  simp only [ReflectArgPlan.headOf, List.tail_cons, reflectPlanOut?] at ho1 ho2 ho3
  have hci : ("String.charactersIn" == "String.charactersIn") = true := rfl
  simp only [reflectCallOut?, reflectOuts, hci, ↓reduceIte, List.map_cons, List.map_nil] at hout
  obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hout
  have hpos : positions = [0, 1, 2] ∨ positions = [0, 2, 1] ∨ positions = [1, 0, 2] ∨ positions = [1, 2, 0] ∨
      positions = [2, 0, 1] ∨ positions = [2, 1, 0] := by
    unfold reflectTermOut? at ho1 ho2 ho3
    obtain ⟨x1, -, rfl⟩ := Option.map_eq_some_iff.mp ho1
    obtain ⟨x2, -, rfl⟩ := Option.map_eq_some_iff.mp ho2
    obtain ⟨x3, -, rfl⟩ := Option.map_eq_some_iff.mp ho3
    obtain ⟨c1, hc1⟩ := reflectTermCases_truth_nonempty x1
    obtain ⟨c2, hc2⟩ := reflectTermCases_truth_nonempty x2
    obtain ⟨c3, hc3⟩ := reflectTermCases_truth_nonempty x3
    obtain ⟨P, hP⟩ := reflectCombinePred_three_mem hcs hc1 hc2 hc3
    exact reflectCharactersIn?_positions hP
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
        have hslot : reflectPrimResultSlot "String.charactersIn" = some (.fixed .boolean) := rfl
        obtain ⟨hps, t0, hts, hshape⟩ := reflectPrimRetOk_shape hslot (hpa _ _ sg hslot hsg)
        have hret : sg.ret = .base t0 := by
          rcases hshape with h0 | ⟨P0, hP0, -⟩
          · exact h0
          · simp [reflectPrimRetPred, reflectWideningPrims, reflectMeasurePrim] at hP0
        have hlen : sg.params.length = 3 := by
          have := congrArg List.length hps
          simpa [reflectPrimParamSorts, reflectWideningPrims, reflectMeasurePrim] using this
        simp only [Check.subtype, hr] at hsub
        unfold Check.valsTel at hvt
        have hloc := CheckArguments.valsTel_localsIn0 _ _ _ _ _ _ hvt
        obtain ⟨a', e', hbv, heq⟩ := CheckArguments.valsTel_bindValues _ _ _ _ _ _ hvt
        have hfv1 := Expr.fieldValueOf_eq_of_argValueOf e1 hev1
        obtain ⟨u1, hu1⟩ := Option.isSome_iff_exists.mp (Expr.fieldValueOf_toTerm_isSome e1 hfv1)
        have hfv2 := Expr.fieldValueOf_eq_of_argValueOf e2 hev2
        obtain ⟨u2, hu2⟩ := Option.isSome_iff_exists.mp (Expr.fieldValueOf_toTerm_isSome e2 hfv2)
        have hfv3 := Expr.fieldValueOf_eq_of_argValueOf e3 hev3
        obtain ⟨u3, hu3⟩ := Option.isSome_iff_exists.mp (Expr.fieldValueOf_toTerm_isSome e3 hfv3)
        have hlv : v1.LocalsIn Γ ∧ v2.LocalsIn Γ ∧ v3.LocalsIn Γ := by
          rcases hpos with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [DictEv.toValList, recordFields, fieldAt, List.range, List.range.loop] at hloc <;>
            exact ⟨by simp [hloc], by simp [hloc], by simp [hloc]⟩
        have hA : a' = .base t0 := by
          rcases hpos with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp only [DictEv.toValList, List.nil_append, recordFields, fieldAt, List.range, List.range.loop,
              List.length_cons, List.length_nil, List.map_cons, List.map_nil] at hbv <;>
            exact bindValuesTel_three_base hlen hret hbv
        subst hA
        have hty' : Ty.base t0 = hh.ty 0 :=
          (CheckCompare.rawTyEq_spec (by simp [Ty.Support]) (hhs.ty 0)).mp heq
        have hme1 := Expr.valueArg_translate_meaning hη hL hQ hp hev1 hu1 hlv.1 ho1
        have hme2 := Expr.valueArg_translate_meaning hη hL hQ hp hev2 hu2 hlv.2.1 ho2
        have hme3 := Expr.valueArg_translate_meaning hη hL hQ hp hev3 hu3 hlv.2.2 ho3
        refine reflectCombinePred_meaning
          (Ms := [(· = u1.interpret ι ηΓ), (· = u2.interpret ι ηΓ), (· = u3.interpret ι ηΓ)])
          (.cons hme1 (.cons hme2 (.cons hme3 .nil))) (fun xs P hxs hP => reflectCharactersIn?_callsAll hxs hP) ?_ hcs
        intro xs P _ _
        have hm0 : MathMeaning cons ι ηΓ ((hh.ty 0).subst ts []) (some (.boolean (P.interpret ι η))) := by
          rw [← hty']
          exact MathMeaning.base_boolean hts ts _
        exact LeCertificate.checkAs_math_transfer_subst hD (hhs.ty 0) ha (hhs.le 0) hsub hη hΦ _ hm0
      · rw [Check.checkExprAt_call_external (.inr rfl) (.inr ⟨_, _, _, _, rfl⟩)] at hc
        cases hc
  · rw [hgp] at hpc
    subst hpc
    rw [Check.checkExprAt_call_predicate (.inl rfl)] at hc
    cases hc
  · rw [hgp] at hpc
    subst hpc
    rw [Check.checkExprAt_call_predicate (.inr rfl)] at hc
    cases hc

end

section
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}

set_option maxHeartbeats 4000000 in
/-- 評価する引数のある文字の範囲の述語の呼出し（`String.charactersIn(f(x), 'a', 'z')` の形。少なくとも一つの引数が
値でない）: 評価する引数の式の言明から、呼出しの式の言明を得る。型付けは直接の呼出しの規則（`E_CallDirect`）で、評価する
引数は依存列に束縛する。写しの真偽の値は、評価した引数の観測（引数の写しの場合の値）を束縛した環境で、署名の結果の型
（篩の無い真偽値の基本型）の意味を満たし、包摂の証明書で検査の型の意味に移る（`Check.charactersInDirect_math`）。値だけの
直接の呼出しの規則の案内では、評価する引数の写しが通らない。内部の述語の二つの規則は公開の呼出しの式を断る。 -/
theorem Expr.MathMeaningAtIn.callCharactersInDirect {cons : ConName → Option ConDecl} {Q : CallCond}
    {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred} {ts' : List Ty} {es : List Eff} {xs : List RangeIx}
    {labels : List (Option String)} {positions : List Nat} {args : Exprs} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hpa : ReflectPrimRetAgree q.B)
    (hmix : ∃ e ∈ args.reflectList, e.argValueOf? = none) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hQ : E.LocalsCallsAll ι η Q path) (hp : ∀ x ∈ path, x.interpret ι η = true)
    (ih : ∀ e ∈ args.reflectList, e.argValueOf? = none →
      Expr.MathMeaningAtIn Obs cons ι ts η Q B e q rows Δ C Γ Φ R .other E path ηΓ) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.call (.primName "String.charactersIn" ts' es xs) labels positions args)
      q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_call B _ labels _ _)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨os, hos, hout⟩ := Option.bind_eq_some_iff.mp ho
  have hplT : ∀ pl ∈ reflectArgPlans (.primName "String.charactersIn" ts' es xs) positions args.reflectList,
      pl = .translate := by
    intro pl hpl
    simp only [reflectArgPlans, show ("String.charactersIn" == "String.matches") = false from rfl,
      Bool.false_eq_true, ↓reduceIte, List.mem_map] at hpl
    obtain ⟨_, _, rfl⟩ := hpl
    rfl
  have hci : ("String.charactersIn" == "String.charactersIn") = true := rfl
  simp only [reflectCallOut?, reflectOuts, hci, ↓reduceIte] at hout
  obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hout
  rcases reflectCallGuide?_cases hgs with hd | ⟨_, -, rfl⟩ | ⟨ts0, effs, rs, hh, hf, hpc, rfl⟩ |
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
        have hms := Exprs.reflectCasesList?_argMeanings hQ hp args _ hplT (hh.tys 0) _ ga ε os
          (hhs.tys 0) hga hty ih hos (hObs.of_flatMap fun _ hm => hm)
          (by
            simp only [Expr.reflectCoveredWith] at hcvr
            rwa [reflectCoveredSkip_evaluated_of_translate hplT] at hcvr)
        refine reflectCombinePred_meaning hms (fun xs P hxs hP => reflectCharactersIn?_callsAll hxs hP) ?_ hcs
        intro xs P hxs _
        obtain ⟨obs, hobs⟩ := argMeanings_obs args (hh.tys 0) _ ga xs hty hxs
        exact Check.charactersInDirect_math hr hD hpa hsg hhs ha hvt hsub hη hΦ hobs _
      · rw [Check.checkExprAt_call_external (.inl rfl) (.inr ⟨_, _, _, _, rfl⟩)] at hc
        cases hc
  · simp only [reflectChild, List.getElem?_cons_zero, Option.getD_some] at hos
    obtain ⟨e, he, hev⟩ := hmix
    have hvs := Exprs.reflectCasesList?_nilGuide_values args _ os hos e he
    rw [hev] at hvs
    cases hvs
  · rw [hgp] at hpc
    subst hpc
    rw [Check.checkExprAt_call_predicate (.inl rfl)] at hc
    cases hc
  · rw [hgp] at hpc
    subst hpc
    rw [Check.checkExprAt_call_predicate (.inr rfl)] at hc
    cases hc

end

/-- 全てを写す扱いの列は、扱いの無い列と同じ写しを与える。 -/
theorem Exprs.reflectCasesList?_translate_plans {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred}
    {sv : Bool} : (es : Exprs) → (plans : List ReflectArgPlan) → (∀ pl ∈ plans, pl = .translate) →
    ∀ g, es.reflectCasesList? B E path sv plans g = es.reflectCasesList? B E path sv [] g
  | .nil, _, _, g => by unfold Exprs.reflectCasesList?; rfl
  | .cons _ _, [], _, _ => rfl
  | .cons e rest, pl :: ps, hpl, g => by
    have hp0 : pl = .translate := hpl pl List.mem_cons_self
    subst hp0
    have ih := Exprs.reflectCasesList?_translate_plans (B := B) (E := E) (path := path) (sv := sv) rest ps
      (fun pl h' => hpl pl (List.mem_cons_of_mem _ h'))
    unfold Exprs.reflectCasesList?
    simp only [ReflectArgPlan.headOf, List.tail_cons, List.tail_nil, ih]

section
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}

set_option maxHeartbeats 4000000 in
/-- 右辺が文字の範囲の述語の呼出しのパイプ（`s |> String.charactersIn('a', 'z')` の形。`E_PipeCallDirect`）: 左辺と
引数の式の言明から、パイプの式の言明を得る。左辺と全ての引数は依存列に束縛する。写しの真偽の値は、左辺と引数の写しの
場合の値を束縛した環境で、署名の結果の型の意味を満たし、包摂の証明書で検査の型の意味に移る
（`Check.charactersInDirect_math`）。 -/
theorem Expr.MathMeaningAtIn.pipeCallCharactersIn {cons : ConName → Option ConDecl} {Q : CallCond}
    {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred} {ts' : List Ty} {es : List Eff} {xs : List RangeIx}
    {l : Expr} {labels : List (Option String)} {positions : List Nat} {args : Exprs} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hpa : ReflectPrimRetAgree q.B)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ihl : Expr.MathMeaningAtIn Obs cons ι ts η Q B l q rows Δ C Γ Φ R .other E path ηΓ)
    (ih : ∀ e ∈ args.reflectList, Expr.MathMeaningAtIn Obs cons ι ts η Q B e q rows Δ C Γ Φ R .other E path ηΓ) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B
      (.pipe l (.call (.primName "String.charactersIn" ts' es xs) labels positions args)) q rows Δ C Γ Φ R p E
      path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_pipe B _ _)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨ol, hol, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨os, hos, hout⟩ := Option.bind_eq_some_iff.mp ho
  have hplT : ∀ pl ∈ reflectArgPlans (.primName "String.charactersIn" ts' es xs) positions args.reflectList,
      pl = .translate := by
    intro pl hpl
    simp only [reflectArgPlans, show ("String.charactersIn" == "String.matches") = false from rfl,
      Bool.false_eq_true, ↓reduceIte, List.mem_map] at hpl
    obtain ⟨_, _, rfl⟩ := hpl
    rfl
  rw [Exprs.reflectCasesList?_translate_plans args _ hplT] at hos
  have hci : ("String.charactersIn" == "String.charactersIn") = true := rfl
  simp only [reflectCallOut?, reflectOuts, hci, ↓reduceIte, List.map_cons] at hout
  obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hout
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
    simp only [reflectChild, List.getElem?_cons_zero, Option.getD_some, List.getElem?_cons_succ] at hol hos
    simp only [Expr.reflectCoveredWith, Bool.and_eq_true] at hcvr
    rw [Exprs.reflectCoveredSkip_of_false _ _ _ (fun b hb => by
      rw [reflectPatternSkips_eq_plans] at hb
      obtain ⟨pl, hpl, rfl⟩ := List.mem_map.mp hb
      rw [hplT pl hpl])] at hcvr
    have hml := ihl (Check.child path' 0) gl (hh.ty 0) ε ol (hhs.ty 0) hgl hcl hol
      (hObs.of_flatMap (fun _ hm => hm) ol List.mem_cons_self) hcvr.1
    have hall := Exprs.reflectCasesList?_types_mathMeaning args ih (Check.child path' 1) (hh.tys 0) ε ga os
      (Ty.SupportList.iff.mp (hhs.tys 0)) hga hty hos
      (fun o' ho' => hObs.of_flatMap (fun _ hm => hm) o' (List.mem_cons_of_mem _ ho')) hcvr.2
    have hms : ListForall₂ (fun cs M => ReflectCasesMeaning ι η Q M cs) (ol.cases :: os.map (·.cases))
        ((hh.ty 0 :: hh.tys 0).map fun a => MathMeaning cons ι ηΓ (a.subst ts [])) :=
      .cons hml (ListForall₂.casesMeaning_map hall)
    refine reflectCombinePred_meaning hms (fun xs P hxs hP => reflectCharactersIn?_callsAll hxs hP) ?_ hcs
    intro xs P hxs _
    have hobs := MathMeanings.of_forall₂ hxs
    simp only [List.map_nil, List.nil_append] at hvt
    exact Check.charactersInDirect_math (tys := hh.ty 0 :: hh.tys 0) hr hD hpa hsg hhs ha hvt hsub hη hΦ hobs _

end

end Benitoite.Release.Refinement.Surface
