import Benitoite.Release.Refinement.MathReadingBodyStepsArity

/-! # 本体の帰納法の段: 位置の列と引数の数を限らない呼出しの段

子の場合の直積の長さ、パイプの呼出しの位置の列、位置の列と引数の数を限らない呼出しの段を置く。 -/

namespace Benitoite.Release.Refinement.Surface

section
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}
  {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv} {rows : List Bool} {C : TypeCtx}
  {Rf : ReflectEnv} {Ok : Check.Input → ReflectTermEnv → Prop}

/-! ## 子の場合の直積の長さ

呼ばれる側の仮引数の数と違う数の引数を写すと節点の項が作れないこと（写しが失敗する場合）を述べるための、直積の補題。 -/

/-- 子の場合の直積の各組は、子の数だけの値を持つ。 -/
theorem reflectProduct_length : (children : List (List ReflectSlotCase)) →
    ∀ x ∈ reflectProduct children, x.2.length = children.length
  | [], x, hx => by simp [reflectProduct] at hx; subst hx; rfl
  | cs :: rest, x, hx => by
    simp only [reflectProduct, List.mem_flatMap, List.mem_map] at hx
    obtain ⟨⟨g, t, a⟩, -, ⟨g', xs⟩, hm, rfl⟩ := hx
    simp [reflectProduct_length rest _ hm]

/-- 子の場合の列が全て空でなければ、直積も空でない。 -/
theorem reflectProduct_ne_nil : (children : List (List ReflectSlotCase)) → (∀ c ∈ children, c ≠ []) →
    reflectProduct children ≠ []
  | [], _ => by simp [reflectProduct]
  | cs :: rest, h => by
    obtain ⟨⟨g, t, a⟩, cs', rfl⟩ := List.exists_cons_of_ne_nil (h cs (by simp))
    obtain ⟨⟨g', xs⟩, rest', hr⟩ := List.exists_cons_of_ne_nil
      (reflectProduct_ne_nil rest (fun c hc => h c (by simp [hc])))
    simp [reflectProduct, hr]

/-- 直積の組の数の値から述語を作れなければ（直積が空でないとき）、節点の述語の写しは失敗する。 -/
theorem reflectCombinePred_none_of_length {children : List (List ReflectSlotCase)}
    {build : List ReflectValue → Option Pred} (hne : ∀ c ∈ children, c ≠ [])
    (hb : ∀ xs : List ReflectValue, xs.length = children.length → build xs = none) :
    reflectCombinePred children build = none := by
  unfold reflectCombinePred
  obtain ⟨x, rest, hx⟩ := List.exists_cons_of_ne_nil (reflectProduct_ne_nil children hne)
  have hl := reflectProduct_length children x (by simp [hx])
  rw [hx]
  simp [List.mapM_cons, hb x.2 hl]

/-- 直積の組の数の値から項を作れなければ（直積が空でないとき）、節点の項の写しは失敗する。 -/
theorem reflectCombine_none_of_length {children : List (List ReflectSlotCase)}
    {build : List ReflectValue → Option ReflectValue} (hne : ∀ c ∈ children, c ≠ [])
    (hb : ∀ xs : List ReflectValue, xs.length = children.length → build xs = none) :
    reflectCombine children build = none := by
  unfold reflectCombine reflectCombineProd
  obtain ⟨x, rest, hx⟩ := List.exists_cons_of_ne_nil (reflectProduct_ne_nil children hne)
  have hl := reflectProduct_length children x (by simp [hx])
  rw [hx]
  simp [List.mapM_cons, hb x.2 hl]

/-- 場合の言明が成り立つ場合の列は空でない。 -/
theorem ReflectCasesMeaning.ne_nil {ι : SymbolModel} {η : ObservationEnvModel} {Q : CallCond}
    {M : Option Observation → Prop} {cs : List ReflectSlotCase} (h : ReflectCasesMeaning ι η Q M cs) : cs ≠ [] := by
  obtain ⟨-, ⟨c, hc, -⟩, -⟩ := h
  rintro rfl
  cases hc

/-- 判定の関数の呼出しの写しは、子が一つでなければ（子の場合の列が全て空でないとき）失敗する。 -/
theorem reflectCallOut?_tester_none_of_length {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred}
    {fn : FunName} {c : ConName} {ts' : List Ty} {es : List Eff} {xs : List RangeIx} {positions : List Nat}
    {srcs : List Expr} {os : List ReflectSlotOut} (ht : B.testerOf fn = some c) (hs : E.sigOf fn = none)
    (hne : ∀ o ∈ os, o.cases ≠ []) (hlen : os.length ≠ 1) :
    reflectCallOut? B E path (.funName fn ts' es xs) positions srcs os = none := by
  unfold reflectCallOut?
  simp only [reflectOuts, ht, hs]
  rw [reflectCombinePred_none_of_length (by simpa using hne)]
  · rfl
  · intro vs hvs
    simp only [List.length_map] at hvs
    match vs, hvs with
    | [], _ => rfl
    | [_], h => exact absurd h.symm hlen
    | (a, _) :: _ :: _, _ => cases a <;> rfl

/-- 観測の列への写しは長さを保つ。 -/
theorem reflectValues_observed_length : (vs : List ReflectValue) → ∀ {ys : List (Term × ErasedTy)},
    vs.mapM ReflectValue.observed? = some ys → ys.length = vs.length
  | [], ys, h => by simp at h; subst h; rfl
  | v :: vs, ys, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨y, -, ys', hys', rfl⟩ := h
    simp [reflectValues_observed_length vs hys']

/-- 名前の呼出しの項は、`@reflect` の署名の無い名前では、値が一つでなければ作れない。 -/
theorem ReflectTermEnv.funCall?_none_of_length {E : ReflectTermEnv} {fn : FunName} {ts' : List Ty}
    {positions : List Nat} {vs : List ReflectValue} (hs : E.sigOf fn = none) (hl : vs.length ≠ 1) :
    E.funCall? fn ts' positions vs = none := by
  have hc : E.call? fn ts' positions vs = none := by simp [ReflectTermEnv.call?, hs]
  have ha : E.accessor? fn ts' positions vs = none := by
    unfold ReflectTermEnv.accessor?
    split
    · rename_i hv
      exact absurd (by simp) hl
    · rfl
  have hw : ∀ ys : List (Term × ErasedTy), ys.length ≠ 1 → reflectWidenTerm? positions ys = none := by
    intro ys hy
    unfold reflectWidenTerm?
    split
    · exact absurd rfl hy
    · rfl
  unfold ReflectTermEnv.funCall?
  rw [hc, ha]
  simp only
  split
  · cases hm : vs.mapM ReflectValue.observed? with
    | none => rfl
    | some ys =>
      simp only [Option.bind_some, hw ys (by rw [reflectValues_observed_length vs hm]; exact hl), Option.map_none]
  · rfl

/-- 欄の参照と幅を広げる変換の呼出しの写しは、子が一つでなければ（子の場合の列が全て空でないとき）失敗する。 -/
theorem reflectCallOut?_funCall_none_of_length {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred}
    {fn : FunName} {ts' : List Ty} {es : List Eff} {xs : List RangeIx} {positions : List Nat}
    {srcs : List Expr} {os : List ReflectSlotOut} (ht : B.testerOf fn = none) (hs : E.sigOf fn = none)
    (hne : ∀ o ∈ os, o.cases ≠ []) (hlen : os.length ≠ 1) :
    reflectCallOut? B E path (.funName fn ts' es xs) positions srcs os = none := by
  unfold reflectCallOut?
  simp only [reflectOuts, ht, hs]
  rw [reflectCombine_none_of_length (by simpa using hne)]
  · rfl
  · intro vs hvs
    simp only [List.length_map] at hvs
    exact ReflectTermEnv.funCall?_none_of_length hs (by rw [hvs]; exact hlen)

/-- `String.matches` でない組込みの関数の項は、値が一つでなければ作れない。 -/
theorem ReflectTermEnv.primCallObserved?_none_of_length {E : ReflectTermEnv} {b : PrimName} {ts' : List Ty}
    {positions : List Nat} {srcs : List Expr} {ys : List (Term × ErasedTy)} (hm : b ≠ "String.matches")
    (hl : ys.length ≠ 1) : E.primCallObserved? b ts' positions srcs ys = none := by
  have hw : reflectWidenTerm? positions ys = none := by
    unfold reflectWidenTerm?
    split
    · exact absurd rfl hl
    · rfl
  have hmeas : reflectMeasureTerm? b ts' positions ys = none := by
    unfold reflectMeasureTerm?
    split
    · exact absurd rfl hl
    · rfl
  have hmb : (b == "String.matches") = false := by simpa using hm
  unfold ReflectTermEnv.primCallObserved?
  split
  · rfl
  split
  · split
    · exact hw
    · rfl
  rw [hmb]
  simp only [Bool.false_eq_true, ↓reduceIte]
  split
  · split
    · rename_i hp
      exact absurd rfl hl
    · rfl
  · exact hmeas

/-- `String.charactersIn` と `String.matches` でない組込みの関数の呼出しの写しは、子が一つでなければ（子の場合の列が
全て空でないとき）失敗する。 -/
theorem reflectCallOut?_prim_none_of_length {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred}
    {b : PrimName} {ts' : List Ty} {es : List Eff} {xs : List RangeIx} {positions : List Nat}
    {srcs : List Expr} {os : List ReflectSlotOut} (hci : b ≠ "String.charactersIn") (hm : b ≠ "String.matches")
    (hne : ∀ o ∈ os, o.cases ≠ []) (hlen : os.length ≠ 1) :
    reflectCallOut? B E path (.primName b ts' es xs) positions srcs os = none := by
  have hcb : (b == "String.charactersIn") = false := by simpa using hci
  unfold reflectCallOut?
  simp only [reflectOuts, hcb, Bool.false_eq_true, ↓reduceIte]
  rw [reflectCombine_none_of_length (by simpa using hne)]
  · rfl
  · intro vs hvs
    simp only [List.length_map] at hvs
    unfold ReflectTermEnv.primCall?
    cases hmv : vs.mapM ReflectValue.observed? with
    | none => rfl
    | some ys =>
      simp only [Option.bind_some]
      rw [ReflectTermEnv.primCallObserved?_none_of_length hm
        (by rw [reflectValues_observed_length vs hmv, hvs]; exact hlen)]
      rfl

/-! ## パイプの呼出しの位置の列を呼ばれる側の仮引数の数で決める段 -/

/-- 右辺が呼出しのパイプの検査（`E_PipeCallDirect`）の、位置の列の条件。 -/
theorem Check.checkExprAt_pipeCallDirect_callOk {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx}
    {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {l f : Expr}
    {labels : List (Option String)} {positions : List Nat} {args : Exprs} {a : Ty} {ε : Eff} {h : Check.Hints}
    {gs : List Check.Guide}
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.pipe l (.call f labels positions args)) a ε
      (.node .E_PipeCallDirect h gs) = true) :
    ∃ t ds, Check.head q rows C Γ path f h 0 = some (t, ds) ∧
      CallOk (List.drop ds.length t.names) (telBinders t - ds.length) true labels positions := by
  rw [Check.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · rename_i l' f' labels' positions' args' gl ga heq
    simp only [Expr.pipe.injEq, Expr.call.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := heq
    split at hc
    · rename_i t ds hh
      simp only [Bool.and_eq_true, Check.allChecks, decide_eq_true_eq] at hc
      exact ⟨t, ds, hh, hc.1⟩
    · cases hc
  · cases hc

/-- 仮引数が一つの関数を右辺の呼出しに置くパイプでは、検査が位置の列を空に決める。 -/
theorem callOk_pipe_one {names : List String} {labels : List (Option String)} {positions : List Nat}
    (h : CallOk names 1 true labels positions) : positions = [] := by
  have hperm := h.2.2.2.1
  simp only [↓reduceIte, List.singleton_append] at hperm
  have := hperm.length_eq
  simp only [List.length_cons, List.length_range] at this
  exact List.eq_nil_of_length_eq_zero (by omega)

/-- 仮引数が一つの名前の関数を右辺の呼出しに置くパイプの言明は、位置の列が空の形の言明から出る。 -/
theorem Expr.MathMeaningAtIn.of_pipeCallArity1 {Obs : MetricObligation → Prop} {cons : ConName → Option ConDecl}
    {ι : SymbolModel} {ts : List Ty} {η : ObservationEnvModel} {Q : CallCond} {B : ReflectBodyEnv} {E : ReflectTermEnv}
    {path : List Pred} {f : FunName} {ts' : List Ty} {es : List Eff} {xs : List RangeIx} {l : Expr}
    {labels : List (Option String)} {positions : List Nat} {args : Exprs} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {fd : FunDecl}
    {ηΓ : ObservationEnvModel}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hfd : q.D.funs f = some fd) (hone : fd.params.length = 1)
    (H : positions = [] →
      Expr.MathMeaningAtIn Obs cons ι ts η Q B (.pipe l (.call (.funName f ts' es xs) labels [] args)) q rows Δ C Γ Φ
        R p E path ηΓ) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.pipe l (.call (.funName f ts' es xs) labels positions args)) q rows Δ C
      Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_pipe B _ _)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  have ho' := ho
  unfold Expr.reflectCases? at ho'
  obtain ⟨gs, hgs, -⟩ := Option.bind_eq_some_iff.mp ho'
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, -⟩
  · rw [hgp] at hu
    subst hu
    rw [Check.checkExprAt.eq_def] at hc
    simp at hc
  · rw [hgp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    obtain ⟨t, ds, hhd, hok⟩ := Check.checkExprAt_pipeCallDirect_callOk hc
    unfold Check.head at hhd
    obtain ⟨rfl, hb⟩ := CheckArguments.head_funName_arity hfd hhd
    simp only [List.length_nil, Nat.sub_zero, hb, hone] at hok
    have hp := callOk_pipe_one hok
    subst hp
    exact H rfl path' _ a ε o ha hg hc ho hObs hcvr

/-- 仮引数が一つの組込みの関数を右辺の呼出しに置くパイプの言明は、位置の列が空の形の言明から出る。 -/
theorem Expr.MathMeaningAtIn.of_pipeCallPrimArity1 {Obs : MetricObligation → Prop} {cons : ConName → Option ConDecl}
    {ι : SymbolModel} {ts : List Ty} {η : ObservationEnvModel} {Q : CallCond} {B : ReflectBodyEnv} {E : ReflectTermEnv}
    {path : List Pred} {b : PrimName} {ts' : List Ty} {es : List Eff} {xs : List RangeIx} {l : Expr}
    {labels : List (Option String)} {positions : List Nat} {args : Exprs} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {sg : PrimSig}
    {ηΓ : ObservationEnvModel}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hsg : q.B.sig b = some sg) (hone : sg.params.length = 1)
    (H : positions = [] →
      Expr.MathMeaningAtIn Obs cons ι ts η Q B (.pipe l (.call (.primName b ts' es xs) labels [] args)) q rows Δ C Γ Φ
        R p E path ηΓ) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.pipe l (.call (.primName b ts' es xs) labels positions args)) q rows Δ C
      Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_pipe B _ _)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  have ho' := ho
  unfold Expr.reflectCases? at ho'
  obtain ⟨gs, hgs, -⟩ := Option.bind_eq_some_iff.mp ho'
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, -⟩
  · rw [hgp] at hu
    subst hu
    rw [Check.checkExprAt.eq_def] at hc
    simp at hc
  · rw [hgp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    obtain ⟨t, ds, hhd, hok⟩ := Check.checkExprAt_pipeCallDirect_callOk hc
    unfold Check.head at hhd
    obtain ⟨rfl, sg', hsg', hb⟩ := CheckArguments.head_primName_arity hhd
    rw [hsg] at hsg'
    cases hsg'
    simp only [List.length_nil, Nat.sub_zero, hb, hone] at hok
    have hp := callOk_pipe_one hok
    subst hp
    exact H rfl path' _ a ε o ha hg hc ho hObs hcvr

/-! ## 仮引数が一つの関数の呼出しの段（位置の列と引数の数を限らない形）

判定の関数・欄の参照・幅を広げる変換の宣言は仮引数を一つ持つので、呼出しの検査が位置の列を `[0]` に、引数を一つに決める
（`Expr.MathMeaningAtIn.of_callArity1`）。この形の段は、一つの引数の形の段から出る。 -/

/-- 形の判定を通る幅を広げる変換の宣言は、仮引数を一つ持つ。 -/
theorem reflectWidenDeclOk_params_length {d : FunDecl} (h : reflectWidenDeclOk d = true) : d.params.length = 1 := by
  simp only [reflectWidenDeclOk, Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 := h.1
  unfold FunDecl.coreParams FunDecl.dictTys at h1
  cases hd : d.dictParams with
  | cons p ps => simp [hd, Ty.sort?] at h1
  | nil =>
    rw [hd] at h1
    have := congrArg List.length h1
    simpa using this

/-- 判定の関数の呼出し。 -/
theorem Expr.MathInv.callTester {Renv : ReflectEnv} (hagree : ∀ q E, Ok q E → ReflectInputsAgree q B E Renv)
    {f : FunName} {c : ConName} {ts' : List Ty} {es : List Eff} {xs : List RangeIx} {labels : List (Option String)}
    {positions : List Nat} {args : Exprs} (htest : B.testerOf f = some c)
    (ih : ∀ e ∈ args.reflectList, Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.call (.funName f ts' es xs) labels positions args) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  obtain ⟨-, cd, -, hfd⟩ := (hagree q E k.ok).testers f c htest
  refine Expr.MathMeaningAtIn.of_callArity1 k.reading k.transport k.subst k.facts hfd rfl (fun e hp ha => ?_)
  subst hp ha
  exact Expr.MathInv.callTester1 hagree htest (ih e (by simp [Exprs.reflectList])) q Δ Γ Φ R p E path ηΓ hs ho k

/-- 欄の参照の関数の呼出し。 -/
theorem Expr.MathInv.callAccessor {Renv : ReflectEnv} {f : FunName} {r : FieldRef} {dn : DataName} {n : Nat}
    {fa : Ty} (hfacts : ∀ q E, Ok q E → AccessorFacts cons B Renv f r dn n fa q E) {ts' : List Ty} {es : List Eff}
    {xs : List RangeIx} {labels : List (Option String)} {positions : List Nat} {args : Exprs}
    (ih : ∀ e ∈ args.reflectList, Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.call (.funName f ts' es xs) labels positions args) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  have F := hfacts q E k.ok
  obtain ⟨-, -, c, cd, kk, cs, -, hfd, -⟩ := F.agree.accessors f r dn n fa F.acc
  refine Expr.MathMeaningAtIn.of_callArity1 k.reading k.transport k.subst k.facts hfd rfl (fun e hp ha => ?_)
  subst hp ha
  exact Expr.MathInv.callAccessor1 hfacts (ih e (by simp [Exprs.reflectList])) q Δ Γ Φ R p E path ηΓ hs ho k

/-- 幅を広げる変換の呼出し。 -/
theorem Expr.MathInv.callWiden {f : FunName}
    (hwd : ∀ q E, Ok q E → ∀ fd, q.D.funs f = some fd → reflectWidenDeclOk fd = true)
    (hdecl : ∀ q E, Ok q E → ∃ fd, q.D.funs f = some fd)
    (htest : B.testerOf f = none) (hsig : ∀ q E, Ok q E → E.sigOf f = none)
    (hacc : ∀ q E, Ok q E → E.accessorOf f = none) {ts' : List Ty} {es : List Eff} {xs : List RangeIx}
    {labels : List (Option String)} {positions : List Nat} {args : Exprs}
    (ih : ∀ e ∈ args.reflectList, Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.call (.funName f ts' es xs) labels positions args) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  obtain ⟨fd, hfd⟩ := hdecl q E k.ok
  refine Expr.MathMeaningAtIn.of_callArity1 k.reading k.transport k.subst k.facts hfd
    (reflectWidenDeclOk_params_length (hwd q E k.ok fd hfd)) (fun e hp ha => ?_)
  subst hp ha
  exact Expr.MathInv.callWiden1 hwd htest hsig hacc (ih e (by simp [Exprs.reflectList])) q Δ Γ Φ R p E path ηΓ hs ho k

/-! ## 組込みの関数の呼出しの段（位置の列と引数の数を限らない形） -/

/-- 写しの断片の判定は、`String.matches` の呼出しの引数の数を二つに決める。 -/
theorem reflectPrimArgsOk_matches_length {positions : List Nat} {srcs : List Expr}
    (h : reflectPrimArgsOk "String.matches" positions srcs = true) : srcs.length = 2 := by
  have h1 : ("String.matches" == "String.charactersIn") = false := by decide
  have h2 : ("String.matches" == "String.matches") = true := by decide
  unfold reflectPrimArgsOk at h
  simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at h
  cases hr : reflectArgsInOrder 2 positions srcs with
  | none => simp [hr] at h
  | some l => exact (reflectArgsInOrder_perm hr).2.1

/-- 写しの扱う組込みの関数のうち `String.charactersIn` と `String.matches` でないものは、結果の種が決まり、仮引数の種は
一つである。 -/
theorem reflectPrimNames_one {b : PrimName} (hb : b ∈ reflectPrimNames) (hci : b ≠ "String.charactersIn")
    (hm : b ≠ "String.matches") :
    (∃ s, reflectPrimResultSlot b = some (.fixed s)) ∧ (reflectPrimParamSorts b).length = 1 := by
  simp only [reflectPrimNames, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hci
    | exact absurd rfl hm
    | exact ⟨⟨_, rfl⟩, by decide⟩

/-- 仮引数が一つの組込みの関数の呼出し（`String.charactersIn` でない、結果の種が決まった関数）。 -/
theorem Expr.MathInv.callPrim (hpa : ∀ q E, Ok q E → ReflectPrimRetAgree q.B) {b : PrimName} {s : «Sort»}
    (hpsig : ∀ q E, Ok q E → ∃ sg, q.B.sig b = some sg)
    (hslot : reflectPrimResultSlot b = some (.fixed s)) (hlen : (reflectPrimParamSorts b).length = 1)
    (hb : b ≠ "String.charactersIn") {ts' : List Ty} {es : List Eff} {xs : List RangeIx}
    {labels : List (Option String)} {positions : List Nat} {args : Exprs}
    (ih : ∀ e ∈ args.reflectList, Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.call (.primName b ts' es xs) labels positions args) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  obtain ⟨sg, hsg⟩ := hpsig q E k.ok
  have hok := hpa q E k.ok b _ sg hslot hsg
  have hone : sg.params.length = 1 := by
    simp only [reflectPrimRetOk, hslot, Bool.and_eq_true, decide_eq_true_eq] at hok
    have := congrArg List.length hok.1
    simpa [hlen] using this
  refine Expr.MathMeaningAtIn.of_callPrimArity1 k.reading k.transport k.subst k.facts hb hsg hone
    (fun e hp ha => ?_)
  subst hp ha
  exact Expr.MathInv.callPrim1 hpa hslot hlen (ih e (by simp [Exprs.reflectList])) q Δ Γ Φ R p E path ηΓ hs ho k

/-- 組込みの関数の呼出し: 呼ぶ組込みの関数で段を選ぶ。写しの扱わない関数は、写しの断片の判定が通らない。 -/
theorem Expr.MathInv.callPrimName (hpa : ∀ q E, Ok q E → ReflectPrimRetAgree q.B)
    (hstr : ∀ q E, Ok q E → ReflectStrAddInputsAgree q)
    (hpsig : ∀ q E, Ok q E → ∀ b ∈ reflectPrimNames, ∃ sg, q.B.sig b = some sg) {b : PrimName} {ts' : List Ty}
    {es : List Eff} {xs : List RangeIx} {labels : List (Option String)} {positions : List Nat} {args : Exprs}
    (ih : ∀ e ∈ args.reflectList, Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.call (.primName b ts' es xs) labels positions args) := by
  by_cases hci : b = "String.charactersIn"
  · subst hci
    exact Expr.MathInv.callCharactersIn hpa ih
  by_cases hm : b = "String.matches"
  · subst hm
    intro q Δ Γ Φ R p E path ηΓ hs ho k
    have ho' := ho
    simp only [Expr.reflectOk, Bool.and_eq_true] at ho'
    have hl := reflectPrimArgsOk_matches_length ho'.1.2
    rcases args with _ | ⟨e1, _ | ⟨e2, _ | ⟨e3, rest⟩⟩⟩
    · simp [Exprs.reflectList] at hl
    · simp [Exprs.reflectList] at hl
    · exact Expr.MathInv.callMatches hpa hstr (ih e1 (by simp [Exprs.reflectList]))
        (ih e2 (by simp [Exprs.reflectList])) q Δ Γ Φ R p E path ηΓ hs ho k
    · simp [Exprs.reflectList] at hl
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  have ho' := ho
  simp only [Expr.reflectOk, Bool.and_eq_true] at ho'
  have hmem : b ∈ reflectPrimNames := by simpa using ho'.1.1
  obtain ⟨⟨s, hslot⟩, hlen⟩ := reflectPrimNames_one hmem hci hm
  exact Expr.MathInv.callPrim hpa (fun q E h => hpsig q E h b hmem) hslot hlen hci ih q Δ Γ Φ R p E path ηΓ hs ho k

end
end Benitoite.Release.Refinement.Surface
