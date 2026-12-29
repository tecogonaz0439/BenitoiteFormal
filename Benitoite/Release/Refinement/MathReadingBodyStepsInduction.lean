import Benitoite.Release.Refinement.MathReadingBodyStepsArityAny

/-! # 本体の帰納法の段: 全ての段を束ねる帰納法

全ての段を束ねる帰納法、表の検査が与える呼ばれる関数の行、右辺の呼出しの写しが失敗するパイプ、右辺の呼出しに置くパイプの段を置く。 -/

namespace Benitoite.Release.Refinement.Surface

section
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}
  {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv} {rows : List Bool} {C : TypeCtx}
  {Rf : ReflectEnv} {Ok : Check.Input → ReflectTermEnv → Prop}

/-! ## 全ての段を束ねる帰納法

本体の構文の帰納法で、写しの断片の判定に通る全ての式・ブロック・腕の列の不変条件を得る。呼出しとパイプの節点の段は、
呼ばれる側の分類で段を選ぶ所なので仮定（`MathStepHyps.call`・`MathStepHyps.pipe`）に置き、ほかの節点は上の段を使う。
呼出しの節点には、節点の式の使う関数の集まり（`Expr.reflectUses`）が `S` に含まれることを渡す。帰納法は、式の使う関数の
集まりが `S` に含まれる式について組み、子の集まりが親の集まりに含まれることを運ぶ（本体の式について `S` を本体の使う
関数の集まりにすれば、呼出しの節点の関数は本体の使う関数である）。断片の外の節点は、写しの断片の判定が通らないので
自明である。 -/

theorem ReflectUses.funs_append (a b : ReflectUses) : (a ++ b).funs = a.funs ++ b.funs := rfl

/-- 式の列の式の使う関数は、列の使う関数に含まれる。 -/
theorem Exprs.reflectUses_mem : (es : Exprs) → ∀ e ∈ es.reflectList, e.reflectUses.funs ⊆ es.reflectUses.funs
  | .nil, e, he => by simp [Exprs.reflectList] at he
  | .cons e' rest, e, he => by
    simp only [Exprs.reflectList, List.mem_cons] at he
    rcases he with rfl | he
    · intro x hx
      simp [Exprs.reflectUses, ReflectUses.funs_append, hx]
    · intro x hx
      have := Exprs.reflectUses_mem rest e he hx
      simp [Exprs.reflectUses, ReflectUses.funs_append, this]

/-- 写しの断片の判定に通らない式の不変条件は自明である。 -/
theorem Expr.MathInv.ofNotOk {e : Expr} (h : ∀ tail, e.reflectOk Rf tail = false) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e := by
  intro q Δ Γ Φ R p E path ηΓ hs ho
  rw [h] at ho
  cases ho

/-- 写しの断片の判定に通らないブロックの不変条件は自明である。 -/
theorem Block.MathInv.ofNotOk {b : Block} (h : ∀ tail, b.reflectOk Rf tail = false) :
    Block.MathInv Obs cons ι ts η Q B rows C Rf Ok b := by
  intro q Δ Γ Φ R p E path ηΓ hs ho
  rw [h] at ho
  cases ho

/-- 全ての段を束ねる帰納法の仮定: 段が `Ok` から読む事実と、呼出しとパイプの節点の段。 -/
structure MathStepHyps (Obs : MetricObligation → Prop) (cons : ConName → Option ConDecl) (ι : SymbolModel)
    (ts : List Ty) (η : ObservationEnvModel) (Q : CallCond) (B : ReflectBodyEnv) (rows : List Bool) (C : TypeCtx)
    (Rf : ReflectEnv) (Ok : Check.Input → ReflectTermEnv → Prop) (S : List FunName) : Prop where
  ops : ∀ q E, Ok q E → ReflectOpMathAgree q
  const : ∀ q E path₀, Ok q E → Ok (q.forConstant path₀) E
  consFacts : ∀ q E, Ok q E → cons = q.D.core.cons ∧ CheckFormation.Input.Sound q.formation q.D.core
  recordUpdate : ∀ q E, Ok q E → E.RecordUpdateConAgree cons
  patterns : ∀ q E, Ok q E → ReflectPatternDeclsAgree q B
  read : ConsFieldsReadable cons
  ctxValue : ∀ x ∈ C, x.kind = .value
  push : ∀ q E te t, Ok q E → Ok q (E.push te t)
  call : ∀ f labels positions args, (Expr.call f labels positions args).reflectUses.funs ⊆ S →
    (∀ e ∈ args.reflectList, Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) →
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.call f labels positions args)
  pipe : ∀ l rhs, (Expr.pipe l rhs).reflectUses.funs ⊆ S → Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok l →
    (∀ f labels positions args, rhs = .call f labels positions args →
      ∀ e ∈ args.reflectList, Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) →
    (∀ c us args, rhs = .conCall c us args → ∀ e ∈ args.reflectList, Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) →
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.pipe l rhs)

/-- 呼出しの節点の段を、呼ばれる側で選ぶ: 名前の関数は `S` の関数のうち写しの環境が分類する関数ごとの段、組込みの関数は
組込みの段を使う。分類されない名前の関数とほかの呼ばれる側は、写しの断片の判定が通らない。 -/
theorem MathStepHyps.call_of_funs {S : List FunName}
    (hfun : ∀ f ∈ S, (Rf.reflect f || Rf.accessor f || Rf.tester f || Rf.widening f) = true →
      ∀ (ts' : List Ty) (es : List Eff) (xs : List RangeIx) (labels : List (Option String))
      (positions : List Nat) (args : Exprs), (∀ e ∈ args.reflectList, Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) →
      Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.call (.funName f ts' es xs) labels positions args))
    (hpa : ∀ q E, Ok q E → ReflectPrimRetAgree q.B) (hstr : ∀ q E, Ok q E → ReflectStrAddInputsAgree q)
    (hpsig : ∀ q E, Ok q E → ∀ b ∈ reflectPrimNames, ∃ sg, q.B.sig b = some sg) :
    ∀ f labels positions args, (Expr.call f labels positions args).reflectUses.funs ⊆ S →
      (∀ e ∈ args.reflectList, Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) →
      Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.call f labels positions args) := by
  intro f labels positions args hS ih
  cases f
  case funName g ts' es xs =>
    cases hk : (Rf.reflect g || Rf.accessor g || Rf.tester g || Rf.widening g)
    · exact Expr.MathInv.ofNotOk (fun tail => by simp only [Expr.reflectOk, hk, Bool.false_and])
    · exact hfun g (hS (by simp [Expr.reflectUses, ReflectUses.funs_append])) hk ts' es xs labels positions args ih
  case primName b ts' es xs => exact Expr.MathInv.callPrimName hpa hstr hpsig ih
  all_goals exact Expr.MathInv.ofNotOk (fun tail => rfl)

/-- 写しの断片の判定は、右辺が名前の組込みのパイプで、`String.charactersIn` と `String.matches` を受けない（左辺の一つの
引数では仮引数の数に足りない）。 -/
theorem reflectPrimArgsOk_one_of_two {b : PrimName} {l : Expr} (h : reflectPrimArgsOk b [0] [l] = true) :
    b ≠ "String.charactersIn" ∧ b ≠ "String.matches" := by
  constructor
  · rintro rfl
    simp only [reflectPrimArgsOk, beq_self_eq_true, ↓reduceIte] at h
    cases hr : reflectArgsInOrder 3 [0] [l] with
    | none => simp [hr] at h
    | some o => simpa using (reflectArgsInOrder_perm hr).1
  · rintro rfl
    have h1 : ("String.matches" == "String.charactersIn") = false := by decide
    simp only [reflectPrimArgsOk, h1, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at h
    cases hr : reflectArgsInOrder 2 [0] [l] with
    | none => simp [hr] at h
    | some o => simpa using (reflectArgsInOrder_perm hr).1

/-- 写しの断片の判定は、右辺が `String.matches` の呼出しのパイプの残りの引数を一つに決める。 -/
theorem reflectPrimArgsOk_pipeMatches_length {positions : List Nat} {l : Expr} {srcs : List Expr}
    (h : reflectPrimArgsOk "String.matches" (0 :: positions) (l :: srcs) = true) : srcs.length = 1 := by
  have := reflectPrimArgsOk_matches_length h
  simpa using this

/-- パイプの節点の段を、右辺で選ぶ: 名前の関数は `S` の関数のうち写しの環境が分類する関数ごとの段、組込みの関数は組込みの
段、構成子は構成子の段を使う。仮引数が一つの組込みの関数の呼出しの右辺は、関数ごとの段を仮定に置く。ほかの右辺は写しの
断片の判定が通らない。 -/
theorem MathStepHyps.pipe_of_funs {S : List FunName}
    (hname : ∀ f ∈ S, (Rf.reflect f || Rf.accessor f || Rf.tester f || Rf.widening f) = true →
      ∀ (ts' : List Ty) (es : List Eff) (xs : List RangeIx) (l : Expr), Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok l →
      Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.pipe l (.funName f ts' es xs)))
    (hcall : ∀ f ∈ S, (Rf.reflect f || Rf.accessor f || Rf.tester f || Rf.widening f) = true →
      ∀ (ts' : List Ty) (es : List Eff) (xs : List RangeIx) (labels : List (Option String)) (positions : List Nat)
        (args : Exprs) (l : Expr), Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok l →
      (∀ e ∈ args.reflectList, Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) →
      Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.pipe l (.call (.funName f ts' es xs) labels positions args)))
    (hprimCall : ∀ b, b ∈ reflectPrimNames → b ≠ "String.charactersIn" → b ≠ "String.matches" →
      ∀ (ts' : List Ty) (es : List Eff) (xs : List RangeIx) (labels : List (Option String)) (positions : List Nat)
        (args : Exprs) (l : Expr), Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok l →
      (∀ e ∈ args.reflectList, Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) →
      Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.pipe l (.call (.primName b ts' es xs) labels positions args)))
    (hpa : ∀ q E, Ok q E → ReflectPrimRetAgree q.B) (hstr : ∀ q E, Ok q E → ReflectStrAddInputsAgree q)
    (hcons : ∀ q E, Ok q E → cons = q.D.core.cons ∧ CheckFormation.Input.Sound q.formation q.D.core) :
    ∀ l rhs, (Expr.pipe l rhs).reflectUses.funs ⊆ S → Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok l →
      (∀ f labels positions args, rhs = .call f labels positions args →
        ∀ e ∈ args.reflectList, Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) →
      (∀ c us args, rhs = .conCall c us args → ∀ e ∈ args.reflectList, Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) →
      Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.pipe l rhs) := by
  intro l rhs hS ihl ihc ihk
  cases rhs
  case funName f ts' es xs =>
    cases hk : (Rf.reflect f || Rf.accessor f || Rf.tester f || Rf.widening f)
    · exact Expr.MathInv.ofNotOk (fun tail => by simp only [Expr.reflectOk, hk, Bool.false_and])
    · exact hname f (hS (by simp [Expr.reflectUses, ReflectUses.funs_append])) hk ts' es xs l ihl
  case primName b ts' es xs =>
    intro q Δ Γ Φ R p E path ηΓ hs ho k
    have ho' := ho
    simp only [Expr.reflectOk, Bool.and_eq_true] at ho'
    have hmem : b ∈ reflectPrimNames := by simpa using ho'.1.1
    obtain ⟨hci, hm⟩ := reflectPrimArgsOk_one_of_two ho'.1.2
    obtain ⟨⟨s, hslot⟩, hlen⟩ := reflectPrimNames_one hmem hci hm
    exact Expr.MathInv.pipePrim hpa hslot hlen ihl q Δ Γ Φ R p E path ηΓ hs ho k
  case call f labels positions args =>
    have ih := ihc f labels positions args rfl
    cases f
    case funName g ts' es xs =>
      cases hk : (Rf.reflect g || Rf.accessor g || Rf.tester g || Rf.widening g)
      · exact Expr.MathInv.ofNotOk (fun tail => by simp only [Expr.reflectOk, hk, Bool.false_and])
      · exact hcall g (hS (by simp [Expr.reflectUses, ReflectUses.funs_append])) hk ts' es xs labels positions args l
          ihl ih
    case primName b ts' es xs =>
      by_cases hci : b = "String.charactersIn"
      · subst hci
        exact Expr.MathInv.pipeCallCharactersIn hpa ihl ih
      by_cases hm : b = "String.matches"
      · subst hm
        intro q Δ Γ Φ R p E path ηΓ hs ho k
        have ho' := ho
        simp only [Expr.reflectOk, Bool.and_eq_true] at ho'
        have hl := reflectPrimArgsOk_pipeMatches_length ho'.1.1.2
        rcases args with _ | ⟨e2, _ | ⟨e3, rest⟩⟩
        · simp [Exprs.reflectList] at hl
        · exact Expr.MathInv.pipeCallMatches hpa hstr ihl q Δ Γ Φ R p E path ηΓ hs ho k
        · simp [Exprs.reflectList] at hl
      intro q Δ Γ Φ R p E path ηΓ hs ho k
      have ho' := ho
      simp only [Expr.reflectOk, Bool.and_eq_true] at ho'
      have hmem : b ∈ reflectPrimNames := by simpa using ho'.1.1.1
      exact hprimCall b hmem hci hm ts' es xs labels positions args l ihl ih q Δ Γ Φ R p E path ηΓ hs ho k
    all_goals exact Expr.MathInv.ofNotOk (fun tail => rfl)
  case conCall c us args => exact Expr.MathInv.pipeConCall hcons ihl (ihk c us args rfl)
  case conValue c us names ps => exact Expr.MathInv.pipeConValue hcons ihl
  all_goals exact Expr.MathInv.ofNotOk (fun tail => rfl)

/-! ## 表の検査が与える、呼ばれる `@reflect` の関数の行

実入口の表の検査（`Program.reflectTableOk`）は、`reflectNames` の全ての関数に表の行が
在ることを求める。本体の写しは `@reflect` の関数の呼出しを宣言の型（`Program.reflectCallSig`）で項にするので、呼ばれる側の
行が在ることはこの検査から出す（別の成分の関数の行が作れないプログラムは、型付けと宣言の検査に通っても、表の検査で断る）。 -/

/-- 表の検査に通れば、`reflectNames` の関数は表の行を持つ。 -/
theorem Program.reflectDefs_lookup_of_tableOk {q : Check.Input} {p : Program} {f : FunName}
    (h : p.reflectTableOk q = true) (hf : f ∈ p.reflectNames) : ∃ r, (p.reflectDefs q).lookup f = some r := by
  simp only [Program.reflectTableOk, Bool.and_eq_true, List.all_eq_true] at h
  exact Option.isSome_iff_exists.mp (h.1 f hf)

/-- 表の検査に通れば、`@reflect` の宣言の型を持つ関数は表の行を持つ。 -/
theorem Program.reflectDefs_lookup_of_callSig {q : Check.Input} {p : Program} {f : FunName} {sig : ReflectCallSig}
    (h : p.reflectTableOk q = true) (hs : p.reflectCallSig f = some sig) : ∃ r, (p.reflectDefs q).lookup f = some r := by
  refine Program.reflectDefs_lookup_of_tableOk h ?_
  unfold Program.reflectCallSig at hs
  split at hs
  · split at hs
    · rename_i hr
      simp only [Program.isReflectFun, Bool.and_eq_true, List.contains_iff_mem] at hr
      exact hr.1
    · cases hs
  · cases hs

/-! ## 右辺の呼出しの写しが失敗するパイプ

右辺の呼出しの節点の写しが、子の場合の列が全て空でなく子の数が左辺と残りの引数の数の和のときに失敗すれば、パイプの言明は
自明に成り立つ（写しが成功する案内が無い）。子の場合の列が空でないことは、左辺と各引数の言明から出す。 -/

theorem ListForall₂.exists_of_mem_left {α β : Type} {R : α → β → Prop} :
    {xs : List α} → {ys : List β} → ListForall₂ R xs ys → ∀ x ∈ xs, ∃ y, R x y
  | [], _, .nil, _, hx => by cases hx
  | _ :: _, _ :: _, .cons hr hrest, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, hr⟩
    · exact ListForall₂.exists_of_mem_left hrest x hx

/-- 右辺の呼出しの節点の写しが失敗する形のパイプの言明。呼ばれる側は `String.matches` でない。 -/
theorem Expr.MathMeaningAtIn.pipeCall_of_outNone {Obs : MetricObligation → Prop} {cons : ConName → Option ConDecl}
    {ι : SymbolModel} {ts : List Ty} {η : ObservationEnvModel} {Q : CallCond} {B : ReflectBodyEnv} {E : ReflectTermEnv}
    {path : List Pred} {f l : Expr} {labels : List (Option String)} {positions : List Nat} {args : Exprs}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {ηΓ : ObservationEnvModel}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hnm : ∀ b ts' es xs, f = .primName b ts' es xs → b ≠ "String.matches")
    (hnone : ∀ os : List ReflectSlotOut, (∀ o ∈ os, o.cases ≠ []) → os.length = args.reflectList.length + 1 →
      reflectCallOut? B E path f (0 :: positions) (l :: args.reflectList) os = none)
    (ihl : Expr.MathMeaningAtIn Obs cons ι ts η Q B l q rows Δ C Γ Φ R .other E path ηΓ)
    (ih : ∀ e ∈ args.reflectList, Expr.MathMeaningAtIn Obs cons ι ts η Q B e q rows Δ C Γ Φ R .other E path ηΓ) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.pipe l (.call f labels positions args)) q rows Δ C Γ Φ R p E path ηΓ := by
  have hpl : ∀ (ps : List Nat) (ss : List Expr), reflectArgPlans f ps ss = ss.map fun _ => .translate := by
    intro ps ss
    unfold reflectArgPlans
    split
    · rename_i b _ _ _
      have hb : (b == "String.matches") = false := by simpa using hnm b _ _ _ rfl
      simp [hb]
    · rfl
  have hsk : ∀ (ps : List Nat) (ss : List Expr), ∀ b ∈ reflectPatternSkips f ps ss, b = false := by
    intro ps ss b hb
    unfold reflectPatternSkips at hb
    split at hb
    · rename_i b' _ _ _
      have hb' : (b' == "String.matches") = false := by simpa using hnm b' _ _ _ rfl
      simp only [hb', Bool.false_eq_true, ↓reduceIte, List.mem_map] at hb
      obtain ⟨_, -, rfl⟩ := hb
      rfl
    · simp only [List.mem_map] at hb
      obtain ⟨_, -, rfl⟩ := hb
      rfl
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_pipe B _ _)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨ol, hol, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨os, hos, hout⟩ := Option.bind_eq_some_iff.mp ho
  rw [hpl, Exprs.reflectCasesList?_translate_plans args _ (fun pl hpl' => by
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp hpl'
    rfl)] at hos
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, -⟩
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
    obtain ⟨gl, ga, t, ds, rfl, -, hcl, hty, -, -⟩ := Check.checkExprAt_pipeCallDirect_vals hc
    have hcov2 : Expr.reflectCoveredWith q l gl = true ∧ Exprs.reflectCoveredWith q args ga = true := by
      simp only [Expr.reflectCoveredWith, Bool.and_eq_true] at hcvr
      rwa [Exprs.reflectCoveredSkip_of_false args _ ga (hsk _ _)] at hcvr
    have hgl : gl.Support q.formation.atoms := by
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      exact hg.2.1
    have hga : ga.Support q.formation.atoms := by
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      exact hg.2.2.1
    simp only [reflectChild, List.getElem?_cons_zero, Option.getD_some, List.getElem?_cons_succ] at hol hos
    have hml := ihl (Check.child path' 0) gl (hh.ty 0) ε ol (hhs.ty 0) hgl hcl hol
      (hObs.of_sub (reflectCallOut?_obligations_sub hout ol (by simp))) hcov2.1
    have htys : ∀ a ∈ hh.tys 0, a.Support (· ∈ q.formation.atoms) := Ty.SupportList.iff.mp (hhs.tys 0)
    have hall := Exprs.reflectCasesList?_types_mathMeaning args ih (Check.child path' 1) (hh.tys 0) ε ga os
      htys hga hty hos (fun o' ho' => hObs.of_sub (reflectCallOut?_obligations_sub hout o' (by simp [ho'])))
      hcov2.2
    have hne : ∀ o' ∈ ol :: os, o'.cases ≠ [] := by
      intro o' ho'
      rcases List.mem_cons.mp ho' with rfl | ho'
      · exact hml.ne_nil
      · obtain ⟨_, hm⟩ := ListForall₂.exists_of_mem_left hall o' ho'
        exact hm.ne_nil
    have hlen : (ol :: os).length = args.reflectList.length + 1 := by
      simp [Exprs.reflectCasesList?_length args [] ga os hos]
    rw [hnone (ol :: os) hne hlen] at hout
    cases hout

/-! ## 仮引数が一つの関数を右辺の呼出しに置くパイプの段（位置の列と残りの引数を限らない形）

検査が位置の列を空に決め（`Expr.MathMeaningAtIn.of_pipeCallArity1`・`of_pipeCallPrimArity1`）、残りの引数が空なら既存の
段を使い、空でなければ右辺の呼出しの写しが失敗する（`Expr.MathMeaningAtIn.pipeCall_of_outNone`）。 -/

/-- 右辺が判定の関数の呼出しのパイプ。 -/
theorem Expr.MathInv.pipeCallTesterAny {Renv : ReflectEnv} (hagree : ∀ q E, Ok q E → ReflectInputsAgree q B E Renv)
    {f : FunName} {c : ConName} {ts' : List Ty} {es : List Eff} {xs : List RangeIx} {l : Expr}
    {labels : List (Option String)} {positions : List Nat} {args : Exprs} (htest : B.testerOf f = some c)
    (ihl : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok l)
    (ih : ∀ e ∈ args.reflectList, Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.pipe l (.call (.funName f ts' es xs) labels positions args)) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  obtain ⟨hsig, cd, -, hfd⟩ := (hagree q E k.ok).testers f c htest
  have ho' := ho
  simp only [Expr.reflectOk, Bool.and_eq_true] at ho'
  have hargs := Expr.MathInv.mem_other (Δ := Δ) ih hs.2.2 ho'.2 k
  have hl := ihl q Δ Γ Φ R .other E path ηΓ hs.1 ho'.1.2 k
  refine Expr.MathMeaningAtIn.of_pipeCallArity1 k.reading k.transport k.subst k.facts hfd rfl (fun hp => ?_)
  subst hp
  cases args with
  | nil => exact Expr.MathInv.pipeCallTester hagree htest ihl q Δ Γ Φ R p E path ηΓ hs ho k
  | cons e rest =>
    exact Expr.MathMeaningAtIn.pipeCall_of_outNone k.reading k.transport k.subst k.facts
      (fun _ _ _ _ h => by cases h)
      (fun os hne hlen => reflectCallOut?_tester_none_of_length htest hsig hne
        (by rw [hlen]; simp [Exprs.reflectList])) hl hargs

/-- 右辺が欄の参照の関数の呼出しのパイプ。 -/
theorem Expr.MathInv.pipeCallAccessorAny {Renv : ReflectEnv} {f : FunName} {r : FieldRef} {dn : DataName} {n : Nat}
    {fa : Ty} (hfacts : ∀ q E, Ok q E → AccessorFacts cons B Renv f r dn n fa q E) {ts' : List Ty} {es : List Eff}
    {xs : List RangeIx} {l : Expr} {labels : List (Option String)} {positions : List Nat} {args : Exprs}
    (ihl : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok l)
    (ih : ∀ e ∈ args.reflectList, Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.pipe l (.call (.funName f ts' es xs) labels positions args)) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  have F := hfacts q E k.ok
  obtain ⟨hsig, htest, c, cd, kk, cs, -, hfd, -⟩ := F.agree.accessors f r dn n fa F.acc
  have ho' := ho
  simp only [Expr.reflectOk, Bool.and_eq_true] at ho'
  have hargs := Expr.MathInv.mem_other (Δ := Δ) ih hs.2.2 ho'.2 k
  have hl := ihl q Δ Γ Φ R .other E path ηΓ hs.1 ho'.1.2 k
  refine Expr.MathMeaningAtIn.of_pipeCallArity1 k.reading k.transport k.subst k.facts hfd rfl (fun hp => ?_)
  subst hp
  cases args with
  | nil => exact Expr.MathInv.pipeCallAccessor hfacts ihl q Δ Γ Φ R p E path ηΓ hs ho k
  | cons e rest =>
    exact Expr.MathMeaningAtIn.pipeCall_of_outNone k.reading k.transport k.subst k.facts
      (fun _ _ _ _ h => by cases h)
      (fun os hne hlen => reflectCallOut?_funCall_none_of_length htest hsig hne
        (by rw [hlen]; simp [Exprs.reflectList])) hl hargs

/-- 右辺が幅を広げる変換の呼出しのパイプ。 -/
theorem Expr.MathInv.pipeCallWidenAny {f : FunName}
    (hwd : ∀ q E, Ok q E → ∀ fd, q.D.funs f = some fd → reflectWidenDeclOk fd = true)
    (hdecl : ∀ q E, Ok q E → ∃ fd, q.D.funs f = some fd)
    (htest : B.testerOf f = none) (hsig : ∀ q E, Ok q E → E.sigOf f = none)
    (hacc : ∀ q E, Ok q E → E.accessorOf f = none) {ts' : List Ty} {es : List Eff} {xs : List RangeIx} {l : Expr}
    {labels : List (Option String)} {positions : List Nat} {args : Exprs}
    (ihl : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok l)
    (ih : ∀ e ∈ args.reflectList, Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.pipe l (.call (.funName f ts' es xs) labels positions args)) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  obtain ⟨fd, hfd⟩ := hdecl q E k.ok
  have ho' := ho
  simp only [Expr.reflectOk, Bool.and_eq_true] at ho'
  have hargs := Expr.MathInv.mem_other (Δ := Δ) ih hs.2.2 ho'.2 k
  have hl := ihl q Δ Γ Φ R .other E path ηΓ hs.1 ho'.1.2 k
  refine Expr.MathMeaningAtIn.of_pipeCallArity1 k.reading k.transport k.subst k.facts hfd
    (reflectWidenDeclOk_params_length (hwd q E k.ok fd hfd)) (fun hp => ?_)
  subst hp
  cases args with
  | nil => exact Expr.MathInv.pipeCallWiden hwd htest hsig hacc ihl q Δ Γ Φ R p E path ηΓ hs ho k
  | cons e rest =>
    exact Expr.MathMeaningAtIn.pipeCall_of_outNone k.reading k.transport k.subst k.facts
      (fun _ _ _ _ h => by cases h)
      (fun os hne hlen => reflectCallOut?_funCall_none_of_length htest (hsig q E k.ok) hne
        (by rw [hlen]; simp [Exprs.reflectList])) hl hargs

/-- 右辺が仮引数が一つの組込みの関数（`String.charactersIn` と `String.matches` でない）の呼出しのパイプ。 -/
theorem Expr.MathInv.pipeCallPrimAny (hpa : ∀ q E, Ok q E → ReflectPrimRetAgree q.B) {b : PrimName} {s : «Sort»}
    (hpsig : ∀ q E, Ok q E → ∃ sg, q.B.sig b = some sg)
    (hslot : reflectPrimResultSlot b = some (.fixed s)) (hlen : (reflectPrimParamSorts b).length = 1)
    (hci : b ≠ "String.charactersIn") (hm : b ≠ "String.matches") {ts' : List Ty} {es : List Eff} {xs : List RangeIx}
    {l : Expr} {labels : List (Option String)} {positions : List Nat} {args : Exprs}
    (ihl : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok l)
    (ih : ∀ e ∈ args.reflectList, Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.pipe l (.call (.primName b ts' es xs) labels positions args)) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  obtain ⟨sg, hsg⟩ := hpsig q E k.ok
  have hok := hpa q E k.ok b _ sg hslot hsg
  have hone : sg.params.length = 1 := by
    simp only [reflectPrimRetOk, hslot, Bool.and_eq_true, decide_eq_true_eq] at hok
    have := congrArg List.length hok.1
    simpa [hlen] using this
  have hmb : (b == "String.matches") = false := by simpa using hm
  have ho' := ho
  simp only [Expr.reflectOk, Bool.and_eq_true, hmb, Bool.false_eq_true, ↓reduceIte] at ho'
  have hargs := Expr.MathInv.mem_other (Δ := Δ) ih hs.2.2 ho'.2 k
  have hl := ihl q Δ Γ Φ R .other E path ηΓ hs.1 ho'.1.2 k
  refine Expr.MathMeaningAtIn.of_pipeCallPrimArity1 k.reading k.transport k.subst k.facts hsg hone (fun hp => ?_)
  subst hp
  cases args with
  | nil => exact Expr.MathInv.pipeCallPrim hpa hslot hlen ihl q Δ Γ Φ R p E path ηΓ hs ho k
  | cons e rest =>
    exact Expr.MathMeaningAtIn.pipeCall_of_outNone k.reading k.transport k.subst k.facts
      (fun _ _ _ _ h => by cases h; exact hm)
      (fun os hne hlen => reflectCallOut?_prim_none_of_length hci hm hne
        (by rw [hlen]; simp [Exprs.reflectList])) hl hargs

/-- パイプの節点の段を右辺で選ぶ段（仮引数が一つの組込みの関数を右辺の呼出しに置く形も、組込みの段で済ます）。 -/
theorem MathStepHyps.pipe_of_funs_prims {S : List FunName}
    (hname : ∀ f ∈ S, (Rf.reflect f || Rf.accessor f || Rf.tester f || Rf.widening f) = true →
      ∀ (ts' : List Ty) (es : List Eff) (xs : List RangeIx) (l : Expr), Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok l →
      Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.pipe l (.funName f ts' es xs)))
    (hcall : ∀ f ∈ S, (Rf.reflect f || Rf.accessor f || Rf.tester f || Rf.widening f) = true →
      ∀ (ts' : List Ty) (es : List Eff) (xs : List RangeIx) (labels : List (Option String)) (positions : List Nat)
        (args : Exprs) (l : Expr), Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok l →
      (∀ e ∈ args.reflectList, Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) →
      Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.pipe l (.call (.funName f ts' es xs) labels positions args)))
    (hpa : ∀ q E, Ok q E → ReflectPrimRetAgree q.B) (hstr : ∀ q E, Ok q E → ReflectStrAddInputsAgree q)
    (hcons : ∀ q E, Ok q E → cons = q.D.core.cons ∧ CheckFormation.Input.Sound q.formation q.D.core)
    (hpsig : ∀ q E, Ok q E → ∀ b ∈ reflectPrimNames, ∃ sg, q.B.sig b = some sg) :
    ∀ l rhs, (Expr.pipe l rhs).reflectUses.funs ⊆ S → Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok l →
      (∀ f labels positions args, rhs = .call f labels positions args →
        ∀ e ∈ args.reflectList, Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) →
      (∀ c us args, rhs = .conCall c us args → ∀ e ∈ args.reflectList, Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) →
      Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.pipe l rhs) :=
  MathStepHyps.pipe_of_funs hname hcall
    (fun b hmem hci hm _ _ _ _ _ _ _ ihl ih => by
      obtain ⟨⟨s, hslot⟩, hlen⟩ := reflectPrimNames_one hmem hci hm
      exact Expr.MathInv.pipeCallPrimAny hpa (fun q E h => hpsig q E h b hmem) hslot hlen hci hm ihl ih)
    hpa hstr hcons

end
end Benitoite.Release.Refinement.Surface
