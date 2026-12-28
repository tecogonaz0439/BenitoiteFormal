import Benitoite.Release.Refinement.MathReadingCertificates
import Benitoite.Release.Refinement.MathReadingBodyMeaning
import Benitoite.Release.Refinement.MathReadingCallsCovered
import Benitoite.Release.Refinement.Surface.ReflectTypedSafe
import Benitoite.Release.Refinement.InterpretSubstitution

/-!
# 数学の読みの検査の成功から、本体の写しの場合の列の意味へ（局所の環境と、案内の層と、局所の参照）

本体の写しの場合の列の意味（`ReflectCasesMeaning`）を、数学の読み（`q.reading = .math`）での検査器の成功から導く帰納の
部品を置く。

- 二つの環境を分ける。型付けの文脈 `Γ` の型と事実 `Φ` は局所の環境 `ηΓ`（文脈の番号で読む）で読み、写しの項と guard は
  引数の環境 `η`（関数の仮引数の番号で読む）で読む。二つは局所の列の対応（`ReflectTermEnv.MathLocals`）でつなぐ:
  文脈に型のある位置ごとに、局所の列の同じ位置の項を `η` で読んだ値が `ηΓ` のその位置の値である。
- 包摂の層（`E_Sub`）: 数学の読みで検査した部分型の証明書は、子の型の数学の意味を検査の型の数学の意味へ移す
  （`Check.checkExprAt_sub_math`）。
- 案内の層（`Expr.reflectCases?_mathMeaning_of_peeled`）: 式の写しの場合の列の意味は、層を外した案内で成り立てば全ての
  案内で成り立つ。篩の導入の層（`E_Refine`）は、式が値を持ち、写しの guard が真の場合の値がその値の項の解釈であれば、
  自己をその項に開いた篩の証明（`Pred.interpret_open`）から篩を得る。
- 局所の参照（`Expr.reflectCases?_local_mathMeaning`）: 写しの場合の列の guard が真の場合の値は、局所の環境の
  その位置の値である（`Expr.reflectCases?_local_value`）。その値は検査の型の数学の意味を満たす
  （`Check.checkExprAt_local_mathValue`）。層を外した案内では文脈の位置の型が検査の型であり、包摂の層は上の段で意味を
  移し、篩の導入の層（`E_Refine`）は、自己を局所の変数に開いた篩の証明を数学の読みの事実から得る。
- 式の言明（`Expr.MathMeaningAtIn`）: 一つの入力・文脈・環境・経路について、全ての検査の経路・案内・型で、写しの義務が
  条件 `Obs` を満たす写しの場合の列の意味が成り立つこと（義務の条件は `ReflectSlotOut.ObligationsAll`。条件を置かない
  言明 `Expr.MathMeaningAt` は `Obs` が常に真の場合）。結論は、閉じた型引数 `ts` を代入した検査の型の意味であり、文脈の型の意味も代入した型で読む
  （`ObservationEnvModel.MathCtxSubst`）。多相の本体の意味（`Program.reflectDefsWith_bodyMeaning_of_cases` の前提）がこの形を要る。
  括弧の式（`Expr.MathMeaningAtIn.paren`）は子の式の言明から得る。
- 網羅の前提: 式の言明は、案内に沿った網羅の判定（`Expr.reflectCoveredWith`）が真であることを前提に置く。腕は、親の判定の
  連言から子の判定を取り出して子の言明に渡す。篩の導入と包摂の層は子の案内と同じ判定を持ち
  （`Expr.reflectCoveredWith_refine`・`Expr.reflectCoveredWith_sub`・`Block.reflectCoveredWith_sub`）、判定は入力の宣言と
  形成の入力だけを読む（`reflectCoveredWith_congr_input`。定数の本体の入力でも同じ）。

どれも、まだ本体の意味の言明（`Program.reflectDefsWith_bodyMeaning_of_cases` の前提）にはつないでいない。
-/

namespace Benitoite.Release.Refinement

mutual
  /-- 全ての変数が `P` を満たせば、項の変数の出現は `P` を満たす。 -/
  theorem Term.readVarsIn_all {P : Nat → Prop} (hP : ∀ i, P i) : (t : Term) → t.ReadVarsIn P
    | .var i => by simp only [Term.ReadVarsIn]; exact hP i
    | .field _ a => by simp only [Term.ReadVarsIn]; exact Term.readVarsIn_all hP a
    | .measure _ a => by simp only [Term.ReadVarsIn]; exact Term.readVarsIn_all hP a
    | .neg a => by simp only [Term.ReadVarsIn]; exact Term.readVarsIn_all hP a
    | .scale _ a => by simp only [Term.ReadVarsIn]; exact Term.readVarsIn_all hP a
    | .add a b => by simp only [Term.ReadVarsIn]; exact ⟨Term.readVarsIn_all hP a, Term.readVarsIn_all hP b⟩
    | .listValue xs => by simp only [Term.ReadVarsIn]; exact readVarsInSlots_all hP xs
    | .setValue xs => by simp only [Term.ReadVarsIn]; exact readVarsInSlots_all hP xs
    | .dataValue _ xs => by simp only [Term.ReadVarsIn]; exact readVarsInSlots_all hP xs
    | .mapValue ks vs => by simp only [Term.ReadVarsIn]; exact ⟨readVarsInSlots_all hP ks, readVarsInSlots_all hP vs⟩
    | .app _ sig xs => by simp only [Term.ReadVarsIn]; exact readVarsInArgs_all hP sig.arguments xs
    | .integer _ | .character _ | .float64 _ | .float32 _ | .decimal _ _ | .boolean _ | .unitValue | .string _
    | .bytesValue _ | .targetValue _ _ => by simp [Term.ReadVarsIn]
  theorem readVarsInSlot_all {P : Nat → Prop} (hP : ∀ i, P i) : (x : Option Term) → readVarsInSlot P x
    | none => by simp [readVarsInSlot]
    | some t => by
      unfold readVarsInSlot
      split
      all_goals first | trivial | (rename_i h; cases h; exact Term.readVarsIn_all hP t)
  theorem readVarsInSlots_all {P : Nat → Prop} (hP : ∀ i, P i) : (xs : List (Option Term)) → readVarsInSlots P xs
    | [] => by simp [readVarsInSlots]
    | x :: xs => by
      simp only [readVarsInSlots]
      exact ⟨readVarsInSlot_all hP x, readVarsInSlots_all hP xs⟩
  theorem readVarsInArgs_all {P : Nat → Prop} (hP : ∀ i, P i) :
      (ss : List SortSlot) → (xs : List (Option Term)) → readVarsInArgs P ss xs
    | _, [] => by simp [readVarsInArgs]
    | ss, x :: xs => by
      simp only [readVarsInArgs]
      refine ⟨?_, readVarsInArgs_all hP ss.tail xs⟩
      split
      · exact readVarsInSlot_all hP x
      · cases x with
        | none => simp [readVarsInArg]
        | some t => simp only [readVarsInArg]; exact Term.readVarsIn_all hP t
end

/-- 全ての変数が `P` を満たせば、述語の変数の出現は `P` を満たす。 -/
theorem Pred.readVarsIn_all {P : Nat → Prop} (hP : ∀ i, P i) : (p : Pred) → p.ReadVarsIn P := by
  intro p
  induction p <;> simp only [Pred.ReadVarsIn] <;>
    first | trivial | exact ⟨Term.readVarsIn_all hP _, Term.readVarsIn_all hP _⟩ | exact Term.readVarsIn_all hP _ | (constructor <;> assumption) | assumption

/-- 自己を項 `t` に開いた述語は、自己に `t` の値を置いた環境で読む値になる。 -/
theorem Pred.interpret_open (ι : SymbolModel) (p : Pred) (t : Term) (η : ObservationEnvModel) :
    (p.open t).interpret ι η = p.interpret ι (η.withSelf (t.interpret ι η)) := by
  unfold Pred.open
  rw [Pred.interpret_bind (Pred.readVarsIn_all (fun i => by cases i <;> rfl) p)]
  congr 1
  funext j
  cases j <;> rfl

end Benitoite.Release.Refinement

namespace Benitoite.Release.Refinement.Surface

section
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty}

/-- 写しの局所の列と型付けの文脈の、数学の読みの対応: 文脈に型のある位置ごとに、局所の列の同じ位置に値があり、その型の
sort の位置は文脈の型の位置に等しく、局所の環境 `ηΓ` のその位置の値は、値の項を引数の環境 `η` で読んだ値である（項の
無い値は `none`）。 -/
def ReflectTermEnv.MathLocals (ι : SymbolModel) (η ηΓ : ObservationEnvModel) (Γ : Ctx) (E : ReflectTermEnv) : Prop :=
  ∀ i a, Γ[i]? = some (some a) → ∃ x : Option Term × Ty, E.locals[i]? = some x ∧ x.2.reflectSlot = a.reflectSlot ∧
    ηΓ i = x.1.bind (Term.interpret ι η)

/-- 場合の列の意味は、値の条件について単調である。 -/
theorem ReflectCasesMeaning.mono {Q : CallCond} {M M' : Option Observation → Prop} {cs : List ReflectSlotCase}
    (h : ReflectCasesMeaning ι η Q M cs) (hM : ∀ v, M v → M' v) : ReflectCasesMeaning ι η Q M' cs :=
  ⟨h.1, h.2.1, fun c hc hg => hM _ (h.2.2 c hc hg)⟩

/-- 包摂の層（`E_Sub`）の数学の読みの検査の成功: 子は案内の型 `h.ty 0` で検査され、子の型の数学の意味は検査の型の数学の
意味へ移る（文脈の型の数学の意味と事実 `Φ` が局所の環境で成り立つとき）。 -/
theorem Check.checkExprAt_sub_math {cons : ConName → Option ConDecl} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat}
    {e : Expr} {a : Ty} {ε : Eff} {h : Check.Hints} {g' : Check.Guide} (hr : q.reading = .math)
    (hD : DataTransport cons ι q.D.core) (ha : a.Support (· ∈ q.formation.atoms)) (hh : h.Support q.formation.atoms)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path e a ε (.node .E_Sub h [g']) = true)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    Check.checkExprAt q rows Δ C Γ Φ R p path e (h.ty 0) (h.eff 0) g' = true ∧
      ∀ o, MathMeaning cons ι ηΓ ((h.ty 0).subst ts []) o → MathMeaning cons ι ηΓ (a.subst ts []) o := by
  rw [Check.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true, Check.allChecks] at hc
  refine ⟨hc.2.1, ?_⟩
  have hs := hc.2.2.1
  simp only [Check.subtype, hr] at hs
  exact LeCertificate.checkAs_math_transfer_subst hD (hh.ty 0) ha (hh.le 0) hs hη hΦ

private theorem guideSupport_single_math {s : List Atom} {r : Check.Rule} {h : Check.Hints} {g' : Check.Guide}
    (hs : (Check.Guide.node r h [g']).Support s) : h.Support s ∧ g'.Support s := by
  simp only [Check.Guide.Support, Check.GuidesSupport] at hs
  exact ⟨hs.1, hs.2.1⟩

/-- 局所の参照の式の写しの場合の列: guard が真の場合があり、guard が真の場合の値は、局所の環境のその位置の値である。読む
位置の呼出しの条件は局所の列の条件（`ReflectTermEnv.LocalsCallsAll`）から得る。 -/
theorem Expr.reflectCases?_local_value {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {i : Nat} {g : Check.Guide} {o : ReflectSlotOut} {Γ : Ctx} {t : Ty}
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hL : E.MathLocals ι η ηΓ Γ)
    (hQ : E.LocalsCallsAll ι η Q path) (hp : ∀ x ∈ path, x.interpret ι η = true) (ht : Γ[i]? = some (some t))
    (ho : (Expr.local i).reflectCases? B E path g = some o) :
    ReflectCasesMeaning ι η Q (· = ηΓ i) o.cases := by
  rw [Expr.reflectCases?] at ho
  obtain ⟨x, hx, ho⟩ := Option.bind_eq_some_iff.mp ho
  dsimp only at ho
  split at ho
  · cases ho
    obtain ⟨x', hx', hslot, hval⟩ := hL i t ht
    rw [hx] at hx'
    cases hx'
    refine ⟨reflectTermCases_callsAll (by simp [Pred.CallsAll, Pred.atomCallsAll])
      (fun _ u hu => hQ hp x (List.mem_of_getElem? hx) u hu), ?_⟩
    have hm := reflectTermCases_meaning (ι := ι) (η := η) (M := (· = ηΓ i)) (g := .truth)
      (x := (x.1, x.2.erase)) (fun _ => ⟨hval.symm, fun hb u hu => ?_⟩)
    · exact ⟨hm.1 rfl, hm.2⟩
    · have hb' : x.2.erase = ErasedTy.sort .boolean := by simpa using hb
      have hs : t.sort? = some .boolean := by
        rw [← Ty.reflectSlot_fixed_iff, ← hslot, ← ErasedTy.reflectSlot_erase, hb']
        rfl
      obtain ⟨ob, hob, hobs⟩ := (hη.2 i t ht).subst_observed hs
      rw [hval] at hob
      simp only at hu
      rw [hu, Option.bind_some] at hob
      cases ob <;> simp [Observation.sort] at hobs
      exact ⟨_, hob⟩
  · cases ho

/-- 局所の参照の式の数学の読みの検査が通れば、局所の環境のその位置の値は検査の型の数学の意味を満たす。層を外した案内では
文脈の位置の型が検査の型であり、包摂の層（`E_Sub`）は部分型の証明書で意味を移し、篩の導入の層（`E_Refine`）は篩の証明
（自己を局所の変数に開いた述語）を数学の読みの事実から得る。 -/
theorem Check.checkExprAt_local_mathValue {cons : ConName → Option ConDecl} {i : Nat} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    {path' : List Nat} (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    (g : Check.Guide) → (a : Ty) → (ε : Eff) → a.Support (· ∈ q.formation.atoms) →
    g.Support q.formation.atoms → Check.checkExprAt q rows Δ C Γ Φ R p path' (.local i) a ε g = true →
    (∃ t, Γ[i]? = some (some t)) ∧ MathMeaning cons ι ηΓ (a.subst ts []) (ηΓ i)
  | g, a, ε, ha, hg, hc => by
    rcases Check.Guide.reflectPeel_cases g with he | ⟨r, h, g', hr', hgeq, he⟩
    · obtain ⟨t, ht, rfl⟩ := Check.reflectChecker_local hctx ha he hc
      exact ⟨⟨t, ht⟩, hη.2 i t ht⟩
    · rw [hgeq] at hc hg
      obtain ⟨hh, hg'⟩ := guideSupport_single_math hg
      rcases hr' with rfl | rfl | rfl
      · rw [Check.checkExprAt.eq_def] at hc
        simp only [Bool.and_eq_true, Check.allChecks] at hc
        obtain ⟨_, hc⟩ := hc
        split at hc
        · rename_i v hv
          split at hc
          · rename_i t s ht hs
            simp only [Bool.and_eq_true] at hc
            have hv' : v = .var i := by simpa [Expr.valueOf?] using hv.symm
            subst hv'
            have ht' : t = .var i := by simpa [Val.toTerm?] using ht.symm
            subst ht'
            have heq := (CheckCompare.rawTyEq_spec
              (show (Ty.refined (h.ty 0) (h.pred 0)).Support (· ∈ q.formation.atoms) from hh.ty 0) ha).mp hc.1
            subst heq
            have ih := Check.checkExprAt_local_mathValue hr hD hctx hη hΦ g' (h.ty 0) ε (hh.ty 0) hg' hc.2.1
            have hpf := hc.2.2.2.1
            rw [hr] at hpf
            have hgoal := LogicCertificate.checkAt_math_holds_subst hpf hη hΦ
            rw [Pred.interpret_open_var] at hgoal
            exact ⟨ih.1, MathMeaning.subst_refined_iff.mpr ⟨ih.2, (Pred.interpret_conjuncts _ _).mp hgoal⟩⟩
          · simp at hc
        · simp at hc
      · obtain ⟨hc', htr⟩ := Check.checkExprAt_sub_math hr hD ha hh hc hη hΦ
        have ih := Check.checkExprAt_local_mathValue hr hD hctx hη hΦ g' (h.ty 0) (h.eff 0) (hh.ty 0) hg' hc'
        exact ⟨ih.1, htr _ ih.2⟩
      · rw [Check.checkExprAt.eq_def] at hc
        simp at hc
termination_by g => sizeOf g
decreasing_by
  all_goals simp_wf
  all_goals subst hgeq
  all_goals (try simp)
  all_goals (try omega)

/-- 局所の参照の式の写しの場合の列の意味: 数学の読みの検査が通れば、guard が真の場合があり、guard が真の場合の値は検査の
型の数学の意味（局所の環境で読む）を満たす。 -/
theorem Expr.reflectCases?_local_mathMeaning {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {i : Nat} {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx}
    {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path' : List Nat} {g : Check.Guide}
    {a : Ty} {ε : Eff} {o : ReflectSlotOut} (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hL : E.MathLocals ι η ηΓ Γ) (hQ : E.LocalsCallsAll ι η Q path) (hp : ∀ x ∈ path, x.interpret ι η = true)
    (ha : a.Support (· ∈ q.formation.atoms)) (hg : g.Support q.formation.atoms)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path' (.local i) a ε g = true)
    (ho : (Expr.local i).reflectCases? B E path g = some o) :
    ReflectCasesMeaning ι η Q (MathMeaning cons ι ηΓ (a.subst ts [])) o.cases := by
  obtain ⟨⟨t, ht⟩, hm⟩ := Check.checkExprAt_local_mathValue hr hD hctx hη hΦ g a ε ha hg hc
  exact (Expr.reflectCases?_local_value hη hL hQ hp ht ho).mono fun v hv => hv ▸ hm

/-- 写しの義務が全て `Obs` を満たす。義務が列 `ds` にあること（`ReflectSlotOut.ObligationsIn ds`）は、
`Obs := fun ob => ob.eraseRanges ∈ ds` の場合である。 -/
def ReflectSlotOut.ObligationsAll (Obs : MetricObligation → Prop) (o : ReflectSlotOut) : Prop :=
  ∀ ob ∈ o.obligations, Obs ob

/-- 義務の列が含まれる写しへ、義務の条件を下ろす。 -/
theorem ReflectSlotOut.ObligationsAll.of_sub {Obs : MetricObligation → Prop} {o₁ o₂ : ReflectSlotOut}
    (hsub : ∀ ob ∈ o₁.obligations, ob ∈ o₂.obligations) (h : o₂.ObligationsAll Obs) : o₁.ObligationsAll Obs :=
  fun ob hm => h ob (hsub ob hm)

/-- 写しの列の義務を連ねた列が含まれる写しから、列の各要素へ義務の条件を下ろす。 -/
theorem ReflectSlotOut.ObligationsAll.of_flatMap {Obs : MetricObligation → Prop} {os : List ReflectSlotOut}
    {o : ReflectSlotOut} (hsub : ∀ ob ∈ os.flatMap (·.obligations), ob ∈ o.obligations) (h : o.ObligationsAll Obs) :
    ∀ o' ∈ os, o'.ObligationsAll Obs :=
  fun o' ho' ob hob => h ob (hsub ob (List.mem_flatMap.mpr ⟨o', ho', hob⟩))

/-- 義務の条件が常に真なら、どの写しの義務も条件を満たす。 -/
theorem ReflectSlotOut.ObligationsAll.true (o : ReflectSlotOut) : o.ObligationsAll (fun _ => True) :=
  fun _ _ => trivial

/-- 網羅の判定は、入力の宣言の表と形成の入力だけを読む（証明の上限などを替えた入力でも同じ）。 -/
theorem reflectCoveredWith_congr_input {q q' : Check.Input} (hD : q'.D = q.D) (hf : q'.formation = q.formation) :
    (∀ e g, Expr.reflectCoveredWith q' e g = Expr.reflectCoveredWith q e g) ∧
    (∀ a g, Arms.reflectCoveredWith q' a g = Arms.reflectCoveredWith q a g) ∧
    (∀ b g, Block.reflectCoveredWith q' b g = Block.reflectCoveredWith q b g) ∧
    (∀ es sk g, Exprs.reflectCoveredSkip q' es sk g = Exprs.reflectCoveredSkip q es sk g) ∧
    (∀ es g, Exprs.reflectCoveredWith q' es g = Exprs.reflectCoveredWith q es g) := by
  have hm : ∀ (arms : Arms) t, arms.reflectMatchCovered q' t = arms.reflectMatchCovered q t := by
    intro arms t; simp [Arms.reflectMatchCovered, Check.exhaustive, hD, hf]
  have hb : ∀ (p : Pattern) t, p.reflectBindingCovered q' t = p.reflectBindingCovered q t := by
    intro p t; simp [Pattern.reflectBindingCovered, Check.exhaustive, hD, hf]
  apply Expr.reflectCoveredWith.mutual_induct
    (motive_1 := fun e g => Expr.reflectCoveredWith q' e g = Expr.reflectCoveredWith q e g)
    (motive_2 := fun a g => Arms.reflectCoveredWith q' a g = Arms.reflectCoveredWith q a g)
    (motive_3 := fun b g => Block.reflectCoveredWith q' b g = Block.reflectCoveredWith q b g)
    (motive_4 := fun es sk g => Exprs.reflectCoveredSkip q' es sk g = Exprs.reflectCoveredSkip q es sk g)
    (motive_5 := fun es g => Exprs.reflectCoveredWith q' es g = Exprs.reflectCoveredWith q es g)
  all_goals intros
  all_goals first
    | rfl
    | (simp only [Block.reflectCoveredWith, *]; done)
    | (simp only [Arms.reflectCoveredWith, *]; done)
    | (simp only [Exprs.reflectCoveredWith, *]; done)
    | (simp only [Exprs.reflectCoveredSkip, *]; done)
    | (unfold Expr.reflectCoveredWith; dsimp only; simp only [*]; done)
    | (unfold Expr.reflectCoveredWith; dsimp only; split <;> split <;> first | rfl | (simp only [*]; done) | (exfalso; simp_all; done))
    | (unfold Expr.reflectCoveredWith; split <;> first | rfl | (exfalso; simp_all; done))

/-- 定数の本体の検査の入力（証明の上限だけを替えた入力）でも、式の網羅の判定は同じである。 -/
theorem Expr.reflectCoveredWith_forConstant (q : Check.Input) (path : List Nat) (e : Expr) (g : Check.Guide) :
    e.reflectCoveredWith (q.forConstant path) g = e.reflectCoveredWith q g :=
  (reflectCoveredWith_congr_input (q := q) (q' := q.forConstant path) rfl rfl).1 e g

/-- 包摂の層（`B_Sub`）のブロックの網羅の判定は、子の案内の判定である。 -/
theorem Block.reflectCoveredWith_sub {q : Check.Input} (b : Block) (hs : Check.Hints) (g' : Check.Guide) :
    b.reflectCoveredWith q (.node .B_Sub hs [g']) = b.reflectCoveredWith q g' := by
  cases b <;> simp [Block.reflectCoveredWith]

/-- 親の網羅の判定 `hcvr` を展開し、連言の成分から子の網羅の判定を取り出す（腕の証明で子の言明を当てる所で使う）。
角括弧の中の等式は、引数の評価の有無と飛ばす引数の列を簡約するために足す。 -/
syntax "reflect_cov_child" (" [" Lean.Parser.Tactic.simpArg,* "]")? : tactic

set_option hygiene false in
macro_rules
  | `(tactic| reflect_cov_child) => `(tactic| (
      simp only [Expr.reflectCoveredWith, Block.reflectCoveredWith, Exprs.reflectCoveredWith,
        Exprs.reflectCoveredSkip, Arms.reflectCoveredWith, Bool.and_eq_true] at hcvr
      first
        | exact hcvr | exact hcvr.1 | exact hcvr.2 | exact hcvr.1.1 | exact hcvr.1.2 | exact hcvr.2.1
        | exact hcvr.2.2 | exact hcvr.1.1.1 | exact hcvr.1.1.2 | exact hcvr.1.2.1 | exact hcvr.1.2.2
        | exact hcvr.2.1.1 | exact hcvr.2.1.2 | exact hcvr.2.2.1 | exact hcvr.2.2.2))
  | `(tactic| reflect_cov_child [$hs,*]) => `(tactic| (
      simp [Expr.reflectCoveredWith, Block.reflectCoveredWith, Exprs.reflectCoveredWith,
        Exprs.reflectCoveredSkip, Arms.reflectCoveredWith, reflectEvaluatedSkips, reflectPatternSkips,
        Exprs.reflectList, $hs,*] at hcvr
      first
        | exact hcvr | exact hcvr.1 | exact hcvr.2 | exact hcvr.1.1 | exact hcvr.1.2 | exact hcvr.2.1
        | exact hcvr.2.2 | exact hcvr.1.1.1 | exact hcvr.1.1.2 | exact hcvr.1.2.1 | exact hcvr.1.2.2
        | exact hcvr.2.1.1 | exact hcvr.2.1.2 | exact hcvr.2.2.1 | exact hcvr.2.2.2))

/-- 篩の導入の層（`E_Refine`）の式の網羅の判定は、子の案内の判定である。 -/
theorem Expr.reflectCoveredWith_refine {q : Check.Input} (e : Expr) (h : Check.Hints) (g' : Check.Guide) :
    e.reflectCoveredWith q (.node .E_Refine h [g']) = e.reflectCoveredWith q g' := by
  simp [Expr.reflectCoveredWith]

/-- 包摂の層（`E_Sub`）の式の網羅の判定は、子の案内の判定である。 -/
theorem Expr.reflectCoveredWith_sub {q : Check.Input} (e : Expr) (h : Check.Hints) (g' : Check.Guide) :
    e.reflectCoveredWith q (.node .E_Sub h [g']) = e.reflectCoveredWith q g' := by
  simp [Expr.reflectCoveredWith]

/-- 式の写しの場合の列の意味は、層を外した案内（`g.reflectPeel = g`）について成り立てば、全ての案内について成り立つ。
包摂の層（`E_Sub`）は部分型の証明書で意味を移す。篩の導入の層（`E_Refine`）は、式が値（`Expr.valueOf?`）を持ち、
写しの guard が真の場合の値がその値の項の解釈であれば（`hval`）、自己をその項に開いた篩の証明から篩を得る。
`B_Sub` の層では式の検査は通らない。 -/
theorem Expr.reflectCases?_mathMeaning_of_peeled {Obs : MetricObligation → Prop} {cons : ConName → Option ConDecl} {Q : CallCond}
    {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred} {e : Expr} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path' : List Nat}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hread : Expr.ReflectReadsPeeled B e)
    (hval : ∀ v t g o, e.valueOf? = some v → v.toTerm? = some t → e.reflectCases? B E path g = some o →
      ∀ c ∈ o.cases, c.1.interpret ι η = true → c.2.1.bind (Term.interpret ι η) = t.interpret ι ηΓ)
    (hnode : ∀ (g : Check.Guide) (a : Ty) (ε : Eff) (o : ReflectSlotOut), g.reflectPeel = g →
      a.Support (· ∈ q.formation.atoms) → g.Support q.formation.atoms →
      Check.checkExprAt q rows Δ C Γ Φ R p path' e a ε g = true → e.reflectCases? B E path g = some o →
      o.ObligationsAll Obs → e.reflectCoveredWith q g = true →
      ReflectCasesMeaning ι η Q (MathMeaning cons ι ηΓ (a.subst ts [])) o.cases) :
    (g : Check.Guide) → (a : Ty) → (ε : Eff) → (o : ReflectSlotOut) → a.Support (· ∈ q.formation.atoms) →
    g.Support q.formation.atoms → Check.checkExprAt q rows Δ C Γ Φ R p path' e a ε g = true →
    e.reflectCases? B E path g = some o → o.ObligationsAll Obs → e.reflectCoveredWith q g = true →
    ReflectCasesMeaning ι η Q (MathMeaning cons ι ηΓ (a.subst ts [])) o.cases
  | g, a, ε, o, ha, hg, hc, ho, hObs, hcvr => by
    rcases Check.Guide.reflectPeel_cases g with he | ⟨r, h, g', hr', hgeq, he⟩
    · exact hnode g a ε o he ha hg hc ho hObs hcvr
    · have ho' : e.reflectCases? B E path g' = some o := by
        rw [hread, he, ← hread] at ho
        exact ho
      rw [hgeq] at hc hg hcvr
      obtain ⟨hh, hg'⟩ := guideSupport_single_math hg
      rcases hr' with rfl | rfl | rfl
      · have hc0 := hc
        rw [Check.checkExprAt.eq_def] at hc
        simp only [Bool.and_eq_true, Check.allChecks] at hc
        obtain ⟨_, hc⟩ := hc
        split at hc
        · rename_i v hv
          split at hc
          · rename_i t s ht hs
            simp only [Bool.and_eq_true] at hc
            have heq := (CheckCompare.rawTyEq_spec
              (show (Ty.refined (h.ty 0) (h.pred 0)).Support (· ∈ q.formation.atoms) from hh.ty 0) ha).mp hc.1
            subst heq
            have ih := Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ hread hval hnode g' (h.ty 0) ε o
              (hh.ty 0) hg' hc.2.1 ho' hObs (by rwa [Expr.reflectCoveredWith_refine] at hcvr)
            have hpf := hc.2.2.2.1
            rw [hr] at hpf
            have hgoal := LogicCertificate.checkAt_math_holds_subst hpf hη hΦ
            rw [Pred.interpret_open] at hgoal
            have hv' := hval v t _ o hv ht ho
            refine ⟨ih.1, ih.2.1, fun c hc' hgc => ?_⟩
            rw [hv' c hc' hgc]
            refine MathMeaning.subst_refined_iff.mpr ⟨?_, (Pred.interpret_conjuncts _ _).mp hgoal⟩
            rw [← hv' c hc' hgc]
            exact ih.2.2 c hc' hgc
          · simp at hc
        · simp at hc
      · obtain ⟨hc', htr⟩ := Check.checkExprAt_sub_math hr hD ha hh hc hη hΦ
        exact (Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ hread hval hnode g' (h.ty 0) (h.eff 0) o
          (hh.ty 0) hg' hc' ho' hObs (by rwa [Expr.reflectCoveredWith_sub] at hcvr)).mono htr
      · rw [Check.checkExprAt.eq_def] at hc
        simp at hc
termination_by g => sizeOf g
decreasing_by
  all_goals simp_wf
  all_goals subst hgeq
  all_goals (try simp)
  all_goals (try omega)


/-- 式の写しの場合の列の意味の、一つの入力・文脈・環境・経路についての言明: 全ての検査の経路・案内・型・効果について、
数学の読みの検査が通り写しが作れ、写しの義務が全て `Obs` を満たせば、場合の列は検査の型の数学の意味（局所の環境で読む）を
満たす。義務は子の写しから親の写しへ集める（`Surface/ReflectBody.lean`）ので、親の写しの義務の条件は子の写しへ下ろせる。
案内での写しの網羅の判定（`Expr.reflectCoveredWith`。宣言の検査 `Program.reflectCoverageOk` が本体の案内で確かめる）を
前提に置く。子の言明を当てる所では、親の判定から子の判定を出す。
本体の意味の導出では、義務が行の停止の義務の列にあること（`ReflectSlotOut.ObligationsIn`）を `Obs` に入れる。 -/
def Expr.MathMeaningAtIn (Obs : MetricObligation → Prop) (cons : ConName → Option ConDecl) (ι : SymbolModel) (ts : List Ty)
    (η : ObservationEnvModel) (Q : CallCond)
    (B : ReflectBodyEnv) (e : Expr) (q : Check.Input) (rows : List Bool) (Δ : BuilderCtx) (C : TypeCtx) (Γ : Ctx)
    (Φ : List Pred) (R : Option Ty) (p : Position) (E : ReflectTermEnv) (path : List Pred)
    (ηΓ : ObservationEnvModel) : Prop :=
  ∀ (path' : List Nat) (g : Check.Guide) (a : Ty) (ε : Eff) (o : ReflectSlotOut), a.Support (· ∈ q.formation.atoms) →
    g.Support q.formation.atoms → Check.checkExprAt q rows Δ C Γ Φ R p path' e a ε g = true →
    e.reflectCases? B E path g = some o → o.ObligationsAll Obs → e.reflectCoveredWith q g = true →
    ReflectCasesMeaning ι η Q (MathMeaning cons ι ηΓ (a.subst ts [])) o.cases

/-- 義務に条件を置かない言明（`Expr.MathMeaningAtIn` の `Obs` が常に真の場合）。 -/
abbrev Expr.MathMeaningAt (cons : ConName → Option ConDecl) (ι : SymbolModel) (ts : List Ty) (η : ObservationEnvModel)
    (Q : CallCond) (B : ReflectBodyEnv) (e : Expr) (q : Check.Input) (rows : List Bool) (Δ : BuilderCtx) (C : TypeCtx)
    (Γ : Ctx) (Φ : List Pred) (R : Option Ty) (p : Position) (E : ReflectTermEnv) (path : List Pred)
    (ηΓ : ObservationEnvModel) : Prop :=
  Expr.MathMeaningAtIn (fun _ => True) cons ι ts η Q B e q rows Δ C Γ Φ R p E path ηΓ

/-- 括弧の式: 子の式の言明から、括弧の式の言明を得る。値を持つ括弧の式の篩の導入の層は、写しの値の条件（`hval`）で扱う。 -/
theorem Expr.MathMeaningAtIn.paren {Obs : MetricObligation → Prop} {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {x : Expr} {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx}
    {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} (hr : q.reading = .math)
    (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hval : ∀ v t g o, (Expr.paren x).valueOf? = some v → v.toTerm? = some t →
      (Expr.paren x).reflectCases? B E path g = some o →
      ∀ c ∈ o.cases, c.1.interpret ι η = true → c.2.1.bind (Term.interpret ι η) = t.interpret ι ηΓ)
    (ih : Expr.MathMeaningAtIn Obs cons ι ts η Q B x q rows Δ C Γ Φ R p E path ηΓ) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.paren x) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_paren B x) hval ?_
  intro g a ε o hp ha hg hc ho hObs hcvr
  obtain ⟨gs, hgs, hx⟩ := Expr.reflectCases?_paren ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
  · rw [hp] at hu
    subst hu
    rw [Check.checkExprAt.eq_def] at hc
    simp at hc
  · rw [hp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    match gs, hl with
    | [ge], _ =>
      exact ih (Check.child path' 0) ge a ε o ha (guideSupport_single_math hg).2 (Check.reflectChecker_paren (h := hh) (ge := ge) hc) hx hObs
        (by reflect_cov_child)

end


/-! ## 腕の前の名前

写しの義務の条件 `Obs` を言明に置く前の腕の名前。中身は `MathMeaningAtIn` の腕と同じ定理である。 -/

theorem Expr.MathMeaningAt.paren : type_of% @Expr.MathMeaningAtIn.paren := @Expr.MathMeaningAtIn.paren

end Benitoite.Release.Refinement.Surface
