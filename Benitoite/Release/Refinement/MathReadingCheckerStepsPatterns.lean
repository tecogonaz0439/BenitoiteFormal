import Benitoite.Release.Refinement.MathReadingCheckerStepsLiterals

/-! # 検査器について抽象した数学の読みの段: 引数の無い構成子とパターンの段（検査器の版）

検査器の組 `ReflectChecker` について抽象した数学の読みの段のうち、引数の無い構成子とパターンの段を置く。 -/

namespace Benitoite.Release.Refinement.Surface

/-- 引数の無い構成子（`E_NullCon`）: 検査が通り写しが作れれば、場合の列は、型引数を代入した検査の型の数学の意味を満たす。
構成子の表を入力の宣言の表に取り（`hcons`）、型引数の支持（`Check.ExprSupport`。写しの型付けの言明と同じ前提）を置く（`Expr.MathMeaningAtIn.nullCon` の検査器の版）。 -/
theorem Expr.MathMeaningAtInK.nullCon {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    (hN : K.MathNullConSpec) {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty}
    {Obs : MetricObligation → Prop} {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {c : ConName} {us : List Ty} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : cons = q.D.core.cons)
    (hes : Check.ExprSupport q (.nullCon c us))
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    Expr.MathMeaningAtInK K Obs cons ι ts η Q B (.nullCon c us) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path' g a ε o ha hg hc ho _ _
  have hm := ReflectChecker.nullCon_mathValue hK hS hN hr hD hcons hes hη hΦ g a ε ha hg hc
  simp only [Expr.reflectCases?] at ho
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp ho
  unfold ReflectTermEnv.con? at hx
  obtain ⟨⟨d, n, fields⟩, hcf, hx⟩ := Option.bind_eq_some_iff.mp hx
  dsimp only at hx
  split at hx
  · obtain ⟨want, _, hx⟩ := Option.bind_eq_some_iff.mp hx
    split at hx
    · cases hx
      have h := reflectTermCases_meaning (ι := ι) (η := η) (M := MathMeaning cons ι ηΓ (a.subst ts [])) (g := .truth)
        (x := (some (.dataValue c []), .data d (.ofList (us.map Ty.erase))))
        (fun _ => ⟨by simpa [Term.interpret, interpretSlots] using hm, fun hb => by simp at hb⟩)
      have hcalls : ReflectCasesCallsAll ι η Q
          (reflectTermCases .truth (some (.dataValue c []), .data d (.ofList (us.map Ty.erase)))) :=
        reflectTermCases_callsAll (by simp [Pred.CallsAll, Pred.atomCallsAll]) (fun _ u hu => by
          simp only [Option.some.injEq] at hu
          subst hu
          simp [Term.CallsAll, Term.SlotsCallsAll])
      exact ⟨hcalls, h.1 rfl, h.2⟩
    · cases hx
  · cases hx

/-- パターンの束縛の規則の数学の読みの事実: パターンで終わるブロック（`B_LastPat`）とパターンの束縛（`B_BindPat`）の成功は、
パターンの束縛の型の列があること、パターンの妥当、網羅の判定、子の検査を含む。 -/
structure ReflectChecker.MathPatSpec (K : ReflectChecker) : Prop where
  lastPat : ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred}
    {R : Option Ty} {p : Position} {path : List Nat} {x : BindKind} {pat : Pattern} {t : Ty} {e : Expr} {a : Ty} {ε : Eff} {hh : Check.Hints} {ge : Check.Guide},
    K.checkBlockAt q rows Δ C Γ Φ R p path (.lastPat x pat t e) a ε (.node .B_LastPat hh [ge]) = true →
    ∃ δ, CheckPatterns.surfacePatTy q.formation q.D pat t = some δ ∧
      CheckCompare.rawTyEq q.formation.atoms (.base .unit) a = true ∧ pat.Valid ∧
      Check.exhaustive q q.D.view t [pat.toCore] = true ∧
      K.checkExprAt q rows Δ C Γ Φ R .other (Check.child path 0) e t ε ge = true
  bindPat : ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred}
    {R : Option Ty} {p : Position} {path : List Nat} {x : BindKind} {pat : Pattern} {t : Ty} {e : Expr} {rest : Block} {a : Ty} {ε : Eff} {hh : Check.Hints} {ge gr : Check.Guide},
    K.checkBlockAt q rows Δ C Γ Φ R p path (.bindPat x pat t e rest) a ε (.node .B_BindPat hh [ge, gr]) = true →
    ∃ δ, CheckPatterns.surfacePatTy q.formation q.D pat t = some δ ∧ pat.Valid ∧
      Check.exhaustive q q.D.view t [pat.toCore] = true ∧
      K.checkExprAt q rows Δ C Γ Φ R .other (Check.child path 0) e t ε ge = true ∧
      K.checkBlockAt q rows (localExtend δ.length Δ) C (bindParams Γ δ) (liftMany δ.length Φ)
        (R.map (Ty.shiftV δ.length 0)) p (Check.child path 1) rest (a.shiftV δ.length 0) (ε.shiftV δ.length 0) gr = true

/-- 閉じた経路の検査器は、パターンの束縛の規則の数学の読みの事実を満たす。 -/
theorem Check.reflectChecker_mathPatSpec : Check.reflectChecker.MathPatSpec where
  lastPat := by
    intro q rows Δ C Γ Φ R p path x pat t e a ε hh ge hc
    change Check.checkBlockAt q rows Δ C Γ Φ R p path (.lastPat x pat t e) a ε (.node .B_LastPat hh [ge]) = true at hc
    rw [Check.checkBlockAt.eq_def] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨_, hc⟩ := hc
    cases hδ : CheckPatterns.surfacePatTy q.formation q.D pat t with
    | none => simp [hδ] at hc
    | some δ =>
      simp only [hδ, Check.allChecks, Bool.and_eq_true, Bool.and_true, decide_eq_true_eq] at hc
      obtain ⟨hua, ⟨-, hvalid, -⟩, hex, -, hce⟩ := hc
      exact ⟨δ, rfl, hua, hvalid, hex, hce⟩
  bindPat := by
    intro q rows Δ C Γ Φ R p path x pat t e rest a ε hh ge gr hc
    change Check.checkBlockAt q rows Δ C Γ Φ R p path (.bindPat x pat t e rest) a ε (.node .B_BindPat hh [ge, gr]) = true at hc
    rw [Check.checkBlockAt.eq_def] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨_, hc⟩ := hc
    cases hδ : CheckPatterns.surfacePatTy q.formation q.D pat t with
    | none => simp [hδ] at hc
    | some δ =>
      simp only [hδ, Check.allChecks, Bool.and_eq_true, Bool.and_true, decide_eq_true_eq] at hc
      obtain ⟨⟨-, hvalid, -⟩, hex, -, hce, hcr, -⟩ := hc
      exact ⟨δ, rfl, hvalid, hex, hce, hcr⟩

/-- 開いた経路の検査器は、パターンの束縛の規則の数学の読みの事実を満たす。 -/
theorem CheckOpen.reflectChecker_mathPatSpec : CheckOpen.reflectChecker.MathPatSpec where
  lastPat := by
    intro q rows Δ C Γ Φ R p path x pat t e a ε hh ge hc
    change CheckOpen.checkBlockAt q rows Δ C Γ Φ R p path (.lastPat x pat t e) a ε (.node .B_LastPat hh [ge]) = true at hc
    rw [CheckOpen.checkBlockAt.eq_def] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨_, hc⟩ := hc
    cases hδ : CheckPatterns.surfacePatTy q.formation q.D pat t with
    | none => simp [hδ] at hc
    | some δ =>
      simp only [hδ, Check.allChecks, Bool.and_eq_true, Bool.and_true, decide_eq_true_eq] at hc
      obtain ⟨hua, ⟨-, hvalid, -⟩, hex, -, hce⟩ := hc
      exact ⟨δ, rfl, hua, hvalid, hex, hce⟩
  bindPat := by
    intro q rows Δ C Γ Φ R p path x pat t e rest a ε hh ge gr hc
    change CheckOpen.checkBlockAt q rows Δ C Γ Φ R p path (.bindPat x pat t e rest) a ε (.node .B_BindPat hh [ge, gr]) = true at hc
    rw [CheckOpen.checkBlockAt.eq_def] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨_, hc⟩ := hc
    cases hδ : CheckPatterns.surfacePatTy q.formation q.D pat t with
    | none => simp [hδ] at hc
    | some δ =>
      simp only [hδ, Check.allChecks, Bool.and_eq_true, Bool.and_true, decide_eq_true_eq] at hc
      obtain ⟨⟨-, hvalid, -⟩, hex, -, hce, hcr, -⟩ := hc
      exact ⟨δ, rfl, hvalid, hex, hce, hcr⟩

set_option maxHeartbeats 2000000 in
open ShapeCov in
/-- パターンで終わるブロック（`B_LastPat`）: 照合する式の言明から、ブロックの言明を得る（検査の型は unit）。場合の列は、
照合する式の場合ごとに、その guard と照合の条件の連言を guard とする unit の値の場合である。網羅は、検査の網羅の判定と
パターンの型付けから得る（`ShapeCov.reflectMatch_covered_of_typing`）。照合する式の型の意味は型引数を代入した型で読むので、
注釈の型の意味へは `MathMeaning.openTypeArgs` で移る。写しの網羅の判定（`Pattern.reflectBindingCovered`）は、言明の網羅の前提から取り出す（`Block.MathMeaningAtIn.lastPat` の検査器の版）。 -/
theorem Block.MathMeaningAtInK.lastPat {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    (hM : K.MathPatSpec) {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty}
    {Obs : MetricObligation → Prop} {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {x : BindKind} {pat : Pattern} {t : Ty} {e : Expr} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : cons = q.D.core.cons)
    (hread : ConsFieldsReadable cons) (hqs : q.formation.Sound q.D.core) (hDp : ReflectPatternDeclsAgree q B)
    (ht : t.Support (· ∈ q.formation.atoms)) (htR : t.ReadPredsAt (fun _ _ => True)) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ihe : Expr.MathMeaningAtInK K Obs cons ι ts η Q B e q rows Δ C Γ Φ R .other E path ηΓ) :
    Block.MathMeaningAtInK K Obs cons ι ts η Q B (.lastPat x pat t e) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Block.reflectCases?_mathMeaning_of_peeledK hK hS hr hD hη hΦ (Block.reflectReadsPeeled_lastPat B x pat t e) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  unfold Block.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨oe, hoe, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
  · rw [hgp] at hu
    subst hu
    rw [hS.unknown.2] at hc
    cases hc
  · rw [hgp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    match gs, hl with
    | [ge], _ =>
      have hcov : pat.reflectBindingCovered q t = true := by
        simp only [Block.reflectCoveredWith, Bool.and_eq_true] at hcvr
        exact hcvr.1
      obtain ⟨δ, hδ, hua, hvalid, hex, hce⟩ := hM.lastPat (hh := hh) (ge := ge) hc
      have hua := (CheckCompare.rawTyEq_spec (by simp [Ty.Support]) ha).mp hua
      subst hua
      have hs : ge.Support q.formation.atoms := by
        simp only [Check.Guide.Support, Check.GuidesSupport] at hg
        exact hg.2.1
      have hm := ihe (Check.child path' 0) ge t ε oe ht hs hce (by simpa [reflectChild] using hoe)
        (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
      refine ⟨fun c hc' => ?_, ?_, fun c hc' _ => ?_⟩
      · obtain ⟨⟨gc, te, ty⟩, hcm, he⟩ := reflectMapM_mem hcs c hc'
        dsimp only at he
        obtain ⟨⟨m, bs⟩, hmm, rfl⟩ := Option.map_eq_some_iff.mp he
        have hcC := hm.1 (gc, te, ty) hcm
        exact ⟨reflectAnd_callsAll hcC.1 (fun hg' => (Pattern.reflectMatch?_callsAll (ι := ι) (η := η) _ pat te t (m, bs)
          (hcC.2 hg') hmm).1), fun _ t' ht' => by cases ht'; simp [Term.CallsAll]⟩
      · obtain ⟨⟨gc, te, ty⟩, hc0m, hgt⟩ := hm.2.1
        obtain ⟨c, hcm, he⟩ := mapM_some_of_mem hcs _ hc0m
        dsimp only at he
        obtain ⟨⟨m, bs⟩, hmm, rfl⟩ := Option.map_eq_some_iff.mp he
        refine ⟨_, hcm, reflectAnd_interpret_of hgt ?_⟩
        exact Pattern.reflectMatch?_single_covered hcons hread hqs hDp ht htR hcov hvalid hδ hex hmm
          (hm.2.2 (gc, te, ty) hc0m hgt)
      · obtain ⟨_, -, he⟩ := reflectMapM_mem hcs c hc'
        dsimp only at he
        obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp he
        simpa [Term.interpret] using (MathMeaning.unit_value (cons := cons) (ι := ι) (ts := ts) (ηΓ := ηΓ))

set_option maxHeartbeats 4000000 in
open ShapeCov in
/-- パターンの束縛（`B_BindPat`）: 束縛する式の言明と、照合の条件が真の場合ごとの続きの言明から、ブロックの言明を得る。
続きは、パターンの束縛の型の列 `δ` を足した文脈・束縛の値の項の解釈を前に置いた環境・束縛を積んだ局所の列・場合の guard
と照合の条件を足した経路で読む。束縛の値が束縛の型の意味を満たすことは `Pattern.reflectBindMeaning_all` から得る
（宣言の欄の型の効果の行は問わない）。網羅は
`Pattern.reflectMatch?_single_covered` から得る。写しの網羅の判定は、言明の網羅の前提から取り出す（`Block.MathMeaningAtIn.bindPat` の検査器の版）。 -/
theorem Block.MathMeaningAtInK.bindPat {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    (hM : K.MathPatSpec) {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty}
    {Obs : MetricObligation → Prop} {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {x : BindKind} {pat : Pattern} {t : Ty} {e : Expr} {rest : Block}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : cons = q.D.core.cons)
    (hread : ConsFieldsReadable cons) (hqs : q.formation.Sound q.D.core) (hDp : ReflectPatternDeclsAgree q B)
    (ht : t.Support (· ∈ q.formation.atoms)) (htR : t.ReadPredsAt (fun _ _ => True)) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hL : E.MathLocals ι η ηΓ Γ) (hQ : E.LocalsCallsAll ι η Q path) (hp : ∀ x ∈ path, x.interpret ι η = true)
    (ihe : Expr.MathMeaningAtInK K Obs cons ι ts η Q B e q rows Δ C Γ Φ R .other E path ηΓ)
    (ihr : ∀ δ, CheckPatterns.surfacePatTy q.formation q.D pat t = some δ →
      ∀ (bs : List (Option Term × Ty)) (path₁ : List Pred),
      ObservationEnvModel.MathCtxSubst cons ι ts (ηΓ.bindArgs (bs.map fun b => b.1.bind (Term.interpret ι η)))
        (bindParams Γ δ) →
      (∀ x ∈ liftMany δ.length Φ, x.interpret ι (ηΓ.bindArgs (bs.map fun b => b.1.bind (Term.interpret ι η))) = true) →
      (E.pushAll bs).MathLocals ι η (ηΓ.bindArgs (bs.map fun b => b.1.bind (Term.interpret ι η))) (bindParams Γ δ) →
      (E.pushAll bs).LocalsCallsAll ι η Q path₁ → (∀ x ∈ path₁, x.interpret ι η = true) →
      Block.MathMeaningAtInK K Obs cons ι ts η Q B rest q rows (localExtend δ.length Δ) C (bindParams Γ δ)
        (liftMany δ.length Φ) (R.map (Ty.shiftV δ.length 0)) p (E.pushAll bs) path₁
        (ηΓ.bindArgs (bs.map fun b => b.1.bind (Term.interpret ι η)))) :
    Block.MathMeaningAtInK K Obs cons ι ts η Q B (.bindPat x pat t e rest) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Block.reflectCases?_mathMeaning_of_peeledK hK hS hr hD hη hΦ (Block.reflectReadsPeeled_bindPat B x pat t e rest) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  unfold Block.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨oe, hoe, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨rs, hrs, rfl⟩ := Option.map_eq_some_iff.mp ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
  · rw [hgp] at hu
    subst hu
    rw [hS.unknown.2] at hc
    cases hc
  · rw [hgp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    match gs, hl with
    | [ge, gr], _ =>
      have hcov : pat.reflectBindingCovered q t = true := by
        simp only [Block.reflectCoveredWith, Bool.and_eq_true] at hcvr
        exact hcvr.1.1
      obtain ⟨δ, hδ, hvalid, hex, hce, hcr⟩ := hM.bindPat (hh := hh) (ge := ge) (gr := gr) hc
      have hge : ge.Support q.formation.atoms := by
        simp only [Check.Guide.Support, Check.GuidesSupport] at hg
        exact hg.2.1
      have hgr : gr.Support q.formation.atoms := by
        simp only [Check.Guide.Support, Check.GuidesSupport] at hg
        exact hg.2.2.1
      have hme := ihe (Check.child path' 0) ge t ε oe ht hge hce (by simpa [reflectChild] using hoe)
        (hObs.of_sub (fun _ hm => List.mem_append_left _ hm)) (by reflect_cov_child)
      -- 一つの場合の続き: 照合の条件まで含めた guard が真なら、続きの場合の列は意味を満たす。
      have hstep : ∀ c ∈ oe.cases, ∀ m bs o', pat.reflectMatch? B c.2.1 t = some (m, bs) →
          rest.reflectCases? B (E.pushAll bs) (reflectPathWith path (reflectAnd c.1 m)) (reflectChild [ge, gr] 1) = some o' →
          o'.obligations ⊆ rs.flatMap Prod.snd →
          (reflectAnd c.1 m).interpret ι η = true →
          ReflectCasesMeaning ι η Q (MathMeaning cons ι ηΓ (a.subst ts [])) o'.cases := by
        intro c hcm m bs o' hmm ho' hsub hh
        have hgc := (reflectAnd_interpret hh).1
        have hmt := (reflectAnd_interpret hh).2
        have hval := hme.2.2 c hcm hgc
        have hms := Pattern.reflectBindMeaning_all (ι := ι) (η := η) (ηΓ := ηΓ) (τs := ts) hcons hDp hqs
          pat t δ c.2.1 m bs ht hδ hmm hmt hval
        have hlen : (bs.map fun b => b.1.bind (Term.interpret ι η)).length = δ.length := by
          simpa using (MathMeanings.length_eq hms)
        have hsl := Pattern.reflectBindSlots_here hDp hqs ht hδ hmm
        have hmC := Pattern.reflectMatch?_callsAll (ι := ι) (η := η) (Q := Q) B pat c.2.1 t (m, bs)
          ((hme.1 c hcm).2 hgc) hmm
        have hm := ihr δ hδ bs (reflectPathWith path (reflectAnd c.1 m)) (ObservationEnvModel.MathCtxSubst.bindParams hη hms)
          (by rw [← hlen]; exact liftMany_interpret_bindArgs hΦ _)
          (hL.pushAll hsl) (ReflectTermEnv.LocalsCallsAll.pushAll bs hQ.extend (fun _ b hb u hu => hmC.2 b hb u hu))
          (reflectPathWith_of_interpret hp hh) (Check.child path' 1) gr (a.shiftV δ.length 0) (ε.shiftV δ.length 0) o'
          ((Ty.support_shiftV_iff _ _ _ _).mpr ha) hgr hcr (by simpa [reflectChild] using ho')
          (hObs.of_sub fun _ hm' => List.mem_append_right _ (hsub hm')) (by reflect_cov_child)
        refine hm.mono fun v hv => ?_
        rw [Ty.subst, substAt_shiftV_closed hη.1 (by simp) a 0 δ.length, ← hlen] at hv
        exact MathMeaning.unshift_bindArgs _ hv
      refine ⟨?_, ?_, ?_⟩
      · apply ReflectCasesCallsAll.flatMap
        intro r hr
        obtain ⟨c, hcm, he⟩ := reflectMapM_mem hrs r hr
        obtain ⟨⟨m, bs⟩, hmm, he⟩ := Option.bind_eq_some_iff.mp he
        obtain ⟨o', ho', rfl⟩ := Option.map_eq_some_iff.mp he
        have hcC := hme.1 c hcm
        have hmC := fun hg' => Pattern.reflectMatch?_callsAll (ι := ι) (η := η) (Q := Q) B pat c.2.1 t (m, bs)
          (hcC.2 hg') hmm
        exact reflectLive_callsAll (guarded_callsAll (reflectAnd_callsAll hcC.1 (fun hg' => (hmC hg').1))
          (fun hh => (hstep c hcm m bs o' hmm ho'
            (fun _ hm' => List.mem_flatMap.mpr ⟨_, hr, hm'⟩) hh).1))
      · obtain ⟨c, hcm, hgc⟩ := hme.2.1
        obtain ⟨r, hr, he⟩ := mapM_some_of_mem hrs c hcm
        obtain ⟨⟨m, bs⟩, hmm, he⟩ := Option.bind_eq_some_iff.mp he
        obtain ⟨o', ho', rfl⟩ := Option.map_eq_some_iff.mp he
        have hmt := Pattern.reflectMatch?_single_covered hcons hread hqs hDp ht htR hcov hvalid hδ hex hmm
          (hme.2.2 c hcm hgc)
        have hh := reflectAnd_interpret_of hgc hmt
        obtain ⟨c', hc', hg'⟩ := (hstep c hcm m bs o' hmm ho'
          (fun _ hm' => List.mem_flatMap.mpr ⟨_, hr, hm'⟩) hh).2.1
        exact ⟨ReflectSlotCase.guarded (reflectAnd c.1 m) c', List.mem_flatMap.mpr ⟨_, hr,
          reflectLive_mem_of_interpret (List.mem_map_of_mem hc') (reflectAnd_interpret_of hh hg')⟩,
          reflectAnd_interpret_of hh hg'⟩
      · intro c' hc' hg'
        obtain ⟨r, hr, hc'r⟩ := List.mem_flatMap.mp hc'
        obtain ⟨c, hcm, he⟩ := reflectMapM_mem hrs r hr
        obtain ⟨⟨m, bs⟩, hmm, he⟩ := Option.bind_eq_some_iff.mp he
        obtain ⟨o', ho', rfl⟩ := Option.map_eq_some_iff.mp he
        obtain ⟨c0, hc0, rfl, hh, hc0g⟩ := guarded_interpret (reflectLive_mem hc'r) hg'
        exact (hstep c hcm m bs o' hmm ho' (fun _ hm' => List.mem_flatMap.mpr ⟨_, hr, hm'⟩) hh).2.2 c0 hc0 hc0g

/-! ### 閉じた経路と開いた経路の頭の探索と依存列の具体化

範囲の実引数が無い組込みの名前では、閉じた経路の頭の探索（`CheckArguments.head`）は組込みの依存列を
`instRangeTel q []` で正規化してから型引数で具体化し、開いた経路の頭の探索（`CheckOpenArguments.head`）は依存列を
そのまま（`openRangeTel q []`）具体化する。依存列と型引数が有限の支持を持てば、二つの具体化は同じ依存列である。 -/

/-- 範囲の実引数の無い範囲の具体化は、正規化だけである。 -/
theorem CheckFormation.instRangeTel_nil (q : CheckFormation.Input) (t : Tel) :
    CheckFormation.instRangeTel q [] t = Tel.normWith q.atoms t := by
  unfold CheckFormation.instRangeTel
  rw [← Tel.rawMapRanges_rangesOnly, rangeAt_nil, Tel.rawMapRanges_id]

/-- 依存列と型引数が有限の支持を持てば、範囲の実引数の無い範囲の具体化の後に型引数で具体化した依存列は、依存列を直接
具体化したものと同じである。 -/
theorem CheckFormation.instTel_instRangeTel_nil {q : CheckFormation.Input} {t : Tel} {ts : List Ty} {es : List Eff}
    (ht : t.Support (· ∈ q.atoms)) (hs : Ty.SupportList (· ∈ q.atoms) ts) (he : ∀ e ∈ es, e.Support (· ∈ q.atoms)) :
    CheckFormation.instTel q (CheckFormation.instRangeTel q [] t) ts es = CheckFormation.instTel q t ts es := by
  rw [CheckFormation.instRangeTel_nil, Tel.normWith_eq_norm _ _ ht,
    CheckFormation.instTel_eq (Tel.norm_support _ ht) hs he, CheckFormation.instTel_eq ht hs he]
  unfold instantiatedTel Tel.bind
  exact Tel.norm_rawBind _ t

/-- 開いた経路の頭の探索が範囲の実引数の無い組込みの名前に返す依存列は、組込みの依存列と型引数が有限の支持を持てば、
閉じた経路と同じ具体化（`instRangeTel q []` の後に型引数で具体化したもの）である。 -/
theorem CheckOpenArguments.head_primName_nil_tel_closed {q : CheckFormation.Input} {D : Declarations}
    {builtinSource : Check.BuiltinSource} {sat : CheckArguments.SatDec} {admits : CheckArguments.AdmitsDec} {admitsR : CheckArguments.RangeAdmitsDec} {caller : List Bool}
    {C : TypeCtx} {Γ : Ctx} {path : List Nat} {b : PrimName} {ts : List Ty} {es : List Eff} {g : CheckArguments.HeadGuide} {t : Tel}
    {ds : List DictEv}
    (h : CheckOpenArguments.head q D builtinSource sat admits admitsR caller C Γ path (.primName b ts es []) g =
      some (t, ds))
    (hsig : ∀ sg, builtinSource.builtins.sig b = some sg → sg.tel.Support (· ∈ q.atoms))
    (hs : Ty.SupportList (· ∈ q.atoms) ts) (he : ∀ e ∈ es, e.Support (· ∈ q.atoms)) :
    ∃ sg, builtinSource.builtins.sig b = some sg ∧
      t = CheckFormation.instTel q (CheckFormation.instRangeTel q [] sg.tel) ts es := by
  obtain ⟨sg, hsg, rfl⟩ := CheckOpenArguments.head_primName_tel h
  exact ⟨sg, hsg, (CheckFormation.instTel_instRangeTel_nil (hsig sg hsg) hs he).symm⟩

/-- 一つの値で依存列を具体化する検査が通れば、依存列は仮引数を一つ持ち、値を当てた続きは結果の型で終わり、その型は照らす
型と構造等号で等しい（開いた経路の依存列の具体化の検査の版）。 -/
theorem CheckOpenArguments.valsTel_one_open {q : CheckFormation.Input} {D : Declarations} {builtinSource : Check.BuiltinSource} {sat : CheckArguments.SatDec}
    {C : TypeCtx} {Γ0 : Ctx} {k : Nat} {Γ : Ctx} {Φ : List Pred} {limit : Nat} {path : List Nat} {v : Val}
    {T : Tel} {r : Ty} {e : Eff} {gs : List CheckArguments.ElemGuide}
    (h : CheckOpenArguments.valsTel q D builtinSource sat C Γ0 k Γ Φ limit path [v] T r e gs = true) :
    ∃ n a rest a' e', T = .param n a rest ∧ CheckFormation.bindValueTel q v rest = .done a' e' ∧
      CheckCompare.rawTyEq q.atoms a' r = true := by
  match T, gs, h with
  | .param n a rest, .mk b g c :: gs, h =>
    simp only [CheckOpenArguments.valsTel, Bool.and_eq_true] at h
    obtain ⟨-, -, -, h⟩ := h
    match hb : CheckFormation.bindValueTel q v rest, gs, h with
    | .done a' e', [], h =>
      simp only [CheckOpenArguments.valsTel, Bool.and_eq_true] at h
      exact ⟨n, a, rest, a', e', rfl, hb, h.1⟩
    | .done _ _, _ :: _, h => simp [CheckOpenArguments.valsTel] at h
    | .param .., _, h => simp [CheckOpenArguments.valsTel] at h
  | .done .., _, h => simp [CheckOpenArguments.valsTel] at h
  | .param .., [], h => simp [CheckOpenArguments.valsTel] at h

end Benitoite.Release.Refinement.Surface
