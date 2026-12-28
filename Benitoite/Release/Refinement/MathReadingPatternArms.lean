import Benitoite.Release.Refinement.MathReadingCoveragePlain
import Benitoite.Release.Refinement.MathReadingReflectCallBody
import Benitoite.Release.Refinement.Surface.ReflectCoverage

/-!
# パターンの束縛の腕

ブロックのパターンの束縛の腕を置く。

- `Block.MathMeaningAtIn.lastPat`: パターンで終わるブロック（`B_LastPat`）。照合する式の場合ごとに、その guard と照合の
  条件の連言を guard とする unit の値の場合を作る。網羅は、検査の網羅の判定とパターンの型付けから
  `ShapeCov.reflectMatch_covered_of_typing` で得る。整数のパターンを持つパターンは、写しの網羅の判定
  （`Pattern.reflectBindingCovered`。宣言の検査 `Program.reflectCoverageOk` が確かめる）が空の行列での網羅を求めるので、
  照合する型の意味を満たす値が無い。
- `Pattern.reflectMatch?_none_truth`: 照合する値の項が無い照合の条件は真である（`_` と変数だけが置ける）。
- `Block.MathMeaningAtIn.bindPat`: パターンの束縛（`B_BindPat`）。照合の条件が真の場合ごとに、束縛の型の列を足した
  文脈・束縛の値の解釈を前に置いた環境・束縛を積んだ局所の列で続きを読む。束縛の値が束縛の型の意味を満たすこと
  （`hbind`）は前提に置く。網羅は `Pattern.reflectMatch?_single_covered`（`lastPat` と同じ前提）から得る。
  二つの腕は、写しの網羅の判定を、言明の網羅の前提（ブロックの網羅の判定の連言）から取り出す。
- `Program.reflectCoveredWith_of_guideFor`（開いた経路の版 `_open`）: 宣言の検査の網羅の判定から、本体の案内での
  本体の網羅の判定を得る。
- `Expr.reflectCoveredWith_peel`・`Block.reflectCoveredWith_peel`: 網羅の判定は、篩の導入と包摂の層を除いた案内でも通る。
- `Arms.reflectPlain_exhaustive`: `match` の写しの網羅の判定と型付けの網羅の判定から、整数のパターンも guard も持たない
  選択肢のパターンだけでの網羅を得る（`Arms.reflectMatch_covered_of_typing` の前提）。
- `Arms.reflectMatch_covered_of_cover`: 腕の列の型付けと写しと二つの網羅の判定から、照合の条件が真になる選択肢を得る
  （`ShapeCov.Arms.reflectMatch_covered_of_hasArms`）。
- `ReflectTermEnv.MathLocals.pushAll`: 局所の列の対応は、束縛の列を積んだ局所の列・束縛の型の列を足した文脈・束縛の値の
  解釈を前に置いた環境へ移る（sort の位置の列が等しいとき。`Pattern.reflectBindSlots_here`）。
-/
namespace Benitoite.Release.Refinement.Surface
open ShapeCov

/-- 照合する値の項が無い（観測の無い値の）照合が作れれば、照合の条件は真である（置けるパターンは `_` と変数だけ）。 -/
theorem Pattern.reflectMatch?_none_truth {B : ReflectBodyEnv} {a : Ty} {ι : SymbolModel} {η : ObservationEnvModel}
    {pat : Pattern} {r : Pred × List (Option Term × Ty)} (h : pat.reflectMatch? B none a = some r) :
    r.1.interpret ι η = true := by
  cases pat <;> simp [Pattern.reflectMatch?] at h
  all_goals (subst h; simp [Pred.interpret, Pred.atomValue])

variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}

/-- 一つのパターンの照合の網羅: 検査の網羅の判定とパターンの型付けが通り、照合する値が型引数を代入した注釈の型の意味を
満たせば、照合の条件は真である。値の項が無いときは、照合が作れるパターンは `_` と変数だけである。整数のパターンを
持つパターンは、写しの網羅の判定（`Pattern.reflectBindingCovered`）が空の行列での網羅を求めるので、照合する型の意味を
満たす値が無い（`ShapeCov.reflectMatch_covered_of_typing` を空の選択肢の列に使う）。 -/
theorem Pattern.reflectMatch?_single_covered {cons : ConName → Option ConDecl} {B : ReflectBodyEnv} {q : Check.Input}
    {pat : Pattern} {t : Ty} {δ : List Ty} (hcons : cons = q.D.core.cons) (hread : ConsFieldsReadable cons)
    (hqs : q.formation.Sound q.D.core) (hDp : ReflectPatternDeclsAgree q B)
    (ht : t.Support (· ∈ q.formation.atoms)) (htR : t.ReadPredsAt (fun _ _ => True))
    (hcov : pat.reflectBindingCovered q t = true) (hvalid : pat.Valid)
    (hδ : CheckPatterns.surfacePatTy q.formation q.D pat t = some δ)
    (hex : Check.exhaustive q q.D.view t [pat.toCore] = true) {ηΓ : ObservationEnvModel} {te : Option Term}
    {m : Pred} {bs : List (Option Term × Ty)} (hmm : pat.reflectMatch? B te t = some (m, bs))
    (hval : MathMeaning cons ι ηΓ (t.subst ts []) (te.bind (Term.interpret ι η))) : m.interpret ι η = true := by
  cases hte : te with
  | none =>
    rw [hte] at hmm
    exact Pattern.reflectMatch?_none_truth hmm
  | some s =>
    rw [hte] at hmm hval
    have hval' : MathMeaning q.D.core.cons ι ηΓ t (s.interpret ι η) := by
      rw [← hcons]; exact MathMeaning.openTypeArgs hread htR hval
    cases hnoint : pat.reflectHasInteger with
    | true =>
      -- 整数のパターンを持つ束縛は、空の行列で網羅である（照合する型の初期領域が空）。値の意味を満たす値は無い。
      have hex0 : Check.exhaustive q q.D.view t [] = true := by
        simpa [Pattern.reflectBindingCovered, hnoint] using hcov
      obtain ⟨_, hp', -⟩ := ShapeCov.reflectMatch_covered_of_typing hqs (ps := []) (by simpa using hex0) hDp ht
        hval' (by simp) (by simp) (by simp)
      simp at hp'
    | false =>
    have hpl : Pattern.Plain pat :=
      Pattern.plain_of_valid pat hvalid hnoint (CheckPatterns.surfacePatTy_sound hqs ht hδ)
    obtain ⟨p', hp', g', bs', hmm', hg'⟩ := ShapeCov.reflectMatch_covered_of_typing hqs
      (ps := [pat]) (by simpa using hex) hDp ht hval' (by simpa using ⟨δ, hδ⟩) (by simpa using hpl)
      (by simpa using ⟨m, bs, hmm⟩)
    simp only [List.mem_singleton] at hp'
    subst hp'
    rw [hmm] at hmm'
    cases hmm'
    exact hg'

set_option maxHeartbeats 2000000 in
/-- パターンで終わるブロック（`B_LastPat`）: 照合する式の言明から、ブロックの言明を得る（検査の型は unit）。場合の列は、
照合する式の場合ごとに、その guard と照合の条件の連言を guard とする unit の値の場合である。網羅は、検査の網羅の判定と
パターンの型付けから得る（`ShapeCov.reflectMatch_covered_of_typing`）。照合する式の型の意味は型引数を代入した型で読むので、
注釈の型の意味へは `MathMeaning.openTypeArgs` で移る。写しの網羅の判定（`Pattern.reflectBindingCovered`）は、言明の網羅の前提から取り出す。 -/
theorem Block.MathMeaningAtIn.lastPat {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {x : BindKind} {pat : Pattern} {t : Ty} {e : Expr} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : cons = q.D.core.cons)
    (hread : ConsFieldsReadable cons) (hqs : q.formation.Sound q.D.core) (hDp : ReflectPatternDeclsAgree q B)
    (ht : t.Support (· ∈ q.formation.atoms)) (htR : t.ReadPredsAt (fun _ _ => True)) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ihe : Expr.MathMeaningAtIn Obs cons ι ts η Q B e q rows Δ C Γ Φ R .other E path ηΓ) :
    Block.MathMeaningAtIn Obs cons ι ts η Q B (.lastPat x pat t e) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Block.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Block.reflectReadsPeeled_lastPat B x pat t e) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  unfold Block.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨oe, hoe, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
  · rw [hgp] at hu
    subst hu
    rw [Check.checkBlockAt.eq_def] at hc
    simp at hc
  · rw [hgp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    match gs, hl with
    | [ge], _ =>
      have hcov : pat.reflectBindingCovered q t = true := by
        simp only [Block.reflectCoveredWith, Bool.and_eq_true] at hcvr
        exact hcvr.1
      have hc0 := hc
      rw [Check.checkBlockAt.eq_def] at hc0
      simp only [Bool.and_eq_true] at hc0
      obtain ⟨_, hc0⟩ := hc0
      obtain ⟨δ, hδ⟩ : ∃ δ, CheckPatterns.surfacePatTy q.formation q.D pat t = some δ := by
        cases hδ : CheckPatterns.surfacePatTy q.formation q.D pat t with
        | none => simp [hδ] at hc0
        | some δ => exact ⟨δ, rfl⟩
      simp only [hδ, Check.allChecks, Bool.and_eq_true, Bool.and_true, decide_eq_true_eq] at hc0
      obtain ⟨hua, ⟨-, hvalid, -⟩, hex, -, hce⟩ := hc0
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

/-- 局所の列の対応は、束縛の列を積んだ局所の列と、束縛の型の列を足した文脈と、束縛の値の項の解釈を前に置いた環境へ
移る（束縛の型の列と、積む束縛の型の列の sort の位置が等しいとき）。 -/
theorem ReflectTermEnv.MathLocals.pushAll {Γ : Ctx} {E : ReflectTermEnv} {ηΓ : ObservationEnvModel}
    (hL : E.MathLocals ι η ηΓ Γ) {δ : List Ty} {bs : List (Option Term × Ty)}
    (hsl : δ.map Ty.reflectSlot = bs.map fun x => x.2.reflectSlot) :
    (E.pushAll bs).MathLocals ι η (ηΓ.bindArgs (bs.map fun x => x.1.bind (Term.interpret ι η))) (bindParams Γ δ) := by
  have hlen : δ.length = bs.length := by simpa using congrArg List.length hsl
  intro i a ha
  rw [ReflectTermEnv.pushAll_locals]
  unfold Benitoite.Release.Refinement.bindParams at ha
  by_cases hi : i < δ.length
  · rw [List.getElem?_append_left (by simpa using hi), List.getElem?_map] at ha
    obtain ⟨b, hb, rfl⟩ : ∃ b, δ.reverse[i]? = some b ∧ a = b.shiftV δ.length 0 := by
      cases hb : δ.reverse[i]? with
      | none => simp [hb] at ha
      | some b => simp only [hb, Option.map_some, Option.some.injEq] at ha; exact ⟨b, rfl, ha.symm⟩
    have hib : i < bs.length := by omega
    refine ⟨bs.reverse[i]'(by simpa using hib), ?_, ?_, ?_⟩
    · rw [List.getElem?_append_left (by simpa using hib)]
      exact List.getElem?_eq_getElem _
    · rw [Ty.reflectSlot_shiftV]
      have h1 : (δ.map Ty.reflectSlot).reverse[i]? = some b.reflectSlot := by
        rw [← List.map_reverse, List.getElem?_map, hb]; rfl
      have h2 : (bs.map fun x => x.2.reflectSlot).reverse[i]? = some (bs.reverse[i]'(by simpa using hib)).2.reflectSlot := by
        rw [← List.map_reverse, List.getElem?_map, List.getElem?_eq_getElem (by simpa using hib)]; rfl
      rw [hsl, h2] at h1
      exact Option.some.inj h1
    · unfold ObservationEnvModel.bindArgs
      rw [ite_eq_left_iff.mpr (fun h => absurd (by simpa using hib) h), ← List.map_reverse, List.getElem?_map,
        List.getElem?_eq_getElem (by simpa using hib)]
      simp
  · rw [List.getElem?_append_right (by simpa using Nat.le_of_not_lt hi), List.getElem?_map] at ha
    simp only [List.length_map, List.length_reverse] at ha
    cases hg : Γ[i - δ.length]? with
    | none => simp [hg] at ha
    | some x =>
      cases x with
      | none => simp [hg] at ha
      | some a0 =>
        simp only [hg, Option.map_some, Option.some.injEq] at ha
        subst ha
        obtain ⟨y, hy, hys, hyv⟩ := hL _ a0 hg
        refine ⟨y, ?_, ?_, ?_⟩
        · rw [List.getElem?_append_right (by simp; omega)]
          simpa [hlen] using hy
        · rw [hys, Ty.reflectSlot_shiftV]
        · unfold ObservationEnvModel.bindArgs
          have hn : ¬ (i < (bs.map fun x => x.1.bind (Term.interpret ι η)).length) := by simp; omega
          simp only [hn, ↓reduceIte]
          simpa [hlen] using hyv


set_option maxHeartbeats 4000000 in
/-- パターンの束縛（`B_BindPat`）: 束縛する式の言明と、照合の条件が真の場合ごとの続きの言明から、ブロックの言明を得る。
続きは、パターンの束縛の型の列 `δ` を足した文脈・束縛の値の項の解釈を前に置いた環境・束縛を積んだ局所の列・場合の guard
と照合の条件を足した経路で読む。束縛の値が束縛の型の意味を満たすこと（`hbind`）を前提に置く。網羅は
`Pattern.reflectMatch?_single_covered` から得る。写しの網羅の判定は、言明の網羅の前提から取り出す。 -/
theorem Block.MathMeaningAtIn.bindPat {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {x : BindKind} {pat : Pattern} {t : Ty} {e : Expr} {rest : Block}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : cons = q.D.core.cons)
    (hread : ConsFieldsReadable cons) (hqs : q.formation.Sound q.D.core) (hDp : ReflectPatternDeclsAgree q B)
    (ht : t.Support (· ∈ q.formation.atoms)) (htR : t.ReadPredsAt (fun _ _ => True)) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hL : E.MathLocals ι η ηΓ Γ) (hQ : E.LocalsCallsAll ι η Q path) (hp : ∀ x ∈ path, x.interpret ι η = true)
    (ihe : Expr.MathMeaningAtIn Obs cons ι ts η Q B e q rows Δ C Γ Φ R .other E path ηΓ)
    (hbind : ∀ δ, CheckPatterns.surfacePatTy q.formation q.D pat t = some δ → ∀ (s : Option Term) m bs,
      pat.reflectMatch? B s t = some (m, bs) → m.interpret ι η = true →
      MathMeaning cons ι ηΓ (t.subst ts []) (s.bind (Term.interpret ι η)) →
      MathMeanings cons ι ηΓ (δ.map (·.subst ts [])) (bs.map fun b => b.1.bind (Term.interpret ι η)))
    (ihr : ∀ δ, CheckPatterns.surfacePatTy q.formation q.D pat t = some δ →
      ∀ (bs : List (Option Term × Ty)) (path₁ : List Pred),
      ObservationEnvModel.MathCtxSubst cons ι ts (ηΓ.bindArgs (bs.map fun b => b.1.bind (Term.interpret ι η)))
        (bindParams Γ δ) →
      (∀ x ∈ liftMany δ.length Φ, x.interpret ι (ηΓ.bindArgs (bs.map fun b => b.1.bind (Term.interpret ι η))) = true) →
      (E.pushAll bs).MathLocals ι η (ηΓ.bindArgs (bs.map fun b => b.1.bind (Term.interpret ι η))) (bindParams Γ δ) →
      (E.pushAll bs).LocalsCallsAll ι η Q path₁ → (∀ x ∈ path₁, x.interpret ι η = true) →
      Block.MathMeaningAtIn Obs cons ι ts η Q B rest q rows (localExtend δ.length Δ) C (bindParams Γ δ)
        (liftMany δ.length Φ) (R.map (Ty.shiftV δ.length 0)) p (E.pushAll bs) path₁
        (ηΓ.bindArgs (bs.map fun b => b.1.bind (Term.interpret ι η)))) :
    Block.MathMeaningAtIn Obs cons ι ts η Q B (.bindPat x pat t e rest) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Block.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Block.reflectReadsPeeled_bindPat B x pat t e rest) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  unfold Block.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨oe, hoe, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨rs, hrs, rfl⟩ := Option.map_eq_some_iff.mp ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
  · rw [hgp] at hu
    subst hu
    rw [Check.checkBlockAt.eq_def] at hc
    simp at hc
  · rw [hgp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    match gs, hl with
    | [ge, gr], _ =>
      have hcov : pat.reflectBindingCovered q t = true := by
        simp only [Block.reflectCoveredWith, Bool.and_eq_true] at hcvr
        exact hcvr.1.1
      have hc0 := hc
      rw [Check.checkBlockAt.eq_def] at hc0
      simp only [Bool.and_eq_true] at hc0
      obtain ⟨_, hc0⟩ := hc0
      obtain ⟨δ, hδ⟩ : ∃ δ, CheckPatterns.surfacePatTy q.formation q.D pat t = some δ := by
        cases hδ : CheckPatterns.surfacePatTy q.formation q.D pat t with
        | none => simp [hδ] at hc0
        | some δ => exact ⟨δ, rfl⟩
      simp only [hδ, Check.allChecks, Bool.and_eq_true, Bool.and_true, decide_eq_true_eq] at hc0
      obtain ⟨⟨-, hvalid, -⟩, hex, -, hce, hcr, -⟩ := hc0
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
        have hms := hbind δ hδ c.2.1 m bs hmm hmt hval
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



/-! ## 写しの網羅の判定の出所

宣言の検査の網羅の判定（`Program.reflectCoverageOk`）が通れば、本体の写しが読む案内（`Program.reflectGuideFor?`）で、
本体の網羅の判定（`Block.reflectCoveredWith`）が通る。本体の帰納法は、この判定を各位置へ分けて運ぶ。 -/

section Coverage
open Check

/-- 依存列の束縛の下の網羅の判定が通り、同じ束縛で案内が作れれば、その案内で本体の網羅の判定が通る。 -/
theorem reflectCoveredTel_guide
    (guide : Check.Input → List Bool → TypeCtx → Ctx → List Pred → List Nat → Block → Ty → Eff → Option Guide)
    (q : Check.Input) (rows : List Bool) (C : TypeCtx) (path : List Nat) (body : Block) {g : Guide} :
    (t : Tel) → (Γ : Ctx) → (Φ : List Pred) → reflectCoveredTel guide q rows C Γ Φ path t body = true →
      reflectGuideTel guide q rows C Γ Φ path t body = some g → body.reflectCoveredWith q g = true
  | .done a e, Γ, Φ, hc, hg => by
    simp only [reflectCoveredTel, CheckDeclarations.checkBodyTel, reflectCoverageChecker] at hc
    simp only [reflectGuideTel] at hg
    rw [hg] at hc
    exact hc
  | .param _ a rest, Γ, Φ, hc, hg =>
    reflectCoveredTel_guide guide q rows C path body rest (Γ.extend a) (Φ.map Pred.lift)
      (by simpa only [reflectCoveredTel, CheckDeclarations.checkBodyTel] using hc)
      (by simpa only [reflectGuideTel] using hg)

/-- 閉じた経路の定義: 定義の網羅の判定が通り、`Def.reflectGuide?` が案内を作れば、その案内で本体の網羅の判定が、
定義の入力（`CheckDeclarations.definitionInput`）で通る。 -/
theorem Def.reflectCoveredWith_of_guide {q : Check.Input} {path : List Nat} {d : Def} {g : Guide}
    (hk : d.rangeParams = []) (hb : RangeClauseSource.block d.body = false)
    (hc : d.reflectCoverageOk q path = true) (hg : d.reflectGuide? q path = some g) :
    d.body.reflectCoveredWith (CheckDeclarations.definitionInput q d) g = true := by
  unfold Def.reflectCoverageOk at hc
  unfold Def.reflectGuide? at hg
  simp only [hk, hb, and_self, ↓reduceIte] at hc hg
  exact reflectCoveredTel_guide _ _ _ _ _ _ _ _ _ hc hg

/-- 開いた経路の定義の版（入力は `CheckOpenDeclarations.definitionInput`）。 -/
theorem Def.reflectCoveredWith_of_guide_open {q : Check.Input} {path : List Nat} {d : Def} {g : Guide}
    (hopen : ¬(d.rangeParams = [] ∧ RangeClauseSource.block d.body = false))
    (hc : d.reflectCoverageOk q path = true) (hg : d.reflectGuide? q path = some g) :
    d.body.reflectCoveredWith (CheckOpenDeclarations.definitionInput q d) g = true := by
  unfold Def.reflectCoverageOk at hc
  unfold Def.reflectGuide? at hg
  simp only [hopen, ↓reduceIte] at hc hg
  exact reflectCoveredTel_guide _ _ _ _ _ _ _ _ _ hc hg

/-- 一覧の網羅の判定が通れば、一覧の最初の出現の位置の、`reflect` を持つ定義の網羅の判定が通る（位置は一覧の添字）。 -/
theorem reflectCoverageNamed_at {q : Check.Input} {p : Program} :
    (names : List FunName) → (index : Nat) → reflectCoverageNamed q p names index = true →
    ∀ n i d, names.idxOf? n = some i → p.defs n = some d → d.reflect.isSome = true →
      d.reflectCoverageOk {q with D := q.D.withView (p.functionViews n), proofSteps := q.functionSteps n}
        ([0] ++ [index + i]) = true
  | [], _, _, n, i, d, hi, _, _ => by simp at hi
  | m :: ms, index, h, n, i, d, hi, hd, hr => by
    rw [List.idxOf?_cons] at hi
    simp only [reflectCoverageNamed, Bool.and_eq_true] at h
    by_cases hm : (m == n) = true
    · simp only [hm, ↓reduceIte] at hi
      cases hi
      have hmn : m = n := by simpa using hm
      subst hmn
      have h1 := h.1
      simp only [hd, hr, Bool.not_true, Bool.false_or] at h1
      simpa using h1
    · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hi
      obtain ⟨i', hi', rfl⟩ := Option.map_eq_some_iff.mp hi
      have ih := reflectCoverageNamed_at ms (index + 1) h.2 n i' d hi' hd hr
      rwa [show index + 1 + i' = index + (i' + 1) by omega] at ih

/-- 実入口の網羅の判定から、本体の案内の網羅へ: プログラムの網羅の判定が通り（`reflect` を持つ定義の名前があり）、
`reflectGuideFor?` が関数 `f` の案内を作れば、準備の後の `reflect` を持つ定義 `d` の本体は、その案内で、関数の入力
（`Program.reflectFunInput`）から作る定義の入力で網羅の判定に通る（閉じた経路の定義の版）。 -/
theorem Program.reflectCoveredWith_of_guideFor {q : Check.Input} {p : Program} {f : FunName} {g : Guide} {d : Def}
    (hc : p.reflectCoverageOk q = true) (hne : p.reflectNames.isEmpty = false)
    (hg : p.reflectGuideFor? q f = some g) (hd : (CheckPreparation.prepare q p).program.defs f = some d)
    (hr : d.reflect.isSome = true) (hk : d.rangeParams = []) (hb : RangeClauseSource.block d.body = false) :
    d.body.reflectCoveredWith (CheckDeclarations.definitionInput (p.reflectFunInput q f) d) g = true := by
  obtain ⟨i, d', hi, hd', hg'⟩ := Program.reflectGuideFor?_eq hg
  rw [hd] at hd'
  cases hd'
  unfold Program.reflectCoverageOk at hc
  simp only [hne, Bool.false_eq_true, ↓reduceIte] at hc
  have h := reflectCoverageNamed_at _ 0 hc f i d hi hd hr
  rw [Nat.zero_add] at h
  exact Def.reflectCoveredWith_of_guide hk hb h hg'

/-- 開いた経路の定義の版。 -/
theorem Program.reflectCoveredWith_of_guideFor_open {q : Check.Input} {p : Program} {f : FunName} {g : Guide}
    {d : Def} (hc : p.reflectCoverageOk q = true) (hne : p.reflectNames.isEmpty = false)
    (hg : p.reflectGuideFor? q f = some g) (hd : (CheckPreparation.prepare q p).program.defs f = some d)
    (hr : d.reflect.isSome = true) (hopen : ¬(d.rangeParams = [] ∧ RangeClauseSource.block d.body = false)) :
    d.body.reflectCoveredWith (CheckOpenDeclarations.definitionInput (p.reflectFunInput q f) d) g = true := by
  obtain ⟨i, d', hi, hd', hg'⟩ := Program.reflectGuideFor?_eq hg
  rw [hd] at hd'
  cases hd'
  unfold Program.reflectCoverageOk at hc
  simp only [hne, Bool.false_eq_true, ↓reduceIte] at hc
  have h := reflectCoverageNamed_at _ 0 hc f i d hi hd hr
  rw [Nat.zero_add] at h
  exact Def.reflectCoveredWith_of_guide_open hopen h hg'

/-- `match` の網羅: 写しの網羅の判定（`Arms.reflectMatchCovered`）と型付けの網羅の判定（guard の無い腕の選択肢の
パターン）が通れば、整数のパターンも guard も持たない選択肢のパターンだけで網羅である。 -/
theorem Arms.reflectPlain_exhaustive {q : Check.Input} {t : Ty} {arms : Arms}
    (hcov : arms.reflectMatchCovered q t = true)
    (hex : Check.exhaustive q q.D.view t arms.unguardedPatterns = true) :
    Check.exhaustive q q.D.view t (arms.reflectPlainPatterns.map Pattern.toCore) = true := by
  cases hi : arms.reflectIntegerScrutinee with
  | true => simpa [Arms.reflectMatchCovered, hi] using hcov
  | false => rw [← ShapeCov.Arms.unguardedPatterns_of_noInteger arms hi]; exact hex

/-- 式の網羅の判定は、篩の導入と包摂の層（`E_Refine`・`E_Sub`）を除いた案内でも通る。 -/
theorem Expr.reflectCoveredWith_peel {q : Check.Input} {e : Expr} :
    (g : Guide) → e.reflectCoveredWith q g = true → e.reflectCoveredWith q g.reflectPeel = true
  | .node .E_Refine _ [g'], h => by
    rw [Expr.reflectCoveredWith] at h
    simp only [Check.Guide.reflectPeel]
    exact Expr.reflectCoveredWith_peel g' h
  | .node .E_Sub _ [g'], h => by
    rw [Expr.reflectCoveredWith] at h
    simp only [Check.Guide.reflectPeel]
    exact Expr.reflectCoveredWith_peel g' h
  | .node .B_Sub _ [_], h => by
    simp [Expr.reflectCoveredWith] at h
  | .unknown, h | .failure _, h => by simp [Expr.reflectCoveredWith] at h
  | .node r hs gs, h => by
    rw [Check.Guide.reflectPeel.eq_def]
    split
    all_goals first
      | (rename_i heq; cases heq; first
          | (rw [Expr.reflectCoveredWith] at h; exact Expr.reflectCoveredWith_peel _ h)
          | (simp [Expr.reflectCoveredWith] at h))
      | exact h

/-- ブロックの網羅の判定は、包摂の層（`B_Sub`）を除いた案内でも通る（ブロックの判定は `E_Refine`・`E_Sub` を通さない）。 -/
theorem Block.reflectCoveredWith_peel {q : Check.Input} {b : Block} :
    (g : Guide) → b.reflectCoveredWith q g = true → b.reflectCoveredWith q g.reflectPeel = true
  | .node .B_Sub _ [g'], h => by
    simp only [Check.Guide.reflectPeel]
    exact Block.reflectCoveredWith_peel g' (by rw [Block.reflectCoveredWith_sub] at h; exact h)
  | .node .E_Refine _ [_], h | .node .E_Sub _ [_], h => by
    cases b <;> simp [Block.reflectCoveredWith] at h
  | .unknown, h | .failure _, h => by cases b <;> simp [Block.reflectCoveredWith] at h
  | .node r hs gs, h => by
    rw [Check.Guide.reflectPeel.eq_def]
    split
    all_goals first
      | (rename_i heq; cases heq; first
          | exact Block.reflectCoveredWith_peel _ (by rw [Block.reflectCoveredWith_sub] at h; exact h)
          | (cases b <;> simp [Block.reflectCoveredWith] at h))
      | exact h

/-- `match` の照合の網羅: 腕の列の型付けと写しが通り、写しの網羅の判定と型付けの網羅の判定が通り、照合する値の項の解釈が
数学の意味を満たせば、照合の条件が真になる選択肢がある（整数のパターンも guard も持たない選択肢の中に）。 -/
theorem Arms.reflectMatch_covered_of_cover {q : Check.Input} {Bt : Builtins}
    {opPrim : OpPrim} {Qn : NoFailCtx} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {pos : Position} {a b : Ty} {ε : Eff} {arms : Arms}
    (hqs : q.formation.Sound q.D.core) {B : ReflectBodyEnv} (hD : ReflectPatternDeclsAgree q B) {s : Term}
    {E : ReflectTermEnv} {path : List Pred} {excl : Pred} {g : Check.Guide} {o : ReflectSlotOut}
    (hT : HasArmsQ q.D Bt opPrim Qn Δ C Γ Φ R pos arms a b ε)
    (harms : arms.reflectCases? B E path (some s) a excl g = some o)
    (hcov : arms.reflectMatchCovered q a = true)
    (hex : Check.exhaustive q q.D.view a arms.unguardedPatterns = true)
    (hsa : a.Support (· ∈ q.formation.atoms)) {ι' : SymbolModel} {η' : ObservationEnvModel}
    (hm : MathMeaning q.D.core.cons ι' η' a (s.interpret ι η)) :
    ∃ p ∈ arms.reflectPlainPatterns, ∃ g bs, p.reflectMatch? B (some s) a = some (g, bs) ∧ g.interpret ι η = true :=
  ShapeCov.Arms.reflectMatch_covered_of_hasArms hqs hD hT harms (Arms.reflectPlain_exhaustive hcov hex) hsa hm

end Coverage

end Benitoite.Release.Refinement.Surface
