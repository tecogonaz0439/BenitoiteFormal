import Benitoite.Release.Refinement.MathReadingCoveragePlain
import Benitoite.Release.Refinement.MathReadingReflectCallBody

/-!
# パターンの束縛の腕

ブロックのパターンの束縛の腕を置く。

- `Block.MathMeaningAtIn.lastPat`: パターンで終わるブロック（`B_LastPat`）。照合する式の場合ごとに、その guard と照合の
  条件の連言を guard とする unit の値の場合を作る。網羅は、検査の網羅の判定とパターンの型付けから
  `ShapeCov.reflectMatch_covered_of_typing` で得る。パターンが整数のパターンを持たないこと（`hnoint`）を前提に置く。
  整数のパターンを持つパターンの網羅を観測の側で示す補題は、まだ無い。
- `Pattern.reflectMatch?_none_truth`: 照合する値の項が無い照合の条件は真である（`_` と変数だけが置ける）。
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

set_option maxHeartbeats 2000000 in
/-- パターンで終わるブロック（`B_LastPat`）: 照合する式の言明から、ブロックの言明を得る（検査の型は unit）。場合の列は、
照合する式の場合ごとに、その guard と照合の条件の連言を guard とする unit の値の場合である。網羅は、検査の網羅の判定と
パターンの型付けから得る（`ShapeCov.reflectMatch_covered_of_typing`）。照合する式の型の意味は型引数を代入した型で読むので、
注釈の型の意味へは `MathMeaning.openTypeArgs` で移る。パターンは整数のパターンを持たないとする（`hnoint`）。 -/
theorem Block.MathMeaningAtIn.lastPat {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {x : BindKind} {pat : Pattern} {t : Ty} {e : Expr} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : cons = q.D.core.cons)
    (hread : ConsFieldsReadable cons) (hqs : q.formation.Sound q.D.core) (hDp : ReflectPatternDeclsAgree q B)
    (ht : t.Support (· ∈ q.formation.atoms)) (htR : t.ReadPredsAt (fun _ _ => True))
    (hnoint : pat.reflectHasInteger = false) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ihe : Expr.MathMeaningAtIn Obs cons ι ts η Q B e q rows Δ C Γ Φ R .other E path ηΓ) :
    Block.MathMeaningAtIn Obs cons ι ts η Q B (.lastPat x pat t e) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Block.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Block.reflectReadsPeeled_lastPat B x pat t e) ?_
  intro g a ε o hgp ha hg hc ho hObs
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
        (hObs.of_sub (fun _ hm => by simp [hm]))
      have hpl : Pattern.Plain pat :=
        Pattern.plain_of_valid pat hvalid hnoint (CheckPatterns.surfacePatTy_sound hqs ht hδ)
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
        cases hte : te with
        | none =>
          rw [hte] at hmm
          exact Pattern.reflectMatch?_none_truth hmm
        | some s =>
          rw [hte] at hmm
          have hval := hm.2.2 (gc, te, ty) hc0m hgt
          rw [hte] at hval
          have hval' : MathMeaning q.D.core.cons ι ηΓ t (s.interpret ι η) := by
            rw [← hcons]; exact MathMeaning.openTypeArgs hread htR hval
          obtain ⟨p', hp', g', bs', hmm', hg'⟩ := ShapeCov.reflectMatch_covered_of_typing hqs
            (ps := [pat]) (by simpa using hex) hDp ht hval' (by simpa using ⟨δ, hδ⟩) (by simpa using hpl)
            (by simpa using ⟨m, bs, hmm⟩)
          simp only [List.mem_singleton] at hp'
          subst hp'
          rw [hmm] at hmm'
          cases hmm'
          exact hg'
      · obtain ⟨_, -, he⟩ := reflectMapM_mem hcs c hc'
        dsimp only at he
        obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp he
        simpa [Term.interpret] using (MathMeaning.unit_value (cons := cons) (ι := ι) (ts := ts) (ηΓ := ηΓ))

end Benitoite.Release.Refinement.Surface
