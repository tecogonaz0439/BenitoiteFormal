import Benitoite.Release.Refinement.MathReadingFieldFacts
import Benitoite.Release.Refinement.MathReadingPatternArms

/-!
# 腕の列の言明

`match` の腕の列の写しの意味の言明（`Arms.MathMeaningAtIn`）と、空の腕の列の腕を置く。腕の列は空でもよいので、場合が
在ることは、除外の条件が真で、整数のパターンも guard も持たない選択肢のどれかの照合の条件が真なとき（式の `match` では
`Arms.reflectMatch_covered_of_cover` が与える）に述べる。文脈の事実は、除外の条件が真のときに前提に置く。

- `fieldFacts_true_opt`: 腕の検査の観測（`CheckPatterns.scrutObservation`）で作る欄の事実は、腕の束縛を置いた環境で真で
  ある（観測と照合する値の項が無い場合を含む）。
- `ObservationEnvModel.MathCtxSubst.var_sort`: 文脈の型の意味を満たす環境では、変数は変数の形の sort の値を持つ。
-/

namespace Benitoite.Release.Refinement.Surface

/-- 型引数を代入した文脈の型の意味を満たす環境では、変数の形（`Term.Shape`）の sort の値を変数が持つ。 -/
theorem ObservationEnvModel.MathCtxSubst.var_sort {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {η : ObservationEnvModel} {Γ : Ctx} (h : ObservationEnvModel.MathCtxSubst cons ι ts η Γ) :
    ∀ i s, (Term.var i).Shape Γ s → ∃ y, η i = some y ∧ y.sort = s := by
  intro i s hs
  obtain ⟨a, ha, has⟩ := hs
  exact (h.2 i a ha).subst_observed has

/-- 照合する値の観測（`CheckPatterns.scrutObservation`）は、無いか、変数 0 である。 -/
theorem CheckPatterns.scrutObservation_cases (Γ : Ctx) :
    CheckPatterns.scrutObservation Γ = none ∨ CheckPatterns.scrutObservation Γ = some (.var 0) := by
  unfold CheckPatterns.scrutObservation
  split
  · exact .inl rfl
  · split
    · exact .inl rfl
    · split
      · exact .inr rfl
      · exact .inl rfl

/-- 照合する値の項が無いとき、選択肢の照合の写しが成り立てば、構成子・記録・リストのパターンは無い。 -/
theorem Pattern.reflectMatch?_none_toCore {B : ReflectBodyEnv} {a : Ty} {r : Pred × List (Option Term × Ty)}
    {p : Pattern} (h : p.reflectMatch? B none a = some r) : p.toCore = .wild ∨ p.toCore = .var := by
  cases p <;> simp [Pattern.reflectMatch?, Pattern.toCore] at h ⊢

/-- 欄の事実（照合する値の観測と項が無い場合を含む形）: 腕の検査の観測（`scrutObservation`）で作る欄の事実は、腕の束縛を
置いた環境で真である。観測が無ければ事実は無く、項が無ければ、つながりを持てる構成子・記録・リストのパターンの照合の
写しが作れない。 -/
theorem fieldFacts_true_opt {cons : ConName → Option ConDecl} {ts : List Ty} {B : ReflectBodyEnv} {ι : SymbolModel}
    {η ηA : ObservationEnvModel} {Γ : Ctx} {δ : List Ty} {alts : List Alternative} {a : Ty} {s : Option Term}
    {c : Pred} {bs : List (Option Term × Ty)} {links : List FieldLink}
    (hvalid : LinksValid (Alternative.toCoreList alts) bs.length links)
    (hslots : ∀ alt ∈ alts, alt.slots = List.range alt.pat.binders)
    (hsorted : ∀ p ∈ fieldFacts bs.length (CheckPatterns.scrutObservation Γ) links, p.Sorted (bindParams Γ δ) none)
    (h : reflectAlternatives? B s a alts = some (c, bs)) (hc : c.interpret ι η = true)
    (hroot : ∀ st, s = some st → ηA 0 = st.interpret ι η)
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts (ηA.bindArgs (bs.map fun b => b.1.bind (Term.interpret ι η)))
      (bindParams Γ δ)) :
    ∀ p ∈ fieldFacts bs.length (CheckPatterns.scrutObservation Γ) links,
      p.interpret ι (ηA.bindArgs (bs.map fun b => b.1.bind (Term.interpret ι η))) = true := by
  rcases CheckPatterns.scrutObservation_cases Γ with ho | ho
  · rw [ho]; intro p hp; simp [fieldFacts] at hp
  · rw [ho] at hsorted ⊢
    cases s with
    | some st => exact fieldFacts_true hvalid hslots hsorted h hc (hroot st rfl) (ObservationEnvModel.MathCtxSubst.var_sort hη)
    | none =>
      intro p hp
      simp only [fieldFacts] at hp
      obtain ⟨link, hl, rfl⟩ := List.mem_map.mp hp
      have hv := hvalid link hl
      unfold FieldLink.Valid at hv
      have hone : ∀ alt', Alternative.toCoreList alts = [alt'] → ∃ salt, alts = [salt] ∧ salt.toCore = alt' := by
        intro alt' ha
        simp only [Alternative.toCoreList, List.map_eq_singleton_iff] at ha
        obtain ⟨salt, rfl, hs⟩ := ha
        exact ⟨salt, rfl, hs⟩
      cases hk : link.listKind with
      | none =>
        rw [hk] at hv
        obtain ⟨alt', halts, _, _, _, hbp, hne, _⟩ := hv
        obtain ⟨salt, rfl, rfl⟩ := hone alt' halts
        simp only [reflectAlternatives?] at h
        simp only [Alternative.toCore] at hbp
        have hnil : ∀ P i rs, BinderPath P i rs → P = .wild ∨ P = .var → rs = [] := by
          intro P i rs hb hP
          cases hb with
          | con => rcases hP with hP | hP <;> cases hP
          | _ => rfl
        exact absurd (hnil _ _ _ hbp (Pattern.reflectMatch?_none_toCore h)) hne
      | some kind =>
        rw [hk] at hv
        obtain ⟨alt', before, rest, after, halts, hpat, _⟩ := hv
        obtain ⟨salt, rfl, rfl⟩ := hone alt' halts
        simp only [reflectAlternatives?] at h
        simp only [Alternative.toCore] at hpat
        rcases Pattern.reflectMatch?_none_toCore h with hw | hw <;> rw [hw] at hpat <;> cases hpat

/-! ## 腕の列の言明 -/

/-- 腕の列の写しの場合の列の意味の、一つの入力・文脈・環境・経路・照合する値の項についての言明: 全ての検査の経路・案内・
照合する型・腕の型・効果・除外の条件について、腕の列の検査（照合する型は照合する値を文脈に積んだ後の型
`sr.shiftV 1 0`）が通り写しが作れ、写しの義務が全て `Obs` を満たし、写しの網羅の判定が通り、除外の条件の呼出しが条件を
満たし、除外の条件が真なら文脈の事実が真であれば、次が成り立つ。

- 場合の列の呼出しは条件を満たす。
- 除外の条件が真で、整数のパターンも guard も持たない選択肢のどれかの照合の条件が真なら（`Arms.reflectMatch_covered_of_cover`
  が与える）、guard が真の場合がある。
- guard が真の全ての場合の値は、腕の型の数学の意味（腕の環境で読む）を満たす。

腕の列は空でもよいので、場合が在ることは除外の条件と網羅の証拠の下で述べる。 -/
def Arms.MathMeaningAtIn (Obs : MetricObligation → Prop) (cons : ConName → Option ConDecl) (ι : SymbolModel)
    (ts : List Ty) (η : ObservationEnvModel) (Q : CallCond) (B : ReflectBodyEnv) (arms : Arms) (q : Check.Input)
    (rows : List Bool) (Δ : BuilderCtx) (C : TypeCtx) (Γ : Ctx) (Φ : List Pred) (R : Option Ty) (p : Position)
    (E : ReflectTermEnv) (path : List Pred) (s : Option Term) (ηΓ : ObservationEnvModel) : Prop :=
  ∀ (path' : List Nat) (g : Check.Guide) (sr b : Ty) (ε : Eff) (excl : Pred) (o : ReflectSlotOut),
    sr.Support (· ∈ q.formation.atoms) → b.Support (· ∈ q.formation.atoms) → g.Support q.formation.atoms →
    Check.checkArmsAt q rows Δ C Γ Φ R p path' arms (sr.shiftV 1 0) b ε g = true →
    arms.reflectCases? B E path s sr excl g = some o → o.ObligationsAll Obs → arms.reflectCoveredWith q g = true →
    excl.CallsAll ι η Q → (excl.interpret ι η = true → ∀ x ∈ Φ, x.interpret ι ηΓ = true) →
    ReflectCasesCallsAll ι η Q o.cases ∧
    (excl.interpret ι η = true →
      (∃ pat ∈ arms.reflectPlainPatterns, ∃ m bs, pat.reflectMatch? B s sr = some (m, bs) ∧ m.interpret ι η = true) →
      ∃ c ∈ o.cases, c.1.interpret ι η = true) ∧
    ∀ c ∈ o.cases, c.1.interpret ι η = true → MathMeaning cons ι ηΓ (b.subst ts []) (c.2.1.bind (Term.interpret ι η))

/-- 空の腕の列: 写しの場合の列は空で、網羅の証拠の選択肢も無い。 -/
theorem Arms.MathMeaningAtIn.nil {Obs : MetricObligation → Prop} {cons : ConName → Option ConDecl} {ι : SymbolModel}
    {ts : List Ty} {η : ObservationEnvModel} {Q : CallCond} {B : ReflectBodyEnv} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    {E : ReflectTermEnv} {path : List Pred} {s : Option Term} {ηΓ : ObservationEnvModel} :
    Arms.MathMeaningAtIn Obs cons ι ts η Q B .nil q rows Δ C Γ Φ R p E path s ηΓ := by
  intro path' g sr b ε excl o _ _ _ _ ho _ _ _ _
  simp only [Arms.reflectCases?] at ho
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp ho
  refine ⟨fun c hc => by simp at hc, fun _ ⟨pat, hp, _⟩ => ?_, fun c hc => by simp at hc⟩
  simp [Arms.reflectPlainPatterns] at hp

end Benitoite.Release.Refinement.Surface
