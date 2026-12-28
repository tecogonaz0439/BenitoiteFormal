import Benitoite.Release.Refinement.MathReadingFieldFacts
import Benitoite.Release.Refinement.MathReadingPatternArms

/-!
# 腕の列の言明

`match` の腕の列の写しの意味の言明（`Arms.MathMeaningAtIn`）と、腕の列の腕（空の列・guard の無い腕・guard のある腕）を
置く。腕の列は空でもよいので、場合が在ることは、除外の条件が真で、整数のパターンも guard も持たない選択肢のどれかの照合の
条件が真なとき（式の `match` では `Arms.reflectMatch_covered_of_cover` が与える）に述べる。文脈の事実は、除外の条件が
真のときに前提に置く。照合する値は、腕の文脈の照合する型（照合する型を一つずらした型）の意味を満たすことを前提に置く。

- `Pattern.reflectBindMeaning_scrutinee`: 照合する値が腕の文脈の照合する型の意味を満たせば、腕の検査の束縛の型（ずらした
  型で作る）の意味を、束縛の値が満たす（検査の束縛の型とずらしの入れ替え `CheckPatterns.patTy_shiftV` を使う）。
- `Arms.MathMeaningAtIn.consPlain`・`Arms.MathMeaningAtIn.consGuarded`: 腕の検査と写しの各枝（選択肢が一つの場合と、変数を
  束縛する選択肢が複数の場合）で、本体と残りの腕の列の言明から腕の列の言明を得る。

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
満たし、除外の条件が真なら文脈の事実が真で、照合する値が照合する型（腕の文脈の型）の意味を満たせば、次が成り立つ。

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
    MathMeaning cons ι ηΓ ((sr.shiftV 1 0).subst ts []) (s.bind (Term.interpret ι η)) →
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
  intro path' g sr b ε excl o _ _ _ _ ho _ _ _ _ _
  simp only [Arms.reflectCases?] at ho
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp ho
  refine ⟨fun c hc => by simp at hc, fun _ ⟨pat, hp, _⟩ => ?_, fun c hc => by simp at hc⟩
  simp [Arms.reflectPlainPatterns] at hp

/-! ## 照合する値を積んだ腕の環境での束縛の値の意味 -/

/-- 腕の束縛の値の意味: 腕の検査は照合する値を文脈に積んだ後の型 `sr.shiftV 1 0` でパターンを型付け、写しは `sr` で
照合する。型付けのずれ（`CheckPatterns.patTy_shiftV`）で、ずらす前の型の束縛型の列を取り、同じ型の場合の補題
（`Pattern.reflectBindMeaning_all`）を照合する値を除いた環境で当て、結論を腕の環境へ戻す（`MathMeaning.subst_shiftV_iff`）。 -/
theorem Pattern.reflectBindMeaning_scrutinee {cons : ConName → Option ConDecl} {ι : SymbolModel}
    {η ηX : ObservationEnvModel} {q : Check.Input} {B : ReflectBodyEnv} {ts : List Ty}
    (hcons : cons = q.D.core.cons) (hDp : ReflectPatternDeclsAgree q B) (hqs : q.formation.Sound q.D.core)
    (hrows : ∀ c cd, q.D.core.cons c = some cd → ∀ f ∈ cd.args, f.RowsIn (· < 0)) (hts : ∀ t ∈ ts, t.WF 0 0 0)
    {pat : Pattern} {sr : Ty} {δ : List Ty} {s : Option Term} {m : Pred} {bs : List (Option Term × Ty)}
    (hsr : sr.Support (· ∈ q.formation.atoms))
    (hδ : CheckPatterns.patTy q.formation q.D.core pat.toCore (sr.shiftV 1 0) = some δ)
    (hr : pat.reflectMatch? B s sr = some (m, bs)) (hm : m.interpret ι η = true)
    (hsv : MathMeaning cons ι ηX ((sr.shiftV 1 0).subst ts []) (s.bind (Term.interpret ι η))) :
    MathMeanings cons ι ηX (δ.map (·.subst ts [])) (bs.map fun b => b.1.bind (Term.interpret ι η)) := by
  rw [CheckPatterns.patTy_shiftV hqs 1 0 hsr] at hδ
  obtain ⟨δ0, hδ0, rfl⟩ := Option.map_eq_some_iff.mp hδ
  have hX : ∀ i, ηX (shiftIndex 1 0 i) = (fun i => ηX (i + 1)) i := fun i => by simp [shiftIndex]
  have hsv0 := (MathMeaning.subst_shiftV_iff hts hX sr _).mp hsv
  have hms := Pattern.reflectBindMeaning_all (ι := ι) (η := η) (ηΓ := fun i => ηX (i + 1)) (τs := ts) hcons hDp hqs
    hrows pat sr δ0 s m bs hsr hδ0 hr hm hsv0
  rw [List.map_map]
  exact MathMeanings.map_imp δ0 hms (fun a _ o h => (MathMeaning.subst_shiftV_iff hts hX a o).mpr h)

/-- 位置の列で選んだ型の列と値の列は、意味の対応を保つ。 -/
theorem MathMeanings.selectSlots {cons : ConName → Option ConDecl} {ι : SymbolModel} {η : ObservationEnvModel}
    {as : List Ty} {os : List (Option Observation)} (h : MathMeanings cons ι η as os) :
    (slots : List Nat) → {as' : List Ty} → {os' : List (Option Observation)} →
    selectSlots as slots = some as' → selectSlots os slots = some os' → MathMeanings cons ι η as' os'
  | [], _, _, ha, ho => by
    simp only [Benitoite.Release.Refinement.selectSlots, Option.some.injEq] at ha ho
    subst ha ho
    exact .nil
  | i :: is, _, _, ha, ho => by
    simp only [Benitoite.Release.Refinement.selectSlots, bind, Option.bind_eq_some_iff, pure,
      Option.some.injEq] at ha ho
    obtain ⟨a, hai, as1, has1, rfl⟩ := ha
    obtain ⟨o, hoi, os1, hos1, rfl⟩ := ho
    obtain ⟨o', ho', hm⟩ := MathMeanings.getElem? h hai
    rw [hoi, Option.some.injEq] at ho'
    subst ho'
    exact .cons hm (MathMeanings.selectSlots h is has1 hos1)

/-- 位置の列で選ぶ前の列に変数を束縛する選択肢が複数あれば、つながり（`FieldLink.Valid`）は無いので、欄の事実は無い。 -/
theorem fieldFacts_nil_of_not_single {alts : List Alternative} {n : Nat} {obs : Option Term}
    {links : List FieldLink} (hvalid : LinksValid (Alternative.toCoreList alts) n links)
    (hs : ∀ alt, alts ≠ [alt]) : fieldFacts n obs links = [] := by
  cases obs with
  | none => rfl
  | some t =>
    simp only [fieldFacts, List.map_eq_nil_iff]
    cases links with
    | nil => rfl
    | cons link rest =>
      exfalso
      have hv := hvalid link List.mem_cons_self
      unfold FieldLink.Valid at hv
      have hone : ∀ alt', Alternative.toCoreList alts ≠ [alt'] := by
        intro alt' ha
        simp only [Alternative.toCoreList, List.map_eq_singleton_iff] at ha
        obtain ⟨salt, rfl, _⟩ := ha
        exact hs salt rfl
      cases hk : link.listKind with
      | none =>
        rw [hk] at hv
        obtain ⟨alt', halts, _⟩ := hv
        exact hone alt' halts
      | some kind =>
        rw [hk] at hv
        obtain ⟨alt', _, _, _, halts, _⟩ := hv
        exact hone alt' halts

/-- 前の否定の連言が真で、ある選択肢の照合の条件が真なら、選ぶ条件の列のどれかが真である。 -/
theorem reflectSelectConds_exists {ι : SymbolModel} {η : ObservationEnvModel} {β : Type} {np : Pred}
    {ms : List (Pred × β)} (hnp : np.interpret ι η = true) {x : Pred × β} (hx : x ∈ ms)
    (hxt : x.1.interpret ι η = true) : ∃ r ∈ reflectSelectConds np ms, r.1.interpret ι η = true := by
  refine Classical.byContradiction fun hne => ?_
  have hall : ∀ r ∈ reflectSelectConds np ms, r.1.interpret ι η = false := by
    intro r hr
    cases hrt : r.1.interpret ι η with
    | false => rfl
    | true => exact absurd ⟨r, hr, hrt⟩ hne
  have := reflectSelectConds_false np ms hnp hall x hx
  rw [hxt] at this
  cases this

/-- 腕の検査の位置の列の条件: 腕の束縛型が作れれば、最初の選択肢の位置の列は恒等で、全ての選択肢の照合が通る。 -/
theorem CheckPatterns.altsTy_checkAlts {q : CheckFormation.Input} {P : Refinement.Program} {alts : List Alt} {a : Ty}
    {δ : List Ty} (h : CheckPatterns.altsTy q P alts a = some δ) : CheckPatterns.checkAlts q P alts a δ = true := by
  unfold CheckPatterns.altsTy at h
  obtain ⟨first, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨γ, _, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · next hc => cases h; exact hc
  · cases h

/-- 腕の束縛型が作れれば、選択肢が一つのとき、その位置の列は恒等である。 -/
theorem altsTy_single_slots {q : CheckFormation.Input} {P : Refinement.Program} {alt : Alternative} {a : Ty}
    {δ : List Ty} (h : CheckPatterns.altsTy q P (Alternative.toCoreList [alt]) a = some δ) :
    ∀ alt' ∈ [alt], alt'.slots = List.range alt'.pat.binders := by
  have hc := CheckPatterns.altsTy_checkAlts h
  simp only [Alternative.toCoreList, List.map_cons, List.map_nil, CheckPatterns.checkAlts, Bool.and_eq_true,
    decide_eq_true_eq] at hc
  intro alt' ha
  rw [List.mem_singleton] at ha
  subst ha
  exact hc.2.1

/-- 事実の検査（`factsWF`）が通れば、事実はどれも sort の検査を通る。 -/
theorem CheckPatterns.factsWF_sorted {q : CheckFormation.Input} {P : Refinement.Program} {C : TypeCtx} {Γ : Ctx} :
    {path : List Nat} → {Φ : List Pred} → CheckPatterns.factsWF q P C Γ path Φ = true → ∀ p ∈ Φ, p.Sorted Γ none
  | _, [], _ => by intro p hp; cases hp
  | _, x :: xs, h => by
    simp only [CheckPatterns.factsWF, Bool.and_eq_true, decide_eq_true_eq] at h
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact h.1.1.1
    · exact CheckPatterns.factsWF_sorted h.2 p hp

/-- 選択肢が一つでなければ、選択肢の列の照合の写しは束縛を持たない。 -/
theorem reflectAlternatives?_multi_nil {B : ReflectBodyEnv} {s : Option Term} {a : Ty} :
    {alts : List Alternative} → {c : Pred} → {bs : List (Option Term × Ty)} →
    reflectAlternatives? B s a alts = some (c, bs) → (∀ alt, alts ≠ [alt]) → bs = []
  | [alt], _, _, _, hs => absurd rfl (hs alt)
  | [], _, _, h, _ | _ :: _ :: _, _, _, h, _ => by
    unfold reflectAlternatives? at h
    obtain ⟨rs, _, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact h.2.symm
    · cases h

theorem alts_single_or {α : Type} (xs : List α) : (∃ x, xs = [x]) ∨ ∀ x, xs ≠ [x] := by
  match xs with
  | [x] => exact .inl ⟨x, rfl⟩
  | [] => exact .inr fun _ h => by cases h
  | _ :: _ :: _ => exact .inr fun _ h => by simp at h

/-- 選ぶ条件の列の各要素は、同じ束縛の選択肢の照合の条件から作られ、選ぶ条件が真なら照合の条件も真である。 -/
theorem reflectSelectConds_mem {ι : SymbolModel} {η : ObservationEnvModel} {β : Type} :
    (np : Pred) → (ms : List (Pred × β)) → ∀ r ∈ reflectSelectConds np ms,
      ∃ x ∈ ms, r.2 = x.2 ∧ (r.1.interpret ι η = true → x.1.interpret ι η = true)
  | _, [] => by simp [reflectSelectConds]
  | np, (m, b) :: rest => by
      intro r hr
      simp only [reflectSelectConds, List.mem_cons] at hr
      rcases hr with rfl | hr
      · exact ⟨(m, b), List.mem_cons_self, rfl, fun h => (reflectAnd_interpret h).1⟩
      · obtain ⟨x, hx, he, hxt⟩ := reflectSelectConds_mem _ rest r hr
        exact ⟨x, List.mem_cons_of_mem _ hx, he, hxt⟩

/-- 選択肢を複数持つ腕の選んだ束縛の値の意味: 選ぶ条件が真なら、選んだ束縛の値の列は腕の束縛型の列の意味を満たす。 -/
theorem reflectAltSelections?_bindMeaning {cons : ConName → Option ConDecl} {ι : SymbolModel}
    {η ηX : ObservationEnvModel} {q : Check.Input} {B : ReflectBodyEnv} {ts : List Ty}
    (hcons : cons = q.D.core.cons) (hDp : ReflectPatternDeclsAgree q B) (hqs : q.formation.Sound q.D.core)
    (hrows : ∀ c cd, q.D.core.cons c = some cd → ∀ f ∈ cd.args, f.RowsIn (· < 0)) (hts : ∀ t ∈ ts, t.WF 0 0 0)
    {alts : List Alternative} {sr : Ty} {δ : List Ty} {s : Option Term} {sel : List (Pred × List (Option Term × Ty))}
    (hsr : sr.Support (· ∈ q.formation.atoms))
    (hδ : CheckPatterns.altsTy q.formation q.D.core (Alternative.toCoreList alts) (sr.shiftV 1 0) = some δ)
    (hsel : reflectAltSelections? B s sr alts = some sel)
    (hsv : MathMeaning cons ι ηX ((sr.shiftV 1 0).subst ts []) (s.bind (Term.interpret ι η)))
    {r : Pred × List (Option Term × Ty)} (hr : r ∈ sel) (hrt : r.1.interpret ι η = true) :
    MathMeanings cons ι ηX (δ.map (·.subst ts [])) (r.2.map fun b => b.1.bind (Term.interpret ι η)) := by
  unfold reflectAltSelections? at hsel
  obtain ⟨ms, hms, rfl⟩ := Option.map_eq_some_iff.mp hsel
  obtain ⟨x, hx, he, hxt⟩ := reflectSelectConds_mem (ι := ι) (η := η) _ ms r hr
  obtain ⟨alt, halt, hfa⟩ := reflectMapM_mem hms x hx
  obtain ⟨⟨m, bsA⟩, hmb, hfa⟩ := Option.bind_eq_some_iff.mp hfa
  obtain ⟨bs', hbs', rfl⟩ := Option.map_eq_some_iff.mp hfa
  obtain ⟨γ, hγ, _, hγs⟩ := CheckPatterns.altsTy_each hqs ((Ty.support_shiftV_iff _ _ _ _).mpr hsr) hδ
    (List.mem_map.mpr ⟨alt, halt, rfl⟩ : alt.toCore ∈ Alternative.toCoreList alts)
  have hms' := Pattern.reflectBindMeaning_scrutinee (ηX := ηX) hcons hDp hqs hrows hts hsr hγ hmb (hxt hrt) hsv
  simp only [Alternative.toCore] at hγs
  rw [he]
  refine MathMeanings.selectSlots hms' alt.slots ?_ ?_
  · rw [selectSlots_map, hγs]; rfl
  · rw [selectSlots_map, hbs']; rfl

set_option maxHeartbeats 4000000 in
/-- guard の無い腕（`Arms_plain`）: 本体の言明と残りの腕の列の言明から、腕の列の言明を得る。本体は、腕の束縛型 `δ` を
足した文脈・束縛の値を置いた腕の環境・束縛を積んだ局所の列・経路 `excl ∧ c`（選択肢が複数なら `excl ∧ Sᵢ`）で読む。
本体の文脈の事実は、欄の事実・照合した事実・腕の文脈の事実である。残りの腕には除外の事実を足した文脈の事実と、除外の
条件 `excl ∧ ¬c`（`excl ∧ ¬⋁ᵢ Sᵢ`）を渡す。 -/
theorem Arms.MathMeaningAtIn.consPlain {Obs : MetricObligation → Prop} {cons : ConName → Option ConDecl}
    {ι : SymbolModel} {ts : List Ty} {η : ObservationEnvModel} {Q : CallCond} {B : ReflectBodyEnv} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    {E : ReflectTermEnv} {path : List Pred} {s : Option Term} {ηΓ : ObservationEnvModel}
    {alts : List Alternative} {body : Block} {rest : Arms}
    (hcons : cons = q.D.core.cons) (hDp : ReflectPatternDeclsAgree q B) (hqs : q.formation.Sound q.D.core)
    (hrows : ∀ c cd, q.D.core.cons c = some cd → ∀ f ∈ cd.args, f.RowsIn (· < 0))
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hL : E.MathLocals ι η ηΓ Γ)
    (hQ : E.LocalsCallsAll ι η Q path) (hp : ∀ x ∈ path, x.interpret ι η = true)
    (hroot : ∀ st, s = some st → ηΓ 0 = st.interpret ι η) (hsC : ∀ t, s = some t → t.CallsAll Q)
    (ihb : ∀ (δ : List Ty) (Φ' : List Pred) (bs : List (Option Term × Ty)) (path₁ : List Pred),
      ObservationEnvModel.MathCtxSubst cons ι ts (ηΓ.bindArgs (bs.map fun b => b.1.bind (Term.interpret ι η)))
        (bindParams Γ δ) →
      (∀ x ∈ Φ', x.interpret ι (ηΓ.bindArgs (bs.map fun b => b.1.bind (Term.interpret ι η))) = true) →
      (E.pushAll bs).MathLocals ι η (ηΓ.bindArgs (bs.map fun b => b.1.bind (Term.interpret ι η))) (bindParams Γ δ) →
      (E.pushAll bs).LocalsCallsAll ι η Q path₁ → (∀ x ∈ path₁, x.interpret ι η = true) →
      Block.MathMeaningAtIn Obs cons ι ts η Q B body q rows (localExtend δ.length Δ) C (bindParams Γ δ) Φ'
        (R.map (Ty.shiftV δ.length 0)) p (E.pushAll bs) path₁
        (ηΓ.bindArgs (bs.map fun b => b.1.bind (Term.interpret ι η))))
    (ihr : ∀ Φ', Arms.MathMeaningAtIn Obs cons ι ts η Q B rest q rows Δ C Γ Φ' R p E path s ηΓ) :
    Arms.MathMeaningAtIn Obs cons ι ts η Q B (.cons alts none body rest) q rows Δ C Γ Φ R p E path s ηΓ := by
  intro path' g sr b ε excl o hsr hbs hg hc ho hObs hcvr hexC hexΦ hsv
  have hpeel := Check.checkArmsAt_reflectPeel hc
  unfold Arms.reflectCases? at ho
  obtain ⟨gs, hgs, hoa⟩ := Option.bind_eq_some_iff.mp ho
  clear ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
  · rw [hpeel] at hu
    subst hu
    rw [Check.checkArmsAt.eq_def] at hc
    simp at hc
  · rw [hpeel] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    obtain ⟨gb, gr, rfl⟩ : ∃ gb gr, gs = [gb, gr] := by
      match gs, hl with
      | [gb, gr], _ => exact ⟨gb, gr, rfl⟩
    have hc0 := hc
    rw [Check.checkArmsAt.eq_def] at hc0
    simp only at hc0
    obtain ⟨δ, hδ⟩ : ∃ δ, CheckPatterns.altsTy q.formation q.D.core (Alternative.toCoreList alts) (sr.shiftV 1 0) =
        some δ := by
      cases hδ : CheckPatterns.altsTy q.formation q.D.core (Alternative.toCoreList alts) (sr.shiftV 1 0) with
      | none => simp [hδ] at hc0
      | some δ => exact ⟨δ, rfl⟩
    simp only [hδ, Check.allChecks, Bool.and_eq_true, Bool.and_true, decide_eq_true_eq] at hc0
    obtain ⟨-, hlv, hfw, -, hcb, hcr⟩ := hc0
    have hlv' := (CheckPatterns.linksValid_spec _ _ _).mp hlv
    have hfs := CheckPatterns.factsWF_sorted hfw
    have hgb : gb.Support q.formation.atoms := by
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      exact hg.2.1
    have hgr : gr.Support q.formation.atoms := by
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      exact hg.2.2.1
    have hcovb : body.reflectCoveredWith q gb = true := by
      simp only [Arms.reflectCoveredWith, Bool.and_eq_true] at hcvr
      exact hcvr.1
    have hcovr : rest.reflectCoveredWith q gr = true := by
      simp only [Arms.reflectCoveredWith, Bool.and_eq_true] at hcvr
      exact hcvr.2
    have hv0 : ∀ st, s = some st → (Term.var 0).interpret ι ηΓ = st.interpret ι η := fun st hs => hroot st hs
    -- 本体: 束縛の値の意味と文脈の事実から、本体の場合の列の意味を得る。
    have hbody : ∀ (bs : List (Option Term × Ty)) (here : Pred) (ob : ReflectSlotOut),
        MathMeanings cons ι ηΓ (δ.map (·.subst ts [])) (bs.map fun b => b.1.bind (Term.interpret ι η)) →
        δ.map Ty.reflectSlot = bs.map (fun x => x.2.reflectSlot) →
        (∀ b ∈ bs, ∀ t, b.1 = some t → t.CallsAll Q) →
        (∀ x ∈ fieldFacts δ.length (CheckPatterns.scrutObservation Γ) (hh.fieldLinks 0) ++
            liftMany δ.length (pathFacts (CheckPatterns.scrutObservation Γ)
              (matchedTests (Alternative.toCoreList alts)) ++ Φ),
          x.interpret ι (ηΓ.bindArgs (bs.map fun b => b.1.bind (Term.interpret ι η))) = true) →
        body.reflectCases? B (E.pushAll bs) (reflectPathWith path here) (reflectChild [gb, gr] 0) = some ob →
        ob.ObligationsAll Obs → here.interpret ι η = true →
        ReflectCasesMeaning ι η Q (MathMeaning cons ι ηΓ (b.subst ts [])) ob.cases := by
      intro bs here ob hms hsl hbC hΦb hob hObs' hh
      have hlen : (bs.map fun b => b.1.bind (Term.interpret ι η)).length = δ.length := by
        simpa using (MathMeanings.length_eq hms)
      have hm := ihb δ _ bs (reflectPathWith path here) (ObservationEnvModel.MathCtxSubst.bindParams hη hms) hΦb
        (hL.pushAll hsl) (ReflectTermEnv.LocalsCallsAll.pushAll bs hQ.extend (fun _ => hbC))
        (reflectPathWith_of_interpret hp hh) (Check.child path' 0) gb (b.shiftV δ.length 0) (ε.shiftV δ.length 0) ob
        ((Ty.support_shiftV_iff _ _ _ _).mpr hbs) hgb hcb (by simpa [reflectChild] using hob) hObs' hcovb
      refine hm.mono fun v hv => ?_
      rw [Ty.subst, substAt_shiftV_closed hη.1 (by simp) b 0 δ.length, ← hlen] at hv
      exact MathMeaning.unshift_bindArgs _ hv
    have hrest : ∀ ex orest, ex.CallsAll ι η Q →
        (ex.interpret ι η = true → ∀ x ∈ pathFacts (CheckPatterns.scrutObservation Γ)
          (excludedTests (Alternative.toCoreList alts)) ++ Φ, x.interpret ι ηΓ = true) →
        rest.reflectCases? B E path s sr ex (reflectChild [gb, gr] 1) = some orest → orest.ObligationsAll Obs → _ :=
      fun ex orest hexC' hexΦ' hor hObs' => ihr _ (Check.child path' 1) gr sr b ε ex orest hsr hbs hgr hcr
        (by simpa [reflectChild] using hor) hObs' hcovr hexC' hexΦ' hsv
    -- 照合する値の観測の事実は、照合する値の項の観測の事実として読む。
    have hobs : ∀ (T : List PathTest) (η' : ObservationEnvModel),
        (∀ f ∈ pathFacts (some (.var 0)) T, f.interpret ι η' = true) →
        ∀ f ∈ pathFacts (CheckPatterns.scrutObservation Γ) T, f.interpret ι η' = true := by
      intro T η' hT f hf
      rcases CheckPatterns.scrutObservation_cases Γ with ho' | ho'
      · rw [ho'] at hf; simp [pathFacts] at hf
      · rw [ho'] at hf; exact hT f hf
    cases halt : reflectAlternatives? B s sr alts with
    | some cb =>
      obtain ⟨c, bs⟩ := cb
      rw [halt] at hoa
      dsimp only at hoa
      obtain ⟨ob, hob, hoa⟩ := Option.bind_eq_some_iff.mp hoa
      obtain ⟨orest, hor, rfl⟩ := Option.map_eq_some_iff.mp hoa
      have hcC := reflectAlternatives?_callsAll (ι := ι) (η := η) hsC halt
      have hslots : δ.map Ty.reflectSlot = bs.map (fun x => x.2.reflectSlot) :=
        reflectAlternatives?_bindSlots hDp hqs hsr alts hδ halt
      -- 束縛の値の意味（選択肢が一つなら最初の選択肢、複数なら束縛は空）。
      have hms : c.interpret ι η = true →
          MathMeanings cons ι ηΓ (δ.map (·.subst ts [])) (bs.map fun b => b.1.bind (Term.interpret ι η)) := by
        intro hct
        rcases alts_single_or alts with ⟨alt, rfl⟩ | hs
        · exact Pattern.reflectBindMeaning_scrutinee hcons hDp hqs hrows hη.1 hsr
            (CheckPatterns.altsTy_head (first := alt.toCore) (rest := []) hδ) halt hct hsv
        · have hb0 := reflectAlternatives?_multi_nil halt hs
          subst hb0
          have hδ0 : δ = [] := by simpa using hslots
          subst hδ0
          exact .nil
      have hexcl' : ∀ hT : (reflectAnd excl (reflectNot c)).interpret ι η = true,
          ∀ x ∈ pathFacts (CheckPatterns.scrutObservation Γ) (excludedTests (Alternative.toCoreList alts)) ++ Φ,
            x.interpret ι ηΓ = true := by
        intro hT x hx
        have hcf : c.interpret ι η = false := by
          have := (reflectAnd_interpret hT).2
          rw [reflectNot_interpret] at this
          simpa using this
        rcases List.mem_append.mp hx with hx | hx
        · exact hobs _ _ (excludedFacts_true_opt halt hcf hv0) x hx
        · exact hexΦ (reflectAnd_interpret hT).1 x hx
      have hR := hrest _ orest (reflectAnd_callsAll hexC (fun _ => reflectNot_callsAll hcC.1)) hexcl' hor
        (hObs.of_sub fun _ hm' => List.mem_append_right _ hm')
      have hstep : (reflectAnd excl c).interpret ι η = true →
          ReflectCasesMeaning ι η Q (MathMeaning cons ι ηΓ (b.subst ts [])) ob.cases := by
        intro hh
        have hct := (reflectAnd_interpret hh).2
        have hext := (reflectAnd_interpret hh).1
        refine hbody bs _ ob (hms hct) hslots hcC.2 ?_ hob (hObs.of_sub fun _ hm' => List.mem_append_left _ hm') hh
        intro x hx0
        rcases List.mem_append.mp hx0 with hx | hx
        · have hlen : bs.length = δ.length := by simpa using congrArg List.length hslots.symm
          clear hx0
          rcases alts_single_or alts with ⟨alt, rfl⟩ | hs
          · rw [← hlen] at hx hfs hlv'
            exact fieldFacts_true_opt hlv' (altsTy_single_slots hδ) hfs halt hct
              (fun st hs => hroot st hs) (ObservationEnvModel.MathCtxSubst.bindParams hη (hms hct)) x hx
          · rw [fieldFacts_nil_of_not_single hlv' hs] at hx
            cases hx
        · have hlen : (bs.map fun b => b.1.bind (Term.interpret ι η)).length = δ.length := by
            simpa using (MathMeanings.length_eq (hms hct))
          rw [← hlen] at hx
          refine liftMany_interpret_bindArgs ?_ _ x hx
          intro y hy
          rcases List.mem_append.mp hy with hy | hy
          · exact hobs _ _ (matchedFacts_true_opt halt hct hv0) y hy
          · exact hexΦ hext y hy
      refine ⟨?_, ?_, ?_⟩
      · exact ReflectCasesCallsAll.append
          (reflectLive_callsAll (guarded_callsAll (reflectAnd_callsAll hexC (fun _ => hcC.1)) (fun hh => (hstep hh).1)))
          hR.1
      · intro hext ⟨pat, hpat, m, bs', hpm, hmt⟩
        cases hct : c.interpret ι η with
        | true =>
          have hh := reflectAnd_interpret_of hext hct
          obtain ⟨c', hc', hg'⟩ := (hstep hh).2.1
          exact ⟨_, List.mem_append_left _ (reflectLive_mem_of_interpret (List.mem_map_of_mem hc')
            (reflectAnd_interpret_of hh hg')), reflectAnd_interpret_of hh hg'⟩
        | false =>
          have hT : (reflectAnd excl (reflectNot c)).interpret ι η = true :=
            reflectAnd_interpret_of hext (by rw [reflectNot_interpret, hct]; rfl)
          simp only [Arms.reflectPlainPatterns, List.mem_append, List.mem_filter, List.mem_map] at hpat
          rcases hpat with ⟨⟨alt, halt', rfl⟩, _⟩ | hpat
          · obtain ⟨m', bs'', hm', hmf⟩ := reflectAlternatives?_false halt hct alt halt'
            rw [hpm] at hm'
            cases hm'
            rw [hmt] at hmf
            cases hmf
          · obtain ⟨c', hc', hg'⟩ := hR.2.1 hT ⟨pat, hpat, m, bs', hpm, hmt⟩
            exact ⟨c', List.mem_append_right _ hc', hg'⟩
      · intro c' hc' hg'
        rcases List.mem_append.mp hc' with hc' | hc'
        · obtain ⟨c0, hc0, rfl, hh, hc0g⟩ := guarded_interpret (reflectLive_mem hc') hg'
          exact (hstep hh).2.2 c0 hc0 hc0g
        · exact hR.2.2 c' hc' hg'
    | none =>
      rw [halt] at hoa
      dsimp only at hoa
      obtain ⟨sel, hsel, hoa⟩ := Option.bind_eq_some_iff.mp hoa
      obtain ⟨rs, hrs, hoa⟩ := Option.bind_eq_some_iff.mp hoa
      obtain ⟨orest, hor, rfl⟩ := Option.map_eq_some_iff.mp hoa
      have hselC := reflectAltSelections?_callsAll (ι := ι) (η := η) hsC hsel
      have hslotsS := reflectAltSelections?_bindSlots hDp hqs hsr hδ hsel
      have hns : ∀ alt, alts ≠ [alt] := by
        intro alt he
        subst he
        obtain ⟨r, hr⟩ := reflectAltSelections?_each hsel alt List.mem_cons_self
        simp only [reflectAlternatives?] at halt
        rw [halt] at hr
        cases hr
      have hscC : (reflectOrList (sel.map Prod.fst)).CallsAll ι η Q := by
        refine reflectOrList_callsAll _ (fun x hx => ?_)
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact (hselC y hy).1
      have hexcl' : ∀ hT : (reflectAnd excl (reflectNot (reflectOrList (sel.map Prod.fst)))).interpret ι η = true,
          ∀ x ∈ pathFacts (CheckPatterns.scrutObservation Γ) (excludedTests (Alternative.toCoreList alts)) ++ Φ,
            x.interpret ι ηΓ = true := by
        intro hT x hx
        have hcf : (reflectOrList (sel.map Prod.fst)).interpret ι η = false := by
          have := (reflectAnd_interpret hT).2
          rw [reflectNot_interpret] at this
          simpa using this
        rcases List.mem_append.mp hx with hx | hx
        · exact hobs _ _ (excludedFacts_true_selections_opt hsel hcf hv0) x hx
        · exact hexΦ (reflectAnd_interpret hT).1 x hx
      have hR := hrest _ orest (reflectAnd_callsAll hexC (fun _ => reflectNot_callsAll hscC)) hexcl' hor
        (hObs.of_sub fun _ hm' => List.mem_append_right _ hm')
      -- 選択肢ごとの本体。
      have hstep : ∀ y ∈ sel, ∀ ob, body.reflectCases? B (E.pushAll y.2) (reflectPathWith path (reflectAnd excl y.1))
            (reflectChild [gb, gr] 0) = some ob →
          (∀ ob' ∈ ob.obligations, ob' ∈ rs.flatMap Prod.snd) →
          (reflectAnd excl y.1).interpret ι η = true →
          ReflectCasesMeaning ι η Q (MathMeaning cons ι ηΓ (b.subst ts [])) ob.cases := by
        intro y hy ob hob hsub hh
        have hyt := (reflectAnd_interpret hh).2
        have hext := (reflectAnd_interpret hh).1
        have hms := reflectAltSelections?_bindMeaning hcons hDp hqs hrows hη.1 hsr hδ hsel hsv hy hyt
        refine hbody y.2 _ ob hms (hslotsS y hy) (hselC y hy).2 ?_ hob
          (hObs.of_sub fun _ hm' => List.mem_append_left _ (hsub _ hm')) hh
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · rw [fieldFacts_nil_of_not_single hlv' hns] at hx
          cases hx
        · have hlen : (y.2.map fun b => b.1.bind (Term.interpret ι η)).length = δ.length := by
            simpa using (MathMeanings.length_eq hms)
          rw [← hlen] at hx
          refine liftMany_interpret_bindArgs ?_ _ x hx
          intro z hz
          rcases List.mem_append.mp hz with hz | hz
          · exact hobs _ _ (matchedFacts_true_selections_opt hsel hy hyt hv0) z hz
          · exact hexΦ hext z hz
      have hrsm : ∀ x ∈ rs, ∃ y ∈ sel, ∃ ob, body.reflectCases? B (E.pushAll y.2)
            (reflectPathWith path (reflectAnd excl y.1)) (reflectChild [gb, gr] 0) = some ob ∧
          x = (reflectLive (ob.cases.map (ReflectSlotCase.guarded (reflectAnd excl y.1))), ob.obligations) := by
        intro x hx
        obtain ⟨y, hy, hx'⟩ := reflectMapM_mem hrs x hx
        obtain ⟨ob, hob, rfl⟩ := Option.map_eq_some_iff.mp hx'
        exact ⟨y, hy, ob, hob, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · refine ReflectCasesCallsAll.append (ReflectCasesCallsAll.flatMap fun x hx => ?_) hR.1
        obtain ⟨y, hy, ob, hob, rfl⟩ := hrsm x hx
        exact reflectLive_callsAll (guarded_callsAll (reflectAnd_callsAll hexC (fun _ => (hselC y hy).1))
          (fun hh => (hstep y hy ob hob (fun _ hm' => List.mem_flatMap.mpr ⟨_, hx, hm'⟩) hh).1))
      · intro hext ⟨pat, hpat, m, bs', hpm, hmt⟩
        cases hsct : (reflectOrList (sel.map Prod.fst)).interpret ι η with
        | true =>
          obtain ⟨si, hsi, hsit⟩ := (reflectOrList_interpret _).mp hsct
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hsi
          obtain ⟨x, hx, hfx⟩ := mapM_some_of_mem hrs y hy
          obtain ⟨ob, hob, rfl⟩ := Option.map_eq_some_iff.mp hfx
          have hh := reflectAnd_interpret_of hext hsit
          obtain ⟨c', hc', hg'⟩ := (hstep y hy ob hob (fun _ hm' => List.mem_flatMap.mpr ⟨_, hx, hm'⟩) hh).2.1
          exact ⟨_, List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, hx, reflectLive_mem_of_interpret
            (List.mem_map_of_mem hc') (reflectAnd_interpret_of hh hg')⟩), reflectAnd_interpret_of hh hg'⟩
        | false =>
          have hT : (reflectAnd excl (reflectNot (reflectOrList (sel.map Prod.fst)))).interpret ι η = true :=
            reflectAnd_interpret_of hext (by rw [reflectNot_interpret, hsct]; rfl)
          simp only [Arms.reflectPlainPatterns, List.mem_append, List.mem_filter, List.mem_map] at hpat
          rcases hpat with ⟨⟨alt, halt', rfl⟩, _⟩ | hpat
          · exfalso
            have hsel' := hsel
            unfold reflectAltSelections? at hsel'
            obtain ⟨ms, hms, hsel'⟩ := Option.map_eq_some_iff.mp hsel'
            obtain ⟨x, hx, hfx⟩ := mapM_some_of_mem hms alt halt'
            obtain ⟨⟨m', bsA⟩, hmb, hfx⟩ := Option.bind_eq_some_iff.mp hfx
            obtain ⟨bs'', _, rfl⟩ := Option.map_eq_some_iff.mp hfx
            rw [hpm] at hmb
            cases hmb
            obtain ⟨r, hr, hrt⟩ := reflectSelectConds_exists (ι := ι) (η := η) (np := .truth)
              (by simp [Pred.interpret, Pred.atomValue]) hx hmt
            rw [hsel'] at hr
            have := (reflectOrList_interpret (ι := ι) (η := η) _).mpr ⟨r.1, List.mem_map_of_mem hr, hrt⟩
            rw [hsct] at this
            cases this
          · obtain ⟨c', hc', hg'⟩ := hR.2.1 hT ⟨pat, hpat, m, bs', hpm, hmt⟩
            exact ⟨c', List.mem_append_right _ hc', hg'⟩
      · intro c' hc' hg'
        rcases List.mem_append.mp hc' with hc' | hc'
        · obtain ⟨x, hx, hcx⟩ := List.mem_flatMap.mp hc'
          obtain ⟨y, hy, ob, hob, rfl⟩ := hrsm x hx
          obtain ⟨c0, hc0, rfl, hh, hc0g⟩ := guarded_interpret (reflectLive_mem hcx) hg'
          exact (hstep y hy ob hob (fun _ hm' => List.mem_flatMap.mpr ⟨_, hx, hm'⟩) hh).2.2 c0 hc0 hc0g
        · exact hR.2.2 c' hc' hg'

/-- guard の真の条件: guard の写しの場合の列が真偽値の篩型の意味を満たし、場合の列が真になる条件が真なら、篩の述語を
真の値で開いた述語は真である。 -/
theorem guardPred_open_true {cons : ConName → Option ConDecl} {ι : SymbolModel} {η ηB : ObservationEnvModel}
    {Q : CallCond} {ts : List Ty} {pred pg : Pred} {cs : List ReflectSlotCase}
    (hm : ReflectCasesMeaning ι η Q (MathMeaning cons ι ηB ((Ty.refined (.base .boolean) pred).subst ts [])) cs)
    (hpg : reflectCasesPred? cs = some pg) (ht : pg.interpret ι η = true) :
    (pred.open (.boolean true)).interpret ι ηB = true := by
  obtain ⟨c, hc, hg, hv⟩ := (reflectCasesPred?_interpret hpg).mp ht
  have hmv := hm.2.2 c hc hg
  rw [hv] at hmv
  have hp := (MathMeaning.subst_refined_iff.mp hmv).2
  rw [Pred.interpret_open]
  exact (Pred.interpret_conjuncts _ _).mpr hp

set_option maxHeartbeats 4000000 in
/-- guard のある腕（`Arms_guarded`）: guard の式の言明・本体の言明・残りの腕の列の言明から、腕の列の言明を得る。guard は
束縛を積んだ文脈の継続を隠した文脈で、経路 `excl ∧ c`（選択肢が複数なら `excl ∧ Sᵢ`）で読み、その真の条件 `pg` を足した
経路で本体を読む。本体の文脈の事実は、guard の篩の述語を真の値で開いた述語と、欄の事実・照合した事実・腕の文脈の事実
である。残りの腕には、腕の文脈の事実と除外の条件 `excl ∧ ¬(c ∧ pg)`（`excl ∧ ¬⋁ᵢ (Sᵢ ∧ Gᵢ)`）を渡す。guard のある腕の
選択肢は、網羅の証拠の選択肢（`Arms.reflectPlainPatterns`）に入らない。 -/
theorem Arms.MathMeaningAtIn.consGuarded {Obs : MetricObligation → Prop} {cons : ConName → Option ConDecl}
    {ι : SymbolModel} {ts : List Ty} {η : ObservationEnvModel} {Q : CallCond} {B : ReflectBodyEnv} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    {E : ReflectTermEnv} {path : List Pred} {s : Option Term} {ηΓ : ObservationEnvModel}
    {alts : List Alternative} {guard : Expr} {body : Block} {rest : Arms}
    (hcons : cons = q.D.core.cons) (hDp : ReflectPatternDeclsAgree q B) (hqs : q.formation.Sound q.D.core)
    (hrows : ∀ c cd, q.D.core.cons c = some cd → ∀ f ∈ cd.args, f.RowsIn (· < 0))
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hL : E.MathLocals ι η ηΓ Γ)
    (hQ : E.LocalsCallsAll ι η Q path) (hp : ∀ x ∈ path, x.interpret ι η = true)
    (hroot : ∀ st, s = some st → ηΓ 0 = st.interpret ι η) (hsC : ∀ t, s = some t → t.CallsAll Q)
    (ihg : ∀ (δ : List Ty) (Φ' : List Pred) (bs : List (Option Term × Ty)) (path₁ : List Pred),
      ObservationEnvModel.MathCtxSubst cons ι ts (ηΓ.bindArgs (bs.map fun b => b.1.bind (Term.interpret ι η)))
        (bindParams Γ δ) →
      (∀ x ∈ Φ', x.interpret ι (ηΓ.bindArgs (bs.map fun b => b.1.bind (Term.interpret ι η))) = true) →
      (E.pushAll bs).MathLocals ι η (ηΓ.bindArgs (bs.map fun b => b.1.bind (Term.interpret ι η))) (bindParams Γ δ) →
      (E.pushAll bs).LocalsCallsAll ι η Q path₁ → (∀ x ∈ path₁, x.interpret ι η = true) →
      Expr.MathMeaningAtIn Obs cons ι ts η Q B guard q rows (localExtend δ.length Δ) C (hideConts (bindParams Γ δ)) Φ'
        none .other (E.pushAll bs) path₁ (ηΓ.bindArgs (bs.map fun b => b.1.bind (Term.interpret ι η))))
    (ihb : ∀ (δ : List Ty) (Φ' : List Pred) (bs : List (Option Term × Ty)) (path₁ : List Pred),
      ObservationEnvModel.MathCtxSubst cons ι ts (ηΓ.bindArgs (bs.map fun b => b.1.bind (Term.interpret ι η)))
        (bindParams Γ δ) →
      (∀ x ∈ Φ', x.interpret ι (ηΓ.bindArgs (bs.map fun b => b.1.bind (Term.interpret ι η))) = true) →
      (E.pushAll bs).MathLocals ι η (ηΓ.bindArgs (bs.map fun b => b.1.bind (Term.interpret ι η))) (bindParams Γ δ) →
      (E.pushAll bs).LocalsCallsAll ι η Q path₁ → (∀ x ∈ path₁, x.interpret ι η = true) →
      Block.MathMeaningAtIn Obs cons ι ts η Q B body q rows (localExtend δ.length Δ) C (bindParams Γ δ) Φ'
        (R.map (Ty.shiftV δ.length 0)) p (E.pushAll bs) path₁
        (ηΓ.bindArgs (bs.map fun b => b.1.bind (Term.interpret ι η))))
    (ihr : ∀ Φ', Arms.MathMeaningAtIn Obs cons ι ts η Q B rest q rows Δ C Γ Φ' R p E path s ηΓ) :
    Arms.MathMeaningAtIn Obs cons ι ts η Q B (.cons alts (some guard) body rest) q rows Δ C Γ Φ R p E path s ηΓ := by
  intro path' g sr b ε excl o hsr hbs hg hc ho hObs hcvr hexC hexΦ hsv
  have hpeel := Check.checkArmsAt_reflectPeel hc
  unfold Arms.reflectCases? at ho
  obtain ⟨gs, hgs, hoa⟩ := Option.bind_eq_some_iff.mp ho
  clear ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
  · rw [hpeel] at hu
    subst hu
    rw [Check.checkArmsAt.eq_def] at hc
    simp at hc
  · rw [hpeel] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    obtain ⟨gg, gb, gr, rfl⟩ : ∃ gg gb gr, gs = [gg, gb, gr] := by
      match gs, hl with
      | [gg, gb, gr], _ => exact ⟨gg, gb, gr, rfl⟩
    have hc0 := hc
    rw [Check.checkArmsAt.eq_def] at hc0
    simp only at hc0
    obtain ⟨δ, hδ⟩ : ∃ δ, CheckPatterns.altsTy q.formation q.D.core (Alternative.toCoreList alts) (sr.shiftV 1 0) =
        some δ := by
      cases hδ : CheckPatterns.altsTy q.formation q.D.core (Alternative.toCoreList alts) (sr.shiftV 1 0) with
      | none => simp [hδ] at hc0
      | some δ => exact ⟨δ, rfl⟩
    simp only [hδ, Check.allChecks, Bool.and_eq_true, Bool.and_true, decide_eq_true_eq] at hc0
    obtain ⟨-, hlv, hfw, -, -, hcg, hcb, hcr⟩ := hc0
    have hlv' := (CheckPatterns.linksValid_spec _ _ _).mp hlv
    have hfs := CheckPatterns.factsWF_sorted hfw
    have hgg : gg.Support q.formation.atoms := by
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      exact hg.2.1
    have hgb : gb.Support q.formation.atoms := by
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      exact hg.2.2.1
    have hgr : gr.Support q.formation.atoms := by
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      exact hg.2.2.2.1
    have hcovg : guard.reflectCoveredWith q gg = true := by
      simp only [Arms.reflectCoveredWith, Bool.and_eq_true] at hcvr
      exact hcvr.1.1
    have hcovb : body.reflectCoveredWith q gb = true := by
      simp only [Arms.reflectCoveredWith, Bool.and_eq_true] at hcvr
      exact hcvr.1.2
    have hcovr : rest.reflectCoveredWith q gr = true := by
      simp only [Arms.reflectCoveredWith, Bool.and_eq_true] at hcvr
      exact hcvr.2
    have hv0 : ∀ st, s = some st → (Term.var 0).interpret ι ηΓ = st.interpret ι η := fun st hs => hroot st hs
    have hobs : ∀ (T : List PathTest) (η' : ObservationEnvModel),
        (∀ f ∈ pathFacts (some (.var 0)) T, f.interpret ι η' = true) →
        ∀ f ∈ pathFacts (CheckPatterns.scrutObservation Γ) T, f.interpret ι η' = true := by
      intro T η' hT f hf
      rcases CheckPatterns.scrutObservation_cases Γ with ho' | ho'
      · rw [ho'] at hf; simp [pathFacts] at hf
      · rw [ho'] at hf; exact hT f hf
    -- 選択肢ごとの guard と本体。
    have hgstep : ∀ (bs : List (Option Term × Ty)) (si pg : Pred) (og : ReflectSlotOut),
        (reflectAnd excl si).interpret ι η = true →
        MathMeanings cons ι ηΓ (δ.map (·.subst ts [])) (bs.map fun b => b.1.bind (Term.interpret ι η)) →
        δ.map Ty.reflectSlot = bs.map (fun x => x.2.reflectSlot) →
        (∀ b ∈ bs, ∀ t, b.1 = some t → t.CallsAll Q) →
        (∀ x ∈ fieldFacts δ.length (CheckPatterns.scrutObservation Γ) (hh.fieldLinks 0) ++
            liftMany δ.length (pathFacts (CheckPatterns.scrutObservation Γ)
              (matchedTests (Alternative.toCoreList alts)) ++ Φ),
          x.interpret ι (ηΓ.bindArgs (bs.map fun b => b.1.bind (Term.interpret ι η))) = true) →
        guard.reflectCases? B (E.pushAll bs) (reflectPathWith path (reflectAnd excl si)) (reflectChild [gg, gb, gr] 0) =
          some og → og.ObligationsAll Obs → reflectCasesPred? og.cases = some pg →
        pg.CallsAll ι η Q ∧ (pg.interpret ι η = true → ∀ ob,
          body.reflectCases? B (E.pushAll bs) (reflectPathWith path (reflectAnd excl (reflectAnd si pg)))
            (reflectChild [gg, gb, gr] 1) = some ob → ob.ObligationsAll Obs →
          ReflectCasesMeaning ι η Q (MathMeaning cons ι ηΓ (b.subst ts [])) ob.cases) := by
      intro bs si pg og hh0 hms hsl hbC hΦb hog hObsg hpg
      have hlen : (bs.map fun b => b.1.bind (Term.interpret ι η)).length = δ.length := by
        simpa using (MathMeanings.length_eq hms)
      have hηB := ObservationEnvModel.MathCtxSubst.bindParams hη hms
      have hLB := hL.pushAll hsl
      have hmg := ihg δ _ bs (reflectPathWith path (reflectAnd excl si)) hηB hΦb hLB
        (ReflectTermEnv.LocalsCallsAll.pushAll bs hQ.extend (fun _ => hbC)) (reflectPathWith_of_interpret hp hh0) (Check.child path' 0) gg (.refined (.base .boolean) (hh.pred 0)) Eff.empty
        og (by simp [Ty.Support]) hgg hcg (by simpa [reflectChild] using hog) hObsg hcovg
      refine ⟨reflectCasesPred?_callsAll hmg.1 hpg, fun hpt ob hob hObsb => ?_⟩
      have hhere : (reflectAnd excl (reflectAnd si pg)).interpret ι η = true :=
        reflectAnd_interpret_of (reflectAnd_interpret hh0).1
          (reflectAnd_interpret_of (reflectAnd_interpret hh0).2 hpt)
      have hm := ihb δ _ bs (reflectPathWith path (reflectAnd excl (reflectAnd si pg))) hηB
        (by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact guardPred_open_true hmg hpg hpt
          · exact hΦb x hx)
        hLB (ReflectTermEnv.LocalsCallsAll.pushAll bs hQ.extend (fun _ => hbC)) (reflectPathWith_of_interpret hp hhere) (Check.child path' 1) gb (b.shiftV δ.length 0)
        (ε.shiftV δ.length 0) ob ((Ty.support_shiftV_iff _ _ _ _).mpr hbs) hgb hcb
        (by simpa [reflectChild] using hob) hObsb hcovb
      refine hm.mono fun v hv => ?_
      rw [Ty.subst, substAt_shiftV_closed hη.1 (by simp) b 0 δ.length, ← hlen] at hv
      exact MathMeaning.unshift_bindArgs _ hv
    have hrest : ∀ ex orest, ex.CallsAll ι η Q → (ex.interpret ι η = true → ∀ x ∈ Φ, x.interpret ι ηΓ = true) →
        rest.reflectCases? B E path s sr ex (reflectChild [gg, gb, gr] 2) = some orest → orest.ObligationsAll Obs → _ :=
      fun ex orest hexC' hexΦ' hor hObs' => ihr Φ (Check.child path' 2) gr sr b ε ex orest hsr hbs hgr hcr
        (by simpa [reflectChild] using hor) hObs' hcovr hexC' hexΦ' hsv
    cases halt : reflectAlternatives? B s sr alts with
    | some cb =>
      obtain ⟨c, bs⟩ := cb
      rw [halt] at hoa
      dsimp only at hoa
      obtain ⟨og, hog, hoa⟩ := Option.bind_eq_some_iff.mp hoa
      obtain ⟨pg, hpg, hoa⟩ := Option.bind_eq_some_iff.mp hoa
      obtain ⟨ob, hob, hoa⟩ := Option.bind_eq_some_iff.mp hoa
      obtain ⟨orest, hor, rfl⟩ := Option.map_eq_some_iff.mp hoa
      have hcC := reflectAlternatives?_callsAll (ι := ι) (η := η) hsC halt
      have hslots : δ.map Ty.reflectSlot = bs.map (fun x => x.2.reflectSlot) :=
        reflectAlternatives?_bindSlots hDp hqs hsr alts hδ halt
      have hms : c.interpret ι η = true →
          MathMeanings cons ι ηΓ (δ.map (·.subst ts [])) (bs.map fun b => b.1.bind (Term.interpret ι η)) := by
        intro hct
        rcases alts_single_or alts with ⟨alt, rfl⟩ | hs
        · exact Pattern.reflectBindMeaning_scrutinee hcons hDp hqs hrows hη.1 hsr
            (CheckPatterns.altsTy_head (first := alt.toCore) (rest := []) hδ) halt hct hsv
        · have hb0 := reflectAlternatives?_multi_nil halt hs
          subst hb0
          have hδ0 : δ = [] := by simpa using hslots
          subst hδ0
          exact .nil
      have hΦb : (reflectAnd excl c).interpret ι η = true →
          ∀ x ∈ fieldFacts δ.length (CheckPatterns.scrutObservation Γ) (hh.fieldLinks 0) ++
            liftMany δ.length (pathFacts (CheckPatterns.scrutObservation Γ)
              (matchedTests (Alternative.toCoreList alts)) ++ Φ),
          x.interpret ι (ηΓ.bindArgs (bs.map fun b => b.1.bind (Term.interpret ι η))) = true := by
        intro hh1 x hx0
        have hct := (reflectAnd_interpret hh1).2
        have hext := (reflectAnd_interpret hh1).1
        rcases List.mem_append.mp hx0 with hx | hx
        · have hlen : bs.length = δ.length := by simpa using congrArg List.length hslots.symm
          clear hx0
          rcases alts_single_or alts with ⟨alt, rfl⟩ | hs
          · rw [← hlen] at hx hfs hlv'
            exact fieldFacts_true_opt hlv' (altsTy_single_slots hδ) hfs halt hct
              (fun st hs => hroot st hs) (ObservationEnvModel.MathCtxSubst.bindParams hη (hms hct)) x hx
          · rw [fieldFacts_nil_of_not_single hlv' hs] at hx
            cases hx
        · have hlen : (bs.map fun b => b.1.bind (Term.interpret ι η)).length = δ.length := by
            simpa using (MathMeanings.length_eq (hms hct))
          rw [← hlen] at hx
          refine liftMany_interpret_bindArgs ?_ _ x hx
          intro y hy
          rcases List.mem_append.mp hy with hy | hy
          · exact hobs _ _ (matchedFacts_true_opt halt hct hv0) y hy
          · exact hexΦ hext y hy
      have hstep := fun hh1 : (reflectAnd excl c).interpret ι η = true =>
        hgstep bs c pg og hh1 (hms (reflectAnd_interpret hh1).2) hslots hcC.2 (hΦb hh1) hog
          (hObs.of_sub fun _ hm' => List.mem_append_left _ (List.mem_append_left _ hm')) hpg
      have hpgC : (reflectAnd excl c).interpret ι η = true → pg.CallsAll ι η Q := fun hh1 => (hstep hh1).1
      have hgC : excl.interpret ι η = true → (reflectAnd c pg).CallsAll ι η Q := fun hex =>
        reflectAnd_callsAll hcC.1 (fun hct => hpgC (reflectAnd_interpret_of hex hct))
      have hR := hrest _ orest (reflectAnd_callsAll hexC (fun hex => reflectNot_callsAll (hgC hex)))
        (fun hT => hexΦ (reflectAnd_interpret hT).1) hor
        (hObs.of_sub fun _ hm' => List.mem_append_right _ hm')
      have hbm : (reflectAnd excl (reflectAnd c pg)).interpret ι η = true →
          ReflectCasesMeaning ι η Q (MathMeaning cons ι ηΓ (b.subst ts [])) ob.cases := by
        intro hh2
        have hext := (reflectAnd_interpret hh2).1
        have hcp := (reflectAnd_interpret hh2).2
        exact (hstep (reflectAnd_interpret_of hext (reflectAnd_interpret hcp).1)).2 (reflectAnd_interpret hcp).2 ob hob
          (hObs.of_sub fun _ hm' => List.mem_append_left _ (List.mem_append_right _ hm'))
      refine ⟨?_, ?_, ?_⟩
      · exact ReflectCasesCallsAll.append
          (reflectLive_callsAll (guarded_callsAll (reflectAnd_callsAll hexC hgC) (fun hh2 => (hbm hh2).1)))
          hR.1
      · intro hext hw
        cases hcp : (reflectAnd c pg).interpret ι η with
        | true =>
          have hh2 := reflectAnd_interpret_of hext hcp
          obtain ⟨c', hc', hg'⟩ := (hbm hh2).2.1
          exact ⟨_, List.mem_append_left _ (reflectLive_mem_of_interpret (List.mem_map_of_mem hc')
            (reflectAnd_interpret_of hh2 hg')), reflectAnd_interpret_of hh2 hg'⟩
        | false =>
          have hT : (reflectAnd excl (reflectNot (reflectAnd c pg))).interpret ι η = true :=
            reflectAnd_interpret_of hext (by rw [reflectNot_interpret, hcp]; rfl)
          obtain ⟨c', hc', hg'⟩ := hR.2.1 hT (by simpa only [Arms.reflectPlainPatterns] using hw)
          exact ⟨c', List.mem_append_right _ hc', hg'⟩
      · intro c' hc' hg'
        rcases List.mem_append.mp hc' with hc' | hc'
        · obtain ⟨c0, hc0, rfl, hh2, hc0g⟩ := guarded_interpret (reflectLive_mem hc') hg'
          exact (hbm hh2).2.2 c0 hc0 hc0g
        · exact hR.2.2 c' hc' hg'
    | none =>
      rw [halt] at hoa
      dsimp only at hoa
      obtain ⟨sel, hsel, hoa⟩ := Option.bind_eq_some_iff.mp hoa
      obtain ⟨rs, hrs, hoa⟩ := Option.bind_eq_some_iff.mp hoa
      obtain ⟨orest, hor, rfl⟩ := Option.map_eq_some_iff.mp hoa
      have hselC := reflectAltSelections?_callsAll (ι := ι) (η := η) hsC hsel
      have hslotsS := reflectAltSelections?_bindSlots hDp hqs hsr hδ hsel
      have hns : ∀ alt, alts ≠ [alt] := by
        intro alt he
        subst he
        obtain ⟨r, hr⟩ := reflectAltSelections?_each hsel alt List.mem_cons_self
        simp only [reflectAlternatives?] at halt
        rw [halt] at hr
        cases hr
      -- 選択肢ごとの guard と本体の写しの形。
      have hrsm : ∀ x ∈ rs, ∃ y ∈ sel, ∃ og pg ob,
          guard.reflectCases? B (E.pushAll y.2) (reflectPathWith path (reflectAnd excl y.1))
            (reflectChild [gg, gb, gr] 0) = some og ∧ reflectCasesPred? og.cases = some pg ∧
          body.reflectCases? B (E.pushAll y.2) (reflectPathWith path (reflectAnd excl (reflectAnd y.1 pg)))
            (reflectChild [gg, gb, gr] 1) = some ob ∧
          x = (reflectAnd y.1 pg, reflectLive (ob.cases.map (ReflectSlotCase.guarded (reflectAnd excl (reflectAnd y.1 pg)))),
            og.obligations ++ ob.obligations) := by
        intro x hx
        obtain ⟨y, hy, hx'⟩ := reflectMapM_mem hrs x hx
        obtain ⟨og, hog, hx'⟩ := Option.bind_eq_some_iff.mp hx'
        obtain ⟨pg, hpg, hx'⟩ := Option.bind_eq_some_iff.mp hx'
        obtain ⟨ob, hob, rfl⟩ := Option.map_eq_some_iff.mp hx'
        exact ⟨y, hy, og, pg, ob, hog, hpg, hob, rfl⟩
      have hΦs : ∀ y ∈ sel, (reflectAnd excl y.1).interpret ι η = true →
          ∀ x ∈ fieldFacts δ.length (CheckPatterns.scrutObservation Γ) (hh.fieldLinks 0) ++
            liftMany δ.length (pathFacts (CheckPatterns.scrutObservation Γ)
              (matchedTests (Alternative.toCoreList alts)) ++ Φ),
          x.interpret ι (ηΓ.bindArgs (y.2.map fun b => b.1.bind (Term.interpret ι η))) = true := by
        intro y hy hh1 x hx
        have hyt := (reflectAnd_interpret hh1).2
        have hext := (reflectAnd_interpret hh1).1
        have hms := reflectAltSelections?_bindMeaning hcons hDp hqs hrows hη.1 hsr hδ hsel hsv hy hyt
        rcases List.mem_append.mp hx with hx | hx
        · rw [fieldFacts_nil_of_not_single hlv' hns] at hx
          cases hx
        · have hlen : (y.2.map fun b => b.1.bind (Term.interpret ι η)).length = δ.length := by
            simpa using (MathMeanings.length_eq hms)
          rw [← hlen] at hx
          refine liftMany_interpret_bindArgs ?_ _ x hx
          intro z hz
          rcases List.mem_append.mp hz with hz | hz
          · exact hobs _ _ (matchedFacts_true_selections_opt hsel hy hyt hv0) z hz
          · exact hexΦ hext z hz
      have hstep : ∀ x ∈ rs, ∃ y ∈ sel, ∃ og pg ob,
          guard.reflectCases? B (E.pushAll y.2) (reflectPathWith path (reflectAnd excl y.1))
            (reflectChild [gg, gb, gr] 0) = some og ∧ reflectCasesPred? og.cases = some pg ∧
          body.reflectCases? B (E.pushAll y.2) (reflectPathWith path (reflectAnd excl (reflectAnd y.1 pg)))
            (reflectChild [gg, gb, gr] 1) = some ob ∧
          x = (reflectAnd y.1 pg, reflectLive (ob.cases.map (ReflectSlotCase.guarded (reflectAnd excl (reflectAnd y.1 pg)))),
            og.obligations ++ ob.obligations) ∧
          ((reflectAnd excl y.1).interpret ι η = true → pg.CallsAll ι η Q ∧ (pg.interpret ι η = true →
            ReflectCasesMeaning ι η Q (MathMeaning cons ι ηΓ (b.subst ts [])) ob.cases)) := by
        intro x hx
        obtain ⟨y, hy, og, pg, ob, hog, hpg, hob, rfl⟩ := hrsm x hx
        refine ⟨y, hy, og, pg, ob, hog, hpg, hob, rfl, fun hh1 => ?_⟩
        have hsub : ∀ m ∈ og.obligations ++ ob.obligations, Obs m := fun m hm' =>
          hObs m (List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, hx, hm'⟩))
        have hg := hgstep y.2 y.1 pg og hh1
          (reflectAltSelections?_bindMeaning hcons hDp hqs hrows hη.1 hsr hδ hsel hsv hy (reflectAnd_interpret hh1).2)
          (hslotsS y hy) (hselC y hy).2 (hΦs y hy hh1) hog (fun m hm' => hsub m (List.mem_append_left _ hm')) hpg
        exact ⟨hg.1, fun hpt => hg.2 hpt ob hob (fun m hm' => hsub m (List.mem_append_right _ hm'))⟩
      have hscC : excl.interpret ι η = true → (reflectOrList (rs.map Prod.fst)).CallsAll ι η Q := by
        intro hex
        refine reflectOrList_callsAll _ (fun z hz => ?_)
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
        obtain ⟨y, hy, og, pg, ob, -, -, -, rfl, hst⟩ := hstep x hx
        exact reflectAnd_callsAll (hselC y hy).1 (fun hyt => (hst (reflectAnd_interpret_of hex hyt)).1)
      have hR := hrest _ orest (reflectAnd_callsAll hexC (fun hex => reflectNot_callsAll (hscC hex)))
        (fun hT => hexΦ (reflectAnd_interpret hT).1) hor
        (hObs.of_sub fun _ hm' => List.mem_append_right _ hm')
      refine ⟨?_, ?_, ?_⟩
      · refine ReflectCasesCallsAll.append (ReflectCasesCallsAll.flatMap fun x hx => ?_) hR.1
        obtain ⟨y, hy, og, pg, ob, -, -, -, rfl, hst⟩ := hstep x hx
        exact reflectLive_callsAll (guarded_callsAll
          (reflectAnd_callsAll hexC (fun hex => reflectAnd_callsAll (hselC y hy).1
            (fun hyt => (hst (reflectAnd_interpret_of hex hyt)).1)))
          (fun hh2 => (hst (reflectAnd_interpret_of (reflectAnd_interpret hh2).1
            (reflectAnd_interpret (reflectAnd_interpret hh2).2).1)).2
            (reflectAnd_interpret (reflectAnd_interpret hh2).2).2 |>.1))
      · intro hext hw
        cases hsct : (reflectOrList (rs.map Prod.fst)).interpret ι η with
        | true =>
          obtain ⟨si, hsi, hsit⟩ := (reflectOrList_interpret _).mp hsct
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hsi
          obtain ⟨y, hy, og, pg, ob, -, -, -, rfl, hst⟩ := hstep x hx
          have hh2 := reflectAnd_interpret_of hext hsit
          have hbm := (hst (reflectAnd_interpret_of hext (reflectAnd_interpret hsit).1)).2 (reflectAnd_interpret hsit).2
          obtain ⟨c', hc', hg'⟩ := hbm.2.1
          exact ⟨_, List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, hx, reflectLive_mem_of_interpret
            (List.mem_map_of_mem hc') (reflectAnd_interpret_of hh2 hg')⟩), reflectAnd_interpret_of hh2 hg'⟩
        | false =>
          have hT : (reflectAnd excl (reflectNot (reflectOrList (rs.map Prod.fst)))).interpret ι η = true :=
            reflectAnd_interpret_of hext (by rw [reflectNot_interpret, hsct]; rfl)
          obtain ⟨c', hc', hg'⟩ := hR.2.1 hT (by simpa only [Arms.reflectPlainPatterns] using hw)
          exact ⟨c', List.mem_append_right _ hc', hg'⟩
      · intro c' hc' hg'
        rcases List.mem_append.mp hc' with hc' | hc'
        · obtain ⟨x, hx, hcx⟩ := List.mem_flatMap.mp hc'
          obtain ⟨y, hy, og, pg, ob, -, -, -, rfl, hst⟩ := hstep x hx
          obtain ⟨c0, hc0, rfl, hh2, hc0g⟩ := guarded_interpret (reflectLive_mem hcx) hg'
          have hsg := (reflectAnd_interpret hh2).2
          exact ((hst (reflectAnd_interpret_of (reflectAnd_interpret hh2).1 (reflectAnd_interpret hsg).1)).2
            (reflectAnd_interpret hsg).2).2.2 c0 hc0 hc0g
        · exact hR.2.2 c' hc' hg'

end Benitoite.Release.Refinement.Surface
