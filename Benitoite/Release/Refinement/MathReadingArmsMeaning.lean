import Benitoite.Release.Refinement.MathReadingFieldFacts
import Benitoite.Release.Refinement.MathReadingPatternArms

/-!
# 腕の列の言明

`match` の腕の列の写しの意味の言明（`Arms.MathMeaningAtIn`）と、腕の列の腕（空の列・guard の無い腕・guard のある腕）を
置く。腕の列は空でもよいので、場合が在ることは、除外の条件が真で、整数のパターンも guard も持たない選択肢のどれかの照合の
条件が真なとき（式の `match` では `Arms.reflectMatch_covered_math` が与える）に述べる。文脈の事実は、除外の条件が
真のときに前提に置く。照合する値は、腕の文脈の照合する型（照合する型を一つずらした型）の意味を満たすことを前提に置く。

- `Pattern.reflectBindMeaning_scrutinee`: 照合する値が腕の文脈の照合する型の意味を満たせば、腕の検査の束縛の型（ずらした
  型で作る）の意味を、束縛の値が満たす（検査の束縛の型とずらしの入れ替え `CheckPatterns.patTy_shiftV` を使う）。
- `Arms.MathMeaningAtIn.consPlain`・`Arms.MathMeaningAtIn.consGuarded`: 腕の検査と写しの各枝（選択肢が一つの場合と、変数を
  束縛する選択肢が複数の場合）で、本体と残りの腕の列の言明から腕の列の言明を得る。
- `Expr.MathMeaningAtIn.matchE`: 照合する式の言明と腕の列の言明から、`match` の式の言明を得る。
- `CheckFormation.declaredTy_noTapp`: 型パラメータが全て値の kind の型文脈で宣言の検査に通る型は、型変数の適用を持たない。
  これで、`matchE`・`Block.MathMeaningAtIn.lastPat`・`bindPat` の型の前提を型文脈から出す（`_ofCtx` の形）。
- `Check.checkExprAt_callDirect_localsIn`: 直接の呼出しの検査から、値の引数の局所の変数が呼ぶ側の文脈で型を持つことを得る。
- `ObservationEnvModel.MathCtxSubst.hideConts`・`ReflectTermEnv.MathLocals.hideConts`: 文脈の意味と局所の対応を、継続を
  隠した文脈へ移す。
- `Check.checkExprAt_recordUpdate_math`・`Check.checkExprAt_recordUpdateRefined_math`: record の更新の検査の意味。元の値が
  構成子の観測で、書いた欄の観測の列が案内の型の列の意味を満たせば、書いた位置を書いた欄の観測に、書かない位置を元の値の
  欄にした構成子の値（`recordUpdateFields`）は検査の型の意味を満たす。更新のパターンの束縛型の意味は
  `Check.recordUpdate_keptMeanings_shift`、値の列の変数の観測は `recordUpdateIndices_bindArgs` で得る。
- `ReflectTermEnv.recordUpdate?_meaning`: record の更新の写しの値は、書いた位置を書いた欄の値の項に、書かない位置を元の
  値の欄の読み（固定の sort の欄は欄の参照、観測を持たない欄は欄の射影）にした構成子の値の項で、その欄の解釈は
  `recordUpdateFields` である。写しが構成子一つと読む data の構成子の表の前提は `ReflectTermEnv.RecordUpdateAgree` で、
  写しの宣言の環境では、変性の妥当性と構成子の一覧の網羅から出る（`Program.reflectTermDecls_recordUpdateAgree`）。
- `Expr.MathMeaningAtIn.recordUpdate`: 元の値と書いた欄の式の言明から、record の更新の式の言明を得る。
- `Expr.MathMeaningAtIn.pipeReflect`・`Expr.MathMeaningAtIn.pipeCallReflect`: 右辺が `@reflect` の関数の名前のパイプ
  （`x |> f`）と、右辺がその関数の呼出しのパイプ（`x |> f(a, b)`）の腕。依存列の検査の値の列を一般にした核
  （`Check.reflectCallDirect_cases_meaning_vals`）に、束縛した変数の列を宣言の順に並べた値の列を渡す。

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
    (hts : ∀ t ∈ ts, t.WF 0 0 0)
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
    pat sr δ0 s m bs hsr hδ0 hr hm hsv0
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
    (hts : ∀ t ∈ ts, t.WF 0 0 0)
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
  have hms' := Pattern.reflectBindMeaning_scrutinee (ηX := ηX) hcons hDp hqs hts hsr hγ hmb (hxt hrt) hsv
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
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ)
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hL : E.MathLocals ι η ηΓ Γ)
    (hQ : E.LocalsCallsAll ι η Q path) (hp : ∀ x ∈ path, x.interpret ι η = true)
    (hroot : ∀ st, s = some st → ηΓ 0 = st.interpret ι η) (hsC : ∀ t, s = some t → t.CallsAll Q)
    (ihb : ∀ (δ : List Ty) (Φ' : List Pred) (bs : List (Option Term × Ty)) (path₁ : List Pred),
      CheckFormation.CtxSupport q.formation.atoms (bindParams Γ δ) →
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
    have hctxδ : CheckFormation.CtxSupport q.formation.atoms (bindParams Γ δ) :=
      CheckFormation.CtxSupport.bindParams hctx (Ty.SupportList.iff.mp (CheckPatterns.altsTy_support hqs
        ((Ty.support_shiftV_iff _ _ _ _).mpr hsr) hδ))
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
      have hm := ihb δ _ bs (reflectPathWith path here) hctxδ (ObservationEnvModel.MathCtxSubst.bindParams hη hms) hΦb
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
        · exact Pattern.reflectBindMeaning_scrutinee hcons hDp hqs hη.1 hsr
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
        have hms := reflectAltSelections?_bindMeaning hcons hDp hqs hη.1 hsr hδ hsel hsv hy hyt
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
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ)
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hL : E.MathLocals ι η ηΓ Γ)
    (hQ : E.LocalsCallsAll ι η Q path) (hp : ∀ x ∈ path, x.interpret ι η = true)
    (hroot : ∀ st, s = some st → ηΓ 0 = st.interpret ι η) (hsC : ∀ t, s = some t → t.CallsAll Q)
    (ihg : ∀ (δ : List Ty) (Φ' : List Pred) (bs : List (Option Term × Ty)) (path₁ : List Pred),
      CheckFormation.CtxSupport q.formation.atoms (bindParams Γ δ) →
      ObservationEnvModel.MathCtxSubst cons ι ts (ηΓ.bindArgs (bs.map fun b => b.1.bind (Term.interpret ι η)))
        (bindParams Γ δ) →
      (∀ x ∈ Φ', x.interpret ι (ηΓ.bindArgs (bs.map fun b => b.1.bind (Term.interpret ι η))) = true) →
      (E.pushAll bs).MathLocals ι η (ηΓ.bindArgs (bs.map fun b => b.1.bind (Term.interpret ι η))) (bindParams Γ δ) →
      (E.pushAll bs).LocalsCallsAll ι η Q path₁ → (∀ x ∈ path₁, x.interpret ι η = true) →
      Expr.MathMeaningAtIn Obs cons ι ts η Q B guard q rows (localExtend δ.length Δ) C (hideConts (bindParams Γ δ)) Φ'
        none .other (E.pushAll bs) path₁ (ηΓ.bindArgs (bs.map fun b => b.1.bind (Term.interpret ι η))))
    (ihb : ∀ (δ : List Ty) (Φ' : List Pred) (bs : List (Option Term × Ty)) (path₁ : List Pred),
      CheckFormation.CtxSupport q.formation.atoms (bindParams Γ δ) →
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
    have hctxδ : CheckFormation.CtxSupport q.formation.atoms (bindParams Γ δ) :=
      CheckFormation.CtxSupport.bindParams hctx (Ty.SupportList.iff.mp (CheckPatterns.altsTy_support hqs
        ((Ty.support_shiftV_iff _ _ _ _).mpr hsr) hδ))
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
      have hmg := ihg δ _ bs (reflectPathWith path (reflectAnd excl si)) hctxδ hηB hΦb hLB
        (ReflectTermEnv.LocalsCallsAll.pushAll bs hQ.extend (fun _ => hbC)) (reflectPathWith_of_interpret hp hh0) (Check.child path' 0) gg (.refined (.base .boolean) (hh.pred 0)) Eff.empty
        og (by simp [Ty.Support]) hgg hcg (by simpa [reflectChild] using hog) hObsg hcovg
      refine ⟨reflectCasesPred?_callsAll hmg.1 hpg, fun hpt ob hob hObsb => ?_⟩
      have hhere : (reflectAnd excl (reflectAnd si pg)).interpret ι η = true :=
        reflectAnd_interpret_of (reflectAnd_interpret hh0).1
          (reflectAnd_interpret_of (reflectAnd_interpret hh0).2 hpt)
      have hm := ihb δ _ bs (reflectPathWith path (reflectAnd excl (reflectAnd si pg))) hctxδ hηB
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
        · exact Pattern.reflectBindMeaning_scrutinee hcons hDp hqs hη.1 hsr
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
        have hms := reflectAltSelections?_bindMeaning hcons hDp hqs hη.1 hsr hδ hsel hsv hy hyt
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
          (reflectAltSelections?_bindMeaning hcons hDp hqs hη.1 hsr hδ hsel hsv hy (reflectAnd_interpret hh1).2)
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

/-- 選択肢が guard を持たない腕の列の検査が通れば、案内は `Arms_plain` の節点である。 -/
theorem Check.checkArmsAt_plain_shape {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx}
    {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {alts : List Alternative} {body : Block}
    {rest : Arms} {a b : Ty} {ε : Eff} {g : Check.Guide}
    (hc : Check.checkArmsAt q rows Δ C Γ Φ R p path (.cons alts none body rest) a b ε g = true) :
    ∃ h gb gr, g = .node .Arms_plain h [gb, gr] := by
  rw [Check.checkArmsAt.eq_def] at hc
  split at hc <;> simp_all

/-- guard のある腕の列の検査が通れば、案内は `Arms_guarded` の節点である。 -/
theorem Check.checkArmsAt_guarded_shape {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx}
    {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {alts : List Alternative} {guard : Expr}
    {body : Block} {rest : Arms} {a b : Ty} {ε : Eff} {g : Check.Guide}
    (hc : Check.checkArmsAt q rows Δ C Γ Φ R p path (.cons alts (some guard) body rest) a b ε g = true) :
    ∃ h gg gb gr, g = .node .Arms_guarded h [gg, gb, gr] := by
  rw [Check.checkArmsAt.eq_def] at hc
  split at hc <;> simp_all

/-- 腕の列の検査（照合する型をずらした型で）が通れば、整数のパターンも guard も持たない選択肢のパターンは、どれも
`Pattern.Plain` で、照合する型で型付けできる。 -/
theorem Check.checkArmsAt_plainPatterns {q : Check.Input} (hqs : q.formation.Sound q.D.core) {a : Ty}
    (ha : a.Support (· ∈ q.formation.atoms)) :
    (arms : Arms) → ∀ {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
      {p : Position} {path : List Nat} {b : Ty} {ε : Eff} {g : Check.Guide},
      Check.checkArmsAt q rows Δ C Γ Φ R p path arms (a.shiftV 1 0) b ε g = true →
      ∀ pat ∈ arms.reflectPlainPatterns,
        ShapeCov.Pattern.Plain pat ∧ ∃ δ, CheckPatterns.surfacePatTy q.formation q.D pat a = some δ
  | .nil, _, _, _, _, _, _, _, _, _, _, _, _, pat, hp => by simp [Arms.reflectPlainPatterns] at hp
  | .cons alts none body rest, rows, Δ, C, Γ, Φ, R, p, path, b, ε, g, hc, pat, hp => by
    obtain ⟨h, gb, gr, rfl⟩ := Check.checkArmsAt_plain_shape hc
    rw [Check.checkArmsAt.eq_def] at hc
    · cases hδ : CheckPatterns.altsTy q.formation q.D.core (Alternative.toCoreList alts) (a.shiftV 1 0) with
      | none => simp [hδ] at hc
      | some δ =>
        simp only [hδ, Check.allChecks, Bool.and_eq_true, Bool.and_true, decide_eq_true_eq] at hc
        obtain ⟨hv, -, -, -, -, hcr⟩ := hc
        simp only [Arms.reflectPlainPatterns, List.mem_append, List.mem_filter, List.mem_map] at hp
        rcases hp with ⟨⟨alt, halt, rfl⟩, hn⟩ | hp
        · obtain ⟨γ, hγ, -⟩ := CheckPatterns.altsTy_each hqs ((Ty.support_shiftV_iff _ _ _ _).mpr ha) hδ
            (List.mem_map.mpr ⟨alt, halt, rfl⟩ : alt.toCore ∈ Alternative.toCoreList alts)
          simp only [Alternative.toCore] at hγ
          rw [CheckPatterns.patTy_shiftV hqs 1 0 ha] at hγ
          obtain ⟨γ', hγ', -⟩ := Option.map_eq_some_iff.mp hγ
          have hn' : alt.pat.reflectHasInteger = false := by simpa using hn
          exact ⟨ShapeCov.Pattern.plain_of_valid alt.pat (hv alt halt) hn' (CheckPatterns.surfacePatTy_sound hqs ha hγ'),
            γ', hγ'⟩
        · exact Check.checkArmsAt_plainPatterns hqs ha rest hcr pat hp
  | .cons alts (some guard) body rest, rows, Δ, C, Γ, Φ, R, p, path, b, ε, g, hc, pat, hp => by
    obtain ⟨h, gg, gb, gr, rfl⟩ := Check.checkArmsAt_guarded_shape hc
    rw [Check.checkArmsAt.eq_def] at hc
    · cases hδ : CheckPatterns.altsTy q.formation q.D.core (Alternative.toCoreList alts) (a.shiftV 1 0) with
      | none => simp [hδ] at hc
      | some δ =>
        simp only [hδ, Check.allChecks, Bool.and_eq_true, Bool.and_true, decide_eq_true_eq] at hc
        obtain ⟨-, -, -, -, -, -, -, hcr⟩ := hc
        simp only [Arms.reflectPlainPatterns] at hp
        exact Check.checkArmsAt_plainPatterns hqs ha rest hcr pat hp

/-- `match` の照合の網羅（数学の意味の形）: 腕の列の検査と写しが通り、写しと検査の網羅の判定が通り、照合する値が
型引数を代入した照合する型の意味を満たせば、整数のパターンも guard も持たない選択肢の中に、照合の条件が真になる
選択肢がある。値の項が無いときは、照合が作れるパターンは `_` と変数だけで、条件は真である（選択肢が無ければ、網羅の
判定から照合する型の意味を満たす値が無い）。 -/
theorem Arms.reflectMatch_covered_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {η : ObservationEnvModel}
    {ηΓ : ObservationEnvModel} {ts : List Ty} {q : Check.Input} {B : ReflectBodyEnv}
    (hcons : cons = q.D.core.cons) (hread : ConsFieldsReadable cons) (hqs : q.formation.Sound q.D.core)
    (hDp : ReflectPatternDeclsAgree q B) {T : Ty} (hT : T.Support (· ∈ q.formation.atoms))
    (hTR : T.ReadPredsAt (fun _ _ => True)) {arms : Arms} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {b : Ty} {ε : Eff} {g : Check.Guide}
    (hc : Check.checkArmsAt q rows Δ C Γ Φ R p path arms (T.shiftV 1 0) b ε g = true)
    {E : ReflectTermEnv} {pa : List Pred} {te : Option Term} {excl : Pred} {ga : Check.Guide} {o : ReflectSlotOut}
    (ho : arms.reflectCases? B E pa te T excl ga = some o)
    (hcov : arms.reflectMatchCovered q T = true)
    (hex : Check.exhaustive q q.D.view T arms.unguardedPatterns = true)
    (hval : MathMeaning cons ι ηΓ (T.subst ts []) (te.bind (Term.interpret ι η))) :
    ∃ pat ∈ arms.reflectPlainPatterns, ∃ m bs, pat.reflectMatch? B te T = some (m, bs) ∧ m.interpret ι η = true := by
  have hpl := Check.checkArmsAt_plainPatterns hqs hT arms hc
  have hex' := Arms.reflectPlain_exhaustive hcov hex
  have hok : ∀ pat ∈ arms.reflectPlainPatterns, ∃ m bs, pat.reflectMatch? B te T = some (m, bs) :=
    fun pat hp => ShapeCov.Arms.reflectCases?_ok arms ho pat (ShapeCov.Arms.reflectPlainPatterns_sub arms pat hp)
  have hval' : MathMeaning q.D.core.cons ι ηΓ T (te.bind (Term.interpret ι η)) := by
    rw [← hcons]; exact MathMeaning.openTypeArgs hread hTR hval
  cases hte : te with
  | some s =>
    rw [hte] at hok hval'
    simpa [hte] using ShapeCov.reflectMatch_covered_of_typing hqs hex' hDp hT hval'
      (fun pat hp => (hpl pat hp).2) (fun pat hp => (hpl pat hp).1) hok
  | none =>
    rw [hte] at hok hval'
    cases hps : arms.reflectPlainPatterns with
    | nil =>
      exfalso
      have hv0 : MathMeaning q.D.core.cons ι ηΓ T ((Term.var 0).interpret ι (fun _ => none)) := by
        simpa [Term.interpret] using hval'
      rw [hps] at hex'
      obtain ⟨_, hp', -⟩ := ShapeCov.reflectMatch_covered_of_typing (ι := ι) (η := fun _ => none) hqs (ps := [])
        (by simpa using hex') hDp hT hv0 (by simp) (by simp) (by simp)
      simp at hp'
    | cons pat ps =>
      obtain ⟨m, bs, hmm⟩ := hok pat (by rw [hps]; exact List.mem_cons_self)
      subst hte
      exact ⟨pat, List.mem_cons_self, m, bs, hmm, Pattern.reflectMatch?_none_truth hmm⟩

set_option maxHeartbeats 4000000 in
/-- `match` の式（`E_Match`）: 照合する式の言明と、腕の列の言明（照合する値を積んだ文脈・環境で、除外の条件は真）から、
式の言明を得る。照合する式の場合ごとに、その値は照合する型（案内の型）の意味を満たし、腕の列の場合の列は、その場合の
guard を足した経路で、結果の型の意味を満たす。腕の列の場合の列に guard が真の場合があることは、写しと検査の網羅の
判定から得る（`Arms.reflectMatch_covered_math`）。照合する型の意味は型引数を代入した型で読むので、網羅には照合する
型が読む位置に型変数の適用を持たないこと（`hTR`）を使う。注釈の型は検査の型に等しい。 -/
theorem Expr.MathMeaningAtIn.matchE {Obs : MetricObligation → Prop} {cons : ConName → Option ConDecl}
    {ι : SymbolModel} {ts : List Ty} {η : ObservationEnvModel} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {b : Ty} {s : Expr} {arms : Arms} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : cons = q.D.core.cons)
    (hread : ConsFieldsReadable cons) (hqs : q.formation.Sound q.D.core) (hDp : ReflectPatternDeclsAgree q B)
    (hb : b.Support (· ∈ q.formation.atoms)) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hL : E.MathLocals ι η ηΓ Γ) (hQ : E.LocalsCallsAll ι η Q path) (hpa : ∀ x ∈ path, x.interpret ι η = true)
    (hTR : ∀ (path' : List Nat) (a : Ty) (ε : Eff) (h : Check.Hints) (gs ga : Check.Guide),
      Check.checkExprAt q rows Δ C Γ Φ R p path' (.matchE b s arms) a ε (.node .E_Match h [gs, ga]) = true →
      (h.ty 0).ReadPredsAt (fun _ _ => True))
    (ihs : Expr.MathMeaningAtIn Obs cons ι ts η Q B s q rows Δ C Γ Φ R .other E path ηΓ)
    (iha : ∀ (T : Ty) (path₁ : List Pred) (st : Option Term) (ηΓ' : ObservationEnvModel),
      T.Support (· ∈ q.formation.atoms) → ObservationEnvModel.MathCtxSubst cons ι ts ηΓ' (Γ.extend T) →
      (E.push st T).MathLocals ι η ηΓ' (Γ.extend T) →
      (E.push st T).LocalsCallsAll ι η Q path₁ → (∀ x ∈ path₁, x.interpret ι η = true) →
      (∀ st', st = some st' → ηΓ' 0 = st'.interpret ι η) → (∀ t, st = some t → t.CallsAll Q) →
      Arms.MathMeaningAtIn Obs cons ι ts η Q B arms q rows (localExtend 1 Δ) C (Γ.extend T) (Φ.map Pred.lift)
        (R.map (Ty.shiftV 1 0)) p (E.push st T) path₁ st ηΓ') :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.matchE b s arms) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_matchE B b s arms)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hp ha hg hc ho hObs hcvr
  unfold Expr.reflectCases? at ho
  rw [hp] at ho
  split at ho
  · next h gs ga =>
    obtain ⟨hcs, hca⟩ := Check.checkExprAt_matchE hc
    have hba := Check.checkExprAt_matchE_ty hc
    have hba' := (CheckCompare.rawTyEq_spec hb ha).mp hba
    subst hba'
    have hc0 := hc
    rw [Check.checkExprAt.eq_def] at hc0
    simp only [Bool.and_eq_true, Check.allChecks] at hc0
    have hex := hc0.2.2.2.2.2.2.1
    have hTR' := hTR path' b ε h gs ga hc
    simp only [Check.Guide.Support, Check.GuidesSupport] at hg
    have hts : (h.ty 0).Support (· ∈ q.formation.atoms) := hg.1.ty 0
    have hcov : arms.reflectMatchCovered q (h.ty 0) = true ∧ s.reflectCoveredWith q gs = true ∧
        arms.reflectCoveredWith q ga = true := by
      simpa only [Expr.reflectCoveredWith, Bool.and_eq_true, and_assoc] using hcvr
    obtain ⟨os, hos, ho⟩ := Option.bind_eq_some_iff.mp ho
    obtain ⟨rs, hrs, rfl⟩ := Option.map_eq_some_iff.mp ho
    have hms := ihs (Check.child path' 0) gs (h.ty 0) ε os hts hg.2.1 hcs (by simpa [reflectChild] using hos)
      (hObs.of_sub fun _ hm' => List.mem_append_left _ hm') hcov.2.1
    -- 照合する式の場合ごとの腕の列。
    have harm : ∀ c ∈ os.cases, ∀ oa,
        arms.reflectCases? B (E.push c.2.1 (h.ty 0)) (reflectPathWith path c.1) c.2.1 (h.ty 0) .truth ga = some oa →
        oa.ObligationsAll Obs → c.1.interpret ι η = true →
        ReflectCasesCallsAll ι η Q oa.cases ∧ (∃ c' ∈ oa.cases, c'.1.interpret ι η = true) ∧
          ∀ c' ∈ oa.cases, c'.1.interpret ι η = true →
            MathMeaning cons ι ηΓ (b.subst ts []) (c'.2.1.bind (Term.interpret ι η)) := by
      intro c hc' oa hoa hObsa hg'
      have hv := hms.2.2 c hc' hg'
      have hηX := ObservationEnvModel.MathCtxSubst.extend hη hv
      have hsv : MathMeaning cons ι (ηΓ.withSelf (c.2.1.bind (Term.interpret ι η)))
          (((h.ty 0).shiftV 1 0).subst ts []) (c.2.1.bind (Term.interpret ι η)) :=
        (MathMeaning.subst_shiftV_iff hη.1 (fun i => rfl) (h.ty 0) _).mpr hv
      have hA := iha (h.ty 0) (reflectPathWith path c.1) c.2.1 _ hts hηX (hL.push c.2.1 (h.ty 0))
        (ReflectTermEnv.LocalsCallsAll.push hQ (hms.1 c hc').2) (reflectPathWith_of_interpret hpa hg')
        (fun st' hst => by rw [hst]; rfl) (fun t ht => (hms.1 c hc').2 hg' t ht)
        (Check.child path' 1) ga (h.ty 0) (b.shiftV 1 0) (ε.shiftV 1 0) .truth oa hts
        ((Ty.support_shiftV_iff _ _ _ _).mpr ha) hg.2.2.1 hca (by simpa [reflectChild] using hoa) hObsa hcov.2.2
        (by simp [Pred.CallsAll, Pred.atomCallsAll])
        (fun _ x hx => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
          rw [Pred.interpret_lift_withSelf]
          exact hΦ y hy)
        hsv
      refine ⟨hA.1, hA.2.1 (by simp [Pred.interpret, Pred.atomValue]) ?_, fun c' hc'' hg'' => ?_⟩
      · exact Arms.reflectMatch_covered_math hcons hread hqs hDp hts hTR' hca (by simpa [reflectChild] using hoa)
          hcov.1 hex hv
      · have := hA.2.2 c' hc'' hg''
        exact (MathMeaning.subst_shiftV_iff hη.1 (fun i => rfl) b _).mp this
    have hmem : ∀ x ∈ rs, ∃ c ∈ os.cases, ∃ oa,
        arms.reflectCases? B (E.push c.2.1 (h.ty 0)) (reflectPathWith path c.1) c.2.1 (h.ty 0) .truth ga = some oa ∧
        x = (reflectLive (oa.cases.map (ReflectSlotCase.guarded c.1)), oa.obligations) := by
      intro x hx
      obtain ⟨⟨gc, te, ty⟩, hc', hx'⟩ := reflectMapM_mem hrs x hx
      obtain ⟨oa, hoa, rfl⟩ := Option.map_eq_some_iff.mp hx'
      exact ⟨(gc, te, ty), hc', oa, hoa, rfl⟩
    have hObsx : ∀ x ∈ rs, ∀ m ∈ x.2, Obs m := fun x hx m hm =>
      hObs m (List.mem_append_right _ (List.mem_flatMap.mpr ⟨x, hx, hm⟩))
    refine ⟨?_, ?_, ?_⟩
    · refine ReflectCasesCallsAll.flatMap fun x hx => ?_
      obtain ⟨c, hc', oa, hoa, rfl⟩ := hmem x hx
      exact reflectLive_callsAll (guarded_callsAll (hms.1 c hc').1
        (fun hg' => (harm c hc' oa hoa (hObsx _ hx) hg').1))
    · obtain ⟨c, hc', hg'⟩ := hms.2.1
      obtain ⟨x, hx, hfx⟩ := mapM_some_of_mem hrs c hc'
      obtain ⟨oa, hoa, rfl⟩ := Option.map_eq_some_iff.mp hfx
      obtain ⟨c1, hc1, hg1⟩ := (harm c hc' oa hoa (hObsx _ hx) hg').2.1
      exact ⟨_, List.mem_flatMap.mpr ⟨_, hx, reflectLive_mem_of_interpret (List.mem_map_of_mem hc1)
        (reflectAnd_interpret_of hg' hg1)⟩, reflectAnd_interpret_of hg' hg1⟩
    · intro c' hc' hg'
      obtain ⟨x, hx, hcx⟩ := List.mem_flatMap.mp hc'
      obtain ⟨c0, hc0, oa, hoa, rfl⟩ := hmem x hx
      obtain ⟨c1, hc1, rfl, hh, hc1g⟩ := guarded_interpret (reflectLive_mem hcx) hg'
      exact (harm c0 hc0 oa hoa (hObsx _ hx) hh).2.2 c1 hc1 hc1g
  · cases ho

/-! ## 型変数の適用を持たない注釈の型 -/

mutual
  /-- 型パラメータが全て値の kind の型文脈で、宣言の検査（`CheckFormation.declaredTy`）に通る型は、型変数の適用を
  持たない（型変数の適用の宣言の検査は、型パラメータが型構成子の kind であることを求める）。 -/
  theorem CheckFormation.declaredTy_noTapp {q : CheckFormation.Input} {P : Refinement.Program} {C : TypeCtx}
      (hC : ∀ x ∈ C, x.kind = .value) {Γ : Ctx} {path : List Nat} {a : Ty}
      (h : CheckFormation.declaredTy q P C Γ path a = true) : a.NoTapp := by
    cases a <;> (try simp only [CheckFormation.declaredTy, Bool.and_eq_true, decide_eq_true_eq] at h) <;>
      (try simp only [Ty.NoTapp])
    all_goals first | trivial | exact CheckFormation.declaredTy_noTapp hC h | exact CheckFormation.declaredTys_noTapp hC h.2 | exact CheckFormation.declaredTel_noTapp hC h | skip
    case fn _ _ _ _ =>
      exact ⟨CheckFormation.declaredTys_noTapp hC h.1, CheckFormation.declaredTy_noTapp hC h.2.1,
        CheckFormation.declaredEff_noTapp hC h.2.2⟩
    case cont _ _ _ =>
      exact ⟨CheckFormation.declaredTy_noTapp hC h.1, CheckFormation.declaredTy_noTapp hC h.2.1,
        CheckFormation.declaredEff_noTapp hC h.2.2⟩
    case map _ _ => exact ⟨CheckFormation.declaredTy_noTapp hC h.1, CheckFormation.declaredTy_noTapp hC h.2⟩
    case refined _ _ => exact CheckFormation.declaredTy_noTapp hC h.1
    case tapp i as =>
      have h1 := h.1
      rw [TypeCtx.kinds_eq_map, List.getElem?_map] at h1
      obtain ⟨x, hx, hk⟩ := Option.map_eq_some_iff.mp h1
      rw [hC x (List.mem_of_getElem? hx)] at hk
      cases hk
  theorem CheckFormation.declaredTys_noTapp {q : CheckFormation.Input} {P : Refinement.Program} {C : TypeCtx}
      (hC : ∀ x ∈ C, x.kind = .value) {Γ : Ctx} {path : List Nat} {as : List Ty}
      (h : CheckFormation.declaredTys q P C Γ path as = true) : noTappTys as := by
    cases as with
    | nil => trivial
    | cons a as =>
      simp only [CheckFormation.declaredTys, Bool.and_eq_true] at h
      exact ⟨CheckFormation.declaredTy_noTapp hC h.1, CheckFormation.declaredTys_noTapp hC h.2⟩
  theorem CheckFormation.declaredEff_noTapp {q : CheckFormation.Input} {P : Refinement.Program} {C : TypeCtx}
      (hC : ∀ x ∈ C, x.kind = .value) {Γ : Ctx} {path : List Nat} {e : Eff}
      (h : CheckFormation.declaredEff q P C Γ path e = true) : noTappEff e := by
    cases e with
    | mk _ fs =>
      simp only [CheckFormation.declaredEff] at h
      exact CheckFormation.declaredTys_noTapp hC h
  theorem CheckFormation.declaredTel_noTapp {q : CheckFormation.Input} {P : Refinement.Program} {C : TypeCtx}
      (hC : ∀ x ∈ C, x.kind = .value) {Γ : Ctx} {path : List Nat} {t : Tel}
      (h : CheckFormation.declaredTel q P C Γ path t = true) : noTappTel t := by
    cases t with
    | done r e =>
      simp only [CheckFormation.declaredTel, Bool.and_eq_true] at h
      exact ⟨CheckFormation.declaredTy_noTapp hC h.1, CheckFormation.declaredEff_noTapp hC h.2⟩
    | param _ a t =>
      simp only [CheckFormation.declaredTel, Bool.and_eq_true] at h
      exact ⟨CheckFormation.declaredTy_noTapp hC h.1, CheckFormation.declaredTel_noTapp hC h.2⟩
end

/-- 型パラメータが全て値の kind の型文脈で注釈の検査に通る型は、読む位置に型変数の適用を持たない。 -/
theorem Check.annotation_readPreds {q : Check.Input} {C : TypeCtx} (hC : ∀ x ∈ C, x.kind = .value) {Γ : Ctx}
    {path : List Nat} {a : Ty} (h : Check.annotation q C Γ path a = true) : a.ReadPredsAt (fun _ _ => True) := by
  simp only [Check.annotation, CheckFormation.annotation, Bool.and_eq_true] at h
  exact Ty.readPredsAt_of_noTapp a (CheckFormation.declaredTy_noTapp hC h.2.2)

/-- `match` の式の検査が通れば、照合する型（案内の型）は、型パラメータが全て値の kind の型文脈で、読む位置に型変数の
適用を持たない。 -/
theorem Check.checkExprAt_matchE_readPreds {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    (hC : ∀ x ∈ C, x.kind = .value) {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat}
    {b : Ty} {s : Expr} {arms : Arms} {a : Ty} {ε : Eff} {h : Check.Hints} {gs ga : Check.Guide}
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.matchE b s arms) a ε (.node .E_Match h [gs, ga]) = true) :
    (h.ty 0).ReadPredsAt (fun _ _ => True) := by
  rw [Check.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true, Check.allChecks] at hc
  exact Check.annotation_readPreds hC hc.2.2.2.2.2.2.2.1

/-- `match` の式（`Expr.MathMeaningAtIn.matchE`）の、照合する型の前提を型文脈から出す形: 型パラメータが全て値の kind の
型文脈では、照合する型は読む位置に型変数の適用を持たない（`Check.checkExprAt_matchE_readPreds`）。 -/
theorem Expr.MathMeaningAtIn.matchE_ofCtx {Obs : MetricObligation → Prop} {cons : ConName → Option ConDecl}
    {ι : SymbolModel} {ts : List Ty} {η : ObservationEnvModel} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {b : Ty} {s : Expr} {arms : Arms} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : cons = q.D.core.cons)
    (hread : ConsFieldsReadable cons) (hqs : q.formation.Sound q.D.core) (hDp : ReflectPatternDeclsAgree q B)
    (hb : b.Support (· ∈ q.formation.atoms)) (hCv : ∀ x ∈ C, x.kind = .value) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hL : E.MathLocals ι η ηΓ Γ) (hQ : E.LocalsCallsAll ι η Q path) (hpa : ∀ x ∈ path, x.interpret ι η = true)
    (ihs : Expr.MathMeaningAtIn Obs cons ι ts η Q B s q rows Δ C Γ Φ R .other E path ηΓ)
    (iha : ∀ (T : Ty) (path₁ : List Pred) (st : Option Term) (ηΓ' : ObservationEnvModel),
      T.Support (· ∈ q.formation.atoms) → ObservationEnvModel.MathCtxSubst cons ι ts ηΓ' (Γ.extend T) →
      (E.push st T).MathLocals ι η ηΓ' (Γ.extend T) →
      (E.push st T).LocalsCallsAll ι η Q path₁ → (∀ x ∈ path₁, x.interpret ι η = true) →
      (∀ st', st = some st' → ηΓ' 0 = st'.interpret ι η) → (∀ t, st = some t → t.CallsAll Q) →
      Arms.MathMeaningAtIn Obs cons ι ts η Q B arms q rows (localExtend 1 Δ) C (Γ.extend T) (Φ.map Pred.lift)
        (R.map (Ty.shiftV 1 0)) p (E.push st T) path₁ st ηΓ') :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.matchE b s arms) q rows Δ C Γ Φ R p E path ηΓ :=
  Expr.MathMeaningAtIn.matchE hr hD hcons hread hqs hDp hb hη hΦ hL hQ hpa
    (fun _ _ _ _ _ _ hc => Check.checkExprAt_matchE_readPreds hCv hc) ihs iha

/-- パターンで終わるブロック（`Block.MathMeaningAtIn.lastPat`）の、注釈の型の前提を型文脈から出す形。 -/
theorem Block.MathMeaningAtIn.lastPat_ofCtx {Obs : MetricObligation → Prop} {cons : ConName → Option ConDecl}
    {ι : SymbolModel} {ts : List Ty} {η : ObservationEnvModel} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {x : BindKind} {pat : Pattern} {t : Ty} {e : Expr} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : cons = q.D.core.cons)
    (hread : ConsFieldsReadable cons) (hqs : q.formation.Sound q.D.core) (hDp : ReflectPatternDeclsAgree q B)
    (ht : t.Support (· ∈ q.formation.atoms)) (hCv : ∀ x ∈ C, x.kind = .value) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ihe : Expr.MathMeaningAtIn Obs cons ι ts η Q B e q rows Δ C Γ Φ R .other E path ηΓ) :
    Block.MathMeaningAtIn Obs cons ι ts η Q B (.lastPat x pat t e) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Block.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Block.reflectReadsPeeled_lastPat B x pat t e) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  have htR : t.ReadPredsAt (fun _ _ => True) := by
    have ho' := ho
    unfold Block.reflectCases? at ho'
    obtain ⟨gs, hgs, -⟩ := Option.bind_eq_some_iff.mp ho'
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
        rw [Check.checkBlockAt.eq_def] at hc
        simp only [Bool.and_eq_true] at hc
        obtain ⟨_, hc⟩ := hc
        cases hδ : CheckPatterns.surfacePatTy q.formation q.D pat t with
        | none => simp [hδ] at hc
        | some δ =>
          simp only [hδ, Check.allChecks, Bool.and_eq_true, Bool.and_true] at hc
          exact Check.annotation_readPreds hCv hc.2.2.2.1
  exact Block.MathMeaningAtIn.lastPat hr hD hcons hread hqs hDp ht htR hη hΦ ihe path' g a ε o ha hg hc ho hObs hcvr

/-- パターンの束縛のブロック（`Block.MathMeaningAtIn.bindPat`）の、注釈の型の前提を型文脈から出す形。 -/
theorem Block.MathMeaningAtIn.bindPat_ofCtx {Obs : MetricObligation → Prop} {cons : ConName → Option ConDecl}
    {ι : SymbolModel} {ts : List Ty} {η : ObservationEnvModel} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {x : BindKind} {pat : Pattern} {t : Ty} {e : Expr} {rest : Block}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : cons = q.D.core.cons)
    (hread : ConsFieldsReadable cons) (hqs : q.formation.Sound q.D.core) (hDp : ReflectPatternDeclsAgree q B)
    (ht : t.Support (· ∈ q.formation.atoms)) (hCv : ∀ x ∈ C, x.kind = .value) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hL : E.MathLocals ι η ηΓ Γ) (hQ : E.LocalsCallsAll ι η Q path) (hp : ∀ x ∈ path, x.interpret ι η = true)
    (ihe : Expr.MathMeaningAtIn Obs cons ι ts η Q B e q rows Δ C Γ Φ R .other E path ηΓ)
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
  have htR : t.ReadPredsAt (fun _ _ => True) := by
    have ho' := ho
    unfold Block.reflectCases? at ho'
    obtain ⟨gs, hgs, -⟩ := Option.bind_eq_some_iff.mp ho'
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
        rw [Check.checkBlockAt.eq_def] at hc
        simp only [Bool.and_eq_true] at hc
        obtain ⟨_, hc⟩ := hc
        cases hδ : CheckPatterns.surfacePatTy q.formation q.D pat t with
        | none => simp [hδ] at hc
        | some δ =>
          simp only [hδ, Check.allChecks, Bool.and_eq_true, Bool.and_true] at hc
          exact Check.annotation_readPreds hCv hc.2.2.1
  exact Block.MathMeaningAtIn.bindPat hr hD hcons hread hqs hDp ht htR hη hΦ hL hQ hp ihe ihr path' g a ε o ha
    hg hc ho hObs hcvr

/-! ## 値の引数の局所の参照 -/

/-- 依存列の検査（`CheckArguments.valsTel`）が通れば、値の列のどの値も、ある型と案内で値の検査（`CheckArguments.arg`）に
通る。 -/
theorem CheckArguments.valsTel_mem_arg {q : CheckFormation.Input} {D : Declarations} {B : Builtins} {sat : SatDec}
    {C : TypeCtx} {Γ0 : Ctx} {k : Nat} {Γ : Ctx} {Φ : List Pred} {limit : Nat} :
    (vs : List Val) → ∀ {path : List Nat} {t : Tel} {r : Ty} {e : Eff} {gs : List CheckArguments.ElemGuide},
      CheckArguments.valsTel q D B sat C Γ0 k Γ Φ limit path vs t r e gs = true →
      ∀ w ∈ vs, ∃ path' a g, CheckArguments.arg q D B sat C Γ0 k Γ Φ limit path' w a g = true
  | [], _, _, _, _, _, _, w, hw => by cases hw
  | v :: vs, path, t, r, e, gs, h, w, hw => by
    cases t with
    | done _ _ => cases gs <;> simp [CheckArguments.valsTel] at h
    | param _ a rest =>
      cases gs with
      | nil => simp [CheckArguments.valsTel] at h
      | cons g gs =>
        cases g with
        | mk b g c =>
          simp only [CheckArguments.valsTel, Bool.and_eq_true] at h
          rcases List.mem_cons.mp hw with rfl | hw
          · exact ⟨_, _, _, h.2.1⟩
          · exact CheckArguments.valsTel_mem_arg vs h.2.2.2 w hw

/-- 局所の辞書の検査が通れば、その番号の局所は文脈で見える。 -/
theorem CheckArguments.dict_var_locals {q : CheckFormation.Input} {D : Declarations} {B : Builtins}
    {sat : SatDec} {C : TypeCtx} {Γ : Ctx} {path : List Nat} {d : DictEv} {a : Ty} {g : CheckArguments.DictGuide}
    {j : Nat} (hv : d.toVal = .var j) (h : CheckArguments.dict q D B sat C Γ path d a g = true) :
    ∃ b, Γ[j]? = some (some b) := by
  cases d with
  | «local» i =>
    simp only [DictEv.toVal, Val.var.injEq] at hv
    subst hv
    cases g <;> simp only [CheckArguments.dict] at h <;> try contradiction
    all_goals (split at h <;> first | exact ⟨_, by assumption⟩ | contradiction)
  | clause s i depth =>
    simp only [DictEv.toVal, Val.var.injEq] at hv
    subst hv
    cases g <;> simp only [CheckArguments.dict] at h <;> try contradiction
    all_goals (split at h <;> first | exact ⟨_, by assumption⟩ | contradiction)
  | impl _ _ _ _ => simp [DictEv.toVal] at hv
  | super _ _ => simp [DictEv.toVal] at hv

/-- 束縛の下へ上げた変数の値が値の検査に通れば、その変数は上げる前の文脈で見える。上げた文脈は、元の文脈に型の列を積んだ
文脈で、辞書の値の検査は元の文脈で読む。 -/
theorem CheckArguments.arg_var_shift_locals {q : CheckFormation.Input} {D : Declarations} {B : Builtins}
    {sat : SatDec} {C : TypeCtx} {Γ : Ctx} {as : List Ty} {Φ : List Pred} {limit : Nat} {j : Nat} :
    (g : CheckArguments.ArgGuide) → {path : List Nat} → {a : Ty} →
    CheckArguments.arg q D B sat C Γ as.length (bindParams Γ as) Φ limit path (.var (j + as.length)) a g = true →
    ∃ b, Γ[j]? = some (some b)
  | .var, path, a, h => by
    simp only [CheckArguments.arg] at h
    rw [bindParams_getElem?_ge (by omega), Nat.add_sub_cancel] at h
    cases hj : Γ[j]? with
    | none => simp [hj] at h
    | some o =>
      cases o with
      | none => simp [hj] at h
      | some b => exact ⟨b, rfl⟩
  | .dictionary d b g', path, a, h => by
    simp only [CheckArguments.arg, Bool.and_eq_true] at h
    obtain ⟨hv, -, hd⟩ := h
    have hv' : d.toVal = .var j := by
      cases d with
      | «local» i =>
        simp [CheckArguments.valueEq, DictEv.toVal, Val.rename] at hv ⊢
        omega
      | clause s i depth =>
        simp [CheckArguments.valueEq, DictEv.toVal, Val.rename] at hv ⊢
        omega
      | impl _ _ _ _ => simp [CheckArguments.valueEq, DictEv.toVal, Val.rename] at hv
      | super _ _ => simp [CheckArguments.valueEq, DictEv.toVal, Val.rename] at hv
    exact CheckArguments.dict_var_locals hv' hd
  | .refine b p s pr g', path, a, h => by
    simp only [CheckArguments.arg, Val.toTerm?, Bool.and_eq_true] at h
    exact CheckArguments.arg_var_shift_locals g' h.2.1
  | .const, _, _, h => by simp [CheckArguments.arg] at h
  | .con, _, _, h => by simp [CheckArguments.arg] at h
  | .conFields _ _, _, _, h => by simp [CheckArguments.arg] at h
  | .list _, _, _, h => by simp [CheckArguments.arg] at h

mutual
  /-- 束縛の下へ上げた値が値の検査に通れば、値の中の局所の変数は上げる前の文脈で見える。上げた文脈は、元の文脈に型の列を
  積んだ文脈で、辞書の値の検査は元の文脈で読む（`CheckArguments.arg_var_shift_locals` の、値の全ての形の版）。 -/
  theorem CheckArguments.arg_shift_localsIn {q : CheckFormation.Input} {D : Declarations} {B : Builtins}
      {sat : SatDec} {C : TypeCtx} {Γ : Ctx} {as : List Ty} {Φ : List Pred} {limit : Nat} :
      (g : CheckArguments.ArgGuide) → {path : List Nat} → {a : Ty} → (v : Val) →
      CheckArguments.arg q D B sat C Γ as.length (bindParams Γ as) Φ limit path (v.rename (· + as.length)) a g = true →
      v.LocalsIn Γ
    | g, path, a, .var j, h => by
      simpa [Val.LocalsIn] using CheckArguments.arg_var_shift_locals (j := j) g (by simpa [Val.rename] using h)
    | g, path, a, .con c us vs, h => by
      cases vs with
      | nil => simp [Val.LocalsIn, Val.LocalsInList]
      | cons w ws =>
        simp only [Val.rename] at h
        cases g with
        | conFields record gs =>
          simp only [Val.renameList, CheckArguments.arg] at h
          split at h
          · simp only [Bool.and_eq_true] at h
            obtain ⟨-, -, -, -, -, hfl, -⟩ := h
            have hl := CheckArguments.fields_shift_localsIn gs (w :: ws) (by simpa [Val.renameList] using hfl)
            simpa [Val.LocalsIn] using hl
          · cases h
        | refine b p s pr g' =>
          simp only [CheckArguments.arg, Val.toTerm?, Bool.and_eq_true] at h
          exact CheckArguments.arg_shift_localsIn g' (.con c us (w :: ws)) (by simpa [Val.rename] using h.2.1)
        | dictionary d b g' =>
          simp only [CheckArguments.arg, Bool.and_eq_true] at h
          have h0 : CheckArguments.valueEq q.atoms (.con c (us.map (renameTy (· + as.length)))
              (Val.renameList (· + as.length) (w :: ws))) (d.toVal.rename (· + as.length)) = false := by
            cases d <;> rfl
          rw [h0] at h
          exact absurd h.1 (by simp)
        | var => simp [CheckArguments.arg] at h
        | const => simp [CheckArguments.arg] at h
        | con => simp [Val.renameList, CheckArguments.arg] at h
        | list _ => simp [CheckArguments.arg] at h
    | g, path, a, .list vs, h => by
      simp only [Val.rename] at h
      cases g with
      | list gs =>
        cases a with
        | list a =>
          simp only [CheckArguments.arg, Bool.and_eq_true] at h
          simpa [Val.LocalsIn] using CheckArguments.elems_shift_localsIn gs vs h.2
        | _ => simp [CheckArguments.arg] at h
      | refine b p s pr g' =>
        simp only [CheckArguments.arg, Val.toTerm?, Bool.and_eq_true] at h
        exact CheckArguments.arg_shift_localsIn g' (.list vs) (by simpa [Val.rename] using h.2.1)
      | dictionary d b g' =>
        simp only [CheckArguments.arg, Bool.and_eq_true] at h
        have h0 : CheckArguments.valueEq q.atoms (.list (Val.renameList (· + as.length) vs))
            (d.toVal.rename (· + as.length)) = false := by
          cases d <;> rfl
        rw [h0] at h
        exact absurd h.1 (by simp)
      | var => simp [CheckArguments.arg] at h
      | const => simp [CheckArguments.arg] at h
      | con => simp [CheckArguments.arg] at h
      | conFields _ _ => simp [CheckArguments.arg] at h
    | _, _, _, .const _, _ | _, _, _, .fnRef .., _ | _, _, _, .prim .., _ | _, _, _, .lam .., _
    | _, _, _, .dependentLam .., _ | _, _, _, .closure .., _ | _, _, _, .op .., _ | _, _, _, .raise .., _
    | _, _, _, .loc _, _ | _, _, _, .mapV .., _ | _, _, _, .setV _, _ | _, _, _, .bytesV _, _
    | _, _, _, .dict .., _ | _, _, _, .super .., _ | _, _, _, .externalRef .., _ | _, _, _, .externalHandle .., _
    | _, _, _, .pathBases _, _ | _, _, _, .scopePattern _, _ | _, _, _, .checkedAt .., _ | _, _, _, .atError _, _
    | _, _, _, .checked _, _ | _, _, _, .checkedRequest .., _ => by simp [Val.LocalsIn]

  theorem CheckArguments.elems_shift_localsIn {q : CheckFormation.Input} {D : Declarations} {B : Builtins}
      {sat : SatDec} {C : TypeCtx} {Γ : Ctx} {as : List Ty} {Φ : List Pred} {limit : Nat} :
      (gs : List CheckArguments.ElemGuide) → {path : List Nat} → {a : Ty} → (vs : List Val) →
      CheckArguments.elems q D B sat C Γ as.length (bindParams Γ as) Φ limit path
        (Val.renameList (· + as.length) vs) a gs = true →
      Val.LocalsInList Γ vs
    | _, _, _, [], _ => by simp [Val.LocalsInList]
    | .mk b g c :: gs, path, a, v :: vs, h => by
      simp only [Val.renameList, CheckArguments.elems, Bool.and_eq_true] at h
      exact ⟨CheckArguments.arg_shift_localsIn g v h.1, CheckArguments.elems_shift_localsIn gs vs h.2.2⟩
    | [], _, _, _ :: _, h => by simp [Val.renameList, CheckArguments.elems] at h

  theorem CheckArguments.fields_shift_localsIn {q : CheckFormation.Input} {D : Declarations} {B : Builtins}
      {sat : SatDec} {C : TypeCtx} {Γ : Ctx} {as : List Ty} {Φ : List Pred} {limit : Nat} :
      (gs : List CheckArguments.ElemGuide) → {path : List Nat} → {bs : List Ty} → (vs : List Val) →
      CheckArguments.fields q D B sat C Γ as.length (bindParams Γ as) Φ limit path
        (Val.renameList (· + as.length) vs) bs gs = true →
      Val.LocalsInList Γ vs
    | _, _, _, [], _ => by simp [Val.LocalsInList]
    | .mk b g c :: gs, path, b' :: bs, v :: vs, h => by
      simp only [Val.renameList, CheckArguments.fields, Bool.and_eq_true] at h
      exact ⟨CheckArguments.arg_shift_localsIn g v h.2.1, CheckArguments.fields_shift_localsIn gs vs h.2.2.2⟩
    | [], _, _, _ :: _, h => by simp [Val.renameList, CheckArguments.fields] at h
    | _ :: _, _, [], _ :: _, h => by simp [Val.renameList, CheckArguments.fields] at h
end

/-- 値を持つ引数は、引数の計画の値の列（`argValues`）に、上げた値として現れる。 -/
theorem mem_argValues_of_argValue (k : Nat) : (args : Exprs) → ∀ e ∈ args.reflectList, ∀ v, e.argValueOf? = some v →
    v.rename (· + k) ∈ argValues k args.argPlan
  | .nil, e, he, _, _ => by cases he
  | .cons e' rest, e, he, v, hv => by
    rcases List.mem_cons.mp he with rfl | he
    · simp [Exprs.argPlan, hv, argValues]
    · have ih := mem_argValues_of_argValue k rest e he v hv
      cases he' : e'.argValueOf? <;> simp [Exprs.argPlan, he', argValues, ih]

/-- 引数の計画の値の列の長さは引数の数である。 -/
theorem argValues_argPlan_length (k : Nat) : (args : Exprs) → (argValues k args.argPlan).length = args.length
  | .nil => rfl
  | .cons e rest => by
    have ih := argValues_argPlan_length k rest
    cases he : e.argValueOf? <;> simp [Exprs.argPlan, he, argValues, ih, Exprs.length]

/-- 位置の列が欄の位置の並べ替えなら、書いた値はどれも宣言の順に並べた列に現れる。 -/
theorem mem_recordFields_of_mem {α : Type} {positions : List Nat} {vs : List α} {fb w : α}
    (hp : positions.Perm (List.range positions.length)) (hl : vs.length = positions.length) (hw : w ∈ vs) :
    w ∈ recordFields positions.length positions vs fb := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
  have h := recordFields_getElem fb hp hl (k := k) (by omega)
  exact List.mem_of_getElem? h

/-- 直接の呼出しの依存列の検査から、値の引数の局所の参照が呼ぶ側の文脈で見えること: 位置の列が引数の位置の並べ替えで、
依存列の検査（仮引数を足した文脈、元の文脈は呼ぶ側の文脈）が通れば、値の引数の中の変数は呼ぶ側の文脈で型を持つ
（`CheckArguments.arg_shift_localsIn`）。 -/
theorem Check.callDirect_valsTel_localsIn {q : Check.Input} {C : TypeCtx} {Γ : Ctx} {as : List Ty} {Φ' : List Pred}
    {path : List Nat} {pre : List Val} {positions : List Nat} {args : Exprs} {t : Tel} {r : Ty} {e : Eff}
    {h : Check.Hints}
    (hp : positions.Perm (List.range positions.length)) (hlen : args.length = positions.length)
    (hvt : Check.valsTel q C Γ as.length (bindParams Γ as) Φ' path
      (pre ++ recordFields positions.length positions (argValues as.length args.argPlan) (.const .unit)) t r e h 0 = true) :
    ∀ e ∈ args.reflectList, ∀ v, e.argValueOf? = some v → v.LocalsIn Γ := by
  intro x hx v hv
  have hm := mem_argValues_of_argValue as.length args x hx _ hv
  have hm' : v.rename (· + as.length) ∈
      pre ++ recordFields positions.length positions (argValues as.length args.argPlan) (.const .unit) :=
    List.mem_append_right _ (mem_recordFields_of_mem hp (by rw [argValues_argPlan_length, hlen]) hm)
  unfold Check.valsTel at hvt
  obtain ⟨_, _, _, ha⟩ := CheckArguments.valsTel_mem_arg _ hvt _ hm'
  exact CheckArguments.arg_shift_localsIn _ v ha

/-- 直接の呼出しの検査（`E_CallDirect`）から、値の引数の局所の参照が呼ぶ側の文脈で見えること。 -/
theorem Check.checkExprAt_callDirect_localsIn {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {f : Expr}
    {labels : List (Option String)} {positions : List Nat} {args : Exprs} {a : Ty} {ε : Eff} {h : Check.Hints}
    {ga : Check.Guide}
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.call f labels positions args) a ε
      (.node .E_CallDirect h [ga]) = true) :
    ∀ e ∈ args.reflectList, ∀ v, e.argValueOf? = some v → v.LocalsIn Γ := by
  rw [Check.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · simp only [Check.allChecks, Bool.and_eq_true, Bool.and_true, decide_eq_true_eq] at hc
    obtain ⟨⟨_, hlen⟩, hok, -, hvt, -⟩ := hc
    have hperm := hok.2.2.2.1
    simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append] at hperm
    have hpl := hperm.length_eq
    simp only [List.length_range] at hpl
    rw [← hpl] at hperm
    exact Check.callDirect_valsTel_localsIn hperm hlen hvt
  · simp at hc

/-! ## 継続を隠した文脈への移し -/

/-- 継続を隠した文脈（`hideConts`）は、元の文脈の意味を満たす環境で意味を満たす。隠した文脈の型のある位置は、元の文脈の
同じ位置で同じ型を持つ。 -/
theorem ObservationEnvModel.MathCtxSubst.hideConts {cons : ConName → Option ConDecl} {ι : SymbolModel}
    {ts : List Ty} {η : ObservationEnvModel} {Γ : Ctx} (h : ObservationEnvModel.MathCtxSubst cons ι ts η Γ) :
    ObservationEnvModel.MathCtxSubst cons ι ts η (hideConts Γ) :=
  ⟨h.1, fun i a hi => h.2 i a (hideConts_lookup.mp hi).1⟩

/-- 局所の対応（`ReflectTermEnv.MathLocals`）は、継続を隠した文脈へ移る。 -/
theorem ReflectTermEnv.MathLocals.hideConts {ι : SymbolModel} {η ηΓ : ObservationEnvModel} {Γ : Ctx}
    {E : ReflectTermEnv} (h : E.MathLocals ι η ηΓ Γ) : E.MathLocals ι η ηΓ (hideConts Γ) :=
  fun i a hi => h i a (hideConts_lookup.mp hi).1

/-! ## record の更新の残す欄 -/

/-- record の更新で残す欄の観測の列: 書き換えない位置の欄の観測を、宣言の順に並べる。 -/
def recordKeptFields (n : Nat) (positions : List Nat) (fs : List (Option Observation)) : List (Option Observation) :=
  (List.range n).flatMap fun i => if i ∈ positions then [] else [fs[i]?.join]

/-- record の更新のパターン（`recordUpdatePattern`）の束縛型の意味: 元の値が構成子 `c` の観測で、data の型の意味を
満たせば、残す欄の観測の列は束縛型の列の意味を満たす。 -/
theorem Check.recordUpdate_keptMeanings {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {c : ConName} {n : Nat} {positions : List Nat} {us : List Ty} {cd : ConDecl} {δ : List Ty}
    (hcons : cons = q.D.core.cons) (hqs : q.formation.Sound q.D.core) (hcd : q.D.core.cons c = some cd)
    (hus : Ty.SupportList (· ∈ q.formation.atoms) us)
    (hδ : CheckPatterns.patTy q.formation q.D.core (recordUpdatePattern c n positions) (Ty.data cd.data us) = some δ)
    {η : ObservationEnvModel} {fs : List (Option Observation)}
    (hm : MathMeaning cons ι η ((Ty.data cd.data us).subst ts []) (some (.dataValue c fs))) :
    MathMeanings cons ι η (δ.map (·.subst ts [])) (recordKeptFields n positions fs) := by
  unfold recordUpdatePattern at hδ
  obtain ⟨d, ts', cd', hcore, hcd', _, hlen, hwf, hpts⟩ := CheckPatterns.patTy_con_some_wf hδ
  rw [hcd] at hcd'
  cases hcd'
  have hts' : ts' = us := by
    simp only [Ty.core, Ty.data.injEq] at hcore
    exact hcore.2.symm
  subst hts'
  have hmd := MathMeaning.subst_strip_data (Ty.data cd.data ts') rfl hm
  obtain ⟨c', cd', fs', heq, hc', _, hfs'⟩ := MathMeaning.data_cases hmd
  simp only [Option.some.injEq, Observation.dataValue.injEq] at heq
  obtain ⟨rfl, rfl⟩ := heq
  rw [hcons, hcd] at hc'
  cases hc'
  have hfields := hqs.fields c cd hcd
  have hws : ∀ t ∈ cd.args, t.WF 0 cd.ntys 0 := Ty.wfList_iff.mp (CheckFormation.wfTys_sound hfields hwf)
  have h := CheckPatterns.patTys_meanings (cons := cons) (ι := ι) (ηΓ := η) (τs := ts) _ _
    (fun i => if i ∈ positions then [] else [fs[i]?.join]) hpts ?_
  · simpa [recordKeptFields] using h
  intro i qi Ti δi hqi hTi hpi
  simp only [List.getElem?_map] at hqi
  obtain ⟨j, hj, hqj⟩ := Option.map_eq_some_iff.mp hqi
  obtain ⟨_, hj⟩ := List.getElem?_eq_some_iff.mp hj
  simp only [List.getElem_range] at hj
  subst hj
  subst hqj
  by_cases hp : i ∈ positions
  · simp only [hp, ↓reduceIte] at hpi ⊢
    rw [CheckPatterns.patTy_wild] at hpi
    cases hpi
    exact .nil
  · simp only [hp, ↓reduceIte] at hpi ⊢
    have hpi' : δi = [Ti.normWith q.formation.atoms] := by
      have : CheckPatterns.patTy q.formation q.D.core .var Ti = some [Ti.normWith q.formation.atoms] := rfl
      rw [this] at hpi
      cases hpi
      rfl
    subst hpi'
    refine .cons ?_ .nil
    cases hA : cd.args[i]? with
    | none => simp [hA] at hTi
    | some A =>
      simp only [List.getElem?_map, hA, Option.map_some, Option.some.injEq] at hTi
      subst hTi
      have hAs : A.Support (· ∈ q.formation.atoms) :=
        Ty.SupportList.iff.mp hfields A (List.mem_of_getElem? hA)
      have hk : (cd.args.map (Ty.subst ((ts'.map (·.subst ts [])).map Ty.norm) []))[i]? =
          some (A.subst ((ts'.map (·.subst ts [])).map Ty.norm) []) := by
        simp [hA]
      obtain ⟨ox, hox, hmx⟩ := MathMeanings.getElem? hfs' hk
      rw [hox]
      simp only [Option.join_some]
      have hTs := CheckFormation.substTy_support (es := []) hAs hus (by simp)
      rw [Ty.normWith_eq_norm _ _ hTs, MathMeaning.norm_subst_iff, CheckFormation.substTy_eq hAs hus (by simp),
        Ty.subst_subst_typeArgs_of_support (hws A (List.mem_of_getElem? hA)) (by omega) hAs ts]
      rwa [← Ty.normTys_eq_map, Ty.subst_norm_images] at hmx

/-- record の更新の検査の束縛型（元の値と書いた欄の値を束縛した下の、更新のパターンの束縛型）の意味: 元の値が構成子 `c` の
観測で data の型の意味を満たせば、残す欄の観測の列は、束縛を足した環境で束縛型の列の意味を満たす。 -/
theorem Check.recordUpdate_keptMeanings_shift {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {c : ConName} {n : Nat} {positions : List Nat} {us : List Ty} {cd : ConDecl} {δ : List Ty}
    (hcons : cons = q.D.core.cons) (hqs : q.formation.Sound q.D.core) (hcd : q.D.core.cons c = some cd)
    (hus : Ty.SupportList (· ∈ q.formation.atoms) us)
    (hts : ∀ t ∈ ts, t.WF 0 0 0) (os : List (Option Observation))
    (hδ : CheckPatterns.altsTy q.formation q.D.core
      [⟨recordUpdatePattern c n positions, List.range (recordUpdatePattern c n positions).binders⟩]
      ((Ty.data cd.data us).shiftV os.length 0) = some δ)
    {η : ObservationEnvModel} {fs : List (Option Observation)}
    (hm : MathMeaning cons ι η ((Ty.data cd.data us).subst ts []) (some (.dataValue c fs))) :
    MathMeanings cons ι (η.bindArgs os) (δ.map (·.subst ts [])) (recordKeptFields n positions fs) := by
  unfold CheckPatterns.altsTy at hδ
  obtain ⟨first, hf, h1⟩ := Option.bind_eq_some_iff.mp hδ
  simp only [List.head?, Option.some.injEq] at hf
  subst hf
  obtain ⟨γ, hγ, h2⟩ := Option.bind_eq_some_iff.mp h1
  split at h2
  · cases h2
    have hsup : (Ty.data cd.data us).Support (· ∈ q.formation.atoms) := by
      simpa [Ty.Support] using hus
    rw [CheckPatterns.patTy_shiftV hqs os.length 0 hsup] at hγ
    obtain ⟨δ0, hδ0, rfl⟩ := Option.map_eq_some_iff.mp hγ
    have hms := Check.recordUpdate_keptMeanings hcons hqs hcd hus hδ0 hm
    rw [List.map_map]
    exact MathMeanings.map_imp δ0 hms
      (fun a _ o h => (MathMeaning.subst_shiftV_iff hts (ObservationEnvModel.bindArgs_shift η os) a o).mpr h)
  · cases h2

/-- 局所の辞書の検査の意味: 局所の変数を指す辞書の検査が通れば、検査の型は、その局所の変数の観測で意味を満たす。 -/
theorem CheckArguments.dict_var_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : CheckFormation.Input} {D : Declarations} {B : Builtins} {sat : SatDec} {C : TypeCtx} {Γ : Ctx}
    {path : List Nat} {d : DictEv} {a : Ty} {g : CheckArguments.DictGuide} {j : Nat} {η : ObservationEnvModel}
    (hv : d.toVal = .var j) (hctx : CheckFormation.CtxSupport q.atoms Γ)
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts η Γ) (ha : a.Support (· ∈ q.atoms))
    (h : CheckArguments.dict q D B sat C Γ path d a g = true) : MathMeaning cons ι η (a.subst ts []) (η j) := by
  cases d with
  | «local» i =>
    simp only [DictEv.toVal, Val.var.injEq] at hv
    subst hv
    cases g <;> simp only [CheckArguments.dict] at h <;> try contradiction
    all_goals (split at h <;> try contradiction)
    all_goals
      rename_i cl t hb'
      have heq := (CheckCompare.rawTyEq_spec (hctx _ _ hb') ha).mp h
      subst heq
      exact hη.2 _ _ hb'
  | clause s i depth =>
    simp only [DictEv.toVal, Val.var.injEq] at hv
    subst hv
    cases g <;> simp only [CheckArguments.dict] at h <;> try contradiction
    all_goals (split at h <;> try contradiction)
    all_goals
      rename_i cl t hb'
      have heq := (CheckCompare.rawTyEq_spec (hctx _ _ hb') ha).mp h
      subst heq
      exact hη.2 _ _ hb'
  | impl _ _ _ _ => simp [DictEv.toVal] at hv
  | super _ _ => simp [DictEv.toVal] at hv

/-- 変数の値の検査の数学の意味（深さが 0 で、辞書を検査する文脈が同じ文脈の場合）: 変数を辞書として検査する場合も、
辞書の型はその局所の型である。 -/
theorem CheckArguments.arg_var_math_self {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : CheckFormation.Input} {D : Declarations} {B : Builtins} {sat : SatDec}
    {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {limit : Nat} {j : Nat} {η : ObservationEnvModel}
    (hr : q.reading = .math) (hctx : CheckFormation.CtxSupport q.atoms Γ)
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts η Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι η = true) :
    (g : ArgGuide) → (path : List Nat) → (b : Ty) → b.Support (· ∈ q.atoms) → g.Support q.atoms →
    CheckArguments.arg q D B sat C Γ 0 Γ Φ limit path (.var j) b g = true →
    MathMeaning cons ι η (b.subst ts []) (η j)
  | .var, path, b, hb, _, h => by
    simp only [CheckArguments.arg] at h
    split at h
    · rename_i b' hb'
      simp only [Bool.and_eq_true] at h
      have heq := (CheckCompare.rawTyEq_spec (hctx j b' hb') hb).mp h.1
      subst heq
      exact hη.2 j b' hb'
    · cases h
  | .dictionary d b0 g0, path, b, hb, hg, h => by
    simp only [CheckArguments.arg, Bool.and_eq_true] at h
    obtain ⟨hv, heq, hd⟩ := h
    have hv' : d.toVal = .var j := by
      cases d with
      | «local» i => simp [CheckArguments.valueEq, DictEv.toVal, Val.rename] at hv ⊢; omega
      | clause s i depth => simp [CheckArguments.valueEq, DictEv.toVal, Val.rename] at hv ⊢; omega
      | impl _ _ _ _ => simp [CheckArguments.valueEq, DictEv.toVal, Val.rename] at hv
      | super _ _ => simp [CheckArguments.valueEq, DictEv.toVal, Val.rename] at hv
    have hb0 : b0.Support (· ∈ q.atoms) := hg.2.1
    rw [Ty.shiftV_zero] at heq
    have heq' := (CheckCompare.rawTyEq_spec hb0 hb).mp heq
    subst heq'
    exact CheckArguments.dict_var_math hv' hctx hη hb0 hd
  | .refine base pred s proof g, path, b, hb, hg, h => by
    simp only [CheckArguments.arg, Val.toTerm?, Bool.and_eq_true] at h
    obtain ⟨heq, hin, -, -, -, hpf, -⟩ := h
    have hbase : (Ty.refined base pred).Support (· ∈ q.atoms) := hg.1
    have heq := (CheckCompare.rawTyEq_spec hbase hb).mp heq
    subst heq
    have ih := CheckArguments.arg_var_math_self hr hctx hη hΦ g (path ++ [0]) base hg.1 hg.2 hin
    rw [hr] at hpf
    have hgoal := LogicCertificate.checkAt_math_holds_subst hpf hη hΦ
    rw [Pred.interpret_open] at hgoal
    have hv : (Term.var j).interpret ι η = η j := by simp [Term.interpret]
    rw [← hv] at ih ⊢
    exact MathMeaning.subst_refined_iff.mpr ⟨ih, (Pred.interpret_conjuncts _ _).mp hgoal⟩
  | .const, _, _, _, _, h => by simp [CheckArguments.arg] at h
  | .con, _, _, _, _, h => by simp [CheckArguments.arg] at h
  | .conFields _ _, _, _, _, _, h => by simp [CheckArguments.arg] at h
  | .list _, _, _, _, _, h => by simp [CheckArguments.arg] at h

/-- 変数の列の値の検査の数学の意味（深さが 0 で、辞書を検査する文脈が同じ文脈の場合）。 -/
theorem CheckArguments.valsTys_vars_math_self {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : CheckFormation.Input} {D : Declarations} {B : Builtins} {sat : CheckArguments.SatDec}
    {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {limit : Nat} {η : ObservationEnvModel}
    (hr : q.reading = .math) (hD : DataTransport cons ι D.core) (hctx : CheckFormation.CtxSupport q.atoms Γ)
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts η Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι η = true) :
    (js : List Nat) → (as : List Ty) → (gs : List CheckArguments.ElemGuide) → (path : List Nat) →
    (∀ a ∈ as, a.Support (· ∈ q.atoms)) → CheckArguments.ElemGuidesSupport q.atoms gs →
    CheckArguments.valsTys q D B sat C Γ 0 Γ Φ limit path (js.map Val.var) as gs = true →
    MathMeanings cons ι η (as.map (·.subst ts [])) (js.map η)
  | [], [], [], _, _, _, _ => .nil
  | j :: js, a :: as, .mk b g c :: gs, path, has, hgs, h => by
    simp only [List.map_cons, CheckArguments.valsTys, Bool.and_eq_true] at h
    obtain ⟨-, harg, hle, hrest⟩ := h
    obtain ⟨⟨hb, hg, hc⟩, hgs⟩ := hgs
    have hm := CheckArguments.arg_var_math_self (cons := cons) (ts := ts) hr hctx hη hΦ g _ b hb hg harg
    rw [hr] at hle
    have hm' := LeCertificate.checkAs_math_transfer_subst hD hb (has a (by simp)) hc hle hη hΦ _ hm
    exact .cons hm' (CheckArguments.valsTys_vars_math_self hr hD hctx hη hΦ js as gs _
      (fun a' ha' => has a' (by simp [ha'])) hgs hrest)
  | [], [], _ :: _, _, _, _, h => by simp [CheckArguments.valsTys] at h
  | [], _ :: _, _, _, _, _, h => by simp [CheckArguments.valsTys] at h
  | _ :: _, [], _, _, _, _, h => by simp [CheckArguments.valsTys] at h
  | _ :: _, _ :: _, [], _, _, _, h => by simp [CheckArguments.valsTys] at h

/-- 残す欄の列の逆順の位置: 書き換えない位置 `i` の欄は、残す欄の列の逆順で、`i` より後ろの残す位置の数の位置にある。 -/
theorem recordKeptFields_reverse_getElem? {positions : List Nat} {fs : List (Option Observation)} :
    (n : Nat) → {i : Nat} → i < n → i ∉ positions →
    (recordKeptFields n positions fs).reverse[(((List.range n).drop (i + 1)).filter (fun j => j ∉ positions)).length]? =
      some (fs[i]?.join)
  | 0, _, hi, _ => by omega
  | n + 1, i, hi, hp => by
    unfold recordKeptFields
    rw [List.range_succ, List.flatMap_append, List.reverse_append]
    by_cases hin : i = n
    · subst hin
      have hd : List.drop (i + 1) (List.range i ++ [i]) = [] := List.drop_of_length_le (by simp)
      simp [hp, hd]
    · have hi' : i < n := by omega
      have ih := recordKeptFields_reverse_getElem? (positions := positions) (fs := fs) n hi' hp
      unfold recordKeptFields at ih
      rw [List.drop_append_of_le_length (by simp; omega), List.filter_append, List.length_append]
      by_cases hn : n ∈ positions
      · simp only [List.flatMap_cons, List.flatMap_nil, hn, ↓reduceIte, List.append_nil, List.reverse_nil,
          List.nil_append, List.filter_cons, not_true_eq_false, decide_false, Bool.false_eq_true, List.filter_nil,
          List.length_nil, Nat.add_zero]
        exact ih
      · simp only [List.flatMap_cons, List.flatMap_nil, hn, ↓reduceIte, List.append_nil, List.reverse_singleton,
          List.filter_cons, not_false_eq_true, decide_true, List.filter_nil, List.length_singleton]
        rw [List.singleton_append, List.getElem?_cons_succ]
        exact ih

/-- 書いた欄の値の列の観測: 束縛した変数の列（逆順）に、元の値と書いた欄の値を積んだ環境を当てると、書いた欄の観測の列に
なる。 -/
theorem boundVars_bindArgs_cons (η : ObservationEnvModel) (ob : Option Observation)
    (os : List (Option Observation)) :
    ((List.range os.length).reverse.map (η.bindArgs (ob :: os))) = os := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_reverse, List.getElem_range, List.length_range]
  have hlt : os.length - 1 - i < (ob :: os).length := by simp; omega
  simp only [ObservationEnvModel.bindArgs, hlt, ↓reduceIte, List.getElem?_reverse hlt]
  have he : (ob :: os).length - 1 - (os.length - 1 - i) = i + 1 := by simp; omega
  rw [he, List.getElem?_cons_succ, List.getElem?_eq_getElem h2, Option.join_some]

/-- record の更新の値の列の変数の番号: 書いた位置は書いた欄の値の変数（束縛の数だけ上げる）、書かない位置は残す欄の束縛の
変数。 -/
def recordUpdateIndices (n : Nat) (positions : List Nat) (m b : Nat) : List Nat :=
  (List.range n).map fun i => match fieldAt i positions (List.range m).reverse with
    | some j => j + b
    | none => (((List.range n).drop (i + 1)).filter (fun j => j ∉ positions)).length

theorem recordUpdateValues_boundVars (c : ConName) (n : Nat) (positions : List Nat) (m : Nat) :
    recordUpdateValues c n positions (boundVars m) =
      (recordUpdateIndices n positions m (recordUpdatePattern c n positions).binders).map Val.var := by
  unfold recordUpdateValues recordUpdateIndices boundVars
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  rw [fieldAt_map_eq]
  cases h : fieldAt i positions (List.range m).reverse <;> simp [h, Val.rename]

theorem bindersList_recordUpdate (positions : List Nat) (fs : List (Option Observation)) : (L : List Nat) →
    Pat.bindersList (L.map fun i => if i ∈ positions then Pat.wild else Pat.var) =
      (L.flatMap fun i => if i ∈ positions then [] else [fs[i]?.join]).length
  | [] => rfl
  | i :: L => by
    have ih := bindersList_recordUpdate positions fs L
    by_cases h : i ∈ positions
    · simp [Pat.bindersList, Pat.binders, h, ih]
    · simp [Pat.bindersList, Pat.binders, h, ih]
      omega

/-- 更新のパターンの束縛の数は、残す欄の数である。 -/
theorem recordUpdatePattern_binders (c : ConName) (n : Nat) (positions : List Nat) (fs : List (Option Observation)) :
    (recordUpdatePattern c n positions).binders = (recordKeptFields n positions fs).length := by
  simp only [recordUpdatePattern, Pat.binders, recordKeptFields]
  exact bindersList_recordUpdate positions fs _

/-- record の更新の欄の観測の列: 書いた位置は書いた欄の観測、書かない位置は元の値の欄の観測。 -/
def recordUpdateFields (n : Nat) (positions : List Nat) (os fs : List (Option Observation)) :
    List (Option Observation) :=
  (List.range n).map fun i => match fieldAt i positions os with
    | some o => o
    | none => fs[i]?.join

theorem ObservationEnvModel.bindArgs_add_length (η : ObservationEnvModel) (os : List (Option Observation)) (j : Nat) :
    (η.bindArgs os) (j + os.length) = η j := by
  have hn : ¬ (j + os.length < os.length) := by omega
  simp only [ObservationEnvModel.bindArgs, hn, ↓reduceIte, Nat.add_sub_cancel]

/-- record の更新の値の列の変数の観測: 元の値と書いた欄の値を積み、さらに残す欄を積んだ環境で、値の列の変数の観測は、
更新した欄の観測の列である。 -/
theorem recordUpdateIndices_bindArgs (η : ObservationEnvModel) (ob : Option Observation)
    (os fs : List (Option Observation)) (n : Nat) (positions : List Nat) (hpl : positions.length = os.length) :
    (recordUpdateIndices n positions os.length (recordKeptFields n positions fs).length).map
        ((η.bindArgs (ob :: os)).bindArgs (recordKeptFields n positions fs)) =
      recordUpdateFields n positions os fs := by
  unfold recordUpdateIndices recordUpdateFields
  rw [List.map_map]
  apply List.map_congr_left
  intro i hi
  have hi' := List.mem_range.mp hi
  have hfa : fieldAt i positions os =
      (fieldAt i positions (List.range os.length).reverse).map (η.bindArgs (ob :: os)) := by
    rw [← fieldAt_map_eq, boundVars_bindArgs_cons]
  cases h : fieldAt i positions (List.range os.length).reverse with
  | some j =>
    rw [h] at hfa
    simp only [Function.comp_apply, h, hfa, Option.map_some]
    exact ObservationEnvModel.bindArgs_add_length _ _ j
  | none =>
    rw [h] at hfa
    simp only [Function.comp_apply, h, hfa, Option.map_none]
    have hp : i ∉ positions := by
      intro hm
      have := fieldAt_isSome_of_mem (vs := (List.range os.length).reverse) hm (by simp [hpl])
      rw [h] at this
      cases this
    have hk := recordKeptFields_reverse_getElem? (fs := fs) n hi' hp
    have hlt := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_reverse] at hlt
    simp only [ObservationEnvModel.bindArgs, hlt, ↓reduceIte, hk, Option.join_some]

theorem ObservationEnvModel.bindArgs_bindArgs_shift_zero (η : ObservationEnvModel) (os us : List (Option Observation)) :
    ∀ i, ((η.bindArgs os).bindArgs us) (shiftIndex (os.length + us.length) 0 i) = η i := by
  intro i
  have h : shiftIndex (os.length + us.length) 0 i = (i + os.length) + us.length := by
    simp only [shiftIndex, Nat.not_lt_zero, ↓reduceIte]
    omega
  rw [h, ObservationEnvModel.bindArgs_add_length, ObservationEnvModel.bindArgs_add_length]

/-- record の更新（`E_RecordUpdate`）の検査の意味: 元の値が構成子 `c` の観測 `fs` で data の型の意味を満たし、書いた順の
観測の列 `os` が案内の型の列の意味を満たせば、書いた位置を `os` に、書かない位置を `fs` の欄にした構成子の値は、検査の型の
意味を満たす。 -/
theorem Check.checkExprAt_recordUpdate_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {c : ConName} {us : List Ty} {n : Nat} {positions : List Nat} {base : Expr}
    {args : Exprs} {a : Ty} {ε : Eff} {hh : Check.Hints} {gb ga : Check.Guide}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : cons = q.D.core.cons)
    (hsound : CheckFormation.Input.Sound q.formation q.D.core)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) (hhs : hh.Support q.formation.atoms)
    (hus : Ty.SupportList (· ∈ q.formation.atoms) us) (ha : a.Support (· ∈ q.formation.atoms))
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.recordUpdate c us n positions base args) a ε
      (.node .E_RecordUpdate hh [gb, ga]) = true)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    ∃ cd, q.D.cons c = some cd ∧
      Check.checkExprAt q rows Δ C Γ Φ R .other (Check.child path 0) base (Ty.data cd.data us) ε gb = true ∧
      Check.checkTypesAt q rows Δ C Γ Φ R (Check.child path 1) args (hh.tys 0) ε ga = true ∧
      ∀ (fs os : List (Option Observation)) (ι' : SymbolModel) (η' : ObservationEnvModel) (xs : List (Option Term)),
        MathMeaning cons ι ηΓ ((Ty.data cd.data us).subst ts []) (some (.dataValue c fs)) →
        MathMeanings cons ι ηΓ ((hh.tys 0).map (·.subst ts [])) os →
        interpretSlots ι' η' xs = recordUpdateFields n positions os fs →
        MathMeaning cons ι ηΓ (a.subst ts []) ((Term.dataValue c xs).interpret ι' η') := by
  rw [Check.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · rename_i cd hcd
    split at hc
    · rename_i δ hδ
      simp only [Check.allChecks, Bool.and_eq_true, Bool.and_true, decide_eq_true_eq] at hc
      obtain ⟨heqa, ⟨hlen, hn⟩, -, hbase, hty, hvt, -, hwf, -, hpos⟩ := hc
      refine ⟨cd, hcd, hbase, hty, fun fs os ι' η' xs hm hms hxs => ?_⟩
      have hsrc : (Ty.data cd.data us).Support (· ∈ q.formation.atoms) := by simpa [Ty.Support] using hus
      have hl : os.length = (hh.tys 0).length := hms.length_eq.trans (by simp)
      have hpl : positions.length = os.length := by
        rw [hl]; exact (recordUpdatePositionsOkB_iff.mp hpos).2.2.2
      have htys : ∀ b ∈ hh.tys 0, b.Support (· ∈ q.formation.atoms) := Ty.SupportList.iff.mp (hhs.tys 0)
      have hfsup := hsound.fields c cd hcd
      have hw : ∀ f ∈ cd.args, f.WF 0 cd.ntys 0 := by
        intro f hf
        have h1 := List.all_eq_true.mp hwf f hf
        exact CheckFormation.wfTy_sound (Ty.SupportList.iff.mp hfsup f hf) h1
      -- 元の値と書いた欄の値を積んだ環境
      have hms1 : MathMeanings cons ι ηΓ ((Ty.data cd.data us :: hh.tys 0).map (·.subst ts []))
          (some (.dataValue c fs) :: os) := .cons hm hms
      have hη1 := ObservationEnvModel.MathCtxSubst.bindParams hη hms1
      have hlen1 : (some (Observation.dataValue c fs) :: os).length = (hh.tys 0).length + 1 := by simp [hl]
      have hδ' : CheckPatterns.altsTy q.formation q.D.core
          [⟨recordUpdatePattern c n positions, List.range (recordUpdatePattern c n positions).binders⟩]
          ((Ty.data cd.data us).shiftV (some (Observation.dataValue c fs) :: os).length 0) = some δ := by
        rw [hlen1]; exact hδ
      have hδm := Check.recordUpdate_keptMeanings_shift hcons hsound hcd hus hη.1 _ hδ' hm
      have hη2 := ObservationEnvModel.MathCtxSubst.bindParams hη1 hδm
      have hkl : (recordKeptFields n positions fs).length = δ.length := hδm.length_eq.trans (by simp)
      have hΦ1 := liftMany_interpret_bindArgs hΦ (some (.dataValue c fs) :: os)
      rw [hlen1] at hΦ1
      have hΦ2 := liftMany_interpret_bindArgs hΦ1 (recordKeptFields n positions fs)
      rw [hkl] at hΦ2
      have hδs : ∀ b ∈ δ, b.Support (· ∈ q.formation.atoms) :=
        Ty.SupportList.iff.mp (CheckPatterns.altsTy_support hsound
          ((Ty.support_shiftV_iff _ _ _ _).mpr hsrc) hδ)
      have hctx2 := CheckFormation.CtxSupport.bindParams
        (CheckFormation.CtxSupport.bindParams hctx (fun b hb => by
          rcases List.mem_cons.mp hb with rfl | hb
          · exact hsrc
          · exact htys b hb)) hδs
      have hsh : Ty.SupportList (· ∈ q.formation.atoms)
          (shiftTs ((hh.tys 0).length + 1 + δ.length) us) := Check.types_support_shift hus _
      have hfs : ∀ f ∈ cd.args.map
          (CheckFormation.substTy q.formation (shiftTs ((hh.tys 0).length + 1 + δ.length) us) []),
          f.Support (· ∈ q.formation.atoms) := by
        intro f hf
        obtain ⟨f0, hf0, rfl⟩ := List.mem_map.mp hf
        exact CheckFormation.substTy_support (Ty.SupportList.iff.mp hfsup f0 hf0) hsh (by simp)
      have hga : CheckArguments.ElemGuidesSupport q.formation.atoms (hh.args 0) := by
        unfold Check.Hints.args
        cases h0 : hh.arguments[0]? with
        | none => simp [CheckArguments.ElemGuidesSupport]
        | some gs0 => exact hhs.arguments gs0 (List.mem_of_getElem? h0)
      unfold Check.valsTys at hvt
      rw [recordUpdateValues_boundVars, recordUpdatePattern_binders c n positions fs] at hvt
      have hm2 := CheckArguments.valsTys_vars_math_self (cons := cons) (ts := ts) hr hD hctx2 hη2 hΦ2 _ _ _ _
        hfs hga hvt
      rw [← hl, recordUpdateIndices_bindArgs _ _ os fs n positions hpl, ← hxs, List.map_map] at hm2
      have hsh' : Ty.SupportList (· ∈ q.formation.atoms) (shiftTs (os.length + 1 + δ.length) us) :=
        Check.types_support_shift hus _
      have hX : ∀ i, ((ηΓ.bindArgs (some (Observation.dataValue c fs) :: os)).bindArgs
          (recordKeptFields n positions fs)) (shiftIndex (os.length + 1 + δ.length) 0 i) = ηΓ i := by
        intro i
        rw [show os.length + 1 + δ.length =
          (some (Observation.dataValue c fs) :: os).length + (recordKeptFields n positions fs).length by
            simp [hkl]]
        exact ObservationEnvModel.bindArgs_bindArgs_shift_zero _ _ _ i
      have hm3 : MathMeanings cons ι ηΓ (cd.args.map (·.subst (us.map (·.subst ts [])) []))
          (interpretSlots ι' η' xs) := by
        refine MathMeanings.map_imp cd.args hm2 (fun f hf o hmo => ?_)
        have hfS := Ty.SupportList.iff.mp hfsup f hf
        simp only [Function.comp] at hmo
        rw [CheckFormation.substTy_eq hfS hsh' (by simp), subst_shiftTs_eq_shiftV (hw f hf),
          Ty.subst_shiftV_closed hη.1] at hmo
        have hmo' := hmo.unshiftV hX rfl
        rwa [Ty.subst_subst_typeArgs_of_support (hw f hf) (by omega) hfS ts] at hmo'
      have hdat : a = .data cd.data us :=
        ((CheckCompare.rawTyEq_spec hsrc ha).mp heqa).symm
      rw [hdat, Ty.subst_data_map]
      exact MathMeaning.dataValue_interpret ι' η' (by rw [hcons]; exact hcd) rfl (by simp; omega) hw hm3
    · simp at hc
  · simp at hc

theorem ObservationEnvModel.bindArgs_bindArgs_eq_append (η : ObservationEnvModel) (os us : List (Option Observation)) :
    (η.bindArgs os).bindArgs us = η.bindArgs (os ++ us) := by
  funext i
  simp only [ObservationEnvModel.bindArgs, List.length_append, List.reverse_append]
  by_cases h1 : i < us.length
  · have h2 : i < os.length + us.length := by omega
    have h1' : i < us.reverse.length := by simpa using h1
    simp only [h1, h2, ↓reduceIte, List.getElem?_append_left h1']
  · by_cases h3 : i - us.length < os.length
    · have h2 : i < os.length + us.length := by omega
      simp [h1, h2, h3, List.getElem?_append_right (show us.reverse.length ≤ i by simp; omega)]
    · have h2 : ¬ i < os.length + us.length := by omega
      simp only [h1, h2, h3, ↓reduceIte]
      congr 1
      omega

/-- 篩を持つ record の更新（`E_RecordUpdateRefined`）の検査の意味: `E_RecordUpdate` と同じ形で、篩の述語は、更新した値の
変数を並べた構成子の値を自己に開いた述語の証明書から得る。 -/
theorem Check.checkExprAt_recordUpdateRefined_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {c : ConName} {us : List Ty} {n : Nat} {positions : List Nat} {base : Expr}
    {args : Exprs} {a : Ty} {ε : Eff} {hh : Check.Hints} {gb ga : Check.Guide}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : cons = q.D.core.cons)
    (hsound : CheckFormation.Input.Sound q.formation q.D.core)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) (hhs : hh.Support q.formation.atoms)
    (hus : Ty.SupportList (· ∈ q.formation.atoms) us) (ha : a.Support (· ∈ q.formation.atoms))
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.recordUpdate c us n positions base args) a ε
      (.node .E_RecordUpdateRefined hh [gb, ga]) = true)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    ∃ cd, q.D.cons c = some cd ∧
      Check.checkExprAt q rows Δ C Γ Φ R .other (Check.child path 0) base (Ty.data cd.data us) ε gb = true ∧
      Check.checkTypesAt q rows Δ C Γ Φ R (Check.child path 1) args (hh.tys 0) ε ga = true ∧
      ∀ (fs os : List (Option Observation)) (ι' : SymbolModel) (η' : ObservationEnvModel) (xs : List (Option Term)),
        MathMeaning cons ι ηΓ ((Ty.data cd.data us).subst ts []) (some (.dataValue c fs)) →
        MathMeanings cons ι ηΓ ((hh.tys 0).map (·.subst ts [])) os →
        interpretSlots ι' η' xs = recordUpdateFields n positions os fs →
        MathMeaning cons ι ηΓ (a.subst ts []) ((Term.dataValue c xs).interpret ι' η') := by
  rw [Check.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · rename_i _ rd cd hrd hcd
    split at hc
    · rename_i δ hδ
      simp only [Check.allChecks, Bool.and_eq_true, Bool.and_true, decide_eq_true_eq] at hc
      obtain ⟨heqa, ⟨hlen, hn⟩, -, hbase, hty, hvt, -, hwf, -, hpf, hpos⟩ := hc
      refine ⟨cd, hcd, hbase, hty, fun fs os ι' η' xs hm hms hxs => ?_⟩
      have hsrc : (Ty.data cd.data us).Support (· ∈ q.formation.atoms) := by simpa [Ty.Support] using hus
      have hl : os.length = (hh.tys 0).length := hms.length_eq.trans (by simp)
      have hpl : positions.length = os.length := by
        rw [hl]; exact (recordUpdatePositionsOkB_iff.mp hpos).2.2.2
      have htys : ∀ b ∈ hh.tys 0, b.Support (· ∈ q.formation.atoms) := Ty.SupportList.iff.mp (hhs.tys 0)
      have hfsup := hsound.fields c cd hcd
      have hw : ∀ f ∈ cd.args, f.WF 0 cd.ntys 0 := by
        intro f hf
        have h1 := List.all_eq_true.mp hwf f hf
        exact CheckFormation.wfTy_sound (Ty.SupportList.iff.mp hfsup f hf) h1
      -- 元の値と書いた欄の値を積んだ環境
      have hms1 : MathMeanings cons ι ηΓ ((Ty.data cd.data us :: hh.tys 0).map (·.subst ts []))
          (some (.dataValue c fs) :: os) := .cons hm hms
      have hη1 := ObservationEnvModel.MathCtxSubst.bindParams hη hms1
      have hlen1 : (some (Observation.dataValue c fs) :: os).length = (hh.tys 0).length + 1 := by simp [hl]
      have hδ' : CheckPatterns.altsTy q.formation q.D.core
          [⟨recordUpdatePattern c n positions, List.range (recordUpdatePattern c n positions).binders⟩]
          ((Ty.data cd.data us).shiftV (some (Observation.dataValue c fs) :: os).length 0) = some δ := by
        rw [hlen1]; exact hδ
      have hδm := Check.recordUpdate_keptMeanings_shift hcons hsound hcd hus hη.1 _ hδ' hm
      have hη2 := ObservationEnvModel.MathCtxSubst.bindParams hη1 hδm
      have hkl : (recordKeptFields n positions fs).length = δ.length := hδm.length_eq.trans (by simp)
      have hΦ1 := liftMany_interpret_bindArgs hΦ (some (.dataValue c fs) :: os)
      rw [hlen1] at hΦ1
      have hΦ2 := liftMany_interpret_bindArgs hΦ1 (recordKeptFields n positions fs)
      rw [hkl] at hΦ2
      have hδs : ∀ b ∈ δ, b.Support (· ∈ q.formation.atoms) :=
        Ty.SupportList.iff.mp (CheckPatterns.altsTy_support hsound
          ((Ty.support_shiftV_iff _ _ _ _).mpr hsrc) hδ)
      have hctx2 := CheckFormation.CtxSupport.bindParams
        (CheckFormation.CtxSupport.bindParams hctx (fun b hb => by
          rcases List.mem_cons.mp hb with rfl | hb
          · exact hsrc
          · exact htys b hb)) hδs
      have hsh : Ty.SupportList (· ∈ q.formation.atoms)
          (shiftTs ((hh.tys 0).length + 1 + δ.length) us) := Check.types_support_shift hus _
      have hfs : ∀ f ∈ cd.args.map
          (CheckFormation.substTy q.formation (shiftTs ((hh.tys 0).length + 1 + δ.length) us) []),
          f.Support (· ∈ q.formation.atoms) := by
        intro f hf
        obtain ⟨f0, hf0, rfl⟩ := List.mem_map.mp hf
        exact CheckFormation.substTy_support (Ty.SupportList.iff.mp hfsup f0 hf0) hsh (by simp)
      have hga : CheckArguments.ElemGuidesSupport q.formation.atoms (hh.args 0) := by
        unfold Check.Hints.args
        cases h0 : hh.arguments[0]? with
        | none => simp [CheckArguments.ElemGuidesSupport]
        | some gs0 => exact hhs.arguments gs0 (List.mem_of_getElem? h0)
      unfold Check.valsTys at hvt
      rw [recordUpdateValues_boundVars, recordUpdatePattern_binders c n positions fs] at hvt hpf
      have hm2 := CheckArguments.valsTys_vars_math_self (cons := cons) (ts := ts) hr hD hctx2 hη2 hΦ2 _ _ _ _
        hfs hga hvt
      have hslots : interpretSlots ι
          ((ηΓ.bindArgs (some (Observation.dataValue c fs) :: os)).bindArgs (recordKeptFields n positions fs))
          (Val.toTermSlots ((recordUpdateIndices n positions (hh.tys 0).length
            (recordKeptFields n positions fs).length).map Val.var)) = interpretSlots ι' η' xs := by
        rw [interpretSlots_toTermSlots_vars, ← hl, recordUpdateIndices_bindArgs _ _ os fs n positions hpl, ← hxs]
      rw [hr] at hpf
      have hgoal := LogicCertificate.checkAt_math_holds_subst hpf hη2 hΦ2
      rw [Pred.interpret_open, ObservationEnvModel.bindArgs_bindArgs_eq_append,
        show (hh.tys 0).length + 1 + δ.length =
          ((some (Observation.dataValue c fs) :: os) ++ recordKeptFields n positions fs).length by
            simp [hl, hkl]; omega,
        Pred.interpret_liftRef_bindArgs, ← ObservationEnvModel.bindArgs_bindArgs_eq_append] at hgoal
      simp only [Term.interpret] at hgoal
      rw [hslots] at hgoal
      rw [← hl, recordUpdateIndices_bindArgs _ _ os fs n positions hpl, ← hxs, List.map_map] at hm2
      have hsh' : Ty.SupportList (· ∈ q.formation.atoms) (shiftTs (os.length + 1 + δ.length) us) :=
        Check.types_support_shift hus _
      have hX : ∀ i, ((ηΓ.bindArgs (some (Observation.dataValue c fs) :: os)).bindArgs
          (recordKeptFields n positions fs)) (shiftIndex (os.length + 1 + δ.length) 0 i) = ηΓ i := by
        intro i
        rw [show os.length + 1 + δ.length =
          (some (Observation.dataValue c fs) :: os).length + (recordKeptFields n positions fs).length by
            simp [hkl]]
        exact ObservationEnvModel.bindArgs_bindArgs_shift_zero _ _ _ i
      have hm3 : MathMeanings cons ι ηΓ (cd.args.map (·.subst (us.map (·.subst ts [])) []))
          (interpretSlots ι' η' xs) := by
        refine MathMeanings.map_imp cd.args hm2 (fun f hf o hmo => ?_)
        have hfS := Ty.SupportList.iff.mp hfsup f hf
        simp only [Function.comp] at hmo
        rw [CheckFormation.substTy_eq hfS hsh' (by simp), subst_shiftTs_eq_shiftV (hw f hf),
          Ty.subst_shiftV_closed hη.1] at hmo
        have hmo' := hmo.unshiftV hX rfl
        rwa [Ty.subst_subst_typeArgs_of_support (hw f hf) (by omega) hfS ts] at hmo'
      have hrs : (Ty.refined (.data cd.data us) (rd.refinement c)).Support (· ∈ q.formation.atoms) := by
        simpa [Ty.Support] using hus
      have hdat : a = .refined (.data cd.data us) (rd.refinement c) :=
        ((CheckCompare.rawTyEq_spec hrs ha).mp heqa).symm
      have hbasem : MathMeaning cons ι ηΓ ((Ty.data cd.data us).subst ts []) ((Term.dataValue c xs).interpret ι' η') := by
        rw [Ty.subst_data_map]
        exact MathMeaning.dataValue_interpret ι' η' (by rw [hcons]; exact hcd) rfl (by simp; omega) hw hm3
      rw [hdat]
      refine MathMeaning.subst_refined_iff.mpr ⟨hbasem, (Pred.interpret_conjuncts _ _).mp ?_⟩
      simpa only [Term.interpret] using hgoal
    · simp at hc
  · simp at hc

/-- 構成子が一つの data の型の意味を満たす観測は、その構成子の観測である。 -/
theorem MathMeaning.data_singleCon {cons : ConName → Option ConDecl} {ι : SymbolModel} {η : ObservationEnvModel}
    {c : ConName} {cd : ConDecl} {us : List Ty} {o : Option Observation}
    (hsc : ∀ c' cd', cons c' = some cd' → cd'.data = cd.data → c' = c)
    (hm : MathMeaning cons ι η (.data cd.data us) o) : ∃ fs, o = some (.dataValue c fs) := by
  obtain ⟨c', cd', fs, rfl, hc', hd', _⟩ := MathMeaning.data_cases hm
  obtain rfl := hsc c' cd' hc' hd'
  exact ⟨fs, rfl⟩

/-- 構成子の観測の欄の参照: 位置 `k` の欄の観測が sort `so` を持つ型の意味を満たせば、欄の参照はその欄の観測である。 -/
theorem projectPath_dataValue_of_meaning {cons : ConName → Option ConDecl} {ι : SymbolModel} {η : ObservationEnvModel}
    {d : DataName} {c : ConName} {k : Nat} {so : «Sort»} {fs : List (Option Observation)} {F : Ty}
    {ok : Option Observation} (hok : fs[k]? = some ok) (hmk : MathMeaning cons ι η F ok) (hs : F.sort? = some so) :
    projectPath [⟨d, c, k, so⟩] (some (.dataValue c fs)) = ok := by
  obtain ⟨ob, rfl, hob⟩ := hmk.observed hs
  simp [projectPath, Observation.projectField, hok, hob]

/-! ## record の更新の写しの意味 -/

/-- record の更新の写しが読む構成子の表の前提: 写しが構成子一つと読む data（`E.ctorsOf d = [c]`）では、宣言の構成子は
`c` だけで、写しの欄の型の列は宣言の欄の型の列で、欄の型は型変数の適用を頭に持たない。 -/
def ReflectTermEnv.RecordUpdateAgree (cons : ConName → Option ConDecl) (E : ReflectTermEnv) : Prop :=
  ∀ c d m fields, E.conOf c = some (d, m, fields) → E.ctorsOf d = [c] →
    ∃ cd, cons c = some cd ∧ cd.data = d ∧ cd.args = fields ∧ (∀ f ∈ fields, f.NoTopApp) ∧
      ∀ c' cd', cons c' = some cd' → cd'.data = d → c' = c

theorem ReflectTermEnv.RecordUpdateAgree.push {cons : ConName → Option ConDecl} {E : ReflectTermEnv}
    (h : E.RecordUpdateAgree cons) (t : Option Term) (a : Ty) : (E.push t a).RecordUpdateAgree cons :=
  h

/-- 写しの宣言の環境は、プログラムの構成子の表で record の更新の条件を満たす: 変性の妥当性（構成子の欄の型は最上位の
適用を持たない）と、data の型の構成子の一覧が宣言の全ての構成子を含むことから出す。 -/
theorem Program.reflectTermDecls_recordUpdateAgree {p : Program} (hv : p.declarations.core.VarianceValid)
    (hctors : ∀ c cd, p.cons c = some cd → c ∈ p.dataConstructors cd.data) (locals : List (Option Term × Ty)) :
    (p.reflectTermDecls locals).RecordUpdateAgree p.cons := by
  intro c d m fields hcon hone
  simp only [Program.reflectTermDecls] at hcon hone
  obtain ⟨cd, hcd, he⟩ := Option.map_eq_some_iff.mp hcon
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, -, rfl⟩ := he
  refine ⟨cd, hcd, rfl, rfl, varianceValid_cons_noTopApp hv hcd, fun c' cd' hc' hd' => ?_⟩
  have hm := hctors c' cd' hc'
  rw [hd', hone] at hm
  simpa using hm

/-- 定義の写しの環境は、プログラムの構成子の表で record の更新の条件を満たす。 -/
theorem Program.reflectTermEnv_recordUpdateAgree {p : Program} (hv : p.declarations.core.VarianceValid)
    (hctors : ∀ c cd, p.cons c = some cd → c ∈ p.dataConstructors cd.data) (d : Def) :
    (p.reflectTermEnv d).RecordUpdateAgree p.cons :=
  Program.reflectTermDecls_recordUpdateAgree hv hctors (ReflectTermEnv.paramLocals d.params)

theorem mapM_length_of_some {α β : Type} {f : α → Option β} :
    (l : List α) → {ys : List β} → l.mapM f = some ys → ys.length = l.length
  | [], ys, h => by simp at h; subst h; rfl
  | x :: l, ys, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, _, bs, hbs, rfl⟩ := h
    simp [mapM_length_of_some l hbs]

/-- 位置の列の中の位置: 位置 `k` の最初の番号が `j` なら、その位置の欄は値の列の `j` 番目である。位置が無ければ欄は無い。 -/
theorem fieldAt_of_idxOf? {α : Type} {k : Nat} :
    (ps : List Nat) → (vs : List α) → ps.length = vs.length →
      fieldAt k ps vs = (ps.idxOf? k).bind fun j => vs[j]?
  | [], [], _ => by simp [fieldAt]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | p :: ps, v :: vs, h => by
    have ih := fieldAt_of_idxOf? (k := k) ps vs (by simpa using h)
    simp only [fieldAt, List.idxOf?_cons]
    by_cases hk : k = p
    · subst hk; simp
    · have hb : (p == k) = false := by simp; omega
      simp only [hk, ↓reduceIte, hb, Bool.false_eq_true, ih]
      cases ps.idxOf? k <;> simp

/-- record の更新の写しの値の意味: 元の値の項の解釈が、写しの構成子の宣言 `cd` の data の型（型引数 `us` を `ts` で代入）の
意味を満たせば、元の値は構成子 `c` の観測 `fs` で、写しの値は、書いた位置を書いた欄の値の解釈に、書かない位置を `fs` の
欄にした観測の列（`recordUpdateFields`）を欄に持つ構成子の値の項である。写しの値の型は真偽値でない。 -/
theorem ReflectTermEnv.recordUpdate?_meaning {cons : ConName → Option ConDecl} {ι : SymbolModel}
    {η ηΓ : ObservationEnvModel} {ts : List Ty} {E : ReflectTermEnv} {c : ConName} {us : List Ty} {n : Nat}
    {positions : List Nat} {b : ReflectValue} {xs : List ReflectValue} {v : ReflectValue} {cd : ConDecl}
    (hag : E.RecordUpdateAgree cons) (hcd : cons c = some cd)
    (h : E.recordUpdate? c us n positions b xs = some v)
    (hb : MathMeaning cons ι ηΓ ((Ty.data cd.data us).subst ts []) (b.1.bind (Term.interpret ι η))) :
    v.2 ≠ ErasedTy.sort .boolean ∧ ∃ fs, b.1.bind (Term.interpret ι η) = some (.dataValue c fs) ∧
      ∃ slots, v.1 = some (.dataValue c slots) ∧
        interpretSlots ι η slots = recordUpdateFields n positions (xs.map fun x => x.1.bind (Term.interpret ι η)) fs := by
  unfold ReflectTermEnv.recordUpdate? at h
  split at h
  · cases h
  rename_i hguard
  have hg : (positions.length == xs.length && positions.eraseDups.length == positions.length &&
      positions.all fun x => decide (x < n)) = true := by
    cases hX : (positions.length == xs.length && positions.eraseDups.length == positions.length &&
      positions.all fun x => decide (x < n))
    · simp [hX] at hguard
    · rfl
  simp only [Bool.and_eq_true, beq_iff_eq] at hg
  obtain ⟨⟨hpl, _⟩, hlt⟩ := hg
  obtain ⟨bt, bty⟩ := b
  cases bt with
  | none => simp at h
  | some base =>
  simp only at h
  cases hc : E.conOf c with
  | none => simp [hc] at h
  | some dnf =>
  obtain ⟨d, m, fields⟩ := dnf
  simp only [hc, Option.bind_some] at h
  split at h
  · cases h
  rename_i hcond
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hcond
  obtain ⟨⟨hfl, _⟩, hctors⟩ := hcond
  obtain ⟨ys, hys, hcon⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨cd', hcd', hdd, hargs, hna, hsc⟩ := hag c d m fields hc hctors
  rw [hcd] at hcd'
  cases hcd'
  -- 元の値は構成子 `c` の観測
  rw [Ty.subst_data_map] at hb
  obtain ⟨c', cd', fs, hfs, hc', hd', hms⟩ := MathMeaning.data_cases hb
  obtain rfl := hsc c' cd' hc' (by rw [hd', hdd])
  rw [hcd] at hc'
  cases hc'
  refine ⟨ReflectTermEnv.con?_snd_ne_boolean hcon, fs, hfs, ys.map Prod.fst, ReflectTermEnv.con?_fst hcon, ?_⟩
  simp only [Option.bind_some] at hfs
  have hyl : ys.length = n := by
    rw [mapM_length_of_some _ hys]; simp [hfl]
  have hfsl : fs.length = n := by
    rw [← hfl, ← hargs]; exact hms.length_eq.trans (by simp)
  apply List.ext_getElem?
  intro k
  rw [interpretSlots_eq_map_bind, List.getElem?_map, List.getElem?_map]
  unfold recordUpdateFields
  rw [List.getElem?_map]
  by_cases hk : k < n
  · rw [List.getElem?_range hk, Option.map_some]
    have hz : ((List.range n).zip fields)[k]? = some (k, fields[k]'(by omega)) := by
      rw [List.getElem?_eq_getElem (by simp [hfl]; omega)]
      simp
    obtain ⟨y, hy, hfy⟩ := mapM_getElem?_some _ hys k _ hz
    rw [hy, Option.map_some, Option.map_some]
    simp only at hfy
    rw [fieldAt_of_idxOf? positions _ (by simp [hpl])]
    cases hj : positions.idxOf? k with
    | some j =>
      rw [hj] at hfy
      simp only at hfy
      simp only [Option.bind_some, List.getElem?_map, hfy, Option.map_some]
    | none =>
      rw [hj] at hfy
      simp only at hfy
      obtain ⟨a, ha, hv⟩ := Option.bind_eq_some_iff.mp hfy
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hv
      simp only [Option.bind_none]
      have hfa : (cd.args)[k]? = some (fields[k]'(by omega)) := by rw [hargs]; simp
      have hk' : (cd.args.map (Ty.subst ((us.map (·.subst ts [])).map Ty.norm) []))[k]? =
          some ((fields[k]'(by omega)).subst ((us.map (·.subst ts [])).map Ty.norm) []) := by
        simp [hfa]
      obtain ⟨ok, hok, hmk⟩ := MathMeanings.getElem? hms hk'
      rw [hok, Option.join_some]
      have hsl := Benitoite.Release.Refinement.Surface.ErasedTy.reflectSlot_of_inst ha
      unfold reflectFieldValue? at hw
      revert hw
      cases hrs : a.reflectSlot with
      | fixed so =>
        intro hw; cases hw
        simp only [Option.bind_some, Term.interpret, interpretPath_eq_projectPath]
        rw [hfs]
        have hfix : (fields[k]'(by omega)).reflectSlot.instTypes us = .fixed so := by rw [← hsl, hrs]
        have hs := accessor_field_sort0 (ts := ts) (hna _ (List.getElem_mem _)) hfix
        rw [← Ty.subst_norm_images _ (us.map (·.subst ts [])), Ty.normTys_eq_map] at hs
        rw [projectPath_dataValue_of_meaning hok hmk hs]
      | unobserved =>
        intro hw; cases hw
        simp only [Option.bind_some]
        rw [fieldProjTerm_interpret_eval, hfs]
        simp [LogicBuiltin.evalFieldProj, hok]
      | tvar _ => intro hw; cases hw
  · have h1 : (List.range n)[k]? = none := List.getElem?_eq_none (by simp; omega)
    have h2 : ys[k]? = none := List.getElem?_eq_none (by omega)
    simp [h1, h2]

set_option maxHeartbeats 4000000 in
/-- record の更新（`r with { x = e }` の形。`E_RecordUpdate`・`E_RecordUpdateRefined`）: 元の値と書いた欄の式の言明から、
record の更新の式の言明を得る。写しの値は、書いた位置を書いた欄の値の項に、書かない位置を元の値の欄の読みにした構成子の
値の項であり（`ReflectTermEnv.recordUpdate?_meaning`）、その解釈は検査の型の意味を満たす
（`Check.checkExprAt_recordUpdate_math`・`Check.checkExprAt_recordUpdateRefined_math`）。 -/
theorem Expr.MathMeaningAtIn.recordUpdate {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {c : ConName} {us : List Ty} {n : Nat} {positions : List Nat}
    {base : Expr} {args : Exprs} {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx}
    {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : cons = q.D.core.cons)
    (hsound : CheckFormation.Input.Sound q.formation q.D.core)
    (hag : E.RecordUpdateAgree cons)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ)
    (hes : Check.ExprSupport q (.recordUpdate c us n positions base args))
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ihb : Expr.MathMeaningAtIn Obs cons ι ts η Q B base q rows Δ C Γ Φ R .other E path ηΓ)
    (ih : ∀ e ∈ args.reflectList, Expr.MathMeaningAtIn Obs cons ι ts η Q B e q rows Δ C Γ Φ R .other E path ηΓ) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.recordUpdate c us n positions base args) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_recordUpdate B _ _ _ _ _ _)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  have hus : Ty.SupportList (· ∈ q.formation.atoms) us := hes.1
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨ob, hob, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨os, hos, hout⟩ := Option.bind_eq_some_iff.mp ho
  simp only [reflectOuts] at hout
  obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hout
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
  · rw [hgp] at hu
    subst hu
    rw [Check.checkExprAt.eq_def] at hc
    simp at hc
  · rw [hgp] at hn
    subst hn
    obtain ⟨gb, ga, rfl⟩ : ∃ gb ga, gs = [gb, ga] := by
      match gs, hl with
      | [gb, ga], _ => exact ⟨gb, ga, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    have hcov : Expr.reflectCoveredWith q base gb = true ∧ Exprs.reflectCoveredWith q args ga = true := by
      rcases hr' with rfl | rfl <;>
        simpa only [Expr.reflectCoveredWith, Bool.and_eq_true] using hcvr
    have hhs : hh.Support q.formation.atoms := by
      simp only [Check.Guide.Support] at hg
      exact hg.1
    have hgb : gb.Support q.formation.atoms := by
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      exact hg.2.1
    have hga : ga.Support q.formation.atoms := by
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      exact hg.2.2.1
    obtain ⟨cd, hcd, hcb, hty, hmean⟩ : ∃ cd, q.D.cons c = some cd ∧
        Check.checkExprAt q rows Δ C Γ Φ R .other (Check.child path' 0) base (Ty.data cd.data us) ε gb = true ∧
        Check.checkTypesAt q rows Δ C Γ Φ R (Check.child path' 1) args (hh.tys 0) ε ga = true ∧
        ∀ (fs os : List (Option Observation)) (ι' : SymbolModel) (η' : ObservationEnvModel) (xs : List (Option Term)),
          MathMeaning cons ι ηΓ ((Ty.data cd.data us).subst ts []) (some (.dataValue c fs)) →
          MathMeanings cons ι ηΓ ((hh.tys 0).map (·.subst ts [])) os →
          interpretSlots ι' η' xs = recordUpdateFields n positions os fs →
          MathMeaning cons ι ηΓ (a.subst ts []) ((Term.dataValue c xs).interpret ι' η') := by
      rcases hr' with rfl | rfl
      · exact Check.checkExprAt_recordUpdate_math hr hD hcons hsound hctx hhs hus ha hc hη hΦ
      · exact Check.checkExprAt_recordUpdateRefined_math hr hD hcons hsound hctx hhs hus ha hc hη hΦ
    have hcd' : cons c = some cd := by rw [hcons]; exact hcd
    have hdts : (Ty.data cd.data us).Support (· ∈ q.formation.atoms) := by
      simp only [Ty.Support]
      exact hus
    simp only [reflectChild, List.getElem?_cons_zero, Option.getD_some, List.getElem?_cons_succ] at hob hos
    have hmb := ihb (Check.child path' 0) gb (Ty.data cd.data us) ε ob hdts hgb hcb hob
      (hObs.of_sub fun _ hm => List.mem_append_left _ hm) hcov.1
    have hall := Exprs.reflectCasesList?_types_mathMeaning args ih (Check.child path' 1) (hh.tys 0) ε ga os
      (Ty.SupportList.iff.mp (hhs.tys 0)) hga hty hos
      (fun o' ho' => hObs.of_sub fun _ hm => List.mem_append_right _ (List.mem_flatMap.mpr ⟨o', ho', hm⟩))
      hcov.2
    refine reflectCombine_meaning
      (Ms := MathMeaning cons ι ηΓ ((Ty.data cd.data us).subst ts []) ::
        (hh.tys 0).map fun a => MathMeaning cons ι ηΓ (a.subst ts []))
      (.cons hmb (ListForall₂.casesMeaning_map hall)) ?_ ?_ hcs
    · intro xs w hx hb
      rcases xs with _ | ⟨b, xs⟩
      · cases hb
      · exact ReflectTermEnv.recordUpdate?_callsAll (hx b (by simp)) (fun x hx' => hx x (by simp [hx'])) hb
    · intro xs w hx hb
      rcases xs with _ | ⟨b, xs⟩
      · cases hb
      cases hx with
      | cons hb0 hxs =>
      obtain ⟨hnb, fs, hfs, slots, hw, hsl⟩ := ReflectTermEnv.recordUpdate?_meaning hag hcd' hb (by exact hb0)
      have hms := MathMeanings.of_forall₂ hxs
      rw [hfs] at hb0
      refine ⟨?_, fun hbool => absurd (by simpa using hbool) hnb⟩
      rw [hw, Option.bind_some]
      exact hmean fs _ ι η slots hb0 hms hsl

/-- 対応する二つの列の長さは等しい。 -/
theorem ListForall₂.length_eq {α β : Type} {R : α → β → Prop} :
    {xs : List α} → {ys : List β} → ListForall₂ R xs ys → xs.length = ys.length
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons _ h => by simp [ListForall₂.length_eq h]

/-- 束縛した変数の列（`boundVars`）の解釈は、束縛した観測の列である。 -/
theorem boundVars_interpret (ι : SymbolModel) (η : ObservationEnvModel) (os : List (Option Observation)) :
    (boundVars os.length).map (fun v => (v.toTerm?).bind (Term.interpret ι (η.bindArgs os))) = os := by
  refine Eq.trans ?_ (boundVars_bindArgs η os)
  unfold boundVars
  rw [List.map_map]
  apply List.map_congr_left
  intro j _
  simp [Val.toTerm?, Term.interpret]

set_option maxHeartbeats 4000000 in
/-- 右辺が `@reflect` の関数の名前のパイプ（`x |> f` の形。`E_PipeApplyDirect`。辞書の仮引数を持たない関数。範囲と効果の仮引数は持ってよい）:
左辺の式の言明から、パイプの式の言明を得る（`Expr.MathMeaningAtIn.callReflect` のパイプの版）。検査は左辺を一つの仮引数に
束縛した変数で読むので、依存列の検査の値の列を一般にした核（`Check.reflectCallDirect_cases_meaning_vals`）に、値の列
`[.var 0]` と、結果の型を先頭に置いた案内（型の列の先頭を外した案内。依存列の検査と包摂の検査は型の列を読まない）を渡す。 -/
theorem Expr.MathMeaningAtIn.pipeReflect {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {η : ObservationEnvModel} {Q : CallCond} {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred}
    {f : FunName} {ts' : List Ty} {es : List Eff} {xs : List RangeIx} {l : Expr} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {fd : FunDecl} {nv' : Nat}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : ConsFieldsNoTVar cons)
    (hread : ConsFieldsReadable cons) (hpar : ∀ τs os, ι.apply (.param 0) τs os = none)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ)
    (hfd : q.D.funs f = some fd)
    (hT : (signatureTel fd.names fd.params fd.ret fd.eff).Support (· ∈ q.formation.atoms))
    (has : Ty.SupportList (· ∈ q.formation.atoms) ts') (hasw : ∀ a ∈ ts', ((a.subst ts []).eraseRanges).WF 0 0 nv')
    (hesp : ∀ e ∈ es, e.Support (· ∈ q.formation.atoms)) (hxs : CheckArguments.RangeSupport q.formation.atoms xs)
    (hnl : fd.params.length ≤ fd.names.length) {nt : Nat}
    (hw : (Ty.dependentFn (signatureTel fd.names fd.params fd.ret fd.eff)).WF fd.rangeParams.length nt 0) (hn : nt ≤ fd.tparams.length)
    (hrw : (signatureTel fd.names fd.params fd.ret fd.eff).RowsIn (· < fd.neffs))
    (hps : ∀ a ∈ fd.params, a.ReadPredsAt (fun _ _ => True))
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ihl : Expr.MathMeaningAtIn Obs cons ι ts η Q B l q rows Δ C Γ Φ R .other E path ηΓ)
    {sig : ReflectCallSig} (hsig : E.sigOf f = some sig) (hsp : sig.params = fd.params) (hsr : sig.ret = fd.ret)
    {L : LogicDefs} (hwf : LogicDefs.reflectWellFormedOk L = true) {d : LogicDef} (hd : L.lookup f = some d)
    (hap : ι.apply = L.standardModel.apply) (hdp : d.params = fd.params.map Ty.eraseRanges) (hdret : d.ret = fd.ret.eraseRanges)
    (hdr : d.argumentRefinements = ((List.range fd.params.length).zip fd.params).map (fun x : Nat × Ty =>
      Pred.ofConjuncts (x.2.refinementPredicates.map (predBind (argumentRefinementEnv fd.params.length x.1)))))
    (htp : d.tparams = fd.tparams.length)
    (hnaP : ∀ p ∈ fd.params, p.NoTopApp) (hnaR : d.ret.NoTopApp)
    (hptR : ∀ i, d.ret.reflectSlot = .tvar i → i < fd.tparams.length)
    (hC : ∀ p ∈ C, p.kind = .value)
    (hτW : (∀ a ∈ ts', a.NoTapp) → ∀ (args : List ErasedTy) (res : ErasedTy),
      Ty.typeArgSorts (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)) =
        (reflectInstSig (ts'.map Ty.erase) args res).resolvedTypeArgs ι)
    (hf : fd.ret.ReadPredsAt (fun _ _ => True)) (hrr : d.ret.ReadPredsAt (fun _ _ => True))
    {Qr : CallCond} (hQc : ∀ rsig targs, L.CallArgsPre cons ι η f rsig targs → Qr f rsig targs → Q f rsig targs)
    {nr nt₂ : Nat} (hretw : d.ret.WF nr nt₂ fd.params.length)
    (hcov : ∀ (g₀ : Check.Guide) (o₀ : ReflectSlotOut),
      (Expr.pipe l (.funName f ts' es xs)).reflectCases? B E path g₀ = some o₀ →
      o₀.ObligationsAll Obs → ReflectCasesCallsAll ι η Qr o₀.cases)
    (hres : ∀ (s : SymbolSig) (args' : List (Option Term)), Qr f s args' → ∀ ts'' : List Ty,
      Ty.typeArgSorts ts'' = s.resolvedTypeArgs ι →
      L.ResultHoldsAt cons L.standardModel f ts'' (symArgs ι η s.arguments args'))
    (hdecl : ∀ (us : List (Option Observation)) w, MathMeaning cons ι (ηΓ.bindArgs us)
        (d.ret.subst (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)) []) w →
      MathMeaning cons ι (ηΓ.bindArgs us)
        (fd.ret.subst (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)) []) w) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.pipe l (.funName f ts' es xs)) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_pipe B _ _)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  have hcovo := hcov g o ho hObs
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨ol, hol, hout⟩ := Option.bind_eq_some_iff.mp ho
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
    obtain ⟨gl, t, ds, rfl, hhd, hcl, hv, hsub⟩ := Check.checkExprAt_pipeApplyDirect_vals hc
    unfold Check.head at hhd
    have hk := CheckArguments.head_funName_typeArgs hfd hhd
    have hn' : nt ≤ ts'.length := by rw [hk.1]; exact hn
    have hptR' : ∀ i, d.ret.reflectSlot = .tvar i → i < ts'.length := fun i h => by
      rw [hk.1]; exact hptR i h
    obtain ⟨rfl, hel, hdict, rs, hrs, hfit, rfl⟩ := CheckArguments.head_funName_effs hfd hhd
    rw [FunDecl.tel_of_dictParams_nil hdict] at hv
    obtain ⟨g₀, e₀, hTeq, hgM, hgR⟩ := CheckArguments.functionRangeTel_signatureTel_cases q.formation rs fd.names
      fd.params fd.ret fd.eff
    obtain ⟨hT', hw', hrw'⟩ := CheckArguments.functionRangeTel_facts hT (hxs rs hrs) hfit hw hrw
    rw [hTeq] at hv hT' hw' hrw'
    have hlT : (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)).length = d.tparams := by
      simp [htp, hk.1]
    have hτW' := hτW (CheckFormation.argsKinded_noTapp hC _ _ hk.2)
    have hgl : gl.Support q.formation.atoms := by
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      exact hg.2.1
    simp only [reflectChild, List.getElem?_cons_zero, Option.getD_some] at hol
    have hml := ihl (Check.child path' 0) gl (hh.ty 0) ε ol (hhs.ty 0) hgl hcl hol
      (hObs.of_sub (reflectCallOut?_obligations_sub hout ol (by simp))) (by reflect_cov_child)
    have hlt : (hh.ty 0).Support (· ∈ q.formation.atoms) := hhs.ty 0
    -- 結果の型を先頭に置いた案内
    have hty1 : ({ hh with types := hh.types.drop 1 } : Check.Hints).ty 0 = hh.ty 1 := by
      simp [Check.Hints.ty]
    have hhs' : ({ hh with types := hh.types.drop 1 } : Check.Hints).Support q.formation.atoms :=
      { hhs with types := Ty.SupportList.iff.mpr fun x hx => Ty.SupportList.iff.mp hhs.types x (List.mem_of_mem_drop hx) }
    have hv' : Check.valsTel q C Γ [hh.ty 0].length (bindParams Γ [hh.ty 0]) (liftMany [hh.ty 0].length Φ) path'
        [.var 0] (Tel.shiftV [hh.ty 0].length 0
          (CheckFormation.instTel q.formation (signatureTel fd.names (fd.params.map g₀) (g₀ fd.ret) e₀) ts' es))
        (({ hh with types := hh.types.drop 1 } : Check.Hints).ty 0)
        (({ hh with types := hh.types.drop 1 } : Check.Hints).eff 0) { hh with types := hh.types.drop 1 } 0 = true := by
      rw [hty1]
      exact hv
    have hsub' : Check.subtype q (bindParams Γ [hh.ty 0]) (liftMany [hh.ty 0].length Φ)
        { hh with types := hh.types.drop 1 } 0 (({ hh with types := hh.types.drop 1 } : Check.Hints).ty 0)
        (a.shiftV [hh.ty 0].length 0) = true := by
      rw [hty1]
      exact hsub
    simp only [reflectCallOut?, reflectOuts, List.map_cons, List.map_nil] at hout
    split at hout
    · rename_i hsig'
      rw [hsig] at hsig'
      cases hsig'
    · rename_i sig' hsig'
      rw [hsig] at hsig'
      cases hsig'
      obtain ⟨out, hcomb, hout⟩ := Option.bind_eq_some_iff.mp hout
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hout
      refine Check.reflectCallDirect_cases_meaning_vals_rng (tys := [hh.ty 0]) (positions := [0]) hr hD hcons hread hpar
        hhs' ha hv' hsub' hT' has hasw hesp (by rw [List.length_map]; exact hnl) hw' hn' (by rw [hel]; exact hrw')
        hps rfl rfl (hgM hread) hgR (Tel.signatureTel_param_wf hw hnl) hη hΦ
        (Ms := [MathMeaning cons ι ηΓ ((hh.ty 0).subst ts [])]) (.cons hml .nil) (fun xsR hm => ?_)
        (by simp [Val.toTerm?]) hsig hsp hsr hcomb hwf hd hap hdp hdret hdr hlT hnaP hnaR hptR' hτW' hf hrr hQc hretw
        hcovo hres hdecl
      cases hm with
      | cons hx hnil =>
      cases hnil
      rename_i x
      have hos : MathMeanings cons ι ηΓ ([hh.ty 0].map (·.subst ts [])) [x.1.bind (Term.interpret ι η)] :=
        .cons hx .nil
      refine ⟨[x.1.bind (Term.interpret ι η)], hos, ?_, ?_⟩
      · intro v hv0 path0 b g0 hb hg0 harg
        simp only [List.mem_singleton] at hv0
        subst hv0
        have hΦ' : ∀ y ∈ liftMany [hh.ty 0].length Φ,
            y.interpret ι (ηΓ.bindArgs [x.1.bind (Term.interpret ι η)]) = true := by
          have h := liftMany_interpret_bindArgs (ι := ι) hΦ [x.1.bind (Term.interpret ι η)]
          simpa using h
        exact CheckArguments.arg_valueK_math hr hctx (hctx.bindParams (by simpa using hlt)) hη
          (ObservationEnvModel.MathCtxSubst.bindParams hη hos)
          (ObservationEnvModel.bindArgs_shift ηΓ _) hΦ' g0 path0 (.var 0) b (.inl ⟨0, rfl⟩) hb hg0 harg _ rfl
      · intro ordered hord
        refine ⟨rfl, ?_⟩
        simp only [reflectArgsInOrder] at hord
        split at hord
        · rename_i hc1
          simp only [Bool.and_eq_true, beq_iff_eq, List.length_singleton] at hc1
          rw [← hc1.1] at hord
          simp at hord
          subst hord
          simp [Val.toTerm?, Term.interpret, ObservationEnvModel.bindArgs]
        · cases hord
    · rename_i hsig'
      rw [hsig] at hsig'
      cases hsig'

set_option maxHeartbeats 4000000 in
/-- 右辺が `@reflect` の関数の呼出しのパイプ（`x |> f(a, b)` の形。`E_PipeCallDirect`。辞書の仮引数を持たない関数。範囲と
効果の仮引数は持ってよい）: 左辺と各引数の式の言明から、パイプの式の言明を得る。検査は左辺と引数を束縛した変数の列で読むので、依存列の検査の
値の列を一般にした核に、束縛した変数の列を宣言の順に並べた値の列と、結果の型を先頭に置いた案内を渡す。 -/
theorem Expr.MathMeaningAtIn.pipeCallReflect {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {η : ObservationEnvModel} {Q : CallCond} {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred}
    {f : FunName} {ts' : List Ty} {es : List Eff} {xs : List RangeIx} {l : Expr} {labels : List (Option String)}
    {positions : List Nat} {args : Exprs} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {fd : FunDecl} {nv' : Nat}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : ConsFieldsNoTVar cons)
    (hread : ConsFieldsReadable cons) (hpar : ∀ τs os, ι.apply (.param 0) τs os = none)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ)
    (hfd : q.D.funs f = some fd)
    (hT : (signatureTel fd.names fd.params fd.ret fd.eff).Support (· ∈ q.formation.atoms))
    (has : Ty.SupportList (· ∈ q.formation.atoms) ts') (hasw : ∀ a ∈ ts', ((a.subst ts []).eraseRanges).WF 0 0 nv')
    (hesp : ∀ e ∈ es, e.Support (· ∈ q.formation.atoms)) (hxs : CheckArguments.RangeSupport q.formation.atoms xs)
    (hnl : fd.params.length ≤ fd.names.length) {nt : Nat}
    (hw : (Ty.dependentFn (signatureTel fd.names fd.params fd.ret fd.eff)).WF fd.rangeParams.length nt 0) (hn : nt ≤ fd.tparams.length)
    (hrw : (signatureTel fd.names fd.params fd.ret fd.eff).RowsIn (· < fd.neffs))
    (hps : ∀ a ∈ fd.params, a.ReadPredsAt (fun _ _ => True))
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ihl : Expr.MathMeaningAtIn Obs cons ι ts η Q B l q rows Δ C Γ Φ R .other E path ηΓ)
    (ih : ∀ e ∈ args.reflectList, Expr.MathMeaningAtIn Obs cons ι ts η Q B e q rows Δ C Γ Φ R .other E path ηΓ)
    {sig : ReflectCallSig} (hsig : E.sigOf f = some sig) (hsp : sig.params = fd.params) (hsr : sig.ret = fd.ret)
    {L : LogicDefs} (hwf : LogicDefs.reflectWellFormedOk L = true) {d : LogicDef} (hd : L.lookup f = some d)
    (hap : ι.apply = L.standardModel.apply) (hdp : d.params = fd.params.map Ty.eraseRanges) (hdret : d.ret = fd.ret.eraseRanges)
    (hdr : d.argumentRefinements = ((List.range fd.params.length).zip fd.params).map (fun x : Nat × Ty =>
      Pred.ofConjuncts (x.2.refinementPredicates.map (predBind (argumentRefinementEnv fd.params.length x.1)))))
    (htp : d.tparams = fd.tparams.length)
    (hnaP : ∀ p ∈ fd.params, p.NoTopApp) (hnaR : d.ret.NoTopApp)
    (hptR : ∀ i, d.ret.reflectSlot = .tvar i → i < fd.tparams.length)
    (hC : ∀ p ∈ C, p.kind = .value)
    (hτW : (∀ a ∈ ts', a.NoTapp) → ∀ (args : List ErasedTy) (res : ErasedTy),
      Ty.typeArgSorts (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)) =
        (reflectInstSig (ts'.map Ty.erase) args res).resolvedTypeArgs ι)
    (hf : fd.ret.ReadPredsAt (fun _ _ => True)) (hrr : d.ret.ReadPredsAt (fun _ _ => True))
    {Qr : CallCond} (hQc : ∀ rsig targs, L.CallArgsPre cons ι η f rsig targs → Qr f rsig targs → Q f rsig targs)
    {nr nt₂ : Nat} (hretw : d.ret.WF nr nt₂ fd.params.length)
    (hcov : ∀ (g₀ : Check.Guide) (o₀ : ReflectSlotOut),
      (Expr.pipe l (.call (.funName f ts' es xs) labels positions args)).reflectCases? B E path g₀ = some o₀ →
      o₀.ObligationsAll Obs → ReflectCasesCallsAll ι η Qr o₀.cases)
    (hres : ∀ (s : SymbolSig) (args' : List (Option Term)), Qr f s args' → ∀ ts'' : List Ty,
      Ty.typeArgSorts ts'' = s.resolvedTypeArgs ι →
      L.ResultHoldsAt cons L.standardModel f ts'' (symArgs ι η s.arguments args'))
    (hdecl : ∀ (us : List (Option Observation)) w, MathMeaning cons ι (ηΓ.bindArgs us)
        (d.ret.subst (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)) []) w →
      MathMeaning cons ι (ηΓ.bindArgs us)
        (fd.ret.subst (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)) []) w) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.pipe l (.call (.funName f ts' es xs) labels positions args)) q rows Δ C
      Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_pipe B _ _)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  have hcovo := hcov g o ho hObs
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨ol, hol, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨os, hos, hout⟩ := Option.bind_eq_some_iff.mp ho
  have hpl : reflectArgPlans (.funName f ts' es xs) positions args.reflectList =
      args.reflectList.map fun _ => .translate := by
    simp [reflectArgPlans]
  rw [hpl, Exprs.reflectCasesList?_translate_plans args _ (fun pl hpl' => by
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp hpl'
    rfl)] at hos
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
    obtain ⟨gl, ga, t, ds, rfl, hhd, hcl, hty, hv, hsub⟩ := Check.checkExprAt_pipeCallDirect_vals hc
    have hcov2 : Expr.reflectCoveredWith q l gl = true ∧ Exprs.reflectCoveredWith q args ga = true := by
      simp only [Expr.reflectCoveredWith, Bool.and_eq_true] at hcvr
      rwa [Exprs.reflectCoveredSkip_of_false args _ ga (fun b hb => by
        simp only [reflectPatternSkips, List.mem_map] at hb
        obtain ⟨_, -, rfl⟩ := hb
        rfl)] at hcvr
    unfold Check.head at hhd
    have hk := CheckArguments.head_funName_typeArgs hfd hhd
    have hn' : nt ≤ ts'.length := by rw [hk.1]; exact hn
    have hptR' : ∀ i, d.ret.reflectSlot = .tvar i → i < ts'.length := fun i h => by
      rw [hk.1]; exact hptR i h
    obtain ⟨rfl, hel, hdict, rs, hrs, hfit, rfl⟩ := CheckArguments.head_funName_effs hfd hhd
    rw [FunDecl.tel_of_dictParams_nil hdict] at hv
    obtain ⟨g₀, e₀, hTeq, hgM, hgR⟩ := CheckArguments.functionRangeTel_signatureTel_cases q.formation rs fd.names
      fd.params fd.ret fd.eff
    obtain ⟨hT', hw', hrw'⟩ := CheckArguments.functionRangeTel_facts hT (hxs rs hrs) hfit hw hrw
    rw [hTeq] at hv hT' hw' hrw'
    have hlT : (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)).length = d.tparams := by
      simp [htp, hk.1]
    have hτW' := hτW (CheckFormation.argsKinded_noTapp hC _ _ hk.2)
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
    have htys' : ∀ a ∈ hh.ty 0 :: hh.tys 0, a.Support (· ∈ q.formation.atoms) := by
      intro a' ha'
      rcases List.mem_cons.mp ha' with rfl | ha'
      · exact hhs.ty 0
      · exact htys a' ha'
    have hty1 : ({ hh with types := hh.types.drop 1 } : Check.Hints).ty 0 = hh.ty 1 := by
      simp [Check.Hints.ty]
    have hhs' : ({ hh with types := hh.types.drop 1 } : Check.Hints).Support q.formation.atoms :=
      { hhs with types := Ty.SupportList.iff.mpr fun x hx => Ty.SupportList.iff.mp hhs.types x (List.mem_of_mem_drop hx) }
    have hv' : Check.valsTel q C Γ (hh.ty 0 :: hh.tys 0).length (bindParams Γ (hh.ty 0 :: hh.tys 0))
        (liftMany (hh.ty 0 :: hh.tys 0).length Φ) path'
        (recordFields ((hh.tys 0).length + 1) (0 :: positions) (.var (hh.tys 0).length :: boundVars (hh.tys 0).length)
          (.const .unit))
        (Tel.shiftV (hh.ty 0 :: hh.tys 0).length 0
          (CheckFormation.instTel q.formation (signatureTel fd.names (fd.params.map g₀) (g₀ fd.ret) e₀) ts' es))
        (({ hh with types := hh.types.drop 1 } : Check.Hints).ty 0)
        (({ hh with types := hh.types.drop 1 } : Check.Hints).eff 0) { hh with types := hh.types.drop 1 } 0 = true := by
      rw [hty1]
      exact hv
    have hsub' : Check.subtype q (bindParams Γ (hh.ty 0 :: hh.tys 0)) (liftMany (hh.ty 0 :: hh.tys 0).length Φ)
        { hh with types := hh.types.drop 1 } 0 (({ hh with types := hh.types.drop 1 } : Check.Hints).ty 0)
        (a.shiftV (hh.ty 0 :: hh.tys 0).length 0) = true := by
      rw [hty1]
      exact hsub
    have hbv : (.var (hh.tys 0).length :: boundVars (hh.tys 0).length) = boundVars ((hh.tys 0).length + 1) := by
      simp [boundVars, List.range_succ]
    have hvk : ∀ v ∈ recordFields ((hh.tys 0).length + 1) (0 :: positions)
        (.var (hh.tys 0).length :: boundVars (hh.tys 0).length) (.const .unit),
        (∃ j, v = .var j) ∨ v = .const .unit := by
      intro v hv0
      rcases mem_recordFields_values hv0 with hv0 | rfl
      · rw [hbv] at hv0
        obtain ⟨j, -, rfl⟩ := mem_boundVars hv0
        exact .inl ⟨j, rfl⟩
      · exact .inr rfl
    simp only [reflectCallOut?, reflectOuts] at hout
    split at hout
    · rename_i hsig'
      rw [hsig] at hsig'
      cases hsig'
    · rename_i sig' hsig'
      rw [hsig] at hsig'
      cases hsig'
      obtain ⟨out, hcomb, hout⟩ := Option.bind_eq_some_iff.mp hout
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hout
      refine Check.reflectCallDirect_cases_meaning_vals_rng (tys := hh.ty 0 :: hh.tys 0) (positions := 0 :: positions)
        hr hD hcons hread hpar hhs' ha hv' hsub' hT' has hasw hesp (by rw [List.length_map]; exact hnl) hw' hn' (by rw [hel]; exact hrw')
        hps rfl rfl (hgM hread) hgR (Tel.signatureTel_param_wf hw hnl) hη hΦ
        (Ms := MathMeaning cons ι ηΓ ((hh.ty 0).subst ts []) ::
          (hh.tys 0).map fun a => MathMeaning cons ι ηΓ (a.subst ts []))
        (.cons hml (ListForall₂.casesMeaning_map hall)) (fun xsR hm => ?_) ?_ hsig hsp hsr hcomb hwf hd hap hdp hdret
        hdr hlT hnaP hnaR hptR' hτW' hf hrr hQc hretw hcovo hres hdecl
      · have hlen := ListForall₂.length_eq hm
        have hos' : MathMeanings cons ι ηΓ ((hh.ty 0 :: hh.tys 0).map (·.subst ts []))
            (xsR.map fun x => x.1.bind (Term.interpret ι η)) := by
          cases hm with
          | cons hx hxs => exact .cons hx (MathMeanings.of_forall₂ hxs)
        have hol' : (xsR.map fun x => x.1.bind (Term.interpret ι η)).length = (hh.ty 0 :: hh.tys 0).length := by
          simpa using hos'.length_eq
        refine ⟨xsR.map fun x => x.1.bind (Term.interpret ι η), hos', ?_, fun ordered hord => ⟨?_, ?_⟩⟩
        · intro v hv0 path0 b g0 hb hg0 harg
          have hΦ' : ∀ y ∈ liftMany (hh.ty 0 :: hh.tys 0).length Φ,
              y.interpret ι (ηΓ.bindArgs (xsR.map fun x => x.1.bind (Term.interpret ι η))) = true := by
            rw [← hol']
            exact liftMany_interpret_bindArgs hΦ _
          have hsome : (v.toTerm?).isSome = true := by
            rcases hvk v hv0 with ⟨j, rfl⟩ | rfl <;> simp [Val.toTerm?]
          obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hsome
          rw [hu, Option.bind_some]
          exact CheckArguments.arg_valueK_math hr hctx (hctx.bindParams htys') hη
            (ObservationEnvModel.MathCtxSubst.bindParams hη hos')
            (ObservationEnvModel.bindArgs_shift ηΓ _) hΦ' g0 path0 v b ((hvk v hv0).imp id fun h => ⟨_, h⟩) hb hg0 (by rwa [hol'] at harg) u hu
        · have h1 := reflectArgsInOrder_length_eq hord
          have h2 := reflectArgsInOrder_args_length hord
          simp only [recordFields, List.length_map, List.length_range, List.length_cons] at h1 h2 hlen ⊢
          omega
        · have h2 := reflectArgsInOrder_args_length hord
          have hn1 : (hh.tys 0).length + 1 = (xsR.map fun x => x.1.bind (Term.interpret ι η)).length := by
            simp only [List.length_map, List.length_cons] at hol' ⊢
            omega
          rw [recordFields_map_eq, hbv, hn1,
            boundVars_interpret ι ηΓ (xsR.map fun x => x.1.bind (Term.interpret ι η)),
            reflectArgsInOrder_map (fun x : ReflectValue => x.1.bind (Term.interpret ι η))
              ((Val.const Const.unit).toTerm?.bind
                (Term.interpret ι (ηΓ.bindArgs (xsR.map fun x => x.1.bind (Term.interpret ι η))))) hord,
            List.length_map, h2]
      · intro v hv0
        rcases hvk v hv0 with ⟨j, rfl⟩ | rfl <;> simp [Val.toTerm?]
    · rename_i hsig'
      rw [hsig] at hsig'
      cases hsig'

end Benitoite.Release.Refinement.Surface
