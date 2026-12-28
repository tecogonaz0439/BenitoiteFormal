import Benitoite.Release.Refinement.MathReadingExprMeaning

/-!
# 数学の読みの検査の成功から、写しの場合の列の意味へ（ブロックと制御の腕）

`MathReadingExprMeaning` の式の言明 `Surface.Expr.MathMeaningAtIn` に、ブロックの言明 `Surface.Block.MathMeaningAtIn` を
足し、制御の腕を子の言明から導く。

- 条件の事実（`Surface.cond_true_facts`・`Surface.cond_false_facts`）: 条件の写しの場合の列が条件の型の数学の意味を
  満たせば、条件の述語が真（偽）のとき、検査器が真の条件（偽の条件）を前提に検査した事実の導出の目標は局所の環境で
  成り立つ。事実の導出の数学の読みの健全性は `Surface.Check.factsEntailedAt_math_holds`。
- ブロックの案内の層（`Surface.Block.reflectCases?_mathMeaning_of_peeled`）: `B_Sub` は部分型の証明書で意味を移す
  （`Surface.Check.checkBlockAt_sub_math`）。
- 式の腕: 局所の参照（`E_Local`）、式のブロック（`E_Block`）、定数の式（`E_Const`）、条件分岐（`E_If`・`E_ElseIf`・`E_IfOnly`・`E_IfOnlyFacts`）、
  否定（`E_Not`）、末尾の戻る式（`E_ReturnTail`）、短絡の連言（`E_And`）と選言（`E_Or`。どちらも案内の子が二つの形と三つの形）。
- ブロックの腕: 空のブロック（`B_Empty`）、最後の式（`B_Last`）、束縛（`B_Bind`）、値を捨てる文（`B_Discard`）、
  文の列（`B_Seq`・`B_SeqFacts`）、束縛で終わるブロック（`B_LastBind`）、値を捨てて終わるブロック（`B_LastDiscard`）。
  束縛の続きは、型を足した文脈と、値の項を自己に置いた局所の環境と、積んだ局所の列で読む
  （`Surface.ReflectTermEnv.MathLocals.push`）。
- 定数の葉の式（文字・負の数の文字・`()`。`Surface.Expr.MathMeaningAtIn.leaf`）: 写しの値は葉の値の項であり
  （`Surface.Expr.reflectValue?_leaf_term`）、その解釈は検査の型の数学の意味を満たす（`Surface.Check.checkExprAt_leaf_mathValue`）。
- 引数の無い構成子（`E_NullCon`。`Surface.Expr.MathMeaningAtIn.nullCon`）: 写しの値は欄の無い data の値の項で、検査の型は
  その data の型である。意味の構成子の表を入力の宣言の表に取る（`cons = q.D.core.cons`）。
- 真偽値の文字の値（`Surface.Check.checkExprAt_boolLit_mathValue`）: 数学の読みの検査が通れば、真偽値の観測は検査の型の
  数学の意味を満たし、検査の型の sort は真偽値である（`Surface.Check.checkExprAt_boolLit_sort`）。sort は、部分型が
  範囲の型の sort でない sort を上の型へ保つこと（`Ty.LeQ.sort_target`）から出る。連言の三つの形の偽の値と、選言の三つの
  形の値に使う。

腕の子の言明は、事実が成り立つ全ての文脈と、条件が全て真の全ての経路での言明として受け取る（枝・右辺は事実と経路を替えて
検査し写すため）。分岐の腕は、外の経路の条件が全て真であること（`hpa`）を受け、枝の経路の条件が全て真であることを
`reflectPathWith_of_interpret` で子へ渡す。子の写しの義務の条件は、親の写しの義務の列に子の義務が含まれることから下ろす
（`ReflectSlotOut.ObligationsAll.of_sub`）。

言明と腕の結論は、閉じた型引数 `ts` を代入した検査の型の意味である（多相の本体の意味の形）。文脈の型の意味も代入した型で
読む（`ObservationEnvModel.MathCtxSubst`）。基本型は代入で変わらない（`Ty.subst_base`）。
-/

namespace Benitoite.Release.Refinement

section
variable {ι : SymbolModel} {Obs : MetricObligation → Prop}

/-- 一つ持ち上げた述語（`shiftV 1 0`）は、自己を置いた環境で、もとの述語をもとの環境で読む値になる。 -/
theorem Pred.interpret_shiftV_one_withSelf (p : Pred) (η : ObservationEnvModel) (o : Option Observation) :
    (p.shiftV 1 0).interpret ι (η.withSelf o) = p.interpret ι η := by
  unfold Pred.shiftV
  rw [Pred.interpret_rename_model]
  congr 1

/-- 真の条件（`boolCond (.var 0) true`）は、真の観測を自己に置いた環境で真である。 -/
theorem boolCond_true_withSelf (η : ObservationEnvModel) :
    (boolCond (.var 0) true).interpret ι (η.withSelf (some (.boolean true))) = true := by
  simp [boolCond, Pred.interpret, Pred.atomValue, observeAs, Term.interpret, ObservationEnvModel.withSelf,
    Observation.sort, Observation.compare, Comparison.fromEqLt]

/-- 偽の条件（`boolCond (.var 0) false`）は、真の観測でない観測を自己に置いた環境で真である（真偽値でない観測は既定値の
偽に読む）。 -/
theorem boolCond_false_withSelf (η : ObservationEnvModel) {o : Option Observation} (ho : o ≠ some (.boolean true)) :
    (boolCond (.var 0) false).interpret ι (η.withSelf o) = true := by
  cases o with
  | none => simp [boolCond, Pred.interpret, Pred.atomValue, observeAs, Term.interpret, ObservationEnvModel.withSelf,
      Observation.sort, Observation.compare, Comparison.fromEqLt, Observation.default]
  | some v =>
    cases v <;> simp_all [boolCond, Pred.interpret, Pred.atomValue, observeAs, Term.interpret,
      ObservationEnvModel.withSelf, Observation.sort, Observation.compare, Comparison.fromEqLt, Observation.default]

end

/-- 一つずらした型に閉じた型引数を代入した型の、自己を置いた環境での意味は、もとの環境の代入した型の意味である。 -/
theorem MathMeaning.unshift_withSelf_subst {cons : ConName → Option ConDecl} {ι : SymbolModel} {η : ObservationEnvModel}
    {ts : List Ty} (hts : ∀ t ∈ ts, t.WF 0 0 0) {a : Ty} {o o' : Option Observation}
    (h : MathMeaning cons ι (η.withSelf o') ((a.shiftV 1 0).subst ts []) o) : MathMeaning cons ι η (a.subst ts []) o := by
  rw [Ty.subst_shiftV_one_closed hts] at h
  exact MathMeaning.unshift_withSelf _ h

end Benitoite.Release.Refinement

namespace Benitoite.Release.Refinement.Surface

section
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}

/-- 数学の読みの前提で検査した事実の列の導出は、前提が成り立つ環境で、全ての目標を真にする。 -/
theorem Check.factsEntailedAt_math_holds {Γ' Γ : Ctx} {limit : Nat} {X goals : List Pred}
    {cs : List CheckSubtyping.LogicCertificate} (h : Check.factsEntailedAt Γ' limit (Γ.factsWith .math ++ X) goals cs = true)
    {cons : ConName → Option ConDecl} {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hX : ∀ x ∈ X, x.interpret ι ηΓ = true) : ∀ x ∈ goals, x.interpret ι ηΓ = true := by
  intro x hx
  unfold Check.factsEntailedAt at h
  exact (Check.factsEntailed_sound (S := Γ.sortTable) h x hx).sound_scopeAt (cons := fun _ => none)
    LogicDefs.wellFounded_nil ι trivial ηΓ hη.wellSorted (ScopeHoldsAt.empty _ [] ι ηΓ) fun q hq => by
      rcases List.mem_append.mp hq with hq | hq
      · exact hη.facts q hq
      · exact hX q hq

/-- 真の条件の下で検査した事実: 条件の写しの場合の列が条件の型の数学の意味を満たし、条件の述語 `p` が真なら、真の条件を
前提に検査した事実の導出の目標は、局所の環境で成り立つ。 -/
theorem cond_true_facts {cons : ConName → Option ConDecl} {Q : CallCond} {cc : List ReflectSlotCase} {p : Pred}
    {Γ : Ctx} {Φ : List Pred} {t : Ty} {ηΓ : ObservationEnvModel}
    (hc : ReflectCasesMeaning ι η Q (MathMeaning cons ι ηΓ (t.subst ts [])) cc) (hp : reflectCasesPred? cc = some p)
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    {limit : Nat} {fy : List Pred} {cy : List CheckSubtyping.LogicCertificate}
    (hfy : Check.factsEntailedAt (Γ.extend t) limit
      ((Γ.extend t).factsWith .math ++ boolCond (.var 0) true :: Φ.map Pred.lift) (fy.map (Pred.shiftV 1 0)) cy = true)
    (hpt : p.interpret ι η = true) : ∀ x ∈ fy, x.interpret ι ηΓ = true := by
  obtain ⟨c, hcm, hcg, hcv⟩ := (reflectCasesPred?_interpret hp).mp hpt
  have hm := hc.2.2 c hcm hcg
  rw [hcv] at hm
  intro x hx
  have h := Check.factsEntailedAt_math_holds hfy (hη.extend hm) (fun y hy => by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact boolCond_true_withSelf ηΓ
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      rw [Pred.interpret_lift_withSelf]
      exact hΦ z hz) _ (List.mem_map_of_mem hx)
  rwa [Pred.interpret_shiftV_one_withSelf] at h

/-- 偽の条件の下で検査した事実: 条件の写しの場合の列が条件の型の数学の意味を満たし、条件の述語 `p` の否定が真なら、偽の
条件を前提に検査した事実の導出の目標は、局所の環境で成り立つ。 -/
theorem cond_false_facts {cons : ConName → Option ConDecl} {Q : CallCond} {cc : List ReflectSlotCase} {p : Pred}
    {Γ : Ctx} {Φ : List Pred} {t : Ty} {ηΓ : ObservationEnvModel}
    (hc : ReflectCasesMeaning ι η Q (MathMeaning cons ι ηΓ (t.subst ts [])) cc) (hp : reflectCasesPred? cc = some p)
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    {limit : Nat} {fn : List Pred} {cn : List CheckSubtyping.LogicCertificate}
    (hfn : Check.factsEntailedAt (Γ.extend t) limit
      ((Γ.extend t).factsWith .math ++ boolCond (.var 0) false :: Φ.map Pred.lift) (fn.map (Pred.shiftV 1 0)) cn = true)
    (hnt : (reflectNot p).interpret ι η = true) : ∀ x ∈ fn, x.interpret ι ηΓ = true := by
  have hpf : p.interpret ι η = false := by
    rw [reflectNot_interpret] at hnt
    simpa using hnt
  obtain ⟨c, hcm, hcg⟩ := hc.2.1
  have hm := hc.2.2 c hcm hcg
  have hne : c.2.1.bind (Term.interpret ι η) ≠ some (.boolean true) := by
    intro he
    have := (reflectCasesPred?_interpret hp).mpr ⟨c, hcm, hcg, he⟩
    rw [hpf] at this
    cases this
  intro x hx
  have h := Check.factsEntailedAt_math_holds hfn (hη.extend hm) (fun y hy => by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact boolCond_false_withSelf ηΓ hne
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      rw [Pred.interpret_lift_withSelf]
      exact hΦ z hz) _ (List.mem_map_of_mem hx)
  rwa [Pred.interpret_shiftV_one_withSelf] at h

/-- ブロックの写しの場合の列の意味の、一つの入力・文脈・環境・経路についての言明（式の `Expr.MathMeaningAtIn` のブロックの版）。 -/
def Block.MathMeaningAtIn (Obs : MetricObligation → Prop) (cons : ConName → Option ConDecl) (ι : SymbolModel) (ts : List Ty)
    (η : ObservationEnvModel) (Q : CallCond)
    (B : ReflectBodyEnv) (b : Block) (q : Check.Input) (rows : List Bool) (Δ : BuilderCtx) (C : TypeCtx) (Γ : Ctx)
    (Φ : List Pred) (R : Option Ty) (p : Position) (E : ReflectTermEnv) (path : List Pred)
    (ηΓ : ObservationEnvModel) : Prop :=
  ∀ (path' : List Nat) (g : Check.Guide) (a : Ty) (ε : Eff) (o : ReflectSlotOut), a.Support (· ∈ q.formation.atoms) →
    g.Support q.formation.atoms → Check.checkBlockAt q rows Δ C Γ Φ R p path' b a ε g = true →
    b.reflectCases? B E path g = some o → o.ObligationsAll Obs → b.reflectCoveredWith q g = true →
    ReflectCasesMeaning ι η Q (MathMeaning cons ι ηΓ (a.subst ts [])) o.cases

/-- 義務に条件を置かないブロックの言明（`Block.MathMeaningAtIn` の `Obs` が常に真の場合）。 -/
abbrev Block.MathMeaningAt (cons : ConName → Option ConDecl) (ι : SymbolModel) (ts : List Ty) (η : ObservationEnvModel)
    (Q : CallCond) (B : ReflectBodyEnv) (b : Block) (q : Check.Input) (rows : List Bool) (Δ : BuilderCtx) (C : TypeCtx)
    (Γ : Ctx) (Φ : List Pred) (R : Option Ty) (p : Position) (E : ReflectTermEnv) (path : List Pred)
    (ηΓ : ObservationEnvModel) : Prop :=
  Block.MathMeaningAtIn (fun _ => True) cons ι ts η Q B b q rows Δ C Γ Φ R p E path ηΓ

private theorem guideSupport_single_ctl {s : List Atom} {r : Check.Rule} {h : Check.Hints} {g' : Check.Guide}
    (hs : (Check.Guide.node r h [g']).Support s) : h.Support s ∧ g'.Support s := by
  simp only [Check.Guide.Support, Check.GuidesSupport] at hs
  exact ⟨hs.1, hs.2.1⟩

/-- 包摂の層（`B_Sub`）のブロックの数学の読みの検査の成功: 子は案内の型で検査され、意味は検査の型へ移る。 -/
theorem Check.checkBlockAt_sub_math {cons : ConName → Option ConDecl} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat}
    {b : Block} {a : Ty} {ε : Eff} {h : Check.Hints} {g' : Check.Guide} (hr : q.reading = .math)
    (hD : DataTransport cons ι q.D.core) (ha : a.Support (· ∈ q.formation.atoms)) (hh : h.Support q.formation.atoms)
    (hc : Check.checkBlockAt q rows Δ C Γ Φ R p path b a ε (.node .B_Sub h [g']) = true)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    Check.checkBlockAt q rows Δ C Γ Φ R p path b (h.ty 0) (h.eff 0) g' = true ∧
      ∀ o, MathMeaning cons ι ηΓ ((h.ty 0).subst ts []) o → MathMeaning cons ι ηΓ (a.subst ts []) o := by
  rw [Check.checkBlockAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  simp only [Check.allChecks, Bool.and_eq_true] at hc
  refine ⟨hc.1, ?_⟩
  have hs := hc.2.1
  simp only [Check.subtype, hr] at hs
  exact LeCertificate.checkAs_math_transfer_subst hD (hh.ty 0) ha (hh.le 0) hs hη hΦ

/-- ブロックの写しの場合の列の意味は、層を外した案内で成り立てば全ての案内で成り立つ（ブロックの案内の層は `B_Sub` だけが
通る）。 -/
theorem Block.reflectCases?_mathMeaning_of_peeled {cons : ConName → Option ConDecl} {Q : CallCond}
    {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred} {b : Block} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path' : List Nat}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hread : Block.ReflectReadsPeeled B b)
    (hnode : ∀ (g : Check.Guide) (a : Ty) (ε : Eff) (o : ReflectSlotOut), g.reflectPeel = g →
      a.Support (· ∈ q.formation.atoms) → g.Support q.formation.atoms →
      Check.checkBlockAt q rows Δ C Γ Φ R p path' b a ε g = true → b.reflectCases? B E path g = some o →
      o.ObligationsAll Obs → b.reflectCoveredWith q g = true →
      ReflectCasesMeaning ι η Q (MathMeaning cons ι ηΓ (a.subst ts [])) o.cases) :
    (g : Check.Guide) → (a : Ty) → (ε : Eff) → (o : ReflectSlotOut) → a.Support (· ∈ q.formation.atoms) →
    g.Support q.formation.atoms → Check.checkBlockAt q rows Δ C Γ Φ R p path' b a ε g = true →
    b.reflectCases? B E path g = some o → o.ObligationsAll Obs → b.reflectCoveredWith q g = true →
    ReflectCasesMeaning ι η Q (MathMeaning cons ι ηΓ (a.subst ts [])) o.cases
  | g, a, ε, o, ha, hg, hc, ho, hObs, hcvr => by
    rcases Check.Guide.reflectPeel_cases g with he | ⟨r, h, g', hr', hgeq, he⟩
    · exact hnode g a ε o he ha hg hc ho hObs hcvr
    · have ho' : b.reflectCases? B E path g' = some o := by
        rw [hread, he, ← hread] at ho
        exact ho
      rw [hgeq] at hc hg hcvr
      obtain ⟨hh, hg'⟩ := guideSupport_single_ctl hg
      rcases hr' with rfl | rfl | rfl
      · rw [Check.checkBlockAt.eq_def] at hc
        simp at hc
      · rw [Check.checkBlockAt.eq_def] at hc
        simp at hc
      · obtain ⟨hc', htr⟩ := Check.checkBlockAt_sub_math hr hD ha hh hc hη hΦ
        exact (Block.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ hread hnode g' (h.ty 0) (h.eff 0) o
          (hh.ty 0) hg' hc' ho' hObs (by rwa [Block.reflectCoveredWith_sub] at hcvr)).mono htr
termination_by g => sizeOf g
decreasing_by
  all_goals simp_wf
  all_goals subst hgeq
  all_goals (try simp)
  all_goals (try omega)

/-- ブロックの最後の式（`B_Last`）: 式の言明から、ブロックの言明を得る。 -/
theorem Block.MathMeaningAtIn.last {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {e : Expr} {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx}
    {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} (hr : q.reading = .math)
    (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ih : Expr.MathMeaningAtIn Obs cons ι ts η Q B e q rows Δ C Γ Φ R p E path ηΓ) :
    Block.MathMeaningAtIn Obs cons ι ts η Q B (.last e) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Block.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Block.reflectReadsPeeled_last B e) ?_
  intro g a ε o hp ha hg hc ho hObs hcvr
  unfold Block.reflectCases? at ho
  obtain ⟨gs, hgs, hx⟩ := Option.bind_eq_some_iff.mp ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
  · rw [hp] at hu
    subst hu
    rw [Check.checkBlockAt.eq_def] at hc
    simp at hc
  · rw [hp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    match gs, hl with
    | [ge], _ =>
      exact ih (Check.child path' 0) ge a ε o ha (guideSupport_single_ctl hg).2
        (Check.reflectChecker_last (h := hh) (ge := ge) hc) hx hObs (by reflect_cov_child)

/-- 式のブロック（`E_Block`）: ブロックの言明から、式の言明を得る。 -/
theorem Expr.MathMeaningAtIn.block {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {b : Block} {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx}
    {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} (hr : q.reading = .math)
    (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ih : Block.MathMeaningAtIn Obs cons ι ts η Q B b q rows Δ C Γ Φ R p E path ηΓ) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.block b) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_block B b)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hp ha hg hc ho hObs hcvr
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, hx⟩ := Option.bind_eq_some_iff.mp ho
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
    | [gb], _ =>
      exact ih (Check.child path' 0) gb a ε o ha (guideSupport_single_ctl hg).2
        (Check.reflectChecker_blockE (h := hh) (gb := gb) hc) hx hObs (by reflect_cov_child)

/-- 条件分岐（`E_If`）: 条件の式の言明と、事実が成り立つ全ての文脈と、条件が全て真の全ての経路での二つの枝のブロックの言明から、式の言明を得る。
枝の事実は、条件の写しの意味と、検査器が真の条件（偽の条件）の下で検査した事実の導出から得る（`cond_true_facts`・`cond_false_facts`）。 -/
theorem Expr.MathMeaningAtIn.ite {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {c : Expr} {yes no : Block} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hpa : ∀ x ∈ path, x.interpret ι η = true)
    (ihc : Expr.MathMeaningAtIn Obs cons ι ts η Q B c q rows Δ C Γ Φ R .other E path ηΓ)
    (ihy : ∀ (Φ' : List Pred) (path₁ : List Pred), (∀ x ∈ Φ', x.interpret ι ηΓ = true) →
      (∀ x ∈ path₁, x.interpret ι η = true) →
      Block.MathMeaningAtIn Obs cons ι ts η Q B yes q rows Δ C Γ Φ' R p E path₁ ηΓ)
    (ihn : ∀ (Φ' : List Pred) (path₁ : List Pred), (∀ x ∈ Φ', x.interpret ι ηΓ = true) →
      (∀ x ∈ path₁, x.interpret ι η = true) →
      Block.MathMeaningAtIn Obs cons ι ts η Q B no q rows Δ C Γ Φ' R p E path₁ ηΓ) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.ite c yes no) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_ite B c yes no)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hp ha hg hc ho hObs hcvr
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨oc, hoc, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨pc, hpc, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨oy, hoy, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨on, hon, rfl⟩ := Option.map_eq_some_iff.mp ho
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
    | [gc, gy, gn], _ =>
      have hcs := hc
      rw [Check.checkExprAt.eq_def] at hcs
      simp only [Bool.and_eq_true, Check.allChecks] at hcs
      have hfy := hcs.2.2.2.2.1
      have hfn := hcs.2.2.2.2.2.1
      rw [hr] at hfy hfn
      obtain ⟨hcc, hyc, hnc⟩ := Check.reflectChecker_ite (hh := hh) (gc := gc) (gy := gy) (gn := gn) hc
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      obtain ⟨hhs, hgc, hgy, hgn, _⟩ := hg
      have hmc := ihc (Check.child path' 0) gc (hh.ty 0) ε oc (hhs.ty 0) hgc hcc hoc (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
      have hyF := cond_true_facts hmc hpc hη hΦ hfy
      have hnF := cond_false_facts hmc hpc hη hΦ hfn
      exact reflectIte_meaning hmc.1 hpc
        (fun hpt => ihy _ _ (hyF hpt) (reflectPathWith_of_interpret hpa hpt) (Check.child path' 1) gy a ε oy ha
          hgy hyc hoy (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child))
        (fun hnt => ihn _ _ (hnF hnt) (reflectPathWith_of_interpret hpa hnt) (Check.child path' 2) gn a ε on ha
          hgn hnc hon (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child))

/-- 真偽値の観測は、篩の無い真偽値の型の数学の意味を満たす。 -/
theorem MathMeaning.boolean_value {cons : ConName → Option ConDecl} {ηΓ : ObservationEnvModel} (b : Bool) :
    MathMeaning cons ι ηΓ ((Ty.base .boolean).subst ts []) (some (.boolean b)) :=
  MathMeaning.subst_of_base (.mk (.sorted (s := .boolean) (by simp [Ty.norm, Ty.core, Ty.sort?]) (by decide) (by decide) rfl)
    (by simp [Ty.predicates_norm, Ty.refinementPredicates]))

/-- 否定（`E_Not`）: 子の式の言明から、式の言明を得る。検査の型は真偽値であり、否定の値は真偽値の観測である。 -/
theorem Expr.MathMeaningAtIn.not {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {x : Expr} {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx}
    {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} (hr : q.reading = .math)
    (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ih : Expr.MathMeaningAtIn Obs cons ι ts η Q B x q rows Δ C Γ Φ R .other E path ηΓ) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.not x) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_not B x)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hp ha hg hc ho hObs hcvr
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨ox, hox, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨px, hpx, rfl⟩ := Option.map_eq_some_iff.mp ho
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
      obtain ⟨hba, hcx⟩ := Check.reflectChecker_not (p := p) (hh := hh) (ge := ge) hc
      have hs := guideSupport_single_ctl hg
      have hba := (CheckCompare.rawTyEq_spec (by simp [Ty.Support]) ha).mp hba
      subst hba
      have hm := ih (Check.child path' 0) ge (hh.ty 0) ε ox (hs.1.ty 0) hs.2 hcx hox (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
      exact reflectNotCases_meaning hm hpx (MathMeaning.boolean_value _)

/-- 戻る式（`E_ReturnTail`）: 末尾の位置で、子の式の言明（戻りの型 `R` の下）から、式の言明を得る。検査の型は戻りの型である。
末尾でない位置の戻る式は、写しの許す形（`Expr.reflectOk`）の外である。 -/
theorem Expr.MathMeaningAtIn.returnE {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {t : Ty} {x : Expr} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} (hr : q.reading = .math)
    (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hR : ∀ r, R = some r → r.Support (· ∈ q.formation.atoms))
    (ih : Expr.MathMeaningAtIn Obs cons ι ts η Q B x q rows Δ C Γ Φ R .tail E path ηΓ) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.returnE t x) q rows Δ C Γ Φ R .tail E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_returnE B t x)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hp ha hg hc ho hObs hcvr
  obtain ⟨gs, hgs, hx⟩ := Expr.reflectCases?_returnE ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
  · rw [hp] at hu
    subst hu
    rw [Check.checkExprAt.eq_def] at hc
    simp at hc
  · rw [hp] at hn
    subst hn
    match gs, hl with
    | [ge], _ =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      obtain ⟨r', rfl, hra, hcx⟩ := Check.reflectChecker_return hr' hc
      have hra := (CheckCompare.rawTyEq_spec (hR r' rfl) ha).mp hra
      subst hra
      exact ih (Check.child path' 0) ge r' ε o ha (guideSupport_single_ctl hg).2 hcx hx hObs
        (by rcases hr' with rfl | rfl <;> reflect_cov_child)

/-- 真偽値の文字の式の数学の読みの検査が通れば、真偽値の観測は検査の型の数学の意味を満たす。層を外した案内では検査の型は
真偽値の型であり、篩の導入の層（`E_Refine`）は、自己を文字の項に開いた篩の証明を数学の読みの事実から得る。 -/
theorem Check.checkExprAt_boolLit_mathValue {cons : ConName → Option ConDecl} {b : Bool} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    {path' : List Nat} (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    (g : Check.Guide) → (a : Ty) → (ε : Eff) → a.Support (· ∈ q.formation.atoms) →
    g.Support q.formation.atoms →
    Check.checkExprAt q rows Δ C Γ Φ R p path' (.literal (.boolean b)) a ε g = true →
    MathMeaning cons ι ηΓ (a.subst ts []) (some (.boolean b))
  | g, a, ε, ha, hg, hc => by
    rcases Check.Guide.reflectPeel_cases g with he | ⟨r, h, g', hr', hgeq, he⟩
    · rw [Check.reflectChecker_boolLit ha he hc]
      exact MathMeaning.boolean_value b
    · rw [hgeq] at hc hg
      obtain ⟨hh, hg'⟩ := guideSupport_single_ctl hg
      rcases hr' with rfl | rfl | rfl
      · rw [Check.checkExprAt.eq_def] at hc
        simp only [Bool.and_eq_true, Check.allChecks] at hc
        obtain ⟨_, hc⟩ := hc
        split at hc
        · rename_i v hv
          split at hc
          · rename_i t s ht hs
            simp only [Bool.and_eq_true] at hc
            have hv' : v = .const (.boolean b) := by simpa [Expr.valueOf?, Literal.toConst] using hv.symm
            subst hv'
            have ht' : t = .boolean b := by simpa [Val.toTerm?] using ht.symm
            subst ht'
            have heq := (CheckCompare.rawTyEq_spec
              (show (Ty.refined (h.ty 0) (h.pred 0)).Support (· ∈ q.formation.atoms) from hh.ty 0) ha).mp hc.1
            subst heq
            have ih := Check.checkExprAt_boolLit_mathValue hr hD hη hΦ g' (h.ty 0) ε (hh.ty 0) hg' hc.2.1
            have hpf := hc.2.2.2.1
            rw [hr] at hpf
            have hgoal := LogicCertificate.checkAt_math_holds_subst hpf hη hΦ
            rw [Pred.interpret_open] at hgoal
            simp only [Term.interpret] at hgoal
            exact MathMeaning.subst_refined_iff.mpr ⟨ih, (Pred.interpret_conjuncts _ _).mp hgoal⟩
          · simp at hc
        · simp at hc
      · obtain ⟨hc', htr⟩ := Check.checkExprAt_sub_math hr hD ha hh hc hη hΦ
        exact htr _ (Check.checkExprAt_boolLit_mathValue hr hD hη hΦ g' (h.ty 0) (h.eff 0) (hh.ty 0) hg' hc')
      · rw [Check.checkExprAt.eq_def] at hc
        simp at hc
termination_by g => sizeOf g
decreasing_by
  all_goals simp_wf
  all_goals subst hgeq
  all_goals (try simp)
  all_goals (try omega)

/-- 述語の真偽の値の場合の列（`reflectPredCases .truth P`）の意味: 読む位置の呼出しの条件を満たし、述語の真偽の値が `M` を
満たせば、場合の列は意味を満たす。 -/
theorem reflectPredCases_truth_meaning {Q : CallCond} {M : Option Observation → Prop} {P : Pred}
    (hc : ReflectCasesCallsAll ι η Q (reflectPredCases .truth P)) (hM : M (some (.boolean (P.interpret ι η)))) :
    ReflectCasesMeaning ι η Q M (reflectPredCases .truth P) := by
  have h := reflectPredCases_meaning (ι := ι) (η := η) (M := M) (g := .truth) (P := P) (fun _ => hM)
  exact ⟨hc, h.1 (by simp [Pred.interpret, Pred.atomValue]), h.2⟩

/-- 短絡の連言（`E_And`）: 左の式の言明と、事実が成り立つ全ての文脈と、条件が全て真の全ての経路での右の式の言明から、式の言明を得る。案内の子が
二つの形では検査の型は真偽値である。三つの形では、右の式と偽の文字が検査の型で検査され、連言の値が偽の場合は偽の文字の
検査（`Check.checkExprAt_boolLit_mathValue`）から、真の場合は右の場合の列の真の場合から意味を得る。 -/
theorem Expr.MathMeaningAtIn.and {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {l r : Expr} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hpa : ∀ x ∈ path, x.interpret ι η = true)
    (ihl : Expr.MathMeaningAtIn Obs cons ι ts η Q B l q rows Δ C Γ Φ R .other E path ηΓ)
    (ihr : ∀ (Φ' : List Pred) (path₁ : List Pred), (∀ x ∈ Φ', x.interpret ι ηΓ = true) →
      (∀ x ∈ path₁, x.interpret ι η = true) →
      Expr.MathMeaningAtIn Obs cons ι ts η Q B r q rows Δ C Γ Φ' R p E path₁ ηΓ) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.and l r) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_and B l r)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hp ha hg hc ho hObs hcvr
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨ol, hol, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨pl, hpl, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨orr, hor, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨pr, hpr, rfl⟩ := Option.map_eq_some_iff.mp ho
  have hgs' : ∃ n, g.reflectChildren [.E_And] n = some gs := by
    cases h2 : g.reflectChildren [.E_And] 2 with
    | none => rw [h2] at hgs; exact ⟨3, by simpa using hgs⟩
    | some gs2 =>
      rw [h2] at hgs
      simp only [Option.orElse_some, Option.some.injEq] at hgs
      subst hgs
      exact ⟨2, h2⟩
  obtain ⟨n, hgs⟩ := hgs'
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨rl, hh, hr', hn, hl⟩
  · rw [hp] at hu
    subst hu
    rw [Check.checkExprAt.eq_def] at hc
    simp at hc
  · rw [hp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    match gs, hl with
    | [gl, gr], _ =>
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      obtain ⟨hhs, hgl, hgr, _⟩ := hg
      have hcs := hc
      rw [Check.checkExprAt.eq_def] at hcs
      simp only [Bool.and_eq_true, Check.allChecks] at hcs
      obtain ⟨_, hba, hcl, _, _, hfy, hcr, _⟩ := hcs
      rw [hr] at hfy
      have hba := (CheckCompare.rawTyEq_spec (by simp [Ty.Support]) ha).mp hba
      subst hba
      have hml := ihl (Check.child path' 0) gl (hh.ty 0) ε ol (hhs.ty 0) hgl hcl hol
        (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
      have hmr := fun hpt => ihr _ _ (cond_true_facts hml hpl hη hΦ hfy hpt)
        (reflectPathWith_of_interpret hpa hpt) (Check.child path' 1) gr
        (.base .boolean) ε orr (by simp [Ty.Support]) hgr hcr hor (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
      exact reflectPredCases_truth_meaning (reflectAndCases_callsAll hml.1 hpl (fun h => (hmr h).1) hpr)
        (MathMeaning.boolean_value _)
    | [gl, gr, gf], _ =>
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      obtain ⟨hhs, hgl, hgr, hgf, _⟩ := hg
      have hcs := hc
      rw [Check.checkExprAt.eq_def] at hcs
      simp only [Bool.and_eq_true, Check.allChecks] at hcs
      obtain ⟨_, hcl, _, _, hfy, hcr, hcf, _⟩ := hcs
      rw [hr] at hfy
      have hml := ihl (Check.child path' 0) gl (hh.ty 0) ε ol (hhs.ty 0) hgl hcl hol
        (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
      have hmr := fun hpt => ihr _ _ (cond_true_facts hml hpl hη hΦ hfy hpt)
        (reflectPathWith_of_interpret hpa hpt) (Check.child path' 1) gr
        a ε orr ha hgr hcr hor (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
      have hfalse := Check.checkExprAt_boolLit_mathValue hr hD hη hΦ gf a ε ha hgf hcf
      refine reflectPredCases_truth_meaning (reflectAndCases_callsAll hml.1 hpl (fun h => (hmr h).1) hpr) ?_
      simp only [Pred.interpret]
      cases hpt : pl.interpret ι η
      · simpa using hfalse
      · cases hpr' : pr.interpret ι η
        · simpa using hfalse
        · obtain ⟨c, hcm, hcg, hcv⟩ := (reflectCasesPred?_interpret hpr).mp hpr'
          have hm := (hmr hpt).2.2 c hcm hcg
          rw [hcv] at hm
          simpa using hm

end

end Benitoite.Release.Refinement.Surface

namespace Benitoite.Release.Refinement.Surface

section
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}

/-- 局所の列に値を積む: 型を足した文脈と、値の項を自己に置いた局所の環境の間で、局所の列の対応は保たれる。 -/
theorem ReflectTermEnv.MathLocals.push {Γ : Ctx} {E : ReflectTermEnv} {ηΓ : ObservationEnvModel}
    (hL : E.MathLocals ι η ηΓ Γ) (te : Option Term) (t : Ty) :
    (E.push te t).MathLocals ι η (ηΓ.withSelf (te.bind (Term.interpret ι η))) (Γ.extend t) := by
  intro i a ha
  cases i with
  | zero =>
    simp only [Ctx.extend, List.getElem?_cons_zero, Option.some.injEq] at ha
    subst ha
    exact ⟨(te, t), rfl, (Ty.reflectSlot_shiftV t 1 0).symm, rfl⟩
  | succ i =>
    simp only [Ctx.extend, List.getElem?_cons_succ, List.getElem?_map] at ha
    cases hg : Γ[i]? with
    | none => simp [hg] at ha
    | some x =>
      cases x with
      | none => simp [hg] at ha
      | some a' =>
        simp only [hg, Option.map_some, Option.some.injEq] at ha
        subst ha
        obtain ⟨y, hy, hs, hv⟩ := hL i a' hg
        exact ⟨y, by simpa [ReflectTermEnv.push] using hy, by rw [Ty.reflectSlot_shiftV]; exact hs, hv⟩

private theorem guideSupport_single_ctl' {s : List Atom} {r : Check.Rule} {h : Check.Hints} {g' : Check.Guide}
    (hs : (Check.Guide.node r h [g']).Support s) : g'.Support s := by
  simp only [Check.Guide.Support, Check.GuidesSupport] at hs
  exact hs.2.1

private theorem guideSupport_hints_ctl {s : List Atom} {r : Check.Rule} {h : Check.Hints} {g' : Check.Guide}
    (hs : (Check.Guide.node r h [g']).Support s) : h.Support s := by
  simp only [Check.Guide.Support, Check.GuidesSupport] at hs
  exact hs.1

private theorem guideSupport_pair_bind {s : List Atom} {r : Check.Rule} {h : Check.Hints} {g1 g2 : Check.Guide}
    (hs : (Check.Guide.node r h [g1, g2]).Support s) : h.Support s ∧ g1.Support s ∧ g2.Support s := by
  simp only [Check.Guide.Support, Check.GuidesSupport] at hs
  exact ⟨hs.1, hs.2.1, hs.2.2.1⟩

/-- 束縛（`B_Bind`）: 束縛する式の言明と、束縛する値の場合ごとの続きの言明から、ブロックの言明を得る。続きは、型を足した
文脈・値の項を自己に置いた局所の環境・積んだ局所の列・場合の guard を足した経路で読む。続きの意味は、自己を置いた環境の
持ち上げた型の意味であり、`MathMeaning.unshift_withSelf` でもとの環境の型の意味へ戻す。 -/
theorem Block.MathMeaningAtIn.bind {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {k : BindKind} {t : Ty} {e : Expr} {rest : Block} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hL : E.MathLocals ι η ηΓ Γ) (hQ : E.LocalsCallsAll ι η Q path) (hp : ∀ x ∈ path, x.interpret ι η = true)
    (ht : t.Support (· ∈ q.formation.atoms))
    (ihe : Expr.MathMeaningAtIn Obs cons ι ts η Q B e q rows Δ C Γ Φ R .other E path ηΓ)
    (ihr : ∀ (te : Option Term) (path₁ : List Pred),
      ObservationEnvModel.MathCtxSubst cons ι ts (ηΓ.withSelf (te.bind (Term.interpret ι η))) (Γ.extend t) →
      (∀ x ∈ Φ.map Pred.lift, x.interpret ι (ηΓ.withSelf (te.bind (Term.interpret ι η))) = true) →
      (E.push te t).MathLocals ι η (ηΓ.withSelf (te.bind (Term.interpret ι η))) (Γ.extend t) →
      (E.push te t).LocalsCallsAll ι η Q path₁ → (∀ x ∈ path₁, x.interpret ι η = true) →
      Block.MathMeaningAtIn Obs cons ι ts η Q B rest q rows (localExtend 1 Δ) C (Γ.extend t) (Φ.map Pred.lift)
        (R.map (Ty.shiftV 1 0)) p (E.push te t) path₁ (ηΓ.withSelf (te.bind (Term.interpret ι η)))) :
    Block.MathMeaningAtIn Obs cons ι ts η Q B (.bind k t e rest) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Block.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Block.reflectReadsPeeled_bind B k t e rest) ?_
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
      obtain ⟨hce, hcr⟩ := Check.reflectChecker_bind (n := k) (hh := hh) (ge := ge) (gr := gr) hc
      obtain ⟨_, hge, hgr⟩ := guideSupport_pair_bind hg
      have hme := ihe (Check.child path' 0) ge t ε oe ht hge hce hoe (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
      refine reflectGuardedMapM_meaning
        (F := fun c => rest.reflectCases? B (E.push c.2.1 t) (reflectPathWith path c.1) gr) hrs hme.2.1 ?_
      intro c hcm
      refine ⟨(hme.1 c hcm).1, fun o' ho' hcg => ?_⟩
      have hmv := hme.2.2 c hcm hcg
      have hm := ihr c.2.1 (reflectPathWith path c.1) (hη.extend hmv)
        (fun x hx => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
          rw [Pred.interpret_lift_withSelf]
          exact hΦ y hy)
        (hL.push c.2.1 t) (hQ.push (fun hg t' ht' => (hme.1 c hcm).2 hg t' ht'))
        (reflectPathWith_of_interpret hp hcg) (Check.child path' 1) gr (a.shiftV 1 0) (ε.shiftV 1 0) o'
        ((Ty.support_shiftV_iff _ _ _ _).mpr ha) hgr hcr ho'
        (hObs.of_sub fun _ hm => List.mem_append_right _ (reflectGuardedMapM_obligations_of_mem hrs hcm ho' hm)) (by reflect_cov_child)
      exact hm.mono fun v hv => MathMeaning.unshift_withSelf_subst hη.1 hv

/-- 値を捨てる文（`B_Discard`）: 捨てる式が写せ、続きの言明があれば、ブロックの言明を得る（場合の列は続きの列）。 -/
theorem Block.MathMeaningAtIn.discard {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {e : Expr} {rest : Block} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ihr : Block.MathMeaningAtIn Obs cons ι ts η Q B rest q rows Δ C Γ Φ R p E path ηΓ) :
    Block.MathMeaningAtIn Obs cons ι ts η Q B (.discard e rest) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Block.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Block.reflectReadsPeeled_discard B e rest) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  unfold Block.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨oe, hoe, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨orr, hor, rfl⟩ := Option.map_eq_some_iff.mp ho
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
      obtain ⟨_, hcr⟩ := Check.reflectChecker_discard (e := e) (hh := hh) (ge := ge) (gr := gr) hc
      obtain ⟨_, _, hgr⟩ := guideSupport_pair_bind hg
      exact ihr (Check.child path' 1) gr a ε orr ha hgr hcr hor (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)

/-- unit の観測は、篩の無い unit の型の数学の意味を満たす。 -/
theorem MathMeaning.unit_value {cons : ConName → Option ConDecl} {ηΓ : ObservationEnvModel} :
    MathMeaning cons ι ηΓ ((Ty.base .unit).subst ts []) (some .unitValue) :=
  MathMeaning.subst_of_base (.mk (.sorted (s := .unit) (by simp [Ty.norm, Ty.core, Ty.sort?]) (by decide) (by decide) rfl)
    (by simp [Ty.predicates_norm, Ty.refinementPredicates]))

/-- 場合の値を unit に替えた列の意味: もとの列が読む位置の呼出しの条件を満たし guard が真の場合があれば、値を unit に
替えた列は unit の型の数学の意味を満たす（束縛・捨てる文で終わるブロック）。 -/
theorem reflectUnitCases_meaning {cons : ConName → Option ConDecl} {Q : CallCond} {M : Option Observation → Prop}
    {cs : List ReflectSlotCase} {ηΓ : ObservationEnvModel} (h : ReflectCasesMeaning ι η Q M cs) :
    ReflectCasesMeaning ι η Q (MathMeaning cons ι ηΓ ((Ty.base .unit).subst ts []))
      (cs.map fun ((g, _, _) : ReflectSlotCase) => ((g, some .unitValue, .sort .unit) : ReflectSlotCase)) := by
  refine ⟨fun c hc => ?_, ?_, fun c hc hg => ?_⟩
  · obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
    refine ⟨(h.1 c0 hc0).1, fun _ t ht => ?_⟩
    simp only [Option.some.injEq] at ht
    subst ht
    simp [Term.CallsAll]
  · obtain ⟨c0, hc0, hg⟩ := h.2.1
    exact ⟨_, List.mem_map_of_mem hc0, hg⟩
  · obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
    simpa [Term.interpret] using (MathMeaning.unit_value (cons := cons) (ι := ι) (ts := ts) (ηΓ := ηΓ))

/-- 空のブロック（`B_Empty`）: 検査の型は unit であり、場合の列は unit の値の一つの場合である。 -/
theorem Block.MathMeaningAtIn.empty {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    Block.MathMeaningAtIn Obs cons ι ts η Q B .empty q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Block.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Block.reflectReadsPeeled_empty B) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  unfold Block.reflectCases? at ho
  obtain ⟨gs, hgs, rfl⟩ := Option.map_eq_some_iff.mp ho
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
    | [], _ =>
      have hua := (CheckCompare.rawTyEq_spec (by simp [Ty.Support]) ha).mp
        (Check.reflectChecker_empty (Δ := Δ) (C := C) (Γ := Γ) (Φ := Φ) (R := R) (p := p) (path := path') (hh := hh) hc)
      subst hua
      refine ⟨fun c hc => ?_, ⟨_, List.mem_singleton_self _, rfl⟩, fun c hc _ => ?_⟩
      · simp only [List.mem_singleton] at hc
        subst hc
        exact ⟨trivial, fun _ t ht => by simp only [Option.some.injEq] at ht; subst ht; simp [Term.CallsAll]⟩
      · simp only [List.mem_singleton] at hc
        subst hc
        simpa [Term.interpret] using (MathMeaning.unit_value (cons := cons) (ι := ι) (ts := ts) (ηΓ := ηΓ))

/-- 束縛で終わるブロック（`B_LastBind`）: 束縛する式の言明から、ブロックの言明を得る（検査の型は unit）。 -/
theorem Block.MathMeaningAtIn.lastBind {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {k : BindKind} {t : Ty} {e : Expr} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ht : t.Support (· ∈ q.formation.atoms))
    (ihe : Expr.MathMeaningAtIn Obs cons ι ts η Q B e q rows Δ C Γ Φ R .other E path ηΓ) :
    Block.MathMeaningAtIn Obs cons ι ts η Q B (.lastBind k t e) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Block.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Block.reflectReadsPeeled_lastBind B k t e) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  unfold Block.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨oe, hoe, rfl⟩ := Option.map_eq_some_iff.mp ho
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
      obtain ⟨hua, hce⟩ := Check.reflectChecker_lastBind (Δ := Δ) (C := C) (Γ := Γ) (Φ := Φ) (R := R) (n := k) (p := p) (hh := hh) (ge := ge) hc
      have hua := (CheckCompare.rawTyEq_spec (by simp [Ty.Support]) ha).mp hua
      subst hua
      exact reflectUnitCases_meaning (ihe (Check.child path' 0) ge t ε oe ht (guideSupport_single_ctl' hg) hce hoe
        (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child))

/-- 値を捨てて終わるブロック（`B_LastDiscard`）: 捨てる式の言明から、ブロックの言明を得る（検査の型は unit）。 -/
theorem Block.MathMeaningAtIn.lastDiscard {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {e : Expr} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ihe : Expr.MathMeaningAtIn Obs cons ι ts η Q B e q rows Δ C Γ Φ R .other E path ηΓ) :
    Block.MathMeaningAtIn Obs cons ι ts η Q B (.lastDiscard e) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Block.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Block.reflectReadsPeeled_lastDiscard B e) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  unfold Block.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨oe, hoe, rfl⟩ := Option.map_eq_some_iff.mp ho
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
      obtain ⟨hua, hce⟩ := Check.reflectChecker_lastDiscard (Δ := Δ) (C := C) (Γ := Γ) (Φ := Φ) (R := R) (e := e) (p := p) (hh := hh) (ge := ge) hc
      have hua := (CheckCompare.rawTyEq_spec (by simp [Ty.Support]) ha).mp hua
      subst hua
      have hs := guideSupport_single_ctl' hg
      exact reflectUnitCases_meaning (ihe (Check.child path' 0) ge (hh.ty 0) ε oe ((guideSupport_hints_ctl hg).ty 0) hs hce hoe
        (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child))

/-- 定数の式（`E_Const`）: 局所を全て隠した文脈と事実の無い前提で検査した本体の言明から、式の言明を得る。検査の型は注釈の
型であり、写しの場合の列は本体の列である。 -/
theorem Expr.MathMeaningAtIn.constE {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {t : Ty} {body : Expr} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ht : t.Support (· ∈ q.formation.atoms))
    (ihb : ∀ path₀ : List Nat, Expr.MathMeaningAtIn Obs cons ι ts η Q B body (q.forConstant path₀) rows [] C
      (Γ.map fun _ => none) [] R .other E path ηΓ) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.constE t body) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_constE B t body)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨ob, hob, ho⟩ := Option.bind_eq_some_iff.mp ho
  split at ho
  · cases ho
    rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
    · rw [hgp] at hu
      subst hu
      rw [Check.checkExprAt.eq_def] at hc
      simp at hc
    · rw [hgp] at hn
      subst hn
      simp only [List.mem_singleton] at hr'
      subst hr'
      match gs, hl with
      | [gb], _ =>
        obtain ⟨hta, hcb⟩ := Check.reflectChecker_const (Δ := Δ) (Φ := Φ) (p := p) (hh := hh) (gb := gb) hc
        have hta := (CheckCompare.rawTyEq_spec ht ha).mp hta
        subst hta
        exact ihb path' (Check.child path' 0) gb t Eff.empty o ht (guideSupport_single_ctl' hg) hcb hob hObs
          (by rw [Expr.reflectCoveredWith_forConstant]; reflect_cov_child)
  · cases ho

/-- 局所の参照（`E_Local`）: 局所の列の対応と経路の条件の下で、式の言明が成り立つ（`Expr.reflectCases?_local_mathMeaning`
の言明の形）。 -/
theorem Expr.MathMeaningAtIn.local {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {i : Nat} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hL : E.MathLocals ι η ηΓ Γ) (hQ : E.LocalsCallsAll ι η Q path) (hp : ∀ x ∈ path, x.interpret ι η = true) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.local i) q rows Δ C Γ Φ R p E path ηΓ :=
  fun _ _ _ _ _ ha hg hc ho _ _ => Expr.reflectCases?_local_mathMeaning hr hD hctx hη hΦ hL hQ hp ha hg hc ho

/-- 続きの条件分岐（`E_ElseIf`）: 条件の式の言明と、事実が成り立つ全ての文脈と、条件が全て真の全ての経路での真の枝のブロックと偽の枝の式の言明
から、式の言明を得る（`Expr.MathMeaningAtIn.ite` と同じ形）。 -/
theorem Expr.MathMeaningAtIn.elseIf {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {c : Expr} {yes : Block} {no : Expr} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hpa : ∀ x ∈ path, x.interpret ι η = true)
    (ihc : Expr.MathMeaningAtIn Obs cons ι ts η Q B c q rows Δ C Γ Φ R .other E path ηΓ)
    (ihy : ∀ (Φ' : List Pred) (path₁ : List Pred), (∀ x ∈ Φ', x.interpret ι ηΓ = true) →
      (∀ x ∈ path₁, x.interpret ι η = true) →
      Block.MathMeaningAtIn Obs cons ι ts η Q B yes q rows Δ C Γ Φ' R p E path₁ ηΓ)
    (ihn : ∀ (Φ' : List Pred) (path₁ : List Pred), (∀ x ∈ Φ', x.interpret ι ηΓ = true) →
      (∀ x ∈ path₁, x.interpret ι η = true) →
      Expr.MathMeaningAtIn Obs cons ι ts η Q B no q rows Δ C Γ Φ' R p E path₁ ηΓ) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.elseIf c yes no) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_elseIf B c yes no)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨oc, hoc, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨pc, hpc, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨oy, hoy, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨on, hon, rfl⟩ := Option.map_eq_some_iff.mp ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
  · rw [hgp] at hu
    subst hu
    rw [Check.checkExprAt.eq_def] at hc
    simp at hc
  · rw [hgp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    match gs, hl with
    | [gc, gy, gn], _ =>
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      obtain ⟨hhs, hgc, hgy, hgn, _⟩ := hg
      rw [Check.checkExprAt.eq_def] at hc
      simp only [Bool.and_eq_true, Check.allChecks] at hc
      obtain ⟨_, hcc, _, _, hfy, hfn, hyc, hnc, _⟩ := hc
      rw [hr] at hfy hfn
      have hmc := ihc (Check.child path' 0) gc (hh.ty 0) ε oc (hhs.ty 0) hgc hcc hoc (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
      exact reflectIte_meaning hmc.1 hpc
        (fun hpt => ihy _ _ (cond_true_facts hmc hpc hη hΦ hfy hpt) (reflectPathWith_of_interpret hpa hpt)
          (Check.child path' 1) gy a ε oy ha hgy hyc hoy (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child))
        (fun hnt => ihn _ _ (cond_false_facts hmc hpc hη hΦ hfn hnt) (reflectPathWith_of_interpret hpa hnt)
          (Check.child path' 2) gn a ε on ha hgn hnc hon (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child))

/-- 一つの枝の条件分岐（`ifOnly`）の段の場合の列の意味: 条件の場合の列の呼出しが条件を満たし、条件が真のとき枝の列が意味を
満たし、条件が偽のとき unit の値が `M` を満たせば、枝の列を条件で包んだ列と、否定の条件の unit の場合を並べた列も意味を
満たす。 -/
theorem reflectIfOnly_meaning {Q : CallCond} {M : Option Observation → Prop} {cc ys : List ReflectSlotCase} {p : Pred}
    (hc : ReflectCasesCallsAll ι η Q cc) (hp : reflectCasesPred? cc = some p)
    (hy : p.interpret ι η = true → ReflectCasesMeaning ι η Q M ys)
    (hu : (reflectNot p).interpret ι η = true → M (some .unitValue)) :
    ReflectCasesMeaning ι η Q M
      (reflectLive (ys.map (ReflectSlotCase.guarded p)) ++
        reflectLive [((reflectNot p, some .unitValue, .sort .unit) : ReflectSlotCase)]) := by
  have hpc := reflectCasesPred?_callsAll hc hp
  refine ⟨(reflectLive_callsAll (guarded_callsAll hpc fun h => (hy h).1)).append (reflectLive_callsAll ?_), ?_, ?_⟩
  · intro c hc
    simp only [List.mem_singleton] at hc
    subst hc
    exact ⟨reflectNot_callsAll hpc, fun _ t ht => by cases ht; simp [Term.CallsAll]⟩
  · cases hpi : p.interpret ι η
    · have hnp : (reflectNot p).interpret ι η = true := by rw [reflectNot_interpret, hpi]; rfl
      exact ⟨_, List.mem_append_right _ (reflectLive_mem_of_interpret (List.mem_singleton_self _) hnp), hnp⟩
    · obtain ⟨c, hcm, hcg⟩ := (hy hpi).2.1
      exact ⟨ReflectSlotCase.guarded p c,
        List.mem_append_left _ (reflectLive_mem_of_interpret (List.mem_map_of_mem hcm) (reflectAnd_interpret_of hpi hcg)),
        reflectAnd_interpret_of hpi hcg⟩
  · intro c hcm hcg
    rcases List.mem_append.mp hcm with h1 | h2
    · obtain ⟨c0, hc0, rfl, hpt, hc0g⟩ := guarded_interpret (reflectLive_mem h1) hcg
      exact (hy hpt).2.2 c0 hc0 hc0g
    · have h2' := reflectLive_mem h2
      simp only [List.mem_singleton] at h2'
      subst h2'
      simpa [Term.interpret] using hu hcg

/-- 一つの枝の条件分岐（`E_IfOnly`・`E_IfOnlyFacts`）: 条件の式の言明と、事実が成り立つ全ての文脈と、条件が全て真の全ての経路での枝のブロックの
言明から、式の言明を得る。検査の型は unit か、偽の条件の事実から導いた述語の篩を付けた unit である。 -/
theorem Expr.MathMeaningAtIn.ifOnly {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {c : Expr} {yes : Block} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hpa : ∀ x ∈ path, x.interpret ι η = true)
    (ihc : Expr.MathMeaningAtIn Obs cons ι ts η Q B c q rows Δ C Γ Φ R .other E path ηΓ)
    (ihy : ∀ (Φ' : List Pred) (path₁ : List Pred), (∀ x ∈ Φ', x.interpret ι ηΓ = true) →
      (∀ x ∈ path₁, x.interpret ι η = true) →
      Block.MathMeaningAtIn Obs cons ι ts η Q B yes q rows Δ C Γ Φ' R p E path₁ ηΓ) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.ifOnly c yes) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_ifOnly B c yes)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨oc, hoc, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨pc, hpc, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨oy, hoy, rfl⟩ := Option.map_eq_some_iff.mp ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
  · rw [hgp] at hu
    subst hu
    rw [Check.checkExprAt.eq_def] at hc
    simp at hc
  · rw [hgp] at hn
    subst hn
    match gs, hl with
    | [gc, gy], _ =>
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      obtain ⟨hhs, hgc, hgy, _⟩ := hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl
      · rw [Check.checkExprAt.eq_def] at hc
        simp only [Bool.and_eq_true, Check.allChecks] at hc
        obtain ⟨_, hua, hcc, _, _, hfy, hyc, _⟩ := hc
        rw [hr] at hfy
        have hua := (CheckCompare.rawTyEq_spec (by simp [Ty.Support]) ha).mp hua
        subst hua
        have hmc := ihc (Check.child path' 0) gc (hh.ty 0) ε oc (hhs.ty 0) hgc hcc hoc (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
        exact reflectIfOnly_meaning hmc.1 hpc
          (fun hpt => ihy _ _ (cond_true_facts hmc hpc hη hΦ hfy hpt) (reflectPathWith_of_interpret hpa hpt)
            (Check.child path' 1) gy _ ε oy ha hgy hyc hoy (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child))
          (fun _ => MathMeaning.unit_value)
      · rw [Check.checkExprAt.eq_def] at hc
        simp only [Bool.and_eq_true, Check.allChecks] at hc
        obtain ⟨_, hba, hcc, _, _, hfy, hfn, hfu, _, hyc, _⟩ := hc
        rw [hr] at hfy hfn hfu
        have hba := (CheckCompare.rawTyEq_spec (by simp [Ty.Support]) ha).mp hba
        subst hba
        have hmc := ihc (Check.child path' 0) gc (hh.ty 0) ε oc (hhs.ty 0) hgc hcc hoc (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
        refine reflectIfOnly_meaning hmc.1 hpc
          (fun hpt => ihy _ _ (cond_true_facts hmc hpc hη hΦ hfy hpt) (reflectPathWith_of_interpret hpa hpt)
            (Check.child path' 1) gy _ ε oy ha hgy hyc hoy (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child))
          (fun hnt => ?_)
        have hfnF := cond_false_facts hmc hpc hη hΦ hfn hnt
        have hu0 := Check.factsEntailedAt_math_holds hfu hη hfnF (hh.pred 0) List.mem_cons_self
        refine MathMeaning.subst_refined_iff.mpr ⟨MathMeaning.unit_value, (Pred.interpret_conjuncts _ _).mp ?_⟩
        rw [Pred.interpret_shiftV_one_withSelf]
        exact hu0

/-- 文の列（`B_Seq`・`B_SeqFacts`）: 先の式の言明と、事実が成り立つ全ての事実の列での続きの言明から、ブロックの言明を得る。
`B_SeqFacts` では、先の式は事実の述語の篩を付けた unit で検査され、続きはその述語を足した事実で検査される。述語は、先の式の
guard が真の場合の値の篩から局所の環境で成り立つ。 -/
theorem Block.MathMeaningAtIn.seq {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {e : Expr} {rest : Block} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ihe : Expr.MathMeaningAtIn Obs cons ι ts η Q B e q rows Δ C Γ Φ R .other E path ηΓ)
    (ihr : ∀ Φ' : List Pred, (∀ x ∈ Φ', x.interpret ι ηΓ = true) →
      Block.MathMeaningAtIn Obs cons ι ts η Q B rest q rows Δ C Γ Φ' R p E path ηΓ) :
    Block.MathMeaningAtIn Obs cons ι ts η Q B (.seq e rest) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Block.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Block.reflectReadsPeeled_seq B e rest) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  unfold Block.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨oe, hoe, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨orr, hor, rfl⟩ := Option.map_eq_some_iff.mp ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
  · rw [hgp] at hu
    subst hu
    rw [Check.checkBlockAt.eq_def] at hc
    simp at hc
  · rw [hgp] at hn
    subst hn
    match gs, hl with
    | [ge, gr], _ =>
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      obtain ⟨hhs, hge, hgr, _⟩ := hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl
      · rw [Check.checkBlockAt.eq_def] at hc
        simp only [Bool.and_eq_true, Check.allChecks] at hc
        obtain ⟨_, _, _, hcr, _⟩ := hc
        exact ihr Φ hΦ (Check.child path' 1) gr a ε orr ha hgr hcr hor (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
      · rw [Check.checkBlockAt.eq_def] at hc
        simp only [Bool.and_eq_true, Check.allChecks] at hc
        obtain ⟨_, hce, _, hcr, _⟩ := hc
        have hme := ihe (Check.child path' 0) ge _ ε oe (by simp [Ty.Support]) hge hce hoe (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
        obtain ⟨c, hcm, hcg⟩ := hme.2.1
        have hm := MathMeaning.subst_refined_iff.mp (hme.2.2 c hcm hcg)
        have hpred : (hh.pred 0).interpret ι ηΓ = true := by
          have h1 := (Pred.interpret_conjuncts _ _).mpr hm.2
          rwa [Pred.interpret_shiftV_one_withSelf] at h1
        refine ihr _ (fun x hx => ?_) (Check.child path' 1) gr a ε orr ha hgr hcr hor (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
        rcases List.mem_append.mp hx with hx | hx
        · exact hΦ x hx
        · simp only [List.mem_singleton] at hx
          subst hx
          exact hpred

end

end Benitoite.Release.Refinement.Surface

namespace Benitoite.Release.Refinement

private theorem Ty.sort?_norm_ctl (a : Ty) : a.norm.sort? = a.sort? := by
  cases a <;> simp only [Ty.norm, Ty.sort?]
  case refined a p =>
    rw [←Ty.sort?_core, Ty.core_refineNorm, Ty.sort?_core]
    exact Ty.sort?_norm_ctl a
  case dependentFn t => unfold Ty.foldFn; split <;> rfl

/-- 部分型の下の型が、範囲の型の sort でない sort を持てば、上の型も同じ sort を持つ。範囲の型の sort では、範囲を忘れる
部分型（`scoped_forget`）が観測を持たない不透明の型へ移すので成り立たない。 -/
theorem Ty.LeQ.sort_target {P Γ Φ a b s} (h : Ty.LeQ P Γ Φ a b) (hs : a.sort? = some s)
    (hk : ∀ k, s ≠ .target k) : b.sort? = some s := by
  match h with
  | .refl => exact hs
  | .convert he => rw [← Ty.sort?_norm_ctl b, ← he, Ty.sort?_norm_ctl]; exact hs
  | .trans h g => exact g.sort_target (h.sort_target hs hk) hk
  | .data _ | .fn_effect _ | .list _ | .lazy _ | .map_value _ _ => exact hs
  | .forget | .introduce .. => exact hs
  | .refine h .. => exact h.sort_target hs hk
  | .dependentFn _ | .scoped _ => exact hs
  | .scoped_forget =>
    simp only [Ty.sort?, Option.some.injEq] at hs
    exact absurd hs.symm (hk _)

/-- sort が真偽値の型の数学の意味を満たす観測は、真偽値の観測である。 -/
theorem MathMeaning.boolean_of_sort {cons : ConName → Option ConDecl} {ι : SymbolModel} {ηΓ : ObservationEnvModel}
    {a : Ty} {v : Option Observation} (hs : a.sort? = some .boolean) (hm : MathMeaning cons ι ηΓ a v) :
    ∃ b, v = some (.boolean b) := by
  cases hm with
  | mk hsh _ =>
    have hcs : a.norm.core.sort? = some .boolean := by rw [Ty.sort?_core, Ty.sort?_norm_ctl]; exact hs
    generalize a.norm.core = A at hsh hcs
    cases hsh with
    | unobserved h => rw [h] at hcs; cases hcs
    | @sorted _ ob _ h _ _ hob =>
      rw [h] at hcs
      cases hcs
      cases ob <;> simp only [Observation.sort, reduceCtorEq] at hob
      exact ⟨_, rfl⟩
    | data => simp [Ty.sort?] at hcs
    | list => simp [Ty.sort?] at hcs

end Benitoite.Release.Refinement

namespace Benitoite.Release.Refinement.Surface

section
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}

private theorem guideSupport_single_or {s : List Atom} {r : Check.Rule} {h : Check.Hints} {g' : Check.Guide}
    (hs : (Check.Guide.node r h [g']).Support s) : h.Support s ∧ g'.Support s := by
  simp only [Check.Guide.Support, Check.GuidesSupport] at hs
  exact ⟨hs.1, hs.2.1⟩

/-- 真偽値の文字の式の検査が通れば、検査の型の sort は真偽値である。篩の導入の層は sort を変えず、部分型の層は、真偽値の
sort を上の型へ保つ（`Ty.LeQ.sort_target`）。 -/
theorem Check.checkExprAt_boolLit_sort {b : Bool} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    {path' : List Nat} :
    (g : Check.Guide) → (a : Ty) → (ε : Eff) → a.Support (· ∈ q.formation.atoms) →
    g.Support q.formation.atoms →
    Check.checkExprAt q rows Δ C Γ Φ R p path' (.literal (.boolean b)) a ε g = true →
    a.sort? = some .boolean
  | g, a, ε, ha, hg, hc => by
    rcases Check.Guide.reflectPeel_cases g with he | ⟨r, h, g', hr', hgeq, he⟩
    · rw [Check.reflectChecker_boolLit ha he hc]
      rfl
    · rw [hgeq] at hc hg
      obtain ⟨hh, hg'⟩ := guideSupport_single_or hg
      rcases hr' with rfl | rfl | rfl
      · rw [Check.checkExprAt.eq_def] at hc
        simp only [Bool.and_eq_true, Check.allChecks] at hc
        obtain ⟨_, hc⟩ := hc
        split at hc
        · split at hc
          · simp only [Bool.and_eq_true] at hc
            have heq := (CheckCompare.rawTyEq_spec
              (show (Ty.refined (h.ty 0) (h.pred 0)).Support (· ∈ q.formation.atoms) from hh.ty 0) ha).mp hc.1
            subst heq
            exact Check.checkExprAt_boolLit_sort g' (h.ty 0) ε (hh.ty 0) hg' hc.2.1
          · simp at hc
        · simp at hc
      · rw [Check.checkExprAt.eq_def] at hc
        simp only [Bool.and_eq_true, Check.allChecks] at hc
        have hs := hc.2.2.1
        simp only [Check.subtype] at hs
        have hle := CheckSubtyping.LeCertificate.checkAs_sound (hh.ty 0) ha (hh.le 0) hs
        exact hle.sort_target (Check.checkExprAt_boolLit_sort g' (h.ty 0) (h.eff 0) (hh.ty 0) hg' hc.2.1)
          (fun k => by simp)
      · rw [Check.checkExprAt.eq_def] at hc
        simp at hc
termination_by g => sizeOf g
decreasing_by
  all_goals simp_wf
  all_goals subst hgeq
  all_goals (try simp)
  all_goals (try omega)

/-- 短絡の選言（`E_Or`）: 左の式の言明と、事実が成り立つ全ての文脈と、条件が全て真の全ての経路での右の式の言明から、式の言明を得る。案内の子が
二つの形では検査の型は真偽値である。三つの形では、右の式と真の文字が検査の型で検査され、選言の値が真の場合は真の文字の
検査から、偽の場合は右の場合の列の guard が真の場合の値から意味を得る。その値が偽であることは、検査の型の sort が真偽値で
あること（`Check.checkExprAt_boolLit_sort`）から出る。 -/
theorem Expr.MathMeaningAtIn.or {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {l r : Expr} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hpa : ∀ x ∈ path, x.interpret ι η = true)
    (ihl : Expr.MathMeaningAtIn Obs cons ι ts η Q B l q rows Δ C Γ Φ R .other E path ηΓ)
    (ihr : ∀ (Φ' : List Pred) (path₁ : List Pred), (∀ x ∈ Φ', x.interpret ι ηΓ = true) →
      (∀ x ∈ path₁, x.interpret ι η = true) →
      Expr.MathMeaningAtIn Obs cons ι ts η Q B r q rows Δ C Γ Φ' R p E path₁ ηΓ) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.or l r) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_or B l r)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hp ha hg hc ho hObs hcvr
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨ol, hol, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨pl, hpl, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨orr, hor, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨pr, hpr, rfl⟩ := Option.map_eq_some_iff.mp ho
  have hgs' : ∃ n, g.reflectChildren [.E_Or] n = some gs := by
    cases h2 : g.reflectChildren [.E_Or] 2 with
    | none => rw [h2] at hgs; exact ⟨3, by simpa using hgs⟩
    | some gs2 =>
      rw [h2] at hgs
      simp only [Option.orElse_some, Option.some.injEq] at hgs
      subst hgs
      exact ⟨2, h2⟩
  obtain ⟨n, hgs⟩ := hgs'
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨rl, hh, hr', hn, hl⟩
  · rw [hp] at hu
    subst hu
    rw [Check.checkExprAt.eq_def] at hc
    simp at hc
  · rw [hp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    match gs, hl with
    | [gl, gr], _ =>
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      obtain ⟨hhs, hgl, hgr, _⟩ := hg
      have hcs := hc
      rw [Check.checkExprAt.eq_def] at hcs
      simp only [Bool.and_eq_true, Check.allChecks] at hcs
      obtain ⟨_, hba, hcl, _, _, hfn, hcr, _⟩ := hcs
      rw [hr] at hfn
      have hba := (CheckCompare.rawTyEq_spec (by simp [Ty.Support]) ha).mp hba
      subst hba
      have hml := ihl (Check.child path' 0) gl (hh.ty 0) ε ol (hhs.ty 0) hgl hcl hol
        (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
      have hmr := fun hnt => ihr _ _ (cond_false_facts hml hpl hη hΦ hfn hnt)
        (reflectPathWith_of_interpret hpa hnt) (Check.child path' 1) gr
        (.base .boolean) ε orr (by simp [Ty.Support]) hgr hcr hor (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
      exact reflectPredCases_truth_meaning (reflectOrCases_callsAll hml.1 hpl (fun h => (hmr h).1) hpr)
        (MathMeaning.boolean_value _)
    | [gl, gr, gt], _ =>
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      obtain ⟨hhs, hgl, hgr, hgt, _⟩ := hg
      have hcs := hc
      rw [Check.checkExprAt.eq_def] at hcs
      simp only [Bool.and_eq_true, Check.allChecks] at hcs
      obtain ⟨_, hcl, _, _, hfn, hcr, hct, _⟩ := hcs
      rw [hr] at hfn
      have hml := ihl (Check.child path' 0) gl (hh.ty 0) ε ol (hhs.ty 0) hgl hcl hol
        (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
      have hmr := fun hnt => ihr _ _ (cond_false_facts hml hpl hη hΦ hfn hnt)
        (reflectPathWith_of_interpret hpa hnt) (Check.child path' 1) gr
        a ε orr ha hgr hcr hor (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
      have htrue := Check.checkExprAt_boolLit_mathValue hr hD hη hΦ gt a ε ha hgt hct
      have hsort := Check.checkExprAt_boolLit_sort gt a ε ha hgt hct
      refine reflectPredCases_truth_meaning (reflectOrCases_callsAll hml.1 hpl (fun h => (hmr h).1) hpr) ?_
      simp only [Pred.interpret]
      cases hpt : pl.interpret ι η
      · have hnt : (reflectNot pl).interpret ι η = true := by rw [reflectNot_interpret, hpt]; rfl
        cases hpr' : pr.interpret ι η
        · obtain ⟨c, hcm, hcg⟩ := (hmr hnt).2.1
          have hm := (hmr hnt).2.2 c hcm hcg
          have hne : c.2.1.bind (Term.interpret ι η) ≠ some (.boolean true) := by
            intro he
            have := (reflectCasesPred?_interpret hpr).mpr ⟨c, hcm, hcg, he⟩
            rw [hpr'] at this
            cases this
          obtain ⟨b, hb⟩ := MathMeaning.subst_boolean hsort hm
          rw [hb] at hm hne
          cases b
          · simpa using hm
          · exact absurd rfl hne
        · simpa using htrue
      · simpa using htrue

end

end Benitoite.Release.Refinement.Surface

namespace Benitoite.Release.Refinement.Surface

section
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}

private theorem reflectConst_fst {g : Term → Option (Term × ErasedTy)}
    (hg : ∀ t, g t = t.reflectConstSort?.map fun s => (t, ErasedTy.sort s)) {t u : Term} {a : ErasedTy}
    (h : g t = some (u, a)) :
    u = t ∧ (∀ (ι : SymbolModel) (η η' : ObservationEnvModel), t.interpret ι η = t.interpret ι η') ∧
      (a = ErasedTy.sort .boolean → ∃ b, t = .boolean b) := by
  rw [hg] at h
  obtain ⟨s, hs, he⟩ := Option.map_eq_some_iff.mp h
  cases he
  refine ⟨rfl, ?_, fun hb => ?_⟩
  · intro ι η η'
    cases t <;> simp [Term.reflectConstSort?] at hs <;> rfl
  · cases hb
    cases t <;> simp [Term.reflectConstSort?] at hs ⊢

/-- 定数の葉の写しの値は、葉の値（`Expr.valueOf?`）の項であり、その解釈は環境に依らない。真偽値の sort の値は真偽値の
文字の項である。 -/
theorem Expr.reflectValue?_leaf_term {E : ReflectTermEnv} {e : Expr} (he : e.reflectLeaf = true)
    {x : ReflectValue} (hx : e.reflectValue? E = some x) :
    ∃ t, x.1 = some t ∧ e.valueOf?.bind Val.toTerm? = some t ∧
      (x.2 = ErasedTy.sort .boolean → ∃ b, t = .boolean b) ∧
      ∀ (ι : SymbolModel) (η η' : ObservationEnvModel), t.interpret ι η = t.interpret ι η' := by
  cases e <;> (try (simp [Expr.reflectLeaf] at he; done)) <;> simp only [Expr.reflectValue?] at hx
  case literal l =>
    split at hx
    · rename_i k hk
      cases hx
      refine ⟨_, rfl, ?_, (fun hb => by cases hb), (fun _ _ _ => rfl)⟩
      cases l <;> simp only [Expr.reflectIntegerConstant?, Option.some.injEq, reduceCtorEq] at hk <;> subst hk <;> rfl
    · obtain ⟨⟨u, a⟩, hc, rfl⟩ := Option.map_eq_some_iff.mp hx
      obtain ⟨t', ht', hc⟩ := Option.bind_eq_some_iff.mp hc
      obtain ⟨rfl, henv, hb⟩ := reflectConst_fst (fun _ => rfl) hc
      exact ⟨_, rfl, ht', hb, henv⟩
  case unit => cases hx; exact ⟨_, rfl, rfl, (fun hb => by cases hb), (fun _ _ _ => rfl)⟩
  all_goals first
    | (obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hx
       simp only [Expr.reflectIntegerConstant?, Option.some.injEq] at hk
       subst hk
       exact ⟨_, rfl, rfl, (fun hb => by cases hb), (fun _ _ _ => rfl)⟩)
    | (obtain ⟨⟨u, a⟩, hc, rfl⟩ := Option.map_eq_some_iff.mp hx
       obtain ⟨t', ht', hc⟩ := Option.bind_eq_some_iff.mp hc
       obtain ⟨rfl, henv, hb⟩ := reflectConst_fst (fun _ => rfl) hc
       exact ⟨_, rfl, ht', hb, henv⟩)

/-- 篩の無い基本の型は、sort の合う観測で数学の意味を満たす。 -/
theorem MathMeaning.base_value {cons : ConName → Option ConDecl} {ηΓ : ObservationEnvModel} {b : BaseTy}
    {o : Observation} (hs : (Ty.base b).sort? = some o.sort) (hd : o.sort ≠ .data) (hl : o.sort ≠ .list) :
    MathMeaning cons ι ηΓ (.base b) (some o) :=
  .mk (.sorted (by simpa [Ty.norm, Ty.core] using hs) hd hl rfl)
    (by simp [Ty.predicates_norm, Ty.refinementPredicates])

/-- 定数の葉の値の項の解釈は、葉の型（`Expr.reflectLeafTy`）の数学の意味を満たす。 -/
theorem Expr.leaf_mathValue {cons : ConName → Option ConDecl} {ηΓ : ObservationEnvModel} {e : Expr} {t : Term}
    (hleaf : e.reflectLeaf = true) (ht : e.valueOf?.bind Val.toTerm? = some t) :
    MathMeaning cons ι ηΓ (Expr.reflectLeafTy e) (t.interpret ι ηΓ) := by
  cases e <;> (try (simp [Expr.reflectLeaf] at hleaf; done))
  case literal l =>
    cases l <;> simp [Expr.valueOf?, Literal.toConst, Val.toTerm?] at ht <;> subst ht <;>
      exact MathMeaning.base_value rfl (by simp [Observation.sort]) (by simp [Observation.sort])
  all_goals
    simp [Expr.valueOf?, Val.toTerm?] at ht
    subst ht
    exact MathMeaning.base_value rfl (by simp [Observation.sort]) (by simp [Observation.sort])

set_option hygiene false in
local macro "leaf_ty_tac" : tactic => `(tactic| (
  cases g with
  | unknown => rw [Check.checkExprAt.eq_def] at hc; simp at hc
  | failure _ => rw [Check.checkExprAt.eq_def] at hc; simp at hc
  | node r hh cs =>
    rw [Check.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨_, hc'⟩ := hc
    cases r
    all_goals first | (simp at hc'; done) | (simp [dictValueSig] at hc'; done) | skip
    all_goals first
      | (match cs with
          | [] =>
            simp only [Bool.and_eq_true, Check.resultEq] at hc'
            first
              | exact ((CheckCompare.rawTyEq_spec (by first | exact Literal.toConst_type_support _ _ | simp [Ty.Support]) ha).mp hc'.1).symm
              | exact ((CheckCompare.rawTyEq_spec (by first | exact Literal.toConst_type_support _ _ | simp [Ty.Support]) ha).mp hc'.2.1).symm
          | _ :: _ => simp at hc')
      | (match cs with
          | [g'] =>
            exfalso
            simp only [Check.Guide.reflectPeel] at hp
            have h1 := Check.Guide.reflectPeel_sizeOf g'
            rw [hp] at h1
            simp only [Check.Guide.node.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec] at h1
            omega
          | [] => simp at hc'
          | _ :: _ :: _ => simp at hc')))

/-- 定数の葉の型は、型引数の代入で変わらない（基本型である）。 -/
theorem Expr.reflectLeafTy_subst (e : Expr) (ts : List Ty) : (Expr.reflectLeafTy e).subst ts [] = Expr.reflectLeafTy e := by
  cases e <;> simp only [Expr.reflectLeafTy, Ty.subst_base]
  rename_i l
  cases l <;> simp [Literal.toConst, Const.type, Ty.subst_base]

theorem Literal.toConst_type_support (l : Literal) (P : Atom → Prop) : (l.toConst.type).Support P := by
  cases l <;> simp [Ty.Support, Literal.toConst, Const.type]

private theorem Check.checkExprAt_literal_peeled_ty {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {l : Literal} {a : Ty} {ε : Eff}
    {g : Check.Guide} (hp : g.reflectPeel = g) (ha : a.Support (· ∈ q.formation.atoms))
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.literal l) a ε g = true) : a = Expr.reflectLeafTy (.literal l) := by
  leaf_ty_tac

private theorem Check.checkExprAt_negInt_peeled_ty {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {n : _} {a : Ty} {ε : Eff}
    {g : Check.Guide} (hp : g.reflectPeel = g) (ha : a.Support (· ∈ q.formation.atoms))
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.negInt n) a ε g = true) : a = Expr.reflectLeafTy (.negInt n) := by
  leaf_ty_tac

private theorem Check.checkExprAt_negFloat_peeled_ty {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {n : _} {a : Ty} {ε : Eff}
    {g : Check.Guide} (hp : g.reflectPeel = g) (ha : a.Support (· ∈ q.formation.atoms))
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.negFloat n) a ε g = true) : a = Expr.reflectLeafTy (.negFloat n) := by
  leaf_ty_tac

private theorem Check.checkExprAt_negDecimal_peeled_ty {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {n m : _} {a : Ty} {ε : Eff}
    {g : Check.Guide} (hp : g.reflectPeel = g) (ha : a.Support (· ∈ q.formation.atoms))
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.negDecimal n m) a ε g = true) : a = Expr.reflectLeafTy (.negDecimal n m) := by
  leaf_ty_tac

private theorem Check.checkExprAt_negInteger8_peeled_ty {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {n : _} {a : Ty} {ε : Eff}
    {g : Check.Guide} (hp : g.reflectPeel = g) (ha : a.Support (· ∈ q.formation.atoms))
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.negInteger8 n) a ε g = true) : a = Expr.reflectLeafTy (.negInteger8 n) := by
  leaf_ty_tac

private theorem Check.checkExprAt_negInteger16_peeled_ty {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {n : _} {a : Ty} {ε : Eff}
    {g : Check.Guide} (hp : g.reflectPeel = g) (ha : a.Support (· ∈ q.formation.atoms))
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.negInteger16 n) a ε g = true) : a = Expr.reflectLeafTy (.negInteger16 n) := by
  leaf_ty_tac

private theorem Check.checkExprAt_negInteger32_peeled_ty {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {n : _} {a : Ty} {ε : Eff}
    {g : Check.Guide} (hp : g.reflectPeel = g) (ha : a.Support (· ∈ q.formation.atoms))
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.negInteger32 n) a ε g = true) : a = Expr.reflectLeafTy (.negInteger32 n) := by
  leaf_ty_tac

private theorem Check.checkExprAt_negFloat32_peeled_ty {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {n : _} {a : Ty} {ε : Eff}
    {g : Check.Guide} (hp : g.reflectPeel = g) (ha : a.Support (· ∈ q.formation.atoms))
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.negFloat32 n) a ε g = true) : a = Expr.reflectLeafTy (.negFloat32 n) := by
  leaf_ty_tac

private theorem Check.checkExprAt_unit_peeled_ty {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat}  {a : Ty} {ε : Eff}
    {g : Check.Guide} (hp : g.reflectPeel = g) (ha : a.Support (· ∈ q.formation.atoms))
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.unit) a ε g = true) : a = Expr.reflectLeafTy (.unit) := by
  leaf_ty_tac

/-- 層を外した案内で定数の葉を検査に通せば、検査の型は葉の型である。 -/
theorem Check.checkExprAt_leaf_peeled_ty {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {e : Expr} {a : Ty} {ε : Eff}
    {g : Check.Guide} (hleaf : e.reflectLeaf = true) (hp : g.reflectPeel = g) (ha : a.Support (· ∈ q.formation.atoms))
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path e a ε g = true) : a = Expr.reflectLeafTy e := by
  cases e <;> (try (simp [Expr.reflectLeaf] at hleaf; done))
  · exact Check.checkExprAt_literal_peeled_ty hp ha hc
  · exact Check.checkExprAt_negInt_peeled_ty hp ha hc
  · exact Check.checkExprAt_negFloat_peeled_ty hp ha hc
  · exact Check.checkExprAt_negDecimal_peeled_ty hp ha hc
  · exact Check.checkExprAt_negInteger8_peeled_ty hp ha hc
  · exact Check.checkExprAt_negInteger16_peeled_ty hp ha hc
  · exact Check.checkExprAt_negInteger32_peeled_ty hp ha hc
  · exact Check.checkExprAt_negFloat32_peeled_ty hp ha hc
  · exact Check.checkExprAt_unit_peeled_ty hp ha hc

private theorem guideSupport_single_leaf {s : List Atom} {r : Check.Rule} {h : Check.Hints} {g' : Check.Guide}
    (hs : (Check.Guide.node r h [g']).Support s) : h.Support s ∧ g'.Support s := by
  simp only [Check.Guide.Support, Check.GuidesSupport] at hs
  exact ⟨hs.1, hs.2.1⟩

/-- 定数の葉の式の数学の読みの検査が通れば、葉の値の項の解釈は検査の型の数学の意味を満たす。篩の導入の層は、自己を
値の項に開いた篩の証明から、包摂の層は部分型の証明書から意味を得る。 -/
theorem Check.checkExprAt_leaf_mathValue {cons : ConName → Option ConDecl} {e : Expr} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    {path' : List Nat} (hleaf : e.reflectLeaf = true) (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    {t : Term} (ht : e.valueOf?.bind Val.toTerm? = some t) :
    (g : Check.Guide) → (a : Ty) → (ε : Eff) → a.Support (· ∈ q.formation.atoms) →
    g.Support q.formation.atoms → Check.checkExprAt q rows Δ C Γ Φ R p path' e a ε g = true →
    MathMeaning cons ι ηΓ (a.subst ts []) (t.interpret ι ηΓ)
  | g, a, ε, ha, hg, hc => by
    rcases Check.Guide.reflectPeel_cases g with he | ⟨r, h, g', hr', hgeq, he⟩
    · rw [Check.checkExprAt_leaf_peeled_ty hleaf he ha hc]
      rw [Expr.reflectLeafTy_subst]
      exact Expr.leaf_mathValue hleaf ht
    · rw [hgeq] at hc hg
      obtain ⟨hh, hg'⟩ := guideSupport_single_leaf hg
      rcases hr' with rfl | rfl | rfl
      · rw [Check.checkExprAt.eq_def] at hc
        simp only [Bool.and_eq_true, Check.allChecks] at hc
        obtain ⟨_, hc⟩ := hc
        split at hc
        · rename_i v hv
          split at hc
          · rename_i t' s ht' hs
            simp only [Bool.and_eq_true] at hc
            have htt : t' = t := by
              have h2 : e.valueOf?.bind Val.toTerm? = some t' := by
                first | simp [hv, ht'] | simp [← hv, ← ht']
              rw [ht] at h2
              exact (Option.some.inj h2).symm
            subst htt
            have heq := (CheckCompare.rawTyEq_spec
              (show (Ty.refined (h.ty 0) (h.pred 0)).Support (· ∈ q.formation.atoms) from hh.ty 0) ha).mp hc.1
            subst heq
            have ih := Check.checkExprAt_leaf_mathValue hleaf hr hD hη hΦ ht g' (h.ty 0) ε (hh.ty 0) hg' hc.2.1
            have hpf := hc.2.2.2.1
            rw [hr] at hpf
            have hgoal := LogicCertificate.checkAt_math_holds_subst hpf hη hΦ
            rw [Pred.interpret_open] at hgoal
            exact MathMeaning.subst_refined_iff.mpr ⟨ih, (Pred.interpret_conjuncts _ _).mp hgoal⟩
          · simp at hc
        · simp at hc
      · obtain ⟨hc', htr⟩ := Check.checkExprAt_sub_math hr hD ha hh hc hη hΦ
        exact htr _ (Check.checkExprAt_leaf_mathValue hleaf hr hD hη hΦ ht g' (h.ty 0) (h.eff 0) (hh.ty 0) hg' hc')
      · rw [Check.checkExprAt.eq_def] at hc
        simp at hc
termination_by g => sizeOf g
decreasing_by
  all_goals simp_wf
  all_goals subst hgeq
  all_goals (try simp)
  all_goals (try omega)

/-- 定数の葉の式（文字・負の数の文字・`()`）: 検査が通り写しが作れれば、場合の列は検査の型の数学の意味を満たす。 -/
theorem Expr.MathMeaningAtIn.leaf {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {e : Expr} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (he : e.reflectLeaf = true) (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B e q rows Δ C Γ Φ R p E path ηΓ := by
  intro path' g a ε o ha hg hc ho _ _
  rw [Expr.reflectCases?_leaf he] at ho
  have hcalls := reflectTermOut?_leaf_callsAll (ι := ι) (η := η) (Q := Q) he ho
  unfold reflectTermOut? at ho
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp ho
  obtain ⟨t, hx1, ht, hb, henv⟩ := Expr.reflectValue?_leaf_term he hx
  have hm := Check.checkExprAt_leaf_mathValue he hr hD hη hΦ ht g a ε ha hg hc
  have hbool : (x.2 == ErasedTy.sort .boolean) = true → ∀ u, x.1 = some u →
      ∃ b, u.interpret ι η = some (.boolean b) := by
    intro hb' u hu
    rw [hx1] at hu
    cases hu
    obtain ⟨b, rfl⟩ := hb (by simpa using hb')
    exact ⟨b, rfl⟩
  have h := reflectTermCases_meaning (ι := ι) (η := η) (M := MathMeaning cons ι ηΓ (a.subst ts [])) (g := .truth) (x := x)
    (fun _ => ⟨by rw [hx1, Option.bind_some, henv ι η ηΓ]; exact hm, hbool⟩)
  exact ⟨hcalls, h.1 rfl, h.2⟩

end

end Benitoite.Release.Refinement.Surface

namespace Benitoite.Release.Refinement.Surface

section
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}

/-- 層を外した案内で引数の無い構成子を検査に通せば、構成子は宣言の表にあり、検査の型はその data の型で、欄は無い。 -/
theorem Check.checkExprAt_nullCon_peeled_data {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {c : ConName} {us : List Ty}
    {a : Ty} {ε : Eff} {g : Check.Guide} (hp : g.reflectPeel = g) (ha : a.Support (· ∈ q.formation.atoms))
    (hus : Ty.SupportList (· ∈ q.formation.atoms) us)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.nullCon c us) a ε g = true) :
    ∃ cd, q.D.cons c = some cd ∧ a = .data cd.data us ∧ us.length = cd.ntys ∧ cd.args = [] := by
  cases g with
  | unknown => rw [Check.checkExprAt.eq_def] at hc; simp at hc
  | failure _ => rw [Check.checkExprAt.eq_def] at hc; simp at hc
  | node r hh cs =>
    rw [Check.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨_, hc'⟩ := hc
    cases r
    all_goals first | (simp at hc'; done) | (simp [dictValueSig] at hc'; done) | skip
    all_goals first
      | (match cs with
          | [] =>
            simp only at hc'
            split at hc'
            · rename_i cd hcd
              simp only [Check.allChecks, Bool.and_eq_true, Check.resultEq, decide_eq_true_eq] at hc'
              exact ⟨cd, hcd, ((CheckCompare.rawTyEq_spec (by simpa [Ty.Support] using hus) ha).mp hc'.1.1).symm,
                hc'.2.1.1, hc'.2.1.2⟩
            · simp at hc'
          | _ :: _ => simp at hc')
      | (match cs with
          | [g'] =>
            exfalso
            simp only [Check.Guide.reflectPeel] at hp
            have h1 := Check.Guide.reflectPeel_sizeOf g'
            rw [hp] at h1
            simp only [Check.Guide.node.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec] at h1
            omega
          | [] => simp at hc'
          | _ :: _ :: _ => simp at hc')

private theorem guideSupport_single_null {s : List Atom} {r : Check.Rule} {h : Check.Hints} {g' : Check.Guide}
    (hs : (Check.Guide.node r h [g']).Support s) : h.Support s ∧ g'.Support s := by
  simp only [Check.Guide.Support, Check.GuidesSupport] at hs
  exact ⟨hs.1, hs.2.1⟩

/-- 引数の無い構成子の式の数学の読みの検査が通れば、引数の無い構成子の値は、型引数を代入した検査の型の数学の意味を
満たす。構成子の表は入力の宣言の表（`cons = q.D.core.cons`）である。 -/
theorem Check.checkExprAt_nullCon_mathValue {cons : ConName → Option ConDecl} {c : ConName} {us : List Ty}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path' : List Nat} (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (hcons : cons = q.D.core.cons) (hus : Ty.SupportList (· ∈ q.formation.atoms) us)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    (g : Check.Guide) → (a : Ty) → (ε : Eff) → a.Support (· ∈ q.formation.atoms) →
    g.Support q.formation.atoms → Check.checkExprAt q rows Δ C Γ Φ R p path' (.nullCon c us) a ε g = true →
    MathMeaning cons ι ηΓ (a.subst ts []) (some (.dataValue c []))
  | g, a, ε, ha, hg, hc => by
    rcases Check.Guide.reflectPeel_cases g with he | ⟨r, h, g', hr', hgeq, he⟩
    · obtain ⟨cd, hcd, rfl, hn, hargs⟩ := Check.checkExprAt_nullCon_peeled_data he ha hus hc
      rw [Ty.subst_data_map]
      have := MathMeaning.dataValue_interpret (cons := cons) (ι := ι) (η := ηΓ) (ts := us.map (·.subst ts [])) (xs := [])
        ι ηΓ (by rw [hcons]; exact hcd) rfl (by rw [List.length_map]; exact hn.symm) (by simp [hargs])
        (by simp [hargs, interpretSlots]; exact .nil)
      simpa [Term.interpret, interpretSlots] using this
    · rw [hgeq] at hc hg
      obtain ⟨hh, hg'⟩ := guideSupport_single_null hg
      rcases hr' with rfl | rfl | rfl
      · rw [Check.checkExprAt.eq_def] at hc
        simp only [Bool.and_eq_true, Check.allChecks] at hc
        obtain ⟨_, hc⟩ := hc
        split at hc
        · rename_i v hv
          split at hc
          · rename_i t s ht hs
            simp only [Bool.and_eq_true] at hc
            have hv' : v = .con c us [] := by simpa [Expr.valueOf?] using hv.symm
            subst hv'
            have ht' : t = .dataValue c [] := by simpa [Val.toTerm?, Val.toTermSlots] using ht.symm
            subst ht'
            have heq := (CheckCompare.rawTyEq_spec
              (show (Ty.refined (h.ty 0) (h.pred 0)).Support (· ∈ q.formation.atoms) from hh.ty 0) ha).mp hc.1
            subst heq
            have ih := Check.checkExprAt_nullCon_mathValue hr hD hcons hus hη hΦ g' (h.ty 0) ε (hh.ty 0) hg' hc.2.1
            have hpf := hc.2.2.2.1
            rw [hr] at hpf
            have hgoal := LogicCertificate.checkAt_math_holds_subst hpf hη hΦ
            rw [Pred.interpret_open] at hgoal
            simp only [Term.interpret, interpretSlots] at hgoal
            exact MathMeaning.subst_refined_iff.mpr ⟨ih, (Pred.interpret_conjuncts _ _).mp hgoal⟩
          · simp at hc
        · simp at hc
      · obtain ⟨hc', htr⟩ := Check.checkExprAt_sub_math hr hD ha hh hc hη hΦ
        exact htr _ (Check.checkExprAt_nullCon_mathValue hr hD hcons hus hη hΦ g' (h.ty 0) (h.eff 0) (hh.ty 0) hg' hc')
      · rw [Check.checkExprAt.eq_def] at hc
        simp at hc
termination_by g => sizeOf g
decreasing_by
  all_goals simp_wf
  all_goals subst hgeq
  all_goals (try simp)
  all_goals (try omega)

/-- 引数の無い構成子（`E_NullCon`）: 検査が通り写しが作れれば、場合の列は、型引数を代入した検査の型の数学の意味を満たす。
構成子の表を入力の宣言の表に取り（`hcons`）、型引数の支持（`Check.ExprSupport`。写しの型付けの言明と同じ前提）を置く。 -/
theorem Expr.MathMeaningAtIn.nullCon {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {c : ConName} {us : List Ty} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : cons = q.D.core.cons)
    (hes : Check.ExprSupport q (.nullCon c us))
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.nullCon c us) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path' g a ε o ha hg hc ho _ _
  have hm := Check.checkExprAt_nullCon_mathValue hr hD hcons hes hη hΦ g a ε ha hg hc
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

end


/-! ## 腕の前の名前

写しの義務の条件 `Obs` を言明に置く前の腕の名前。中身は `MathMeaningAtIn` の腕と同じ定理である。 -/

theorem Expr.MathMeaningAt.ite : type_of% @Expr.MathMeaningAtIn.ite := @Expr.MathMeaningAtIn.ite
theorem Expr.MathMeaningAt.and : type_of% @Expr.MathMeaningAtIn.and := @Expr.MathMeaningAtIn.and
theorem Expr.MathMeaningAt.not : type_of% @Expr.MathMeaningAtIn.not := @Expr.MathMeaningAtIn.not
theorem Expr.MathMeaningAt.returnE : type_of% @Expr.MathMeaningAtIn.returnE := @Expr.MathMeaningAtIn.returnE
theorem Expr.MathMeaningAt.block : type_of% @Expr.MathMeaningAtIn.block := @Expr.MathMeaningAtIn.block
theorem Block.MathMeaningAt.last : type_of% @Block.MathMeaningAtIn.last := @Block.MathMeaningAtIn.last
theorem Block.MathMeaningAt.bind : type_of% @Block.MathMeaningAtIn.bind := @Block.MathMeaningAtIn.bind
theorem Block.MathMeaningAt.discard : type_of% @Block.MathMeaningAtIn.discard := @Block.MathMeaningAtIn.discard
theorem Block.MathMeaningAt.empty : type_of% @Block.MathMeaningAtIn.empty := @Block.MathMeaningAtIn.empty
theorem Block.MathMeaningAt.lastBind : type_of% @Block.MathMeaningAtIn.lastBind := @Block.MathMeaningAtIn.lastBind
theorem Block.MathMeaningAt.lastDiscard : type_of% @Block.MathMeaningAtIn.lastDiscard := @Block.MathMeaningAtIn.lastDiscard
theorem Expr.MathMeaningAt.constE : type_of% @Expr.MathMeaningAtIn.constE := @Expr.MathMeaningAtIn.constE
theorem Expr.MathMeaningAt.local : type_of% @Expr.MathMeaningAtIn.local := @Expr.MathMeaningAtIn.local
theorem Expr.MathMeaningAt.elseIf : type_of% @Expr.MathMeaningAtIn.elseIf := @Expr.MathMeaningAtIn.elseIf
theorem Expr.MathMeaningAt.ifOnly : type_of% @Expr.MathMeaningAtIn.ifOnly := @Expr.MathMeaningAtIn.ifOnly
theorem Block.MathMeaningAt.seq : type_of% @Block.MathMeaningAtIn.seq := @Block.MathMeaningAtIn.seq
theorem Expr.MathMeaningAt.or : type_of% @Expr.MathMeaningAtIn.or := @Expr.MathMeaningAtIn.or
theorem Expr.MathMeaningAt.leaf : type_of% @Expr.MathMeaningAtIn.leaf := @Expr.MathMeaningAtIn.leaf
theorem Expr.MathMeaningAt.nullCon : type_of% @Expr.MathMeaningAtIn.nullCon := @Expr.MathMeaningAtIn.nullCon

end Benitoite.Release.Refinement.Surface
