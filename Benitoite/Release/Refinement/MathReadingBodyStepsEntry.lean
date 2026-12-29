import Benitoite.Release.Refinement.MathReadingBodyStepsClassify

/-! # 本体の帰納法の段: 入口の文脈で段からブロックの言明を出す

入口の文脈の本体のブロックの言明と、段・枠・プログラムの検査からの本体の意味の定理を置く。 -/

namespace Benitoite.Release.Refinement.Surface

section
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}
  {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv} {rows : List Bool} {C : TypeCtx}
  {Rf : ReflectEnv} {Ok : Check.Input → ReflectTermEnv → Prop}

/-! ## 入口の文脈で段からブロックの言明を出す

本体の入口の文脈（仮引数の型を順に足した文脈、事実の列と経路は空、末尾の位置、局所の環境は `Program.reflectTermEnv`）で、
帰納法の前提（`MathStepHyps`）と、`Ok` が入口の入力と環境で成り立つことから、本体のブロックの言明を出す。局所の環境の
呼出しの条件は `Program.reflectTermEnv_localsCallsAll` が与える。 -/

/-- 入口の文脈の本体のブロックの言明（段から）。 -/
theorem Block.mathMeaning_entry_of_steps {S : List FunName} (H : MathStepHyps Obs cons ι ts η Q B rows C Rf Ok S)
    {b : Block} (hS : b.reflectUses.funs ⊆ S) {q : Check.Input} {Δ : BuilderCtx} {Γ : Ctx} {R : Option Ty}
    {E : ReflectTermEnv} {ηΓ : ObservationEnvModel} (hs : Check.BlockSupport q b) (ho : b.reflectOk Rf true = true)
    (hok : Ok q E) (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) (hret : ∀ r, R = some r → r.Support (· ∈ q.formation.atoms))
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hL : E.MathLocals ι η ηΓ Γ)
    (hcalls : E.LocalsCallsAll ι η Q []) :
    Block.MathMeaningAtIn Obs cons ι ts η Q B b q rows Δ C Γ [] R .tail E [] ηΓ :=
  Block.mathInv_of_steps H b hS q Δ Γ [] R .tail E [] ηΓ hs (by simpa using ho)
    ⟨hok, hr, hD, hctx, hret, hη, by simp, hL, hcalls, by simp⟩

end


/-- `Program.reflectDefsWith_bodyMeaning_of_entry` の、入口の前提が再検査の入力について述語 `P` を添え、ブロックの言明が
`P` を満たす入力でだけ求められる形。`P` を真にすれば元の形になる。 -/
theorem Program.reflectDefsWith_bodyMeaning_of_entryAt {formation : CheckFormation.Input}
    {guideOf : FunName → Option Check.Guide} {p : Program} {U : ReflectUniverse} {R : ReflectEnv}
    {choice : FunName → Option DefaultMeasureChoice} {cons : ConName → Option ConDecl}
    {P : FunName → Check.Input → Prop} (hread : ConsFieldsReadable cons)
    (hentry : ∀ f r dd g, (p.reflectDefsWith formation guideOf U R choice).lookup f = some r → p.defs f = some dd →
      guideOf f = some g → ∃ (q : Check.Input) (path : List Nat), P f q ∧ Def.ReflectRechecked q path dd g ∧
        dd.params.length ≤ dd.names.length ∧
        dd.ret.Support (· ∈ (CheckDeclarations.definitionInput q dd).formation.atoms) ∧
        g.Support (CheckDeclarations.definitionInput q dd).formation.atoms ∧
        dd.body.reflectCoveredWith (CheckDeclarations.definitionInput q dd) g = true)
    (hblock : ∀ f ts os r dd g q path, (p.reflectDefsWith formation guideOf U R choice).lookup f = some r →
      p.defs f = some dd → guideOf f = some g → P f q → Def.ReflectRechecked q path dd g →
      ts.length = r.tparams → (∀ t ∈ ts, t.WF 0 0 0) → (∀ t ∈ ts, t.Ordinary) →
      MathArgs cons ((p.reflectDefsWith formation guideOf U R choice).standardModel.withTypeArgs (Ty.typeArgSorts ts))
        (r.params.map (·.subst ts [])) os →
      (∀ x ∈ r.argumentRefinements,
        x.interpret ((p.reflectDefsWith formation guideOf U R choice).standardModel.withTypeArgs (Ty.typeArgSorts ts))
          (ObservationEnvModel.ofArgs os) = true) →
      (∀ g' ts' os', RankLt ((p.reflectDefsWith formation guideOf U R choice).fuelRank g' (Ty.typeArgSorts ts') os')
          ((p.reflectDefsWith formation guideOf U R choice).fuelRank f (Ty.typeArgSorts ts) os) →
        ((p.reflectDefsWith formation guideOf U R choice).ArgsPre cons
            (p.reflectDefsWith formation guideOf U R choice).standardModel g' ts' os' →
          ∃ N o, (p.reflectDefsWith formation guideOf U R choice).evalFuel N g' (Ty.typeArgSorts ts') os' = some o) ∧
        (p.reflectDefsWith formation guideOf U R choice).ResultHoldsAt cons
          (p.reflectDefsWith formation guideOf U R choice).standardModel g' ts' os') →
      ObservationEnvModel.MathCtxSubst cons
        ((p.reflectDefsWith formation guideOf U R choice).standardModel.withTypeArgs (Ty.typeArgSorts ts)) ts
        (ObservationEnvModel.ofArgs os) (dd.params.foldl Ctx.extend []) →
      (p.reflectTermEnv dd).MathLocals
        ((p.reflectDefsWith formation guideOf U R choice).standardModel.withTypeArgs (Ty.typeArgSorts ts))
        (ObservationEnvModel.ofArgs os) (ObservationEnvModel.ofArgs os) (dd.params.foldl Ctx.extend []) →
      Block.MathMeaningAtIn (fun ob => ob.eraseRanges ∈ r.obligations) cons
        ((p.reflectDefsWith formation guideOf U R choice).standardModel.withTypeArgs (Ty.typeArgSorts ts)) ts
        (ObservationEnvModel.ofArgs os)
        (fun g' s a =>
          (p.reflectDefsWith formation guideOf U R choice).CallArgsPre cons
            ((p.reflectDefsWith formation guideOf U R choice).standardModel.withTypeArgs (Ty.typeArgSorts ts))
            (ObservationEnvModel.ofArgs os) g' s a ∧
          (p.reflectDefsWith formation guideOf U R choice).CallCovered r
            ((p.reflectDefsWith formation guideOf U R choice).standardModel.withTypeArgs (Ty.typeArgSorts ts))
            (ObservationEnvModel.ofArgs os) g' s a)
        (p.reflectBodyEnv formation U f) dd.body (CheckDeclarations.definitionInput q dd)
        (CheckAdmissible.telQ dd.neffs dd.toFunDecl.tel) [] dd.tparams (dd.params.foldl Ctx.extend []) [] (some dd.ret) .tail
        (p.reflectTermEnv dd) [] (ObservationEnvModel.ofArgs os)) :
    (p.reflectDefsWith formation guideOf U R choice).BodyMeaning cons := by
  apply Program.reflectDefsWith_bodyMeaning_of_cases
  intro f ts os r hl hlen hw ho hargs hrefs IH dd g o hd hg hoc
  obtain ⟨q, path, hP, hre, hnl, hsr, hsg, hcov⟩ := hentry f r dd g hl hd hg
  obtain ⟨-, hrow⟩ := Program.reflectDefsWith_lookup_component hl
  obtain ⟨dd', g', o', out, hd', hg', hoc', hobs, -, hob⟩ := Program.reflectDefRow?_body hrow
  rw [hd] at hd'
  cases hd'
  rw [hg] at hg'
  cases hg'
  rw [hoc] at hoc'
  cases hoc'
  obtain ⟨d0, -, -, hd0, -, -, -, hpr, hrr, -⟩ := Program.reflectDefRow?_types hrow
  rw [hd] at hd0
  cases hd0
  obtain ⟨hdict, hobsd⟩ := Program.reflectDefRow?_signature hrow hd
  have hη := ObservationEnvModel.MathCtxSubst.ofArgs_eraseRanges hread hw (ps := dd.params)
    (by rw [← hpr]; exact hargs)
  have hL := Program.reflectTermEnv_mathLocals p dd hobsd
    ((p.reflectDefsWith formation guideOf U R choice).standardModel.withTypeArgs (Ty.typeArgSorts ts))
    (ObservationEnvModel.ofArgs os)
  have hB := hblock f ts os r dd g q path hl hd hg hP hre hlen hw ho hargs hrefs IH hη hL
  have hm := hB (path ++ [1]) g dd.ret dd.eff o hsr hsg (Def.ReflectRechecked.checkBlockAt_foldl hdict hnl hre) hoc
    (fun ob hob' => by
      rw [hob, ReflectSlotOut.observed?_obligations hobs]
      exact List.mem_map.mpr ⟨ob, hob', rfl⟩)
    hcov
  rw [hrr]
  exact (hm.mono_calls (fun _ _ _ h => h.1)).mono (fun v h => (MathMeaning.subst_eraseRanges_iff hread _ _ _).mpr h)

/-- 本体の意味の閉じた経路（段から）: ブロックの言明を、表の各行で、関数の写しの入力（`Program.reflectFunInput`）での
入口の入力と環境で成り立つ `Ok` と使う関数の集まり `S` について帰納法の前提（`MathStepHyps`）が成り立ち、本体の
使う関数が `S` に含まれ、入口の入力が数学の読みで、構成子の運びと文脈・結果の型・本体の有限支持を持つことに置き換える。
入口の前提は `Program.reflectEntry_of_checkProgram_at` から、写しの断片の判定は表の行から（`Program.reflectDefsWith_body_reflectOk`）、文脈の代入と局所の環境の意味は入口の前提から、
局所の環境の呼出しの条件は `Program.reflectTermEnv_localsCallsAll` から出す。 -/
theorem Program.reflectDefs_bodyMeaning_of_steps {q : Check.Input} {p : Program}
    {cons : ConName → Option ConDecl} (hread : ConsFieldsReadable cons)
    (hid : CheckPreparation.prepare q p = ⟨q, p⟩) (hc : CheckTables.checkProgram q p = .ok ())
    (hq : q.Sound) (hn : CheckTables.NamesComplete q p)
    (hds : ∀ n d, p.defs n = some d → CheckDeclarations.DefSupport q d) (hcov : p.reflectCoverageOk q = true)
    (hclosed : ∀ f r dd, (p.reflectDefs q).lookup f = some r → p.defs f = some dd →
      dd.rangeParams = [] ∧ RangeClauseSource.block dd.body = false)
    (hsteps : ∀ f ts os r dd g path, (p.reflectDefs q).lookup f = some r →
      p.defs f = some dd → p.reflectGuideFor? q f = some g → Def.ReflectRechecked (p.reflectFunInput q f) path dd g →
      ts.length = r.tparams → (∀ t ∈ ts, t.WF 0 0 0) → (∀ t ∈ ts, t.Ordinary) →
      MathArgs cons ((p.reflectDefs q).standardModel.withTypeArgs (Ty.typeArgSorts ts))
        (r.params.map (·.subst ts [])) os →
      (∀ x ∈ r.argumentRefinements,
        x.interpret ((p.reflectDefs q).standardModel.withTypeArgs (Ty.typeArgSorts ts))
          (ObservationEnvModel.ofArgs os) = true) →
      (∀ g' ts' os', RankLt ((p.reflectDefs q).fuelRank g' (Ty.typeArgSorts ts') os')
          ((p.reflectDefs q).fuelRank f (Ty.typeArgSorts ts) os) →
        ((p.reflectDefs q).ArgsPre cons (p.reflectDefs q).standardModel g' ts' os' →
          ∃ N o, (p.reflectDefs q).evalFuel N g' (Ty.typeArgSorts ts') os' = some o) ∧
        (p.reflectDefs q).ResultHoldsAt cons (p.reflectDefs q).standardModel g' ts' os') →
      ∃ (Ok : Check.Input → ReflectTermEnv → Prop) (S : List FunName),
        MathStepHyps (fun ob => ob.eraseRanges ∈ r.obligations) cons
          ((p.reflectDefs q).standardModel.withTypeArgs (Ty.typeArgSorts ts)) ts (ObservationEnvModel.ofArgs os)
          (fun g' s a =>
            (p.reflectDefs q).CallArgsPre cons
              ((p.reflectDefs q).standardModel.withTypeArgs (Ty.typeArgSorts ts))
              (ObservationEnvModel.ofArgs os) g' s a ∧
            (p.reflectDefs q).CallCovered r
              ((p.reflectDefs q).standardModel.withTypeArgs (Ty.typeArgSorts ts))
              (ObservationEnvModel.ofArgs os) g' s a)
          (p.reflectBodyEnv q.formation (.ofInput q) f) (CheckAdmissible.telQ dd.neffs dd.toFunDecl.tel) dd.tparams
          (.ofProgramWithWidening p) Ok S ∧
        dd.body.reflectUses.funs ⊆ S ∧ Ok (CheckDeclarations.definitionInput (p.reflectFunInput q f) dd) (p.reflectTermEnv dd) ∧
        (CheckDeclarations.definitionInput (p.reflectFunInput q f) dd).reading = .math ∧
        DataTransport cons ((p.reflectDefs q).standardModel.withTypeArgs (Ty.typeArgSorts ts))
          (CheckDeclarations.definitionInput (p.reflectFunInput q f) dd).D.core ∧
        CheckFormation.CtxSupport (CheckDeclarations.definitionInput (p.reflectFunInput q f) dd).formation.atoms
          (dd.params.foldl Ctx.extend []) ∧
        dd.ret.Support (· ∈ (CheckDeclarations.definitionInput (p.reflectFunInput q f) dd).formation.atoms) ∧
        Check.BlockSupport (CheckDeclarations.definitionInput (p.reflectFunInput q f) dd) dd.body) :
    (p.reflectDefs q).BodyMeaning cons :=
  Program.reflectDefsWith_bodyMeaning_of_entryAt (P := fun f q' => q' = p.reflectFunInput q f) hread
    (fun f r dd g hl hd hg => by
      obtain ⟨path, h⟩ := Program.reflectEntry_of_checkProgram_at hid hc hq hn hds hcov hl hd hg
        (hclosed _ _ _ hl hd).1 (hclosed _ _ _ hl hd).2
      exact ⟨_, path, rfl, h⟩)
    (fun f ts os r dd g q' path hl hd hg hP hre hlen hw ho hargs hrefs IH hη hL => by
      subst hP
      obtain ⟨Ok, S, H, hS, hok, hr, hD, hctx, hret, hs⟩ :=
        hsteps f ts os r dd g path hl hd hg hre hlen hw ho hargs hrefs IH
      exact Block.mathMeaning_entry_of_steps H hS hs (Program.reflectDefsWith_body_reflectOk hl hd) hok hr hD hctx
        (fun _ h => by cases h; exact hret) hη hL (Program.reflectTermEnv_localsCallsAll _ _ _ _ _ _))

/-- 本体の入口の入力の事実の出どころ（プログラムの検査）: 表の行を持つ関数の、関数の写しの入力の定義の入力は、数学の読みで、
構成子の運びを持ち、仮引数の型を順に足した文脈と本体が有限支持を持つ。 -/
theorem Program.reflectEntryInput_of_checkProgram {q : Check.Input} {p : Program} {cons : ConName → Option ConDecl}
    (hid : CheckPreparation.prepare q p = ⟨q, p⟩) (hc : CheckTables.checkProgram q p = .ok ())
    (hq : q.Sound) (hn : CheckTables.NamesComplete q p)
    (hds : ∀ n d, p.defs n = some d → CheckDeclarations.DefSupport q d) (hcons0 : cons = q.D.core.cons)
    {formation : CheckFormation.Input} {guideOf : FunName → Option Check.Guide} {U : ReflectUniverse}
    {R : ReflectEnv} {choice : FunName → Option DefaultMeasureChoice} {f : FunName} {r : LogicDef} {dd : Def}
    (hl : (p.reflectDefsWith formation guideOf U R choice).lookup f = some r) (hd : p.defs f = some dd)
    (ι : SymbolModel) :
    (CheckDeclarations.definitionInput (p.reflectFunInput q f) dd).reading = .math ∧
      DataTransport cons ι (CheckDeclarations.definitionInput (p.reflectFunInput q f) dd).D.core ∧
      CheckFormation.CtxSupport (CheckDeclarations.definitionInput (p.reflectFunInput q f) dd).formation.atoms
        (dd.params.foldl Ctx.extend []) ∧
      Check.BlockSupport (CheckDeclarations.definitionInput (p.reflectFunInput q f) dd) dd.body := by
  have hfi : p.reflectFunInput q f =
      { q with D := q.D.withView (p.functionViews f), proofSteps := q.functionSteps f } := by
    simp only [Program.reflectFunInput, hid]
  obtain ⟨dd', hdd', hdict, hv⟩ := Program.reflectDefsWith_callee_def hl
  rw [hd] at hdd'
  cases hdd'
  have hfacts := Program.callArmFacts_of_checkProgram hid hc hq hn hds hd hdict hv
  have hctx := (telBodyEnd_support _ [] [] (fun _ _ h => by simp at h) hfacts.1).1
  rw [telBodyEnd_signatureTel_nil _ _ _ _ _ hfacts.2.1] at hctx
  obtain ⟨hrs, -⟩ := Program.reflectDefsWith_reflect hl hd
  have hcf := Program.consFacts_of_checkProgram hid hc hq hn
  have hbs := (hds f dd hd).body
  rw [hfi, hcons0]
  refine ⟨?_, hcf.2.2 ι, hctx, ?_⟩
  · simp [CheckDeclarations.definitionInput, Check.defReading, hrs]
  · exact CheckDeclarations.definitionInput_blockSupport.mpr hbs

/-- 本体の意味の閉じた経路（入口の `MathFrame` から）: `Program.reflectDefs_bodyMeaning_of_steps` の `Ok` を入口の
`MathFrame` に取り、入口の入力の事実（`Program.reflectEntryInput_of_checkProgram`）と結果の型の有限支持
（`Program.reflectEntry_of_checkProgram_at`）をプログラムの検査から出す。残る前提は、表の各行の帰納法の前提と、本体の使う
関数が `S` に含まれることだけである。 -/
theorem Program.reflectDefs_bodyMeaning_of_frame {q : Check.Input} {p : Program}
    {cons : ConName → Option ConDecl} (hread : ConsFieldsReadable cons) (hcons0 : cons = q.D.core.cons)
    (hid : CheckPreparation.prepare q p = ⟨q, p⟩) (hc : CheckTables.checkProgram q p = .ok ())
    (hq : q.Sound) (hn : CheckTables.NamesComplete q p)
    (hds : ∀ n d, p.defs n = some d → CheckDeclarations.DefSupport q d) (hcov : p.reflectCoverageOk q = true)
    (hclosed : ∀ f r dd, (p.reflectDefs q).lookup f = some r → p.defs f = some dd →
      dd.rangeParams = [] ∧ RangeClauseSource.block dd.body = false)
    (hsteps : ∀ f ts os r dd g path, (p.reflectDefs q).lookup f = some r →
      p.defs f = some dd → p.reflectGuideFor? q f = some g → Def.ReflectRechecked (p.reflectFunInput q f) path dd g →
      ts.length = r.tparams → (∀ t ∈ ts, t.WF 0 0 0) → (∀ t ∈ ts, t.Ordinary) →
      MathArgs cons ((p.reflectDefs q).standardModel.withTypeArgs (Ty.typeArgSorts ts))
        (r.params.map (·.subst ts [])) os →
      (∀ x ∈ r.argumentRefinements,
        x.interpret ((p.reflectDefs q).standardModel.withTypeArgs (Ty.typeArgSorts ts))
          (ObservationEnvModel.ofArgs os) = true) →
      (∀ g' ts' os', RankLt ((p.reflectDefs q).fuelRank g' (Ty.typeArgSorts ts') os')
          ((p.reflectDefs q).fuelRank f (Ty.typeArgSorts ts) os) →
        ((p.reflectDefs q).ArgsPre cons (p.reflectDefs q).standardModel g' ts' os' →
          ∃ N o, (p.reflectDefs q).evalFuel N g' (Ty.typeArgSorts ts') os' = some o) ∧
        (p.reflectDefs q).ResultHoldsAt cons (p.reflectDefs q).standardModel g' ts' os') →
      ∃ (S : List FunName),
        MathStepHyps (fun ob => ob.eraseRanges ∈ r.obligations) cons
          ((p.reflectDefs q).standardModel.withTypeArgs (Ty.typeArgSorts ts)) ts (ObservationEnvModel.ofArgs os)
          (fun g' s a =>
            (p.reflectDefs q).CallArgsPre cons
              ((p.reflectDefs q).standardModel.withTypeArgs (Ty.typeArgSorts ts))
              (ObservationEnvModel.ofArgs os) g' s a ∧
            (p.reflectDefs q).CallCovered r
              ((p.reflectDefs q).standardModel.withTypeArgs (Ty.typeArgSorts ts))
              (ObservationEnvModel.ofArgs os) g' s a)
          (p.reflectBodyEnv q.formation (.ofInput q) f) (CheckAdmissible.telQ dd.neffs dd.toFunDecl.tel) dd.tparams
          (.ofProgramWithWidening p)
          (MathFrame (CheckDeclarations.definitionInput (p.reflectFunInput q f) dd) (p.reflectTermEnv dd)) S ∧
        dd.body.reflectUses.funs ⊆ S) :
    (p.reflectDefs q).BodyMeaning cons :=
  Program.reflectDefs_bodyMeaning_of_steps hread hid hc hq hn hds hcov hclosed
    (fun f ts os r dd g path hl hd hg hre hlen hw ho hargs hrefs IH => by
      obtain ⟨S, H, hS⟩ := hsteps f ts os r dd g path hl hd hg hre hlen hw ho hargs hrefs IH
      obtain ⟨hr, hD, hctx, hbs⟩ := Program.reflectEntryInput_of_checkProgram hid hc hq hn hds hcons0 hl hd
        ((p.reflectDefs q).standardModel.withTypeArgs (Ty.typeArgSorts ts))
      obtain ⟨-, -, -, hret, -⟩ := Program.reflectEntry_of_checkProgram_at hid hc hq hn hds hcov hl hd hg
        (hclosed _ _ _ hl hd).1 (hclosed _ _ _ hl hd).2
      exact ⟨_, S, H, hS, MathFrame.refl _ _, hr, hD, hctx, hret, hbs⟩)

/-- 本体の意味の閉じた経路（プログラムの検査から）: `Program.reflectDefs_bodyMeaning_of_frame` の帰納法の前提を、
`MathStepHyps.ofFrame_checkProgram` と `MathFunClass.ofProgram_checkProgram` で、プログラムの検査・表の検査・入力の対応の
前提から組む。残る前提は、表の行の事実（停止の義務の減少と評価の見張り）、記号のモデルの二つの事実、幅を広げる変換の
入力の宣言の事実、欄の参照の表が値を持つことと欄の宣言の事実である。 -/
theorem Program.reflectDefs_bodyMeaning_of_program {q : Check.Input} {p : Program}
    {cons : ConName → Option ConDecl} (hread : ConsFieldsReadable cons) (hcons0 : cons = q.D.core.cons)
    (hcp : cons = p.cons)
    (hid : CheckPreparation.prepare q p = ⟨q, p⟩) (hc : CheckTables.checkProgram q p = .ok ())
    (hq : q.Sound) (hn : CheckTables.NamesComplete q p)
    (hds : ∀ n d, p.defs n = some d → CheckDeclarations.DefSupport q d) (hcov : p.reflectCoverageOk q = true)
    (hclosed : ∀ f r dd, (p.reflectDefs q).lookup f = some r → p.defs f = some dd →
      dd.rangeParams = [] ∧ RangeClauseSource.block dd.body = false)
    (hext : CheckTables.Extends q.D p.declarations) (htab : p.reflectTableOk q = true)
    (hv : p.declarations.core.VarianceValid)
    (hctors : ∀ c cd, p.cons c = some cd → c ∈ p.dataConstructors cd.data)
    (hcons : q.D.cons = p.cons)
    (hlook : ∀ g x, p.lookupFun Def.toFunDecl (@accessorDecl) testerDecl g = some x → q.D.funs g = some x)
    (hwiden : ∀ g, g ∈ reflectWideningNames → p.reflectFunKind g = none →
      ∀ d' : FunDecl, q.D.funs g = some d' → d'.ret.reflectSlot = .fixed .integer)
    (hprim : ReflectPrimInputsAgree q) (hops : ReflectOpInputsAgree q)
    (hkinds : (∀ g d', p.defs g = some d' → p.isReflectFun g = true → d'.ret.NoTopApp) ∧
      ∀ c cd, p.cons c = some cd → ∀ a ∈ cd.args, a.NoTopApp)
    (hopr : ReflectOpRetInputsAgree q) (hpr : ReflectPrimRetInputsAgree q) (hstr : ReflectStrAddInputsAgree q)
    (hpsig : ∀ b ∈ reflectPrimNames, ∃ sg, q.B.sig b = some sg)
    (hdec : (p.reflectDefs q).ObligationsDecrease cons) (hev : (p.reflectDefs q).EvalGuardOk)
    (hpar : ∀ (ts : List Ty) τs os,
      ((p.reflectDefs q).standardModel.withTypeArgs (Ty.typeArgSorts ts)).apply (.param 0) τs os = none)
    (hap : ∀ ts : List Ty,
      ((p.reflectDefs q).standardModel.withTypeArgs (Ty.typeArgSorts ts)).apply = (p.reflectDefs q).standardModel.apply)
    (hwdq : ∀ g, (ReflectEnv.ofProgramWithWidening p).widening g = true →
      ∀ fd, q.D.funs g = some fd → reflectWidenDeclOk fd = true)
    (hdeclw : ∀ g, (ReflectEnv.ofProgramWithWidening p).widening g = true → ∃ fd, q.D.funs g = some fd)
    (hwf : p.WellFormed)
    (haoq : ∀ g, (ReflectEnv.ofProgramWithWidening p).accessor g = true →
      ∃ r dn n fa, p.reflectAccessorOf g = some (r, dn, n, fa))
    (hdeclq : ∀ g r dn n fa, p.reflectAccessorOf g = some (r, dn, n, fa) →
      ∀ c cd k cs, q.D.funs g = some (accessorDecl c cd k cs) → q.D.cons c = some cd → cd.args[k]? = some fa →
        fa.WF 0 cd.ntys 0 ∧ fa.RowsIn (· < 0) ∧ (accessorRet c cd k cs).Support (· ∈ q.formation.atoms)) :
    (p.reflectDefs q).BodyMeaning cons :=
  Program.reflectDefs_bodyMeaning_of_frame hread hcons0 hid hc hq hn hds hcov hclosed
    (fun _ ts _ _ _ _ _ hl hd _ _ hlen hw ho hargs hrefs IH =>
      ⟨_, MathStepHyps.ofFrame_checkProgram hid hq hcons0 hcp hread hv hctors hcons hlook hwiden hprim hops hkinds hopr
        hpr hstr hpsig hl hd
        (MathFunClass.ofProgram_checkProgram hid hc hq hn hds hext htab hcons0 hcons hlook hwiden hprim hops hkinds hl hd
          hdec hev hlen hw ho hargs hrefs IH rfl rfl rfl rfl (hpar ts) (hap ts)
          hwdq hdeclw hcp hwf haoq hdeclq),
        fun _ h => h⟩)

/-- 写しの環境が欄の参照と読む名前は、欄の参照の写しの事実を持つ: 構文の整形式（`Program.WellFormed`）の欄の参照の条件は、
欄のパターンが欄を一つ束縛することを求めるので、欄の番号は構成子の欄の数より小さい。 -/
theorem Program.reflectAccessorOf_of_accessor {p : Program} (hwf : p.WellFormed) {g : FunName}
    (hg : (ReflectEnv.ofProgramWithWidening p).accessor g = true) :
    ∃ r dn n fa, p.reflectAccessorOf g = some (r, dn, n, fa) := by
  have hg' : p.isReflectAccessor g = true := hg
  unfold Program.isReflectAccessor Program.reflectFunKind Program.lookupFun at hg'
  cases hd : p.defs g with
  | some _ => simp [hd] at hg'
  | none =>
    cases ha : p.accessors g with
    | none => cases ht : p.testers g <;> simp [hd, ha, ht] at hg'
    | some ck =>
      obtain ⟨c, k⟩ := ck
      cases hc : p.cons c with
      | none => simp [hd, ha, hc] at hg'
      | some cd =>
        have hok := hwf.accessors g c k ha hd cd hc
        have hk : k < cd.args.length := by
          refine Classical.byContradiction fun hk => ?_
          obtain ⟨field, hpt, -⟩ := hok.2.2.2.2
          have hl := MatchFacts.PatTy.binders_length hpt
          have hb : (accessorPattern c cd.args.length k).binders = 0 := by
            simp only [accessorPattern, Pat.binders]
            apply bindersList_wilds
            intro q hq
            obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
            have hik : i ≠ k := by have := List.mem_range.mp hi; omega
            simp [hik]
          rw [hb] at hl
          simp at hl
        exact ⟨accessorRef c cd k, cd.data, cd.ntys, cd.args[k], by
          simp [Program.reflectAccessorOf, hd, ha, hc, List.getElem?_eq_getElem hk]⟩

/-- 欄の参照の宣言の事実の出どころ: 構文の整形式から欄の型は閉じていて行の変数を持たず、入力の健全から宣言の結果の型は
入力の原子で支持される。 -/
theorem Program.accessorDeclFacts_of_wellFormed {q : Check.Input} {p : Program} (hq : q.Sound)
    (hext : CheckTables.Extends q.D p.declarations) (hwf : p.WellFormed) :
    ∀ g (r : FieldRef) (dn : DataName) (n : Nat) (fa : Ty), p.reflectAccessorOf g = some (r, dn, n, fa) →
      ∀ c cd k cs, q.D.funs g = some (accessorDecl c cd k cs) → q.D.cons c = some cd → cd.args[k]? = some fa →
        fa.WF 0 cd.ntys 0 ∧ fa.RowsIn (· < 0) ∧ (accessorRet c cd k cs).Support (· ∈ q.formation.atoms) := by
  intro g _ _ _ fa _ c cd k cs hfd hcd hk
  have hcd' : p.declarations.core.cons c = some cd := by
    rw [← hext.2.2.1]; exact hcd
  obtain ⟨-, hsc⟩ := hwf.types.cons c cd hcd'
  obtain ⟨⟨hw, hrows, -⟩, -, -⟩ := hsc fa (List.mem_of_getElem? hk)
  exact ⟨hw, hrows, (hq.tables.funs g _ hfd).2.1⟩

end Benitoite.Release.Refinement.Surface
