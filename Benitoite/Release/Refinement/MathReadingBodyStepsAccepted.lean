import Benitoite.Release.Refinement.MathReadingBodyStepsEntry

/-! # 本体の帰納法の段: 実入口の検査の成功からの本体の意味

変性の妥当性・幅を広げる変換・完成した組込みの表の事実と、実入口の検査の成功からの本体の意味の定理を置く。 -/

namespace Benitoite.Release.Refinement.Surface

/-- 変性の妥当性の出どころ（プログラムの検査）: 準備が恒等で、プログラムの検査が成功し、入力が健全で、一覧が完全で、入力の
宣言の表が利用者の宣言を広げれば、プログラムの型の宣言は変性の妥当性を満たす。 -/
theorem Program.varianceValid_of_checkProgram {q : Check.Input} {p : Program}
    (hid : CheckPreparation.prepare q p = ⟨q, p⟩) (hc : CheckTables.checkProgram q p = .ok ())
    (hq : q.Sound) (hn : CheckTables.NamesComplete q p) (hext : CheckTables.Extends q.D p.declarations) :
    p.declarations.core.VarianceValid := by
  have hv := CheckVariance.check_sound hq.formation hn.dataNames hn.ctorNames (Program.checkProgram_parts hid hc).1
  rw [hext.2.2.1] at hv
  exact hv

/-- 入力の宣言の表が利用者の宣言を広げれば、構成子の表は同じである。 -/
theorem CheckTables.Extends.cons_eq {q : Check.Input} {p : Program} (hext : CheckTables.Extends q.D p.declarations) :
    q.D.cons = p.cons :=
  congrArg Refinement.Program.cons hext.2.2.1

/-- 幅を広げる変換の宣言の形の出どころ: 入力の宣言の表が核のプログラム `P` で実現され（`Declarations.Realizes`）、`P` が
標準の合成プログラムを含めば（`StandardModel.Includes`）、幅を広げる変換の名前の宣言は標準の本体の署名を持ち、形の判定
`reflectWidenDeclOk` に通る。 -/
theorem reflectWidenDeclOk_of_realizes {q : Check.Input} {P : Refinement.Program}
    {externals : List (ExternalKey × ExternalDecl)} (hR : q.D.Realizes P) (hI : StandardModel.Includes externals P) :
    ∀ g, g ∈ reflectWideningNames → ∀ fd, q.D.funs g = some fd → reflectWidenDeclOk fd = true := by
  intro g hg fd hfd
  simp only [reflectWideningNames, List.mem_singleton] at hg
  subst hg
  obtain ⟨d, hd, -, -, -, hp, hr, -⟩ := hR.funs _ fd hfd
  have hstd := hI.extends_.defs _ _ (StandardModel.body_lookup externals .b068)
  have hkey : StandardModel.Body.b068.key = StandardAliasBodies.API.UnsignedInteger8_toInteger.name := rfl
  rw [hkey, hd] at hstd
  cases hstd
  unfold reflectWidenDeclOk
  rw [← hp, ← hr]
  decide

/-- 完成した表は、合成表に署名を持つ名前に、合成表の署名と許容の欄だけが違う署名を置く。 -/
theorem StandardModel.complete_sig_of_base {L : StandardModel.NameLists} (hL : L.WF) {P : Refinement.Program}
    (T : StandardModel.DataTable P) (A : StandardModel.AssumedTable) {b : PrimName} {s : PrimSig}
    (hb : StandardModel.baseBuiltins.sig b = some s) :
    ∃ f, (StandardModel.complete L T A).sig b = some {s with admits := f} := by
  have hc : b ∈ L.composed := hL.composedAll b (by rw [hb]; rfl)
  have hb' : (StandardModel.primitive b).map StandardModel.Primitive.signature = some s := hb
  obtain ⟨row, hrow, hs⟩ := Option.map_eq_some_iff.mp hb'
  have hsig : (StandardModel.complete L T A).sig b = some (row.signatureWith T.sat) := by
    simp only [StandardModel.complete, ExternalModel.builtins, StandardModel.completeBase, hc, ite_true,
      StandardModel.DataTable.base, StandardModel.baseBuiltinsFor, hrow, Option.map_some]
  rw [hsig, StandardModel.Primitive.signatureWith_eq, hs]
  exact ⟨_, rfl⟩

/-- 写しの扱う組込みの名前は、標準の表に署名を持つ。 -/
theorem reflectPrim_base_sig {b : PrimName} {slot : SortSlot} (hslot : reflectPrimResultSlot b = some slot) :
    ∃ s, StandardModel.baseBuiltins.sig b = some s ∧ reflectPrimRetOk b s = true ∧ s.ret.reflectSlot = slot := by
  have hm := ScopeSignatures.lookup_mem hslot
  have hr := standard_reflectPrimRet (StandardModel.program []) (b, slot) hm
  have ht := standard_reflectPrimResultSlots (StandardModel.program []) (b, slot) hm
  change (StandardModel.baseBuiltins.sig b).map (reflectPrimRetOk b) = some true at hr
  change (StandardModel.baseBuiltins.sig b).map (fun s => s.ret.reflectSlot) = some slot at ht
  obtain ⟨s, hs, hok⟩ := Option.map_eq_some_iff.mp hr
  rw [hs] at ht
  exact ⟨s, hs, hok, Option.some.inj ht⟩

/-- 完成した表の、写しの扱う組込みの署名の結果の sort。 -/
theorem ReflectPrimTableAgree.complete {L : StandardModel.NameLists} (hL : L.WF) {P : Refinement.Program}
    (T : StandardModel.DataTable P) (A : StandardModel.AssumedTable) :
    ReflectPrimTableAgree (StandardModel.complete L T A) := by
  intro b slot sg hslot hsg
  obtain ⟨s, hs, _, hret⟩ := reflectPrim_base_sig hslot
  obtain ⟨f, hf⟩ := StandardModel.complete_sig_of_base hL T A hs
  rw [hf] at hsg
  cases hsg
  exact hret

/-- 完成した表の、写しの扱う組込みの署名は判定を通る。 -/
theorem ReflectPrimRetAgree.complete {L : StandardModel.NameLists} (hL : L.WF) {P : Refinement.Program}
    (T : StandardModel.DataTable P) (A : StandardModel.AssumedTable) :
    ReflectPrimRetAgree (StandardModel.complete L T A) := by
  intro b slot sg hslot hsg
  obtain ⟨s, hs, hok, _⟩ := reflectPrim_base_sig hslot
  obtain ⟨f, hf⟩ := StandardModel.complete_sig_of_base hL T A hs
  rw [hf] at hsg
  cases hsg
  exact hok

/-- 完成した表は、写しの扱う組込みの名前の全てに署名を持つ。 -/
theorem StandardModel.complete_reflectPrim_sig {L : StandardModel.NameLists} (hL : L.WF) {P : Refinement.Program}
    (T : StandardModel.DataTable P) (A : StandardModel.AssumedTable) :
    ∀ b ∈ reflectPrimNames, ∃ sg, (StandardModel.complete L T A).sig b = some sg := by
  intro b hb
  have hall : ∀ b ∈ reflectPrimNames, (reflectPrimResultSlot b).isSome = true := by decide
  obtain ⟨slot, hslot⟩ := Option.isSome_iff_exists.mp (hall b hb)
  obtain ⟨s, hs, _, _⟩ := reflectPrim_base_sig hslot
  obtain ⟨f, hf⟩ := StandardModel.complete_sig_of_base hL T A hs
  exact ⟨_, hf⟩

/-- 本体の意味の実入口の形（組込みの表と演算子の表の対応を前提に置く形）: 実入口 `CheckAccept.checkProgramAccepted` が
成功し、準備が恒等で、型付けの健全の前提、写しの環境と型付けの入力の対応の前提（組込みの表の対応 `hprim`・`hpr`・`hpsig`、
演算子の表の対応 `hops`・`hopr`・`hstr`）、構文の整形式、停止の義務の意味、入力の宣言の表の実現と標準の合成プログラムの
包含と、残りの前提（範囲を持たない閉じた本体）を満たせば、実入口の定義の表は本体の意味を満たす。対応の前提は、型付けの
安全の実入口の定理（`CheckAccept.checkProgramAccepted_reflectDefs_safe` の `hprim`・`hops`）と同じ形で、正規名の入口の
準備が照らした事実（`prepareCanonical_reflectPrim` などの準備の補題）から出る。 -/
theorem Program.reflectDefs_bodyMeaning_of_accepted_agree {q : Check.Input} {A : CheckAccept.AcceptInput} {p : Program}
    (h : CheckAccept.checkProgramAccepted q A p = .ok ())
    (hid : CheckPreparation.prepare q p = ⟨q, p⟩)
    (hq : q.Sound) (hn : CheckTables.NamesComplete q p)
    (hds : ∀ n d, p.defs n = some d → CheckDeclarations.DefSupport q d)
    (hclosed : ∀ f r dd, (p.reflectDefs q).lookup f = some r → p.defs f = some dd →
      dd.rangeParams = [] ∧ RangeClauseSource.block dd.body = false)
    (hext : CheckTables.Extends q.D p.declarations)
    (hlook : ∀ g x, p.lookupFun Def.toFunDecl (@accessorDecl) testerDecl g = some x → q.D.funs g = some x)
    (hwiden : ∀ g, g ∈ reflectWideningNames → p.reflectFunKind g = none →
      ∀ d' : FunDecl, q.D.funs g = some d' → d'.ret.reflectSlot = .fixed .integer)
    (hprim : ReflectPrimInputsAgree q) (hpr : ReflectPrimRetInputsAgree q)
    (hpsig : ∀ b ∈ reflectPrimNames, ∃ sg, q.B.sig b = some sg)
    (hops : ReflectOpInputsAgree q) (hopr : ReflectOpRetInputsAgree q) (hstr : ReflectStrAddInputsAgree q)
    (hdec : (p.reflectDefs q).ObligationsDecrease p.cons)
    {P : Refinement.Program} {externals : List (ExternalKey × ExternalDecl)} (hR : q.D.Realizes P)
    (hI : StandardModel.Includes externals P)
    (hwf : p.WellFormed) :
    (p.reflectDefs q).BodyMeaning p.cons := by
  have hc := (CheckAccept.checkProgramAccepted_ok h).1
  have hcons := hext.cons_eq
  have hcons0 : p.cons = q.D.core.cons := hcons.symm
  have hread : ConsFieldsReadable p.cons := by
    rw [hcons0]; exact (Program.consFacts_of_checkProgram hid hc hq hn).1
  have hv := Program.varianceValid_of_checkProgram hid hc hq hn hext
  have hkinds :=
    Program.reflectKinds_of_checkProgram hc hn.ctorNames hcons (CheckAccept.checkProgramAccepted_reflect_entry h)
  have hwdq : ∀ g, (ReflectEnv.ofProgramWithWidening p).widening g = true →
      ∀ fd, q.D.funs g = some fd → reflectWidenDeclOk fd = true := by
    intro g hw
    simp only [ReflectEnv.ofProgramWithWidening, ReflectEnv.ofProgram, List.contains_iff_mem, List.mem_filter] at hw
    exact reflectWidenDeclOk_of_realizes hR hI g hw.1
  exact Program.reflectDefs_bodyMeaning_of_frame hread hcons0 hid hc hq hn hds
    (Bool.and_eq_true_iff.mp (CheckAccept.checkProgramAccepted_reflect_entry h)).2 hclosed
    (fun _ ts _ _ _ _ _ hl hd _ _ hlen hw ho hargs hrefs IH =>
      ⟨_, MathStepHyps.ofFrame_checkProgram_all hid hq hcons0 rfl hread hv hcons hlook hwiden hprim hops hkinds hopr
        hpr hstr hpsig hl hd
        (MathFunClass.ofProgram_checkProgram_all hid hc hq hn hds hext (CheckAccept.checkProgramAccepted_reflect_table h)
          hcons0 hcons hlook hwiden hprim hops hkinds hl hd hdec (Program.reflectDefs_evalGuardOk q p) hlen hw ho hargs
          hrefs IH rfl rfl rfl rfl (fun _ _ => rfl) rfl hwdq rfl hwf
          (fun _ hg => Program.reflectAccessorOf_of_accessor hwf hg) (Program.accessorDeclFacts_of_wellFormed hq hext hwf)),
        fun _ h => h⟩)

/-- 本体の意味の実入口の形: 実入口 `CheckAccept.checkProgramAccepted` が成功し、準備が恒等で、型付けの健全の前提
（入力の健全、一覧の完全、定義の支持、宣言の表の広げ）、写しの環境と型付けの入力の対応の前提、構文の整形式、停止の義務の
意味、入力の宣言の表の実現と標準の合成プログラムの包含（`Declarations.Realizes`・`StandardModel.Includes`）、入力の組込みの
表が標準の完成表であること（`StandardModel.complete`）と、残りの前提
（範囲を持たない閉じた本体）を満たせば、実入口の定義の表は本体の意味を満たす。プログラムの検査、網羅の検査、表の検査は実入口
の成功から、変性の妥当性と構成子の表の一致は検査と宣言の表の広げから、結果の型と構成子の欄の型が最上位の適用を持たない
ことは検査から、評価の guard の条件は行の作り方から、欄の参照の事実は構文の整形式と入力の健全から、幅を広げる変換の宣言の
形は実現と包含から、写しの扱う組込みの署名の在ることと形は完成表から出る。幅を広げる変換の宣言の在ることと、data の型の構成子の一覧の完全は前提に置かない（呼出しの検査が
通れば宣言があり、record の更新の構成子の一意は検査の網羅の判定から出る）。 -/
theorem Program.reflectDefs_bodyMeaning_of_accepted {q : Check.Input} {A : CheckAccept.AcceptInput} {p : Program}
    (h : CheckAccept.checkProgramAccepted q A p = .ok ())
    (hid : CheckPreparation.prepare q p = ⟨q, p⟩)
    (hq : q.Sound) (hn : CheckTables.NamesComplete q p)
    (hds : ∀ n d, p.defs n = some d → CheckDeclarations.DefSupport q d)
    (hclosed : ∀ f r dd, (p.reflectDefs q).lookup f = some r → p.defs f = some dd →
      dd.rangeParams = [] ∧ RangeClauseSource.block dd.body = false)
    (hext : CheckTables.Extends q.D p.declarations)
    (hlook : ∀ g x, p.lookupFun Def.toFunDecl (@accessorDecl) testerDecl g = some x → q.D.funs g = some x)
    (hwiden : ∀ g, g ∈ reflectWideningNames → p.reflectFunKind g = none →
      ∀ d' : FunDecl, q.D.funs g = some d' → d'.ret.reflectSlot = .fixed .integer)
    (hops : ReflectOpInputsAgree q) (hopr : ReflectOpRetInputsAgree q) (hstr : ReflectStrAddInputsAgree q)
    (hdec : (p.reflectDefs q).ObligationsDecrease p.cons)
    {P : Refinement.Program} {externals : List (ExternalKey × ExternalDecl)} (hR : q.D.Realizes P)
    (hI : StandardModel.Includes externals P)
    {L : StandardModel.NameLists} (hL : L.WF) {P' : Refinement.Program} (T : StandardModel.DataTable P')
    {A' : StandardModel.AssumedTable} (hB : q.B = StandardModel.complete L T A')
    (hwf : p.WellFormed) :
    (p.reflectDefs q).BodyMeaning p.cons := by
  have hprim : ReflectPrimInputsAgree q := by
    show ReflectPrimTableAgree q.B
    rw [hB]; exact ReflectPrimTableAgree.complete hL T A'
  have hpr : ReflectPrimRetInputsAgree q := by
    show ReflectPrimRetAgree q.B
    rw [hB]; exact ReflectPrimRetAgree.complete hL T A'
  have hpsig : ∀ b ∈ reflectPrimNames, ∃ sg, q.B.sig b = some sg := by
    rw [hB]; exact StandardModel.complete_reflectPrim_sig hL T A'
  exact Program.reflectDefs_bodyMeaning_of_accepted_agree h hid hq hn hds hclosed hext hlook hwiden hprim hpr hpsig
    hops hopr hstr hdec hR hI hwf

end Benitoite.Release.Refinement.Surface
