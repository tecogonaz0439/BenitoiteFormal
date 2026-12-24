import Benitoite.Release.Refinement.Surface.ReflectTypedAll
import Benitoite.Release.Refinement.Surface.ReflectCheckerOpen

/-! # 一つの `@reflect` の関数の本体の写しの安全と結果の sort

閉じた view で検査し、型付けと同じ準備が恒等な入力で、一つの `@reflect` の関数の本体の写し（`Program.reflectBodyOut?`）の
場合の値が安全で、結果の型の位置にあることを示す。

- 初期の環境（`Program.reflectTermEnv`）の局所の列は引数の局所の列（`ReflectTermEnv.paramLocals`）で、引数の表について
  安全であり、型付けの依存列の末尾の文脈と sort の位置が対応する（`ReflectLocalsAgree.params`）。依存列の末尾の結果の型は
  宣言の結果の型である。
- 本体の再検査と検査の支持は `Program.reflectGuideFor?_support_of_identity` から、本体の言明は組み上げのブロックの言明
  （`Block.reflectTyped`）から得る。
- 辞書の引数が無いことと本体の断片の判定は `@reflect` の実入口の検査（`Program.reflectEntryOk_def_ok`）から、引数の名前と
  型の数が等しいことはプログラムの検査（`Program.def_names_length_of_identity`）から、本体の再検査の入力と写しの環境の
  対応は `ReflectInputsAgree.of_program_reflectFunInput` と準備が恒等なこと（`ReflectInputsAgree.of_reflectFunInput_identity`）
  から得る（`Program.reflectBodyOut?_typed_of_entry`）。
- 写しの結果（`ReflectOut`）の全ての場合の guard と項は安全で、項は結果の型の位置にあり、停止の義務も安全である
  （`ReflectOut.SafeAt`、`Program.reflectBodyOut?_safe_of_identity`・`_safe_of_entry`）。
- 範囲の引数を持つか本体が範囲の節を持つ定義（開いた経路で検査する定義）も覆う形は、名前の末尾が `_any` の定理である
  （`Program.reflectBodyOut?_typed_of_identity_any` など）。閉じた経路と開いた経路に分け、開いた経路では、案内と再検査と
  検査の支持を `Program.reflectGuideFor?_support_of_identity_open` から、本体の言明を開いた経路の組み上げ
  （`CheckOpen.block_reflectTyped`）から、再検査の入力と写しの環境の対応を閉じた経路の入力の対応
  （`ReflectInputsAgree.definitionInput_open`）から得る。範囲の引数と節が無いことを仮定に置く定理は、その系である。 -/

namespace Benitoite.Release.Refinement.Surface
open Check

/-- 依存列の末尾の結果の型は、署名の結果の型である。 -/
theorem telBodyEnd_signatureTel_ret : (ns : List String) → (ps : List Ty) → (r : Ty) → (e : Eff) → (Γ : Ctx) →
    (Φ : List Pred) → (telBodyEnd Γ Φ (signatureTel ns ps r e)).2.2.1 = r
  | [], _, _, _, _, _ => by simp [signatureTel, telBodyEnd]
  | _ :: _, [], _, _, _, _ => by simp [signatureTel, telBodyEnd]
  | _ :: ns, a :: ps, r, e, Γ, Φ => by
    simp only [signatureTel, telBodyEnd]
    exact telBodyEnd_signatureTel_ret ns ps r e (Γ.extend a) (Φ.map Pred.lift)

/-- 初期の環境は、引数の表について安全である。 -/
theorem Program.reflectTermEnv_safe (p : Program) (d : Def) :
    (p.reflectTermEnv d).Safe (ReflectTermEnv.paramTable d.params) := by
  intro x hx
  exact ReflectTermEnv.paramLocals_safe d.params hx

/-- 辞書の引数の無い定義の依存列は、引数の名前と型の署名の依存列である。 -/
theorem Def.tel_of_noDicts {d : Def} (h : d.dictParams = []) :
    d.toFunDecl.tel = signatureTel d.names d.params d.ret d.eff := by
  simp [FunDecl.tel, FunDecl.coreNames, FunDecl.coreParams, FunDecl.dictTys, h, internalNames]

/-- 一つの `@reflect` の関数の本体の写しの安全と結果の sort（閉じた経路と開いた経路の両方）: 準備が恒等で、プログラムの
検査が通り、定義 `d`（辞書の引数が無く、名前と引数の数が等しい）の本体が写しの断片にあり、閉じた経路の本体の再検査の入力と
写しの環境が対応すれば、`reflectGuideFor?` の案内で、本体の写しの場合は引数の表について安全で、結果の型の位置にある。
範囲の引数を持つか本体が範囲の節を持つ定義は開いた経路で検査し、その再検査の入力と写しの環境の対応は、閉じた経路の入力の
対応から得る（`ReflectInputsAgree.definitionInput_open`）。 -/
theorem Program.reflectBodyOut?_typed_of_identity_any {q : Check.Input} {p : Program} {f : FunName} {i : Nat} {d : Def}
    {formation : CheckFormation.Input} {U : ReflectUniverse} {Renv : ReflectEnv}
    (hid : CheckPreparation.prepare q p = ⟨q, p⟩) (hc : CheckTables.checkProgram q p = .ok ())
    (hi : q.defs.idxOf? f = some i) (hd : p.defs f = some d)
    (hs : CheckDeclarations.DefSupport q d) (hq : q.formation.Sound q.D.core)
    (hdict : d.dictParams = []) (hlen : d.names.length = d.params.length)
    (hagree : ReflectInputsAgree
      (CheckDeclarations.definitionInput
        { q with D := q.D.withView (p.functionViews f), proofSteps := q.functionSteps f } d)
      (p.reflectBodyEnv formation U f) (p.reflectTermEnv d) Renv)
    (hok : d.body.reflectOk Renv true = true) :
    ∃ g, p.reflectGuideFor? q f = some g ∧ ∀ out, p.reflectBodyOut? formation U f d g = some out →
      ∃ o, d.body.reflectCases? (p.reflectBodyEnv formation U f) (p.reflectTermEnv d) [] g = some o ∧
        ReflectTypedResult (ReflectTermEnv.paramTable d.params) d.ret o ∧ o.observed? = some out := by
  have htel := Def.tel_of_noDicts hdict
  have hV : ReflectVisibleLocalsAgree (telBodyEnd [] [] d.toFunDecl.tel).1 (p.reflectTermEnv d).locals := by
    exact (ReflectLocalsAgree.params p d hdict hlen).visible
  have hret : (telBodyEnd [] [] d.toFunDecl.tel).2.2.1 = d.ret := by
    rw [htel]
    exact telBodyEnd_signatureTel_ret _ _ _ _ _ _
  by_cases hclosed : d.rangeParams = [] ∧ RangeClauseSource.block d.body = false
  · obtain ⟨g, hg, hr, hsup, hbs⟩ :=
      Program.reflectGuideFor?_support_of_identity hid hc hi hd hclosed.1 hclosed.2 hs hq
    refine ⟨g, hg, fun out hout => ?_⟩
    unfold Program.reflectBodyOut? at hout
    split at hout
    · cases hout
    · obtain ⟨o, ho, hobs⟩ := Option.bind_eq_some_iff.mp hout
      refine ⟨o, ho, ?_, hobs⟩
      have h1 := Block.reflectTyped d.body _ _ _ _ _ _ _ _ _ _ _ _ _ _ o hagree hV
        (Program.reflectTermEnv_safe p d) (by simpa using hok) hsup hbs (fun x hx => by cases hx) hr ho
      rw [hret] at h1
      exact h1
  · obtain ⟨g, hg, hr, hsup, hbs⟩ :=
      Program.reflectGuideFor?_support_of_identity_open hid hc hi hd hclosed hs hq
    refine ⟨g, hg, fun out hout => ?_⟩
    unfold Program.reflectBodyOut? at hout
    split at hout
    · cases hout
    · obtain ⟨o, ho, hobs⟩ := Option.bind_eq_some_iff.mp hout
      refine ⟨o, ho, ?_, hobs⟩
      have h1 := CheckOpen.block_reflectTyped d.body _ _ _ _ _ _ _ _ _ _ _ _ _ _ o
        (ReflectInputsAgree.definitionInput_open hagree) hV
        (Program.reflectTermEnv_safe p d) (by simpa using hok) hsup hbs (fun x hx => by cases hx) hr ho
      rw [hret] at h1
      exact h1

/-- 一つの `@reflect` の関数の本体の写しの安全と結果の sort: 準備が恒等で、プログラムの検査が通り、閉じた経路で検査する
定義 `d`（辞書の引数が無く、名前と引数の数が等しく、範囲の引数と節を持たない）の本体が写しの断片にあり、本体の再検査の
入力と写しの環境が対応すれば、`reflectGuideFor?` の案内で、本体の写しの場合は引数の表について安全で、結果の型の位置に
ある。 -/
theorem Program.reflectBodyOut?_typed_of_identity {q : Check.Input} {p : Program} {f : FunName} {i : Nat} {d : Def}
    {formation : CheckFormation.Input} {U : ReflectUniverse} {Renv : ReflectEnv}
    (hid : CheckPreparation.prepare q p = ⟨q, p⟩) (hc : CheckTables.checkProgram q p = .ok ())
    (hi : q.defs.idxOf? f = some i) (hd : p.defs f = some d)
    (hk : d.rangeParams = []) (hb : RangeClauseSource.block d.body = false)
    (hs : CheckDeclarations.DefSupport q d) (hq : q.formation.Sound q.D.core)
    (hdict : d.dictParams = []) (hlen : d.names.length = d.params.length)
    (hagree : ReflectInputsAgree
      (CheckDeclarations.definitionInput
        { q with D := q.D.withView (p.functionViews f), proofSteps := q.functionSteps f } d)
      (p.reflectBodyEnv formation U f) (p.reflectTermEnv d) Renv)
    (hok : d.body.reflectOk Renv true = true) :
    ∃ g, p.reflectGuideFor? q f = some g ∧ ∀ out, p.reflectBodyOut? formation U f d g = some out →
      ∃ o, d.body.reflectCases? (p.reflectBodyEnv formation U f) (p.reflectTermEnv d) [] g = some o ∧
        ReflectTypedResult (ReflectTermEnv.paramTable d.params) d.ret o ∧ o.observed? = some out :=
  (fun _ _ => Program.reflectBodyOut?_typed_of_identity_any hid hc hi hd hs hq hdict hlen hagree hok) hk hb


/-! ## 仮定の出所 -/

/-- 定義の表に入れる条件（`Program.reflectAdmitted`）に通る関数の定義は、署名の条件と本体の断片の判定に通り、辞書の引数を
持たない。 -/
theorem Program.reflectAdmitted_def_ok {p : Program} {U : ReflectUniverse} {R : ReflectEnv}
    {choice : FunName → Option DefaultMeasureChoice} {f : FunName} {d : Def}
    (ha : p.reflectAdmitted U R choice f = true) (hd : p.defs f = some d) :
    d.toFunDecl.reflectSignatureOk U = true ∧ d.dictParams = [] ∧ d.body.reflectOk R true = true := by
  unfold Program.reflectAdmitted at ha
  rw [hd] at ha
  simp only [Bool.and_eq_true] at ha
  have hok : d.reflectOk U R = true := ha.1.1.1.2
  obtain ⟨hsig, hbody⟩ := Bool.and_eq_true_iff.mp hok
  refine ⟨hsig, ?_, hbody⟩
  have hsig' := hsig
  unfold FunDecl.reflectSignatureOk at hsig'
  simp only [Bool.and_eq_true] at hsig'
  exact List.isEmpty_iff.mp hsig'.1.1.1.2

/-- 実入口の `@reflect` の検査（`Program.reflectEntryOk`）が通れば、`reflectNames` の関数の定義は、署名の条件と本体の断片の
判定（実入口の環境 `ReflectEnv.ofProgramWithWidening`）に通り、辞書の引数を持たない。 -/
theorem Program.reflectEntryOk_def_ok {q : Check.Input} {p : Program} {f : FunName} {d : Def}
    (hentry : p.reflectEntryOk q = true) (hf : f ∈ p.reflectNames) (hd : p.defs f = some d) :
    d.toFunDecl.reflectSignatureOk (.ofInput q) = true ∧ d.dictParams = [] ∧
      d.body.reflectOk (.ofProgramWithWidening p) true = true := by
  have hdecl : p.reflectDeclsOk (.ofInput q) (.ofProgramWithWidening p) q.reflectMeasures q.defs = true :=
    (Bool.and_eq_true_iff.mp hentry).1
  have hall := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hdecl).1).2
  exact Program.reflectAdmitted_def_ok (List.all_eq_true.mp hall f hf) hd

private theorem require_ok_body {path : List Nat} {reason : String} {ok : Bool}
    (h : Check.require path reason ok = .ok ()) : ok = true := by
  unfold Check.require at h
  split at h
  · assumption
  · cases h

private theorem bind_ok_body {r s : Check.Result Unit} (h : (r >>= fun _ => s) = .ok ()) :
    r = .ok () ∧ s = .ok () := by
  cases r with
  | error e => cases h
  | ok u => cases u; exact ⟨rfl, h⟩

/-- 辞書の内部名と辞書の型を前に置いた名前と型の列の数が等しければ、定義の引数の名前と型の数は等しい。 -/
private theorem Def.names_length_of_core {d : Def}
    (hn : d.toFunDecl.coreNames.length = d.toFunDecl.coreParams.length) : d.names.length = d.params.length := by
  simp only [FunDecl.coreNames, FunDecl.coreParams, FunDecl.dictTys, internalNames, List.length_append,
    List.length_map, List.length_range] at hn
  omega

/-- 定義の検査が成功すれば、定義の引数の名前と型の数は等しい。閉じた経路の `checkDefWith` と開いた経路の
`CheckOpenDeclarations.checkDef` は、どちらも辞書の内部名と辞書の型を前に置いた名前と型の列について `NamesWF` を
確かめる。 -/
theorem Def.names_length_of_checkDef {q : Check.Input} {path : List Nat} {d : Def}
    (h : CheckDeclarations.checkDef q path d = .ok ()) : d.names.length = d.params.length := by
  by_cases hkb : d.rangeParams = [] ∧ RangeClauseSource.block d.body = false
  · have hw0 := CheckDeclarations.checkDef_ok hkb.1 hkb.2 h
    unfold CheckDeclarations.checkDefWith at hw0
    have hw := require_ok_body hw0
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
    exact Def.names_length_of_core hw.2.1.1
  · have ho : CheckOpenDeclarations.checkDef q path d = .ok () := by
      unfold CheckDeclarations.checkDef at h
      generalize Check.require path "proof step limit must be positive" _ = steps at h
      cases steps with
      | error err => simp only [Except.bind] at h; cases h
      | ok value => simpa only [Except.bind, hkb, ↓reduceIte] using h
    unfold CheckOpenDeclarations.checkDef at ho
    dsimp only at ho
    generalize hguard : Check.require path "function declaration is invalid" _ = guard at ho
    cases guard with
    | error err => simp only [Except.bind] at ho; cases ho
    | ok value =>
      have hw := require_ok_body hguard
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
      exact Def.names_length_of_core hw.2.1.1

/-- 開いた経路の定義の検査（`CheckOpenDeclarations.checkDef`）が成功すれば、定義の引数の名前と型の数は等しい（検査は
辞書の内部名と辞書の型を前に置いた名前と型の列について `NamesWF` を確かめる）。 -/
theorem Def.names_length_of_checkOpenDef {q : Check.Input} {path : List Nat} {d : Def}
    (h : CheckOpenDeclarations.checkDef q path d = .ok ()) : d.names.length = d.params.length := by
  unfold CheckOpenDeclarations.checkDef at h
  dsimp only at h
  generalize hguard : Check.require path "function declaration is invalid" _ = guard at h
  cases guard with
  | error err => simp only [Except.bind] at h; cases h
  | ok value =>
    have hw := require_ok_body hguard
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
    exact Def.names_length_of_core hw.2.1.1

/-- プログラムの検査が成功すれば、準備の後の一覧にある定義の引数の名前と型の数は等しい。 -/
theorem Program.def_names_length_of_checkProgram {q : Check.Input} {p : Program} {f : FunName} {i : Nat} {d : Def}
    (h : CheckTables.checkProgram q p = .ok ())
    (hi : (CheckPreparation.prepare q p).input.defs.idxOf? f = some i)
    (hd : (CheckPreparation.prepare q p).program.defs f = some d) :
    d.names.length = d.params.length := by
  have hp : CheckTables.checkPreparedProgram (CheckPreparation.prepare q p).input
      (CheckPreparation.prepare q p).program = .ok () := h
  unfold CheckTables.checkPreparedProgram at hp
  obtain ⟨_, hp⟩ := bind_ok_body hp
  obtain ⟨_, hp⟩ := bind_ok_body hp
  obtain ⟨hdefs, _⟩ := bind_ok_body hp
  have hc := CheckTables.checkNamed_at _ 0 hdefs f i d hi hd
  exact Def.names_length_of_checkDef hc

/-- 準備が恒等なとき、プログラムの検査が成功すれば、一覧にある定義の引数の名前と型の数は等しい。 -/
theorem Program.def_names_length_of_identity {q : Check.Input} {p : Program} {f : FunName} {i : Nat} {d : Def}
    (hid : CheckPreparation.prepare q p = ⟨q, p⟩) (hc : CheckTables.checkProgram q p = .ok ())
    (hi : q.defs.idxOf? f = some i) (hd : p.defs f = some d) :
    d.names.length = d.params.length :=
  Program.def_names_length_of_checkProgram hc (by rw [hid]; exact hi) (by rw [hid]; exact hd)

/-- 準備が恒等なとき、関数 `f` の検査に使う入力（`Program.reflectFunInput`）は、型付けの入力に関数の view と証明の上限を
入れた入力であり、本体の再検査の入力と写しの環境の対応は、その入力についての対応である。 -/
theorem ReflectInputsAgree.of_reflectFunInput_identity {q : Check.Input} {p : Program} {f : FunName} {d : Def}
    {B : ReflectBodyEnv} {E : ReflectTermEnv} {Renv : ReflectEnv}
    (hid : CheckPreparation.prepare q p = ⟨q, p⟩)
    (h : ReflectInputsAgree (CheckDeclarations.definitionInput (p.reflectFunInput q f) d) B E Renv) :
    ReflectInputsAgree (CheckDeclarations.definitionInput
      { q with D := q.D.withView (p.functionViews f), proofSteps := q.functionSteps f } d) B E Renv := by
  have hq : p.reflectFunInput q f =
      { q with D := q.D.withView (p.functionViews f), proofSteps := q.functionSteps f } := by
    simp only [Program.reflectFunInput, hid]
  rwa [← hq]

/-! ## 実入口の検査からの系 -/

/-- 本体の写しの言明の表層の入口の系: 準備が恒等で、プログラムの検査と `@reflect` の実入口の検査が通り、型付けの入力の宣言の表が
プログラムの構成子の表と関数の検索を持ち（`hcons`・`hlook`）、構成子の一覧が完全で、幅を広げる変換の宣言と写しが扱う
組込みの署名の結果の sort と、写しが扱う演算子の組込みの署名の結果の sort が写しと合えば（`hwiden`・`hprim`・`hops`）、
`reflectNames` の関数（閉じた経路と開いた経路の両方）の本体の写しの場合は、引数の表について安全で、結果の型の位置に
ある。 -/
theorem Program.reflectBodyOut?_typed_of_entry_any {q : Check.Input} {p : Program} {f : FunName} {i : Nat} {d : Def}
    {U : ReflectUniverse}
    (hid : CheckPreparation.prepare q p = ⟨q, p⟩) (hc : CheckTables.checkProgram q p = .ok ())
    (hi : q.defs.idxOf? f = some i) (hd : p.defs f = some d)
    (hs : CheckDeclarations.DefSupport q d) (hq : q.formation.Sound q.D.core)
    (hentry : p.reflectEntryOk q = true) (hf : f ∈ p.reflectNames)
    (hcomplete : CheckVariance.CtorsComplete q.D.core q.ctorNames) (hcons : q.D.cons = p.cons)
    (hlook : ∀ g x, p.lookupFun Def.toFunDecl (@accessorDecl) testerDecl g = some x → q.D.funs g = some x)
    (hwiden : ∀ g, g ∈ reflectWideningNames → p.reflectFunKind g = none →
      ∀ d' : FunDecl, q.D.funs g = some d' → d'.ret.reflectSlot = .fixed .integer)
    (hprim : ReflectPrimInputsAgree q) (hops : ReflectOpInputsAgree q) :
    ∃ g, p.reflectGuideFor? q f = some g ∧ ∀ out, p.reflectBodyOut? q.formation U f d g = some out →
      ∃ o, d.body.reflectCases? (p.reflectBodyEnv q.formation U f) (p.reflectTermEnv d) [] g = some o ∧
        ReflectTypedResult (ReflectTermEnv.paramTable d.params) d.ret o ∧ o.observed? = some out := by
  obtain ⟨_, hdict, hok⟩ := Program.reflectEntryOk_def_ok hentry hf hd
  have hlen := Program.def_names_length_of_identity hid hc hi hd
  have hagree := ReflectInputsAgree.of_reflectFunInput_identity (f := f) (d := d) hid
    (ReflectInputsAgree.of_program_reflectFunInput (U := U) hcons hlook hwiden hprim hops
      (Program.reflectKinds_of_checkProgram hc hcomplete hcons hentry))
  exact Program.reflectBodyOut?_typed_of_identity_any hid hc hi hd hs hq hdict hlen hagree hok

/-- 本体の写しの言明の表層の入口の系（閉じた経路の関数）: `Program.reflectBodyOut?_typed_of_entry_any` の、範囲の引数と
節を持たない定義の場合。 -/
theorem Program.reflectBodyOut?_typed_of_entry {q : Check.Input} {p : Program} {f : FunName} {i : Nat} {d : Def}
    {U : ReflectUniverse}
    (hid : CheckPreparation.prepare q p = ⟨q, p⟩) (hc : CheckTables.checkProgram q p = .ok ())
    (hi : q.defs.idxOf? f = some i) (hd : p.defs f = some d)
    (hk : d.rangeParams = []) (hb : RangeClauseSource.block d.body = false)
    (hs : CheckDeclarations.DefSupport q d) (hq : q.formation.Sound q.D.core)
    (hentry : p.reflectEntryOk q = true) (hf : f ∈ p.reflectNames)
    (hcomplete : CheckVariance.CtorsComplete q.D.core q.ctorNames) (hcons : q.D.cons = p.cons)
    (hlook : ∀ g x, p.lookupFun Def.toFunDecl (@accessorDecl) testerDecl g = some x → q.D.funs g = some x)
    (hwiden : ∀ g, g ∈ reflectWideningNames → p.reflectFunKind g = none →
      ∀ d' : FunDecl, q.D.funs g = some d' → d'.ret.reflectSlot = .fixed .integer)
    (hprim : ReflectPrimInputsAgree q) (hops : ReflectOpInputsAgree q) :
    ∃ g, p.reflectGuideFor? q f = some g ∧ ∀ out, p.reflectBodyOut? q.formation U f d g = some out →
      ∃ o, d.body.reflectCases? (p.reflectBodyEnv q.formation U f) (p.reflectTermEnv d) [] g = some o ∧
        ReflectTypedResult (ReflectTermEnv.paramTable d.params) d.ret o ∧ o.observed? = some out :=
  (fun _ _ => Program.reflectBodyOut?_typed_of_entry_any hid hc hi hd hs hq hentry hf hcomplete hcons hlook hwiden
    hprim hops) hk hb

/-! ## 写しの結果の系 -/

/-- 写しの結果（`ReflectOut`）の条件: 全ての場合の guard と項は型変数の位置の条件を満たし、項は位置 `σ` にあり、場合の型の
位置は `σ` であり、全ての停止の義務は条件を満たす。 -/
def ReflectOut.SafeAt (S : List SortSlot) (σ : SortSlot) (out : ReflectOut) : Prop :=
  (∀ c ∈ out.cases, Pred.TypeArgsSafe S c.1 ∧ c.2.1.TypeArgsSafe S ∧ c.2.1.SlotIn S σ ∧ c.2.2.reflectSlot = σ) ∧
    ∀ ob ∈ out.obligations, MetricObligation.ArgsSafe S ob

private theorem mapM_option_mem {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {l' : List β}, l.mapM f = some l' → ∀ y ∈ l', ∃ x ∈ l, f x = some y
  | [], l', h, y, hy => by
    simp only [List.mapM_nil] at h
    cases h
    cases hy
  | a :: l, l', h, y, hy => by
    rw [List.mapM_cons] at h
    cases hb : f a with
    | none => rw [hb] at h; cases h
    | some b =>
      cases hbs : l.mapM f with
      | none => rw [hb, hbs] at h; cases h
      | some bs =>
        rw [hb, hbs] at h
        have hl : l' = b :: bs := by simpa using h.symm
        subst hl
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨a, List.mem_cons_self, hb⟩
        · obtain ⟨x, hx, hfx⟩ := mapM_option_mem hbs y hy
          exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩

/-- 写しの結果の場合は、写しの中の結果の項を持つ場合であり、停止の義務は写しの中の結果の義務である。 -/
theorem ReflectSlotOut.observed?_mem {o : ReflectSlotOut} {out : ReflectOut} (h : o.observed? = some out) :
    out.obligations = o.obligations ∧ ∀ c ∈ out.cases, ((c.1, some c.2.1, c.2.2) : ReflectSlotCase) ∈ o.cases := by
  unfold ReflectSlotOut.observed? at h
  obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp h
  refine ⟨rfl, fun c hc => ?_⟩
  obtain ⟨⟨g, t, a⟩, hx, hfx⟩ := mapM_option_mem hcs c hc
  cases t with
  | none => cases hfx
  | some t =>
    simp only [Option.map_some, Option.some.injEq] at hfx
    subst hfx
    exact hx

/-- 結果の型が観測を持てば、型付けの性質を持つ写しの中の結果から作った写しの結果は、結果の型の位置について
`ReflectOut.SafeAt` を満たす。 -/
theorem ReflectTypedResult.observed_safeAt {S : List SortSlot} {a : Ty} {o : ReflectSlotOut} {out : ReflectOut}
    (h : ReflectTypedResult S a o) (ha : a.reflectSlot ≠ .unobserved) (ho : o.observed? = some out) :
    out.SafeAt S a.reflectSlot := by
  obtain ⟨hobl, hmem⟩ := ReflectSlotOut.observed?_mem ho
  refine ⟨fun c hc => ?_, fun ob hob => ?_⟩
  · have hc' := hmem c hc
    have hsafe := h.1.1 _ hc'
    have hslot : c.2.2.reflectSlot = a.reflectSlot := by
      have h2 := h.2 _ hc'
      rw [ErasedTy.reflectSlot_erase] at h2
      exact h2 ha
    obtain ⟨hg, ht, hin⟩ := (show Pred.TypeArgsSafe S c.1 ∧ (c.2.1.TypeArgsSafe S ∧ c.2.1.SlotIn S c.2.2.reflectSlot) from
      ⟨hsafe.1, hsafe.2⟩)
    exact ⟨hg, ht, hslot ▸ hin, hslot⟩
  · rw [hobl] at hob
    exact h.1.2 ob hob

/-- 本体の写しの言明の、写しの結果の系（準備が恒等な形、閉じた経路と開いた経路の両方）:
`Program.reflectBodyOut?_typed_of_identity_any` の仮定の下で、本体の写しの結果は結果の型の位置について `ReflectOut.SafeAt`
を満たす。 -/
theorem Program.reflectBodyOut?_safe_of_identity_any {q : Check.Input} {p : Program} {f : FunName} {i : Nat}
    {d : Def} {formation : CheckFormation.Input} {U : ReflectUniverse} {Renv : ReflectEnv}
    (hid : CheckPreparation.prepare q p = ⟨q, p⟩) (hc : CheckTables.checkProgram q p = .ok ())
    (hi : q.defs.idxOf? f = some i) (hd : p.defs f = some d)
    (hs : CheckDeclarations.DefSupport q d) (hq : q.formation.Sound q.D.core)
    (hdict : d.dictParams = []) (hlen : d.names.length = d.params.length)
    (hagree : ReflectInputsAgree
      (CheckDeclarations.definitionInput
        { q with D := q.D.withView (p.functionViews f), proofSteps := q.functionSteps f } d)
      (p.reflectBodyEnv formation U f) (p.reflectTermEnv d) Renv)
    (hok : d.body.reflectOk Renv true = true) :
    ∃ g, p.reflectGuideFor? q f = some g ∧ ∀ out, p.reflectBodyOut? formation U f d g = some out →
      out.SafeAt (ReflectTermEnv.paramTable d.params) d.ret.reflectSlot := by
  obtain ⟨g, hg, h⟩ := Program.reflectBodyOut?_typed_of_identity_any hid hc hi hd hs hq hdict hlen hagree hok
  refine ⟨g, hg, fun out hout => ?_⟩
  obtain ⟨o, _, ht, hobs⟩ := h out hout
  have ha : d.ret.reflectSlot ≠ .unobserved := by
    intro hu
    unfold Program.reflectBodyOut? at hout
    simp [hu] at hout
  exact ht.observed_safeAt ha hobs

/-- 本体の写しの言明の、写しの結果の系（準備が恒等な形）: `Program.reflectBodyOut?_typed_of_identity` の仮定の下で、本体の写しの結果は
結果の型の位置について `ReflectOut.SafeAt` を満たす。 -/
theorem Program.reflectBodyOut?_safe_of_identity {q : Check.Input} {p : Program} {f : FunName} {i : Nat} {d : Def}
    {formation : CheckFormation.Input} {U : ReflectUniverse} {Renv : ReflectEnv}
    (hid : CheckPreparation.prepare q p = ⟨q, p⟩) (hc : CheckTables.checkProgram q p = .ok ())
    (hi : q.defs.idxOf? f = some i) (hd : p.defs f = some d)
    (hk : d.rangeParams = []) (hb : RangeClauseSource.block d.body = false)
    (hs : CheckDeclarations.DefSupport q d) (hq : q.formation.Sound q.D.core)
    (hdict : d.dictParams = []) (hlen : d.names.length = d.params.length)
    (hagree : ReflectInputsAgree
      (CheckDeclarations.definitionInput
        { q with D := q.D.withView (p.functionViews f), proofSteps := q.functionSteps f } d)
      (p.reflectBodyEnv formation U f) (p.reflectTermEnv d) Renv)
    (hok : d.body.reflectOk Renv true = true) :
    ∃ g, p.reflectGuideFor? q f = some g ∧ ∀ out, p.reflectBodyOut? formation U f d g = some out →
      out.SafeAt (ReflectTermEnv.paramTable d.params) d.ret.reflectSlot :=
  (fun _ _ => Program.reflectBodyOut?_safe_of_identity_any hid hc hi hd hs hq hdict hlen hagree hok) hk hb

/-- 本体の写しの言明の、写しの結果の系（表層の入口、閉じた経路と開いた経路の両方）:
`Program.reflectBodyOut?_typed_of_entry_any` の仮定の下で、本体の写しの結果は結果の型の位置について `ReflectOut.SafeAt` を
満たす。 -/
theorem Program.reflectBodyOut?_safe_of_entry_any {q : Check.Input} {p : Program} {f : FunName} {i : Nat} {d : Def}
    {U : ReflectUniverse}
    (hid : CheckPreparation.prepare q p = ⟨q, p⟩) (hc : CheckTables.checkProgram q p = .ok ())
    (hi : q.defs.idxOf? f = some i) (hd : p.defs f = some d)
    (hs : CheckDeclarations.DefSupport q d) (hq : q.formation.Sound q.D.core)
    (hentry : p.reflectEntryOk q = true) (hf : f ∈ p.reflectNames)
    (hcomplete : CheckVariance.CtorsComplete q.D.core q.ctorNames) (hcons : q.D.cons = p.cons)
    (hlook : ∀ g x, p.lookupFun Def.toFunDecl (@accessorDecl) testerDecl g = some x → q.D.funs g = some x)
    (hwiden : ∀ g, g ∈ reflectWideningNames → p.reflectFunKind g = none →
      ∀ d' : FunDecl, q.D.funs g = some d' → d'.ret.reflectSlot = .fixed .integer)
    (hprim : ReflectPrimInputsAgree q) (hops : ReflectOpInputsAgree q) :
    ∃ g, p.reflectGuideFor? q f = some g ∧ ∀ out, p.reflectBodyOut? q.formation U f d g = some out →
      out.SafeAt (ReflectTermEnv.paramTable d.params) d.ret.reflectSlot := by
  obtain ⟨_, hdict, hok⟩ := Program.reflectEntryOk_def_ok hentry hf hd
  have hlen := Program.def_names_length_of_identity hid hc hi hd
  have hagree := ReflectInputsAgree.of_reflectFunInput_identity (f := f) (d := d) hid
    (ReflectInputsAgree.of_program_reflectFunInput (U := U) hcons hlook hwiden hprim hops
      (Program.reflectKinds_of_checkProgram hc hcomplete hcons hentry))
  exact Program.reflectBodyOut?_safe_of_identity_any hid hc hi hd hs hq hdict hlen hagree hok

/-- 本体の写しの言明の、写しの結果の系（表層の入口）: `Program.reflectBodyOut?_typed_of_entry` の仮定の下で、本体の写しの結果は結果の
型の位置について `ReflectOut.SafeAt` を満たす。 -/
theorem Program.reflectBodyOut?_safe_of_entry {q : Check.Input} {p : Program} {f : FunName} {i : Nat} {d : Def}
    {U : ReflectUniverse}
    (hid : CheckPreparation.prepare q p = ⟨q, p⟩) (hc : CheckTables.checkProgram q p = .ok ())
    (hi : q.defs.idxOf? f = some i) (hd : p.defs f = some d)
    (hk : d.rangeParams = []) (hb : RangeClauseSource.block d.body = false)
    (hs : CheckDeclarations.DefSupport q d) (hq : q.formation.Sound q.D.core)
    (hentry : p.reflectEntryOk q = true) (hf : f ∈ p.reflectNames)
    (hcomplete : CheckVariance.CtorsComplete q.D.core q.ctorNames) (hcons : q.D.cons = p.cons)
    (hlook : ∀ g x, p.lookupFun Def.toFunDecl (@accessorDecl) testerDecl g = some x → q.D.funs g = some x)
    (hwiden : ∀ g, g ∈ reflectWideningNames → p.reflectFunKind g = none →
      ∀ d' : FunDecl, q.D.funs g = some d' → d'.ret.reflectSlot = .fixed .integer)
    (hprim : ReflectPrimInputsAgree q) (hops : ReflectOpInputsAgree q) :
    ∃ g, p.reflectGuideFor? q f = some g ∧ ∀ out, p.reflectBodyOut? q.formation U f d g = some out →
      out.SafeAt (ReflectTermEnv.paramTable d.params) d.ret.reflectSlot :=
  (fun _ _ => Program.reflectBodyOut?_safe_of_entry_any hid hc hi hd hs hq hentry hf hcomplete hcons hlook hwiden
    hprim hops) hk hb

end Benitoite.Release.Refinement.Surface
