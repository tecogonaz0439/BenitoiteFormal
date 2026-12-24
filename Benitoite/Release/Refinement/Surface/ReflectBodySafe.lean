import Benitoite.Release.Refinement.Surface.ReflectTypedAll

/-! # 一つの `@reflect` の関数の本体の写しの安全と結果の sort

閉じた view で検査し、型付けと同じ準備が恒等な入力で、一つの `@reflect` の関数の本体の写し（`Program.reflectBodyOut?`）の
場合の値が安全で、結果の型の位置にあることを示す。

- 初期の環境（`Program.reflectTermEnv`）の局所の列は引数の局所の列（`ReflectTermEnv.paramLocals`）で、引数の表について
  安全であり、型付けの依存列の末尾の文脈と sort の位置が対応する（`ReflectLocalsAgree.params`）。依存列の末尾の結果の型は
  宣言の結果の型である。
- 本体の再検査と検査の支持は `Program.reflectGuideFor?_support_of_identity` から、本体の言明は組み上げのブロックの言明
  （`Block.reflectTyped`）から得る。符号の反転と二項演算の言明は、組み上げと同じく仮定に置く。
- 辞書の引数が無いことと本体の断片の判定は `@reflect` の実入口の検査（`Program.reflectEntryOk_def_ok`）から、引数の名前と
  型の数が等しいことはプログラムの検査（`Program.def_names_length_of_identity`）から、本体の再検査の入力と写しの環境の
  対応は `ReflectInputsAgree.of_program_reflectFunInput` と準備が恒等なこと（`ReflectInputsAgree.of_reflectFunInput_identity`）
  から得る（`Program.reflectBodyOut?_typed_of_entry`）。
- 写しの結果（`ReflectOut`）の全ての場合の guard と項は安全で、項は結果の型の位置にあり、停止の義務も安全である
  （`ReflectOut.SafeAt`、`Program.reflectBodyOut?_safe_of_identity`・`_safe_of_entry`）。 -/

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

/-- 一つの `@reflect` の関数の本体の写しの安全と結果の sort: 準備が恒等で、プログラムの検査が通り、閉じた経路で検査する
定義 `d`（辞書の引数が無く、名前と引数の数が等しく、範囲の引数と節を持たない）の本体が写しの断片にあり、本体の再検査の
入力と写しの環境が対応すれば、`reflectGuideFor?` の案内で、本体の写しの場合は引数の表について安全で、結果の型の位置に
ある。 -/
theorem Program.reflectBodyOut?_typed_of_identity {q : Check.Input} {p : Program} {f : FunName} {i : Nat} {d : Def}
    {formation : CheckFormation.Input} {U : ReflectUniverse} {Renv : ReflectEnv}
    (hneg : ∀ (t : Ty) (x : Expr),
      x.ReflectTyped (ReflectTermEnv.paramTable d.params) (p.reflectBodyEnv formation U f) Renv →
      (Expr.neg t x).ReflectTyped (ReflectTermEnv.paramTable d.params) (p.reflectBodyEnv formation U f) Renv)
    (hbin : ∀ (op : BinOp) (t : Ty) (l r : Expr),
      l.ReflectTyped (ReflectTermEnv.paramTable d.params) (p.reflectBodyEnv formation U f) Renv →
      r.ReflectTyped (ReflectTermEnv.paramTable d.params) (p.reflectBodyEnv formation U f) Renv →
      (Expr.binary op t l r).ReflectTyped (ReflectTermEnv.paramTable d.params) (p.reflectBodyEnv formation U f) Renv)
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
        ReflectTypedResult (ReflectTermEnv.paramTable d.params) d.ret o ∧ o.observed? = some out := by
  obtain ⟨g, hg, hr, hsup, hbs⟩ := Program.reflectGuideFor?_support_of_identity hid hc hi hd hk hb hs hq
  refine ⟨g, hg, fun out hout => ?_⟩
  unfold Program.reflectBodyOut? at hout
  split at hout
  · cases hout
  · obtain ⟨o, ho, hobs⟩ := Option.bind_eq_some_iff.mp hout
    refine ⟨o, ho, ?_, hobs⟩
    have htel := Def.tel_of_noDicts hdict
    have hV : ReflectVisibleLocalsAgree (telBodyEnd [] [] d.toFunDecl.tel).1 (p.reflectTermEnv d).locals := by
      exact (ReflectLocalsAgree.params p d hdict hlen).visible
    have hret : (telBodyEnd [] [] d.toFunDecl.tel).2.2.1 = d.ret := by
      rw [htel]
      exact telBodyEnd_signatureTel_ret _ _ _ _ _ _
    have h1 := Block.reflectTyped hneg hbin d.body _ _ _ _ _ _ _ _ _ _ _ _ _ _ o hagree hV
      (Program.reflectTermEnv_safe p d) (by simpa using hok) hsup hbs (fun x hx => by cases hx) hr ho
    rw [hret] at h1
    exact h1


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

/-- 閉じた経路の定義の検査が成功すれば、定義の引数の名前と型の数は等しい（`checkDefWith` が、辞書の内部名と辞書の型を
前に置いた名前と型の列について `NamesWF` を確かめる）。 -/
theorem Def.names_length_of_checkDef {q : Check.Input} {path : List Nat} {d : Def}
    (hk : d.rangeParams = []) (hb : RangeClauseSource.block d.body = false)
    (h : CheckDeclarations.checkDef q path d = .ok ()) : d.names.length = d.params.length := by
  have hw0 := CheckDeclarations.checkDef_ok hk hb h
  unfold CheckDeclarations.checkDefWith at hw0
  have hw := require_ok_body hw0
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
  have hn : d.toFunDecl.coreNames.length = d.toFunDecl.coreParams.length := hw.2.1.1
  simp only [FunDecl.coreNames, FunDecl.coreParams, FunDecl.dictTys, internalNames, List.length_append,
    List.length_map, List.length_range] at hn
  omega

/-- プログラムの検査が成功すれば、準備の後の一覧にある閉じた経路の定義の引数の名前と型の数は等しい。 -/
theorem Program.def_names_length_of_checkProgram {q : Check.Input} {p : Program} {f : FunName} {i : Nat} {d : Def}
    (h : CheckTables.checkProgram q p = .ok ())
    (hi : (CheckPreparation.prepare q p).input.defs.idxOf? f = some i)
    (hd : (CheckPreparation.prepare q p).program.defs f = some d)
    (hk : d.rangeParams = []) (hb : RangeClauseSource.block d.body = false) :
    d.names.length = d.params.length := by
  have hp : CheckTables.checkPreparedProgram (CheckPreparation.prepare q p).input
      (CheckPreparation.prepare q p).program = .ok () := h
  unfold CheckTables.checkPreparedProgram at hp
  obtain ⟨_, hp⟩ := bind_ok_body hp
  obtain ⟨_, hp⟩ := bind_ok_body hp
  obtain ⟨hdefs, _⟩ := bind_ok_body hp
  have hc := CheckTables.checkNamed_at _ 0 hdefs f i d hi hd
  exact Def.names_length_of_checkDef hk hb hc

/-- 準備が恒等なとき、プログラムの検査が成功すれば、一覧にある閉じた経路の定義の引数の名前と型の数は等しい。 -/
theorem Program.def_names_length_of_identity {q : Check.Input} {p : Program} {f : FunName} {i : Nat} {d : Def}
    (hid : CheckPreparation.prepare q p = ⟨q, p⟩) (hc : CheckTables.checkProgram q p = .ok ())
    (hi : q.defs.idxOf? f = some i) (hd : p.defs f = some d)
    (hk : d.rangeParams = []) (hb : RangeClauseSource.block d.body = false) :
    d.names.length = d.params.length :=
  Program.def_names_length_of_checkProgram hc (by rw [hid]; exact hi) (by rw [hid]; exact hd) hk hb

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

/-- 段の言明の表層の入口の系: 準備が恒等で、プログラムの検査と `@reflect` の実入口の検査が通り、型付けの入力の宣言の表が
プログラムの構成子の表と関数の検索を持ち（`hcons`・`hlook`）、構成子の一覧が完全で、幅を広げる変換の宣言と写しが扱う
組込みの署名の結果の sort が写しと合えば（`hwiden`・`hprim`）、`reflectNames` の閉じた経路の関数の本体の写しの場合は、
引数の表について安全で、結果の型の位置にある。符号の反転と二項演算の言明は仮定に置く。 -/
theorem Program.reflectBodyOut?_typed_of_entry {q : Check.Input} {p : Program} {f : FunName} {i : Nat} {d : Def}
    {U : ReflectUniverse}
    (hneg : ∀ (t : Ty) (x : Expr),
      x.ReflectTyped (ReflectTermEnv.paramTable d.params) (p.reflectBodyEnv q.formation U f)
        (ReflectEnv.ofProgramWithWidening p) →
      (Expr.neg t x).ReflectTyped (ReflectTermEnv.paramTable d.params) (p.reflectBodyEnv q.formation U f)
        (ReflectEnv.ofProgramWithWidening p))
    (hbin : ∀ (op : BinOp) (t : Ty) (l r : Expr),
      l.ReflectTyped (ReflectTermEnv.paramTable d.params) (p.reflectBodyEnv q.formation U f)
        (ReflectEnv.ofProgramWithWidening p) →
      r.ReflectTyped (ReflectTermEnv.paramTable d.params) (p.reflectBodyEnv q.formation U f)
        (ReflectEnv.ofProgramWithWidening p) →
      (Expr.binary op t l r).ReflectTyped (ReflectTermEnv.paramTable d.params) (p.reflectBodyEnv q.formation U f)
        (ReflectEnv.ofProgramWithWidening p))
    (hid : CheckPreparation.prepare q p = ⟨q, p⟩) (hc : CheckTables.checkProgram q p = .ok ())
    (hi : q.defs.idxOf? f = some i) (hd : p.defs f = some d)
    (hk : d.rangeParams = []) (hb : RangeClauseSource.block d.body = false)
    (hs : CheckDeclarations.DefSupport q d) (hq : q.formation.Sound q.D.core)
    (hentry : p.reflectEntryOk q = true) (hf : f ∈ p.reflectNames)
    (hcomplete : CheckVariance.CtorsComplete q.D.core q.ctorNames) (hcons : q.D.cons = p.cons)
    (hlook : ∀ g x, p.lookupFun Def.toFunDecl (@accessorDecl) testerDecl g = some x → q.D.funs g = some x)
    (hwiden : ∀ g, g ∈ reflectWideningNames → p.reflectFunKind g = none →
      ∀ d' : FunDecl, q.D.funs g = some d' → d'.ret.reflectSlot = .fixed .integer)
    (hprim : ReflectPrimInputsAgree q) :
    ∃ g, p.reflectGuideFor? q f = some g ∧ ∀ out, p.reflectBodyOut? q.formation U f d g = some out →
      ∃ o, d.body.reflectCases? (p.reflectBodyEnv q.formation U f) (p.reflectTermEnv d) [] g = some o ∧
        ReflectTypedResult (ReflectTermEnv.paramTable d.params) d.ret o ∧ o.observed? = some out := by
  obtain ⟨_, hdict, hok⟩ := Program.reflectEntryOk_def_ok hentry hf hd
  have hlen := Program.def_names_length_of_identity hid hc hi hd hk hb
  have hagree := ReflectInputsAgree.of_reflectFunInput_identity (f := f) (d := d) hid
    (ReflectInputsAgree.of_program_reflectFunInput (U := U) hcons hlook hwiden hprim
      (Program.reflectKinds_of_checkProgram hc hcomplete hcons hentry))
  exact Program.reflectBodyOut?_typed_of_identity hneg hbin hid hc hi hd hk hb hs hq hdict hlen hagree hok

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

/-- 段の言明の写しの結果の系（準備が恒等な形）: `Program.reflectBodyOut?_typed_of_identity` の仮定の下で、本体の写しの結果は
結果の型の位置について `ReflectOut.SafeAt` を満たす。 -/
theorem Program.reflectBodyOut?_safe_of_identity {q : Check.Input} {p : Program} {f : FunName} {i : Nat} {d : Def}
    {formation : CheckFormation.Input} {U : ReflectUniverse} {Renv : ReflectEnv}
    (hneg : ∀ (t : Ty) (x : Expr),
      x.ReflectTyped (ReflectTermEnv.paramTable d.params) (p.reflectBodyEnv formation U f) Renv →
      (Expr.neg t x).ReflectTyped (ReflectTermEnv.paramTable d.params) (p.reflectBodyEnv formation U f) Renv)
    (hbin : ∀ (op : BinOp) (t : Ty) (l r : Expr),
      l.ReflectTyped (ReflectTermEnv.paramTable d.params) (p.reflectBodyEnv formation U f) Renv →
      r.ReflectTyped (ReflectTermEnv.paramTable d.params) (p.reflectBodyEnv formation U f) Renv →
      (Expr.binary op t l r).ReflectTyped (ReflectTermEnv.paramTable d.params) (p.reflectBodyEnv formation U f) Renv)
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
      out.SafeAt (ReflectTermEnv.paramTable d.params) d.ret.reflectSlot := by
  obtain ⟨g, hg, h⟩ := Program.reflectBodyOut?_typed_of_identity hneg hbin hid hc hi hd hk hb hs hq hdict hlen hagree hok
  refine ⟨g, hg, fun out hout => ?_⟩
  obtain ⟨o, _, ht, hobs⟩ := h out hout
  have ha : d.ret.reflectSlot ≠ .unobserved := by
    intro hu
    unfold Program.reflectBodyOut? at hout
    simp [hu] at hout
  exact ht.observed_safeAt ha hobs

/-- 段の言明の写しの結果の系（表層の入口）: `Program.reflectBodyOut?_typed_of_entry` の仮定の下で、本体の写しの結果は結果の
型の位置について `ReflectOut.SafeAt` を満たす。 -/
theorem Program.reflectBodyOut?_safe_of_entry {q : Check.Input} {p : Program} {f : FunName} {i : Nat} {d : Def}
    {U : ReflectUniverse}
    (hneg : ∀ (t : Ty) (x : Expr),
      x.ReflectTyped (ReflectTermEnv.paramTable d.params) (p.reflectBodyEnv q.formation U f)
        (ReflectEnv.ofProgramWithWidening p) →
      (Expr.neg t x).ReflectTyped (ReflectTermEnv.paramTable d.params) (p.reflectBodyEnv q.formation U f)
        (ReflectEnv.ofProgramWithWidening p))
    (hbin : ∀ (op : BinOp) (t : Ty) (l r : Expr),
      l.ReflectTyped (ReflectTermEnv.paramTable d.params) (p.reflectBodyEnv q.formation U f)
        (ReflectEnv.ofProgramWithWidening p) →
      r.ReflectTyped (ReflectTermEnv.paramTable d.params) (p.reflectBodyEnv q.formation U f)
        (ReflectEnv.ofProgramWithWidening p) →
      (Expr.binary op t l r).ReflectTyped (ReflectTermEnv.paramTable d.params) (p.reflectBodyEnv q.formation U f)
        (ReflectEnv.ofProgramWithWidening p))
    (hid : CheckPreparation.prepare q p = ⟨q, p⟩) (hc : CheckTables.checkProgram q p = .ok ())
    (hi : q.defs.idxOf? f = some i) (hd : p.defs f = some d)
    (hk : d.rangeParams = []) (hb : RangeClauseSource.block d.body = false)
    (hs : CheckDeclarations.DefSupport q d) (hq : q.formation.Sound q.D.core)
    (hentry : p.reflectEntryOk q = true) (hf : f ∈ p.reflectNames)
    (hcomplete : CheckVariance.CtorsComplete q.D.core q.ctorNames) (hcons : q.D.cons = p.cons)
    (hlook : ∀ g x, p.lookupFun Def.toFunDecl (@accessorDecl) testerDecl g = some x → q.D.funs g = some x)
    (hwiden : ∀ g, g ∈ reflectWideningNames → p.reflectFunKind g = none →
      ∀ d' : FunDecl, q.D.funs g = some d' → d'.ret.reflectSlot = .fixed .integer)
    (hprim : ReflectPrimInputsAgree q) :
    ∃ g, p.reflectGuideFor? q f = some g ∧ ∀ out, p.reflectBodyOut? q.formation U f d g = some out →
      out.SafeAt (ReflectTermEnv.paramTable d.params) d.ret.reflectSlot := by
  obtain ⟨_, hdict, hok⟩ := Program.reflectEntryOk_def_ok hentry hf hd
  have hlen := Program.def_names_length_of_identity hid hc hi hd hk hb
  have hagree := ReflectInputsAgree.of_reflectFunInput_identity (f := f) (d := d) hid
    (ReflectInputsAgree.of_program_reflectFunInput (U := U) hcons hlook hwiden hprim
      (Program.reflectKinds_of_checkProgram hc hcomplete hcons hentry))
  exact Program.reflectBodyOut?_safe_of_identity hneg hbin hid hc hi hd hk hb hs hq hdict hlen hagree hok

end Benitoite.Release.Refinement.Surface
