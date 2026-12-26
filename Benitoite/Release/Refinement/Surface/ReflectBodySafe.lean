import Benitoite.Release.Refinement.Surface.ReflectTypedAll
import Benitoite.Release.Refinement.Surface.ReflectCheckerOpen
import Benitoite.Release.Refinement.Surface.CheckSourcePreparation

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
  （`ReflectInputsAgree.definitionInput_open`）から得る。範囲の引数と節が無いことを仮定に置く定理は、その系である。
- 準備が恒等でない入力（本体に内部の述語の候補を持つ関数が他にある入力）でも、準備の後のプログラムで定義が同じ関数は
  覆う（名前に `_prepared` を含む定理。`Program.reflectBodyOut?_typed_of_prepared_any` など）。案内と再検査は準備の後の
  定義から、検査の支持は準備の後の入力へ移した定義の支持（`CheckDeclarations.DefSupport.prepare`）から、再検査の入力と
  写しの環境の対応は関数 `f` の検査に使う入力（`Program.reflectFunInput`）についての対応から得る。準備が恒等な形の定理は、
  その系である。本体に内部の述語の候補が無い定義は、準備の後も同じ定義である
  （`CheckPreparation.prepare_defs_of_noCandidate`）。 -/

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

/-! ## 準備の後も定義が同じ関数 -/

/-- 式の列の中の、名前だけの組込みの呼出しの全てで、解決の関数 `r` が呼出しをそのまま返す。 -/
def PredicateCalls.CallsKept (r : PrimName → List (Option String) → List Nat → Exprs → Expr) (xs : List Expr) :
    Prop :=
  ∀ e ∈ xs, ∀ name labels positions args, e = .call (.primName name [] [] []) labels positions args →
    r name labels positions args = e

theorem PredicateCalls.CallsKept.sub {r : PrimName → List (Option String) → List Nat → Exprs → Expr}
    {xs ys : List Expr} (h : PredicateCalls.CallsKept r xs) (hs : ∀ e ∈ ys, e ∈ xs) :
    PredicateCalls.CallsKept r ys :=
  fun e he => h e (hs e he)

namespace PredicateCalls
section Kept
variable (r : PrimName → List (Option String) → List Nat → Exprs → Expr)

mutual
  theorem resolveExprWith_kept (x : Expr) (h : CallsKept r (Identity.surfacePreorder x)) :
      resolveExprWith r x = x := by
    cases x
    case call f labels positions args =>
      have hf : CallsKept r (Identity.surfacePreorder f) := h.sub (by
        intro e he; simp only [Identity.surfacePreorder, List.mem_cons, List.mem_append, he, or_true, true_or])
      have ha : CallsKept r (Identity.preorderExprs args) := h.sub (by
        intro e he; simp only [Identity.surfacePreorder, List.mem_cons, List.mem_append, he, or_true])
      have e2 := resolveExprsWith_kept args ha
      cases f
      case primName name ts es rs =>
        cases ts <;> cases es <;> cases rs
        case nil.nil.nil =>
          simp only [resolveExprWith]
          rw [e2]
          exact h _ (by simp only [Identity.surfacePreorder, List.mem_cons, true_or]) name labels positions args rfl
        all_goals simp only [resolveExprWith]
        all_goals rw [e2]
      all_goals
        have e1 := resolveExprWith_kept _ hf
        simp only [resolveExprWith] at e1 ⊢
        first
          | rw [e1, e2]
          | rw [e2]
    case tryResultDie ty ok err dict showMethod exit e msg =>
      cases msg <;> simp only [resolveExprWith]
      all_goals congr 1
      all_goals first
        | exact resolveExprWith_kept _ (h.sub (by
            intro e he; simp only [Identity.surfacePreorder, List.mem_cons, List.mem_append, he, or_true, true_or]))
        | (congr 1; exact resolveExprWith_kept _ (h.sub (by
            intro e he; simp only [Identity.surfacePreorder, List.mem_cons, List.mem_append, he, or_true])))
    case tryOptionDie ty someCon noneCon exit e msg =>
      cases msg <;> simp only [resolveExprWith]
      all_goals congr 1
      all_goals first
        | exact resolveExprWith_kept _ (h.sub (by
            intro e he; simp only [Identity.surfacePreorder, List.mem_cons, List.mem_append, he, or_true, true_or]))
        | (congr 1; exact resolveExprWith_kept _ (h.sub (by
            intro e he; simp only [Identity.surfacePreorder, List.mem_cons, List.mem_append, he, or_true])))
    all_goals simp only [resolveExprWith]
    all_goals congr 1
    all_goals first
      | exact resolveExprWith_kept _ (h.sub (by
          intro e he; simp only [Identity.surfacePreorder, List.mem_cons, List.mem_append, he, or_true, true_or]))
      | exact resolveExprsWith_kept _ (h.sub (by
          intro e he; simp only [Identity.surfacePreorder, List.mem_cons, List.mem_append, he, or_true, true_or]))
      | exact resolveHolesWith_kept _ (h.sub (by
          intro e he; simp only [Identity.surfacePreorder, List.mem_cons, List.mem_append, he, or_true]))
      | exact resolveArmsWith_kept _ (h.sub (by
          intro e he; simp only [Identity.surfacePreorder, List.mem_cons, List.mem_append, he, or_true]))
      | exact resolveClausesWith_kept _ (h.sub (by
          intro e he; simp only [Identity.surfacePreorder, List.mem_cons, List.mem_append, he, or_true]))
      | exact resolveBlockWith_kept _ (h.sub (by
          intro e he; simp only [Identity.surfacePreorder, List.mem_cons, List.mem_append, he, or_true, true_or]))
  termination_by sizeOf x
  decreasing_by all_goals (subst_vars; simp_wf <;> omega)

  theorem resolveExprsWith_kept (x : Exprs) (h : CallsKept r (Identity.preorderExprs x)) :
      resolveExprsWith r x = x := by
    cases x with
    | nil => rfl
    | cons e es =>
      simp only [resolveExprsWith]
      rw [resolveExprWith_kept e (h.sub (by
            intro e' he; simp only [Identity.preorderExprs, List.mem_append, he, true_or])),
        resolveExprsWith_kept es (h.sub (by
            intro e' he; simp only [Identity.preorderExprs, List.mem_append, he, or_true]))]
  termination_by sizeOf x
  decreasing_by all_goals (subst_vars; simp_wf <;> omega)

  theorem resolveHolesWith_kept (x : HoleArgs) (h : CallsKept r (Identity.preorderHoles x)) :
      resolveHolesWith r x = x := by
    cases x with
    | nil => rfl
    | expr label position e rest =>
      simp only [resolveHolesWith]
      rw [resolveExprWith_kept e (h.sub (by
            intro e' he; simp only [Identity.preorderHoles, List.mem_append, he, true_or])),
        resolveHolesWith_kept rest (h.sub (by
            intro e' he; simp only [Identity.preorderHoles, List.mem_append, he, or_true]))]
    | hole label position ty rest =>
      simp only [resolveHolesWith]
      rw [resolveHolesWith_kept rest (h.sub (by
            intro e' he; simp only [Identity.preorderHoles, he]))]
  termination_by sizeOf x
  decreasing_by all_goals (subst_vars; simp_wf <;> omega)

  theorem resolveArmsWith_kept (x : Arms) (h : CallsKept r (Identity.preorderArms x)) :
      resolveArmsWith r x = x := by
    cases x with
    | nil => rfl
    | cons alts guard body rest =>
      cases guard with
      | none =>
        simp only [resolveArmsWith]
        rw [resolveBlockWith_kept body (h.sub (by
              intro e' he; simp only [Identity.preorderArms, List.nil_append, List.mem_append, he, true_or])),
          resolveArmsWith_kept rest (h.sub (by
              intro e' he; simp only [Identity.preorderArms, List.nil_append, List.mem_append, he, or_true]))]
      | some g =>
        simp only [resolveArmsWith]
        rw [resolveExprWith_kept g (h.sub (by
              intro e' he; simp only [Identity.preorderArms, List.mem_append, he, true_or])),
          resolveBlockWith_kept body (h.sub (by
              intro e' he; simp only [Identity.preorderArms, List.mem_append, he, true_or, or_true])),
          resolveArmsWith_kept rest (h.sub (by
              intro e' he; simp only [Identity.preorderArms, List.mem_append, he, or_true]))]
  termination_by sizeOf x
  decreasing_by all_goals (subst_vars; simp_wf <;> omega)

  theorem resolveClausesWith_kept (x : Clauses) (h : CallsKept r (Identity.preorderClauses x)) :
      resolveClausesWith r x = x := by
    cases x with
    | nil => rfl
    | cons op n nt body rest nd nr =>
      simp only [resolveClausesWith]
      rw [resolveBlockWith_kept body (h.sub (by
            intro e' he; simp only [Identity.preorderClauses, List.mem_append, he, true_or])),
        resolveClausesWith_kept rest (h.sub (by
            intro e' he; simp only [Identity.preorderClauses, List.mem_append, he, or_true]))]
  termination_by sizeOf x
  decreasing_by all_goals (subst_vars; simp_wf <;> omega)

  theorem resolveBlockWith_kept (x : Block) (h : CallsKept r (Identity.preorderBlock x)) :
      resolveBlockWith r x = x := by
    cases x <;> simp only [resolveBlockWith]
    all_goals congr 1
    all_goals first
      | exact resolveExprWith_kept _ (h.sub (by
          intro e he; simp only [Identity.preorderBlock, List.mem_append, he, true_or]))
      | exact resolveBlockWith_kept _ (h.sub (by
          intro e he; simp only [Identity.preorderBlock, List.mem_append, he, or_true]))
  termination_by sizeOf x
  decreasing_by all_goals (subst_vars; simp_wf <;> omega)
end

end Kept
end PredicateCalls

/-- 本体の中の名前だけの組込みの呼出しが、全て内部の述語の候補の表（`PredicateCalls.apiOfName`）に無い名前なら、準備の
解決は本体を変えない。 -/
theorem PredicateProjectionCalls.resolveBlock_of_noCandidate {rows : PredicateProjection.Table.Rows} {p : Program}
    {b : Block}
    (h : ∀ e ∈ Identity.preorderBlock b, ∀ name labels positions args,
      e = .call (.primName name [] [] []) labels positions args → PredicateCalls.apiOfName name = none) :
    PredicateProjectionCalls.resolveBlock rows p b = b :=
  PredicateCalls.resolveBlockWith_kept _ b (fun e he name labels positions args he' => by
    subst he'
    simp only [PredicateProjectionCalls.resolveCall, h _ he name labels positions args rfl])

/-- 本体に内部の述語の候補が無い定義は、準備の後のプログラムでも同じ定義である。 -/
theorem CheckPreparation.prepare_defs_of_noCandidate {q : Check.Input} {p : Program} {f : FunName} {d : Def}
    (hd : p.defs f = some d)
    (h : ∀ e ∈ Identity.preorderBlock d.body, ∀ name labels positions args,
      e = .call (.primName name [] [] []) labels positions args → PredicateCalls.apiOfName name = none) :
    (CheckPreparation.prepare q p).program.defs f = some d := by
  rcases CheckPreparation.prepare_shape q p with he | ⟨rows, _, _, _, he⟩
  · rw [he]; exact hd
  · rw [he]
    show ((p.defs f).map fun d => { d with body := PredicateProjectionCalls.resolveBlock rows p d.body }) = some d
    rw [hd, Option.map_some, PredicateProjectionCalls.resolveBlock_of_noCandidate h]

/-- 準備の後の入力の形成の入力・宣言の表・定義の名前の一覧は、元の入力のものである（準備は組込みの表と許容の判定だけを
替える）。 -/
theorem CheckPreparation.prepare_input_parts (q : Check.Input) (p : Program) :
    (CheckPreparation.prepare q p).input.formation = q.formation ∧ (CheckPreparation.prepare q p).input.D = q.D ∧
      (CheckPreparation.prepare q p).input.defs = q.defs := by
  rcases CheckPreparation.prepare_shape q p with he | ⟨rows, _, _, _, he⟩
  · rw [he]; exact ⟨rfl, rfl, rfl⟩
  · rw [he]; exact ⟨rfl, rfl, rfl⟩

/-- 本体の注釈の支持は、準備の後の入力へ移る。準備が足す内部の述語の行の署名は原子を持たない
（`CheckPreparation.row_support`）。 -/
theorem CheckPreparation.prepare_blockSupport {q : Check.Input} {p : Program} {b : Block}
    (h : Check.BlockSupport q b) : Check.BlockSupport (CheckPreparation.prepare q p).input b := by
  rcases CheckPreparation.prepare_shape q p with he | ⟨rows, _, _, _, he⟩
  · rw [he]; exact h
  · rw [he]
    refine CheckSource.blockSupport_transport (q₁ := q.formation) (B₁ := q.B)
      (q₂ := (CheckPreparation.input q rows).formation) (B₂ := (CheckPreparation.input q rows).B) rfl ?_ b h
    intro name signature found
    change (match rows.lookup name with
      | some row => some row.signature | none => q.B.sig name) = some signature at found
    cases selected : rows.lookup name with
    | none => exact Or.inl (by simpa only [selected] using found)
    | some row =>
      simp only [selected, Option.some.injEq] at found
      subst signature
      refine Or.inr fun rs => ?_
      exact Benitoite.Release.Refinement.Tel.rawMapRanges_support (p := (· ∈ ([] : List Atom)))
        (fun _ absent => by cases absent) _ (CheckPreparation.row_support [] row).2.2.2

/-- 定義の支持は、準備の後の入力へ移る。 -/
theorem CheckDeclarations.DefSupport.prepare {q : Check.Input} {p : Program} {d : Def}
    (h : CheckDeclarations.DefSupport q d) : CheckDeclarations.DefSupport (CheckPreparation.prepare q p).input d := by
  obtain ⟨hf, _, _⟩ := CheckPreparation.prepare_input_parts q p
  exact ⟨by rw [hf]; exact h.signature, CheckPreparation.prepare_blockSupport h.body⟩

/-- 閉じた経路で検査する定義の、準備の後の案内と再検査と支持: プログラムの検査が成功し、準備の後の一覧に定義 `d` が
あれば、`reflectGuideFor?` の案内で、関数 `f` の検査に使う入力（`Program.reflectFunInput`）での本体の再検査が通り、その
入力で検査の支持と本体の注釈の支持が得られる。 -/
theorem Program.reflectGuideFor?_support_of_prepared {q : Check.Input} {p : Program} {f : FunName} {i : Nat} {d : Def}
    (hc : CheckTables.checkProgram q p = .ok ())
    (hi : q.defs.idxOf? f = some i) (hd : (CheckPreparation.prepare q p).program.defs f = some d)
    (hk : d.rangeParams = []) (hb : RangeClauseSource.block d.body = false)
    (hs : CheckDeclarations.DefSupport q d) (hq : q.formation.Sound q.D.core) :
    ∃ g, p.reflectGuideFor? q f = some g ∧
      d.ReflectRechecked (p.reflectFunInput q f) ([0] ++ [i]) g ∧
      CheckSupportForReflection (CheckDeclarations.definitionInput (p.reflectFunInput q f) d)
        (telBodyEnd [] [] d.toFunDecl.tel).1 (some (telBodyEnd [] [] d.toFunDecl.tel).2.2.1)
        (telBodyEnd [] [] d.toFunDecl.tel).2.2.1 g ∧
      Check.BlockSupport (CheckDeclarations.definitionInput (p.reflectFunInput q f) d) d.body := by
  obtain ⟨hf, hD, hdefs⟩ := CheckPreparation.prepare_input_parts q p
  have hi' : (CheckPreparation.prepare q p).input.defs.idxOf? f = some i := by rw [hdefs]; exact hi
  obtain ⟨g, hg, hr⟩ := Program.reflectGuideFor?_of_checkProgram hc hi' hd hk hb
  have hs' := hs.prepare (p := p)
  have hq' : (CheckPreparation.prepare q p).input.formation.Sound (CheckPreparation.prepare q p).input.D.core := by
    rw [hf, hD]; exact hq
  exact ⟨g, hg, hr, CheckSupportForReflection.of_defSupport
    (q := CheckDeclarations.definitionInput (p.reflectFunInput q f) d) ⟨hs'.signature, CheckDeclarations.definitionInput_blockSupport.mpr hs'.body⟩ ⟨hq'.ctors, hq'.fields⟩
    (Program.reflectGuideFor?_support hg), CheckDeclarations.definitionInput_blockSupport.mpr hs'.body⟩

/-- 開いた経路の版: 範囲の引数を持つか本体が範囲の節を持つ定義について、案内で本体の開いた経路の再検査が通り、開いた経路の
入力（`CheckOpenDeclarations.definitionInput`）で検査の支持と本体の注釈の支持が得られる。 -/
theorem Program.reflectGuideFor?_support_of_prepared_open {q : Check.Input} {p : Program} {f : FunName} {i : Nat}
    {d : Def}
    (hc : CheckTables.checkProgram q p = .ok ())
    (hi : q.defs.idxOf? f = some i) (hd : (CheckPreparation.prepare q p).program.defs f = some d)
    (hopen : ¬(d.rangeParams = [] ∧ RangeClauseSource.block d.body = false))
    (hs : CheckDeclarations.DefSupport q d) (hq : q.formation.Sound q.D.core) :
    ∃ g, p.reflectGuideFor? q f = some g ∧
      d.ReflectRecheckedOpen (p.reflectFunInput q f) ([0] ++ [i]) g ∧
      CheckSupportForReflection (CheckOpenDeclarations.definitionInput (p.reflectFunInput q f) d)
        (telBodyEnd [] [] d.toFunDecl.tel).1 (some (telBodyEnd [] [] d.toFunDecl.tel).2.2.1)
        (telBodyEnd [] [] d.toFunDecl.tel).2.2.1 g ∧
      Check.BlockSupport (CheckOpenDeclarations.definitionInput (p.reflectFunInput q f) d) d.body := by
  obtain ⟨hf, hD, hdefs⟩ := CheckPreparation.prepare_input_parts q p
  have hi' : (CheckPreparation.prepare q p).input.defs.idxOf? f = some i := by rw [hdefs]; exact hi
  obtain ⟨g, hg, hr⟩ := Program.reflectGuideFor?_of_checkProgram_open hc hi' hd hopen
  have hs' := hs.prepare (p := p)
  have hq' : (CheckPreparation.prepare q p).input.formation.Sound (CheckPreparation.prepare q p).input.D.core := by
    rw [hf, hD]; exact hq
  have hbody : Check.BlockSupport (CheckOpenDeclarations.definitionInput (p.reflectFunInput q f) d) d.body :=
    CheckOpenDeclarations.definitionInput_blockSupport.mpr hs'.body
  exact ⟨g, hg, hr, CheckSupportForReflection.of_defSupport ⟨hs'.signature, hbody⟩ ⟨hq'.ctors, hq'.fields⟩
    (Program.reflectGuideFor?_support hg), hbody⟩

/-- 一つの `@reflect` の関数の本体の写しの安全と結果の sort（準備の後も定義が同じ関数。閉じた経路と開いた経路の両方）:
プログラムの検査が通り、準備の後のプログラムでも `f` の定義が `d` で、`d`（辞書の引数が無く、名前と引数の数が等しい）の
本体が写しの断片にあり、関数 `f` の検査に使う入力（`Program.reflectFunInput`）での本体の再検査の入力と写しの環境が対応
すれば、`reflectGuideFor?` の案内で、本体の写しの場合は引数の表について安全で、結果の型の位置にある。準備は恒等でなくて
よい。 -/
theorem Program.reflectBodyOut?_typed_of_prepared_any {q : Check.Input} {p : Program} {f : FunName} {i : Nat}
    {d : Def} {formation : CheckFormation.Input} {U : ReflectUniverse} {Renv : ReflectEnv}
    (hc : CheckTables.checkProgram q p = .ok ())
    (hi : q.defs.idxOf? f = some i) (hd : (CheckPreparation.prepare q p).program.defs f = some d)
    (hs : CheckDeclarations.DefSupport q d) (hq : q.formation.Sound q.D.core)
    (hdict : d.dictParams = []) (hlen : d.names.length = d.params.length)
    (hagree : ReflectInputsAgree (CheckDeclarations.definitionInput (p.reflectFunInput q f) d)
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
      Program.reflectGuideFor?_support_of_prepared hc hi hd hclosed.1 hclosed.2 hs hq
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
      Program.reflectGuideFor?_support_of_prepared_open hc hi hd hclosed hs hq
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
  have hd' : (CheckPreparation.prepare q p).program.defs f = some d := by rw [hid]; exact hd
  have hq' : p.reflectFunInput q f =
      { q with D := q.D.withView (p.functionViews f), proofSteps := q.functionSteps f } := by
    simp only [Program.reflectFunInput, hid]
  exact Program.reflectBodyOut?_typed_of_prepared_any hc hi hd' hs hq hdict hlen (by rw [hq']; exact hagree) hok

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
  · exact Def.names_length_of_checkOpenDef (CheckDeclarations.checkDef_open hkb h)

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

/-- 本体の写しの言明の表層の入口の系（準備の後も定義が同じ関数）: プログラムの検査と `@reflect` の実入口の検査が通り、
`f` の定義 `d` が準備の後のプログラムでも同じで（`hp`）、`Program.reflectBodyOut?_typed_of_entry_any` の残りの前提を
満たせば、`reflectNames` の関数（閉じた経路と開いた経路の両方）の本体の写しの場合は、引数の表について安全で、結果の型の
位置にある。準備は恒等でなくてよい。本体の再検査の入力と写しの環境の対応は、関数 `f` の検査に使う入力についての対応
（`ReflectInputsAgree.of_program_reflectFunInput`）をそのまま使う。 -/
theorem Program.reflectBodyOut?_typed_of_entry_prepared_any {q : Check.Input} {p : Program} {f : FunName} {i : Nat}
    {d : Def} {U : ReflectUniverse}
    (hc : CheckTables.checkProgram q p = .ok ())
    (hi : q.defs.idxOf? f = some i) (hd : p.defs f = some d)
    (hp : (CheckPreparation.prepare q p).program.defs f = some d)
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
  have hi' : (CheckPreparation.prepare q p).input.defs.idxOf? f = some i := by
    rw [(CheckPreparation.prepare_input_parts q p).2.2]; exact hi
  have hlen := Program.def_names_length_of_checkProgram hc hi' hp
  exact Program.reflectBodyOut?_typed_of_prepared_any hc hi hp hs hq hdict hlen
    (ReflectInputsAgree.of_program_reflectFunInput (U := U) hcons hlook hwiden hprim hops
      (Program.reflectKinds_of_checkProgram hc hcomplete hcons hentry)) hok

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
        ReflectTypedResult (ReflectTermEnv.paramTable d.params) d.ret o ∧ o.observed? = some out :=
  Program.reflectBodyOut?_typed_of_entry_prepared_any hc hi hd (by rw [hid]; exact hd) hs hq hentry hf hcomplete hcons
    hlook hwiden hprim hops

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

/-- 本体の写しの言明の、写しの結果の系（準備の後も定義が同じ関数、閉じた経路と開いた経路の両方）:
`Program.reflectBodyOut?_typed_of_prepared_any` の仮定の下で、本体の写しの結果は結果の型の位置について
`ReflectOut.SafeAt` を満たす。 -/
theorem Program.reflectBodyOut?_safe_of_prepared_any {q : Check.Input} {p : Program} {f : FunName} {i : Nat}
    {d : Def} {formation : CheckFormation.Input} {U : ReflectUniverse} {Renv : ReflectEnv}
    (hc : CheckTables.checkProgram q p = .ok ())
    (hi : q.defs.idxOf? f = some i) (hd : (CheckPreparation.prepare q p).program.defs f = some d)
    (hs : CheckDeclarations.DefSupport q d) (hq : q.formation.Sound q.D.core)
    (hdict : d.dictParams = []) (hlen : d.names.length = d.params.length)
    (hagree : ReflectInputsAgree (CheckDeclarations.definitionInput (p.reflectFunInput q f) d)
      (p.reflectBodyEnv formation U f) (p.reflectTermEnv d) Renv)
    (hok : d.body.reflectOk Renv true = true) :
    ∃ g, p.reflectGuideFor? q f = some g ∧ ∀ out, p.reflectBodyOut? formation U f d g = some out →
      out.SafeAt (ReflectTermEnv.paramTable d.params) d.ret.reflectSlot := by
  obtain ⟨g, hg, h⟩ := Program.reflectBodyOut?_typed_of_prepared_any hc hi hd hs hq hdict hlen hagree hok
  refine ⟨g, hg, fun out hout => ?_⟩
  obtain ⟨o, _, ht, hobs⟩ := h out hout
  have ha : d.ret.reflectSlot ≠ .unobserved := by
    intro hu
    unfold Program.reflectBodyOut? at hout
    simp [hu] at hout
  exact ht.observed_safeAt ha hobs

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

/-- 本体の写しの言明の、写しの結果の系（表層の入口、準備の後も定義が同じ関数、閉じた経路と開いた経路の両方）:
`Program.reflectBodyOut?_typed_of_entry_prepared_any` の仮定の下で、本体の写しの結果は結果の型の位置について
`ReflectOut.SafeAt` を満たす。 -/
theorem Program.reflectBodyOut?_safe_of_entry_prepared_any {q : Check.Input} {p : Program} {f : FunName} {i : Nat}
    {d : Def} {U : ReflectUniverse}
    (hc : CheckTables.checkProgram q p = .ok ())
    (hi : q.defs.idxOf? f = some i) (hd : p.defs f = some d)
    (hp : (CheckPreparation.prepare q p).program.defs f = some d)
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
  have hi' : (CheckPreparation.prepare q p).input.defs.idxOf? f = some i := by
    rw [(CheckPreparation.prepare_input_parts q p).2.2]; exact hi
  have hlen := Program.def_names_length_of_checkProgram hc hi' hp
  exact Program.reflectBodyOut?_safe_of_prepared_any hc hi hp hs hq hdict hlen
    (ReflectInputsAgree.of_program_reflectFunInput (U := U) hcons hlook hwiden hprim hops
      (Program.reflectKinds_of_checkProgram hc hcomplete hcons hentry)) hok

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
      out.SafeAt (ReflectTermEnv.paramTable d.params) d.ret.reflectSlot :=
  Program.reflectBodyOut?_safe_of_entry_prepared_any hc hi hd (by rw [hid]; exact hd) hs hq hentry hf hcomplete hcons
    hlook hwiden hprim hops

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
