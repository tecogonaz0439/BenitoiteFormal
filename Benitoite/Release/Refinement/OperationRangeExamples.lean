import Benitoite.Release.Refinement.Surface.CheckOperationRangeExamples
import Benitoite.Release.Refinement.MethodRangeExamples

/-! # 操作の引数・入れ子の結果・resumeに同じ範囲を使う例 -/
namespace Benitoite.Release.Refinement.OperationRangeExamples
noncomputable section

abbrev pathTy := MethodRangeExamples.pathTy

def operation : OpDecl where
  eff := "Source"
  tparams := []
  names := ["paths"]
  params := [.list (pathTy (.rvar 0))]
  ret := .list (pathTy (.rvar 0))
  rkinds := [.path]

def resumeContext (r : RangeExpr) : Ctx :=
  [some (.cont (.list (pathTy (.fixed r))) (.base .unit) Eff.empty),
    some (.list (pathTy (.fixed r)))]

private theorem empty_atoms (ρ : Nat → RangeIx) :
    mapRangeAtoms ρ (fun _ => false) = (fun _ => false) := by
  funext a; simp [mapRangeAtoms]

/-- 節の署名の引数と結果の入れ子にも、同じRを具体化する。 -/
theorem source_signature (r : RangeExpr) :
    (operation.sigR [r]).params = [.list (pathTy (.fixed r))] ∧
    (operation.sigR [r]).ret = .list (pathTy (.fixed r)) ∧
    (operation.sigR [r]).context [] (.base .unit) Eff.empty = resumeContext r := by
  simp [operation, OpDecl.sigR, Ty.instR, Ty.substRAt, Ty.mapRanges, Ty.rawMapRanges,
    Ty.norm, Ty.normTys, mapIx, rangeAt, OpSig.context, OpSig.continuation,
    resumeContext, TypeCtx.values, Ctx.shiftE, Ctx.shiftEAt, Ctx.extendMany, Ctx.extend,
    shiftTypes, shiftRowsTypes, Ty.shiftV, renameTy, Eff.shiftV, renameEff, Eff.empty]

/-- Rがどの適格なpath範囲でも、捕捉した再開には同じRの値を返す。 -/
theorem source_fetch_resume_same_range (r : RangeExpr) :
    (operation.sigR [r]).params = [.list (pathTy (.fixed r))] ∧
    (operation.sigR [r]).ret = .list (pathTy (.fixed r)) ∧
    HasTypeC MethodRangeExamples.program MethodRangeExamples.builtins StoreTy.empty []
      ((operation.sigR [r]).context [] (.base .unit) Eff.empty) [] none
      (.resume (.var 0) (.var 1)) (.base .unit) Eff.empty := by
  have hs := source_signature r
  refine ⟨hs.1, hs.2.1, ?_⟩
  rw [hs.2.2]
  exact .C_Resume rfl (.V_Var rfl (by simp [Ordinary, Ty.core])) trivial

/-- 内側pathの0と、外のhostの0は、具体化の後にも別の型になる。 -/
theorem nested_clause_keeps_outer_range :
    Surface.CheckDeclarations.checkDef Surface.CheckOperationRangeExamples.input []
      (Surface.CheckOperationRangeExamples.caller [.host] (.rvar 0)) = .ok () ∧
    Surface.CheckOperationRangeExamples.hostTy (.rvar 0) ≠
      Surface.CheckOperationRangeExamples.pathTy (.rvar 0) := by
  exact ⟨Surface.CheckOperationRangeExamples.nested_open_checked, by simp [Surface.CheckOperationRangeExamples.hostTy,
    Surface.CheckOperationRangeExamples.pathTy]⟩

def nestedCode : Comp := .handle (.ret (.const .unit))
  [.mk (.user "fetch") 1 0
    (.handle (.ret (.const .unit))
      [.mk (.user "fetch") 1 0
        (.ret (.lam ["inner", "outer", "caller"]
          [pathTy (.rvar 0), pathTy (.rvar 1), .scoped "Scope.HostIn" .host (.rvar 2)]
          (.ret (.const .unit)))) 1]) 1]

/-- 外の関数の具体化は二つの節の変数を飛ばし、最内側の0と1を保つ。 -/
theorem nested_code_keeps_two_binders (r : RangeExpr) : nestedCode.instR [r] =
    .handle (.ret (.const .unit))
      [.mk (.user "fetch") 1 0
        (.handle (.ret (.const .unit))
          [.mk (.user "fetch") 1 0
            (.ret (.lam ["inner", "outer", "caller"]
              [pathTy (.rvar 0), pathTy (.rvar 1), .scoped "Scope.HostIn" .host (.fixed r)]
              (.ret (.const .unit)))) 1]) 1] := by rfl

/-- 個数と種類の誤りは核の適合の証拠も作れない。 -/
theorem wrong_ranges_not_fit : ¬ RangesFit [] operation.rkinds ∧ ¬ RangesFit [.secrets] [.host] := by
  constructor
  · intro h; cases h.1
  · intro h
    have hi := h.2.1 0 .secrets .host rfl rfl
    cases hi


/-! ## 同じ具体的なプログラムでの捕捉・再開・保存

範囲実引数は一つの path 範囲であり、引数と結果はともに `List (PathIn R)` である。
値には空の List を用い、外部応答や利用者の処理の成功を追加の前提にしない。 -/
namespace Execution

abbrev resultTy : Ty := .list (pathTy (.fixed .top))
abbrev builtins : Builtins := Model.builtins
abbrev paths : PathEnv := RangeProgramExamples.paths

def program : Program where
  defs := fun _ => none
  cons := fun _ => none
  ops := fun o => if o = "fetch" then some operation else none
  effects := fun l => if l = "Source" then some ["fetch"] else none
  classes := fun _ => none
  impls := fun _ => none

private theorem external_wf : program.ExternalWF :=
  ⟨by simp [program], by intro k d h; cases h⟩

/-- 同じ操作宣言の非空の種類列と、署名の全ての形成条件。 -/
theorem wellFormed : program.WellFormed where
  defs := by intro f d h; cases h
  cons := by intro c cd h; cases h
  ops := by
    intro o od h
    simp only [program] at h
    split at h
    · cases h
      constructor
      · simp [operation, NamesWF]
      · constructor
        · simp [operation]
        · constructor
          · rfl
          · constructor
            · simp [operation, OpDecl.tel, signatureTel, pathTy,
                MethodRangeExamples.pathTy, Ty.SourceScoped, Ty.WF, Tel.WF, Ty.WFList,
                Ty.RowsIn, Tel.RowsIn, Ty.RowsInList, Ty.RangesScoped, Tel.RangesScoped,
                Eff.RowsIn, Eff.RangesScoped, rangesScopedTypes, Eff.WF,
                Eff.Canonical, Eff.norm, RangeIx.WF]
              intro name ix h
              cases ix <;> simp_all
            · constructor
              · simp [operation, OpDecl.tel, signatureTel, Ty.RowsInList, Tel.RowsIn,
                  Ty.RowsIn, Eff.RowsIn]
              · constructor
                · simp [operation, OpDecl.tel, signatureTel, Ty.HasKind, kindsTel,
                    kindsEff, kindsList, TypeCtx.kinds, TypeCtx.values]
                · constructor <;> simp [operation, OpDecl.tel, signatureTel, Ty.WF,
                    Tel.WF, Ty.WFList, Eff.WF, Eff.Canonical, Eff.norm,
                    Ty.Sorted, Tel.Sorted, sortedEff, sortedTys, Ty.Declared, Tel.Declared,
                    declaredEff, declaredTys, TypeCtx.values, RangeIx.WF]
    · cases h
  classes := by intro c cd h; cases h
  impls := by intro i id h; cases h
  metadata := by intro d info h; cases h
  external := external_wf

theorem wellTyped : program.WellTyped builtins where
  variance := ⟨(by intro d info h; cases h), (by intro c cd h; cases h)⟩
  external := external_wf
  defs := by intro f d h; cases h
  impls := by intro i id h; cases h

theorem effectsOk : program.EffectsOk builtins := by
  refine ⟨?_, ?_, ?_⟩
  · intro l os o hl ho
    simp only [program] at hl
    split at hl
    · cases hl
      have he : o = "fetch" := List.mem_singleton.mp ho
      subst o
      exact ⟨operation, by simp [program], by simpa [operation] using (show l = "Source" from by assumption).symm⟩
    · cases hl
  · intro o od ho
    simp only [program] at ho
    split at ho
    · cases ho
      exact ⟨["fetch"], by simp [program, operation], by simp_all⟩
    · cases ho
  · intro l os hl
    simp only [program] at hl
    split at hl
    · rename_i he
      subst l
      rfl
    · cases hl

theorem core : builtins.CoreAssumptions program :=
  (Model.scopeConditions program).core
    ⟨by intro _ _ _ _ _ _ _ _ _ _ h; simp [Program.externalFunction, program] at h,
     by intro _ _ _ _ _ _ _ _ h; simp [Program.externalFunction, program] at h,
     by intro _ _ _ _ _ _ _ _ _ _ h; simp [Program.externalFunction, program] at h⟩
    (by intro Ψ v o _ h; cases h) (Model.normalRanges program)

def clause : Clause := .mk (.user "fetch") 1 0 (.resume (.var 0) (.var 1)) 1
def call : Comp := .app (.op "fetch" [] [.fixed .top]) [.list []]
def source : Comp := .handle call [clause]
def closure : Closure := Closure.pure source

private theorem result_annotation {C Γ} : Ty.Annotation program C Γ resultTy := by
  constructor <;> trivial

private theorem tel_eq : operation.instTel [.top] =
    .param "paths" resultTy (.done resultTy (Eff.single "Source")) := by
  simp [operation, OpDecl.instTel, OpDecl.tel, signatureTel, resultTy, pathTy,
    MethodRangeExamples.pathTy, Tel.instR, Tel.substRAt, Tel.mapRanges,
    Tel.rawMapRanges, Ty.rawMapRanges, Eff.rawMapRanges, mapIx, rangeAt,
    Tel.norm, Ty.norm, Eff.norm, Eff.single]
  classical
  funext a
  apply Bool.eq_iff_iff.mpr
  simp only [mapRangeAtoms, decide_eq_true_eq]
  constructor
  · rintro ⟨y, hy, hm⟩
    split at hy
    · have hn := of_decide_eq_true hy
      simpa [mapAtomRanges, mapIx, hn] using hm.symm
    · contradiction
  · intro ha
    subst a
    exact ⟨.name "Source" .top, by decide, rfl⟩

private theorem instantiated_eq : instantiatedTel (operation.instTel [.top]) [] [] =
    .param "paths" resultTy (.done resultTy (Eff.single "Source")) := by
  rw [tel_eq]
  simp [instantiatedTel, Tel.bind, Tel.rawBind, Ty.rawBind, Eff.rawBind, typeEnvAt,
    Tel.norm, Ty.norm, Eff.norm, Eff.single, resultTy, pathTy, MethodRangeExamples.pathTy,
    substAtoms_nil, instAtoms_nil, rowFails, rawBindTys]

private theorem signature_instance :
    SignatureInstance program [] [] (operation.instTel [.top]) [] [] [] := by
  constructor
  · rw [tel_eq]; trivial
  · simp [TypeAnnotations]
  · exact ⟨rfl, by intro i a k ha; cases ha⟩
  · intro e he; cases he
  · intro e he; cases he
  · rw [instantiated_eq]
    constructor <;> simp [Ty.WF, Tel.WF, Ty.WFList, RangeIx.WF, Eff.WF, Eff.Canonical,
      Eff.single, Eff.norm, Ty.Sorted, Tel.Sorted, sortedEff, sortedTys, Ty.Declared,
      Tel.Declared, declaredEff, declaredTys]
  · intro a ha; cases ha
  · intro e he; cases he

theorem call_typed : HasTypeC program builtins StoreTy.empty [] [] [] none
    call resultTy (Eff.single "Source") := by
  have hop := HasTypeVQ.V_OpR (P := program) (B := builtins) (Ψ := StoreTy.empty)
    (Q := Qempty) (C := []) (Γ := []) (Φ := []) (od := operation)
    (o := "fetch") (r := .top) (rs := []) (ts := [])
    (by simp [program]) (by simp [operation, NamesWF]) (RangesFit.top [.path])
    ⟨rfl, by intro i t p h; cases h⟩ signature_instance
  rw [instantiated_eq] at hop
  refine .C_DependentApp hop (.param result_annotation ?_ ?_)
  · exact .V_List .nil ⟨RangeExpr.top_wf, RangeExpr.top_canonical⟩ trivial trivial
  · simpa [Tel.argumentsEnv, valEnv, Tel.bind, Tel.rawBind, Ty.rawBind, Eff.rawBind,
      Tel.norm, Ty.norm,
      Eff.norm, Eff.single, resultTy, pathTy, MethodRangeExamples.pathTy,
      instAtoms_nil, substAtoms_nil, rowFails] using
      (show HasTypeTelArgsQ program builtins StoreTy.empty Qempty [] [] [] []
        (.done resultTy (Eff.single "Source")) resultTy (Eff.single "Source") from
        .done (by constructor <;> simp [Ty.WF, Tel.WF, Ty.WFList, RangeIx.WF, Eff.WF,
          Eff.Canonical, Eff.single, Eff.norm, Ty.Sorted, Tel.Sorted, sortedEff, sortedTys,
          Ty.Declared, Tel.Declared, declaredEff, declaredTys]))

private theorem fit_singleton {us : List RangeExpr} (h : RangesFit us operation.rkinds) :
    ∃ r, us = [r] := by
  have hl : us.length = 1 := h.1
  cases us with
  | nil => contradiction
  | cons r rs =>
    have hr : rs = [] := List.length_eq_zero_iff.mp (by simpa using hl)
    subst rs
    exact ⟨r, rfl⟩

theorem source_typed : HasTypeC program builtins StoreTy.empty [] [] [] none
    source resultTy Eff.empty := by
  refine .C_Handle call_typed ?_ ?_
  · constructor
    · intro a ha
      cases a with
      | rho i => cases ha
      | name l ix =>
        have he : (.name l ix : Atom) = .name "Source" .top := by
          simpa [Eff.mem, Eff.test, Eff.single, Eff.atoms] using ha
        cases he
        simp [Eff.mem, Eff.test, Eff.atoms, Eff.union, Eff.empty, handled, effOps,
          program, clause, handles, Clause.op, issuesSelected, Eff.norm, Eff.fails]
    · intro t ht
      obtain ⟨u, hu, _⟩ := ht
      cases hu
  · refine .consRanges (od := operation) (nr := 0) (by simp [program]) rfl
      (by simp [operation, NamesWF]) rfl rfl ?_ ?_ .nil
    · intro us hu
      obtain ⟨r, rfl⟩ := fit_singleton hu
      simp [operation, OpDecl.sigR, OpSig.WF, BinderTypes.LocalWF, Ty.instR,
        Ty.substRAt, Ty.mapRanges, Ty.rawMapRanges, Ty.norm, mapIx, rangeAt,
        pathTy, MethodRangeExamples.pathTy, Ty.WF, TypeCtx.values, RangeIx.WF,
        hu.2.2 r (by simp)]
    · intro us hu
      obtain ⟨r, rfl⟩ := fit_singleton hu
      simp only [operation, OpDecl.sigR, TypeCtx.values, List.map_nil,
        List.nil_append, List.length_nil,
        liftMany, Option.map_none]
      change HasTypeC program builtins (hideBuilders StoreTy.empty) []
        [some (.cont (.list (pathTy (.fixed r))) resultTy Eff.empty),
         some (.list (pathTy (.fixed r)))] [] none
        (.resume (.var 0) (.var 1)) resultTy Eff.empty
      exact .C_Resume rfl (.V_Var rfl (by simp [Ordinary, Ty.core])) trivial

/-- 全起点を束縛した同じ経路環境で、到達集合ごとの準備を満たす。 -/
theorem prepared : InitialPrepared program builtins paths (.run closure [] Store.empty) := by
  refine ⟨⟨by decide, ?_⟩⟩
  intro r _
  cases r with
  | base b => cases b <;> exact ⟨[], rfl⟩
  | secrets => rfl

theorem start : StartCondition program builtins paths closure :=
  StartCondition.of_noLamNames source_typed (by trivial)
    (by simp [source, call, clause, Comp.ClosedNoLamNames, Val.ClosedNoLamNames,
      Val.ClosedNoLamNamesList, Clause.ClosedNoLamNamesList, RangeIx.WF, RangeExpr.WF,
      Scope.Domain.Range.WF]) prepared
    (by simp [source, call, clause, Comp.RangesScoped, Val.RangesScoped,
      Val.RangesScopedList, Clause.RangesScopedList, RangeIx.WF])

theorem closure_typed : ClosureTy program builtins StoreTy.empty [] none closure resultTy Eff.empty :=
  ClosureTy.pure source_typed result_annotation.done_empty
    (by intro r h; cases h) rfl (by intro r h; cases h)

theorem initial : StateTyE program builtins paths Eff.empty (.run closure [] Store.empty) :=
  state_initial_typing program builtins paths wellFormed wellTyped core _ _ _ closure_typed start

def calling : State := .run (Closure.pure call) [.handleF Capture.empty [clause]] Store.empty
def capturedStore : Store := Store.empty.set 0 (.cont [.handleF Capture.empty [clause]])
def captured : State := .run
  (Closure.mk (Capture.empty.extendMany [.list [], .loc 0])
    ((clause.body.instR [.top]).substTy [] [])) [.drop 0] capturedStore
def resumed : State := .run (Closure.pure (.ret (.list [])))
  [.handleF Capture.empty [clause], .drop 0] (capturedStore.set 0 .used)

theorem handle_step : Step program builtins paths (.run closure [] Store.empty) none calling :=
  .E_Handle rfl

/-- 同じ具体的な操作を捕捉し、範囲を具体化してから引数と継続を捕捉する。 -/
theorem operation_step : Step program builtins paths calling none captured := by
  exact .E_Op (μ := Store.empty) (hcap := Capture.empty) (h := [clause]) (o := "fetch")
    (q := Closure.pure call) (ws := [.list []]) (ts := []) (rs := [.top])
    (k1 := []) (k2 := []) (c := clause) (κ := 0)
    rfl ⟨rfl, rfl, by intro cap h hm; cases hm⟩ rfl rfl

/-- 捕捉直後の閉包は、同じ List を捕捉した継続へ渡して再開する。 -/
theorem captured_view :
    (Closure.mk (Capture.empty.extendMany [.list [], .loc 0])
      ((clause.body.instR [.top]).substTy [] [])).view =
      .resume (.loc 0) (.list []) := by rfl

theorem resume_step : Step program builtins paths captured none resumed := by
  exact .E_Resume (μ := capturedStore) (κ := 0) (k' := [.handleF Capture.empty [clause]])
    captured_view (by simp [capturedStore, Store.set])

/-- 開始から捕捉と再開までを一続きにし、同じ全前提から各段の保存を得る。 -/
theorem guarantees :
    StateTy program builtins paths (.run closure [] Store.empty) ∧
    ((.run closure [] Store.empty : State).Final ∨
      ∃ l s', Step program builtins paths (.run closure [] Store.empty) l s') ∧
    Steps program builtins paths (.run closure [] Store.empty) [] resumed ∧
    StateTy program builtins paths captured ∧ StateTy program builtins paths resumed := by
  have ht : StateTy program builtins paths (.run closure [] Store.empty) :=
    ⟨by decide, Eff.empty, ⟨rfl, by intro a ha; cases ha⟩, initial⟩
  have hc := legacy_preservation program builtins paths wellFormed wellTyped effectsOk core
    _ _ _ ht handle_step
  have ho := legacy_preservation program builtins paths wellFormed wellTyped effectsOk core
    _ _ _ hc operation_step
  have hr := legacy_preservation program builtins paths wellFormed wellTyped effectsOk core
    _ _ _ ho resume_step
  exact ⟨ht, legacy_progress program builtins paths wellFormed wellTyped effectsOk core Model.legacyKinds _ ht,
    .cons handle_step (.cons operation_step (.cons resume_step .nil)), ho, hr⟩

end Execution


end
end Benitoite.Release.Refinement.OperationRangeExamples
