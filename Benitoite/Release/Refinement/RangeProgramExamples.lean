import Benitoite.Release.Refinement.MainTheorems
import Benitoite.Release.Refinement.PreparationTargets

/-! # 非空の範囲宣言を持つ核のプログラムと主定理の適用

形成・実装本体・実際の呼出しを同じプログラムで構成し、暫定の空条件の撤去を確認する
（設計書 07-04「Correspondence with 01-12」）。 -/
namespace Benitoite.Release.Refinement.RangeProgramExamples
noncomputable section

abbrev unitTy : Ty := .base .unit

def method : MethSig := ⟨[], 0, [], [], unitTy, Eff.empty, [.path]⟩
def owner : ClassDecl := ⟨.value, [], fun m => if m = "run" then some method else none⟩
def implementation : ImplDecl where
  tparams := []
  dictParams := []
  cls := "Runner"
  target := unitTy
  supers := fun _ => none
  methods := fun m => if m = "run" then some (.ret (.const .unit)) else none

def operation : OpDecl := ⟨"Source", [], [], [], unitTy, [], [.path]⟩
def program : Program where
  defs := fun _ => none
  cons := fun _ => none
  ops := fun o => if o = "fetch" then some operation else none
  effects := fun l => if l = "Source" then some ["fetch"] else none
  classes := fun c => if c = "Runner" then some owner else none
  impls := fun i => if i = "runner" then some implementation else none

/-- 二つの宣言はいずれも非空の範囲パラメータを持つ。 -/
theorem nonempty_ranges : operation.rkinds ≠ [] ∧ method.rkinds ≠ [] := by decide

abbrev builtins : Builtins := Model.builtins

theorem external_wf : program.ExternalWF := ⟨by simp [program], by intro k d h; cases h⟩

private theorem unit_annotation {C Γ} : Ty.Annotation program C Γ unitTy := ⟨trivial,trivial,trivial⟩

private theorem empty_atoms (ρ : Nat → RangeIx) :
    mapRangeAtoms ρ (fun _ => false) = (fun _ => false) := by
  funext a
  simp [mapRangeAtoms]

private theorem range_done (rs : List RangeExpr) :
    rangeTel rs (.done unitTy Eff.empty) = .done unitTy Eff.empty := by
  cases rs <;> simp [rangeTel, Tel.instR, Tel.substRAt, Tel.mapRanges, Tel.rawMapRanges,
    Ty.rawMapRanges, Eff.rawMapRanges, empty_atoms, Tel.norm, Ty.norm, Eff.norm, Eff.empty]

/-- 操作とメソッドの非空の種類列を保って、全ての形成の欄を供給する。 -/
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
            · simp [SignatureScopedR, operation, OpDecl.tel, signatureTel, Ty.SourceScoped,
                Ty.WF, Tel.WF, Ty.WFList, Ty.RowsIn, Tel.RowsIn, Ty.RowsInList, Ty.RangesScoped, Tel.RangesScoped,
                Eff.RowsIn, Eff.RangesScoped, rangesScopedTypes, Eff.single, Eff.WF, Eff.Canonical, Eff.norm]
              intro name ix h
              cases ix <;> simp_all [RangeIx.WF]
            · constructor
              · simp [operation, OpDecl.tel, signatureTel, Tel.RowsIn, Ty.RowsIn, Ty.RowsInList, Eff.RowsIn, Eff.single]
              · constructor
                · simp [operation, OpDecl.tel, signatureTel, Ty.HasKind, kindsTel, kindsEff, kindsList, TypeCtx.kinds, TypeCtx.values]
                · constructor <;> simp [operation, OpDecl.tel, signatureTel, Ty.WF, Tel.WF, Ty.WFList, Eff.WF,
                    Eff.single, Eff.Canonical, Eff.norm, Ty.Sorted, Tel.Sorted, sortedEff, sortedTys,
                    Ty.Declared, Tel.Declared, declaredEff, declaredTys, TypeCtx.values]
    · cases h
  classes := by
    intro c cd hc m ms hm
    simp only [program] at hc
    split at hc
    · cases hc
      simp only [owner] at hm
      split at hm
      · cases hm
        constructor
        · simp [method, NamesWF]
        · constructor
          · simp [method, MethSig.tel, signatureTel, Ty.SourceScoped, Ty.WF, Tel.WF, Ty.WFList,
              Ty.RowsIn, Tel.RowsIn, Ty.RowsInList, Eff.RowsIn, Ty.RangesScoped, Tel.RangesScoped,
              Eff.RangesScoped, rangesScopedTypes, Eff.empty, Eff.WF, Eff.Canonical, Eff.norm]
          · constructor
            · simp [method, MethSig.tel, signatureTel, Tel.RowsIn, Ty.RowsIn, Ty.RowsInList, Eff.RowsIn, Eff.empty]
            · constructor
              · trivial
              · constructor <;> trivial
      · cases hm
    · cases hc
  impls := by
    intro i id hi
    simp only [program] at hi
    split at hi
    · cases hi
      refine ⟨by simp [implementation], ?_, Ty.annotationR_nil.mpr unit_annotation, ?_, ?_, ?_, ?_⟩
      · simp [implementation, Ty.SourceScoped, Ty.WF, Ty.RowsIn, Ty.RangesScoped]
      · simp [implementation, ImplDecl.dictTys, TypeAnnotations]
      · simp [implementation, ImplDecl.dictTys]
      · intro s u h; cases h
      · intro cd m ms body hc hm hb
        simp only [implementation, program, ite_true, Option.some.injEq] at hc
        subst cd
        simp only [owner] at hm
        split at hm
        · cases hm
          simp only [implementation] at hb
          split at hb
          · cases hb; trivial
          · contradiction
        · cases hm
    · cases hi
  metadata := by intro d info h; cases h
  external := external_wf

/-- 実装本体は、呼出しごとの全ての適格な範囲列で型付く。 -/
theorem wellTyped : program.WellTyped builtins where
  variance := ⟨(by intro d info h; cases h), (by intro c cd h; cases h)⟩
  external := external_wf
  defs := by intro f d h; cases h
  impls := by
    intro i id hi
    simp only [program] at hi
    split at hi
    · cases hi
      refine ⟨owner, by simp [program, implementation], ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro m; by_cases hm : m = "run" <;> simp [implementation, owner, hm]
      · intro s; simp [implementation, owner]
      · intro rsI hI
        cases List.eq_nil_of_length_eq_zero hI.1
        trivial
      · simp [implementation, ImplDecl.dictTys, TypeAnnotations]
      · intro m ms hm
        simp only [owner] at hm
        split at hm
        · rename_i he
          cases hm
          refine ⟨.ret (.const .unit), by simp [implementation, he], by simp [method, NamesWF], ?_⟩
          intro rsI hI
          cases List.eq_nil_of_length_eq_zero hI.1
          simp only [implementation, ImplDecl.dictTys, List.map_nil, bindParams, TypeCtx.values,
            List.nil_append, List.length_nil, Tel.shiftV_zero, method, MethSig.tel, signatureTel,
            Tel.bind, Tel.rawBind, Tel.norm, Ty.rawBind, Ty.norm, Eff.rawBind, typeEnvAt,
            instAtoms_nil, substAtoms_nil, rowFails, rawBindTys, Eff.empty, Eff.norm]
          change TelBodyTyR program builtins StoreTy.empty (QTel method.tel) [.path] [] [] []
            (.done unitTy Eff.empty) (.ret (.const .unit))
          simp only [TelBodyTyR, List.cons_ne_nil, ↓reduceIte]
          intro rs hr
          rw [range_done]
          have hcode : Comp.instR rs (.ret (.const .unit)) = .ret (.const .unit) := by
            cases rs <;> rfl
          rw [hcode]
          exact .done (.C_Return (.V_Const trivial))
        · cases hm
      · intro s hs; simp [owner] at hs
    · cases hi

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

def source : Comp := .meth (.dict "runner" [] []) "run" [] [] [] [.fixed .top]
def closure : Closure := Closure.pure source

theorem source_typed : HasTypeC program builtins StoreTy.empty [] [] [] none source unitTy Eff.empty := by
  have hd : HasTypeVQ program builtins StoreTy.empty Qempty [] [] [] (.dict "runner" [] []) (.dict "Runner" unitTy) := by
    have hh := HasTypeVQ.V_Dict (P := program) (B := builtins) (Ψ := StoreTy.empty)
      (Q := Qempty) (C := []) (Γ := []) (Φ := []) (ts := []) (vs := [])
      (i := "runner") (id := implementation) (by simp [program]) (by exact ⟨rfl, by intro i t p h; cases h⟩)
      (by simp [TypeAnnotations]) ⟨rfl, by intro i a k h; cases h⟩
      (by simp [implementation, ImplDecl.dictTys]) (by trivial) .nil
      (by constructor <;> simp [Ty.WF, Ty.Sorted, Ty.Declared, program, owner, implementation, Ty.subst, Ty.substAt, substTypeAt, Ty.bind, Ty.rawBind, Ty.norm, unitTy])
      (rs := []) (RangesFit.nil_iff.mpr rfl)
    simpa [implementation, Ty.subst, Ty.substAt, substTypeAt, Ty.bind, Ty.rawBind, Ty.norm] using hh
  refine .C_MethR (r := .top) (rs := []) (ms := method) (cd := owner) hd
    (by simp [program]) (by simp [owner]) (by simp [method, NamesWF])
    ⟨rfl, by intro i t p h; cases h⟩ ?_ ?_ ?_ .nil unit_annotation (RangesFit.top [.path])
  · constructor
    · trivial
    · intro t ht; cases List.mem_singleton.mp ht; exact unit_annotation
    · refine ⟨rfl, ?_⟩
      intro i a k ha hk
      cases i with
      | zero =>
        simp only [method, owner, TypeCtx.kinds, List.map_nil, List.nil_append,
          List.getElem?_cons_zero, Option.some.injEq] at ha hk
        subst a; subst k
        exact ⟨trivial, by trivial⟩
      | succ i => simp [method, TypeCtx.kinds] at hk
    · intro e he; cases he
    · intro e he; cases he
    · constructor <;> trivial
    · intro t ht; cases List.mem_singleton.mp ht; trivial
    · intro e he; cases he
  · simp [MethodRowsAdmissible, method, Ty.RowsInList, Qsig, QTys, QTy, QEff, Qempty, RowTransport,
      Eff.RowsIn, Eff.empty]
  · simp [method, MethSig.instTel, MethSig.tel, signatureTel, Tel.instR, Tel.substRAt,
      Tel.mapRanges, Tel.rawMapRanges, Ty.rawMapRanges, Eff.rawMapRanges, empty_atoms,
      instantiatedTel, Tel.bind, Tel.rawBind, Ty.rawBind, Eff.rawBind, typeEnvAt,
      Tel.norm, Ty.norm, Eff.norm, Eff.empty, substAtoms_nil, instAtoms_nil, rowFails,
      Tel.arguments]

/-- 全起点を束縛した具体環境。準備の条件を任意の到達集合について満たす。 -/
def paths : PathEnv := ⟨[], [], [], some [], some [], some []⟩

theorem prepared : InitialPrepared program builtins paths (.run closure [] Store.empty) := by
  refine ⟨⟨by decide, ?_⟩⟩
  intro r _
  cases r with
  | base b => cases b <;> exact ⟨[], rfl⟩
  | secrets => rfl

theorem start : StartCondition program builtins paths closure :=
  StartCondition.of_noLamNames source_typed (by trivial)
    (by simp [source, Comp.ClosedNoLamNames, Val.ClosedNoLamNames, Val.ClosedNoLamNamesList,
      RangeIx.WF, RangeExpr.WF, Scope.Domain.Range.WF]) prepared
    (by simp [source, Comp.RangesScoped, Val.RangesScoped, Val.RangesScopedList, RangeIx.WF])

theorem closure_typed : ClosureTy program builtins StoreTy.empty [] none closure unitTy Eff.empty :=
  ClosureTy.pure source_typed unit_annotation.done_empty (by intro r h; cases h) rfl (by intro r h; cases h)

theorem initial : StateTyE program builtins paths Eff.empty (.run closure [] Store.empty) :=
  state_initial_typing program builtins paths wellFormed wellTyped core _ _ _ closure_typed start

/-- 非空のメソッド範囲列を実装本体へ具体化する実際の遷移。 -/
theorem method_step : ∃ s', Step program builtins paths (.run closure [] Store.empty) none s' := by
  refine ⟨_, .E_Meth (rs := [.top]) (rsI := []) (body := .ret (.const .unit)) (id := implementation) (cd := owner) (ms := method)
    rfl (by simp [program]) (by simp [implementation]) (by simp [program, implementation])
    (by simp [owner]) rfl rfl rfl rfl rfl⟩

/-- 同じ非空のプログラムで開始・進行・実遷移・保存を同時に使う。 -/
theorem guarantees :
    StateTy program builtins paths (.run closure [] Store.empty) ∧
    ((.run closure [] Store.empty : State).Final ∨ ∃ l s', Step program builtins paths (.run closure [] Store.empty) l s') ∧
    ∃ s', Step program builtins paths (.run closure [] Store.empty) none s' ∧ StateTy program builtins paths s' := by
  have hσ : paths.Valid := by decide
  have ht : StateTy program builtins paths (.run closure [] Store.empty) :=
    ⟨hσ, Eff.empty, ⟨rfl, by intro a ha; cases ha⟩, initial⟩
  obtain ⟨s', hs⟩ := method_step
  exact ⟨ht, legacy_progress program builtins paths wellFormed wellTyped effectsOk core Model.legacyKinds _ ht,
    s', hs, legacy_preservation program builtins paths wellFormed wellTyped effectsOk core _ _ _ ht hs⟩

end
end Benitoite.Release.Refinement.RangeProgramExamples
