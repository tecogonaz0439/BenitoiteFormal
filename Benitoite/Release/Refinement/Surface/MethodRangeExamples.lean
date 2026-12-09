import Benitoite.Release.Refinement.Surface.Property1

/-! # 非空の範囲列を持つメソッドの局所の表層導出

受け取った辞書の選択を保ち、メソッド自身の範囲列を一つ固定して名前を値にする。
プログラム全体の暫定条件には依存しない。
-/
namespace Benitoite.Release.Refinement.Surface.MethodRangeExamples
noncomputable section

abbrev unitTy : Ty := .base .unit

def signature : MethSig where
  tparams := []
  neffs := 0
  names := ["value"]
  params := [unitTy]
  ret := unitTy
  eff := Eff.empty
  rkinds := [.path]

def owner : ClassDecl := ⟨.value, [], fun m => if m = "probe" then some signature else none⟩

def declarations : Declarations where
  funs := fun _ => none
  cons := fun _ => none
  classes := fun c => if c = "Probe" then some owner else none

def builtins : Builtins where
  sig := fun _ => none
  delta := fun _ _ _ _ _ => none
  ioResponse := fun _ _ _ _ _ _ => False
  releaseResponse := fun _ _ => False
  isResource := fun _ => false
  effects := fun _ => none
  sat := fun _ _ _ => True
  refGet := "get"
  refSet := "set"

def context : Ctx := [some (.dict "Probe" unitTy)]
def telescope : Tel := .param "value" unitTy (.done unitTy Eff.empty)
def source : Expr := .methName (.local 0) "probe" [] [] [] ["value"] [unitTy] unitTy Eff.empty [.fixed .top]
def functionType : Ty := .fn ["value"] [unitTy] unitTy Eff.empty

private theorem empty_atoms (ρ : Nat → RangeIx) :
    mapRangeAtoms ρ (fun _ => false) = (fun _ => false) := by
  funext a
  simp [mapRangeAtoms]

private theorem inst_tel : signature.instTel [.top] = telescope := by
  simp [signature, MethSig.instTel, MethSig.tel, signatureTel, telescope, unitTy,
    Tel.instR, Tel.substRAt, Tel.mapRanges, Tel.rawMapRanges, Ty.rawMapRanges,
    Eff.rawMapRanges, Eff.empty, empty_atoms, Tel.norm, Ty.norm, Eff.norm]

private theorem instantiate_tel : instantiatedTel telescope [unitTy] [] = telescope := by
  simp [instantiatedTel, telescope, unitTy, Tel.bind, Tel.rawBind, Ty.rawBind,
    Eff.rawBind, Eff.empty, typeEnvAt, substAtoms_nil, instAtoms_nil, rowFails,
    Tel.norm, Ty.norm, Eff.norm]

private theorem unit_annotation (Γ : Ctx) : Ty.Annotation declarations.core [] Γ unitTy := by
  constructor <;> simp [unitTy, Ty.WF, Ty.Sorted, Ty.Declared]

private theorem tel_annotation (Γ : Ctx) : Ty.Annotation declarations.core [] Γ (.dependentFn telescope) := by
  constructor <;> simp [telescope, unitTy, Ty.WF, Tel.WF, Ty.WFList, NamesWF,
    Eff.WF, Eff.Canonical, Eff.norm, Eff.empty, Ty.Sorted, Tel.Sorted,
    sortedEff, sortedTys, Ty.Declared, Tel.Declared, declaredTys, declaredEff]

private theorem done_annotation (Γ : Ctx) :
    Ty.Annotation declarations.core [] Γ (.dependentFn (.done unitTy Eff.empty)) := by
  constructor <;> simp [unitTy, Ty.WF, Tel.WF, Ty.WFList, Eff.WF, Eff.Canonical, Eff.norm,
    Eff.empty, Ty.Sorted, Tel.Sorted, sortedEff, sortedTys, Ty.Declared, Tel.Declared, declaredTys, declaredEff]

private theorem fn_annotation (Γ : Ctx) : Ty.Annotation declarations.core [] Γ functionType := by
  constructor <;> simp [functionType, unitTy, Ty.WF, Ty.WFList, NamesWF,
    Eff.WF, Eff.Canonical, Eff.norm, Eff.empty, Ty.Sorted, sortedTys,
    sortedEff, Ty.Declared, declaredTys, declaredEff]

/-- 自身の範囲列が非空でも、辞書の型と選択は同じである。 -/
theorem head_typed : CallHeadTy declarations builtins Qempty [] context source telescope [] := by
  have hi : SignatureInstance declarations.core [] context (signature.instTel [.top]) [.value] [unitTy] [] := by
    rw [inst_tel]
    constructor
    · exact (tel_annotation []).wf
    · intro a ha; simp only [List.mem_singleton] at ha; subst a; exact unit_annotation _
    · refine ⟨rfl, ?_⟩
      intro i a k ha hk
      cases i with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at ha hk; subst a; subst k; trivial
      | succ i => simp at ha
    · simp [RowAnnotations]
    · simp
    · rw [instantiate_tel]; exact tel_annotation _
    · simp [unitTy, Ty.RangesScoped]
    · simp
  have hh := CallHeadTy.methRanges (D := declarations) (B := builtins) (Q := Qempty) (C := [])
    (Γ := context) (d := .local 0) (cl := "Probe") (τ := unitTy) (cd := owner) (m := "probe")
    (ms := signature) (ss := []) (es := []) (us := []) (names := ["value"]) (ps := [unitTy]) (rt := unitTy) (et := Eff.empty) (rs := [.top])
    (.local rfl) rfl rfl (by simp [signature, NamesWF])
    (by exact ⟨rfl, by intros i a p ha; cases i <;> cases ha⟩) hi
    (by simp [MethodRowsAdmissible, signature, Qsig, QTys, QTy, QEff, RowTransport, Eff.RowsIn, Ty.RowsInList, Eff.empty, Benitoite.Release.Qempty])
    (RangesFit.top [.path])
  simpa only [source, inst_tel, List.nil_append, List.map_cons, List.map_nil, instantiate_tel] using hh

private theorem one_argument {Γ0 Γ : Ctx} {k : Nat}
    (hv : Γ[0]? = some (some unitTy)) :
    ValsTel declarations builtins [] Γ0 k Γ [] [.var 0] telescope unitTy Eff.empty := by
  refine .param (unit_annotation _) (.var hv (by simp [Ordinary, unitTy, Ty.core])) .refl ?_
  have he : Tel.bind (Tel.argumentsEnv (.var 0)) (.done unitTy Eff.empty) = .done unitTy Eff.empty := by
    simp [Tel.bind, Tel.argumentsEnv, valEnv, Tel.rawBind, Ty.rawBind, unitTy, Eff.rawBind, Eff.empty, substAtoms_nil,
      instAtoms_nil, rowFails, Tel.norm, Ty.norm, Eff.norm]
  rw [he]
  exact .done (done_annotation _)

/-- 名前を値にする位置で、非空の列を固定する。 -/
theorem value_typed (op : OpPrim) :
    HasTypeQ declarations builtins op Qempty [] [] context [] none .other source functionType Eff.empty := by
  have hq : outerParams [unitTy] 0 = [unitTy] := by simp [outerParams, unitTy, Ty.renameValues]
  rw [show functionType = .fn ["value"] (outerParams [unitTy] 0) unitTy Eff.empty by rw [hq]; rfl]
  refine .E_MethName (r' := unitTy) (e' := Eff.empty) head_typed (by simp [hq, NamesWF]) (by rw [hq]; exact fn_annotation _)
    ?_ ?_ ?_ (by rfl)
  all_goals (try rw [hq])
  · simpa [boundVars, telescope, Tel.shiftV, unitTy, Ty.shiftV, Eff.shiftV,
      bindParams, liftMany_one, List.map_nil, Eff.empty] using
      (one_argument (Γ0 := hideConts context) (Γ := bindParams (hideConts context) [unitTy])
        (k := 1) (by simp [bindParams, unitTy, Ty.shiftV]))
  · exact .refl
  · simpa [Eff.shiftV, Eff.empty] using Eff.Covers.refl (bindParams (hideConts context) [unitTy]) [] Eff.empty

/-- 直接呼出しでも同じ非空の列を頭に保持する。 -/
theorem call_typed (op : OpPrim) :
    HasTypeQ declarations builtins op Qempty [] [] context [] none .other
      (.call source [none] [0] (.cons .unit .nil)) unitTy Eff.empty := by
  refine .E_CallDirectValues (r := unitTy) (e := Eff.empty) head_typed rfl rfl ?_ ?_ .refl
    (Eff.Covers.refl _ _ _) (unit_annotation _)
  · simp [CallOk, telescope, Tel.names, telBinders]
  · simp only [recordFields, fieldAt, DictEv.toValList, List.map_nil, List.nil_append]
    refine .param (unit_annotation _) (.const trivial) .refl ?_
    change ValsTel declarations builtins [] context 0 context [] []
      (Tel.bind (Tel.argumentsEnv (.const .unit)) (.done unitTy Eff.empty)) unitTy Eff.empty
    have he : Tel.bind (Tel.argumentsEnv (.const .unit)) (.done unitTy Eff.empty) = .done unitTy Eff.empty := by
      simp [Tel.bind, Tel.argumentsEnv, valEnv, Tel.rawBind, Ty.rawBind, unitTy, Eff.rawBind,
        Eff.empty, substAtoms_nil, instAtoms_nil, rowFails, Tel.norm, Ty.norm, Eff.norm]
    rw [he]
    exact .done (done_annotation _)

/-- パイプも同じ具体化を使い、名前を値にする形を禁止しない。 -/
theorem pipe_typed (op : OpPrim) :
    HasTypeQ declarations builtins op Qempty [] [] context [] none .other
      (.pipe .unit source) unitTy Eff.empty := by
  refine .E_PipeApplyDirect (r := unitTy) (e := Eff.empty) (by trivial) head_typed .E_Unit ?_ .refl ?_
    (unit_annotation _)
  · simpa [telescope, Tel.shiftV, unitTy, Ty.shiftV, Eff.shiftV, liftMany_one, Eff.empty] using
      (one_argument (Γ0 := context) (Γ := bindParams context [unitTy]) (k := 1)
        (by simp [bindParams, unitTy, Ty.shiftV]))
  · simpa [Eff.shiftV, Eff.empty] using Eff.Covers.refl (bindParams context [unitTy]) [] Eff.empty

end
end Benitoite.Release.Refinement.Surface.MethodRangeExamples
