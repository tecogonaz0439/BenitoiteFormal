import Benitoite.Release.Refinement.RangeProgramExamples
import Benitoite.Release.Refinement.Surface.CheckMethodRangeExamples

/-! # 同じ辞書と実装を、異なる二つの範囲で呼ぶ例 -/
namespace Benitoite.Release.Refinement.MethodRangeExamples
noncomputable section

abbrev pathTy (ix : RangeIx) : Ty := .scoped "Scope.PathIn" .path ix

def method : MethSig := ⟨[], 0, ["path"], [pathTy (.rvar 0)], pathTy (.rvar 0), Eff.empty, [.path]⟩
def owner : ClassDecl := ⟨.value, [], fun m => if m = "load" then some method else none⟩
/-- 本体にも範囲の注釈があり、具体化で型とコードの両方が変わる。 -/
def body : Comp := .app (.lam ["path"] [pathTy (.rvar 0)] (.ret (.var 0))) [.var 0]
def implementation : ImplDecl where
  tparams := []
  dictParams := []
  cls := "Store"
  target := .base .unit
  supers := fun _ => none
  methods := fun m => if m = "load" then some body else none

def program : Program where
  defs := fun _ => none
  cons := fun _ => none
  ops := fun _ => none
  effects := fun _ => none
  classes := fun c => if c = "Store" then some owner else none
  impls := fun i => if i = "store" then some implementation else none

abbrev builtins := RangeProgramExamples.builtins

def telescope (ix : RangeIx) : Tel := .param "path" (pathTy ix) (.done (pathTy ix) Eff.empty)
def context (r : RangeExpr) : Ctx := [some (.dict "Store" (.base .unit)), some (pathTy (.fixed r))]
def call (r : RangeExpr) : Comp := .meth (.var 0) "load" [] [] [.var 1] [.fixed r]

private theorem empty_atoms (ρ : Nat → RangeIx) :
    mapRangeAtoms ρ (fun _ => false) = (fun _ => false) := by
  funext a; simp [mapRangeAtoms]

theorem method_instTel (r : RangeExpr) : method.instTel [r] = telescope (.fixed r) := by
  simp [method, MethSig.instTel, MethSig.tel, signatureTel, telescope,
    Tel.instR, Tel.substRAt, Tel.mapRanges, Tel.rawMapRanges, Ty.rawMapRanges,
    Eff.rawMapRanges, empty_atoms, mapIx, rangeAt, Tel.norm, Ty.norm, Eff.norm, Eff.empty]

private theorem instantiated_tel (r : RangeExpr) :
    instantiatedTel (telescope (.fixed r)) [.base .unit] [] = telescope (.fixed r) := by
  simp [instantiatedTel, telescope, Tel.bind, Tel.rawBind, Ty.rawBind, Eff.rawBind,
    typeEnvAt, substAtoms_nil, instAtoms_nil, rowFails, Tel.norm, Ty.norm, Eff.norm, Eff.empty]

private theorem path_annotation (r : RangeExpr) (hw : r.WF ∧ r.Canonical) (Γ : Ctx) :
    Ty.Annotation program [] Γ (pathTy (.fixed r)) :=
  ⟨hw, trivial, trivial⟩

private theorem signature (r : RangeExpr) (hw : r.WF ∧ r.Canonical) :
    SignatureInstance program [] (context r) (method.instTel [r]) [.value] [.base .unit] [] := by
  rw [method_instTel]
  constructor
  · simp [telescope, Ty.WF, Ty.WFList, Tel.WF, Eff.WF, Eff.Canonical, Eff.norm, Eff.empty, RangeIx.WF, hw]
  · intro a ha; cases List.mem_singleton.mp ha; exact ⟨trivial, trivial, trivial⟩
  · refine ⟨rfl, ?_⟩
    intro i a k ha hk
    cases i with
    | zero => cases ha; cases hk; exact ⟨trivial, by intro h; trivial⟩
    | succ i => simp at ha
  · intro e he; cases he
  · intro e he; cases he
  · rw [instantiated_tel]
    constructor <;> simp [telescope, Ty.WF, Ty.WFList, Tel.WF, Eff.WF, Eff.Canonical, Eff.norm, Eff.empty, hw,
      RangeIx.WF, Ty.Sorted, Tel.Sorted, sortedTys, sortedEff, Ty.Declared, Tel.Declared, declaredTys, declaredEff]
  · intro a ha; cases List.mem_singleton.mp ha; trivial
  · intro e he; cases he

/-- 同じ辞書変数を使い、呼出しごとの範囲を引数と結果に保つ核の導出。 -/
theorem call_typed (r : RangeExpr) (hr : RangesFit [r] [.path]) :
    HasTypeC program builtins StoreTy.empty [] (context r) [] none (call r) (pathTy (.fixed r)) Eff.empty := by
  have hw : r.WF ∧ r.Canonical := hr.2.2 r (by simp)
  refine .C_MethR (r := r) (rs := []) (ms := method) (cd := owner)
    (.V_Var rfl (by trivial)) (by simp [program]) (by simp [owner])
    (by simp [method, NamesWF]) ⟨rfl, by intro i a p h; cases h⟩ (signature r hw) ?_ ?_
    (.cons (.V_Var rfl (by simp [Ordinary, Ty.core])) .nil) (path_annotation r hw _) hr
  · simp [MethodRowsAdmissible, method, Ty.RowsInList, Qsig, QTys, QTy, QEff, Qempty,
      RowTransport, Eff.RowsIn, Eff.empty]
  · rw [method_instTel]
    simp only [List.nil_append]
    rw [instantiated_tel]
    simp [telescope, Tel.arguments, Tel.bind, Tel.rawBind, Ty.rawBind, Eff.rawBind, Tel.argumentsEnv,
      valEnv, substAtoms_nil, instAtoms_nil, rowFails, Tel.norm, Ty.norm, Eff.norm, Eff.empty]

/-- 本体のラムダの引数注釈も、呼出しで選んだ同じ範囲になる。 -/
theorem body_instR (r : RangeExpr) : body.instR [r] =
    .app (.lam ["path"] [pathTy (.fixed r)] (.ret (.var 0))) [.var 0] := by
  rfl

/-- 同じ生の本体を各範囲で具体化した後に型付ける。 -/
theorem body_typed (r : RangeExpr) (hw : r.WF ∧ r.Canonical) :
    TelBodyTy program builtins StoreTy.empty Qempty [] [] [] (telescope (.fixed r)) (body.instR [r]) := by
  rw [body_instR]
  apply TelBodyTy.param
  apply TelBodyTy.done
  apply HasTypeCQ.C_App (ns := ["path"])
  · apply HasTypeVQ.V_Lam
    · simp [NamesWF]
    · simp [Ty.WF, Ty.WFList, NamesWF, Eff.WF, Eff.Canonical, Eff.norm, Eff.empty, RangeIx.WF, hw]
    · trivial
    · exact .C_Return (.V_Var rfl (by simp [Ordinary, Ty.core, Ty.shiftV]))
    · trivial
  · exact .cons (.V_Var rfl (by simp [Ordinary, Ty.core])) .nil

/-- 同じ実装の同じ欄を引き、範囲→型行→値の順で具体化する実遷移。 -/
theorem method_step (r : RangeExpr) :
    Step program builtins RangeProgramExamples.paths
      (.run (Closure.pure (.meth (.dict "store" [] []) "load" [] [] [.checked (.path [])] [.fixed r])) [] Store.empty)
      none
      (.run (.mk (Capture.empty.extendMany [.checked (.path [])]) ((body.instR [r]).substTy [] [])) (markPush []) Store.empty) := by
  exact Step.E_Meth (P := program) (m := "load") (i := "store") (ts := []) (vs := []) (ss := []) (es := [])
    (ws := [.checked (.path [])]) (rs := [r]) (rsI := []) (id := implementation) (cd := owner) (ms := method) (body := body)
    rfl (by simp [program]) (by simp [implementation]) (by simp [program, implementation])
    (by simp [owner]) rfl rfl rfl rfl rfl

/-- TopとSecretsは異なる適格なpath範囲であり、同じ辞書・本体から異なる型を得る。 -/
theorem store_load_two_ranges :
    RangesFit [RangeExpr.top] method.rkinds ∧ RangesFit [RangeExpr.secrets] method.rkinds ∧
    HasTypeC program builtins StoreTy.empty [] (context .top) [] none (call .top) (pathTy (.fixed .top)) Eff.empty ∧
    HasTypeC program builtins StoreTy.empty [] (context .secrets) [] none (call .secrets) (pathTy (.fixed .secrets)) Eff.empty ∧
    pathTy (.fixed .top) ≠ pathTy (.fixed .secrets) ∧
    body.instR [.top] ≠ body.instR [.secrets] := by
  have ht : RangesFit [.top] [.path] := RangesFit.top [.path]
  have hs : RangesFit [.secrets] [.path] := by
    refine ⟨rfl, ?_, ?_⟩
    · intro i r k hi hk; cases i <;> simp at hi hk
      cases hi; cases hk; rfl
    · intro r h; cases List.mem_singleton.mp h; exact ⟨trivial, trivial⟩
  exact ⟨ht, hs, call_typed _ ht, call_typed _ hs, by simp, by rw [body_instR, body_instR]; simp⟩



end
end Benitoite.Release.Refinement.MethodRangeExamples
