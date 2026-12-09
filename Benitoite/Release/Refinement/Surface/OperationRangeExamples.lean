import Benitoite.Release.Refinement.Surface.OpenLeafFormation

/-! # 非空の操作範囲と、値化する位置での具体化の局所例 -/
namespace Benitoite.Release.Refinement.Surface.OperationRangeExamples
noncomputable section
open OpenSurface

def declaration : OpDecl where
  eff := "Source"
  tparams := []
  names := []
  params := []
  ret := .list (.scoped "Target" .path (.rvar 0))
  rkinds := [.path]

def declarations : Declarations where
  funs := fun _ => none
  cons := fun _ => none
  classes := fun _ => none
  ops := fun o => if o = "fetch" then some declaration else none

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

private theorem source_atoms (ρ : Nat → RangeIx) :
    mapRangeAtoms ρ (fun a => match a with | .name n (.fixed .top) => decide (n = "Source") | _ => false) =
      (fun a => match a with | .name n (.fixed .top) => decide (n = "Source") | _ => false) := by
  let atoms : Atom → Bool := fun a => match a with
    | .name n (.fixed .top) => decide (n = "Source") | _ => false
  have fixed (a : Atom) (h : atoms a = true) : mapAtomRanges ρ a = a := by
    cases a with
    | rho i => cases h
    | name n ix => cases ix with
      | fixed r => rfl
      | rvar i => cases h
  funext a
  apply Bool.eq_iff_iff.mpr
  simp only [mapRangeAtoms_spec]
  constructor
  · rintro ⟨b,hb,rfl⟩
    simpa only [fixed b hb] using hb
  · intro ha
    exact ⟨a,ha,fixed a ha⟩

theorem open_tel : openRangeTel [.rvar 0] declaration.tel = declaration.tel := by
  simp [openRangeTel, declaration, OpDecl.tel, signatureTel, Tel.rawMapRanges,
    Ty.rawMapRanges, Eff.rawMapRanges, mapIx, aliasRangeEnv,
    Tel.norm, Ty.norm, Ty.normTys, Eff.norm]
  exact source_atoms _

theorem instantiated_tel : instantiatedTel declaration.tel [] [] = declaration.tel := by
  simp [instantiatedTel, declaration, OpDecl.tel, signatureTel, Tel.bind, Tel.rawBind,
    Ty.rawBind, Eff.rawBind, typeEnvAt, RangeIx.inst, rowFails, substAtoms_nil,
    instAtoms_nil, Tel.norm, Ty.norm, Ty.normTys, Eff.norm]

/-- 結果の入れ子にある範囲変数も、呼出し元の深さで一度だけ検査する。 -/
theorem signature_check : OpenLeafFormation.SignatureCheck declarations.core [.path] [] []
    (openRangeTel [.rvar 0] declaration.tel) [] [] [] := by
  rw [open_tel]
  constructor
  · simp [declaration, OpDecl.tel, signatureTel, Ty.WF, Tel.WF, Ty.WFList,
      Eff.WF, Eff.Canonical, Eff.norm, RangeIx.WF]
  · simp [Annotations]
  · exact ⟨rfl, by intro i a k hi; cases hi⟩
  · intro e he; cases he
  · simp
  · rw [instantiated_tel]
    constructor <;> simp [declaration, OpDecl.tel, signatureTel, Ty.WF, Tel.WF, Ty.WFList,
      RangeIx.WF, Eff.WF, Eff.Canonical, Eff.norm, Ty.Sorted, Tel.Sorted,
      sortedTys, sortedEff, Ty.Declared, Tel.Declared, declaredTys, declaredEff]
  · simp
  · simp

theorem range_arguments : RangeArguments [.path] [.rvar 0] declaration.rkinds := by
  refine ⟨rfl, ?_⟩
  intro i ix k hi hk
  cases i <;> simp at hi hk
  cases hi; cases hk
  rfl

/-- 同じ範囲が入れ子の結果型に残る、操作名の有限な表層導出。 -/
theorem operation_head : OpenSurface.CallHeadTy declarations builtins [.path] Qempty [] []
    (.opName "fetch" [] [.rvar 0]) declaration.tel [] := by
  have hh := OpenSurface.CallHeadTy.opRanges (D := declarations) (B := builtins)
    (ks := [.path]) (Q := Qempty) (C := []) (Γ := []) (o := "fetch") (od := declaration)
    (ts := []) (xs := [.rvar 0]) (by simp [declarations]) rfl
    (by simp [declaration, NamesWF])
    (by simp [declaration, OpDecl.tel, signatureTel, Tel.RangesScoped, Ty.RangesScoped,
      rangesScopedTypes, Eff.RangesScoped, RangeIx.WF]
        intro name ix hi
        cases ix with
        | fixed r => trivial
        | rvar i => cases hi)
    (by simp [declaration, OpDecl.tel, signatureTel, Ty.WF, Tel.WF, Ty.WFList,
      RangeIx.WF, Eff.WF, Eff.Canonical, Eff.norm])
    (by intro σ; exact ⟨rfl, by intro i a p hi; cases hi⟩)
    signature_check.sound range_arguments
  simpa only [open_tel, instantiated_tel] using hh

/-- 値化の位置で選んだ一つの範囲列を、操作の値に保持する。 -/
theorem operation_value (op : OpPrim) {R p} :
    OpenSurface.HasTypeQ declarations builtins [.path] op Qempty [] [] [] [] R p
      (.opName "fetch" [] [.rvar 0]) (.dependentFn declaration.tel) Eff.empty :=
  .E_Op operation_head

/-- 操作の種類と合わない呼出し元の変数は有限条件を満たさない。 -/
theorem wrong_kind : ¬ RangeArguments [.host] [.rvar 0] declaration.rkinds := by
  intro h
  have hx := h.2 0 (.rvar 0) .path rfl rfl
  cases hx

/-- 操作の個数と違う範囲列は有限条件を満たさない。 -/
theorem wrong_count : ¬ RangeArguments [.path] [] declaration.rkinds := by
  intro h
  cases h.1

/-- 非空の導出は、空種類専用の旧構成では作られていない。 -/
theorem operation_has_range : declaration.rkinds ≠ [] := by decide

end
end Benitoite.Release.Refinement.Surface.OperationRangeExamples
