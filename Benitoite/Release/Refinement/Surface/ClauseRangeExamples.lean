import Benitoite.Release.Refinement.Surface.OperationRangeExamples
import Benitoite.Release.Refinement.Surface.OpenSurfaceProperty1
import Benitoite.Release.Refinement.Surface.Program

/-! # 節の内側のpathと外側のhostを区別する有限な導出 -/
namespace Benitoite.Release.Refinement.Surface.ClauseRangeExamples
noncomputable section
open OpenSurface

abbrev innerType : Ty := .scoped "Target" .path (.rvar 0)
abbrev outerType : Ty := .scoped "Host" .host (.rvar 0)
abbrev shiftedOuterType : Ty := .scoped "Host" .host (.rvar 1)

def declaration : OpDecl where
  eff := "Source"
  tparams := []
  names := ["path"]
  params := [innerType]
  ret := innerType
  rkinds := [.path]

def declarations : Declarations where
  funs := fun _ => none
  cons := fun _ => none
  classes := fun _ => none
  ops := fun o => if o = "fetch" then some declaration else none

abbrev builtins := OperationRangeExamples.builtins

def outerContext : Ctx := [some outerType]
def innerContext : Ctx :=
  [some (.cont innerType shiftedOuterType Eff.empty), some innerType, some shiftedOuterType]

def body : Block := .discard (.local 2) (.last (.resume 0 (.local 1)))
def clauses : Clauses := .cons (.user "fetch") 1 0 body .nil 0 1

private theorem empty_atoms (ρ : Nat → RangeIx) :
    mapRangeAtoms ρ (fun _ => false) = (fun _ => false) := by
  funext a
  simp [mapRangeAtoms]

/-- 内側の変数0はpath、外側の変数0は節の下で1へ移る。 -/
theorem clause_context :
    (declaration.sigR []).context (outerContext.mapRanges (fun i => .rvar (shiftIndex 1 0 i)))
      (outerType.shiftR 1 0) (Eff.shiftR 1 0 Eff.empty) = innerContext := by
  simp [declaration, OpDecl.sigR, outerContext, innerContext, OpSig.context,
    OpSig.continuation, Ctx.mapRanges, Ctx.shiftE, Ctx.shiftEAt, Ctx.extendMany,
    Ctx.extend, Ty.shiftR, Eff.shiftR, Ty.mapRanges, Eff.mapRanges,
    Ty.rawMapRanges, Eff.rawMapRanges, Ty.norm, Eff.norm, Ty.shiftV, renameTy,
    shiftTypes, shiftRowsTypes, renameEff, empty_atoms, shiftIndex, mapIx, Eff.empty, Eff.shiftV]

/-- 本体は外のhostの値を読み、内側のpathの値を同じpathを要求するresumeへ渡す。 -/
theorem body_typed (op : OpPrim) :
    OpenSurface.HasBlockQ declarations builtins [.path, .host] op Qempty [] [] innerContext [] none
      .other body shiftedOuterType Eff.empty := by
  apply OpenSurface.HasBlockQ.B_Discard (t := shiftedOuterType)
  · exact .E_Local rfl (by simp [Ordinary, Ty.core])
  · exact .B_Last (.E_Resume rfl (by simp [Ordinary, Ty.core])
      (.E_Local rfl (by simp [Ordinary, Ty.core])) trivial)
  · trivial

/-- 種類の異なる内外の範囲文脈を持つ、一度だけ検査する節の導出。 -/
theorem clauses_typed (op : OpPrim) :
    OpenSurface.HasClausesQ declarations builtins [.host] op Qempty [] [] outerContext [] none
      Eff.empty clauses outerType Eff.empty := by
  apply OpenSurface.HasClausesQ.consRanges (od := declaration) (nr := 0) (δ := Eff.empty)
  · simp [declarations]
  · rfl
  · simp [declaration, NamesWF]
  · rfl
  · rfl
  · simp [declaration, OpDecl.tel, signatureTel, Tel.RangesScoped, Ty.RangesScoped,
      rangesScopedTypes, Eff.RangesScoped, RangeIx.WF]
    intro name ix hi
    cases ix with
    | fixed r => trivial
    | rvar i => cases hi
  · simp [declaration, OpDecl.tel, signatureTel, Ty.WF, Tel.WF, Ty.WFList,
      RangeIx.WF, Eff.WF, Eff.Canonical, Eff.norm]
  · intro i a hi
    cases i with
    | zero => simp only [outerContext, List.getElem?_cons_zero, Option.some.injEq] at hi
              subst a; simp [Ty.WF, RangeIx.WF]
    | succ i => simp [outerContext] at hi
  · intro a ha t he
    simp only [outerContext, List.mem_singleton] at ha
    cases ha; cases he
    simp [Ty.RangesScoped, RangeIx.WF]
  · constructor
    · constructor <;> simp [Ty.WF, RangeIx.WF, Ty.Sorted, Ty.Declared]
    · simp [Ty.RangesScoped, RangeIx.WF]
  · constructor
    · intro e he
      simp only [List.mem_singleton] at he
      subst e
      constructor <;> simp [Ty.WF, Ty.WFList, NamesWF, Eff.WF, Eff.Canonical,
        Eff.norm, Eff.empty, Ty.Sorted, sortedTys, sortedEff, Ty.Declared, declaredTys, declaredEff]
    · simp [Eff.RangesScoped, Eff.empty, rangesScopedTypes]
  · intro r hr; cases hr
  · rw [clause_context]
    simpa [declaration, OpDecl.sigR, TypeCtx.values, shiftTypes, shiftRowsTypes,
      Ty.shiftR, Eff.shiftR, Ty.mapRanges, Eff.mapRanges, Ty.rawMapRanges, Eff.rawMapRanges,
      Ty.norm, Eff.norm, Ty.shiftV, renameTy, renameEff, empty_atoms, shiftIndex, mapIx,
      liftMany_eq, body, innerContext, shiftedOuterType, List.map_nil, Eff.empty, Eff.shiftV] using body_typed op
  · exact ClauseCoverage.of_covers (Eff.covers_empty [] [] _)
  · exact .nil

/-- 同じ添字0の内外の変数を区別する、結果型の構造の確認。 -/
theorem inner_outer_distinct : innerType ≠ shiftedOuterType := by simp

/-- 外のhostと内のpathを持つ有限導出に、性質1を適用する。 -/
theorem clauses_desugar {P : Refinement.Program} (op : OpPrim)
    (hR : declarations.Realizes P) (hA : Builtins.ValueAssumptions P builtins)
    (σ : Instance [.host]) :
    ClausesCore P builtins op Qempty [] [] outerContext [] none Eff.empty clauses outerType Eff.empty σ.val :=
  (clauses_typed op).desugar hR hA σ

abbrev closedInnerContext : Ctx :=
  [some (.cont innerType (.base .unit) Eff.empty), some innerType]
def closedBody : Block := .last (.resume 0 (.local 1))
def closedClauses : Clauses := .cons (.user "fetch") 1 0 closedBody .nil 0 1

/-- 外の範囲文脈が空でも、節の内側にはpathの範囲を束縛する。 -/
theorem closed_clause_context :
    (declaration.sigR []).context (Ctx.mapRanges [] (fun i => .rvar (shiftIndex 1 0 i)))
      ((Ty.base .unit).shiftR 1 0) (Eff.shiftR 1 0 Eff.empty) = closedInnerContext := by
  simp [declaration, OpDecl.sigR, closedInnerContext, OpSig.context,
    OpSig.continuation, Ctx.mapRanges, Ctx.shiftE, Ctx.shiftEAt, Ctx.extendMany,
    Ctx.extend, Ty.shiftR, Eff.shiftR, Ty.mapRanges, Eff.mapRanges,
    Ty.rawMapRanges, Eff.rawMapRanges, Ty.norm, Eff.norm, Ty.shiftV, renameTy,
    shiftTypes, shiftRowsTypes, renameEff, empty_atoms, shiftIndex, mapIx, Eff.empty, Eff.shiftV]

theorem closed_body_typed (op : OpPrim) :
    OpenSurface.HasBlockQ declarations builtins [.path] op Qempty [] [] closedInnerContext [] none
      .other closedBody (.base .unit) Eff.empty := by
  exact .B_Last (.E_Resume rfl (by simp [Ordinary, Ty.core])
    (.E_Local rfl (by simp [Ordinary, Ty.core])) trivial)

/-- 空の外側で一度だけ構成する、非空の内側範囲を持つ節の導出。 -/
theorem closed_clauses_typed (op : OpPrim) :
    OpenSurface.HasClausesQ declarations builtins [] op Qempty [] [] [] [] none
      Eff.empty closedClauses (.base .unit) Eff.empty := by
  apply OpenSurface.HasClausesQ.consRanges (od := declaration) (nr := 0) (δ := Eff.empty)
  · simp [declarations]
  · rfl
  · simp [declaration, NamesWF]
  · rfl
  · rfl
  · simp [declaration, OpDecl.tel, signatureTel, Tel.RangesScoped, Ty.RangesScoped,
      rangesScopedTypes, Eff.RangesScoped, RangeIx.WF]
    intro name ix hi
    cases ix with
    | fixed r => trivial
    | rvar i => cases hi
  · simp [declaration, OpDecl.tel, signatureTel, Ty.WF, Tel.WF, Ty.WFList,
      RangeIx.WF, Eff.WF, Eff.Canonical, Eff.norm]
  · intro i a hi; cases hi
  · intro a ha; cases ha
  · constructor
    · constructor <;> simp [Ty.WF, RangeIx.WF, Ty.Sorted, Ty.Declared]
    · trivial
  · constructor
    · intro e he
      simp only [List.mem_singleton] at he
      subst e
      constructor <;> simp [Ty.WF, Ty.WFList, NamesWF, Eff.WF, Eff.Canonical,
        Eff.norm, Eff.empty, Ty.Sorted, sortedTys, sortedEff, Ty.Declared, declaredTys, declaredEff]
    · simp [Eff.RangesScoped, Eff.empty, rangesScopedTypes]
  · intro r hr; cases hr
  · rw [closed_clause_context]
    simpa [declaration, OpDecl.sigR, TypeCtx.values, shiftTypes, shiftRowsTypes,
      Ty.shiftR, Eff.shiftR, Ty.mapRanges, Eff.mapRanges, Ty.rawMapRanges, Eff.rawMapRanges,
      Ty.norm, Eff.norm, Ty.shiftV, renameTy, renameEff, empty_atoms, shiftIndex, mapIx,
      liftMany_eq, closedBody, closedInnerContext, List.map_nil, Eff.empty, Eff.shiftV] using closed_body_typed op
  · exact ClauseCoverage.of_covers (Eff.covers_empty [] [] _)
  · exact .nil

/-- 外側の具体化が空の枝でも、核の非空の節の規則へ接続する。 -/
theorem closed_clauses_desugar {P : Refinement.Program} (op : OpPrim)
    (hR : declarations.Realizes P) (hA : Builtins.ValueAssumptions P builtins) :
    ClausesCore P builtins op Qempty [] [] [] [] none Eff.empty closedClauses (.base .unit) Eff.empty [] :=
  (closed_clauses_typed op).desugar hR hA ⟨[], RangesFit.nil_iff.mpr rfl⟩

theorem closed_body_with_return (op : OpPrim) :
    OpenSurface.HasBlockQ declarations builtins [.path] op Qempty [] [] closedInnerContext [] (some (.base .unit))
      .other closedBody (.base .unit) Eff.empty := by
  exact .B_Last (.E_Resume rfl (by simp [Ordinary, Ty.core])
    (.E_Local rfl (by simp [Ordinary, Ty.core])) trivial)

theorem closed_clauses_with_return (op : OpPrim) :
    OpenSurface.HasClausesQ declarations builtins [] op Qempty [] [] [] [] (some (.base .unit))
      Eff.empty closedClauses (.base .unit) Eff.empty := by
  apply OpenSurface.HasClausesQ.consRanges (od := declaration) (nr := 0) (δ := Eff.empty)
  · simp [declarations]
  · rfl
  · simp [declaration, NamesWF]
  · rfl
  · rfl
  · simp [declaration, OpDecl.tel, signatureTel, Tel.RangesScoped, Ty.RangesScoped,
      rangesScopedTypes, Eff.RangesScoped, RangeIx.WF]
    intro name ix hi
    cases ix with
    | fixed r => trivial
    | rvar i => cases hi
  · simp [declaration, OpDecl.tel, signatureTel, Ty.WF, Tel.WF, Ty.WFList,
      RangeIx.WF, Eff.WF, Eff.Canonical, Eff.norm]
  · intro i a hi; cases hi
  · intro a ha; cases ha
  · constructor
    · constructor <;> simp [Ty.WF, RangeIx.WF, Ty.Sorted, Ty.Declared]
    · trivial
  · constructor
    · intro e he
      simp only [List.mem_singleton] at he
      subst e
      constructor <;> simp [Ty.WF, Ty.WFList, NamesWF, Eff.WF, Eff.Canonical,
        Eff.norm, Eff.empty, Ty.Sorted, sortedTys, sortedEff, Ty.Declared, declaredTys, declaredEff]
    · simp [Eff.RangesScoped, Eff.empty, rangesScopedTypes]
  · intro r hr
    cases hr
    exact ⟨by constructor <;> simp [Ty.WF, Ty.Sorted, Ty.Declared], trivial⟩
  · rw [closed_clause_context]
    simpa [declaration, OpDecl.sigR, TypeCtx.values, shiftTypes, shiftRowsTypes,
      Ty.shiftR, Eff.shiftR, Ty.mapRanges, Eff.mapRanges, Ty.rawMapRanges, Eff.rawMapRanges,
      Ty.norm, Eff.norm, Ty.shiftV, renameTy, renameEff, empty_atoms, shiftIndex, mapIx,
      liftMany_eq, closedBody, closedInnerContext, List.map_nil, Eff.empty, Eff.shiftV] using closed_body_with_return op
  · exact ClauseCoverage.of_covers (Eff.covers_empty [] [] _)
  · exact .nil

def handledBody : Block := .last (.handleE (.last .unit) closedClauses)

/-- 範囲パラメータを持たない関数本体にも、非空の範囲を束縛する節を置ける。 -/
theorem handled_body_open (op : OpPrim) :
    OpenSurface.BodyTy declarations builtins [] op Qempty [] [] []
      (.done (.base .unit) Eff.empty) handledBody := by
  apply OpenSurface.BodyTy.done
  apply OpenSurface.HasBlockQ.B_Last
  apply OpenSurface.HasTypeQ.E_Handle (εbody := Eff.empty)
  · exact .B_Last .E_Unit
  · constructor
    · intro a ha; cases ha
    · intro t ht; rcases ht with ⟨a,ha,he⟩; cases ha
  · exact closed_clauses_with_return op

/-- 空の範囲文脈の開いた有限導出を、関数本体の共通入口へ渡す。 -/
theorem handled_body_range (op : OpPrim) :
    BodyTyR declarations builtins op Qempty [] [] [] []
      (.done (.base .unit) Eff.empty) handledBody :=
  BodyTyR.of_open (handled_body_open op)

/-- 共通入口から核の本体の全具体化まで、同じ非空の節を保つ。 -/
theorem handled_body_desugar {P : Refinement.Program} (op : OpPrim)
    (hR : declarations.Realizes P) (hA : Builtins.ValueAssumptions P builtins) :
    TelBodyTyR P builtins StoreTy.empty Qempty [] [] [] []
      (.done (.base .unit) Eff.empty) (desugarBlock op .tail handledBody) :=
  (handled_body_range op).desugar hR hA

end
end Benitoite.Release.Refinement.Surface.ClauseRangeExamples
