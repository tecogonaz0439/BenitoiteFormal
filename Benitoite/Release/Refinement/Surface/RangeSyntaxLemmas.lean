import Benitoite.Release.Refinement.Surface.Desugar
import Benitoite.Release.Refinement.Surface.RangeMap
import Benitoite.Release.Refinement.Surface.Scoped
import Benitoite.Release.Refinement.Surface.SourceRename

/-! # メソッド・操作・節の範囲情報の保持

型付けとは独立に、任意の範囲列と束縛数について脱糖・走査の等式を確かめる。
-/
namespace Benitoite.Release.Refinement.Surface
noncomputable section

theorem desugar_methName_ranges (op : OpPrim) (p : Position)
    (d : DictEv) (m : MethName) (ts : List Ty) (es : List Eff)
    (ds : List DictEv) (names : List String) (ps : List Ty) (r : Ty) (e : Eff) (rs : List RangeIx) :
    desugarExpr op p (.methName d m ts es ds names ps r e rs) =
      .ret (dictLam names ps r e (.meth (d.toVal.rename (· + (outerParams ps 0).length)) m
        (shiftTs (outerParams ps 0).length ts) (shiftEs (outerParams ps 0).length es)
        (Val.renameList (· + (outerParams ps 0).length) (DictEv.toValList ds) ++ boundVars (outerParams ps 0).length) rs)) := rfl

theorem desugar_op_ranges (op : OpPrim) (p : Position) (o : OpName)
    (ts : List Ty) (rs : List RangeIx) :
    desugarExpr op p (.opName o ts rs) = .ret (.op o ts rs) := rfl

theorem desugar_opDicts_ranges (op : OpPrim) (p : Position) (o : OpName)
    (ts : List Ty) (ds : List DictEv) (names : List String) (ps : List Ty) (r : Ty) (e : Eff) (rs : List RangeIx) :
    desugarExpr op p (.opDicts o ts ds names ps r e rs) =
      .ret (dictLam names ps r e (.app (.op o (shiftTs (outerParams ps 0).length ts) rs)
        (Val.renameList (· + (outerParams ps 0).length) (DictEv.toValList ds) ++ boundVars (outerParams ps 0).length))) := rfl

theorem direct_methName_ranges (d : DictEv) (m : MethName) (ts : List Ty) (es : List Eff)
    (ds : List DictEv) (names : List String) (ps : List Ty) (r : Ty) (e : Eff) (rs : List RangeIx) :
    directCallee (.methName d m ts es ds names ps r e rs) =
      some (.meth d.toVal m ts es (DictEv.toValList ds) rs) := rfl

theorem direct_op_ranges (o : OpName) (ts : List Ty) (rs : List RangeIx) :
    directCallee (.opName o ts rs) = some (.app (.op o ts rs) []) := rfl

theorem direct_opDicts_ranges (o : OpName) (ts : List Ty) (ds : List DictEv)
    (names : List String) (ps : List Ty) (r : Ty) (e : Eff) (rs : List RangeIx) :
    directCallee (.opDicts o ts ds names ps r e rs) = some (.app (.op o ts rs) (DictEv.toValList ds)) := rfl

theorem desugar_clauses_ranges (op : OpPrim) (o : OpRef) (n k : Nat)
    (body : Block) (rest : Clauses) (nd nr : Nat) :
    desugarClauses op (.cons o n k body rest nd nr) =
      .mk o (nd + n) k (desugarBlock op .other body) nr :: desugarClauses op rest := rfl

theorem desugar_methName_no_ranges (op : OpPrim) (p : Position)
    (d : DictEv) (m : MethName) (ts : List Ty) (es : List Eff)
    (ds : List DictEv) (names : List String) (ps : List Ty) (r : Ty) (e : Eff) :
    desugarExpr op p (.methName d m ts es ds names ps r e) =
      .ret (dictLam names ps r e (.meth (d.toVal.rename (· + (outerParams ps 0).length)) m
        (shiftTs (outerParams ps 0).length ts) (shiftEs (outerParams ps 0).length es)
        (Val.renameList (· + (outerParams ps 0).length) (DictEv.toValList ds) ++ boundVars (outerParams ps 0).length))) :=
  desugar_methName_ranges op p d m ts es ds names ps r e []

theorem desugar_op_no_ranges (op : OpPrim) (p : Position) (o : OpName) (ts : List Ty) :
    desugarExpr op p (.opName o ts) = .ret (.op o ts) := desugar_op_ranges op p o ts []

theorem desugar_opDicts_no_ranges (op : OpPrim) (p : Position) (o : OpName)
    (ts : List Ty) (ds : List DictEv) (names : List String) (ps : List Ty) (r : Ty) (e : Eff) :
    desugarExpr op p (.opDicts o ts ds names ps r e) =
      .ret (dictLam names ps r e (.app (.op o (shiftTs (outerParams ps 0).length ts))
        (Val.renameList (· + (outerParams ps 0).length) (DictEv.toValList ds) ++ boundVars (outerParams ps 0).length))) :=
  desugar_opDicts_ranges op p o ts ds names ps r e []

theorem desugar_clauses_no_ranges (op : OpPrim) (o : OpRef) (n k : Nat)
    (body : Block) (rest : Clauses) (nd : Nat) :
    desugarClauses op (.cons o n k body rest nd) =
      .mk o (nd + n) k (desugarBlock op .other body) :: desugarClauses op rest :=
  desugar_clauses_ranges op o n k body rest nd 0

theorem map_clauses_ranges (ρ : Nat → RangeIx) (o : OpRef) (n k : Nat)
    (body : Block) (rest : Clauses) (nd nr : Nat) :
    RangeMap.mapClauses ρ (.cons o n k body rest nd nr) =
      .cons o n k (RangeMap.mapBlock (liftRanges nr ρ) body) (RangeMap.mapClauses ρ rest) nd nr := by
  rw [RangeMap.mapClauses]

theorem scoped_clauses_ranges (nt ne nv nr : Nat) (o : OpRef) (n k : Nat)
    (body : Block) (rest : Clauses) (nd bound : Nat) :
    (Clauses.cons o n k body rest nd bound).Scoped nt ne nv (nr := nr) ↔
      body.Scoped (nt + k) ne (nv + (nd + n) + 1) (nr := nr + bound) ∧
      rest.Scoped nt ne nv (nr := nr) := Iff.rfl

/-- 内側の番号0を保護し、外側の番号0（本体では1）だけを写す。 -/
theorem map_clause_keeps_bound_range (ρ : Nat → RangeIx) (o : OpName) :
    RangeMap.mapClauses ρ
      (.cons (.user o) 0 0 (.last (.opName o [] [.rvar 0, .rvar 1])) .nil 0 1) =
      .cons (.user o) 0 0 (.last (.opName o [] [.rvar 0, mapIx (liftRanges 1 ρ) (.rvar 1)])) .nil 0 1 := by
  simp only [RangeMap.mapClauses, RangeMap.mapBlock, RangeMap.mapExpr,
    List.map_cons, List.map_nil, mapIx, liftRanges]

end
end Benitoite.Release.Refinement.Surface
