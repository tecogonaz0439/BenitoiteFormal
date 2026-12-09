import Benitoite.Release.Refinement.Surface.CheckAccept
import Benitoite.Release.Refinement.Surface.ScopeSound
import Benitoite.Release.Refinement.Surface.CheckMaterials

/-! # At の型検査と必須の判定を通す実入口の正負の対照

（設計書 01-12「Local analysis and acceptance of At success values」）。 -/
namespace Benitoite.Release.Refinement.Surface.AtScopeEntryExamples
open CheckAccept Scope.Domain
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
noncomputable section

private theorem at_lookup (P : Refinement.Program) :
    (StandardModel.builtins P).sig "Scope.checkPathInAt" = some ScopeSignatures.checkPathInAt := rfl
private theorem value_lookup (P : Refinement.Program) :
    (StandardModel.builtins P).sig "Scope.pathInValue" = some ScopeSignatures.pathInValue := rfl
private theorem widen_lookup (P : Refinement.Program) :
    (StandardModel.builtins P).sig "Scope.widenPathIn" = some ScopeSignatures.widenPathIn := rfl
/-- 既存の有限な被覆判定を使い、判定の証明の展開を避ける。 -/
private def expressionCovers (outer inner : RangeExpr) : Bool :=
  (outer == .top) || match outer,inner with
  | .absolute r,.absolute s => r.covers? s
  | .based b p,.based c q => (b == c) && p.covers? q
  | .secrets,.secrets => true
  | _,_ => false
private theorem expressionCovers_spec (outer inner : RangeExpr) :
    expressionCovers outer inner = true ↔ outer.Covers inner := by
  cases outer <;> cases inner <;>
    simp [expressionCovers,RangeExpr.Covers,Range.Covers,Range.covers?_spec,PathPattern.covers?_spec]
private theorem expressionCovers_decide (outer inner : RangeExpr) :
    decide (outer.Covers inner) = expressionCovers outer inner := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,expressionCovers_spec]
private def indexCovers (outer inner : RangeIx) : Bool :=
  if outer = inner then true else match outer,inner with
  | .fixed r,.fixed s => expressionCovers r s
  | .fixed .top,_ => true
  | _,_ => false
private theorem indexCovers_eval (outer inner : RangeIx) :
    AtScopeState.AtCovers outer inner = indexCovers outer inner := by
  unfold AtScopeState.AtCovers OpenScopeAccept.covers indexCovers
  split
  · rfl
  · cases outer with
    | fixed r => cases inner with
      | fixed s => exact expressionCovers_decide r s
      | rvar => cases r with
        | absolute r => cases r <;> rfl
        | based | secrets => rfl
    | rvar => cases inner <;> rfl
attribute [local cbv_opaque] StandardModel.builtins AtScopeState.AtCovers
attribute [local cbv_eval] indexCovers_eval
attribute [local cbv_eval] at_lookup value_lookup widen_lookup

/-- 実入口は noncomputable なので、cbv の評価結果を #guard の評価器へ渡す。 -/
elab "at_entry% " "(" e:term ")" : term => do
  let e ← Lean.Elab.Term.elabTermEnsuringType e (Lean.mkConst ``Bool)
  Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
  let e ← Lean.instantiateMVars e
  match ← Lean.Meta.Tactic.Cbv.cbvEntry e with
  | .rfl .. => return e
  | .step value .. => return value


private def path (ix : RangeIx) : Ty := .opaque "Scope.PathIn" ix
private def result (ix : RangeIx) : Ty := .data "Result" [path ix,atErrorType]
private def string : Ty := .base .string
private def call (name : String) (rs : List RangeIx) (args : List Expr) : Expr :=
  .call (.primName name [] [] rs) (if name = "Scope.checkPathInAt" then [some "bases",some "pattern",some "path"] else args.map (fun _ => none)) (List.range args.length) (args.foldr Exprs.cons .nil)
private def check (ix : RangeIx) : Expr :=
  call "Scope.checkPathInAt" [ix] [.local 2,.local 1,.local 0]
private def project (ix : RangeIx) (i : Nat := 0) : Expr := call "Scope.pathInValue" [ix] [.local i]
private def widen (src dst : RangeIx) (i : Nat := 0) : Expr := call "Scope.widenPathIn" [src,dst] [.local i]
private def success (ix : RangeIx) (yes : Block) : Block :=
  .bind .bind (result ix) (check ix) (.last (.matchE string (.local 0)
    (.cons [⟨.con none "Result.Ok" [.var],[0]⟩] none yes
      (.cons [⟨.wild,[]⟩] none (.last (.literal (.string "error"))) .nil))))
private def definition (ks : List Kind) (body : Block) (unknown : Option Ty := none) : Def := {
  tparams := [],neffs := 0,names := (unknown.toList.map (fun _ => "other")) ++ ["bases","pattern","input"],
  params := unknown.toList ++ [.pathBases,string,string],
  ret := string,eff := .empty,rangeParams := ks,body := body }
private def program (ks : List Kind) (body : Block) (unknown : Option Ty := none) : Program := {
  defs := fun n => if n = "at" then some (definition ks body unknown) else none,
  cons := fun n => (ScopeDeclarations.http.flatMap StandardKeyTyping.DataDecl.entries).lookup n,
  dataConstructors := fun d => ((ScopeDeclarations.http.find? (fun a => a.name == d)).toList.flatMap
    StandardKeyTyping.DataDecl.entries).map Prod.fst }
private def input (ks : List Kind) (_body : Block) (unknown : Option Ty := none) : Check.Input := {
  D := (program ks .empty unknown).declarations,
  builtinSource := .standard (program [] .empty).declarations.core,
  opPrim := fun _ _ => none,formation := {atoms := [],ctors := (program [] .empty).dataConstructors},
  admitsDec := fun name _ ts =>
    (name == "Scope.checkPathInAt" || name == "Scope.pathInValue" || name == "Scope.widenPathIn") && ts.isEmpty,
  admitsRDec := fun n rs =>
    if n = "Scope.widenPathIn" then (match rs with | [r,s] => expressionCovers s r | _ => false)
    else decide (n = "Scope.checkPathInAt" ∨ n = "Scope.pathInValue") && rs.length == 1,proofSteps := 1000,defs := ["at"] }
private def required : AcceptInput := {
  ok := "Result.Ok", rules := (ScopeSound.productionRules (fun _ => none) (fun _ => none)).lookup,
  limits := ⟨⟨10000,1000⟩,⟨100000,10000⟩⟩,methodKey := fun i m => i ++ "." ++ m }
private def accepted (ks : List Kind) (body : Block) (unknown : Option Ty := none) : Bool :=
  (checkProgramAccepted (input ks body unknown) required (program ks body unknown)).toBool
private def typed (ks : List Kind) (body : Block) (unknown : Option Ty := none) : Bool :=
  (CheckTables.checkProgram (input ks body unknown) (program ks body unknown)).toBool
private def root : RangeIx := .fixed (.based .root (.exact ["data","a"]))
private def tree : RangeIx := .fixed (.based .root (.tree ["data"]))

/- 基本の四添字は、通常の型検査と全本体の受理を同じ実入口で通す。 -/
#guard at_entry% (accepted [] (success root (.last (project root))))
#guard at_entry% (accepted [] (success (.fixed (.path (.exact ["data","a"])))
  (.last (project (.fixed (.path (.exact ["data","a"])))))))
#guard at_entry% (accepted [] (success (.fixed .secrets) (.last (project (.fixed .secrets)))))
#guard at_entry% (accepted [.path] (success (.rvar 0) (.last (project (.rvar 0)))))

/- bind で拡大した戻り値を、実入口の同じ Ok 腕で射影する。 -/
#guard at_entry% (accepted [] (success root (.bind .bind (path tree) (widen root tree) (.last (project tree)))))

/- パイプの位置0、構成子の引数、式内ラムダ自身の At も実入口を通す。 -/
#guard at_entry% (accepted [] (success root (.last
  (.pipe (.local 0) (.call (.primName "Scope.pathInValue" [] [] [root]) [] [] .nil)))))
#guard at_entry% (accepted [] (success root (.discard
  (.pipe (.local 0) (.call (.primName "Scope.widenPathIn" [] [] [root,.top]) [] [] .nil))
  (.last (project root)))))
#guard at_entry% (accepted [] (success root (.discard
  (.conCall "Result.Ok" [string,atErrorType] (.cons (project root) .nil))
  (.last (.literal (.string "constructed"))))))
#guard at_entry% (accepted [] (.discard
  (.list (.fn [] [] string Eff.empty)
    (.cons (.lam [] [] string Eff.empty (success root (.last (project root)))) .nil))
  (.last (.literal (.string "lambda")))))
#guard at_entry% (accepted [.path] (success (.rvar 0)
  (.bind .bind (path (.rvar 0)) (widen (.rvar 0) (.rvar 0)) (.last (project (.rvar 0))))))
#guard at_entry% (accepted [.path] (success (.rvar 0)
  (.bind .bind (path .top) (widen (.rvar 0) .top) (.last (project .top)))))

private def unknownBody (ix : RangeIx) : Block := success ix (.last (project ix 6))
private def unknownRejected (ks : List Kind) (ix : RangeIx) : Bool :=
  typed ks (unknownBody ix) (some (path ix)) &&
    (match checkProgramAccepted (input ks (unknownBody ix) (some (path ix))) required
        (program ks (unknownBody ix) (some (path ix))) with
     | .error (.cover _ .unknownSource) => true
     | _ => false)
/- 型の付いた未知の引数は At の成功の事実にならず、Top の通常の受理は保つ。 -/
#guard at_entry% (unknownRejected [] root)
#guard at_entry% (unknownRejected [.path] (.rvar 0))
#guard at_entry% (accepted [] (unknownBody .top) (some (path .top)))
private def coverRejected (body : Block) : Bool :=
  typed [] body && (match checkProgramAccepted (input [] body) required (program [] body) with
    | .error (.cover _ .unknownSource) => true | _ => false)
/- 別名と外側の成功の事実の捕捉は、通常の型が付いても新しい由来にならない。 -/
#guard at_entry% (coverRejected (success root
  (.bind .bind (path root) (.local 0) (.last (project root)))))
#guard at_entry% (coverRejected (success root (.discard
  (.list (.fn [] [] string Eff.empty) (.cons (.lam [] [] string Eff.empty (.last (project root))) .nil))
  (.last (.literal (.string "captured"))))))

/- 既知の異なる起点への拡大は At 側でも拒否し、実入口も受理しない。 -/
#guard at_entry% (let destination : RangeIx := .fixed (.based .cwd (.tree ["data"]))
  let b := success root (.discard (widen root destination) (.last (project root)))
  !accepted [] b && (match acceptAt required "at" b with
    | .error (_, .notCovered) => true | _ => false))

/-- 全体の操作数の上限を n にした入力。 -/
private def wholeLimit (n : Nat) : AcceptInput := {required with limits := ⟨⟨10000,1000⟩,⟨n,10000⟩⟩}
private def projectBody : Block := success root (.last (project root))
/-- 実入口の拒否の理由。受理と型付けの拒否は none。 -/
private def wholeReason (n : Nat) : Option ScopeAccept.CoverFailure :=
  match checkProgramAccepted (input [] projectBody) (wholeLimit n) (program [] projectBody) with
  | .error (.cover _ f) => some f
  | _ => none
/-- 旧の解析と At の解析の最後の Run が超過したか。 -/
private def runsStopped (n : Nat) : Bool × Bool :=
  let r := bodyRuns (wholeLimit n) "at" 3 projectBody
  (r.legacy.exceeded.isSome, r.atRun.exceeded.isSome)
/- 全体の上限を超えた At の解析は成功値の由来を失い、起点付きの契約の射影は旧の受理に残る。旧の解析と At の解析の
   どちらかの最後の Run が超過していれば、理由は予算の超過である。上限 3 では両方が、上限 5・6 では At だけが超過し、
   上限 7 では受理する。 -/
#guard at_entry% (runsStopped 3 == (true,true) && wholeReason 3 == some .budgetExceeded)
#guard at_entry% (runsStopped 5 == (false,true) && wholeReason 5 == some .budgetExceeded)
#guard at_entry% (runsStopped 6 == (false,true) && wholeReason 6 == some .budgetExceeded)
#guard at_entry% (runsStopped 7 == (false,false) && (checkProgramAccepted (input [] projectBody) (wholeLimit 7)
  (program [] projectBody)).toBool)

private theorem handle_resource (P : Refinement.Program) :
    (StandardModel.builtins P).isResource "File.Handle" = true := rfl
attribute [local cbv_eval] handle_resource

/- 文の with の値のブロックでも At の bind と Ok 腕の由来を引き継ぐ。
   資源を開く呼び出しの代わりに、資源型の引数を値の末尾へ返す。 -/
private def withBody : Block := .last (.withE "File.Handle"
  (.block (.bind .bind (result root) (check root)
    (.discard (.matchE string (.local 0)
      (.cons [⟨.con none "Result.Ok" [.var],[0]⟩] none (.last (project root))
        (.cons [⟨.wild,[]⟩] none (.last (.literal (.string "error"))) .nil)))
      (.last (.local 4)))))
  (.last (.literal (.string "with"))))
private def withProgram : Program :=
  let p := program [] withBody (some (.opaque "File.Handle" .top))
  {p with defs := fun n => (p.defs n).map fun d => {d with eff := Eff.single stateEff}}
private def withInput : Check.Input :=
  {input [] withBody (some (.opaque "File.Handle" .top)) with D := withProgram.declarations}
#guard at_entry% ((CheckTables.checkProgram withInput withProgram).toBool)
#guard at_entry% ((checkProgramAccepted withInput required withProgram).toBool)


end
end Benitoite.Release.Refinement.Surface.AtScopeEntryExamples
