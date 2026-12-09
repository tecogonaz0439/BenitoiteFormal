import Benitoite.Release.Refinement.AtDeltaCore
import Benitoite.Release.Refinement.StandardModelResponse

/-! # 公開の At の署名と実応答の小例 -/
namespace Benitoite.Release.Refinement.AtDeltaExamples

/-- 表の比較で期待する公開の一行。 -/
def expectedSignature : PrimSig :=
  ⟨[],0,["bases","pattern","path"],[.pathBases,.base .string,.base .string],
    .data "Result" [.opaque "Scope.PathIn" (.rvar 0),atErrorType],Eff.empty,
    (fun _ ts => ts = []),.pure,none,[.path],.untargeted⟩

example : ScopeSignatures.entries.lookup "Scope.checkPathInAt" = some expectedSignature := rfl
example : StandardModel.signature "Scope.checkPathInAt" = some expectedSignature := rfl

theorem production_lookup (P : Program) :
    (StandardModel.builtins P).sig "Scope.checkPathInAt" = some expectedSignature := rfl

theorem production_delta (P : Program) (ts es rs ws) :
    (StandardModel.builtins P).delta "Scope.checkPathInAt" ts es rs ws =
      AtDelta.delta "Scope.checkPathInAt" ts es rs ws := rfl

private def token : PathEnv := ⟨[],[],[],none,none,none⟩
private def bound : RangeExpr := .absolute (.path (.tree ["data"]))
#guard match AtDelta.delta "Scope.checkPathInAt" [] [] [bound]
    [.pathBases token,.const (.string "/data/**"),.const (.string "/data/a")] with
  | some (.val (.con "Result.Ok" _ [.checkedAt r (some s) (.path ["data","a"]) none])) =>
    r == bound && s == token
  | _ => false
#guard match AtDelta.delta "Scope.checkPathInAt" [] [] [.absolute (.path (.exact ["data","b"]))]
    [.pathBases token,.const (.string "/data/**"),.const (.string "/data/a")] with
  | some (.val (.con "Result.Error" _ [.atError d])) =>
    d.failure == .staticIndex && d.parsedPattern == some bound &&
      d.parsedTarget == some (.absolute (.path ["data","a"]))
  | _ => false

end Benitoite.Release.Refinement.AtDeltaExamples
