import Benitoite.Release.Refinement.Surface.AtScopeSound

/-! # At の由来、記号的被覆、実応答の局所の境界例 -/
namespace Benitoite.Release.Refinement.Surface.AtScopeExamples
open AtScopeState ScopeState

/- At は旧六規則の lookup に混ぜず、専用の lookupAt だけで引く。 -/
#guard let rules := ScopeSound.productionRules (fun _ => none) (fun _ => none)
  (rules.lookup "Scope.checkPathInAt").isNone &&
    (rules.lookupAt "Scope.checkPathInAt").isSome &&
    (rules.lookupAt "Scope.checkPathIn").isNone

private def exactRoot : RangeIx := .fixed (.based .root (.exact ["data","a"]))
private def treeRoot : RangeIx := .fixed (.based .root (.tree ["data"]))

/- 起点と secrets を静的に絶対形へ展開せず、同じ記号内の被覆を使う。 -/
#guard [
  AtCovers treeRoot exactRoot,
  AtCovers (.fixed (.based .cwd (.tree ["data"]))) exactRoot,
  AtCovers (.fixed (.path (.tree ["data"]))) exactRoot,
  AtCovers (.fixed .secrets) (.fixed .secrets),
  AtCovers treeRoot (.fixed .secrets),
  AtCovers .top (.fixed .secrets)
] == [true,false,false,true,false,true]

/- 範囲変数は同じ番号か Top だけを許し、逆向きや固定の狭い範囲は許さない。 -/
#guard [
  AtCovers (.rvar 0) (.rvar 0),
  AtCovers (.rvar 1) (.rvar 0),
  AtCovers .top (.rvar 0),
  AtCovers treeRoot (.rvar 0),
  AtCovers (.rvar 0) .top
] == [true,false,true,false,false]

/- 未束縛の範囲変数を Top で補完しない。 -/
#guard OpenScopeAccept.close [] (.rvar 0) == none

example {θ o v} : ¬ AtScopeState.factModel "Result.Ok" θ (.checked o 4) 5 v :=
  checked_wrong_id (by omega)

example {θ o v key} (h : AtCheckedModels θ o v) (hi : o.index = .rvar 0) :
    AtCheckedModels θ ⟨key,.top⟩ v := by
  apply widen_models h
  rw [hi]
  rfl

/- 範囲変数で選んだ由来を、同じ具体化で実行した Result に結ぶ。 -/
example {θ key r vs v} (hi : OpenScopeAccept.close θ (.rvar 0) = some r)
    (hr : AtScopeRule.checkPath.run r vs = some v) :
    AtScopeState.factModel "Result.Ok" θ (.result ⟨key,.rvar 0⟩) 7 v :=
  AtScopeRule.production_sound "Result.Ok" (by decide) θ key (.rvar 0) r vs v hi hr

private def token : PathEnv := ⟨["srv"],["cwd"],[],none,none,
  some [.exact ["keys","first"],.exact ["keys","second"]]⟩

/- 規則の実行は起点付きの添字と保存対象をそのまま保持する。 -/
#guard match AtScopeRule.checkPath.run (.based .root (.tree ["data"]))
    [.pathBases token,.const (.string "{root}/data/**"),.const (.string "/srv/data/a")] with
  | some (.con "Result.Ok" _ [.checkedAt (.based .root (.tree ["data"])) (some ρ)
      (.path ["srv","data","a"]) none]) => ρ == token
  | _ => false
#guard match AtScopeRule.checkPath.run (.based .cwd (.tree ["data"]))
    [.pathBases token,.const (.string "{root}/data/**"),.const (.string "/srv/data/a")] with
  | some (.con "Result.Error" _ [.atError detail]) => detail.failure == .staticIndex
  | _ => false

/- secrets の第二原子でも成功し、一覧外と空一覧は成功しない。 -/
#guard match AtScopeRule.checkPath.run .secrets
    [.pathBases token,.const (.string "{secrets}"),.const (.string "/keys/second")] with
  | some (.con "Result.Ok" _ [.checkedAt .secrets (some ρ) (.path ["keys","second"]) none]) => ρ == token
  | _ => false
#guard match AtScopeRule.checkPath.run .secrets
    [.pathBases token,.const (.string "{secrets}"),.const (.string "/keys/other")] with
  | some (.con "Result.Error" _ [.atError detail]) => detail.failure == .dynamicCondition
  | _ => false
#guard match AtScopeRule.checkPath.run .secrets
    [.pathBases {token with secrets := some []},.const (.string "{secrets}"),.const (.string "/keys/second")] with
  | some (.con "Result.Error" _ [.atError detail]) => detail.failure == .dynamicCondition
  | _ => false

end Benitoite.Release.Refinement.Surface.AtScopeExamples
