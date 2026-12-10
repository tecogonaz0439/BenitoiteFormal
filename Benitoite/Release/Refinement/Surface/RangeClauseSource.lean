import Benitoite.Release.Refinement.Surface.Syntax

/-! 旧閉判断の互換経路と、範囲束縛を扱う有限な開判断の経路をソースから選ぶ。 -/
namespace Benitoite.Release.Refinement.Surface.RangeClauseSource
mutual
  /-- 範囲の列を持つ実装の辞書は、範囲文脈を持つ検査で型付ける。 -/
  def dictRanges : DictEv → Bool
    | .impl _ _ ds xs => !xs.isEmpty || dictsRanges ds
    | .local _ | .clause _ _ _ => false
    | .super d _ => dictRanges d
  def dictsRanges : List DictEv → Bool
    | [] => false
    | d :: ds => dictRanges d || dictsRanges ds
end

mutual
  def expr : Expr → Bool
    | .builderOp _ _ es _ | .conCall _ _ es | .record _ _ _ es | .list _ es => exprs es
    | .constE _ e | .paren e | .not e | .neg _ e | .returnE _ e | .resume _ e => expr e
    | .block b | .lazyE b | .lam _ _ _ _ b => block b
    | .handleFail _ _ b c => block b || block c
    | .recordUpdate _ _ _ _ e es | .call e _ _ es => expr e || exprs es
    | .pipe a b | .and a b | .or a b | .binary _ _ a b => expr a || expr b
    | .partialCall e _ hs _ _ => expr e || holes hs
    | .partialCon _ _ hs => holes hs
    | .listSpread _ f before spread after => expr f || exprs before || expr spread || exprs after
    | .interpolation _ es fs => exprs es || exprs fs
    | .ite c y n => expr c || block y || block n
    | .elseIf c y n => expr c || block y || expr n
    | .ifOnly c y | .withE _ c y => expr c || block y
    | .matchE _ e as => expr e || arms as
    | .tryResult _ _ _ e | .tryOption _ _ _ e => expr e
    | .tryResultDie _ _ _ _ _ _ e m | .tryOptionDie _ _ _ _ e m => expr e || message m
    | .handleE b cs => block b || clauses cs
    | .funDicts _ _ _ ds _ _ _ _ _ | .opDicts _ _ ds _ _ _ _ _ => dictsRanges ds
    | .methName d _ _ _ ds _ _ _ _ _ => dictRanges d || dictsRanges ds
    | .local _ | .funName _ _ _ _
    | .primName _ _ _ _ | .opName _ _ _ | .raise _ _
    | .nullCon _ _ | .conValue _ _ _ _ | .literal _ | .negInt _ | .negFloat _ | .negDecimal _ _
    | .negInteger8 _ | .negInteger16 _ | .negInteger32 _ | .negFloat32 _ | .unit | .externalName _ _ => false
  def exprs : Exprs → Bool
    | .nil => false
    | .cons e es => expr e || exprs es
  def holes : HoleArgs → Bool
    | .nil => false
    | .expr _ _ e hs => expr e || holes hs
    | .hole _ _ _ hs => holes hs
  def message : Option Expr → Bool
    | none => false
    | some e => expr e
  def arms : Arms → Bool
    | .nil => false
    | .cons _ g b rest => message g || block b || arms rest
  def clauses : Clauses → Bool
    | .nil => false
    | .cons _ _ _ body rest _ n => decide (n ≠ 0) || block body || clauses rest
  def block : Block → Bool
    | .empty => false
    | .builderBind _ b => block b
    | .last e | .lastDiscard e | .lastBind _ _ e | .lastPat _ _ _ e => expr e
    | .bind _ _ e b | .bindPat _ _ _ e b | .discard e b | .seq e b => expr e || block b
end
end Benitoite.Release.Refinement.Surface.RangeClauseSource
