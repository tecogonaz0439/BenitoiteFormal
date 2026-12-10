import Benitoite.Release.Refinement.Surface.Basic
import Benitoite.Release.Refinement.RangeCode

/-! # 表層の範囲変数の写像

値・型・行の束縛と範囲の束縛を区別する。節の本体だけは、その範囲束縛数だけ写像を持ち上げる。
型注釈は核の `mapRanges` と同じく正規化前の写像を使う。
-/
namespace Benitoite.Release.Refinement.Surface.RangeMap
noncomputable section

mutual
  /-- 辞書の型の範囲変数だけを写し、値の番号と節への所属を保つ。 -/
  def mapDict (ρ : Nat → RangeIx) : DictEv → DictEv
    | .impl i ts ds xs => .impl i (ts.map (Ty.rawMapRanges ρ)) (mapDicts ρ ds) (xs.map (mapIx ρ))
    | .local i => .local i
    | .clause scope i depth => .clause scope i depth
    | .super d c => .super (mapDict ρ d) c
  def mapDicts (ρ : Nat → RangeIx) : List DictEv → List DictEv
    | [] => [] | d :: ds => mapDict ρ d :: mapDicts ρ ds
end

def part (ρ : Nat → RangeIx) : InterpPart → InterpPart
  | .text s => .text s | .stringExpr => .stringExpr
  | .converted a => .converted (Ty.rawMapRanges ρ a)
  | .formatted a spec => .formatted (Ty.rawMapRanges ρ a) spec

mutual
  def mapExpr (ρ : Nat → RangeIx) : Expr → Expr
    | .local i => .local i
    | .builderOp op i args kind => .builderOp op i (mapExprs ρ args) (BuilderKind.mapRanges ρ kind)
    | .constE ty body => .constE (Ty.rawMapRanges ρ ty) (mapExpr ρ body)
    | .funName f tys effs ranges => .funName f (tys.map (Ty.rawMapRanges ρ)) (effs.map (Eff.rawMapRanges ρ)) (ranges.map (mapIx ρ))
    | .funDicts f tys effs dicts names params ret eff ranges => .funDicts f (tys.map (Ty.rawMapRanges ρ)) (effs.map (Eff.rawMapRanges ρ)) (mapDicts ρ dicts) names (params.map (Ty.rawMapRanges ρ)) (Ty.rawMapRanges ρ ret) (Eff.rawMapRanges ρ eff) (ranges.map (mapIx ρ))
    | .methName dict m tys effs dicts names params ret eff ranges => .methName (mapDict ρ dict) m (tys.map (Ty.rawMapRanges ρ)) (effs.map (Eff.rawMapRanges ρ)) (mapDicts ρ dicts) names (params.map (Ty.rawMapRanges ρ)) (Ty.rawMapRanges ρ ret) (Eff.rawMapRanges ρ eff) (ranges.map (mapIx ρ))
    | .primName b tys effs ranges => .primName b (tys.map (Ty.rawMapRanges ρ)) (effs.map (Eff.rawMapRanges ρ)) (ranges.map (mapIx ρ))
    | .opName o tys ranges => .opName o (tys.map (Ty.rawMapRanges ρ)) (ranges.map (mapIx ρ))
    | .opDicts o tys dicts names params ret eff ranges => .opDicts o (tys.map (Ty.rawMapRanges ρ)) (mapDicts ρ dicts) names (params.map (Ty.rawMapRanges ρ)) (Ty.rawMapRanges ρ ret) (Eff.rawMapRanges ρ eff) (ranges.map (mapIx ρ))
    | .raise result error => .raise (Ty.rawMapRanges ρ result) (Ty.rawMapRanges ρ error)
    | .handleFail error result body clause => .handleFail (Ty.rawMapRanges ρ error) (Ty.rawMapRanges ρ result) (mapBlock ρ body) (mapBlock ρ clause)
    | .nullCon c tys => .nullCon c (tys.map (Ty.rawMapRanges ρ))
    | .conValue c tys names params => .conValue c (tys.map (Ty.rawMapRanges ρ)) names (params.map (Ty.rawMapRanges ρ))
    | .literal l => .literal l
    | .negInt n => .negInt n
    | .negFloat x => .negFloat x
    | .negDecimal n scale => .negDecimal n scale
    | .negInteger8 n => .negInteger8 n
    | .negInteger16 n => .negInteger16 n
    | .negInteger32 n => .negInteger32 n
    | .negFloat32 bits => .negFloat32 bits
    | .unit => .unit
    | .paren e => .paren (mapExpr ρ e)
    | .block body => .block (mapBlock ρ body)
    | .conCall c tys args => .conCall c (tys.map (Ty.rawMapRanges ρ)) (mapExprs ρ args)
    | .record c tys positions args => .record c (tys.map (Ty.rawMapRanges ρ)) positions (mapExprs ρ args)
    | .recordUpdate c tys n positions base args => .recordUpdate c (tys.map (Ty.rawMapRanges ρ)) n positions (mapExpr ρ base) (mapExprs ρ args)
    | .call callee labels positions args => .call (mapExpr ρ callee) labels positions (mapExprs ρ args)
    | .pipe lhs rhs => .pipe (mapExpr ρ lhs) (mapExpr ρ rhs)
    | .partialCall callee names args ret eff => .partialCall (mapExpr ρ callee) names (mapHoleArgs ρ args) (Ty.rawMapRanges ρ ret) (Eff.rawMapRanges ρ eff)
    | .partialCon c tys args => .partialCon c (tys.map (Ty.rawMapRanges ρ)) (mapHoleArgs ρ args)
    | .binary op operandTy lhs rhs => .binary op (Ty.rawMapRanges ρ operandTy) (mapExpr ρ lhs) (mapExpr ρ rhs)
    | .neg operandTy e => .neg (Ty.rawMapRanges ρ operandTy) (mapExpr ρ e)
    | .not e => .not (mapExpr ρ e)
    | .and lhs rhs => .and (mapExpr ρ lhs) (mapExpr ρ rhs)
    | .or lhs rhs => .or (mapExpr ρ lhs) (mapExpr ρ rhs)
    | .list elemTy elems => .list (Ty.rawMapRanges ρ elemTy) (mapExprs ρ elems)
    | .listSpread elemTy concat before spread after => .listSpread (Ty.rawMapRanges ρ elemTy) (mapExpr ρ concat) (mapExprs ρ before) (mapExpr ρ spread) (mapExprs ρ after)
    | .interpolation parts es converters => .interpolation (parts.map (part ρ)) (mapExprs ρ es) (mapExprs ρ converters)
    | .lam names params ret eff body => .lam names (params.map (Ty.rawMapRanges ρ)) (Ty.rawMapRanges ρ ret) (Eff.rawMapRanges ρ eff) (mapBlock ρ body)
    | .ite cond yes no => .ite (mapExpr ρ cond) (mapBlock ρ yes) (mapBlock ρ no)
    | .elseIf cond yes no => .elseIf (mapExpr ρ cond) (mapBlock ρ yes) (mapExpr ρ no)
    | .ifOnly cond yes => .ifOnly (mapExpr ρ cond) (mapBlock ρ yes)
    | .matchE resultTy scrutinee arms => .matchE (Ty.rawMapRanges ρ resultTy) (mapExpr ρ scrutinee) (mapArms ρ  arms)
    | .returnE resultTy e => .returnE (Ty.rawMapRanges ρ resultTy) (mapExpr ρ e)
    | .tryResult retArgs ok err e => .tryResult (retArgs.map (Ty.rawMapRanges ρ)) ok err (mapExpr ρ e)
    | .tryOption retArgs someCon noneCon e => .tryOption (retArgs.map (Ty.rawMapRanges ρ)) someCon noneCon (mapExpr ρ e)
    | .tryResultDie successTy ok err dict showMethod exit e message => .tryResultDie (Ty.rawMapRanges ρ successTy) ok err (mapDict ρ dict) showMethod exit (mapExpr ρ e) (mapMaybe ρ message)
    | .tryOptionDie successTy someCon noneCon exit e message => .tryOptionDie (Ty.rawMapRanges ρ successTy) someCon noneCon exit (mapExpr ρ e) (mapMaybe ρ message)
    | .withE o e body => .withE o (mapExpr ρ e) (mapBlock ρ body)
    | .lazyE body => .lazyE (mapBlock ρ body)
    | .handleE body clauses => .handleE (mapBlock ρ body) (mapClauses ρ clauses)
    | .resume k e => .resume k (mapExpr ρ e)
    | .externalName f tys => .externalName f (tys.map (Ty.rawMapRanges ρ))
  termination_by source => sizeOf source
  decreasing_by all_goals (simp_wf <;> omega)
  def mapExprs (ρ : Nat → RangeIx) : Exprs → Exprs
    | .nil => .nil
    | .cons head tail => .cons (mapExpr ρ head) (mapExprs ρ tail)
  termination_by source => sizeOf source
  decreasing_by all_goals (simp_wf <;> omega)
  def mapHoleArgs (ρ : Nat → RangeIx) : HoleArgs → HoleArgs
    | .nil => .nil
    | .expr label position head tail => .expr label position (mapExpr ρ head) (mapHoleArgs ρ tail)
    | .hole label position ty tail => .hole label position (Ty.rawMapRanges ρ ty) (mapHoleArgs ρ tail)
  termination_by source => sizeOf source
  decreasing_by all_goals (simp_wf <;> omega)
  def mapArms (ρ : Nat → RangeIx) : Arms → Arms
    | .nil => .nil
    | .cons alts guard body rest => .cons alts (mapMaybe ρ guard) (mapBlock ρ body) (mapArms ρ rest)
  termination_by source => sizeOf source
  decreasing_by all_goals (simp_wf <;> omega)
  def mapClauses (ρ : Nat → RangeIx) : Clauses → Clauses
    | .nil => .nil
    | .cons op arity ntys body rest dictCount nranges => .cons op arity ntys (mapBlock (liftRanges nranges ρ) body) (mapClauses ρ rest) dictCount nranges
  termination_by source => sizeOf source
  decreasing_by all_goals (simp_wf <;> omega)
  def mapBlock (ρ : Nat → RangeIx) : Block → Block
    | .builderBind kind rest => .builderBind (BuilderKind.mapRanges ρ kind) (mapBlock ρ  rest)
    | .empty => .empty
    | .last e => .last (mapExpr ρ e)
    | .lastBind kind boundTy e => .lastBind kind (Ty.rawMapRanges ρ boundTy) (mapExpr ρ e)
    | .lastDiscard e => .lastDiscard (mapExpr ρ e)
    | .bind kind boundTy e rest => .bind kind (Ty.rawMapRanges ρ boundTy) (mapExpr ρ e) (mapBlock ρ  rest)
    | .discard e rest => .discard (mapExpr ρ e) (mapBlock ρ rest)
    | .seq e rest => .seq (mapExpr ρ e) (mapBlock ρ rest)
    | .lastPat kind pattern boundTy e => .lastPat kind pattern (Ty.rawMapRanges ρ boundTy) (mapExpr ρ e)
    | .bindPat kind pattern boundTy e rest => .bindPat kind pattern (Ty.rawMapRanges ρ boundTy) (mapExpr ρ e) (mapBlock ρ  rest)
  termination_by source => sizeOf source
  decreasing_by all_goals (simp_wf <;> omega)
  def mapMaybe (ρ : Nat → RangeIx) : Option Expr → Option Expr
    | none => none
    | some e => some (mapExpr ρ e)
  termination_by source => sizeOf source
  decreasing_by all_goals (simp_wf <;> omega)

end

end
end Benitoite.Release.Refinement.Surface.RangeMap
