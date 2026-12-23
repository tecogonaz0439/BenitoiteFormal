import Benitoite.Release.Refinement.Surface.ReflectTypedRest

/-! # 本体の写しの言明の相互再帰の組み上げ

式・式の列・腕の列・ブロックの言明（`Expr.ReflectTypedWithPipe`・`Exprs.ReflectTyped`・`Arms.ReflectTyped`・
`Block.ReflectTyped`）を、全ての構成子について相互の構造再帰で組み上げる。各構成子には、前の文書で示した形ごとの言明を
当てる。

符号の反転（`.neg`）と二項演算（`.binary`）の言明は仮定（`hneg`・`hbin`）に置く。検査（`E_Neg`・`E_Binary`）は結果の
型を演算子の組込み（`q.opPrim`）の署名（`q.B.sig`）から読むが、`ReflectInputsAgree` はその署名の結果の sort を整数・
真偽値に限らないので、二つの言明は今の前提からは示せない。 -/

namespace Benitoite.Release.Refinement.Surface
open Check

/-! ## 相互再帰の組み上げ -/

section Assemble

variable {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv}
  (hneg : ∀ (t : Ty) (x : Expr), x.ReflectTyped S B Renv → (Expr.neg t x).ReflectTyped S B Renv)
  (hbin : ∀ (op : BinOp) (t : Ty) (l r : Expr), l.ReflectTyped S B Renv → r.ReflectTyped S B Renv →
    (Expr.binary op t l r).ReflectTyped S B Renv)

include hneg hbin
set_option linter.unusedSectionVars false

mutual
  /-- 式の帰納法の結論（式の言明とパイプの右辺の子の言明）を、全ての式について示す。符号の反転と二項演算の言明は
  仮定（`hneg`・`hbin`）から得る。 -/
  theorem Expr.reflectTypedWithPipe_of : (e : Expr) → e.ReflectTypedWithPipe S B Renv
    | .local i => Expr.ReflectTypedWithPipe.of_typed (Expr.ReflectTyped.local i)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .builderOp .. => Expr.ReflectTypedWithPipe.of_none (fun _ _ _ => rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .constE _ body => Expr.ReflectTypedWithPipe.of_typed
        (Expr.ReflectTyped.constE (Expr.reflectTypedWithPipe_of body).1)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .funName .. => Expr.ReflectTypedWithPipe.of_none (fun _ _ _ => rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .funDicts .. => Expr.ReflectTypedWithPipe.of_none (fun _ _ _ => rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .methName .. => Expr.ReflectTypedWithPipe.of_none (fun _ _ _ => rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .primName .. => Expr.ReflectTypedWithPipe.of_none (fun _ _ _ => rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .opName .. => Expr.ReflectTypedWithPipe.of_none (fun _ _ _ => rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .opDicts .. => Expr.ReflectTypedWithPipe.of_none (fun _ _ _ => rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .raise .. => Expr.ReflectTypedWithPipe.of_none (fun _ _ _ => rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .handleFail .. => Expr.ReflectTypedWithPipe.of_none (fun _ _ _ => rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .nullCon _ _ => Expr.ReflectTypedWithPipe.of_typed Expr.ReflectTyped.nullCon
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .conValue .. => Expr.ReflectTypedWithPipe.of_none (fun _ _ _ => rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .literal _ => Expr.ReflectTypedWithPipe.of_typed (Expr.ReflectTyped.leaf rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .negInt _ => Expr.ReflectTypedWithPipe.of_typed (Expr.ReflectTyped.leaf rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .negFloat _ => Expr.ReflectTypedWithPipe.of_typed (Expr.ReflectTyped.leaf rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .negDecimal _ _ => Expr.ReflectTypedWithPipe.of_typed (Expr.ReflectTyped.leaf rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .negInteger8 _ => Expr.ReflectTypedWithPipe.of_typed (Expr.ReflectTyped.leaf rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .negInteger16 _ => Expr.ReflectTypedWithPipe.of_typed (Expr.ReflectTyped.leaf rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .negInteger32 _ => Expr.ReflectTypedWithPipe.of_typed (Expr.ReflectTyped.leaf rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .negFloat32 _ => Expr.ReflectTypedWithPipe.of_typed (Expr.ReflectTyped.leaf rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .unit => Expr.ReflectTypedWithPipe.of_typed (Expr.ReflectTyped.leaf rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .paren x => Expr.ReflectTypedWithPipe.of_typed (Expr.ReflectTyped.paren (Expr.reflectTypedWithPipe_of x).1)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .block b => Expr.ReflectTypedWithPipe.of_typed (Expr.ReflectTyped.block (Block.reflectTyped_of b))
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .conCall _ _ args => Expr.ReflectTypedWithPipe.conCall
        (Expr.ReflectTyped.conCall (Exprs.reflectTyped_of args)) (Exprs.reflectTyped_of args)
    | .record _ _ _ args => Expr.ReflectTypedWithPipe.of_typed
        (Expr.ReflectTyped.record (Exprs.reflectTyped_of args))
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .recordUpdate _ _ _ _ base args => Expr.ReflectTypedWithPipe.of_typed
        (Expr.ReflectTyped.recordUpdate (Expr.reflectTypedWithPipe_of base).1 (Exprs.reflectTyped_of args))
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .call _ _ _ args => Expr.ReflectTypedWithPipe.call
        (Expr.ReflectTyped.call (Exprs.reflectTyped_of args)) (Exprs.reflectTyped_of args)
    | .pipe l rhs => Expr.ReflectTypedWithPipe.of_typed
        (Expr.ReflectTyped.pipe (Expr.reflectTypedWithPipe_of l).1 (Expr.reflectTypedWithPipe_of rhs).2)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .partialCall .. => Expr.ReflectTypedWithPipe.of_none (fun _ _ _ => rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .partialCon .. => Expr.ReflectTypedWithPipe.of_none (fun _ _ _ => rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .binary op t l r => Expr.ReflectTypedWithPipe.of_typed
        (hbin op t l r (Expr.reflectTypedWithPipe_of l).1 (Expr.reflectTypedWithPipe_of r).1)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .neg t x => Expr.ReflectTypedWithPipe.of_typed (hneg t x (Expr.reflectTypedWithPipe_of x).1)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .not x => Expr.ReflectTypedWithPipe.of_typed (Expr.ReflectTyped.not (Expr.reflectTypedWithPipe_of x).1)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .and l r => Expr.ReflectTypedWithPipe.of_typed
        (Expr.ReflectTyped.and (Expr.reflectTypedWithPipe_of l).1 (Expr.reflectTypedWithPipe_of r).1)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .or l r => Expr.ReflectTypedWithPipe.of_typed
        (Expr.ReflectTyped.or (Expr.reflectTypedWithPipe_of l).1 (Expr.reflectTypedWithPipe_of r).1)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .list _ es => Expr.ReflectTypedWithPipe.of_typed (Expr.ReflectTyped.list (Exprs.reflectTyped_of es))
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .listSpread .. => Expr.ReflectTypedWithPipe.of_none (fun _ _ _ => rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .interpolation .. => Expr.ReflectTypedWithPipe.of_none (fun _ _ _ => rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .lam .. => Expr.ReflectTypedWithPipe.of_none (fun _ _ _ => rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .ite c yes no => Expr.ReflectTypedWithPipe.of_typed
        (Expr.ReflectTyped.ite (Expr.reflectTypedWithPipe_of c).1 (Block.reflectTyped_of yes)
          (Block.reflectTyped_of no))
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .elseIf c yes no => Expr.ReflectTypedWithPipe.of_typed
        (Expr.ReflectTyped.elseIf (Expr.reflectTypedWithPipe_of c).1 (Block.reflectTyped_of yes)
          (Expr.reflectTypedWithPipe_of no).1)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .ifOnly c yes => Expr.ReflectTypedWithPipe.of_typed
        (Expr.ReflectTyped.ifOnly (Expr.reflectTypedWithPipe_of c).1 (Block.reflectTyped_of yes))
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .matchE _ s arms => Expr.ReflectTypedWithPipe.of_typed
        (Expr.ReflectTyped.matchE (Expr.reflectTypedWithPipe_of s).1 (Arms.reflectTyped_of arms))
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .returnE _ x => Expr.ReflectTypedWithPipe.of_typed
        (Expr.ReflectTyped.returnE (Expr.reflectTypedWithPipe_of x).1)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .tryResult .. => Expr.ReflectTypedWithPipe.of_none (fun _ _ _ => rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .tryOption .. => Expr.ReflectTypedWithPipe.of_none (fun _ _ _ => rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .tryResultDie .. => Expr.ReflectTypedWithPipe.of_none (fun _ _ _ => rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .tryOptionDie .. => Expr.ReflectTypedWithPipe.of_none (fun _ _ _ => rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .withE .. => Expr.ReflectTypedWithPipe.of_none (fun _ _ _ => rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .lazyE .. => Expr.ReflectTypedWithPipe.of_none (fun _ _ _ => rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .handleE .. => Expr.ReflectTypedWithPipe.of_none (fun _ _ _ => rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .resume .. => Expr.ReflectTypedWithPipe.of_none (fun _ _ _ => rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .externalName .. => Expr.ReflectTypedWithPipe.of_none (fun _ _ _ => rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
  termination_by structural e => e

  /-- 式の列の言明を、全ての式の列について示す。 -/
  theorem Exprs.reflectTyped_of : (es : Exprs) → es.ReflectTyped S B Renv
    | .nil => Exprs.ReflectTyped.nil
    | .cons e rest => Exprs.ReflectTyped.cons (Expr.reflectTypedWithPipe_of e).1 (Exprs.reflectTyped_of rest)
  termination_by structural es => es

  /-- 腕の列の言明を、全ての腕の列について示す。 -/
  theorem Arms.reflectTyped_of : (arms : Arms) → arms.ReflectTyped S B Renv
    | .nil => Arms.ReflectTyped.nil
    | .cons _ none body rest => Arms.ReflectTyped.cons_plain (Block.reflectTyped_of body) (Arms.reflectTyped_of rest)
    | .cons _ (some ge) body rest => Arms.ReflectTyped.cons_guarded (Expr.reflectTypedWithPipe_of ge).1
        (Block.reflectTyped_of body) (Arms.reflectTyped_of rest)
  termination_by structural arms => arms

  /-- ブロックの言明を、全てのブロックについて示す。 -/
  theorem Block.reflectTyped_of : (b : Block) → b.ReflectTyped S B Renv
    | .builderBind _ _ => Block.ReflectTyped.builderBind
    | .empty => Block.ReflectTyped.empty
    | .last e => Block.ReflectTyped.last (Expr.reflectTypedWithPipe_of e).1
    | .lastBind _ _ e => Block.ReflectTyped.lastBind (Expr.reflectTypedWithPipe_of e).1
    | .lastDiscard e => Block.ReflectTyped.lastDiscard (Expr.reflectTypedWithPipe_of e).1
    | .bind _ _ e rest => Block.ReflectTyped.bind (Expr.reflectTypedWithPipe_of e).1 (Block.reflectTyped_of rest)
    | .discard e rest => Block.ReflectTyped.discard (Expr.reflectTypedWithPipe_of e).1 (Block.reflectTyped_of rest)
    | .seq e rest => Block.ReflectTyped.seq (Expr.reflectTypedWithPipe_of e).1 (Block.reflectTyped_of rest)
    | .lastPat _ _ _ e => Block.ReflectTyped.lastPat (Expr.reflectTypedWithPipe_of e).1
    | .bindPat _ _ _ e rest => Block.ReflectTyped.bindPat (Expr.reflectTypedWithPipe_of e).1
        (Block.reflectTyped_of rest)
  termination_by structural b => b
end

end Assemble

/-- 組み上げのブロックの言明: 符号の反転と二項演算の言明を仮定すれば、全てのブロックの言明が成り立つ。 -/
theorem Block.reflectTyped {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv}
    (hneg : ∀ (t : Ty) (x : Expr), x.ReflectTyped S B Renv → (Expr.neg t x).ReflectTyped S B Renv)
    (hbin : ∀ (op : BinOp) (t : Ty) (l r : Expr), l.ReflectTyped S B Renv → r.ReflectTyped S B Renv →
      (Expr.binary op t l r).ReflectTyped S B Renv) (b : Block) : b.ReflectTyped S B Renv :=
  Block.reflectTyped_of hneg hbin b

/-- 組み上げの式の言明（式の帰納法の結論）。 -/
theorem Expr.reflectTypedWithPipe {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv}
    (hneg : ∀ (t : Ty) (x : Expr), x.ReflectTyped S B Renv → (Expr.neg t x).ReflectTyped S B Renv)
    (hbin : ∀ (op : BinOp) (t : Ty) (l r : Expr), l.ReflectTyped S B Renv → r.ReflectTyped S B Renv →
      (Expr.binary op t l r).ReflectTyped S B Renv) (e : Expr) : e.ReflectTypedWithPipe S B Renv :=
  Expr.reflectTypedWithPipe_of hneg hbin e

/-- 組み上げの式の列の言明。 -/
theorem Exprs.reflectTyped {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv}
    (hneg : ∀ (t : Ty) (x : Expr), x.ReflectTyped S B Renv → (Expr.neg t x).ReflectTyped S B Renv)
    (hbin : ∀ (op : BinOp) (t : Ty) (l r : Expr), l.ReflectTyped S B Renv → r.ReflectTyped S B Renv →
      (Expr.binary op t l r).ReflectTyped S B Renv) (es : Exprs) : es.ReflectTyped S B Renv :=
  Exprs.reflectTyped_of hneg hbin es

/-- 組み上げの腕の列の言明。 -/
theorem Arms.reflectTyped {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv}
    (hneg : ∀ (t : Ty) (x : Expr), x.ReflectTyped S B Renv → (Expr.neg t x).ReflectTyped S B Renv)
    (hbin : ∀ (op : BinOp) (t : Ty) (l r : Expr), l.ReflectTyped S B Renv → r.ReflectTyped S B Renv →
      (Expr.binary op t l r).ReflectTyped S B Renv) (arms : Arms) : arms.ReflectTyped S B Renv :=
  Arms.reflectTyped_of hneg hbin arms

end Benitoite.Release.Refinement.Surface
