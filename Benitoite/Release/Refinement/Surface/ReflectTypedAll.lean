import Benitoite.Release.Refinement.Surface.ReflectChecker

/-! # 本体の写しの言明の相互再帰の組み上げ

式・式の列・腕の列・ブロックの言明（`Expr.ReflectTypedWithPipeFor`・`Exprs.ReflectTypedFor`・`Arms.ReflectTypedFor`・
`Block.ReflectTypedFor`）を、規則ごとの分解の事実の束 `K.Spec` を満たす検査器の組 `K` について、全ての構成子について相互の
構造再帰で組み上げる。各構成子には、前の文書で示した形ごとの言明を当てる。符号の反転（`.neg`）と二項演算（`.binary`）の
言明は `Surface/ReflectTypedOperators.lean` にある。閉じた経路の言明（`Block.reflectTyped` など）は、閉じた経路の検査器の組
（`Check.reflectChecker_spec`）への特殊化である。開いた経路の検査器の組への特殊化は `Surface/ReflectCheckerOpen.lean`。 -/

namespace Benitoite.Release.Refinement.Surface
open Check

/-! ## 相互再帰の組み上げ -/

section Assemble

variable {K : ReflectChecker} {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv}

mutual
  /-- 式の帰納法の結論（式の言明とパイプの右辺の子の言明）を、全ての式について示す。 -/
  theorem Expr.reflectTypedWithPipeFor_of (hK : K.Spec) : (e : Expr) → e.ReflectTypedWithPipeFor K S B Renv
    | .local i => Expr.ReflectTypedWithPipeFor.of_typed (Expr.ReflectTypedFor.local hK.core hK.leaf i)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .builderOp .. => Expr.ReflectTypedWithPipeFor.of_none (fun _ _ _ => rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .constE _ body => Expr.ReflectTypedWithPipeFor.of_typed
        (Expr.ReflectTypedFor.constE hK.core hK.control (Expr.reflectTypedWithPipeFor_of hK body).1)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .funName .. => Expr.ReflectTypedWithPipeFor.of_none (fun _ _ _ => rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .funDicts .. => Expr.ReflectTypedWithPipeFor.of_none (fun _ _ _ => rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .methName .. => Expr.ReflectTypedWithPipeFor.of_none (fun _ _ _ => rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .primName .. => Expr.ReflectTypedWithPipeFor.of_none (fun _ _ _ => rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .opName .. => Expr.ReflectTypedWithPipeFor.of_none (fun _ _ _ => rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .opDicts .. => Expr.ReflectTypedWithPipeFor.of_none (fun _ _ _ => rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .raise .. => Expr.ReflectTypedWithPipeFor.of_none (fun _ _ _ => rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .handleFail .. => Expr.ReflectTypedWithPipeFor.of_none (fun _ _ _ => rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .nullCon _ _ => Expr.ReflectTypedWithPipeFor.of_typed (Expr.ReflectTypedFor.nullCon hK.core hK.literal.nullCon_inv)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .conValue .. => Expr.ReflectTypedWithPipeFor.of_none (fun _ _ _ => rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .literal _ => Expr.ReflectTypedWithPipeFor.of_typed (Expr.ReflectTypedFor.leaf hK.core hK.literal.leaf_inv rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .negInt _ => Expr.ReflectTypedWithPipeFor.of_typed (Expr.ReflectTypedFor.leaf hK.core hK.literal.leaf_inv rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .negFloat _ => Expr.ReflectTypedWithPipeFor.of_typed (Expr.ReflectTypedFor.leaf hK.core hK.literal.leaf_inv rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .negDecimal _ _ => Expr.ReflectTypedWithPipeFor.of_typed (Expr.ReflectTypedFor.leaf hK.core hK.literal.leaf_inv rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .negInteger8 _ => Expr.ReflectTypedWithPipeFor.of_typed (Expr.ReflectTypedFor.leaf hK.core hK.literal.leaf_inv rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .negInteger16 _ => Expr.ReflectTypedWithPipeFor.of_typed (Expr.ReflectTypedFor.leaf hK.core hK.literal.leaf_inv rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .negInteger32 _ => Expr.ReflectTypedWithPipeFor.of_typed (Expr.ReflectTypedFor.leaf hK.core hK.literal.leaf_inv rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .negFloat32 _ => Expr.ReflectTypedWithPipeFor.of_typed (Expr.ReflectTypedFor.leaf hK.core hK.literal.leaf_inv rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .unit => Expr.ReflectTypedWithPipeFor.of_typed (Expr.ReflectTypedFor.leaf hK.core hK.literal.leaf_inv rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .paren x => Expr.ReflectTypedWithPipeFor.of_typed (Expr.ReflectTypedFor.paren hK.core (Expr.reflectTypedWithPipeFor_of hK x).1)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .block b => Expr.ReflectTypedWithPipeFor.of_typed (Expr.ReflectTypedFor.block hK.core (Block.reflectTypedFor_of hK b))
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .conCall _ _ args => Expr.ReflectTypedWithPipeFor.conCall
        (Expr.ReflectTypedFor.conCall hK.core hK.call.types_cons hK.data.conCall_inv (Exprs.reflectTypedFor_of hK args)) (Exprs.reflectTypedFor_of hK args)
    | .record _ _ _ args => Expr.ReflectTypedWithPipeFor.of_typed
        (Expr.ReflectTypedFor.record hK.core hK.call.types_cons hK.data.record_inv (Exprs.reflectTypedFor_of hK args))
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .recordUpdate _ _ _ _ base args => Expr.ReflectTypedWithPipeFor.of_typed
        (Expr.ReflectTypedFor.recordUpdate hK.core hK.call.types_cons hK.data.recordUpdate_inv (Expr.reflectTypedWithPipeFor_of hK base).1 (Exprs.reflectTypedFor_of hK args))
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .call _ _ _ args => Expr.ReflectTypedWithPipeFor.call
        (Expr.ReflectTypedFor.call hK.core hK.call (Exprs.reflectTypedFor_of hK args)) (Exprs.reflectTypedFor_of hK args)
    | .pipe l rhs => Expr.ReflectTypedWithPipeFor.of_typed
        (Expr.ReflectTypedFor.pipe hK.core hK.call.types_cons hK.pipe (Expr.reflectTypedWithPipeFor_of hK l).1 (Expr.reflectTypedWithPipeFor_of hK rhs).2)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .partialCall .. => Expr.ReflectTypedWithPipeFor.of_none (fun _ _ _ => rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .partialCon .. => Expr.ReflectTypedWithPipeFor.of_none (fun _ _ _ => rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .binary op t l r => Expr.ReflectTypedWithPipeFor.of_typed
        (Expr.ReflectTypedFor.binary hK.core hK.ops (Expr.reflectTypedWithPipeFor_of hK l).1 (Expr.reflectTypedWithPipeFor_of hK r).1)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .neg t x => Expr.ReflectTypedWithPipeFor.of_typed (Expr.ReflectTypedFor.neg hK.core hK.ops (Expr.reflectTypedWithPipeFor_of hK x).1)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .not x => Expr.ReflectTypedWithPipeFor.of_typed (Expr.ReflectTypedFor.not hK.core hK.control (Expr.reflectTypedWithPipeFor_of hK x).1)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .and l r => Expr.ReflectTypedWithPipeFor.of_typed
        (Expr.ReflectTypedFor.and hK.core hK.leaf hK.short (Expr.reflectTypedWithPipeFor_of hK l).1 (Expr.reflectTypedWithPipeFor_of hK r).1)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .or l r => Expr.ReflectTypedWithPipeFor.of_typed
        (Expr.ReflectTypedFor.or hK.core hK.leaf hK.short (Expr.reflectTypedWithPipeFor_of hK l).1 (Expr.reflectTypedWithPipeFor_of hK r).1)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .list _ es => Expr.ReflectTypedWithPipeFor.of_typed (Expr.ReflectTypedFor.list hK.core hK.call.types_cons hK.data.list_inv (Exprs.reflectTypedFor_of hK es))
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .listSpread .. => Expr.ReflectTypedWithPipeFor.of_none (fun _ _ _ => rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .interpolation .. => Expr.ReflectTypedWithPipeFor.of_none (fun _ _ _ => rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .lam .. => Expr.ReflectTypedWithPipeFor.of_none (fun _ _ _ => rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .ite c yes no => Expr.ReflectTypedWithPipeFor.of_typed
        (Expr.ReflectTypedFor.ite hK.core hK.control (Expr.reflectTypedWithPipeFor_of hK c).1 (Block.reflectTypedFor_of hK yes)
          (Block.reflectTypedFor_of hK no))
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .elseIf c yes no => Expr.ReflectTypedWithPipeFor.of_typed
        (Expr.ReflectTypedFor.elseIf hK.core hK.branch (Expr.reflectTypedWithPipeFor_of hK c).1 (Block.reflectTypedFor_of hK yes)
          (Expr.reflectTypedWithPipeFor_of hK no).1)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .ifOnly c yes => Expr.ReflectTypedWithPipeFor.of_typed
        (Expr.ReflectTypedFor.ifOnly hK.core hK.branch (Expr.reflectTypedWithPipeFor_of hK c).1 (Block.reflectTypedFor_of hK yes))
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .matchE _ s arms => Expr.ReflectTypedWithPipeFor.of_typed
        (Expr.ReflectTypedFor.matchE hK.core hK.arms (Expr.reflectTypedWithPipeFor_of hK s).1 (Arms.reflectTypedFor_of hK arms))
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .returnE _ x => Expr.ReflectTypedWithPipeFor.of_typed
        (Expr.ReflectTypedFor.returnE hK.core hK.control (Expr.reflectTypedWithPipeFor_of hK x).1)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .tryResult .. => Expr.ReflectTypedWithPipeFor.of_none (fun _ _ _ => rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .tryOption .. => Expr.ReflectTypedWithPipeFor.of_none (fun _ _ _ => rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .tryResultDie .. => Expr.ReflectTypedWithPipeFor.of_none (fun _ _ _ => rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .tryOptionDie .. => Expr.ReflectTypedWithPipeFor.of_none (fun _ _ _ => rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .withE .. => Expr.ReflectTypedWithPipeFor.of_none (fun _ _ _ => rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .lazyE .. => Expr.ReflectTypedWithPipeFor.of_none (fun _ _ _ => rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .handleE .. => Expr.ReflectTypedWithPipeFor.of_none (fun _ _ _ => rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .resume .. => Expr.ReflectTypedWithPipeFor.of_none (fun _ _ _ => rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | .externalName .. => Expr.ReflectTypedWithPipeFor.of_none (fun _ _ _ => rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
  termination_by structural e => e

  /-- 式の列の言明を、全ての式の列について示す。 -/
  theorem Exprs.reflectTypedFor_of (hK : K.Spec) : (es : Exprs) → es.ReflectTypedFor K S B Renv
    | .nil => Exprs.ReflectTypedFor.nil
    | .cons e rest => Exprs.ReflectTypedFor.cons (Expr.reflectTypedWithPipeFor_of hK e).1 (Exprs.reflectTypedFor_of hK rest)
  termination_by structural es => es

  /-- 腕の列の言明を、全ての腕の列について示す。 -/
  theorem Arms.reflectTypedFor_of (hK : K.Spec) : (arms : Arms) → arms.ReflectTypedFor K S B Renv
    | .nil => Arms.ReflectTypedFor.nil
    | .cons _ none body rest => Arms.ReflectTypedFor.cons_plain hK.arms (Block.reflectTypedFor_of hK body) (Arms.reflectTypedFor_of hK rest)
    | .cons _ (some ge) body rest => Arms.ReflectTypedFor.cons_guarded hK.arms (Expr.reflectTypedWithPipeFor_of hK ge).1
        (Block.reflectTypedFor_of hK body) (Arms.reflectTypedFor_of hK rest)
  termination_by structural arms => arms

  /-- ブロックの言明を、全てのブロックについて示す。 -/
  theorem Block.reflectTypedFor_of (hK : K.Spec) : (b : Block) → b.ReflectTypedFor K S B Renv
    | .builderBind _ _ => Block.ReflectTypedFor.builderBind
    | .empty => Block.ReflectTypedFor.empty hK.core hK.block
    | .last e => Block.ReflectTypedFor.last hK.core (Expr.reflectTypedWithPipeFor_of hK e).1
    | .lastBind _ _ e => Block.ReflectTypedFor.lastBind hK.core hK.block (Expr.reflectTypedWithPipeFor_of hK e).1
    | .lastDiscard e => Block.ReflectTypedFor.lastDiscard hK.core hK.block (Expr.reflectTypedWithPipeFor_of hK e).1
    | .bind _ _ e rest => Block.ReflectTypedFor.bind hK.core hK.block (Expr.reflectTypedWithPipeFor_of hK e).1 (Block.reflectTypedFor_of hK rest)
    | .discard e rest => Block.ReflectTypedFor.discard hK.core hK.block (Expr.reflectTypedWithPipeFor_of hK e).1 (Block.reflectTypedFor_of hK rest)
    | .seq e rest => Block.ReflectTypedFor.seq hK.core hK.branch (Expr.reflectTypedWithPipeFor_of hK e).1 (Block.reflectTypedFor_of hK rest)
    | .lastPat _ _ _ e => Block.ReflectTypedFor.lastPat hK.core hK.pat (Expr.reflectTypedWithPipeFor_of hK e).1
    | .bindPat _ _ _ e rest => Block.ReflectTypedFor.bindPat hK.core hK.pat (Expr.reflectTypedWithPipeFor_of hK e).1
        (Block.reflectTypedFor_of hK rest)
  termination_by structural b => b
end

end Assemble

/-- 組み上げのブロックの言明（検査器の組 `K` の版）: 規則ごとの分解の事実の束 `K.Spec` を満たす検査器の組について、全ての
ブロックの言明が成り立つ。 -/
theorem Block.reflectTypedFor {K : ReflectChecker} (hK : K.Spec) {S : List SortSlot} {B : ReflectBodyEnv}
    {Renv : ReflectEnv} (b : Block) : b.ReflectTypedFor K S B Renv :=
  Block.reflectTypedFor_of hK b

/-- 組み上げの式の言明（式の帰納法の結論。検査器の組 `K` の版）。 -/
theorem Expr.reflectTypedWithPipeFor {K : ReflectChecker} (hK : K.Spec) {S : List SortSlot} {B : ReflectBodyEnv}
    {Renv : ReflectEnv} (e : Expr) : e.ReflectTypedWithPipeFor K S B Renv :=
  Expr.reflectTypedWithPipeFor_of hK e

/-- 組み上げの式の列の言明（検査器の組 `K` の版）。 -/
theorem Exprs.reflectTypedFor {K : ReflectChecker} (hK : K.Spec) {S : List SortSlot} {B : ReflectBodyEnv}
    {Renv : ReflectEnv} (es : Exprs) : es.ReflectTypedFor K S B Renv :=
  Exprs.reflectTypedFor_of hK es

/-- 組み上げの腕の列の言明（検査器の組 `K` の版）。 -/
theorem Arms.reflectTypedFor {K : ReflectChecker} (hK : K.Spec) {S : List SortSlot} {B : ReflectBodyEnv}
    {Renv : ReflectEnv} (arms : Arms) : arms.ReflectTypedFor K S B Renv :=
  Arms.reflectTypedFor_of hK arms

/-! ## 閉じた経路の検査器の組への特殊化 -/

/-- 式の帰納法の結論を、全ての式について示す（閉じた経路）。 -/
theorem Expr.reflectTypedWithPipe_of {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} (e : Expr) :
    e.ReflectTypedWithPipe S B Renv :=
  Expr.reflectTypedWithPipeFor_of Check.reflectChecker_spec e

/-- 式の列の言明を、全ての式の列について示す（閉じた経路）。 -/
theorem Exprs.reflectTyped_of {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} (es : Exprs) :
    es.ReflectTyped S B Renv :=
  Exprs.reflectTypedFor_of Check.reflectChecker_spec es

/-- 腕の列の言明を、全ての腕の列について示す（閉じた経路）。 -/
theorem Arms.reflectTyped_of {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} (arms : Arms) :
    arms.ReflectTyped S B Renv :=
  Arms.reflectTypedFor_of Check.reflectChecker_spec arms

/-- ブロックの言明を、全てのブロックについて示す（閉じた経路）。 -/
theorem Block.reflectTyped_of {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} (b : Block) :
    b.ReflectTyped S B Renv :=
  Block.reflectTypedFor_of Check.reflectChecker_spec b

/-- 組み上げのブロックの言明: 全てのブロックの言明が成り立つ。 -/
theorem Block.reflectTyped {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv}
    (b : Block) : b.ReflectTyped S B Renv :=
  Block.reflectTypedFor Check.reflectChecker_spec b

/-- 組み上げの式の言明（式の帰納法の結論）。 -/
theorem Expr.reflectTypedWithPipe {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv}
    (e : Expr) : e.ReflectTypedWithPipe S B Renv :=
  Expr.reflectTypedWithPipeFor Check.reflectChecker_spec e

/-- 組み上げの式の列の言明。 -/
theorem Exprs.reflectTyped {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv}
    (es : Exprs) : es.ReflectTyped S B Renv :=
  Exprs.reflectTypedFor Check.reflectChecker_spec es

/-- 組み上げの腕の列の言明。 -/
theorem Arms.reflectTyped {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv}
    (arms : Arms) : arms.ReflectTyped S B Renv :=
  Arms.reflectTypedFor Check.reflectChecker_spec arms

end Benitoite.Release.Refinement.Surface
