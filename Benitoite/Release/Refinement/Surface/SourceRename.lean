import Benitoite.Release.Refinement.Surface.Basic
import Benitoite.Release.Refinement.Subst
import Benitoite.Release.Refinement.Surface.CheckSource

/-!
# 表層の値の番号の改名

構文の値の参照と型注釈を同じ改名で移す。新しい値の束縛を越えるときは、その束縛を改名から保護する。
（設計書 01-12「Elaborated surface syntax and surface typing」「Evaluation relation for the interval analysis target fragment」）。
-/
namespace Benitoite.Release.Refinement.Surface.SourceRename

mutual
  /-- 辞書の参照は、その実際の値の番号を移す。所属の情報を保てない改名では局所の参照を使う。 -/
  def renameDict (ξ : Nat → Nat) : DictEv → DictEv
    | .impl i ts ds xs => .impl i (ts.map (renameTy ξ)) (renameDicts ξ ds) xs
    | .local i => .local (ξ i)
    | .clause scope i depth =>
        let target := ξ (depth + scope.slot i)
        if scope.slot i ≤ target then .clause scope i (target - scope.slot i)
        else .local target
    | .super d c => .super (renameDict ξ d) c
  def renameDicts (ξ : Nat → Nat) : List DictEv → List DictEv
    | [] => [] | d :: ds => renameDict ξ d :: renameDicts ξ ds
end

private def renameParameters (ξ : Nat → Nat) : List Ty → List Ty
  | [] => []
  | t :: ts => renameTy ξ t :: renameParameters (upRen 1 ξ) ts

private def part (ξ : Nat → Nat) : InterpPart → InterpPart
  | .text s => .text s | .stringExpr => .stringExpr
  | .converted a => .converted (renameTy ξ a)
  | .formatted a spec => .formatted (renameTy ξ a) spec

mutual
  private def rewriteExpr (ξ : Nat → Nat) : Expr → Expr
    | .local i => .local (ξ i)
    | .builderOp op i args kind => .builderOp op (ξ i) (rewriteExprs ξ args) (renameKind ξ kind)
    | .constE ty body => .constE (renameTy ξ ty) (rewriteExpr ξ body)
    | .funName f tys effs ranges => .funName f (tys.map (renameTy ξ)) (effs.map (renameEff ξ)) ranges
    | .funDicts f tys effs dicts names params ret eff ranges => .funDicts f (tys.map (renameTy ξ)) (effs.map (renameEff ξ)) (renameDicts ξ dicts) names (renameParameters ξ params) (renameTy (upRen params.length ξ) ret) (renameEff (upRen params.length ξ) eff) ranges
    | .methName dict m tys effs dicts names params ret eff ranges => .methName (renameDict ξ dict) m (tys.map (renameTy ξ)) (effs.map (renameEff ξ)) (renameDicts ξ dicts) names (renameParameters ξ params) (renameTy (upRen params.length ξ) ret) (renameEff (upRen params.length ξ) eff) ranges
    | .primName b tys effs ranges => .primName b (tys.map (renameTy ξ)) (effs.map (renameEff ξ)) ranges
    | .opName o tys ranges => .opName o (tys.map (renameTy ξ)) ranges
    | .opDicts o tys dicts names params ret eff ranges => .opDicts o (tys.map (renameTy ξ)) (renameDicts ξ dicts) names (renameParameters ξ params) (renameTy (upRen params.length ξ) ret) (renameEff (upRen params.length ξ) eff) ranges
    | .raise result error => .raise (renameTy ξ result) (renameTy ξ error)
    | .handleFail error result body clause => .handleFail (renameTy ξ error) (renameTy ξ result) (rewriteBlock ξ body) (rewriteBlock (upRen 2 ξ) clause)
    | .nullCon c tys => .nullCon c (tys.map (renameTy ξ))
    | .conValue c tys names params => .conValue c (tys.map (renameTy ξ)) names (params.map (renameTy ξ))
    | .literal l => .literal l
    | .negInt n => .negInt n
    | .negFloat x => .negFloat x
    | .negDecimal n scale => .negDecimal n scale
    | .negInteger8 n => .negInteger8 n
    | .negInteger16 n => .negInteger16 n
    | .negInteger32 n => .negInteger32 n
    | .negFloat32 bits => .negFloat32 bits
    | .unit => .unit
    | .paren e => .paren (rewriteExpr ξ e)
    | .block body => .block (rewriteBlock ξ body)
    | .conCall c tys args => .conCall c (tys.map (renameTy ξ)) (rewriteExprs ξ args)
    | .record c tys positions args => .record c (tys.map (renameTy ξ)) positions (rewriteExprs ξ args)
    | .recordUpdate c tys n positions base args => .recordUpdate c (tys.map (renameTy ξ)) n positions (rewriteExpr ξ base) (rewriteExprs ξ args)
    | .call callee labels positions args => .call (rewriteExpr ξ callee) labels positions (rewriteExprs ξ args)
    | .pipe lhs rhs => .pipe (rewriteExpr ξ lhs) (rewriteExpr ξ rhs)
    | .partialCall callee names args ret eff => .partialCall (rewriteExpr ξ callee) names (rewriteHoleArgs ξ 0 args) (renameTy (upRen args.holeTypes.length ξ) ret) (renameEff (upRen args.holeTypes.length ξ) eff)
    | .partialCon c tys args => .partialCon c (tys.map (renameTy ξ)) (rewriteHoleArgs ξ 0 args)
    | .binary op operandTy lhs rhs => .binary op (renameTy ξ operandTy) (rewriteExpr ξ lhs) (rewriteExpr ξ rhs)
    | .neg operandTy e => .neg (renameTy ξ operandTy) (rewriteExpr ξ e)
    | .not e => .not (rewriteExpr ξ e)
    | .and lhs rhs => .and (rewriteExpr ξ lhs) (rewriteExpr ξ rhs)
    | .or lhs rhs => .or (rewriteExpr ξ lhs) (rewriteExpr ξ rhs)
    | .list elemTy elems => .list (renameTy ξ elemTy) (rewriteExprs ξ elems)
    | .listSpread elemTy concat before spread after => .listSpread (renameTy ξ elemTy) (rewriteExpr ξ concat) (rewriteExprs ξ before) (rewriteExpr ξ spread) (rewriteExprs ξ after)
    | .interpolation parts es converters => .interpolation (parts.map (part ξ)) (rewriteExprs ξ es) (rewriteExprs ξ converters)
    | .lam names params ret eff body => .lam names (renameParameters ξ params) (renameTy (upRen params.length ξ) ret) (renameEff (upRen params.length ξ) eff) (rewriteBlock (upRen params.length ξ) body)
    | .ite cond yes no => .ite (rewriteExpr ξ cond) (rewriteBlock ξ yes) (rewriteBlock ξ no)
    | .elseIf cond yes no => .elseIf (rewriteExpr ξ cond) (rewriteBlock ξ yes) (rewriteExpr ξ no)
    | .ifOnly cond yes => .ifOnly (rewriteExpr ξ cond) (rewriteBlock ξ yes)
    | .matchE resultTy scrutinee arms => .matchE (renameTy ξ resultTy) (rewriteExpr ξ scrutinee) (rewriteArms (upRen 1 ξ)  arms)
    | .returnE resultTy e => .returnE (renameTy ξ resultTy) (rewriteExpr ξ e)
    | .tryResult retArgs ok err e => .tryResult (retArgs.map (renameTy ξ)) ok err (rewriteExpr ξ e)
    | .tryOption retArgs someCon noneCon e => .tryOption (retArgs.map (renameTy ξ)) someCon noneCon (rewriteExpr ξ e)
    | .tryResultDie successTy ok err dict showMethod exit e message => .tryResultDie (renameTy ξ successTy) ok err (renameDict ξ dict) showMethod exit (rewriteExpr ξ e) (rewriteMaybe ξ message)
    | .tryOptionDie successTy someCon noneCon exit e message => .tryOptionDie (renameTy ξ successTy) someCon noneCon exit (rewriteExpr ξ e) (rewriteMaybe ξ message)
    | .withE o e body => .withE o (rewriteExpr ξ e) (rewriteBlock (upRen 1 ξ) body)
    | .lazyE body => .lazyE (rewriteBlock ξ body)
    | .handleE body clauses => .handleE (rewriteBlock ξ body) (rewriteClauses ξ clauses)
    | .resume k e => .resume (ξ k) (rewriteExpr ξ e)
    | .externalName f tys => .externalName f (tys.map (renameTy ξ))
  termination_by source => sizeOf source
  decreasing_by all_goals (simp_wf <;> omega)
  private def rewriteExprs (ξ : Nat → Nat) : Exprs → Exprs
    | .nil => .nil
    | .cons head tail => .cons (rewriteExpr ξ head) (rewriteExprs ξ tail)
  termination_by source => sizeOf source
  decreasing_by all_goals (simp_wf <;> omega)
  private def rewriteHoleArgs (ξ : Nat → Nat) (holes : Nat) : HoleArgs → HoleArgs
    | .nil => .nil
    | .expr label position head tail => .expr label position (rewriteExpr ξ head) (rewriteHoleArgs ξ holes tail)
    | .hole label position ty tail => .hole label position (renameTy (upRen holes ξ) ty) (rewriteHoleArgs ξ (holes + 1) tail)
  termination_by source => sizeOf source
  decreasing_by all_goals (simp_wf <;> omega)
  private def rewriteArms (ξ : Nat → Nat) : Arms → Arms
    | .nil => .nil
    | .cons alts guard body rest => .cons alts (rewriteMaybe (upRen (Arm.bindersOf (Alternative.toCoreList alts)) ξ) guard) (rewriteBlock (upRen (Arm.bindersOf (Alternative.toCoreList alts)) ξ) body) (rewriteArms ξ rest)
  termination_by source => sizeOf source
  decreasing_by all_goals (simp_wf <;> omega)
  private def rewriteClauses (ξ : Nat → Nat) : Clauses → Clauses
    | .nil => .nil
    | .cons op arity ntys body rest dictCount nranges => .cons op arity ntys (rewriteBlock (upRen (arity + dictCount + 1) ξ) body) (rewriteClauses ξ rest) dictCount nranges
  termination_by source => sizeOf source
  decreasing_by all_goals (simp_wf <;> omega)
  private def rewriteBlock (ξ : Nat → Nat) : Block → Block
    | .builderBind kind rest => .builderBind (renameKind ξ kind) (rewriteBlock (upRen 1 ξ)  rest)
    | .empty => .empty
    | .last e => .last (rewriteExpr ξ e)
    | .lastBind kind boundTy e => .lastBind kind (renameTy ξ boundTy) (rewriteExpr ξ e)
    | .lastDiscard e => .lastDiscard (rewriteExpr ξ e)
    | .bind kind boundTy e rest => .bind kind (renameTy ξ boundTy) (rewriteExpr ξ e) (rewriteBlock (upRen 1 ξ)  rest)
    | .discard e rest => .discard (rewriteExpr ξ e) (rewriteBlock ξ rest)
    | .seq e rest => .seq (rewriteExpr ξ e) (rewriteBlock ξ rest)
    | .lastPat kind pattern boundTy e => .lastPat kind pattern (renameTy ξ boundTy) (rewriteExpr ξ e)
    | .bindPat kind pattern boundTy e rest => .bindPat kind pattern (renameTy ξ boundTy) (rewriteExpr ξ e) (rewriteBlock (upRen pattern.binders ξ)  rest)
  termination_by source => sizeOf source
  decreasing_by all_goals (simp_wf <;> omega)
  private def rewriteMaybe (ξ : Nat → Nat) : Option Expr → Option Expr
    | none => none
    | some e => some (rewriteExpr ξ e)
  termination_by source => sizeOf source
  decreasing_by all_goals (simp_wf <;> omega)

end

/-- 既存の束縛を保護して、自由な値の番号と注釈を移す。 -/
def expr (ξ : Nat → Nat) (source : Expr) : Expr := rewriteExpr ξ source

/-- 既存の束縛を保護して、自由な値の番号と注釈を移す。 -/
def block (ξ : Nat → Nat) (body : Block) : Block := rewriteBlock ξ body

@[simp] theorem expr_local (ξ : Nat → Nat) (i : Nat) :
    expr ξ (.local i) = .local (ξ i) := by
  simp only [expr, rewriteExpr]

@[simp] theorem block_last (ξ : Nat → Nat) (e : Expr) :
    block ξ (.last e) = .last (expr ξ e) := by
  simp only [block, rewriteBlock, expr]

/-! ## ソースの有限支持の保存

改名は値の番号と型注釈の値の参照だけを移し、効果の原子を変えない。改名の前後で、型の情報を付けたソースの
有限支持（`CheckSource.BlockSupport`）は同値である（設計書 07-04「Scope of the formalization with refinements」）。交換の本体の形成が、
照合の腕の本体と見張りの支持を改名の後へ引き継ぐ。 -/

section SupportPreservation
open CheckSource CheckArguments

mutual
  private theorem tySubst_support (p : Atom → Prop) (sigma : ObservationEnv) (a : Ty) :
      (a.rawSubstV sigma).Support p ↔ a.Support p := by
    cases a <;> simp only [Ty.rawSubstV, Ty.Support, tySubst_support, tysSubst_support,
      effSubst_support, telSubst_support]
  private theorem tysSubst_support (p : Atom → Prop) (sigma : ObservationEnv) (ts : List Ty) :
      Ty.SupportList p (substVTys sigma ts) ↔ Ty.SupportList p ts := by
    cases ts <;> simp only [substVTys, Ty.SupportList, tySubst_support, tysSubst_support]
  private theorem effSubst_support (p : Atom → Prop) (sigma : ObservationEnv) (e : Eff) :
      (e.rawSubstV sigma).Support p ↔ e.Support p := by
    cases e <;> simp only [Eff.rawSubstV, Eff.Support, tysSubst_support]
  private theorem telSubst_support (p : Atom → Prop) (sigma : ObservationEnv) (t : Tel) :
      (t.rawSubstV sigma).Support p ↔ t.Support p := by
    cases t <;> simp only [Tel.rawSubstV, Tel.Support, tySubst_support, effSubst_support, telSubst_support]
end

private theorem type_renamed (p : Atom → Prop) (xi : Nat → Nat) (a : Ty) :
    (renameTy xi a).Support p ↔ a.Support p := by
  rw [renameTy_eq_rawSubstV, tySubst_support]

private theorem effect_renamed (p : Atom → Prop) (xi : Nat → Nat) (e : Eff) :
    (renameEff xi e).Support p ↔ e.Support p := by
  rw [renameEff_eq_rawSubstV, effSubst_support]

private theorem types_renamed (p : Atom → Prop) (xi : Nat → Nat) (ts : List Ty) :
    Ty.SupportList p (ts.map (renameTy xi)) ↔ Ty.SupportList p ts := by
  induction ts <;> simp only [List.map_nil, List.map_cons, Ty.SupportList, type_renamed, *]

private theorem effects_renamed (p : Atom → Prop) (xi : Nat → Nat) (es : List Eff) :
    (∀ e ∈ es.map (renameEff xi), e.Support p) ↔ (∀ e ∈ es, e.Support p) := by
  simp only [List.forall_mem_map, effect_renamed]

private theorem parameters_renamed (p : Atom → Prop) (xi : Nat → Nat) (ts : List Ty) :
    Ty.SupportList p (renameParameters xi ts) ↔ Ty.SupportList p ts := by
  induction ts generalizing xi <;> simp only [renameParameters, Ty.SupportList, type_renamed, *]

private theorem kind_renamed (p : Atom → Prop) (xi : Nat → Nat) (k : BuilderKind) :
    (renameKind xi k).contents.Support p ↔ k.contents.Support p := by
  cases k <;> simp only [renameKind, BuilderKind.contents, Ty.Support, type_renamed]

private theorem parts_renamed (atoms : List Atom) (xi : Nat → Nat) (ps : List InterpPart) :
    PartsSupport atoms (ps.map (part xi)) ↔ PartsSupport atoms ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases p <;> simp only [List.map_cons, part, PartsSupport, ih, type_renamed]

mutual
  private theorem dict_renamed (atoms : List Atom) (xi : Nat → Nat) (d : DictEv) :
      DictSupport atoms (renameDict xi d) ↔ DictSupport atoms d := by
    cases d <;> simp only [renameDict, DictSupport, types_renamed, dict_renamed, dicts_renamed]
    case clause => split <;> rfl
  private theorem dicts_renamed (atoms : List Atom) (xi : Nat → Nat) (ds : List DictEv) :
      DictsSupport atoms (renameDicts xi ds) ↔ DictsSupport atoms ds := by
    cases ds <;> simp only [renameDicts, DictsSupport, dict_renamed, dicts_renamed]
end


mutual
  private theorem expression_renamed (q : CheckFormation.Input) (B : Builtins) (xi : Nat → Nat) (e : Expr) :
      ExprSupport q B (rewriteExpr xi e) ↔ ExprSupport q B e := by
    cases e <;> simp only [rewriteExpr, ExprSupport, HeadInputsSupport, type_renamed, effect_renamed,
      types_renamed, effects_renamed, parameters_renamed, kind_renamed, parts_renamed, dict_renamed,
      dicts_renamed]
    all_goals repeat' first
      | rfl
      | apply and_congr
      | apply expression_renamed
      | apply expressions_renamed
      | apply block_renamed
      | apply holes_renamed
      | apply arms_renamed
      | apply clauses_renamed
      | apply message_renamed
  termination_by sizeOf e
  decreasing_by all_goals (subst_vars; simp_wf <;> omega)

  private theorem expressions_renamed (q : CheckFormation.Input) (B : Builtins) (xi : Nat → Nat) (es : Exprs) :
      ExprsSupport q B (rewriteExprs xi es) ↔ ExprsSupport q B es := by
    cases es <;> simp only [rewriteExprs, ExprsSupport]
    all_goals repeat' first
      | rfl
      | apply and_congr
      | apply expression_renamed
      | apply expressions_renamed
      | apply block_renamed
      | apply holes_renamed
      | apply arms_renamed
      | apply clauses_renamed
      | apply message_renamed
  termination_by sizeOf es
  decreasing_by all_goals (subst_vars; simp_wf <;> omega)

  private theorem block_renamed (q : CheckFormation.Input) (B : Builtins) (xi : Nat → Nat) (b : Block) :
      BlockSupport q B (rewriteBlock xi b) ↔ BlockSupport q B b := by
    cases b <;> simp only [rewriteBlock, BlockSupport, type_renamed, kind_renamed]
    all_goals repeat' first
      | rfl
      | apply and_congr
      | apply expression_renamed
      | apply expressions_renamed
      | apply block_renamed
      | apply holes_renamed
      | apply arms_renamed
      | apply clauses_renamed
      | apply message_renamed
  termination_by sizeOf b
  decreasing_by all_goals (subst_vars; simp_wf <;> omega)

  private theorem holes_renamed (q : CheckFormation.Input) (B : Builtins) (xi : Nat → Nat) (depth : Nat) (args : HoleArgs) :
      HolesSupport q B (rewriteHoleArgs xi depth args) ↔ HolesSupport q B args := by
    cases args <;> simp only [rewriteHoleArgs, HolesSupport, type_renamed]
    all_goals repeat' first
      | rfl
      | apply and_congr
      | apply expression_renamed
      | apply expressions_renamed
      | apply block_renamed
      | apply holes_renamed
      | apply arms_renamed
      | apply clauses_renamed
      | apply message_renamed
  termination_by sizeOf args
  decreasing_by all_goals (subst_vars; simp_wf <;> omega)

  private theorem arms_renamed (q : CheckFormation.Input) (B : Builtins) (xi : Nat → Nat) (xs : Arms) :
      ArmsSupport q B (rewriteArms xi xs) ↔ ArmsSupport q B xs := by
    cases xs <;> simp only [rewriteArms, ArmsSupport]
    all_goals repeat' first
      | rfl
      | apply and_congr
      | apply expression_renamed
      | apply expressions_renamed
      | apply block_renamed
      | apply holes_renamed
      | apply arms_renamed
      | apply clauses_renamed
      | apply message_renamed
  termination_by sizeOf xs
  decreasing_by all_goals (subst_vars; simp_wf <;> omega)

  private theorem clauses_renamed (q : CheckFormation.Input) (B : Builtins) (xi : Nat → Nat) (xs : Clauses) :
      ClausesSupport q B (rewriteClauses xi xs) ↔ ClausesSupport q B xs := by
    cases xs <;> simp only [rewriteClauses, ClausesSupport]
    all_goals repeat' first
      | rfl
      | apply and_congr
      | apply expression_renamed
      | apply expressions_renamed
      | apply block_renamed
      | apply holes_renamed
      | apply arms_renamed
      | apply clauses_renamed
      | apply message_renamed
  termination_by sizeOf xs
  decreasing_by all_goals (subst_vars; simp_wf <;> omega)

  private theorem message_renamed (q : CheckFormation.Input) (B : Builtins) (xi : Nat → Nat) (e : Option Expr) :
      MessageSupport q B (rewriteMaybe xi e) ↔ MessageSupport q B e := by
    cases e <;> simp only [rewriteMaybe, MessageSupport]
    all_goals repeat' first
      | rfl
      | apply and_congr
      | apply expression_renamed
      | apply expressions_renamed
      | apply block_renamed
      | apply holes_renamed
      | apply arms_renamed
      | apply clauses_renamed
      | apply message_renamed
  termination_by sizeOf e
  decreasing_by all_goals (subst_vars; simp_wf <;> omega)
end

/-- 改名の前後で、本体の有限支持は同値である。 -/
theorem block_support_preserved (q : CheckFormation.Input) (B : Builtins) (xi : Nat → Nat) (b : Block) :
    BlockSupport q B (block xi b) ↔ BlockSupport q B b :=
  block_renamed q B xi b

/-- 改名の前後で、式の有限支持は同値である。 -/
theorem expr_support_preserved (q : CheckFormation.Input) (B : Builtins) (xi : Nat → Nat) (e : Expr) :
    ExprSupport q B (expr xi e) ↔ ExprSupport q B e :=
  expression_renamed q B xi e

end SupportPreservation

end Benitoite.Release.Refinement.Surface.SourceRename
