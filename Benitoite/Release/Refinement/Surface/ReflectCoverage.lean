import Benitoite.Release.Refinement.Surface.CheckTables
import Benitoite.Release.Refinement.Surface.ReflectDeclarations

/-!
# `@reflect` の本体の整数のパターンを除いた網羅

`@reflect` の本体では、整数のパターン（リテラル・範囲。`Byte` などの幅の整数の型を含み、入れ子の位置にも当てる）は
数学の整数を覆わないものとして網羅を確かめる。`match` は、整数のパターンも guard も持たない選択肢のパターンだけで、
照合する値の型の上で網羅でなければならない。パターンの束縛は、整数のパターンを持てば、その選択肢を除いた空の行列で
網羅でなければならない（空の型では空の行列も網羅である）。整数のパターンを持たない `match` と束縛は、型付けの網羅の
検査（`Check.exhaustive`）が既に確かめているので、ここでは見ない。

照合する値の型は、型付けの案内から読む。宣言の検査は、型付けと同じ入力（準備の後のプログラム、関数ごとの view と
証明の上限、署名から作った文脈）で本体の推論（`CheckInfer.inferBlockExpected`、範囲を持つ定義では
`CheckOpenInfer.inferBlockExpected`）を呼び直し、有限にした案内と本体を並べて辿る（`Block.reflectCoveredWith`）。
`match` の位置の型は `E_Match` の案内の最初の型、束縛の型は構文の注釈である。案内だけを降りる規則（`E_Sub`・`E_Refine`・
`B_Sub`）では構文の側を進めない。推論が失敗すれば判定は偽である（型付けに通った定義では起きない）。

性質（理由）: 示すのは、`Check.exhaustive` が実際に使う初期領域（`Coverage.initialDomain`）についての網羅である。任意の
篩が整数を替えた値で保たれることは仮定しない（例えば `Integer{v | 9223372036854775807 < v}` は数学の読みでは値を持つが、
担い手の範囲には値が無い）。初期領域ごとに次が成り立つことで、整数を調べない選択肢だけで網羅なら、数学の整数を値に
持つ照合の対象にもどれかの選択肢が合う。
1. `.plain`: 型の形と構成子の所属だけを見る。整数の位置の値を替えても、型の形と構成子は変わらない。
2. `.empty`: 篩が `.falsity` の型で、数学の読みでも値が無い。
3. `.month`: 月の範囲は数学の読みでも同じ値の集まりである。
4. `.nonempty`・`.length`: 整数の位置の値を替えても、リストの長さは変わらない。
5. 整数を調べないパターン（`_`・変数か、整数でない型の位置だけを調べる）の照合の成否は、値の整数の位置だけを替えても
   変わらない。
6. 構成子の一覧は完全である（型付けの入力の `CtorsComplete`）。将来の構成子の扱いは型付けの view の条件に従う。
入れ子の欄の篩が整数を替えた値で保たれることは使わない。
-/

namespace Benitoite.Release.Refinement.Surface
open Check CheckAdmissible

/-- 整数のパターンを持てば、空の行列での網羅を求める（束縛の一つの選択肢を除いた行列）。 -/
def Pattern.reflectBindingCovered (q : Check.Input) (t : Ty) (pat : Pattern) : Bool :=
  !pat.reflectHasInteger || Check.exhaustive q q.D.view t []

/-- 整数のパターンを持つ `match` は、整数のパターンも guard も持たない選択肢のパターンだけで網羅であることを求める。 -/
def Arms.reflectMatchCovered (q : Check.Input) (t : Ty) (arms : Arms) : Bool :=
  !arms.reflectIntegerScrutinee || Check.exhaustive q q.D.view t (arms.reflectPlainPatterns.map Pattern.toCore)

/-- 評価する引数（`Exprs.evaluated`。値の引数を除く書いた順の列）ごとの、パターンの位置の定数の式か
（`reflectPatternSkips` を値でない引数に絞ったもの）。 -/
def reflectEvaluatedSkips (f : Expr) (positions : List Nat) (args : Exprs) : List Bool :=
  ((args.reflectList.zip (reflectPatternSkips f positions args.reflectList)).filter
    fun (e, _) => e.argValueOf?.isNone).map Prod.snd

mutual
  /-- 式と、その式を型付けした案内を並べて辿る。規則と子の案内の対応は `Check.checkExprAt` と同じである。 -/
  def Expr.reflectCoveredWith (q : Check.Input) (e : Expr) (g : Guide) : Bool :=
    match g with
    | .unknown | .failure _ => false
    | .node rule h children => match rule with
      | .E_Local | .E_Literal | .E_NegInt | .E_NegFloat | .E_NegDecimal | .E_NegInteger8 | .E_NegInteger16
      | .E_NegInteger32 | .E_NegFloat32 | .E_Unit | .E_NullCon | .E_ConValue | .E_Fun | .E_Prim
      | .E_CallDirectValues | .E_CallExternalValues | .E_PredicateCall => true
      | .E_Refine | .E_Sub => match children with
        | [ge] => Expr.reflectCoveredWith q e ge
        | _ => false
      | .E_Paren => match e, children with
        | .paren e, [ge] => Expr.reflectCoveredWith q e ge
        | _, _ => false
      | .E_Block => match e, children with
        | .block b, [gb] => Block.reflectCoveredWith q b gb
        | _, _ => false
      | .E_Const => match e, children with
        | .constE _ body, [gb] => Expr.reflectCoveredWith q body gb
        | _, _ => false
      | .E_Record | .E_RecordRefined => match e, children with
        | .record _ _ _ args, [ga] => Exprs.reflectCoveredWith q args ga
        | _, _ => false
      | .E_ConCall => match e, children with
        | .conCall _ _ args, [ga] => Exprs.reflectCoveredWith q args ga
        | _, _ => false
      | .E_RecordUpdate | .E_RecordUpdateRefined => match e, children with
        | .recordUpdate _ _ _ _ base args, [gb, ga] =>
          Expr.reflectCoveredWith q base gb && Exprs.reflectCoveredWith q args ga
        | _, _ => false
      -- `String.matches` のパターンの位置の定数の式（`reflectPatternSkips`）は、子の網羅の判定を省き、案内の列の位置は
      -- 進める（定数の式は照合を持たない。値の引数は案内を持たないので、評価する引数の列 `Exprs.evaluated` に合わせる）。
      | .E_CallDirect | .E_CallExternal => match e, children with
        | .call f _ positions args, [ga] =>
          Exprs.reflectCoveredSkip q args.evaluated (reflectEvaluatedSkips f positions args) ga
        | _, _ => false
      | .E_Call => match e, children with
        | .call f _ _ args, [gf, ga] => Expr.reflectCoveredWith q f gf && Exprs.reflectCoveredWith q args ga
        | _, _ => false
      -- 型付けの準備が作る、欄を対象にする内部の述語の呼出し（`PredicateProjectionCalls.encodedCall`）。網羅は準備の後の
      -- 本体を辿るので、子は保持した元の欄の式の案内である（`CheckInfer` の `E_PredicateProject` と同じ対応）。
      | .E_PredicateProject => match e, children with
        | .partialCall _ [] (.expr none 0 _ (.expr none 1 source .nil)) _ _, [gs] => Expr.reflectCoveredWith q source gs
        | _, _ => false
      | .E_PipeConCall => match e, children with
        | .pipe lhs (.conCall _ _ args), [gl, ga] =>
          Expr.reflectCoveredWith q lhs gl && Exprs.reflectCoveredWith q args ga
        | _, _ => false
      | .E_PipeConValue | .E_PipeApplyDirect => match e, children with
        | .pipe lhs _, [gl] => Expr.reflectCoveredWith q lhs gl
        | _, _ => false
      | .E_PipeCallDirect => match e, children with
        | .pipe lhs (.call f _ positions args), [gl, ga] =>
          Expr.reflectCoveredWith q lhs gl &&
            Exprs.reflectCoveredSkip q args (reflectPatternSkips f positions args.reflectList) ga
        | _, _ => false
      | .E_PipeCall => match e, children with
        | .pipe lhs (.call f _ _ args), [gl, gf, ga] =>
          Expr.reflectCoveredWith q lhs gl && Expr.reflectCoveredWith q f gf && Exprs.reflectCoveredWith q args ga
        | _, _ => false
      | .E_PipeApply => match e, children with
        | .pipe lhs rhs, [gl, gr] => Expr.reflectCoveredWith q lhs gl && Expr.reflectCoveredWith q rhs gr
        | _, _ => false
      | .E_Binary => match e, children with
        | .binary _ _ l r, [gl, gr] => Expr.reflectCoveredWith q l gl && Expr.reflectCoveredWith q r gr
        | _, _ => false
      | .E_Neg => match e, children with
        | .neg _ e, [ge] => Expr.reflectCoveredWith q e ge
        | _, _ => false
      | .E_Not => match e, children with
        | .not e, [ge] => Expr.reflectCoveredWith q e ge
        | _, _ => false
      | .E_And => match e, children with
        | .and l r, [gl, gr] => Expr.reflectCoveredWith q l gl && Expr.reflectCoveredWith q r gr
        | .and l r, [gl, gr, _] => Expr.reflectCoveredWith q l gl && Expr.reflectCoveredWith q r gr
        | _, _ => false
      | .E_Or => match e, children with
        | .or l r, [gl, gr] => Expr.reflectCoveredWith q l gl && Expr.reflectCoveredWith q r gr
        | .or l r, [gl, gr, _] => Expr.reflectCoveredWith q l gl && Expr.reflectCoveredWith q r gr
        | _, _ => false
      | .E_List | .E_ListRefined => match e, children with
        | .list _ es, [ges] => Exprs.reflectCoveredWith q es ges
        | _, _ => false
      | .E_If => match e, children with
        | .ite c yes no, [gc, gy, gn] =>
          Expr.reflectCoveredWith q c gc && Block.reflectCoveredWith q yes gy && Block.reflectCoveredWith q no gn
        | _, _ => false
      | .E_ElseIf => match e, children with
        | .elseIf c yes no, [gc, gy, gn] =>
          Expr.reflectCoveredWith q c gc && Block.reflectCoveredWith q yes gy && Expr.reflectCoveredWith q no gn
        | _, _ => false
      | .E_IfOnly | .E_IfOnlyFacts => match e, children with
        | .ifOnly c yes, [gc, gy] => Expr.reflectCoveredWith q c gc && Block.reflectCoveredWith q yes gy
        | _, _ => false
      | .E_Match => match e, children with
        | .matchE _ s arms, [gs, ga] =>
          arms.reflectMatchCovered q (h.ty 0) && Expr.reflectCoveredWith q s gs && Arms.reflectCoveredWith q arms ga
        | _, _ => false
      | .E_ReturnTail | .E_ReturnOther => match e, children with
        | .returnE _ e, [ge] => Expr.reflectCoveredWith q e ge
        | _, _ => false
      | _ => false
  termination_by structural g

  def Exprs.reflectCoveredWith (q : Check.Input) (es : Exprs) (g : Guide) : Bool :=
    match es, g with
    | .nil, .node .Types_nil _ [] => true
    | .cons e es, .node .Types_cons _ [ge, gs] => Expr.reflectCoveredWith q e ge && Exprs.reflectCoveredWith q es gs
    | .nil, .node .Each_nil _ [] => true
    | .cons e es, .node .Each_cons _ [ge, gs] => Expr.reflectCoveredWith q e ge && Exprs.reflectCoveredWith q es gs
    | _, _ => false
  termination_by structural g

  /-- 式の列の判定で、`skips` が真の位置（書いた順に並べた列の要素ごと）の子の判定を省く。案内の列の位置は進める。 -/
  def Exprs.reflectCoveredSkip (q : Check.Input) (es : Exprs) (skips : List Bool) (g : Guide) : Bool :=
    match es, g with
    | .nil, .node .Types_nil _ [] => true
    | .cons e es, .node .Types_cons _ [ge, gs] =>
      (skips.head? == some true || Expr.reflectCoveredWith q e ge) && Exprs.reflectCoveredSkip q es skips.tail gs
    | .nil, .node .Each_nil _ [] => true
    | .cons e es, .node .Each_cons _ [ge, gs] =>
      (skips.head? == some true || Expr.reflectCoveredWith q e ge) && Exprs.reflectCoveredSkip q es skips.tail gs
    | _, _ => false
  termination_by structural g

  def Arms.reflectCoveredWith (q : Check.Input) (arms : Arms) (g : Guide) : Bool :=
    match arms, g with
    | .nil, .node .Arms_nil _ [] => true
    | .cons _ none body rest, .node .Arms_plain _ [gb, gr] =>
      Block.reflectCoveredWith q body gb && Arms.reflectCoveredWith q rest gr
    | .cons _ (some guard) body rest, .node .Arms_guarded _ [gg, gb, gr] =>
      Expr.reflectCoveredWith q guard gg && Block.reflectCoveredWith q body gb && Arms.reflectCoveredWith q rest gr
    | _, _ => false
  termination_by structural g

  /-- ブロックと、そのブロックを型付けした案内を並べて辿る。規則と子の案内の対応は `Check.checkBlockAt` と同じである。 -/
  def Block.reflectCoveredWith (q : Check.Input) (body : Block) (g : Guide) : Bool :=
    match body, g with
    | .empty, .node .B_Empty _ [] => true
    | .last e, .node .B_Last _ [ge] => Expr.reflectCoveredWith q e ge
    | .lastBind _ _ e, .node .B_LastBind _ [ge] => Expr.reflectCoveredWith q e ge
    | .lastDiscard e, .node .B_LastDiscard _ [ge] => Expr.reflectCoveredWith q e ge
    | .bind _ _ e rest, .node .B_Bind _ [ge, gr] => Expr.reflectCoveredWith q e ge && Block.reflectCoveredWith q rest gr
    | .discard e rest, .node .B_Discard _ [ge, gr] => Expr.reflectCoveredWith q e ge && Block.reflectCoveredWith q rest gr
    | .seq e rest, .node .B_Seq _ [ge, gr] => Expr.reflectCoveredWith q e ge && Block.reflectCoveredWith q rest gr
    | .seq e rest, .node .B_SeqFacts _ [ge, gr] => Expr.reflectCoveredWith q e ge && Block.reflectCoveredWith q rest gr
    | .lastPat _ pat t e, .node .B_LastPat _ [ge] => pat.reflectBindingCovered q t && Expr.reflectCoveredWith q e ge
    | .bindPat _ pat t e rest, .node .B_BindPat _ [ge, gr] =>
      pat.reflectBindingCovered q t && Expr.reflectCoveredWith q e ge && Block.reflectCoveredWith q rest gr
    | body, .node .B_Sub _ [gb] => Block.reflectCoveredWith q body gb
    | _, _ => false
  termination_by structural g
end

/-- 型付け（`CheckDeclarations.bodyResult`）と同じ推論で、本体の有限の案内を作る。失敗すれば `none`。 -/
def reflectClosedGuide (q : Check.Input) (rows : List Bool) (C : TypeCtx) (Γ : Ctx) (Φ : List Pred)
    (path : List Nat) (body : Block) (a : Ty) (e : Eff) : Option Guide :=
  match (CheckInfer.inferBlockExpected q {logic := q.logicCertificates} rows [] C Γ Φ (some a) .tail path body a e).toCheck with
  | .ok result => some (CheckFinite.guide q.formation.atoms result.guide)
  | .error _ => none

/-- 範囲を持つ定義の型付け（`CheckOpenDeclarations.bodyResult`）と同じ推論で、本体の有限の案内を作る。 -/
def reflectOpenGuide (q : Check.Input) (rows : List Bool) (C : TypeCtx) (Γ : Ctx) (Φ : List Pred)
    (path : List Nat) (body : Block) (a : Ty) (e : Eff) : Option Guide :=
  match (CheckOpenInfer.inferBlockExpected q {logic := q.logicCertificates} rows [] C Γ Φ (some a) .tail path body a e).toCheck with
  | .ok result => some (CheckFinite.guide q.formation.atoms result.guide)
  | .error _ => none

/-- 末尾の型と効果で案内を作り、本体と並べて辿る検査器（型付けの `checkBodyTel` に渡す形）。案内が作れなければ偽。 -/
def reflectCoverageChecker
    (guide : Check.Input → List Bool → TypeCtx → Ctx → List Pred → List Nat → Block → Ty → Eff → Option Guide) :
    CheckDeclarations.BlockChecker := fun q rows C Γ Φ path body a e =>
  match guide q rows C Γ Φ path body a e with
  | some g => body.reflectCoveredWith q g
  | none => false

/-- 依存列の束縛の下で網羅を辿る。依存列の辿りは型付けと同じ `checkBodyTel` を使う。 -/
def reflectCoveredTel
    (guide : Check.Input → List Bool → TypeCtx → Ctx → List Pred → List Nat → Block → Ty → Eff → Option Guide)
    (q : Check.Input) (rows : List Bool) (C : TypeCtx) (Γ : Ctx) (Φ : List Pred) (path : List Nat) :
    Tel → Block → Bool :=
  CheckDeclarations.checkBodyTel (reflectCoverageChecker guide) q rows C Γ Φ path

/-- 一つの定義の網羅の判定。範囲の型付けを選ぶ条件と入力は `CheckDeclarations.checkDef` と同じである。 -/
def Def.reflectCoverageOk (q : Check.Input) (path : List Nat) (d : Def) : Bool :=
  if d.rangeParams = [] ∧ RangeClauseSource.block d.body = false then
    reflectCoveredTel reflectClosedGuide (CheckDeclarations.definitionInput q d) (telQ d.neffs d.toFunDecl.tel)
      d.tparams [] [] (path ++ [1]) d.toFunDecl.tel d.body
  else
    reflectCoveredTel reflectOpenGuide (CheckOpenDeclarations.definitionInput q d) (telQ d.neffs d.toFunDecl.tel)
      d.tparams [] [] (path ++ [1]) d.toFunDecl.tel d.body

/-- 一覧の定義を、型付け（`CheckTables.checkPreparedProgram` の `checkNamed`）と同じ位置・view・証明の上限で辿り、
`reflect` を持つ定義の網羅を確かめる。 -/
def reflectCoverageNamed (q : Check.Input) (p : Program) : List FunName → Nat → Bool
  | [], _ => true
  | n :: ns, i =>
    (match p.defs n with
      | some d => !d.reflect.isSome ||
          d.reflectCoverageOk {q with D := q.D.withView (p.functionViews n), proofSteps := q.functionSteps n} ([0] ++ [i])
      | none => true) && reflectCoverageNamed q p ns (i + 1)

/-- 実入口の網羅の判定。型付けと同じ準備（`CheckPreparation.prepare`）の後の入力とプログラムで辿る。`reflectNames` が
空のプログラムは見ない（`reflect` を持つ定義があれば、宣言の検査 `Program.reflectDeclsOk` が断る）。 -/
def Program.reflectCoverageOk (q : Check.Input) (p : Program) : Bool :=
  if p.reflectNames.isEmpty then true
  else
    let ready := CheckPreparation.prepare q p
    reflectCoverageNamed ready.input ready.program ready.input.defs 0

/-- 実入口の `@reflect` の検査: 宣言の検査と、整数のパターンを除いた網羅。 -/
def Program.reflectEntryOk (q : Check.Input) (p : Program) : Bool :=
  p.reflectDeclsOkFor q && p.reflectCoverageOk q

/-- 案内を作れなければ、依存列の末尾の判定は偽である（受理を広げない）。 -/
theorem reflectCoveredTel_none {guide q rows C Γ Φ path a e body}
    (h : guide q rows C Γ Φ path body a e = none) :
    reflectCoveredTel guide q rows C Γ Φ path (.done a e) body = false := by
  simp [reflectCoveredTel, CheckDeclarations.checkBodyTel, reflectCoverageChecker, h]

/-- 型付けの推論が失敗すれば、案内は作られない。 -/
theorem reflectClosedGuide_none {q rows C Γ Φ path body a e err}
    (h : (CheckInfer.inferBlockExpected q {logic := q.logicCertificates} rows [] C Γ Φ (some a) .tail path body a e).toCheck
      = .error err) : reflectClosedGuide q rows C Γ Φ path body a e = none := by
  simp [reflectClosedGuide, h]

theorem reflectOpenGuide_none {q rows C Γ Φ path body a e err}
    (h : (CheckOpenInfer.inferBlockExpected q {logic := q.logicCertificates} rows [] C Γ Φ (some a) .tail path body a e).toCheck
      = .error err) : reflectOpenGuide q rows C Γ Φ path body a e = none := by
  simp [reflectOpenGuide, h]

/-- 実入口の検査の成功は、宣言の検査の成功を含む。 -/
theorem Program.reflectDeclsOkFor_of_entry {q : Check.Input} {p : Program} (h : p.reflectEntryOk q = true) :
    p.reflectDeclsOkFor q = true := (Bool.and_eq_true_iff.mp h).1

/-- 宣言の検査が偽なら、実入口の検査も偽である。 -/
theorem Program.reflectEntryOk_of_decls {q : Check.Input} {p : Program} (h : p.reflectDeclsOkFor q = false) :
    p.reflectEntryOk q = false := by
  simp [Program.reflectEntryOk, h]

end Benitoite.Release.Refinement.Surface
