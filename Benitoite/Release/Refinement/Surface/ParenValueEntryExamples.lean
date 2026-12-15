import Benitoite.Release.Refinement.Surface.CheckAccept
import Benitoite.Release.Refinement.PublicNames
import Benitoite.Release.Refinement.SurfaceStandardSupport

/-! # 括弧で囲んだ値の式を値として扱う実入口の局所確認

宣言 `function need(n: Integer, x: Integer{v | v < n}) -> Unit` の後続の引数 `x` の篩は、先行する引数 `n` を参照する。
括弧の脱糖は中の式の脱糖と同じなので（設計書 01-12「Desugaring from the surface language」）、`Expr.valueOf?` は括弧の中が値なら括弧の
式も同じ値とする（`Expr.valueOf?`）。呼び出し `need(n: (k), x: k - 1)` の `n` の位置の `(k)` は、括弧の無い `k` と同じく
値の引数として束縛せずに渡すので（混在の `ArgPlan.direct`）、`x` の篩の義務は `x < k` になる。

括弧を値として読まなかった版は `need(n: (k), x: k - 1)` を拒否した。
ここでは、その4入力を実入口 `CheckAccept.checkProgramAccepted` で判定し直す。

減算 `k - 1` は合成表の精密な行 `%Integer.subtract.refined`（p448、`StandardOperatorPrecision.Entry.subtract`。結果の篩は
`r = k + neg(1)`）で推論する。証明書の探索は `ListLengthRelationEntryExamples` と同じであり、核（`Certificate.check`）が
再検査したものだけを渡す。
-/
namespace Benitoite.Release.Refinement.Surface.ParenValueEntryExamples
open CheckTables
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option cbv.maxSteps 8000000

/-- 精密な減算の行（p448）だけを組込みの表から引く。 -/
private theorem subtract_lookup (P : Refinement.Program) :
    (StandardModel.builtins P).sig "%Integer.subtract.refined" = some StandardModel.Primitive.p448.signature := rfl
attribute [local cbv_opaque] StandardModel.builtins
attribute [local cbv_eval] subtract_lookup

private def unit : Ty := .base .unit
private def int : Ty := .base .integer
private def one : Expr := .literal (.integer ⟨1, by decide⟩)

private def args (es : List Expr) : Exprs := es.foldr Exprs.cons .nil

private def definition (names : List String) (params : List Ty) (ret : Ty) (body : Block) : Def :=
  { tparams := [], neffs := 0, names := names, params := params, ret := ret, eff := .empty, body := body }

/-! ## 入力の定義

局所の番号は最後の引数が 0 であり、篩の中の `.var 0` は篩の対象、`.var 1` 以降は前の引数から数える。 -/

/-- `function need(n: Integer, x: Integer{v | v < n}) -> Unit`、`return ()`。 -/
private def needDef : Def :=
  definition ["n", "x"] [int, .refined int (.lt (.var 0) (.var 1))] unit (.last .unit)

/-- `need(n: <first>, x: <second>)`。名前付きの引数をソース順のまま宣言順に置く。 -/
private def needCall (first second : Expr) : Expr :=
  .call (.funName "need" [] []) [some "n", some "x"] [0, 1] (args [first, second])

/-- `function main(k: Integer) -> Unit`、`return need(n: <first>, x: <second>)`。 -/
private def mainDef (first second : Expr) : Def :=
  definition ["k"] [int] unit (.last (needCall first second))

/-- `k`（局所の番号 0）。 -/
private def k : Expr := .local 0
/-- `(k)`。 -/
private def parenK : Expr := .paren (.local 0)
/-- `k - 1`。 -/
private def kMinusOne : Expr := .binary .sub int (.local 0) one

/-! ## 実入口の入力 -/

private def source (defs : List (String × Def)) : Program :=
  { ({} : Materials).program with
    defs := lookup defs
    cons := (StandardModel.program []).cons
    dataConstructors := fun name =>
      (StandardModel.constructors.filter (fun e => e.2.data == name)).map Prod.fst
    dataInfo := (StandardModel.program []).dataInfo }

private def select : OpPrim
  | .binary .sub, .base .integer => some ("%Integer.subtract.refined", [])
  | _, _ => none

private def input (defs : List (String × Def)) : Check.Input where
  D := (source defs).declarations
  builtinSource := .standard (StandardModel.program [])
  satDec := fun _ _ parameter => !parameter.equality && !parameter.key
  admitsDec := fun name _ ts => name == "%Integer.subtract.refined" && ts.isEmpty
  opPrim := select
  formation := { atoms := StandardSupport.atoms, ctors := (source defs).dataConstructors }
  proofSteps := 1000
  defs := defs.map Prod.fst

private def accept : CheckAccept.AcceptInput :=
  { ok := "Result.Ok", rules := fun _ => none,
    limits := ⟨⟨100, 100⟩, ⟨100, 100⟩⟩, methodKey := fun i m => i ++ "." ++ m }

/-! 整数の比較の含意には、検査する証明書を渡す。探索は `ListLengthRelationEntryExamples` と同じく、二つの事実の
結合・枝の末尾の三つの事実の結合である。 -/

private def linearConflict (keys : KeyTable) (facts : List NNF) : Option Refutation :=
  facts.zipIdx.findSome? fun (_, i) => facts.zipIdx.findSome? fun (_, j) =>
    if CertificateKernel.closeAtom facts i j then some (.closeAtom i j)
    else if CertificateKernel.closeLinear facts i then some (.closeLinear i)
    else do
      let sum ← linearCombination keys.length facts [(i, 1), (j, 1)]
      if sum.coefficients == List.replicate keys.length 0 && decide (sum.bound < 0) then
        some (.derive (.combine [(i, 1), (j, 1)] sum) (.closeLinear facts.length))
      else none

private def nnfWeight : NNF → Nat
  | .and a b | .or a b => 1 + nnfWeight a + nnfWeight b
  | _ => 1

private def tripleConflict (keys : KeyTable) (facts : List NNF) : Option Refutation :=
  facts.zipIdx.findSome? fun (_, i) => facts.zipIdx.findSome? fun (_, j) => facts.zipIdx.findSome? fun (_, k) => do
    let sum ← linearCombination keys.length facts [(i, 1), (j, 1), (k, 1)]
    if sum.coefficients == List.replicate keys.length 0 && decide (sum.bound < 0) then
      some (.derive (.combine [(i, 1), (j, 1), (k, 1)] sum) (.closeLinear facts.length))
    else none

private def proofSearch (keys : KeyTable) : Nat → List NNF → List NNF → Option Refutation
  | 0, _, _ => none
  | fuel + 1, todo, facts =>
    match linearConflict keys facts with
    | some proof => some proof
    | none => match todo with
      | [] => tripleConflict keys facts
      | .falsity :: _ => some (.consume (.closeAtom 0 0))
      | .truth :: rest => (proofSearch keys fuel rest facts).map Refutation.consume
      | .and a b :: rest => (proofSearch keys fuel (a :: b :: rest) facts).map Refutation.consume
      | .or a b :: rest => do
        return .cases (← proofSearch keys fuel (a :: rest) facts) (← proofSearch keys fuel (b :: rest) facts)
      | atom :: rest => (proofSearch keys fuel rest (facts ++ [atom])).map Refutation.consume

private def refuteWith (premise goal : Pred) : Option Certificate := do
  let keys := premise.linearKeys ++ goal.linearKeys
  let nnf ← normalize keys (.and premise (.not goal)) false
  let proof ← proofSearch keys (nnfWeight nnf + 1) [nnf] []
  pure (.refute proof)

private def queryCertificate (query : CheckSubtyping.LogicQuery) : Option Certificate :=
  let premise := Pred.ofConjuncts (query.premises.flatMap Pred.conjuncts)
  (refuteWith premise query.goal).bind fun c =>
    if c.check [] .empty [] query.premises query.goal then some c else none

private def bodyQueries (q : Check.Input) (rows : List Bool) (C : TypeCtx)
    (Γ : Ctx) (path : List Nat) : Tel → Block → List CheckSubtyping.LogicCertificate
  | .param _ a rest, body => bodyQueries q rows C (Γ.extend a) path rest body
  | .done a e, body =>
    match CheckInfer.inferBlockExpected q {} rows [] C Γ [] (some a) .tail path body a e with
    | .error _ => []
    | .ok s => CheckDiagnostics.guideQueries s.guide

/-- 同じ位置の全ての問い合わせで核の検査を通る証明書だけを渡し、無ければ none（検査器の既定の候補）にする。 -/
private def certifiedInput (defs : List (String × Def)) : Check.Input :=
  let q := input defs
  let queries := (defs.zipIdx.flatMap fun ((_, d), i) =>
    bodyQueries q (CheckAdmissible.telQ d.neffs d.toFunDecl.tel) d.tparams [] [0, i, 1] d.toFunDecl.tel d.body).filterMap
      (·.query)
  { q with logicCertificates := fun path _ =>
      let here := queries.filter (·.path == path)
      here.findSome? fun query => do
        let c ← queryCertificate query
        if here.all (fun other => c.check [] .empty [] other.premises other.goal) then
          some { certificate := c, actions := [] }
        else none }

private def program (first second : Expr) : List (String × Def) :=
  [("need", needDef), ("main", mainDef first second)]

private def entry (defs : List (String × Def)) : Except CheckAccept.EntryError Unit :=
  CheckAccept.checkProgramAccepted (certifiedInput defs) accept (source defs)

/-- 実入口が受理する。 -/
private def accepted (defs : List (String × Def)) : Bool := (entry defs).toBool

/-- 実入口が型付けの誤りで断り、その種類が `rejected`（打ち切りの `unknown` ではない）である。 -/
private def rejected (defs : List (String × Def)) : Bool :=
  match entry defs with
  | .error (.typing e) => e.kind == .rejected
  | _ => false

/-- 型付けの誤りの理由の文（受理なら空）。断る位置の規則を記録するために読む。 -/
private def reason (defs : List (String × Def)) : String :=
  match entry defs with
  | .error (.typing e) => e.reason
  | .error (.cover _ _) => "cover"
  | .ok _ => ""

/-- 型付けの誤りの経路（受理なら空）。 -/
private def errorPath (defs : List (String × Def)) : List Nat :=
  match entry defs with
  | .error (.typing e) => e.path
  | _ => []

/-- 本体の論理の問い合わせ（証明書を探す前のもの）。 -/
private def allQueries (defs : List (String × Def)) : List CheckSubtyping.LogicQuery :=
  let q := input defs
  (defs.zipIdx.flatMap fun ((_, d), i) =>
    bodyQueries q (CheckAdmissible.telQ d.neffs d.toFunDecl.tel) d.tparams [] [0, i, 1] d.toFunDecl.tel d.body).filterMap
      (·.query)

/-- `x` の引数の篩の義務 `x < n`。局所の番号は 0 が束縛した `x` の実引数、1 が `k` であり、`n` の実引数 `k`
（または `(k)`）は束縛せずに `.var 1` として渡す。 -/
private def obligation (defs : List (String × Def)) : Option CheckSubtyping.LogicQuery :=
  (allQueries defs).find? fun q => predEq q.goal (.lt (.var 0) (.var 1))

/-- 義務に、核の検査を通る証明書が見つかる。 -/
private def certified (defs : List (String × Def)) : Bool :=
  match obligation defs with
  | some q => (queryCertificate q).isSome
  | none => false

/-- 二つの入力の問い合わせの列が、位置・前提・目標とも構造で一致する。 -/
private def sameQueries (xs ys : List CheckSubtyping.LogicQuery) : Bool :=
  xs.length == ys.length && (xs.zip ys).all fun (a, b) =>
    a.path == b.path && predEq a.goal b.goal && a.premises.length == b.premises.length &&
      (a.premises.zip b.premises).all fun (p, q) => predEq p q

/-- noncomputable な実入口を cbv で評価して #guard へ渡す（`ListLengthRelationEntryExamples` と同じ形）。 -/
elab "paren_entry% " label:str "(" e:term ")" : term => do
  let ty ← Lean.Meta.inferType (← Lean.Elab.Term.elabTerm e none)
  let e ← Lean.Elab.Term.elabTermEnsuringType e ty
  Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
  let e ← Lean.instantiateMVars e
  match ← Lean.Meta.Tactic.Cbv.cbvEntry e with
  | .rfl .. =>
    Lean.logInfo m!"{label.getString}: {e}"
    return e
  | .step value .. =>
    Lean.logInfo m!"{label.getString}: {value}"
    return value

-- 括弧の式の値: `(k)` と `((k))` は `k` と同じ値 `.var 0` であり、引数の位置でも同じである。
#guard paren_entry% "(k) の値" (match parenK.valueOf?.bind Val.toTerm? with
  | some t => termEq t (.var 0) | none => false)
#guard paren_entry% "((k)) の値" (match (Expr.paren parenK).valueOf?.bind Val.toTerm? with
  | some t => termEq t (.var 0) | none => false)
#guard paren_entry% "(k) の引数の位置の値" (match parenK.argValueOf?.bind Val.toTerm? with
  | some t => termEq t (.var 0) | none => false)
#guard paren_entry% "(k - 1) は値でない" ((Expr.paren kMinusOne).valueOf?.isNone)

-- (a) 受理の対照: `k` は値なので `n` へ束縛せずに渡し、p448 の結果 `x = k + neg(1)` から `x < k` を導く。
#guard paren_entry% "(a) need(n: k, x: k - 1) の受理" (accepted (program k kMinusOne))
#guard paren_entry% "(a) x の義務に証明書がある" (certified (program k kMinusOne))
-- (b) 括弧を値として読まなかった版で拒否した入力: `(k)` も値なので (a) と同じ問い合わせになり、受理する。
#guard paren_entry% "(b) need(n: (k), x: k - 1) の受理" (accepted (program parenK kMinusOne))
#guard paren_entry% "(b) の問い合わせは (a) と同じ" (sameQueries (allQueries (program parenK kMinusOne))
  (allQueries (program k kMinusOne)))
#guard paren_entry% "(b) x の義務に証明書がある" (certified (program parenK kMinusOne))
-- (c) 拒否の対照: 括弧の有無によらず `k < k` は成り立たない。
#guard paren_entry% "(c) need(n: (k), x: k) の拒否" (rejected (program parenK k))
#guard paren_entry% "(c) の経路は main の本体" (errorPath (program parenK k) == [0, 1, 1])
#guard paren_entry% "(c) x の義務に証明書が無い" (!certified (program parenK k))
-- (d) 拒否の対照: 括弧の無い `need(n: k, x: k)` も拒否する（(a) の受理が篩の検査を経ていること）。
#guard paren_entry% "(d) need(n: k, x: k) の拒否" (rejected (program k k))
#guard paren_entry% "(d) の理由" (reason (program k k) == "type or certificate check failed")

#print axioms subtract_lookup
#print axioms certifiedInput
#print axioms accepted
#print axioms rejected

end
end Benitoite.Release.Refinement.Surface.ParenValueEntryExamples
