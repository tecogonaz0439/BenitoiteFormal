import Benitoite.Release.Refinement.Surface.CheckAccept
import Benitoite.Release.Refinement.SurfaceStandardSupport

/-! # 非空の篩が `Result.mapError` の直接の呼び出し・穴の部分適用・パイプを通るかの実入口の局所確認

`NonEmptyList[T]` は篩付きの List の別名 `List[T]{xs | 0 < List.length(xs)}` であり、表層の入力では展開済みの
`nonemptyType T` で書く。`Result.mapError[T, X, Y](r: Result[T, X], f: function(error: X) -> Y) -> Result[T, Y]` は
Lean の標準の表に無いので、同じ署名と本体の利用者の関数 `mapError` として置く。非空の値の源は利用者の関数
`source(xs: NonEmptyList[Integer]) -> Result[NonEmptyList[Integer], String]`、非空を要求する受け手は利用者の関数
`needs(value: NonEmptyList[Integer]) -> Integer` である。

表層の入力は、型検査器が選んだ型引数を `funName` と穴の型・展開後の結果型に書き出した形である
（設計書 01-12「Elaborated surface syntax and surface typing」）。各形について、型引数 `T` を篩付きの List（`nonemptyType`）に
した版と、基の List にした版を置く。穴の部分適用は展開後のラムダ `function(r: Result[T, String]) -> Result[T, String]`
を作り、パイプはそのラムダに左辺を一引数で渡す（01-02「Pipes」の規則 2、01-12 の表の `e1 |> e2` の行）。
-/
namespace Benitoite.Release.Refinement.Surface.NonEmptyPipeEntryExamples
open CheckTables
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option cbv.maxSteps 8000000

attribute [local cbv_opaque] StandardModel.builtins

private abbrev vt : TParamDecl := TypeCtx.valueParam
private def int : Ty := .base .integer
private def ints : Ty := .list int
private def string : Ty := .base .string
private def ne : Ty := nonemptyType int
private def okC : ConName := "Result.Ok"
private def errC : ConName := "Result.Error"
private def resultTy (a e : Ty) : Ty := .data "Result" [a, e]
private def one (e : Expr) : Exprs := .cons e .nil
private def zero : Expr := .literal (.integer ⟨0, by decide⟩)

/-- `mapError[T, X, Y](r: Result[T, X], f: function(error: X) -> Y) -> Result[T, Y]`。本体は標準の
`Result.mapError` と同じ照合である。腕の中の局所は束縛した欄が 0、照合の対象が 1、`f` が 2、`r` が 3 である。 -/
private def mapErrorDef : Def where
  tparams := [vt, vt, vt]
  neffs := 0
  names := ["r", "f"]
  params := [resultTy (.tvar 0) (.tvar 1), .fn ["error"] [.tvar 1] (.tvar 2) Eff.empty]
  ret := resultTy (.tvar 0) (.tvar 2)
  eff := .empty
  body := .last (.matchE (resultTy (.tvar 0) (.tvar 2)) (.local 1)
    (.cons [⟨.con none okC [.var], [0]⟩] none
        (.last (.conCall okC [.tvar 0, .tvar 2] (one (.local 0))))
      (.cons [⟨.con none errC [.var], [0]⟩] none
        (.last (.conCall errC [.tvar 0, .tvar 2] (one (.call (.local 2) [some "error"] [0] (one (.local 0))))))
        .nil)))

/-- `source(xs: NonEmptyList[Integer]) -> Result[NonEmptyList[Integer], String]`（処理系の探りの `nonempty` の代わり）。 -/
private def sourceDef : Def where
  tparams := []
  neffs := 0
  names := ["xs"]
  params := [ne]
  ret := resultTy ne string
  eff := .empty
  body := .last (.conCall okC [ne, string] (one (.local 0)))

/-- `needs(value: NonEmptyList[Integer]) -> Integer`（処理系の探りの `NonEmptyList.head` の代わり）。 -/
private def needsDef : Def where
  tparams := []
  neffs := 0
  names := ["value"]
  params := [ne]
  ret := int
  eff := .empty
  body := .last zero

private def sourceCall (e : Expr) : Expr := .call (.funName "source" [] []) [some "xs"] [0] (one e)
private def needsCall (e : Expr) : Expr := .call (.funName "needs" [] []) [some "value"] [0] (one e)
/-- `lambda(error: String) -> String return error`。 -/
private def lam : Expr := .lam ["error"] [string] string Eff.empty (.last (.local 0))
private def mapErrorName (t : Ty) : Expr := .funName "mapError" [t, string, string] []

/-- (2) の右辺 `Result.mapError(r: source(xs: xs), f: lambda...)`（直接の呼び出し）。 -/
private def directCall (t : Ty) (xs : Nat) : Expr :=
  .call (mapErrorName t) [some "r", some "f"] [0, 1] (.cons (sourceCall (.local xs)) (one lam))

/-- (3) の右辺 `source(xs: xs) |> Result.mapError(r: _, f: lambda...)`（穴の部分適用へのパイプ）。 -/
private def pipeCall (t : Ty) (xs : Nat) : Expr :=
  .pipe (sourceCall (.local xs))
    (.partialCall (mapErrorName t) ["r", "f"]
      (.hole (some "r") 0 (resultTy t string) (.expr (some "f") 1 lam .nil)) (resultTy t string) Eff.empty)

/-- (書き換え) `source(xs: xs) |> Result.mapError(f: lambda...)`（穴の無い右辺。左辺を宣言位置 0 に補う）。 -/
private def pipePositionCall (t : Ty) (xs : Nat) : Expr :=
  .pipe (sourceCall (.local xs)) (.call (mapErrorName t) [some "f"] [1] (one lam))

private def tryR (e : Expr) : Expr := .tryResult [int, string] okC errC e

private def probe (body : Block) : Def where
  tparams := []
  neffs := 0
  names := ["xs"]
  params := [ne]
  ret := resultTy int string
  eff := .empty
  body := body

/-- 末尾 `return Result.Ok(needs(value: x))`（x は番号 0）。 -/
private def finish : Block := .last (.conCall okC [int, string] (one (needsCall (.local 0))))

/-- (1) `bind x <- try source(xs: xs) or return`。 -/
private def tryOnlyDef : Def := probe (.bind .bind ne (tryR (sourceCall (.local 0))) finish)

/-- (2) `bind r <- Result.mapError(r: source(xs: xs), f: ...)`・`bind x <- try r or return`。 -/
private def directDef (t : Ty) : Def :=
  probe (.bind .bind (resultTy t string) (directCall t 0) (.bind .bind t (tryR (.local 0)) finish))

/-- (3) `bind r <- source(xs: xs) |> Result.mapError(r: _, f: ...)`・`bind x <- try r or return`。 -/
private def pipeBoundDef (t : Ty) : Def :=
  probe (.bind .bind (resultTy t string) (pipeCall t 0) (.bind .bind t (tryR (.local 0)) finish))

/-- (4) `bind x <- try source(xs: xs) |> Result.mapError(r: _, f: ...) or return`（元の一行の形）。 -/
private def pipeTryDef (t : Ty) : Def := probe (.bind .bind t (tryR (pipeCall t 0)) finish)

/-- (書き換え) `bind x <- try source(xs: xs) |> Result.mapError(f: ...) or return`。 -/
private def pipePositionDef (t : Ty) : Def := probe (.bind .bind t (tryR (pipePositionCall t 0)) finish)

private def program (main : Def) : List (String × Def) :=
  [("mapError", mapErrorDef), ("source", sourceDef), ("needs", needsDef), ("probe", main)]

private def source (defs : List (String × Def)) : Program :=
  { ({} : Materials).program with
    defs := lookup defs
    cons := (StandardModel.program []).cons
    dataConstructors := fun name =>
      (StandardModel.constructors.filter (fun e => e.2.data == name)).map Prod.fst
    dataInfo := (StandardModel.program []).dataInfo }

private def input (defs : List (String × Def)) : Check.Input where
  D := (source defs).declarations
  builtinSource := .standard (StandardModel.program [])
  satDec := fun _ _ parameter => !parameter.equality && !parameter.key
  admitsDec := fun _ _ _ => false
  opPrim := fun _ _ => none
  formation := { atoms := StandardSupport.atoms, ctors := (source defs).dataConstructors }
  proofSteps := 1000
  defs := defs.map Prod.fst

private def accept : CheckAccept.AcceptInput :=
  { ok := okC, rules := fun _ => none,
    limits := ⟨⟨100, 100⟩, ⟨100, 100⟩⟩, methodKey := fun i m => i ++ "." ++ m }

/-! 篩の含意には、交換の入力と同じく検査する証明書を渡す（`CheckedRangeEntryExamples` と同じ探索）。
同じ位置に複数の問い合わせが出るときは、その全てで核の検査（`Certificate.check`）を通る証明書だけを渡し、
無ければ none（検査器の既定の候補）にして、含意の義務を省略しない。 -/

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

private def proofSearch (keys : KeyTable) : Nat → List NNF → List NNF → Option Refutation
  | 0, _, _ => none
  | fuel + 1, todo, facts =>
    match linearConflict keys facts with
    | some proof => some proof
    | none => match todo with
      | [] => none
      | .falsity :: _ => some (.consume (.closeAtom 0 0))
      | .truth :: rest => (proofSearch keys fuel rest facts).map Refutation.consume
      | .and a b :: rest => (proofSearch keys fuel (a :: b :: rest) facts).map Refutation.consume
      | .or a b :: rest => do
        return .cases (← proofSearch keys fuel (a :: rest) facts) (← proofSearch keys fuel (b :: rest) facts)
      | atom :: rest => (proofSearch keys fuel rest (facts ++ [atom])).map Refutation.consume

private def queryCertificate (query : CheckSubtyping.LogicQuery) : Option Certificate := do
  let premise := Pred.ofConjuncts (query.premises.flatMap Pred.conjuncts)
  let keys := premise.linearKeys ++ query.goal.linearKeys
  let nnf ← normalize keys (.and premise (.not query.goal)) false
  let proof ← proofSearch keys (nnfWeight nnf + 1) [nnf] []
  let certificate := Certificate.refute proof
  if certificate.check [] .empty [] query.premises query.goal then some certificate else none

private def bodyQueries (q : Check.Input) (rows : List Bool) (C : TypeCtx)
    (Γ : Ctx) (path : List Nat) : Tel → Block → List CheckSubtyping.LogicCertificate
  | .param _ a rest, body => bodyQueries q rows C (Γ.extend a) path rest body
  | .done a e, body =>
    match CheckInfer.inferBlockExpected q {} rows [] C Γ [] (some a) .tail path body a e with
    | .error _ => []
    | .ok s => CheckDiagnostics.guideQueries s.guide

private def queriesOf (defs : List (String × Def)) : List CheckSubtyping.LogicQuery :=
  let q := input defs
  (defs.zipIdx.flatMap fun ((_, d), i) =>
    bodyQueries q (CheckAdmissible.telQ d.neffs d.toFunDecl.tel) d.tparams [] [0, i, 1] d.toFunDecl.tel d.body).filterMap
      (·.query)

private def certifiedInput (defs : List (String × Def)) : Check.Input :=
  let q := input defs
  let queries := queriesOf defs
  { q with logicCertificates := fun path _ =>
      let here := queries.filter (·.path == path)
      here.findSome? fun query => do
        let c ← queryCertificate query
        if here.all (fun other => c.check [] .empty [] other.premises other.goal) then
          some { certificate := c, actions := [] }
        else none }

private def entry (main : Def) : Except CheckAccept.EntryError Unit :=
  CheckAccept.checkProgramAccepted (certifiedInput (program main)) accept (source (program main))

/-- 証明書を渡さない入力での実入口（証明書が要るかの対照）。 -/
private def entryPlain (main : Def) : Except CheckAccept.EntryError Unit :=
  CheckAccept.checkProgramAccepted (input (program main)) accept (source (program main))

private def accepted (main : Def) : Bool := (entry main).toBool

/-- 実入口が型付けの誤りで断り、その種類が `rejected`（打ち切りの `unknown` ではない）である。 -/
private def rejected (main : Def) : Bool :=
  match entry main with
  | .error (.typing e) => e.kind == .rejected
  | _ => false

/-- noncomputable な実入口を cbv で評価して #guard へ渡す（`CheckedRangeEntryExamples` と同じ形）。 -/
elab "nonempty_pipe% " label:str "(" e:term ")" : term => do
  let e ← Lean.Elab.Term.elabTermEnsuringType e (Lean.mkConst ``Bool)
  Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
  let e ← Lean.instantiateMVars e
  match ← Lean.Meta.Tactic.Cbv.cbvEntry e with
  | .rfl .. =>
    Lean.logInfo m!"{label.getString}: {e}"
    return e
  | .step value .. =>
    Lean.logInfo m!"{label.getString}: {value}"
    return value

elab "#nonempty_pipe_result " label:str "(" e:term ")" : command => do
  Lean.Elab.Command.liftTermElabM do
    let e ← Lean.Elab.Term.elabTerm e none
    Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
    let e ← Lean.instantiateMVars e
    match ← Lean.Meta.Tactic.Cbv.cbvEntry e with
    | .rfl .. => Lean.logInfo m!"{label.getString}: {e}"
    | .step value .. => Lean.logInfo m!"{label.getString}: {value}"

-- (1) try だけ。Result[NonEmptyList[Integer], String] の成功型がそのまま x の型になる（E_TryResult）。
#guard nonempty_pipe% "(1) try だけの受理" (accepted tryOnlyDef)
-- (2) 直接の呼び出し。T を篩付きの List にした具体化は、成功型の篩を保って受理する（処理系の選ぶ T）。
#guard nonempty_pipe% "(2) 直接の呼び出し T=NonEmptyList の受理" (accepted (directDef ne))
-- (2 対照) T を基の List にした具体化は、x が空でありうるので needs で断る。
#guard nonempty_pipe% "(2 対照) 直接の呼び出し T=List の拒否" (rejected (directDef ints))
-- (3) 穴の部分適用へのパイプ。展開後のラムダの引数の型 Result[T, String] は T=NonEmptyList でも左辺と一致し、
-- 受理する（E_PartialCallDirect・E_PipeApply）。
#guard nonempty_pipe% "(3) 穴とパイプ T=NonEmptyList の受理" (accepted (pipeBoundDef ne))
-- (3 対照) T を基の List にした具体化（処理系が既定で選ぶ T）は、needs で断る。
#guard nonempty_pipe% "(3 対照) 穴とパイプ T=List の拒否" (rejected (pipeBoundDef ints))
-- (4) 元の一行の形 `try e |> mapError(r: _, ...) or return`。(3) と同じ判断になる。
#guard nonempty_pipe% "(4) 一行の形 T=NonEmptyList の受理" (accepted (pipeTryDef ne))
#guard nonempty_pipe% "(4 対照) 一行の形 T=List の拒否" (rejected (pipeTryDef ints))

-- (書き換え) 穴の無い右辺へのパイプは E_PipeCallDirect で検査し、T=NonEmptyList の具体化を受理する（対照は拒否）。
#guard nonempty_pipe% "(書き換え) 位置 0 のパイプ T=NonEmptyList の受理" (accepted (pipePositionDef ne))
#guard nonempty_pipe% "(書き換え 対照) 位置 0 のパイプ T=List の拒否" (rejected (pipePositionDef ints))

#nonempty_pipe_result "(2 対照) 実入口の結果" (entry (directDef ints))
#nonempty_pipe_result "(3 対照) 実入口の結果" (entry (pipeBoundDef ints))
#nonempty_pipe_result "(4 対照) 実入口の結果" (entry (pipeTryDef ints))
-- 線形の義務は前提の原子を閉じるだけであり、証明書を渡さない入力でも検査器の既定の候補で受理する。
#guard nonempty_pipe% "(3) 証明書なしの受理" ((entryPlain (pipeBoundDef ne)).toBool)
#guard nonempty_pipe% "(4) 証明書なしの受理" ((entryPlain (pipeTryDef ne)).toBool)

#print axioms certifiedInput
#print axioms accepted
#print axioms rejected

end
end Benitoite.Release.Refinement.Surface.NonEmptyPipeEntryExamples
