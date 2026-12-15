import Benitoite.Release.Refinement.SurfaceStandardSupport

/-! # 精密な結果の値を Fail.raise へ渡す形の実入口の例

`String.characterCount` の結果は `Integer{r | r = String.characterCount(s)}` に精密である
（`StandardBytesPreciseResponse.signature .stringCharacters`）。その値を、宣言が `Fail[Integer]` の関数の中で
`Fail.raise` へ渡す形を `checkProgramAccepted` へ渡し、受理と拒否を確かめる。

表層の構文の `Expr.raise result error` は失敗の型 `error` を明示する。`Fail.raise` の値の型は
`function(error: error) -> result`、潜在効果は `Fail[error]` である（`CheckInfer` の `.raise` の場合）。
引数は `error` へ部分型で渡るので、`error` を `Integer` とした呼出しには精密な値を渡せる。一方、効果の Fail の
型どうしは `CheckCompare.failSub` が正規化した型の等しさ（`normTyEq`）で比べ、篩を外さない。`error` を精密な型と
した呼出しは、効果の `Fail[Integer{…}]` が宣言の `Fail[Integer]` に含まれず拒否になる。

後半では、篩付きの record の型の値を `Fail.raise` へ渡し、失敗の型を篩付きと篩なしに明示した形を確かめる
（handle で受けて節の `error` を返す形と、宣言の効果の下で外へ出す形）。

拒否の例は型検査の `rejected` に限り、予算不足の `unknown` を成功と数えない。 -/
namespace Benitoite.Release.Refinement.Surface.FailurePreciseEntryExamples
open CheckTables InternalContracts
noncomputable section
set_option maxHeartbeats 4000000

private def intTy : Ty := .base .integer
private def strTy : Ty := .base .string

/-- `Fail[t]` だけの効果。 -/
private def failOf (t : Ty) : Eff := .mk (fun _ => false) [t]

/-- 型引数の無い組込みの一引数の呼出し。 -/
private def prim (name arg : String) (e : Expr) : Expr :=
  .call (.primName name [] [] []) [some arg] [0] (.cons e .nil)

/-- `Failure.raise(e)`。結果の型を `T`、失敗の型を `E` とする。 -/
private def raiseAt (T E : Ty) (e : Expr) : Expr := .call (.raise T E) [none] [0] (.cons e .nil)

/-- 節の中の `String.characterCount(error)`。節の局所は 0 が予約した継続、1 が `error` である
（`failureContext`）。 -/
private def countError : Expr := prim "String.characterCount" "s" (.local 1)

/-- 節の中の `String.characterCount(error)` の精密な型 `Integer{r | r = String.characterCount(error)}`。
篩の中の番号は 0 が篩の値、2 が `error`（節の局所の 1）である。 -/
private def preciseErrorTy : Ty :=
  .refined intTy (.eq (.var 0) (.measure .stringCharacters (.var 2)))

/-- `Integer{r | r = 3}`。 -/
private def threeTy : Ty := .refined intTy (.eq (.var 0) (.integer 3))

private def three : Expr := .literal (.integer ⟨3, by decide⟩)

/-- 引数も局所の束縛も無い、一つの関数だけの材料。 -/
private def single (eff : Eff) (body : Block) : CheckTables.Materials := {defs := [
  ("translated",{
    tparams := [],neffs := 0,names := [],params := [],ret := intTy,eff := eff,body := body})]}

/-- `function translated() -> Integer uses Failure.Fail[Integer]`、本体は
`return handle Failure.raise("inner") with case Failure.raise(error) -> <clause> end handle`。 -/
private def handled (clause : Block) : CheckTables.Materials :=
  single (failOf intTy) (.last (.returnE intTy (.handleFail strTy intTy
    (.last (raiseAt intTy strTy (.literal (.string "inner")))) clause)))

/-- (a) 節で `Failure.raise(String.characterCount(error))`。失敗の型を宣言と同じ `Integer` とする。 -/
private def raiseIntegerMaterial : CheckTables.Materials :=
  handled (.last (raiseAt intTy intTy countError))

/-- (b) 同じ節で、失敗の型を精密な結果の型 `Integer{r | r = String.characterCount(error)}` とする。 -/
private def raisePreciseMaterial : CheckTables.Materials :=
  handled (.last (raiseAt intTy preciseErrorTy countError))

/-- (c) 対照: 節で `String.characterCount(error)` を返すだけ（raise しない）。 -/
private def returnPreciseMaterial : CheckTables.Materials :=
  handled (.last countError)

/-- (d) 対照: 節で `bind count: Integer <- String.characterCount(error)` と注釈で篩を忘れてから
`Failure.raise(count)` へ渡す。束縛の後の局所は 0 が `count` である。 -/
private def boundRaiseMaterial : CheckTables.Materials :=
  handled (.bind .bind intTy countError (.last (raiseAt intTy intTy (.local 0))))

/-- (e)・(f)・(g) 局所を参照しない篩で比べ方だけを確かめる。宣言の Fail の型を `declared`、`Failure.raise(3)` の
失敗の型を `raised` とする。`function translated() -> Integer uses Failure.Fail[<declared>]`、
本体は `return Failure.raise(3)`。 -/
private def closedMaterial (declared raised : Ty) : CheckTables.Materials :=
  single (failOf declared) (.last (.returnE intTy (raiseAt intTy raised three)))

private def input (m : CheckTables.Materials) : Check.Input := m.input {
  D := m.declarations,builtinSource := .standard m.program.declarations.core,
  opPrim := fun _ _ => none,formation := {atoms := [],ctors := fun _ => []},proofSteps := 1000,
  satDec := fun _ _ p => !p.equality && !p.key,
  admitsDec := fun b _ ts => decide (b = "String.characterCount" ∧ ts.length = 0) }

private def required : CheckAccept.AcceptInput := {
  ok := "Ok",rules := fun _ => none,limits := ⟨⟨100,100⟩,⟨100,100⟩⟩,
  methodKey := fun i m => i ++ "." ++ m }

/-! ## 論理の証明書

`BytesLengthEntryExamples.lean` と同じ探索である（非公開なので写した）。検査器が求めた問い合わせごとに反駁を探し、
検査器の `certificate.check` を通るものだけを渡す。証明書の検査は検査器が行うので、渡しても受理を広げない。 -/

private def linearConflict (keys : KeyTable) (facts : List NNF) : Option Refutation :=
  let indices := facts.zipIdx.map Prod.snd
  let combined (terms : List (Nat × Int)) : Option Refutation := do
    let sum ← linearCombination keys.length facts terms
    if sum.coefficients == List.replicate keys.length 0 && decide (sum.bound < 0) then
      some (.derive (.combine terms sum) (.closeLinear facts.length))
    else none
  indices.findSome? fun i => indices.findSome? fun j =>
    if CertificateKernel.closeAtom facts i j then some (.closeAtom i j)
    else if CertificateKernel.closeLinear facts i then some (.closeLinear i)
    else (combined [(i, 1), (j, 1)]).orElse fun _ =>
      indices.findSome? fun k => combined [(i, 1), (j, 1), (k, 1)]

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

private def queryProof (query : CheckSubtyping.LogicQuery) : Option CheckSubtyping.ExchangeCertificate := do
  let premise := Pred.ofConjuncts (query.premises.flatMap Pred.conjuncts)
  let keys := premise.linearKeys ++ query.goal.linearKeys
  let nnf ← normalize keys (.and premise (.not query.goal)) false
  let proof ← proofSearch keys (nnfWeight nnf + 1) [nnf] []
  let certificate := Certificate.refute proof
  if certificate.check [] .empty [] query.premises query.goal then
    some { certificate := certificate, actions := [] }
  else none

private def bodyQueries (q : Check.Input) (rows : List Bool) (C : TypeCtx)
    (Γ : Ctx) (path : List Nat) : Tel → Block → List CheckSubtyping.LogicCertificate
  | .param _ a rest, body => bodyQueries q rows C (Γ.extend a) path rest body
  | .done a e, body =>
    match CheckInfer.inferBlockExpected q {} rows [] C Γ [] (some a) .tail path body a e with
    | .error _ => []
    | .ok s => CheckDiagnostics.guideQueries s.guide

private def certified (m : CheckTables.Materials) : Check.Input :=
  let q := input m
  let queries := m.defs.zipIdx.flatMap fun ((_, d), i) =>
    bodyQueries q (CheckAdmissible.telQ d.neffs d.toFunDecl.tel) d.tparams [] [0, i, 1] d.toFunDecl.tel d.body
  { q with logicCertificates := fun path _ => queries.findSome? fun certificate => do
      let query ← certificate.query
      if query.path == path then queryProof query else none }

private def entry (m : CheckTables.Materials) : Except CheckAccept.EntryError Unit :=
  CheckAccept.checkProgramAccepted (certified m) required m.program

/-- 受理されるか。 -/
private def accepts (m : CheckTables.Materials) : Bool := (entry m).toBool

/-- 型検査の `rejected` で拒否されるか（予算不足の `unknown` は数えない）。 -/
private def rejects (m : CheckTables.Materials) : Bool :=
  match entry m with
  | .error (.typing error) => error.kind == .rejected
  | _ => false

/-- 型付けの誤りの理由の文（受理なら空、被覆の段なら "cover"）。 -/
private def reason (m : CheckTables.Materials) : String :=
  match entry m with
  | .error (.typing e) => e.reason
  | .error (.cover _ _) => "cover"
  | .ok _ => ""

/-- 型付けの誤りの経路（受理なら空）。 -/
private def errorPath (m : CheckTables.Materials) : List Nat :=
  match entry m with
  | .error (.typing e) => e.path
  | _ => []

/-- 本体（`return` の中の式）の推論した効果の Fail の型の列。宣言との比較の前の値であり、推論が失敗すれば `none`。
本体の文脈は空、宣言の効果を許す効果として渡す。 -/
private def bodyFails (m : CheckTables.Materials) : Option (List Ty) :=
  let q := input m
  match m.defs with
  | [(_, d)] => match d.body with
    | .last (.returnE _ e) =>
      match CheckInfer.inferExpr q {} (CheckAdmissible.telQ d.neffs d.toFunDecl.tel) [] d.tparams [] [] none .other
          [0, 0, 1, 0, 0] e with
      | .ok s => some s.effect.fails
      | .error _ => none
    | _ => none
  | _ => none

/-- 推論した Fail の型の列が、`want` と正規化した型の等しさ（`normTyEq`）で一つずつ一致する。 -/
private def failsAre (got : Option (List Ty)) (want : List Ty) : Bool :=
  match got with
  | some fs => fs.length == want.length && (fs.zip want).all fun (a, b) => CheckCompare.normTyEq [] a b
  | none => false

/-- 効果の Fail の型の列が、宣言の Fail の型の列に `failSub` で含まれるか（検査器の比べ方）。 -/
private def failsIncluded (fails declared : List Ty) : Bool :=
  CheckCompare.failSub [] (.mk (fun _ => false) fails) (.mk (fun _ => false) declared)

/-! ## 実表の参照と、判定の名前でないことの補題

`cbv` が `StandardModel.builtins` を開かず、`String.characterCount` の署名だけを書き換えで読むようにする
（`BytesLengthEntryExamples.lean` と同じ）。 -/

private theorem characterCount_lookup (P : Refinement.Program) :
    (StandardModel.builtins P).sig "String.characterCount" =
      some (StandardBytesPreciseResponse.signature .stringCharacters) := rfl
private theorem characterCount_not_predicate :
    PredicateCalls.apiOfName "String.characterCount" = none := by
  first | rfl | decide

attribute [local cbv_opaque] StandardModel.builtins
attribute [local cbv_eval] characterCount_lookup characterCount_not_predicate

/-- 非計算的な標準表の実入口を簡約してから #guard で評価する。 -/
elab "failure_entry% " "(" e:term ")" : term => do
  let e ← Lean.Elab.Term.elabTermEnsuringType e (Lean.mkConst ``Bool)
  Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
  let e ← Lean.instantiateMVars e
  match ← Lean.Meta.Tactic.Cbv.cbvEntry e with
  | .rfl .. => return e
  | .step value .. => return value


/-! ## 交換試験の `translated` と対照

`set_option cbv.maxSteps` を付けた件は、実入口の式を簡約する `cbv` の段数が既定の上限（100,000）を超えるので、
上限だけを上げる。検査器の予算（`proofSteps`）と判定は変えない。 -/

-- (a) 失敗の型を Integer とすれば、精密な値を引数の部分型で渡して受理する。
#guard failure_entry% (accepts raiseIntegerMaterial)
#guard failure_entry% (failsAre (bodyFails raiseIntegerMaterial) [intTy])

-- (b) 失敗の型を精密な結果の型とすれば、効果の Fail の型が宣言の Integer と等しくなく拒否する。
set_option cbv.maxSteps 2000000 in
#guard failure_entry% (rejects raisePreciseMaterial)
set_option cbv.maxSteps 2000000 in
#guard failure_entry% (reason raisePreciseMaterial == "type or certificate check failed")
set_option cbv.maxSteps 2000000 in
#guard failure_entry% (errorPath raisePreciseMaterial == [0, 0, 1])
-- 推論は成功し、handle の効果は Fail の型を一つ持つ。その型は精密な型のまま（節の `error` への参照は、節の二つの
-- 局所を外す番号の付け替えで `.var 1` になる）であり、宣言の Integer に `failSub` で含まれない。
#guard failure_entry% (failsAre (bodyFails raisePreciseMaterial)
  [.refined intTy (.eq (.var 0) (.measure .stringCharacters (.var 1)))])
#guard failure_entry% (match bodyFails raisePreciseMaterial with
  | some fs => !failsIncluded fs [intTy]
  | none => false)

-- (c) 対照: 精密な値を handle の結果として返すだけなら受理する。
#guard failure_entry% (accepts returnPreciseMaterial)

-- (d) 対照: 注釈 Integer の束縛で篩を忘れてから raise すれば受理する。
#guard failure_entry% (accepts boundRaiseMaterial)

/-! ## 局所を参照しない篩での比べ方

`Fail.raise(3)` の失敗の型と宣言の Fail の型の組で、Fail の型の比べ方が篩を外さない等しさであることを確かめる。 -/

-- (e) 失敗の型 Integer{r | r = 3} は宣言の Fail[Integer] に含まれない。
set_option cbv.maxSteps 2000000 in
#guard failure_entry% (rejects (closedMaterial intTy threeTy))
set_option cbv.maxSteps 2000000 in
#guard failure_entry% (reason (closedMaterial intTy threeTy) == "type or certificate check failed")
set_option cbv.maxSteps 2000000 in
#guard failure_entry% (errorPath (closedMaterial intTy threeTy) == [0, 0, 1])
#guard failure_entry% (failsAre (bodyFails (closedMaterial intTy threeTy)) [threeTy])
#guard failure_entry% (!failsIncluded [threeTy] [intTy])

-- (f) 宣言も Fail[Integer{r | r = 3}] なら受理する（等しい型どうし）。
set_option cbv.maxSteps 2000000 in
#guard failure_entry% (accepts (closedMaterial threeTy threeTy))

-- (g) 失敗の型 Integer は宣言の Fail[Integer{r | r = 3}] にも含まれない（逆向きの部分型も使わない）。
#guard failure_entry% (rejects (closedMaterial threeTy intTy))
set_option cbv.maxSteps 2000000 in
#guard failure_entry% (reason (closedMaterial threeTy intTy) == "type or certificate check failed")
set_option cbv.maxSteps 2000000 in
#guard failure_entry% (errorPath (closedMaterial threeTy intTy) == [0, 0, 1])
#guard failure_entry% (!failsIncluded [intTy] [threeTy])

-- 基準: 失敗の型も宣言も Integer なら受理する。
#guard failure_entry% (accepts (closedMaterial intTy intTy))

/-! ## 篩付きの失敗の型で raise して handle で受ける形

`record Pos n: Integer end record` の値 `p: Pos{z | 0 < Pos.n(z)}` を `Failure.raise(error: p)` へ渡し、失敗の型を
篩付きの `Pos{z | 0 < Pos.n(z)}` と篩なしの `Pos` の二通りに明示する。handle の節は受けた `error` を返し、関数の結果は
`Pos{z | 0 < Pos.n(z)}` である。handle の失敗の型は raise の失敗の型と同じにする。

交換の入力の字面どおり `bind p: Pos{z | 0 < Pos.n(z)} <- Pos(n: 1)` と書いた形では、record の構築が値の項として
届くため、束縛の注釈の義務 `0 < Pos.n(z)` は値の項の代入で示せる。失敗の型が結果の型と一致する形は受理し、
一致しない形は拒否する。その確かめは後半の字面の形の節に置く。失敗の型の判断は、束縛の形とは別に、`p` を関数の
引数 `p: Pos{z | 0 < Pos.n(z)}` とした形でも確かめる。 -/

private def posTy : Ty := .data "Pos" []
private def posN : FieldRef := ⟨"Pos", "Pos", 0, .integer⟩
/-- `Pos{z | 0 < Pos.n(z)}`。 -/
private def positiveTy : Ty := .refined posTy (.lt (.integer 0) (.field posN (.var 0)))
private def one : Expr := .literal (.integer ⟨1, by decide⟩)
/-- `Pos(n: 1)`。 -/
private def posOne : Expr := .record "Pos" [] [0] (.cons one .nil)

/-- `Failure.raise(error: e)`。結果の型を `T`、失敗の型を `E` とする。 -/
private def raiseNamed (T E : Ty) (e : Expr) : Expr := .call (.raise T E) [some "error"] [0] (.cons e .nil)

/-- `record Pos n: Integer end record` と、関数 `use` の一つだけの材料。 -/
private def posMaterial (names : List String) (params : List Ty) (eff : Eff) (body : Block) :
    CheckTables.Materials := {
  defs := [("use", {
    tparams := [], neffs := 0, names := names, params := params, ret := positiveTy, eff := eff, body := body})]
  cons := [("Pos", ⟨"Pos", 0, [intTy]⟩)]
  conFields := [("Pos", ["n"])]
  accessors := [("Pos.n", ("Pos", 0))] }

/-- 交換の入力の字面の形。`bind p: Pos{z | 0 < Pos.n(z)} <- Pos(n: 1)` の後に `return <body>`（`p` は局所の 0）。 -/
private def literalUse (eff : Eff) (body : Expr) : CheckTables.Materials :=
  posMaterial [] [] eff (.bind .bind positiveTy posOne (.last (.returnE positiveTy body)))

/-- `p` を引数とした形。`function use(p: Pos{z | 0 < Pos.n(z)}) -> Pos{z | 0 < Pos.n(z)}`、本体は `return <body>`。 -/
private def paramUse (eff : Eff) (body : Expr) : CheckTables.Materials :=
  posMaterial ["p"] [positiveTy] eff (.last (.returnE positiveTy body))

/-- `handle Failure.raise(error: p) with case Failure.raise(error) -> error end handle`。失敗の型を `E` とする。
節の局所は 0 が予約した継続、1 が `error` である。 -/
private def handledRaise (E : Ty) : Expr :=
  .handleFail E positiveTy (.last (raiseNamed positiveTy E (.local 0))) (.last (.local 1))

/-- (a)・(b) 宣言の効果は無く、handle で受ける。 -/
private def handledParam (E : Ty) : CheckTables.Materials := paramUse Eff.empty (handledRaise E)
private def handledLiteral (E : Ty) : CheckTables.Materials := literalUse Eff.empty (handledRaise E)

/-- (c) 宣言の効果 `uses Failure.Fail[Pos]` を持ち、`return Failure.raise(error: p)` で外へ出す。 -/
private def escapingParam (E : Ty) : CheckTables.Materials := paramUse (failOf posTy) (raiseNamed positiveTy E (.local 0))
private def escapingLiteral (E : Ty) : CheckTables.Materials :=
  literalUse (failOf posTy) (raiseNamed positiveTy E (.local 0))

/-- 証明書の探索を足さない入力での受理（論理の証明書を一つも渡さない）。 -/
private def acceptsUncertified (m : CheckTables.Materials) : Bool :=
  (CheckAccept.checkProgramAccepted (input m) required m.program).toBool

/-- 本体の推論が求めた論理の問い合わせの、経路と前提の数。 -/
private def queryShapes (m : CheckTables.Materials) : List (Option (List Nat × Nat)) :=
  let q := input m
  m.defs.zipIdx.flatMap fun ((_, d), i) =>
    (bodyQueries q (CheckAdmissible.telQ d.neffs d.toFunDecl.tel) d.tparams [] [0, i, 1] d.toFunDecl.tel d.body).map
      fun c => c.query.map fun x => (x.path, x.premises.length)

/-- 本体の推論が求めた論理の問い合わせごとに、証明書の探索が検査を通る証明書を見つけたか。 -/
private def queriesProved (m : CheckTables.Materials) : List Bool :=
  let q := input m
  m.defs.zipIdx.flatMap fun ((_, d), i) =>
    (bodyQueries q (CheckAdmissible.telQ d.neffs d.toFunDecl.tel) d.tparams [] [0, i, 1] d.toFunDecl.tel d.body).map
      fun c => match c.query with | some x => (queryProof x).isSome | none => false

-- (a) 失敗の型を Pos{z | 0 < Pos.n(z)} とすれば、受けた error が篩を持ち、戻り値の義務が閉じて受理する。
-- 証明書の探索を足さない入力（論理の証明書を渡さない入力）でも受理する。
set_option cbv.maxSteps 2000000 in
#guard failure_entry% (accepts (handledParam positiveTy))
set_option cbv.maxSteps 2000000 in
#guard failure_entry% (acceptsUncertified (handledParam positiveTy))
-- 最後の問い合わせはゴールの連言に値の束縛の関係の反射 `dataEq v0 v0` を含む。
-- この例の探索（`queryProof`）は登録の葉を持たないためその連言を示せず、
-- 証明書なしでも受理する（上の受理の二行）一方で、探索の結果は偽になる。
set_option cbv.maxSteps 2000000 in
#guard failure_entry% (queriesProved (handledParam positiveTy) == [true, true, true, false])

-- (b) 失敗の型を Pos とすれば、受けた error に篩が無く、節の戻り値の義務が閉じないので拒否する。
set_option cbv.maxSteps 2000000 in
#guard failure_entry% (rejects (handledParam posTy))
set_option cbv.maxSteps 2000000 in
#guard failure_entry% (reason (handledParam posTy) == "type or certificate check failed")
set_option cbv.maxSteps 2000000 in
#guard failure_entry% (errorPath (handledParam posTy) == [0, 0, 1])
-- 閉じない問い合わせは節（handle の子の 1）の戻り値の義務で、前提は p の篩の一つだけである（error の事実は無い）。
-- 二つ目は上の `dataEq v0 v0` を含む問い合わせであり、探索が葉を持たないため偽になる。
set_option cbv.maxSteps 2000000 in
#guard failure_entry% (queriesProved (handledParam posTy) == [true, false, false])
set_option cbv.maxSteps 2000000 in
example : (queryShapes (handledParam posTy)).getLast? =
    some (some ([0, 0, 1, 0, 0, 1, 0], 1)) := by
  cbv

-- (c) 宣言の効果 Fail[Pos] の下で外へ出す形。失敗の型を篩付きにすれば Fail の型が等しくなく拒否し、篩なしなら受理する。
set_option cbv.maxSteps 2000000 in
#guard failure_entry% (rejects (escapingParam positiveTy))
set_option cbv.maxSteps 2000000 in
#guard failure_entry% (reason (escapingParam positiveTy) == "type or certificate check failed")
set_option cbv.maxSteps 2000000 in
#guard failure_entry% (errorPath (escapingParam positiveTy) == [0, 0, 1])
#guard failure_entry% (!failsIncluded [positiveTy] [posTy])
set_option cbv.maxSteps 2000000 in
#guard failure_entry% (accepts (escapingParam posTy))
set_option cbv.maxSteps 2000000 in
#guard failure_entry% (acceptsUncertified (escapingParam posTy))
#guard failure_entry% (failsIncluded [posTy] [posTy])


-- 字面の形: `Pos(n: 1)` は値として届くため、束縛 `bind p: Pos{z | 0 < Pos.n(z)} <- Pos(n: 1)` の義務は
-- 前提なしの問い合わせとして残る一方、値の項を代入した示し方で閉じる。型の一致する
-- handledLiteral positiveTy と escapingLiteral posTy は受理し、型の不一致のある
-- handledLiteral posTy と escapingLiteral positiveTy は拒否する。
set_option cbv.maxSteps 2000000 in
#guard failure_entry% (accepts (handledLiteral positiveTy))
set_option cbv.maxSteps 2000000 in
#guard failure_entry% (rejects (handledLiteral posTy))
set_option cbv.maxSteps 2000000 in
#guard failure_entry% (rejects (escapingLiteral positiveTy))
set_option cbv.maxSteps 2000000 in
#guard failure_entry% (accepts (escapingLiteral posTy))
set_option cbv.maxSteps 2000000 in
#guard failure_entry% ((queryShapes (escapingLiteral posTy)).head? == some (some ([0, 0, 1, 0], 0)))
set_option cbv.maxSteps 2000000 in
#guard failure_entry% ((queriesProved (escapingLiteral posTy)).head? == some false)

#print axioms characterCount_lookup
#print axioms characterCount_not_predicate
#print axioms certified
#print axioms entry

end
end Benitoite.Release.Refinement.Surface.FailurePreciseEntryExamples
