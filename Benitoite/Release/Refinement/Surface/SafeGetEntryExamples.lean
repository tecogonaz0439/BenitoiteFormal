import Benitoite.Release.Refinement.Surface.CheckAccept
import Benitoite.Release.Refinement.PublicNames
import Benitoite.Release.Refinement.SurfaceStandardSupport

/-! # List.at と Range.getFrom を使う実入口の局所確認

公開名 `List.at`・`Range.getFrom` は、公開名の表（`PublicNames.safeEntries`）の合成側の名前
`Internal.safeGet`・`Internal.sameLengthGet` の行（`StandardSafe.getRow`・`sameRow`）へ写る。
ここでは、添字を確かめた後の呼び出しを実入口 `CheckAccept.checkProgramAccepted` が受理し、
確かめない呼び出し・負の添字・篩の無い関数型の位置への受け渡し・長さの違う List を断ることを示す。
断る行は、推論が成功した後の義務の証明の失敗（`Check.proofFailure` の `rejected`）であることまで確かめる
（設計書 07-04「Correspondence with 01-12」）。

各入力は、検査する証明書を渡さない入力と、核（`Certificate.check`）が再検査した証明書だけを渡す入力の
二通りで判断する。宣言表・証明書の探索は `MapSetHigherEntryExamples` と同じである。
-/
namespace Benitoite.Release.Refinement.Surface.SafeGetEntryExamples
open CheckTables InternalContracts
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option cbv.maxSteps 8000000

private theorem le_lookup (P : Refinement.Program) :
    (StandardModel.builtins P).sig "%Integer.lessOrEqual.refined" =
      some StandardModel.Primitive.p406.signature := rfl
private theorem lt_lookup (P : Refinement.Program) :
    (StandardModel.builtins P).sig "%Integer.less.refined" =
      some StandardModel.Primitive.p405.signature := rfl
attribute [local cbv_opaque] StandardModel.builtins
attribute [local cbv_eval] le_lookup lt_lookup StandardModel.length_signature

private def int : Ty := .base .integer
private def ints : Ty := .list int

/-- 安全な入口は公開名の表の合成側、衝突18名は精密側の本体（`publicTarget`）、他は同名の行を引く。 -/
private def standardKey (name : String) : String :=
  match PublicNames.safeEntries.find? (fun e => e.publicName == name) with
  | some { composed := some key, .. } => key
  | _ => FunctionNames.publicTarget name

private def standardDecl (name : String) : Option FunDecl := do
  let d ← (StandardModel.program []).defs (standardKey name)
  pure {
    tparams := d.tparams
    neffs := d.neffs
    names := d.names
    params := d.params
    ret := d.ret
    eff := d.eff
    rangeParams := d.rkinds }

/-! ## 宣言表の行 -/

/-- 宣言表の行が、契約の依存列（`StandardSafeContracts`）と同じ依存列・引数名を持つ。 -/
private def declMatches (name : String) (tel : Tel) : Bool :=
  match standardDecl name with
  | some d => CheckCompare.rawTelEq StandardSupport.atoms d.tel tel
  | none => false

/-! ## 入力の定義

局所の番号は最後の引数が 0 である。match の腕では、パターンの変数の後に照合対象の局所が一つ入る
（`Desugar` の `matchE` は照合対象を `letIn` で束縛する）。 -/

private def args (es : List Expr) : Exprs := es.foldr Exprs.cons .nil

private def call (name : String) (types : List Ty) (effs : List Eff) (labels : List String)
    (es : List Expr) : Expr :=
  .call (.funName name types effs) (labels.map some) (List.range es.length) (args es)

private def definition (names : List String) (params : List Ty) (ret : Ty) (body : Block) : Def :=
  { tparams := [], neffs := 0, names := names, params := params, ret := ret, eff := .empty, body := body }

private def zero : Expr := .literal (.integer ⟨0, by decide⟩)
private def minusOne : Expr := .negInt ⟨1, by decide⟩

/-- `List.length(xs: e)`（組み込みの関数。交換の入力と同じく `primName`）。 -/
private def lengthCall (e : Expr) : Expr :=
  .call (.primName "List.length" [int] [] []) [some "xs"] [0] (args [e])

private def atCall (xs i : Expr) : Expr := call "List.at" [int] [] ["xs", "i"] [xs, i]

/-- `0 <= i`・`i < n`。 -/
private def nonnegative (i : Expr) : Expr := .binary .le int zero i
private def below (i n : Expr) : Expr := .binary .lt int i n

/-! ### List.at

すべて `function probe(xs: List[Integer], i: Integer) -> Integer`。局所は i が 0、xs が 1。 -/

private def atDef (body : Block) : Def := definition ["xs", "i"] [ints, int] int body

/-- (a) `return if 0 <= i and i < List.length(xs) then List.at(xs: xs, i: i) else 0 end if`。 -/
private def atAndDef : Def := atDef (.last (.ite
  (.and (nonnegative (.local 0)) (below (.local 0) (lengthCall (.local 1))))
  (.last (atCall (.local 1) (.local 0))) (.last zero)))

/-- (a 入れ子) `return if 0 <= i then if i < List.length(xs) then List.at(xs: xs, i: i) else 0 end if else 0 end if`。 -/
private def atNestedDef : Def := atDef (.last (.ite (nonnegative (.local 0))
  (.last (.ite (below (.local 0) (lengthCall (.local 1)))
    (.last (atCall (.local 1) (.local 0))) (.last zero)))
  (.last zero)))

/-- 注釈の無い `bind n <- List.length(xs: xs)` が書き出す型。`.var 0` は n、`.var 2` は xs。 -/
private def lengthBoundType : Ty := .refined int (.eq (.var 0) (InternalContracts.length (.var 2)))

/-- (a 入れ子・長さの局所) `bind n <- List.length(xs: xs)` の後に
`return if 0 <= i then if i < n then List.at(xs: xs, i: i) else 0 end if else 0 end if`。
束縛の後の局所は n が 0、i が 1、xs が 2。 -/
private def atNestedBoundDef : Def := atDef (.bind .bind lengthBoundType (lengthCall (.local 1))
  (.last (.ite (nonnegative (.local 1))
    (.last (.ite (below (.local 1) (.local 0))
      (.last (atCall (.local 2) (.local 1))) (.last zero)))
    (.last zero))))

/-- (a 連言・長さの局所) `bind n <- List.length(xs: xs)` の後に
`return if 0 <= i and i < n then List.at(xs: xs, i: i) else 0 end if`。 -/
private def atAndBoundDef : Def := atDef (.bind .bind lengthBoundType (lengthCall (.local 1))
  (.last (.ite (.and (nonnegative (.local 1)) (below (.local 1) (.local 0)))
    (.last (atCall (.local 2) (.local 1))) (.last zero))))

/-- (b) `return List.at(xs: xs, i: i)`。 -/
private def atUncheckedDef : Def := atDef (.last (atCall (.local 1) (.local 0)))

/-- (b 下限だけ) `return if 0 <= i then List.at(xs: xs, i: i) else 0 end if`。 -/
private def atLowerOnlyDef : Def := atDef (.last (.ite (nonnegative (.local 0))
  (.last (atCall (.local 1) (.local 0))) (.last zero)))

/-- (c) `return List.at(xs: xs, i: -1)`。直接の負号のリテラル -1 は交換の復号で `negInt` の大きさ 1 になる
（`Exchange.Convert` の literal の負の整数）。 -/
private def atNegativeDef : Def := atDef (.last (atCall (.local 1) minusOne))

/-- (c 確かめた後) (a 入れ子・長さの局所) と同じ確かめの後に `List.at(xs: xs, i: -1)` を渡す。
上下限を確かめても、確かめた i と違う -1 を渡す形は断る。 -/
private def atNegativeCheckedDef : Def := atDef (.bind .bind lengthBoundType (lengthCall (.local 1))
  (.last (.ite (nonnegative (.local 1))
    (.last (.ite (below (.local 1) (.local 0))
      (.last (atCall (.local 2) minusOne)) (.last zero)))
    (.last zero))))

/-- (a 文) 長さの確かめを、長さの局所と入れ子に書いた文の形。
`function use(xs: List[Integer], i: Integer) -> Unit`、`bind n <- List.length(xs: xs)`、
`if 0 <= i then if i < n then bind x <- List.at(xs: xs, i: i) () end if end if`、`()`。 -/
private def atStatementDef : Def := definition ["xs", "i"] [ints, int] (.base .unit)
  (.bind .bind lengthBoundType (lengthCall (.local 1))
    (.seq (.ifOnly (nonnegative (.local 1))
        (.last (.ifOnly (below (.local 1) (.local 0))
          (.bind .bind int (atCall (.local 2) (.local 1)) (.last .unit)))))
      (.last .unit)))

/-! ### 逆変の探り

`function take(g: function(xs: List[Integer], i: Integer) -> Integer) -> Unit` に関数の値を渡す。 -/

private def plainFn : Ty := .fn ["xs", "i"] [ints, int] int Eff.empty

private def takeDef : Def := definition ["g"] [plainFn] (.base .unit) (.last .unit)

/-- (d) `function probe() -> Unit`、`return take(g: List.at)`。 -/
private def contraDef : Def :=
  definition [] [] (.base .unit) (.last (call "take" [] [] ["g"] [.funName "List.at" [int] []]))

/-- (d 対照) 篩の無い利用者の関数 `function plain(xs: List[Integer], i: Integer) -> Integer` を渡す。 -/
private def plainDef : Def := atDef (.last zero)
private def contraPlainDef : Def :=
  definition [] [] (.base .unit) (.last (call "take" [] [] ["g"] [.funName "plain" [] []]))

/-! ### Range.getFrom

`Range.checkIndex(index: i, values: xs)` の成功の腕で `Range.getFrom(checked: c, ys: …)` を返す。 -/

private def resultMatch (scrutinee : Expr) (success : Block) : Expr :=
  .matchE int scrutinee
    (.cons [⟨.con none "Result.Ok" [.var], [0]⟩] none success
      (.cons [⟨.con none "Result.Error" [.wild], []⟩] none (.last zero) .nil))

private def checkIndexCall (i xs : Expr) : Expr :=
  call "Range.checkIndex" [int] [] ["index", "values"] [i, xs]
private def getFromCall (c ys : Expr) : Expr :=
  call "Range.getFrom" [int, int] [] ["checked", "ys"] [c, ys]
private def indexValuesCall (c : Expr) : Expr := call "Range.indexValues" [int] [] ["checked"] [c]
private def mapCall (xs f : Expr) : Expr := call "List.map" [int, int] [Eff.empty] ["xs", "f"] [xs, f]

private def intFn : Ty := .fn ["value"] [int] int Eff.empty

/-- 注釈の無い `bind vs <- Range.indexValues(checked: c)` が書き出す型。`.var 1` は c。 -/
private def valuesBoundType : Ty :=
  .refined ints (.eq (InternalContracts.length (.var 0))
    (InternalContracts.length (indexValues StandardSafe.names (.var 1))))
/-- 注釈の無い `bind ys <- List.map(xs: vs, f: f)` が書き出す型。`.var 1` は vs。 -/
private def mappedBoundType : Ty :=
  .refined ints (.eq (InternalContracts.length (.var 0)) (InternalContracts.length (.var 1)))

/-- (e) 同じ長さの別の List。
`function probe(xs: List[Integer], i: Integer, f: function(value: Integer) -> Integer) -> Integer` の
成功の腕で `bind vs <- Range.indexValues(checked: c)`、`bind ys <- List.map(xs: vs, f: f)`、
`return Range.getFrom(checked: c, ys: ys)`。腕の局所は c が 0、照合対象が 1、f が 2。 -/
private def getFromMappedDef : Def :=
  definition ["xs", "i", "f"] [ints, int, intFn] int (.last (resultMatch
    (checkIndexCall (.local 1) (.local 2))
    (.bind .bind valuesBoundType (indexValuesCall (.local 0))
      (.bind .bind mappedBoundType (mapCall (.local 0) (.local 3))
        (.last (getFromCall (.local 2) (.local 0)))))))

/-- (e 直接) 同じ入力を束縛せずに `Range.getFrom(checked: c, ys: List.map(xs: Range.indexValues(checked: c), f: f))`。 -/
private def getFromMappedDirectDef : Def :=
  definition ["xs", "i", "f"] [ints, int, intFn] int (.last (resultMatch
    (checkIndexCall (.local 1) (.local 2))
    (.last (getFromCall (.local 0) (mapCall (indexValuesCall (.local 0)) (.local 2))))))

/-- (f) 違う長さ。`function probe(xs: List[Integer], i: Integer, ys: List[Integer]{v | List.length(v) = 0}) -> Integer`
の成功の腕で `return Range.getFrom(checked: c, ys: ys)`。腕の局所は c が 0、ys が 2。 -/
private def getFromEmptyDef : Def :=
  definition ["xs", "i", "ys"]
    [ints, int, .refined ints (.eq (InternalContracts.length (.var 0)) (.integer 0))] int
    (.last (resultMatch (checkIndexCall (.local 1) (.local 2))
      (.last (getFromCall (.local 0) (.local 2)))))

/-- (f2) checkIndex に渡した元の List。`function probe(xs: List[Integer], i: Integer) -> Integer` の
成功の腕で `return Range.getFrom(checked: c, ys: xs)`。checkIndex の成功値の篩は元の xs との関係を持たない。
腕の局所は c が 0、xs が 3。 -/
private def getFromOriginalDef : Def :=
  definition ["xs", "i"] [ints, int] int
    (.last (resultMatch (checkIndexCall (.local 0) (.local 1))
      (.last (getFromCall (.local 0) (.local 3)))))

/-! ### NonEmptyList.map

公開名は公開名の表の合成側 `%NonEmptyList.map.refined`（b105、`StandardHeadTail.nonemptyPublicTel`）を引く。
`NonEmptyList[Integer]` は展開済みの `nonemptyType int`（`List[Integer]{v | 0 < List.length(v)}`）で書く。 -/

private def nonemptyMapCall (value f : Expr) : Expr :=
  call "NonEmptyList.map" [int, int] [Eff.empty] ["value", "f"] [value, f]

/-- `function probe(ne: NonEmptyList[Integer], f: function(value: Integer) -> Integer)`
`-> List[Integer]{r | List.length(r) = List.length(ne) <+ 1>}`、`return NonEmptyList.map(value: ne, f: f)`。
篩の `.var 0` は r、`.var 2` は ne。 -/
private def nonemptyMapDef (claim : Pred) : Def :=
  definition ["ne", "f"] [nonemptyType int, intFn] (.refined ints claim)
    (.last (nonemptyMapCall (.local 1) (.local 0)))

private def nonemptyMapLengthDef : Def :=
  nonemptyMapDef (.eq (InternalContracts.length (.var 0)) (InternalContracts.length (.var 2)))
private def nonemptyMapLengthBeyondDef : Def :=
  nonemptyMapDef (.eq (InternalContracts.length (.var 0)) (.add (InternalContracts.length (.var 2)) (.integer 1)))

/-! ## 実入口の入力 -/

private def source (defs : List (String × Def)) : Program :=
  { ({} : Materials).program with
    defs := lookup defs
    cons := (StandardModel.program []).cons
    dataConstructors := fun name =>
      (StandardModel.constructors.filter (fun e => e.2.data == name)).map Prod.fst
    dataInfo := (StandardModel.program []).dataInfo }

private def comparison (name : String) : Bool :=
  name == "%Integer.lessOrEqual.refined" || name == "%Integer.less.refined"

private def input (defs : List (String × Def)) : Check.Input where
  D := { (source defs).declarations with
    funs := fun name => ((source defs).declarations.funs name).or (standardDecl name) }
  builtinSource := .standard (StandardModel.program [])
  satDec := fun _ _ parameter => !parameter.equality && !parameter.key
  admitsDec := fun name _ ts => (comparison name && ts.isEmpty) || (name == "List.length" && ts.length == 1)
  opPrim := fun op ty => match op, ty with
    | .binary .le, .base .integer => some ("%Integer.lessOrEqual.refined", [])
    | .binary .lt, .base .integer => some ("%Integer.less.refined", [])
    | _, _ => none
  formation := { atoms := StandardSupport.atoms, ctors := (source defs).dataConstructors }
  proofSteps := 1000
  defs := defs.map Prod.fst

private def accept : CheckAccept.AcceptInput :=
  { ok := "Result.Ok", rules := fun _ => none,
    limits := ⟨⟨100, 100⟩, ⟨100, 100⟩⟩, methodKey := fun i m => i ++ "." ++ m }

/-! 整数の比較の含意には、検査する証明書を渡す。探索は `MapSetHigherEntryExamples` の二つの事実の結合を
三つまで広げたものであり、論理和は枝ごとに分ける。証明書は核の `Certificate.check` を通ったものだけを渡す。 -/

/-- 係数1の結合で矛盾を導く。 -/
private def combineConflict (keys : KeyTable) (facts : List NNF) (ids : List Nat) : Option Refutation := do
  let terms := ids.map (·, 1)
  let sum ← linearCombination keys.length facts terms
  if sum.coefficients == List.replicate keys.length 0 && decide (sum.bound < 0) then
    some (.derive (.combine terms sum) (.closeLinear facts.length))
  else none

/-- `MapSetHigherEntryExamples` の二つの事実の結合に加え、二つで閉じないときは三つの事実の結合を探す。
等号の推移（`a = b ∧ b = c ⇒ a = c`）と、束縛した演算子の引数の等号を通す比較の含意は三つの事実を要する。 -/
private def linearConflict (keys : KeyTable) (facts : List NNF) : Option Refutation :=
  let pairs := facts.zipIdx.findSome? fun (_, i) => facts.zipIdx.findSome? fun (_, j) =>
    if CertificateKernel.closeAtom facts i j then some (.closeAtom i j)
    else if CertificateKernel.closeLinear facts i then some (.closeLinear i)
    else combineConflict keys facts [i, j]
  -- 閉じた述語の否定の原子は、登録済みの補題 closed でその述語を足して閉じる（`true = true` の比較など）。
  let closed := facts.zipIdx.findSome? fun (fact, i) => match fact with
    | .literal p true => if p.closedTrue then some (.builtin ⟨p, .closed, [], []⟩
        (.consume (.closeAtom facts.length i))) else none
    | .literal p false => if (Pred.not p).closedTrue then some (.builtin ⟨.not p, .closed, [], []⟩
        (.consume (.closeAtom i facts.length))) else none
    | _ => none
  match pairs.orElse (fun _ => closed) with
  | some proof => some proof
  | none =>
    let n := facts.length
    (List.range n).findSome? fun i => (List.range n).findSome? fun j =>
      if i < j then (List.range n).findSome? fun k =>
        if j < k then combineConflict keys facts [i, j, k] else none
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

/-- 核の検査を通る証明書だけを返す。 -/
private def queryCertificate (query : CheckSubtyping.LogicQuery) : Option Certificate := do
  let premise := Pred.ofConjuncts (query.premises.flatMap Pred.conjuncts)
  let keys := premise.linearKeys ++ query.goal.linearKeys
  let nnf ← normalize keys (.and premise (.not query.goal)) false
  let proof ← proofSearch keys (nnfWeight nnf + 1) [nnf] []
  let certificate := Certificate.refute proof
  if certificate.check [] .empty [] query.premises query.goal then some certificate else none

private def bodyQueries (q : Check.Input) (certs : CheckInfer.Certificates) (rows : List Bool) (C : TypeCtx)
    (Γ : Ctx) (path : List Nat) : Tel → Block → List CheckSubtyping.LogicCertificate
  | .param _ a rest, body => bodyQueries q certs rows C (Γ.extend a) path rest body
  | .done a e, body =>
    match CheckInfer.inferBlockExpected q certs rows [] C Γ [] (some a) .tail path body a e with
    | .error _ => []
    | .ok s => CheckDiagnostics.guideQueries s.guide

/-- 問い合わせを集めるための仮の証明書。番号 `index` を `use` に入れて、位置と番号を問い合わせから読めるようにする。
この証明書は核の検査を通らないので、集めた案内は受理に使わない。枝の事実（`branchFacts`）は証明書の欄が
空でないと追加されないので、事実の含意の問い合わせもこの仮の証明書で集める。 -/
private def probeLogic : List Nat → Nat → Option CheckSubtyping.ExchangeCertificate :=
  fun _ index => some { certificate := .use index, actions := [] }

/-- 仮の証明書で推論し、各論理の問い合わせを位置・番号とともに集める。 -/
private def probedQueries (defs : List (String × Def)) : List (List Nat × Nat × CheckSubtyping.LogicQuery) :=
  let q := input defs
  (defs.zipIdx.flatMap fun ((_, d), i) =>
    bodyQueries q { logic := probeLogic } (CheckAdmissible.telQ d.neffs d.toFunDecl.tel) d.tparams [] [0, i, 1]
      d.toFunDecl.tel d.body).filterMap fun c => match c.certificate, c.query with
    | .use index, some query => some (query.path, index, query)
    | _, _ => none

/-- 実際に求めた問い合わせ。推論が失敗した本体は問い合わせを持たない。 -/
private def requestedQueries (defs : List (String × Def)) : List CheckSubtyping.LogicQuery :=
  (probedQueries defs).map fun (_, _, query) => query

/-- 同じ位置と番号の全ての問い合わせで核の検査を通る証明書だけを渡し、無ければ none（検査器の既定の候補）にする。 -/
private def certifiedInput (defs : List (String × Def)) : Check.Input :=
  let q := input defs
  let queries := probedQueries defs
  { q with logicCertificates := fun path index =>
      let here := (queries.filter fun (p, k, _) => p == path && k == index).map fun (_, _, query) => query
      here.findSome? fun query => do
        let c ← queryCertificate query
        if here.all (fun other => c.check [] .empty [] other.premises other.goal) then
          some { certificate := c, actions := [] }
        else none }

/-- `certified` が真なら証明書を載せた入力、偽なら証明書を渡さない入力で実入口を呼ぶ。 -/
private def entry (certified : Bool) (defs : List (String × Def)) : Except CheckAccept.EntryError Unit :=
  CheckAccept.checkProgramAccepted (if certified then certifiedInput defs else input defs) accept (source defs)

private def accepted (certified : Bool) (defs : List (String × Def)) : Bool := (entry certified defs).toBool

/-- 推論の成功の後の義務の再検査（`Check.proofFailure`）で断る。 -/
private def obligationRejected (certified : Bool) (defs : List (String × Def)) : Bool :=
  match entry certified defs with
  | .error (.typing e) => e.kind == .rejected && e.reason == "type or certificate check failed"
  | _ => false

/-- 証明書の有無のどちらでも義務の段で断り、推論が求めた問い合わせの中に、核の検査を通る証明書を
持たないものがある。 -/
private def proofRejected (defs : List (String × Def)) : Bool :=
  obligationRejected false defs && obligationRejected true defs &&
  (requestedQueries defs).any (fun query => (queryCertificate query).isNone)

/-- 注釈の無い束縛が書き出す型が、同じ文脈で束縛の式を推論した型（`CheckInfer.inferExpr` の結果の型）と一致する。 -/
private def inferredAs (defs : List (String × Def)) (Γ : Ctx) (e : Expr) (expected : Ty) : Bool :=
  match CheckInfer.inferExpr (input defs) {} [] [] [] Γ [] none .other [] e with
  | .ok s => CheckCompare.rawTyEq StandardSupport.atoms s.type expected
  | .error _ => false

/-- 引数の文脈。後の引数ほど番号が小さい。 -/
private def paramCtx (ps : List Ty) : Ctx := ps.foldl Ctx.extend []

/-- (e) の成功の腕の文脈。照合対象の局所は束縛の式が読まないので型を持たない局所にする。 -/
private def armCtx : Ctx :=
  (Ctx.extendNone (paramCtx [ints, int, intFn])).extend (checkedIndexType StandardSafe.names int)

/-- noncomputable な実入口を cbv で評価して #guard へ渡す（`MapSetHigherEntryExamples` と同じ形）。 -/
elab "safe_get% " label:str "(" e:term ")" : term => do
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

elab "#safe_get_result " label:str "(" e:term ")" : command => do
  Lean.Elab.Command.liftTermElabM do
    let e ← Lean.Elab.Term.elabTerm e none
    Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
    let e ← Lean.instantiateMVars e
    match ← Lean.Meta.Tactic.Cbv.cbvEntry e with
    | .rfl .. => Lean.logInfo m!"{label.getString}: {e}"
    | .step value .. => Lean.logInfo m!"{label.getString}: {value}"

/-! ## 宣言表の行 -/

#guard safe_get% "(表) List.at は safeGet の依存列" (declMatches "List.at" (safeGet (.tvar 0)))
#guard safe_get% "(表) Range.getFrom は sameLengthGet の依存列"
  (declMatches "Range.getFrom" (sameLengthGet StandardSafe.names (.tvar 0) (.tvar 1)))

/-! ## List.at

受理は、長さを局所に束縛し、比較を一つずつ入れ子の `if` で確かめた形だけである。どの行も証明書を渡さない
入力では断る（比較の結果の閉じ方と枝の事実の含意に、`true = true` の閉じた述語と三つの事実の線形の結合を要し、
自動の候補が探さない）。 -/

-- (a) CheckInfer の .and は Boolean を返し、branchFacts へ比較二つの事実を渡さない（property_library の
-- "conjunction condition" の行と同じ理由）。証明書の有無によらず List.at の添字の義務で断る。
#guard safe_get% "(a 連言) 拒否（証明書なし）" (obligationRejected false [("probe", atAndDef)])
#guard safe_get% "(a 連言) 拒否（証明書あり）" (obligationRejected true [("probe", atAndDef)])
#guard safe_get% "(a 連言・局所) 拒否（証明書なし）" (obligationRejected false [("probe", atAndBoundDef)])
-- and の真の枝に両辺の事実が渡るので（設計書 01-12「Surface checking and acceptance with refinements」）、証明書付きで受理に変わった。
#guard safe_get% "(a 連言・局所) 受理（証明書あり）" (accepted true [("probe", atAndBoundDef)])
-- 入れ子でも、比較の右辺が値でない `List.length(xs)` の呼び出しだと、比較の結果の篩が呼び出しの結果を閉じる
-- ときに落ち、内側の枝へ `i < L(xs)` が渡らない（値でない引数の扱い。L.13d と同じ境界）。
#guard safe_get% "(a 入れ子) 拒否（証明書なし）" (obligationRejected false [("probe", atNestedDef)])
#guard safe_get% "(a 入れ子) 拒否（証明書あり）" (obligationRejected true [("probe", atNestedDef)])
-- 長さを局所に束縛し入れ子で確かめると、証明書を載せた入力を受理する。
#guard safe_get% "(a 入れ子・局所) 拒否（証明書なし）" (obligationRejected false [("probe", atNestedBoundDef)])
#guard safe_get% "(a 入れ子・局所) 受理（証明書あり）" (accepted true [("probe", atNestedBoundDef)])
#guard safe_get% "(a 文) 拒否（証明書なし）" (obligationRejected false [("use", atStatementDef)])
#guard safe_get% "(a 文) 受理（証明書あり）" (accepted true [("use", atStatementDef)])
-- 注釈の無い `bind n <- List.length(xs: xs)` が書き出す型は、同じ文脈で推論した型と同じである。
#guard safe_get% "(a 局所) 束縛の型は推論した型"
  (inferredAs [("probe", atNestedBoundDef)] (paramCtx [ints, int]) (lengthCall (.local 1)) lengthBoundType)

-- (b) 確かめない呼び出しと、下限だけを確かめた呼び出し。
#guard safe_get% "(b) 確かめない呼び出しの拒否" (proofRejected [("probe", atUncheckedDef)])
#guard safe_get% "(b 下限だけ) 上限を確かめない呼び出しの拒否" (proofRejected [("probe", atLowerOnlyDef)])
-- (c) 負の添字のリテラル。上下限を確かめた後でも -1 は断る。
#guard safe_get% "(c) 負の添字の拒否" (proofRejected [("probe", atNegativeDef)])
#guard safe_get% "(c 確かめた後) 負の添字の拒否" (proofRejected [("probe", atNegativeCheckedDef)])

-- (d) 逆変の探り。期待の型の引数 i: Integer は、List.at の篩付きの引数 0 <= i < L(xs) の部分型でない。
#guard safe_get% "(d 対照) 篩の無い関数の値の受理（証明書なし）"
  (accepted false [("take", takeDef), ("plain", plainDef), ("probe", contraPlainDef)])
#guard safe_get% "(d) List.at を篩の無い関数型の位置へ渡す形の拒否"
  (proofRejected [("take", takeDef), ("probe", contraDef)])
#safe_get_result "(d) 失敗した問い合わせ" (((requestedQueries [("take", takeDef), ("probe", contraDef)]).filter
  (fun query => (queryCertificate query).isNone)).map (fun query => (query.path, query.premises, query.goal)))

/-! ## Range.getFrom -/

-- (e) indexValues の長さの等号と List.map の長さの等号の推移で、別の List の長さが checked の List の長さに
-- 等しいことを示す。三つの事実の結合を要するので、証明書が無いと断り、載せると受理する。
#guard safe_get% "(e) 拒否（証明書なし）" (obligationRejected false [("probe", getFromMappedDef)])
#guard safe_get% "(e) 受理（証明書あり）" (accepted true [("probe", getFromMappedDef)])
#guard safe_get% "(e) vs の束縛の型は推論した型"
  (inferredAs [("probe", getFromMappedDef)] armCtx (indexValuesCall (.local 0)) valuesBoundType)
#guard safe_get% "(e) ys の束縛の型は推論した型"
  (inferredAs [("probe", getFromMappedDef)] (armCtx.extend valuesBoundType) (mapCall (.local 0) (.local 3))
    mappedBoundType)
-- 束縛せずに入れ子に書く直接の形は、値でない引数の結果を閉じるときに長さの関係が落ちて断る（L.13d の境界）。
#guard safe_get% "(e 直接) 拒否（証明書なし）" (obligationRejected false [("probe", getFromMappedDirectDef)])
#guard safe_get% "(e 直接) 拒否（証明書あり）" (obligationRejected true [("probe", getFromMappedDirectDef)])
-- (f) 長さ0の List。成功した checked の List の長さは正なので、同じ長さではない。
#guard safe_get% "(f) 違う長さの拒否" (proofRejected [("probe", getFromEmptyDef)])
-- (f2) checkIndex に渡した元の List。checkIndex の成功値の篩は元の xs との関係を持たないので断る。
#guard safe_get% "(f2) 元の List の拒否" (proofRejected [("probe", getFromOriginalDef)])

/-! ## 受理した行の問い合わせ

位置・番号・証明書の形（探索が見つけた反証の種類）を並べる。自動の候補（`CheckPropositional.automatic`）でも
閉じる問い合わせを含む。 -/

private def certificateShape : Certificate → String
  | .refute _ => "refute"
  | .use i => s!"use {i}"
  | .leaf _ => "leaf"
  | _ => "other"

private def querySummary (defs : List (String × Def)) : List (List Nat × Nat × Option String) :=
  (probedQueries defs).map fun (path, index, query) => (path, index, (queryCertificate query).map certificateShape)

#safe_get_result "(a 入れ子・局所) 問い合わせ" (querySummary [("probe", atNestedBoundDef)])
#safe_get_result "(e) 問い合わせ" (querySummary [("probe", getFromMappedDef)])

/-! ## NonEmptyList.map -/

#guard safe_get% "(表) NonEmptyList.map は b105 の nonemptyPublicTel"
  (declMatches "NonEmptyList.map" StandardHeadTail.nonemptyPublicTel)
-- 署名の結果の篩 0 < L(r) ∧ L(r) = L(value) の第二の連言が主張と同じ。
#guard safe_get% "(g) 長さの等号の受理（証明書なし）" (accepted false [("probe", nonemptyMapLengthDef)])
#guard safe_get% "(g) 長さの等号の受理（証明書あり）" (accepted true [("probe", nonemptyMapLengthDef)])
#guard safe_get% "(g 対照) 長さ + 1 の主張の拒否" (proofRejected [("probe", nonemptyMapLengthBeyondDef)])
#safe_get_result "(g) 問い合わせ" (querySummary [("probe", nonemptyMapLengthDef)])
#safe_get_result "(g 対照) 失敗した問い合わせ" (((requestedQueries [("probe", nonemptyMapLengthBeyondDef)]).filter
  (fun query => (queryCertificate query).isNone)).map (fun query => (query.path, query.premises, query.goal)))

#print axioms le_lookup
#print axioms lt_lookup
#print axioms certifiedInput
#print axioms accepted
#print axioms obligationRejected
#print axioms proofRejected
#print axioms inferredAs

end
end Benitoite.Release.Refinement.Surface.SafeGetEntryExamples
