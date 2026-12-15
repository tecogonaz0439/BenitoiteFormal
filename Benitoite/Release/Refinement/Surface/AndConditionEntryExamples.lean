import Benitoite.Release.Refinement.Surface.CheckAccept
import Benitoite.Release.Refinement.PublicNames
import Benitoite.Release.Refinement.SurfaceStandardSupport

/-! # and の条件の事実を真の枝へ渡す実入口の局所確認

`if a and b then … else … end if` の真の枝では、左辺 `a` の比較の事実と、`a` が真の文脈で評価した右辺 `b` の
比較の事実を使える。条件の位置の `and` は篩付きの Boolean
`Boolean{v | (not (v = true) or F1) and … and (not (v = true) or Fn)}` の型を持ち（表層の規則 `E_And` の結果の型 b。
Fi は両辺の事実）、条件分岐の規則がその篩から真の枝の事実を導く。版の照会は推論が構造的な証明書で示す（`CheckStructural`）。偽の枝には何も足さない。値でない呼び出しを比較の右辺に置く形の境界は変えない
（設計書 01-12「Surface checking and acceptance with refinements」）。

ここでは、長さを局所に束縛した後の `if 0 <= i and i < n then List.at(xs: xs, i: i) …` と、
処理系の `property_library` の "conjunction condition" の行を実入口 `CheckAccept.checkProgramAccepted` が受理し、
偽の枝で真の事実を使う形・`or` の真の枝で左辺の事実を使う形・篩付きの引数を持つ関数の値を篩の無い関数型の位置へ
渡す形を断ることを示す。各入力は、検査する証明書を渡さない入力と、核（`Certificate.check`）が再検査した証明書だけを
渡す入力の二通りで判断する。宣言表・証明書の探索は `SafeGetEntryExamples` と同じである。
-/
namespace Benitoite.Release.Refinement.Surface.AndConditionEntryExamples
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

/-! ## 入力の定義 -/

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

/-- 注釈の無い `bind n <- List.length(xs: xs)` が書き出す型。`.var 0` は n、`.var 2` は xs。 -/
private def lengthBoundType : Ty := .refined int (.eq (.var 0) (InternalContracts.length (.var 2)))

/-- `function probe(xs: List[Integer], i: Integer) -> Integer` に、`bind n <- List.length(xs: xs)` の後の本体を置く。
束縛の後の局所は n が 0、i が 1、xs が 2。 -/
private def atDef (body : Block) : Def := definition ["xs", "i"] [ints, int] int body
private def boundDef (rest : Block) : Def := atDef (.bind .bind lengthBoundType (lengthCall (.local 1)) rest)

/-- `0 <= i and i < n`（束縛の後の番号）。 -/
private def boundAnd : Expr := .and (nonnegative (.local 1)) (below (.local 1) (.local 0))
private def boundAt : Expr := atCall (.local 2) (.local 1)

/-! ### (i) 受理の行 -/

/-- (i) `bind n <- List.length(xs: xs)`、`return if 0 <= i and i < n then List.at(xs: xs, i: i) else 0 end if`。 -/
private def atAndBoundDef : Def := boundDef (.last (.ite boundAnd (.last boundAt) (.last zero)))

/-- (i 括弧) 条件を括弧で包む `if (0 <= i and i < n) then …`。 -/
private def atAndParenDef : Def := boundDef (.last (.ite (.paren boundAnd) (.last boundAt) (.last zero)))

/-- (i 文) `if 0 <= i and i < n then bind x <- List.at(xs: xs, i: i) () end if`、`()`（`function use(...) -> Unit`）。 -/
private def atAndStatementDef : Def := definition ["xs", "i"] [ints, int] (.base .unit)
  (.bind .bind lengthBoundType (lengthCall (.local 1))
    (.seq (.ifOnly boundAnd (.bind .bind int boundAt (.last .unit))) (.last .unit)))

/-- (i 左の入れ子) `if (0 <= i and i < n) and 0 <= n then List.at(xs: xs, i: i) else 0 end if`。 -/
private def atAndLeftDef : Def :=
  boundDef (.last (.ite (.and boundAnd (nonnegative (.local 0))) (.last boundAt) (.last zero)))

/-- (i 右の入れ子) `if 0 <= n and (0 <= i and i < n) then List.at(xs: xs, i: i) else 0 end if`。 -/
private def atAndRightDef : Def :=
  boundDef (.last (.ite (.and (nonnegative (.local 0)) boundAnd) (.last boundAt) (.last zero)))

/-- (i else if) `if 0 <= i and i < n then List.at(xs: xs, i: i) else if 0 <= i then 0 else 0 end if`。 -/
private def atAndElseIfDef : Def := boundDef (.last (.elseIf boundAnd (.last boundAt)
  (.ite (nonnegative (.local 1)) (.last zero) (.last zero))))

/-! ### 境界の対照（変えない判断） -/

/-- (i 呼び出し) 長さを束縛しない `return if 0 <= i and i < List.length(xs) then List.at(xs: xs, i: i) else 0 end if`。
比較の右辺が値でない呼び出しなので、比較の結果の篩が呼び出しの結果を閉じるときに落ちる（設計書 01-12「Surface checking and acceptance with refinements」）。
局所は i が 0、xs が 1。 -/
private def atAndCallDef : Def := atDef (.last (.ite
  (.and (nonnegative (.local 0)) (below (.local 0) (lengthCall (.local 1))))
  (.last (atCall (.local 1) (.local 0))) (.last zero)))

/-- (i 入れ子) `if 0 <= i then if i < n then List.at(xs: xs, i: i) else 0 end if else 0 end if`（`SafeGetEntryExamples` で受理する行）。 -/
private def atNestedBoundDef : Def := boundDef (.last (.ite (nonnegative (.local 1))
    (.last (.ite (below (.local 1) (.local 0)) (.last boundAt) (.last zero)))
    (.last zero)))

/-! ### (ii) 偽の枝 -/

/-- (ii) `return if 0 <= i and i < n then 0 else List.at(xs: xs, i: i) end if`。偽の枝に真の事実は無い。 -/
private def atAndElseDef : Def := boundDef (.last (.ite boundAnd (.last zero) (.last boundAt)))

/-- (ii 片側) `return if 0 <= i and i < n then List.at(xs: xs, i: i) else List.at(xs: xs, i: i) end if`。 -/
private def atAndBothDef : Def := boundDef (.last (.ite boundAnd (.last boundAt) (.last boundAt)))

/-! ### (iii) or（変えない判断）

`function nonneg(k: Integer{v | 0 <= v}) -> Integer` を呼ぶ。`.var 0` は k の値。 -/

private def nonnegDef : Def := definition ["k"] [.refined int (.le (.integer 0) (.var 0))] int (.last zero)
private def nonnegCall (k : Expr) : Expr := call "nonneg" [] [] ["k"] [k]

/-- (iii) `return if 0 <= i or i < n then nonneg(k: i) else 0 end if`。or の真の枝は左辺の事実を持たない。 -/
private def nonnegOrDef : Def := boundDef (.last (.ite (.or (nonnegative (.local 1)) (below (.local 1) (.local 0)))
  (.last (nonnegCall (.local 1))) (.last zero)))

/-- (iii 対照) 同じ形を and にした `return if 0 <= i and i < n then nonneg(k: i) else 0 end if`。 -/
private def nonnegAndDef : Def := boundDef (.last (.ite boundAnd (.last (nonnegCall (.local 1))) (.last zero)))

/-- (iii 対照) or の偽の枝は左辺が偽である事実を右辺へ渡すが、条件分岐の偽の枝へは渡さない（変えていない）。
`return if i < 0 or i < n then 0 else nonneg(k: i) end if`。 -/
private def nonnegOrElseDef : Def := boundDef (.last (.ite (.or (below (.local 1) zero) (below (.local 1) (.local 0)))
  (.last zero) (.last (nonnegCall (.local 1)))))

/-! ### (iv) 処理系の property_library の "conjunction condition" の行

`function conjunction(low: Integer, high: Integer{h | low <= h}, x: Integer) -> Integer{v | low <= v and v <= high}`、
`if low <= x and x <= high then return x end if`、`return low`。引数の型は依存列の番号で書く（high の篩の `.var 1` は low）。
結果の篩の `.var 0` は v、`.var 1` は x、`.var 2` は high、`.var 3` は low。本体の局所は x が 0、high が 1、low が 2。 -/

private def lowHighType : Ty := .refined int (.le (.var 1) (.var 0))
private def betweenType : Ty := .refined int (.and (.le (.var 3) (.var 0)) (.le (.var 0) (.var 2)))
private def lessEq (a b : Expr) : Expr := .binary .le int a b

private def conjunctionDef : Def := definition ["low", "high", "x"] [int, lowHighType, int] betweenType
  (.seq (.ifOnly (.and (lessEq (.local 2) (.local 0)) (lessEq (.local 0) (.local 1)))
      (.last (.returnE (.base .unit) (.local 0))))
    (.last (.local 2)))

/-- (iv 対照) 上限だけを確かめる `if low <= x and x <= x then return x end if`。 -/
private def conjunctionLowerDef : Def := definition ["low", "high", "x"] [int, lowHighType, int] betweenType
  (.seq (.ifOnly (.and (lessEq (.local 2) (.local 0)) (lessEq (.local 0) (.local 0)))
      (.last (.returnE (.base .unit) (.local 0))))
    (.last (.local 2)))

/-- (iv 入れ子) 同じ確かめを入れ子に書いた `if low <= x then if x <= high then return x end if end if`。 -/
private def conjunctionNestedDef : Def := definition ["low", "high", "x"] [int, lowHighType, int] betweenType
  (.seq (.ifOnly (lessEq (.local 2) (.local 0))
      (.last (.ifOnly (lessEq (.local 0) (.local 1)) (.last (.returnE (.base .unit) (.local 0))))))
    (.last (.local 2)))

/-! ### (v) 逆変の探り

`function take(g: function(xs: List[Integer], i: Integer) -> Integer) -> Integer` に関数の値を渡す。
and の条件の事実は外側の i についての事実であり、関数の値の引数の位置へは渡らない。 -/

private def plainFn : Ty := .fn ["xs", "i"] [ints, int] int Eff.empty
private def takeDef : Def := definition ["g"] [plainFn] int (.last zero)
private def plainDef : Def := atDef (.last zero)

/-- (v) `bind n <- List.length(xs: xs)`、`return if 0 <= i and i < n then take(g: List.at) else 0 end if`。 -/
private def contraAndDef : Def :=
  boundDef (.last (.ite boundAnd (.last (call "take" [] [] ["g"] [.funName "List.at" [int] []])) (.last zero)))

/-- (v 対照) 同じ位置へ篩の無い利用者の関数 `plain` を渡す。 -/
private def contraAndPlainDef : Def :=
  boundDef (.last (.ite boundAnd (.last (call "take" [] [] ["g"] [.funName "plain" [] []])) (.last zero)))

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

/-- noncomputable な実入口を cbv で評価して #guard へ渡す（`SafeGetEntryExamples` と同じ形）。 -/
elab "and_cond% " label:str "(" e:term ")" : term => do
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

elab "#and_cond_result " label:str "(" e:term ")" : command => do
  Lean.Elab.Command.liftTermElabM do
    let e ← Lean.Elab.Term.elabTerm e none
    Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
    let e ← Lean.instantiateMVars e
    match ← Lean.Meta.Tactic.Cbv.cbvEntry e with
    | .rfl .. => Lean.logInfo m!"{label.getString}: {e}"
    | .step value .. => Lean.logInfo m!"{label.getString}: {value}"

/-! ## 判断 -/

#guard and_cond% "(表) List.at は safeGet の依存列" (declMatches "List.at" (safeGet (.tvar 0)))

-- (i) 長さを局所に束縛した and の条件。証明書を載せると受理する（and の事実を真の枝へ渡す前は、証明書の有無によらず拒否した）。
#guard and_cond% "(i) 拒否（証明書なし）" (obligationRejected false [("probe", atAndBoundDef)])
#guard and_cond% "(i) 受理（証明書あり）" (accepted true [("probe", atAndBoundDef)])
#guard and_cond% "(i 括弧) 受理（証明書あり）" (accepted true [("probe", atAndParenDef)])
#guard and_cond% "(i 文) 受理（証明書あり）" (accepted true [("use", atAndStatementDef)])
#guard and_cond% "(i 左の入れ子) 受理（証明書あり）" (accepted true [("probe", atAndLeftDef)])
#guard and_cond% "(i 右の入れ子) 受理（証明書あり）" (accepted true [("probe", atAndRightDef)])
#guard and_cond% "(i else if) 受理（証明書あり）" (accepted true [("probe", atAndElseIfDef)])
-- 入れ子の if の受理は変わらない。
#guard and_cond% "(i 入れ子) 拒否（証明書なし）" (obligationRejected false [("probe", atNestedBoundDef)])
#guard and_cond% "(i 入れ子) 受理（証明書あり）" (accepted true [("probe", atNestedBoundDef)])
-- 値でない呼び出しを比較の右辺に置く形は、and でも証明書の有無によらず断る（設計書 01-12「Surface checking and acceptance with refinements」の境界は変えない）。
#guard and_cond% "(i 呼び出し) 拒否（証明書なし）" (obligationRejected false [("probe", atAndCallDef)])
#guard and_cond% "(i 呼び出し) 拒否（証明書あり）" (obligationRejected true [("probe", atAndCallDef)])
#guard and_cond% "(i) 束縛の型は推論した型"
  (inferredAs [("probe", atAndBoundDef)] (paramCtx [ints, int]) (lengthCall (.local 1)) lengthBoundType)

-- (ii) 偽の枝には事実を足さない。
#guard and_cond% "(ii) 偽の枝の拒否" (proofRejected [("probe", atAndElseDef)])
#guard and_cond% "(ii 片側) 偽の枝の拒否" (proofRejected [("probe", atAndBothDef)])

-- (iii) or の真の枝は左辺の事実を持たない。同じ形の and は受理する。
#guard and_cond% "(iii) or の真の枝の拒否" (proofRejected [("nonneg", nonnegDef), ("probe", nonnegOrDef)])
#guard and_cond% "(iii 対照) and の真の枝の受理（証明書あり）" (accepted true [("nonneg", nonnegDef), ("probe", nonnegAndDef)])
#guard and_cond% "(iii 対照) or の偽の枝の拒否" (proofRejected [("nonneg", nonnegDef), ("probe", nonnegOrElseDef)])

-- (iv) 処理系の "conjunction condition" の行（処理系は E0474）。
#guard and_cond% "(iv) 受理（証明書あり）" (accepted true [("conjunction", conjunctionDef)])
#guard and_cond% "(iv 対照) 上限を確かめない形の拒否" (proofRejected [("conjunction", conjunctionLowerDef)])
#guard and_cond% "(iv 入れ子) 受理（証明書あり）" (accepted true [("conjunction", conjunctionNestedDef)])

-- (v) 逆変の探り。and の条件の事実があっても、List.at を篩の無い関数型の位置へ渡す形は断る。
#guard and_cond% "(v 対照) 篩の無い関数の値の受理（証明書なし）"
  (accepted false [("take", takeDef), ("plain", plainDef), ("probe", contraAndPlainDef)])
#guard and_cond% "(v) List.at を篩の無い関数型の位置へ渡す形の拒否"
  (proofRejected [("take", takeDef), ("probe", contraAndDef)])
#and_cond_result "(v) 失敗した問い合わせ" (((requestedQueries [("take", takeDef), ("probe", contraAndDef)]).filter
  (fun query => (queryCertificate query).isNone)).map (fun query => (query.path, query.premises, query.goal)))

/-! ## 証明書を渡さない入力

(i) の行は、証明書を渡さない入力では義務の段で断る。義務が比較の結合（`i < n` と長さの等式など）を要し、
自動の候補が閉じない（入れ子の if と同じ）。(iii 対照)・(iv)・(iv 入れ子) は、真の枝の事実が比較そのもの
（比較の同値の篩を極性で簡約して開いた事実）なので、義務の結論の各項が前提にそのまま在り、推論の自前の探索が
証明書なしで示して受理する。 -/

#guard and_cond% "(i 括弧) 拒否（証明書なし）" (obligationRejected false [("probe", atAndParenDef)])
#guard and_cond% "(i 文) 拒否（証明書なし）" (obligationRejected false [("use", atAndStatementDef)])
#guard and_cond% "(i 左の入れ子) 拒否（証明書なし）" (obligationRejected false [("probe", atAndLeftDef)])
#guard and_cond% "(i 右の入れ子) 拒否（証明書なし）" (obligationRejected false [("probe", atAndRightDef)])
#guard and_cond% "(i else if) 拒否（証明書なし）" (obligationRejected false [("probe", atAndElseIfDef)])
#guard and_cond% "(iii 対照) and の真の枝の受理（証明書なし）"
  (accepted false [("nonneg", nonnegDef), ("probe", nonnegAndDef)])
#guard and_cond% "(iv) 受理（証明書なし）" (accepted false [("conjunction", conjunctionDef)])
#guard and_cond% "(iv 入れ子) 受理（証明書なし）" (accepted false [("conjunction", conjunctionNestedDef)])

/-! ## 受理した行の問い合わせ -/

private def certificateShape : Certificate → String
  | .refute _ => "refute"
  | .use i => s!"use {i}"
  | .leaf _ => "leaf"
  | _ => "other"

private def querySummary (defs : List (String × Def)) : List (List Nat × Nat × Option String) :=
  (probedQueries defs).map fun (path, index, query) => (path, index, (queryCertificate query).map certificateShape)

#and_cond_result "(i) 問い合わせ" (querySummary [("probe", atAndBoundDef)])
#and_cond_result "(iv) 問い合わせ" (querySummary [("conjunction", conjunctionDef)])

#print axioms certifiedInput
#print axioms accepted
#print axioms obligationRejected
#print axioms proofRejected
#print axioms inferredAs

end
end Benitoite.Release.Refinement.Surface.AndConditionEntryExamples
