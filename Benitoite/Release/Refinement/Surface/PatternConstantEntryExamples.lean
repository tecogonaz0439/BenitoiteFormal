import Benitoite.Exchange.ProofRecheck
import Benitoite.Exchange.StandardCatalog
import Benitoite.Release.Refinement.FieldRelationSyntax
import Benitoite.Release.Refinement.Surface.CheckAccept

/-! # 組み立てた定数の文字列を実入口で受理・拒否する例

交換の入力に置いた `constantString` の節を、交換の変換と実入口
`checkProgramAccepted` に通す。定数の名前（本体がリテラル・連結・
補間・定数の入れ子）と、篩の注釈付きの定数の本体を、関数の引数・戻り値・
注釈付きの束縛・`if`・`match` の枝・範囲のパラメータを持つ関数の中で確かめる。

パターンを読まない篩（`charactersIn` と等号）の目標へ印の無い定数を渡すと、
これまでどおり型付けの誤りとして拒否される。Lean が値を計算できない式に印を
付けた入力と、印の中の値が篩を満たさない入力も拒否される。
-/
namespace Benitoite.Exchange.PatternConstantEntryExamples
open Lean hiding Term
open CheckInput
open Benitoite.Exchange
open Benitoite.Release.Refinement (regexMatchAtom regexPatternAtom)
open Benitoite.Release.Refinement.Surface.CheckAccept (checkProgramAccepted)

private def unitTy : Ty := .base "Unit"
private def stringTy : Ty := .base "String"
private def lowTy : Ty := .refined stringTy (regexMatchAtom (.var 0) (.string "[0-9]+"))
private def dateTy : Ty := .refined stringTy (regexMatchAtom (.var 0) (.string "[0-9]+-[0-9]+"))
private def taggedTy : Ty := .refined stringTy (regexMatchAtom (.var 0) (.string "v[0-9]+"))
private def yearlyTy : Ty := .refined stringTy (regexMatchAtom (.var 0) (.string "[0-9]{4}"))
private def patternTy : Ty := .refined stringTy (regexPatternAtom (.var 0))
private def charsTy : Ty := .refined stringTy (.charactersIn (.var 0) 'a' 'z')
private def equalTy : Ty := .refined stringTy (.compare .string .eq (.var 0) (.string "abc"))

private def lit (s : String) : Expr := .literal (.string s)
private def intLit (n : Int) : Expr := .literal (.integer n)
private def constRef (name : String) : Expr := .constName name
private def concat (a b : Expr) : Expr := .binary "add" (.base "String") a b
private def marked (e : Expr) : Expr := .constantString e

private def mkConst (id : Nat) (ty : Ty) (body : Expr) : ConstantEntry :=
  { package := "root", name := s!"const:{id}", ty, body, effectiveProofSteps := none }

private def digitsBody : Expr := lit "[0-9]+"
private def dateBody : Expr :=
  concat (constRef "const:0") (concat (lit "-") (constRef "const:0"))
private def taggedBody : Expr :=
  .interpolation [.text "v", .stringExpr] [constRef "const:0"] []
private def yearlyBody : Expr :=
  .interpolation [.text "[0-9]{", .converted (.base "Integer"), .text "}"]
    [constRef "const:3"] [.primName "Integer.toString" [] [] []]

private def allConstants : List ConstantEntry := [
  mkConst 0 stringTy digitsBody,
  mkConst 1 stringTy dateBody,
  mkConst 2 stringTy taggedBody,
  mkConst 3 (.base "Integer") (intLit 4),
  mkConst 4 stringTy yearlyBody,
  mkConst 5 stringTy (concat (lit "a") (lit "bc")),
  mkConst 6 (.base "String") (lit "["),
  mkConst 7 lowTy (marked (concat (lit "1") (lit "23"))),
  mkConst 8 lowTy (marked (.interpolation [.text "1", .stringExpr] [lit "23"] [])),
  mkConst 9 lowTy (marked (concat (lit "a") (lit "b"))),
  mkConst 10 stringTy (lit "123"),
  mkConst 11 stringTy (concat (constRef "const:10") (constRef "const:10"))]

private def defn (id : Nat) (params : List (String × Ty)) (ret : Ty) (body : Block)
    (ranges : List Benitoite.Scope.Domain.Kind := []) : Definition :=
  let header : Header := {
    tparams := [], neffs := 0, effParams := [],
    names := params.map Prod.fst, params := params.map Prod.snd, ret, eff := [],
    rangeParams := ranges, proofSteps := none }
  ⟨s!"probe (fn:{id})", Json.mkObj [],
    .inScope {
      package := "root", coverageView := [], header, body, dictParams := [],
      implementation := none, method := none, supers := [], effectiveProofSteps := none }
      { header, body := .ret (.const .unit), lambdaEffects := [], supers := [] }⟩

private def call (id : Nat) (labels : List String) (args : List Expr) : Expr :=
  .call (.funName s!"fn:{id}" [] []) (labels.map some) (List.range args.length) args

private def baseDefs : List Definition := [
  defn 0 [("s", lowTy)] unitTy (.last .unit),
  defn 1 [("s", dateTy)] unitTy (.last .unit),
  defn 2 [("s", taggedTy)] unitTy (.last .unit),
  defn 3 [("s", yearlyTy)] unitTy (.last .unit),
  defn 4 [("p", patternTy)] unitTy (.last .unit),
  defn 5 [("s", charsTy)] unitTy (.last .unit),
  defn 6 [("s", equalTy)] unitTy (.last .unit)]

private def input (name : String) (defs : List Definition) : Input :=
  { group := "pattern_constants", name, excluded := [], dataTypes := [],
    definitions := defs, constants := allConstants, ops := [], effects := [],
    primOps := [], classes := [], impls := [],
    scopeAcceptance := toJson ({
      patterns := [], hosts := [],
      limits := ⟨⟨1000,1000⟩,⟨1000,1000⟩⟩} : ScopeAcceptanceEntry),
    aliases := [], records := [], testers := [], externals := [],
    logicCertificates := [], issuerEffects := [], handlerObservations := [] }

private def emptyBuiltins (name : String) : BuiltinInput :=
  { group := "pattern_constants", name, prims := [], effects := [], resources := [],
    dataDecls := [], summaries := [], statePure := [], supplementalData := [],
    supplementalPrims := [], effKinds := [], valKinds := [], admitsR := [], valContents := [] }

private def emptyStdlib (name : String) : StdlibInput :=
  { group := "pattern_constants", name, functions := [], impls := [], accessorKeys := [] }

private def prepareLegacy (i : Input) : Except String Prepared :=
  prepare i (emptyBuiltins i.name) (emptyStdlib i.name) []

private def acceptedLegacy (i : Input) : Bool :=
  match prepareLegacy i with
  | .error _ => false
  | .ok p =>
      p.outside.isEmpty && p.unknownBuiltins.isEmpty &&
      (checkProgramAccepted p.input p.accept p.materials.program).isOk

private def rejectedLegacy (i : Input) : Bool :=
  match prepareLegacy i with
  | .error _ => false
  | .ok p =>
      p.outside.isEmpty && p.unknownBuiltins.isEmpty &&
      match checkProgramAccepted p.input p.accept p.materials.program with
      | .error (.typing e) => e.kind == .rejected
      | _ => false

private def failedLegacy (i : Input) (message : String) : Bool :=
  match prepareLegacy i with
  | .error reason => reason == message
  | .ok _ => false

private def argDef (target : Nat) (label : String) (e : Expr) : List Definition :=
  baseDefs ++ [defn 10 [] unitTy (.last (call target [label] [e]))]

private def retDef (ty : Ty) (e : Expr) : List Definition :=
  baseDefs ++ [defn 10 [] ty (.last e)]

private def bindDef (ty : Ty) (e : Expr) : List Definition :=
  baseDefs ++ [defn 10 [] unitTy (.bind false ty e (.last .unit))]

private def iteOf (e : Expr) : Expr :=
  .ite (.literal (.boolean true)) (.last e) (.last e) none

private def matchOf (ret : Ty) (e : Expr) : Expr :=
  .matchE ret (.literal (.boolean true)) [
    .mk [{pat := .const (.boolean true), slots := []}] none (.last e),
    .mk [{pat := .const (.boolean false), slots := []}] none (.last e)]

private def branchDef (ty : Ty) (e : Expr) (useMatch : Bool := false) : List Definition :=
  baseDefs ++ [defn 10 [] ty (.last (if useMatch then matchOf ty e else iteOf e))]

private def rangedDef (ty : Ty) (e : Expr) : List Definition :=
  baseDefs ++ [defn 10 [] ty (.last e) [.path]]

private def literalConst : Expr := marked (constRef "const:10")
private def concatConst : Expr := marked (concat (lit "1") (lit "23"))
private def interpConst : Expr :=
  marked (.interpolation [.text "1", .stringExpr] [lit "23"] [])
private def nestedConst : Expr := marked (constRef "const:11")
private def dateExpr : Expr := marked (constRef "const:1")
private def taggedExpr : Expr := marked (constRef "const:2")
private def yearlyExpr : Expr := marked (constRef "const:4")
private def nestedNamesExpr : Expr := marked (constRef "const:11")
private def badTextExpr : Expr := marked (constRef "const:5")
private def badPatternExpr : Expr := marked (constRef "const:6")
private def annotatedConcatExpr : Expr := marked (constRef "const:7")
private def annotatedInterpExpr : Expr := marked (constRef "const:8")
private def annotatedBadExpr : Expr := marked (constRef "const:9")

/-! ## 関数の引数 -/

#guard acceptedLegacy (input "arg-literal-const" (argDef 0 "s" literalConst))
#guard acceptedLegacy (input "arg-concat-const" (argDef 0 "s" concatConst))
#guard acceptedLegacy (input "arg-interp-const" (argDef 0 "s" interpConst))
#guard acceptedLegacy (input "arg-nested-const" (argDef 0 "s" nestedConst))
#guard acceptedLegacy (input "arg-date" (argDef 4 "p" dateExpr))
#guard acceptedLegacy (input "arg-tagged" (argDef 4 "p" taggedExpr))
#guard acceptedLegacy (input "arg-yearly" (argDef 4 "p" yearlyExpr))
#guard acceptedLegacy (input "arg-nested-names" (argDef 0 "s" nestedNamesExpr))
#guard acceptedLegacy (input "arg-literal" (argDef 0 "s" (lit "123")))
#guard acceptedLegacy (input "arg-valid-pattern" (argDef 4 "p" (marked (constRef "const:0"))))
#guard rejectedLegacy (input "arg-bad-text" (argDef 0 "s" badTextExpr))
#guard rejectedLegacy (input "arg-bad-pattern" (argDef 4 "p" badPatternExpr))

/-! ## 戻り値・注釈付きの束縛・if・match の枝 -/

#guard acceptedLegacy (input "ret-concat" (retDef lowTy concatConst))
#guard acceptedLegacy (input "ret-interp" (retDef lowTy interpConst))
#guard rejectedLegacy (input "ret-bad" (retDef lowTy badTextExpr))
#guard acceptedLegacy (input "bind-concat" (bindDef lowTy concatConst))
#guard acceptedLegacy (input "bind-interp" (bindDef lowTy interpConst))
#guard rejectedLegacy (input "bind-bad" (bindDef lowTy badTextExpr))
#guard acceptedLegacy (input "if-concat" (branchDef lowTy concatConst))
#guard rejectedLegacy (input "if-bad" (branchDef lowTy badTextExpr))
#guard acceptedLegacy (input "match-interp" (branchDef lowTy interpConst true))
#guard rejectedLegacy (input "match-bad" (branchDef lowTy badTextExpr true))

/-! ## 篩の注釈付きの定数の本体 -/

#guard acceptedLegacy (input "annotated-arg" (argDef 0 "s" annotatedConcatExpr))
#guard acceptedLegacy (input "annotated-interp-arg" (argDef 0 "s" annotatedInterpExpr))
#guard rejectedLegacy (input "annotated-bad-arg" (argDef 0 "s" annotatedBadExpr))
#guard acceptedLegacy (input "annotated-ret" (retDef lowTy annotatedConcatExpr))
#guard acceptedLegacy (input "annotated-bind" (bindDef lowTy annotatedInterpExpr))
#guard rejectedLegacy (input "annotated-bad-ret" (retDef lowTy annotatedBadExpr))

/-! ## 範囲のパラメータを持つ関数の中 -/

#guard acceptedLegacy (input "ranged-concat" (rangedDef lowTy concatConst))
#guard rejectedLegacy (input "ranged-bad" (rangedDef lowTy badTextExpr))

/-! ## パターンを読まない篩（charactersIn・等号） -/

#guard rejectedLegacy (input "chars-unmarked" (argDef 5 "s" (constRef "const:5")))
#guard rejectedLegacy (input "equal-unmarked" (argDef 6 "s" (constRef "const:5")))

/-! ## 値を計算できない印と、篩を満たさない印 -/

private def notComputable : Expr :=
  marked (.ite (.literal (.boolean true)) (.last (lit "a")) (.last (lit "b")) none)

#guard failedLegacy (input "not-computable" (argDef 4 "p" notComputable))
  "constant string value is not computable"
#guard rejectedLegacy (input "marked-bad-value" (argDef 0 "s" (marked (lit "abc"))))

/-! ## 従来の変換の経路でも新しい節を値を計算したリテラルにする -/

#guard match Expr.toSurface {} (marked (lit "[0-9]+")) with
  | .ok e =>
      Benitoite.Release.Refinement.Surface.PatternValues.constantString? e == some "[0-9]+"
  | .error _ => false

#guard match Expr.toSurface {} notComputable with
  | .error reason => reason == "constant string value is not computable"
  | .ok _ => false

/-! ## 書き出した定数の式の値を、処理系の値と照合する -/

private def uncomputableExpr : Expr :=
  .ite (.literal (.boolean true)) (.last (lit "a")) (.last (lit "b")) none

private def checkRows (rows : List (Expr × String)) : Except String Unit :=
  match (input "check-pattern-constants" []).constantTables with
  | .error reason => .error reason
  | .ok constants => checkPatternConstants constants rows

#guard match checkRows [
    (lit "abc", "abc"),
    (constRef "const:0", "[0-9]+"),
    (concat (lit "a") (lit "bc"), "abc"),
    (.interpolation [.text "a", .stringExpr] [lit "bc"] [], "abc")] with
  | .ok () => true
  | .error _ => false

#guard match checkRows [(lit "abc", "abd")] with
  | .error reason => reason == "pattern constant value does not match"
  | .ok _ => false

#guard match checkRows [(uncomputableExpr, "abc")] with
  | .error reason => reason == "constant string value is not computable"
  | .ok _ => false

#guard match checkRows [] with
  | .ok () => true
  | .error _ => false

/-! ## 正規の本体形成の経路（標準名の準備）を通す例 -/

private def standardCoverageView : List String :=
  ["Benitoite.String.PatternErrorReason", "Benitoite.String.PatternError",
    "Benitoite.IOErrorKind.IOErrorKind", "Benitoite.NetworkErrorKind.NetworkErrorKind",
    "Benitoite.Json.ParseError", "Benitoite.Csv.ParseError", "Benitoite.Json.Codec.ConversionError"]

private def withStandardCoverageView (i : Input) : Input :=
  { i with
    definitions := i.definitions.map fun d =>
      match d.scope with
      | .inScope surface core =>
          { d with scope := .inScope { surface with coverageView := standardCoverageView } core }
      | .accessor .. | .outOfScope .. => d }

private def canonicalPrepared (doc : V19.StandardDocument) (i : Input) :
    Except String Prepared := do
  let i := withStandardCoverageView i
  let document (version : Nat) (row : Json) : Json :=
    Json.mkObj [("version", toJson version), ("standardTable", toJson doc.catalog.identity),
      ("inputs", Json.arr #[row])]
  let builtinRow := Json.mkObj [("group", toJson i.group), ("name", toJson i.name),
    ("primitives", Json.arr #[]), ("effects", Json.arr #[]), ("dataDecls", Json.arr #[])]
  let refs : V19.StdlibInput := ⟨i.group, i.name, [], [], []⟩
  let (_, rows) ← doc.readInputs (document V19.corpusVersion (toJson i))
    (document 10 builtinRow) (document 10 (toJson refs))
  let [(entry, builtinRow, refs)] := rows | throw "expected one entry"
  let normalized ← normalizeV19 doc.catalog entry refs
  let (entry, b, s) ← doc.materialize builtinRow refs normalized
  prepareCanonical entry b s doc.operators

private def acceptedCanonical (doc : V19.StandardDocument) (i : Input) : Bool :=
  match canonicalPrepared doc i with
  | .error _ => false
  | .ok p =>
      p.outside.isEmpty && p.unknownBuiltins.isEmpty &&
      (checkProgramAccepted p.input p.accept p.materials.program).isOk

private def rejectedCanonical (doc : V19.StandardDocument) (i : Input) : Bool :=
  match canonicalPrepared doc i with
  | .error _ => false
  | .ok p =>
      p.outside.isEmpty && p.unknownBuiltins.isEmpty &&
      match checkProgramAccepted p.input p.accept p.materials.program with
      | .error (.typing e) => e.kind == .rejected
      | _ => false

private def patternConstantRejected (doc : V19.StandardDocument) (i : Input)
    (message : String) : Bool :=
  match canonicalPrepared doc i with
  | .error reason => reason == message
  | .ok _ => false

private def withoutPatternConstants : Json → Json
  | .obj fields =>
      Json.mkObj (fields.toArray.toList.filter fun (key, _) => key != "patternConstants")
  | value => value

private def missingPatternConstantsRejected (doc : V19.StandardDocument) (i : Input) : Bool :=
  let row := withoutPatternConstants (toJson i)
  let document (version : Nat) (row : Json) : Json :=
    Json.mkObj [("version", toJson version), ("standardTable", toJson doc.catalog.identity),
      ("inputs", Json.arr #[row])]
  let builtinRow := Json.mkObj [("group", toJson i.group), ("name", toJson i.name),
    ("primitives", Json.arr #[]), ("effects", Json.arr #[]), ("dataDecls", Json.arr #[])]
  let refs : V19.StdlibInput := ⟨i.group, i.name, [], [], []⟩
  match doc.readInputs (document V19.corpusVersion row)
      (document 10 builtinRow) (document 10 (toJson refs)) with
  | .error reason => reason == "missing exchange field: patternConstants"
  | .ok _ => false

private def require (label : String) (ok : Bool) : IO Unit :=
  unless ok do throw (IO.userError s!"pattern constant example failed: {label}")

#eval do
  let doc ← V19.loadStandardDocument
  require "canonical accepted" (acceptedCanonical doc (input "canonical-accepted" (argDef 4 "p" dateExpr)))
  require "canonical rejected" (rejectedCanonical doc (input "canonical-rejected" (argDef 0 "s" badTextExpr)))
  require "canonical unmarked non-pattern rejected"
    (rejectedCanonical doc (input "canonical-unmarked" (argDef 6 "s" (constRef "const:10"))))
  require "canonical noncomputable rejected"
    (match canonicalPrepared doc (input "canonical-not-computable" (argDef 4 "p" notComputable)) with
    | .error reason => reason == "constant string value is not computable"
    | .ok _ => false)
  let withPatternConstants (name : String) (rows : List PatternConstantEntry)
      (defs : List Definition) : Input :=
    { input name defs with patternConstants := rows }
  require "pattern constants accepted"
    (acceptedCanonical doc (withPatternConstants "pattern-constants-ok" [
      { inner := lit "abc", value := "abc" },
      { inner := constRef "const:0", value := "[0-9]+" },
      { inner := concat (lit "a") (lit "bc"), value := "abc" }]
      (argDef 4 "p" dateExpr)))
  require "pattern constant value rejected"
    (patternConstantRejected doc
      (withPatternConstants "pattern-constants-value" [
        { inner := lit "abc", value := "abd" }]
        (argDef 4 "p" dateExpr))
      "pattern constant value does not match")
  require "pattern constant inner rejected"
    (patternConstantRejected doc
      (withPatternConstants "pattern-constants-inner" [
        { inner := concat (lit "a") (lit "bc"), value := "[0-9]+" }]
        (argDef 4 "p" dateExpr))
      "pattern constant value does not match")
  require "missing patternConstants rejected"
    (missingPatternConstantsRejected doc (input "pattern-constants-missing" (argDef 4 "p" dateExpr)))
  IO.println "pattern constant entry examples: accepted and rejected"

end Benitoite.Exchange.PatternConstantEntryExamples
