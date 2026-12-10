import Benitoite.Exchange.Version

/-! # corpus の本体別の上限の読み取り

正常な入力の本体と期待コアを共有し、実効値の欄・属性・版だけを変えて実際の読者に渡す。
読者が返す属性と実効値を別々に照合する（設計書 07-04「Exchange format versions」）。
-/
namespace Benitoite.Exchange.CorpusProofStepsExamples
open Lean

private def identity : Benitoite.Release.Refinement.StandardStatic.Identity := ⟨1, "example", "".pushn '0' 64⟩

private def header (explicitSteps : Option Nat) : Header := {
  tparams := [], neffs := 0, effParams := [], names := [], params := [],
  ret := .base "Unit", eff := [], proofSteps := explicitSteps }

private def input : Input := {
  dataTypes := [], group := "exchange-example", name := "proof-steps", excluded := [], definitions := [],
  constants := [], ops := [], effects := [], primOps := [], classes := [], impls := [],
  scopeAcceptance := toJson ({patterns := [], hosts := [], limits := ⟨⟨1, 1⟩, ⟨1, 1⟩⟩} : ScopeAcceptanceEntry),
  issuerEffects := [], handlerObservations := [] }

private def document (version : Nat) (keys : Option String × Option String) (explicitSteps : Option Nat)
    (fields : List (String × Json)) : Json :=
  let surface := Json.mkObj ([
    ("package", .str "root"), ("coverageView", .arr #[]), ("header", toJson (header explicitSteps)),
    ("body", toJson (Block.last .unit)), ("dictParams", .arr #[]),
    ("implementation", toJson keys.1), ("method", toJson keys.2), ("supers", .arr #[])] ++ fields)
  let core : CoreDef := {header := header none, body := .ret (.const .unit), lambdaEffects := [], supers := []}
  let scope := Json.mkObj [("inScope", Json.mkObj [("surface", surface), ("core", toJson core)])]
  let definition := Json.mkObj [("name", .str "probe (fn:0)"), ("scope", scope), ("annotations", Json.mkObj [])]
  let row := (toJson input).setObjVal! "definitions" (.arr #[definition])
  Json.mkObj [("version", toJson version), ("standardTable", toJson identity), ("inputs", .arr #[row])]

private def readSteps (doc : Json) : Except String (Option Nat × Option Nat) := do
  let result ← V19.readCorpus identity doc
  let [row] := result.inputs | throw "expected one input in the example"
  let [entry] := row.definitions | throw "expected one definition in the example"
  let .inScope surface _ := entry.scope | throw "expected an in-scope body in the example"
  return (surface.header.proofSteps, surface.effectiveProofSteps)

private structure Case where
  label : String
  doc : Json
  expected : Except String (Option Nat × Option Nat)

private def effective (value : Json) : List (String × Json) := [("effectiveProofSteps", value)]
private def fnKeys : Option String × Option String := (none, none)
private def methKeys : Option String × Option String := (some "Impl", some "method")
private def rangeError : String := "effectiveProofSteps must be a positive u64 or null"
private def mismatch : String := "header.proofSteps differs from effectiveProofSteps"
private def keysError : String := "proofSteps requires both implementation and method keys for an implementation member"

private def cases : List Case := [
  ⟨"関数の明示属性", document 22 fnKeys (some 9000) (effective (toJson (9000 : Nat))), .ok (some 9000, some 9000)⟩,
  ⟨"関数の継承値", document 22 fnKeys none (effective (toJson (17000 : Nat))), .ok (none, some 17000)⟩,
  ⟨"実装メソッドの明示属性", document 22 methKeys (some 9000) (effective (toJson (9000 : Nat))),
    .ok (some 9000, some 9000)⟩,
  ⟨"実装メソッドの継承値（u64 最大）", document 22 methKeys none (effective (toJson (18446744073709551615 : Nat))),
    .ok (none, some 18446744073709551615)⟩,
  ⟨"独立入力の関数の null", document 22 fnKeys none (effective .null), .ok (none, none)⟩,
  ⟨"独立入力の実装メソッドの null", document 22 methKeys none (effective .null), .ok (none, none)⟩,
  ⟨"欄の欠落", document 22 fnKeys none [], .error "missing exchange field: effectiveProofSteps"⟩,
  ⟨"0", document 22 fnKeys none (effective (toJson (0 : Nat))), .error rangeError⟩,
  ⟨"負", document 22 fnKeys none (effective (toJson (-1 : Int))), .error rangeError⟩,
  ⟨"u64 最大＋1", document 22 fnKeys none (effective (toJson (18446744073709551616 : Nat))), .error rangeError⟩,
  ⟨"旧版", document 21 fnKeys none [], .error "unsupported corpus exchange version: 21; regenerate with version 22"⟩,
  ⟨"余分な欄", document 22 fnKeys none (effective .null ++ [("extra", .null)]), .error "unexpected input syntax fields"⟩,
  ⟨"関数の属性と実効値が不一致", document 22 fnKeys (some 9000) (effective (toJson (17000 : Nat))), .error mismatch⟩,
  ⟨"実装メソッドの属性と実効値が不一致",
    document 22 methKeys (some 9000) (effective (toJson (17000 : Nat))), .error mismatch⟩,
  ⟨"属性付きの実装メソッドに null", document 22 methKeys (some 9000) (effective .null), .error mismatch⟩,
  ⟨"上位クラス用の単位に属性",
    document 22 (some "Impl", none) (some 9000) (effective (toJson (9000 : Nat))), .error keysError⟩,
  ⟨"実装の鍵を欠いたメソッドに属性",
    document 22 (none, some "method") (some 9000) (effective (toJson (9000 : Nat))), .error keysError⟩]

#eval cases.map fun c => (c.label, readSteps c.doc)

#guard cases.all fun c => match readSteps c.doc, c.expected with
  | .ok actual, .ok expected => actual == expected
  | .error actual, .error expected => actual == expected
  | _, _ => false

private def readConstantSteps (fields : List (String × Json)) : Except String (Option Nat) := do
  let entry := Json.mkObj ([
    ("package", .str "dep"), ("name", .str "const:0"), ("ty", toJson (Ty.base "Integer")),
    ("body", toJson (Expr.literal (.integer 20)))] ++ fields)
  let row := (toJson input).setObjVal! "constants" (.arr #[entry])
  let doc := Json.mkObj [("version", toJson (22 : Nat)), ("standardTable", toJson identity),
    ("inputs", .arr #[row])]
  let result ← V19.readCorpus identity doc
  let [row] := result.inputs | throw "例の入力が一件でない"
  let [constant] := row.constants | throw "例の定数が一件でない"
  return constant.effectiveProofSteps

#guard (readConstantSteps (effective (toJson (17000 : Nat)))).toOption == some (some 17000)
#guard (readConstantSteps (effective .null)).toOption == some none
#guard match readConstantSteps [] with
  | .error e => e == "missing exchange field: effectiveProofSteps"
  | .ok _ => false
#guard match readConstantSteps (effective (toJson (0 : Nat))) with
  | .error e => e == rangeError
  | .ok _ => false

end Benitoite.Exchange.CorpusProofStepsExamples
