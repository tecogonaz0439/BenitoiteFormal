import FormalSuite.Interval.Compare

/-!
# 返却の域の比較

停止を先に判定し、解析した Top と印による全値域を区別する
（設計書 07-04「Standalone exchange reader for interval analysis」）。
-/
namespace FormalSuite.Tests.IntervalReturnExamples
open Lean FormalSuite.Interval.Compare Benitoite.Interval.Exchange

private def ty := Json.mkObj [("base", Json.mkObj [("name", Json.str "Integer")])]
private def widths (value : String) := Json.mkObj (widthBounds.tail.map fun (k, _, _) => (k, Json.str value))
private def row (coverage : Json) (unknown : Bool) (value : String) := Json.mkObj [
  ("coverage", coverage), ("returnUnknown", toJson unknown), ("returnedInteger", Json.str value),
  ("returnedWidths", widths "top")]

#guard
  let unsupported := Json.str "unsupported"
  let stopped := Json.mkObj [("stopped", Json.str "depth")]
  (returnComparison (row unsupported false "bottom") ty).toOption == some "nonTop" &&
  (returnComparison (row unsupported false "top") ty).toOption == some "top" &&
  (returnComparison (row unsupported true "top") ty).toOption == some "returnUnknown" &&
  !(returnComparison (row unsupported true "bottom") ty).isOk &&
  [true, false].all fun flag =>
    (returnComparison (row stopped flag "top") ty).toOption == some "stopped" &&
    !(returnComparison (row stopped flag "bottom") ty).isOk

open Benitoite.Exchange

private def integer : Benitoite.Exchange.Ty := .base "Integer"
private def leaves : List (Benitoite.Exchange.Expr × Benitoite.Exchange.Ty) :=
  let fn := Benitoite.Exchange.Ty.fn ["x"] [integer] integer []
  let dict := Benitoite.Exchange.DictEv.impl "M.instance" [] []
  [(.funName "M.identity" [] [], fn), (.externalName 0 [], fn),
   (.funDicts "M.convert" [] [] [dict] ["x"] [integer] integer [], fn),
   (.methName dict "M.method" [] [] [] ["x"] [integer] integer [], fn),
   (.primName "Integer.absolute" [] [] [], fn), (.opName "M.read" [], fn),
   (.opDicts "M.write" [] [dict] ["x"] [integer] integer [], fn), (.raise integer integer, fn),
   (.nullCon "M.None" [], .data "M.Option" []),
   (.conValue "M.Some" [] ["x"] [integer], .fn ["x"] [integer] (.data "M.Option" []) []),
   (.conValue "M.Point" [] ["x"] [integer], .fn ["x"] [integer] (.data "M.Point" []) []),
   (.literal (.string "text"), .base "String"), (.literal (.character 97), .base "Character"),
   (.literal (.byte 1), .base "Byte"), (.literal (.float 0), .base "Float"),
   (.literal (.decimal 1 0), .base "Decimal"), (.negFloat 0, .base "Float"),
   (.negFloat32 0, .base "Float32"), (.negDecimal 1 0, .base "Decimal")]

-- 各入力で最初の式を捨ててから 7 を返す。正常値は Bottom、返却の域は一点である。
private def compareLeaf (leaf : Benitoite.Exchange.Expr) (leafTy : Benitoite.Exchange.Ty) :
    Except String Comparison := do
  let body : Benitoite.Exchange.Block := .discard leaf (.last (.returnE integer (.literal (.integer 7))))
  let initial ← Json.parse r#"{"body":{"operations":"0","temporary":"0","saved":"0","peak":"0"},
    "whole":{"operations":"0","saved":"0","peak":"0"}}"#
  let budget ← Json.parse r#"{"body":{"operations":"12","temporary":"0","saved":"5","peak":"11"},
    "whole":{"operations":"13","saved":"0","peak":"11"}}"#
  let name := Json.str "M.leaf"
  let value := Json.mkObj [("integer", Json.str "bottom"), ("boolean", toJson [false, false]),
    ("other", toJson false), ("mayFail", toJson true), ("nonIntegerOther", toJson false),
    ("widths", widths "bottom"), ("returnedWidths", widths "bottom"),
    ("returnedInteger", Json.mkObj [("closed", toJson ["7", "7"])])]
  let observed := Json.mkObj [("definition", name), ("coverage", Json.str "Prepared"),
    ("unsupported", toJson true), ("returnUnknown", toJson false), ("value", value),
    ("candidates", Json.arr #[]), ("independent", Json.arr #[]), ("next", Json.str "4"),
    ("contextBudget", budget)]
  let entries := (Array.range 4).map fun i => Json.mkObj [("acquired", toJson true), ("preorder", toJson (toString i))]
  let expected ← buildExpectation observed entries {}
  let types := #[ty, toJson leafTy, ty, ty].zipIdx.map fun (t, i) =>
    Json.mkObj [("key", Json.arr #[name, toJson (toString i)]), ("type", t)]
  let d := Json.mkObj [("name", name), ("kind", Json.str "function"), ("params", Json.arr #[]),
    ("rangeParams", Json.arr #[]), ("type", ty), ("body", toJson body), ("types", Json.arr types),
    ("sourceKeys", Json.arr #[]), ("expected", expected)]
  let cap := Json.mkObj [("operations", Json.str "1000"), ("items", Json.str "1000")]
  runAnalyzeSingle "flow" (Json.mkObj [("name", name), ("fuel", Json.str "40"), ("initial", initial),
    ("limits", Json.mkObj [("body", cap), ("whole", cap)]), ("constants", Json.arr #[]),
    ("standards", Json.arr #[]), ("apiAt", Json.arr #[]),
    ("modules", Json.arr #[Json.mkObj [("name", Json.str "M"), ("definitions", Json.arr #[d])]])])

#guard leaves.all fun (e, t) =>
  match compareLeaf e t with
  | .error _ => false
  | .ok c => c.matched && c.accepted

end FormalSuite.Tests.IntervalReturnExamples
