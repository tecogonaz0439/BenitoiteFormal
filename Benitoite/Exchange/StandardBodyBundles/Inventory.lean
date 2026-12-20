import Benitoite.Exchange.StandardBodyBundles.CoreLinks

/-! 標準本体の束の行と受理を待つ行。実入口と束の検査は、同じ行を参照する。 -/
namespace Benitoite.Exchange.StandardBodyBundles

/-- 採取資料の行の種別。実装の行は、その実装の親辞書の列を持つ。 -/
inductive Kind where
  | function | accessor | method | implementation
  deriving DecidableEq, Repr

/-- 束の一行。`key` は採取時の入力内の鍵（`fn:N`・`impl:N`）、`label` は同じ採取の表示名である。 -/
structure Row where
  key : String
  label : String
  kind : Kind

/-- 一つの束。`core` は旧核の本体を持つ行の入力内の鍵と核の鍵、`parents` は束の実装が持つ親辞書の位置の数である。
`deferred` は、実現するが Lean の判定だけでは受理されず、証明書の照会と応答を待つ行の入力内の鍵である。`core` の行も
`deferred` に置ける。その行は本体の受理を待つが、署名の照合（`check` の手順 5）は受ける。 -/
structure Bundle where
  name : String
  rows : List Row
  core : List (String × String)
  parents : Nat
  deferred : List String

/-- 束の行のうち、指定の種別の件数。 -/
def Bundle.count (b : Bundle) (k : Kind) : Nat :=
  (b.rows.filter (·.kind == k)).length

end Benitoite.Exchange.StandardBodyBundles

/-! # 標準本体の束1

束1 の対象内の行（Failure、Float64、Json、Test.Property の一部、Trait の Option・List の実装）である。
鍵は標準本体の採取資料の入力内の鍵、表示名は同じ採取の定義名である。実装の行はメソッドと親辞書を同じ束に置く。
Float64 の 9 行は旧核の本体を持ち、核の鍵と組にする。検査の手順は `Check.lean` に置く。
（設計書 07-04「Properties proved」）
-/
namespace Benitoite.Exchange.StandardBodyBundles.Bundle1
open Benitoite.Exchange.StandardBodyBundles

/-- 束1 の行。モジュールごとに採取資料の鍵の昇順で並べる。 -/
def rows : List Row := [
  -- Failure
  ⟨"fn:913", "Failure.fromResult", .function⟩,
  ⟨"fn:914", "Failure.toResult", .function⟩,
  -- Float64（旧核の本体を持つ）
  ⟨"fn:488", "Float64.toString", .function⟩,
  ⟨"fn:489", "Float64.parse", .function⟩,
  ⟨"fn:490", "Float64.truncate", .function⟩,
  ⟨"fn:491", "Float64.isNaN", .function⟩,
  ⟨"fn:492", "Float64.absolute", .function⟩,
  ⟨"fn:493", "Float64.floor", .function⟩,
  ⟨"fn:494", "Float64.ceiling", .function⟩,
  ⟨"fn:495", "Float64.round", .function⟩,
  ⟨"fn:496", "Float64.squareRoot", .function⟩,
  -- Json
  ⟨"fn:812", "Json.ParseError.line", .accessor⟩,
  ⟨"fn:813", "Json.ParseError.column", .accessor⟩,
  ⟨"fn:814", "Json.ParseError.message", .accessor⟩,
  ⟨"fn:818", "Json.get", .function⟩,
  ⟨"fn:819", "Json.at", .function⟩,
  ⟨"fn:820", "Json.asString", .function⟩,
  ⟨"fn:821", "Json.asInteger", .function⟩,
  ⟨"fn:822", "Json.asFloat", .function⟩,
  ⟨"fn:823", "Json.asBoolean", .function⟩,
  ⟨"fn:824", "Json.asArray", .function⟩,
  ⟨"fn:825", "Json.asObject", .function⟩,
  ⟨"fn:826", "Show[ParseError].show", .method⟩,
  ⟨"impl:8920", "Show[ParseError] supers", .implementation⟩,
  -- Test.Property
  ⟨"fn:981", "Property.Counterexample.libraryVersion", .accessor⟩,
  ⟨"fn:985", "Property.constant", .function⟩,
  ⟨"fn:986", "Property.map", .function⟩,
  ⟨"fn:987", "Property.both", .function⟩,
  ⟨"fn:988", "Property.integer", .function⟩,
  ⟨"fn:989", "Property.boolean", .function⟩,
  ⟨"fn:990", "Property.float", .function⟩,
  ⟨"fn:991", "Property.string", .function⟩,
  ⟨"fn:992", "character", .function⟩,
  ⟨"fn:993", "Property.list", .function⟩,
  ⟨"fn:994", "listFrom", .function⟩,
  ⟨"fn:995", "listOfLengthFrom", .function⟩,
  ⟨"fn:996", "Property.listOfLength", .function⟩,
  ⟨"fn:997", "Property.stringOfLength", .function⟩,
  ⟨"fn:998", "Property.option", .function⟩,
  ⟨"fn:999", "Property.stringMap", .function⟩,
  ⟨"fn:1000", "firstValues", .function⟩,
  ⟨"fn:1001", "firstValuesFrom", .function⟩,
  ⟨"fn:1002", "charactersToString", .function⟩,
  ⟨"fn:1003", "some", .function⟩,
  -- Trait（Option と List の Applicative・Monad・Foldable・Traversable と Functor[List]）
  ⟨"fn:735", "Applicative[Option].pure", .method⟩,
  ⟨"fn:736", "Applicative[Option].apply", .method⟩,
  ⟨"fn:737", "Monad[Option].flatMap", .method⟩,
  ⟨"fn:738", "Foldable[Option].fold", .method⟩,
  ⟨"fn:739", "Traversable[Option].traverse", .method⟩,
  ⟨"fn:740", "Functor[List].map", .method⟩,
  ⟨"fn:741", "Applicative[List].pure", .method⟩,
  ⟨"fn:742", "Applicative[List].apply", .method⟩,
  ⟨"fn:744", "Monad[List].flatMap", .method⟩,
  ⟨"fn:746", "Foldable[List].fold", .method⟩,
  ⟨"fn:747", "Traversable[List].traverse", .method⟩,
  ⟨"impl:7726", "Applicative[Option] supers", .implementation⟩,
  ⟨"impl:7752", "Monad[Option] supers", .implementation⟩,
  ⟨"impl:7789", "Foldable[Option] supers", .implementation⟩,
  ⟨"impl:7838", "Traversable[Option] supers", .implementation⟩,
  ⟨"impl:7863", "Functor[List] supers", .implementation⟩,
  ⟨"impl:7902", "Applicative[List] supers", .implementation⟩,
  ⟨"impl:7980", "Monad[List] supers", .implementation⟩,
  ⟨"impl:8057", "Foldable[List] supers", .implementation⟩,
  ⟨"impl:8090", "Traversable[List] supers", .implementation⟩]

/-- 旧核の本体を持つ行と核の鍵（旧核の b076〜b084）。 -/
def core : List (String × String) := [
  ("fn:488", "Float64.toString"), ("fn:489", "Float64.parse"), ("fn:490", "Float64.truncate"),
  ("fn:491", "Float64.isNaN"), ("fn:492", "Float64.absolute"), ("fn:493", "Float64.floor"),
  ("fn:494", "Float64.ceiling"), ("fn:495", "Float64.round"), ("fn:496", "Float64.squareRoot")]

/-- 固定証明書を用いた検査で受理を待つ行。 -/
def deferred : List String := []

/-- 束1。親辞書の位置は Applicative[Option]・Monad[Option]・Applicative[List]・Monad[List] が各 1、
Traversable[Option]・Traversable[List] が各 2 の計 8 である。 -/
def bundle : Bundle := { name := "1", rows, core, parents := 8, deferred }

-- 行の鍵は重複せず、種別ごとの件数は割り当ての表（関数 38・取得 4・メソッド 12・実装 10）と一致する。
#guard (rows.map (·.key)).eraseDups.length == 64
#guard bundle.count .function == 38 && bundle.count .accessor == 4 &&
  bundle.count .method == 12 && bundle.count .implementation == 10
-- 旧核の行は束の関数の行で、核の鍵は標準表の既存の核本体の鍵である。共有の対応表と同じ組であり、
-- 束の行のうち共有の対応表にある行は、すべてこの列にある。
#guard core.all fun (key, body) =>
  rows.any (fun r => r.key == key && r.kind == .function) &&
    (Benitoite.Release.Refinement.StandardStatic.coreFunctions.lookup body).isSome &&
    coreLinks.lookup key == some body
#guard rows.all fun r => (coreLinks.lookup r.key).isNone || (core.lookup r.key).isSome
-- 受理を待つ行は束の関数の行である。
#guard deferred.all fun key => rows.any fun r => r.key == key && r.kind == .function

end Benitoite.Exchange.StandardBodyBundles.Bundle1

/-! # 標準本体の束2

束2 の対象内の行（IO.File と Network.Http の取得関数と関数、Scope の 2 行、Test.Property の縮小器、UnsignedInteger と
UnsignedInteger8）である。鍵は標準本体の採取資料の入力内の鍵、表示名は同じ採取の定義名である。束2 は実装の行を持たない。
UnsignedInteger の 18 行と UnsignedInteger8 の 9 行は旧核の本体を持ち、核の鍵と組にする。検査の手順は `Check.lean` に置く。
（設計書 07-04「Properties proved」）
-/
namespace Benitoite.Exchange.StandardBodyBundles.Bundle2
open Benitoite.Exchange.StandardBodyBundles

/-- 束2 の行。モジュールごとに採取資料の鍵の昇順で並べる。 -/
def rows : List Row := [
  -- IO.File
  ⟨"fn:597", "File.copy", .function⟩,
  ⟨"fn:600", "File.Info.kind", .accessor⟩,
  ⟨"fn:601", "File.Info.size", .accessor⟩,
  ⟨"fn:602", "File.Info.modified", .accessor⟩,
  -- Network.Http
  ⟨"fn:878", "Http.Request.method", .accessor⟩,
  ⟨"fn:879", "Http.Request.path", .accessor⟩,
  ⟨"fn:880", "Http.Request.query", .accessor⟩,
  ⟨"fn:881", "Http.Request.headers", .accessor⟩,
  ⟨"fn:882", "Http.Request.body", .accessor⟩,
  ⟨"fn:884", "Http.Response.status", .accessor⟩,
  ⟨"fn:885", "Http.Response.headers", .accessor⟩,
  ⟨"fn:886", "Http.Response.body", .accessor⟩,
  ⟨"fn:888", "Http.ClientRequest.method", .accessor⟩,
  ⟨"fn:889", "Http.ClientRequest.url", .accessor⟩,
  ⟨"fn:890", "Http.ClientRequest.headers", .accessor⟩,
  ⟨"fn:891", "Http.ClientRequest.body", .accessor⟩,
  ⟨"fn:892", "Http.ClientRequest.timeoutMilliseconds", .accessor⟩,
  ⟨"fn:905", "Http.text", .function⟩,
  ⟨"fn:906", "Http.html", .function⟩,
  ⟨"fn:907", "Http.json", .function⟩,
  ⟨"fn:908", "Http.header", .function⟩,
  ⟨"fn:909", "Http.clientRequest", .function⟩,
  ⟨"fn:910", "Http.get", .function⟩,
  -- Scope
  ⟨"fn:1152", "Scope.endpointMaximumPort", .function⟩,
  ⟨"fn:1156", "stringError", .function⟩,
  -- Test.Property
  ⟨"fn:1004", "Property.shrinkInteger", .function⟩,
  ⟨"fn:1005", "integerSteps", .function⟩,
  ⟨"fn:1006", "integerHalves", .function⟩,
  ⟨"fn:1007", "Property.shrinkFloat", .function⟩,
  ⟨"fn:1008", "floatSteps", .function⟩,
  ⟨"fn:1009", "Property.shrinkBoolean", .function⟩,
  ⟨"fn:1010", "booleanSteps", .function⟩,
  ⟨"fn:1011", "Property.shrinkOption", .function⟩,
  ⟨"fn:1012", "optionSteps", .function⟩,
  ⟨"fn:1013", "Property.shrinkList", .function⟩,
  ⟨"fn:1014", "listShrinkSteps", .function⟩,
  ⟨"fn:1015", "deleteSteps", .function⟩,
  ⟨"fn:1016", "removePart", .function⟩,
  ⟨"fn:1017", "replaceSteps", .function⟩,
  ⟨"fn:1018", "uniqueSteps", .function⟩,
  ⟨"fn:1019", "compareSeen", .function⟩,
  ⟨"fn:1020", "Property.shrinkString", .function⟩,
  ⟨"fn:1021", "characterSteps", .function⟩,
  ⟨"fn:1022", "scalarSteps", .function⟩,
  ⟨"fn:1023", "Property.shrinkStringMap", .function⟩,
  -- UnsignedInteger（旧核の本体を持つ）
  ⟨"fn:451", "UnsignedInteger.fromInteger", .function⟩,
  ⟨"fn:452", "UnsignedInteger.toInteger", .function⟩,
  ⟨"fn:453", "UnsignedInteger.parse", .function⟩,
  ⟨"fn:454", "UnsignedInteger.toString", .function⟩,
  ⟨"fn:455", "UnsignedInteger.toFloat", .function⟩,
  ⟨"fn:456", "UnsignedInteger.toDecimal", .function⟩,
  ⟨"fn:457", "UnsignedInteger.fromDecimal", .function⟩,
  ⟨"fn:458", "UnsignedInteger.absolute", .function⟩,
  ⟨"fn:459", "UnsignedInteger.minimum", .function⟩,
  ⟨"fn:460", "UnsignedInteger.maximum", .function⟩,
  ⟨"fn:461", "UnsignedInteger.floorDivide", .function⟩,
  ⟨"fn:462", "UnsignedInteger.floorModulo", .function⟩,
  ⟨"fn:463", "UnsignedInteger.bitwiseAnd", .function⟩,
  ⟨"fn:464", "UnsignedInteger.bitwiseOr", .function⟩,
  ⟨"fn:465", "UnsignedInteger.bitwiseExclusiveOr", .function⟩,
  ⟨"fn:466", "UnsignedInteger.bitwiseNot", .function⟩,
  ⟨"fn:467", "UnsignedInteger.shiftLeft", .function⟩,
  ⟨"fn:468", "UnsignedInteger.shiftRight", .function⟩,
  -- UnsignedInteger8（旧核の本体を持つ）
  ⟨"fn:388", "UnsignedInteger8.fromInteger", .function⟩,
  ⟨"fn:389", "UnsignedInteger8.toInteger", .function⟩,
  ⟨"fn:390", "UnsignedInteger8.toString", .function⟩,
  ⟨"fn:391", "UnsignedInteger8.bitwiseAnd", .function⟩,
  ⟨"fn:392", "UnsignedInteger8.bitwiseOr", .function⟩,
  ⟨"fn:393", "UnsignedInteger8.bitwiseExclusiveOr", .function⟩,
  ⟨"fn:394", "UnsignedInteger8.bitwiseNot", .function⟩,
  ⟨"fn:395", "UnsignedInteger8.shiftLeft", .function⟩,
  ⟨"fn:396", "UnsignedInteger8.shiftRight", .function⟩]

/-- 旧核の本体を持つ行と核の鍵。 -/
def core : List (String × String) := [
  ("fn:388", "UnsignedInteger8.fromInteger"), ("fn:389", "UnsignedInteger8.toInteger"),
  ("fn:390", "UnsignedInteger8.toString"), ("fn:391", "UnsignedInteger8.bitwiseAnd"),
  ("fn:392", "UnsignedInteger8.bitwiseOr"), ("fn:393", "UnsignedInteger8.bitwiseExclusiveOr"),
  ("fn:394", "UnsignedInteger8.bitwiseNot"), ("fn:395", "UnsignedInteger8.shiftLeft"),
  ("fn:396", "UnsignedInteger8.shiftRight"),
  ("fn:451", "UnsignedInteger.fromInteger"), ("fn:452", "UnsignedInteger.toInteger"),
  ("fn:453", "UnsignedInteger.parse"), ("fn:454", "UnsignedInteger.toString"),
  ("fn:455", "UnsignedInteger.toFloat"), ("fn:456", "UnsignedInteger.toDecimal"),
  ("fn:457", "UnsignedInteger.fromDecimal"), ("fn:458", "UnsignedInteger.absolute"),
  ("fn:459", "UnsignedInteger.minimum"), ("fn:460", "UnsignedInteger.maximum"),
  ("fn:461", "UnsignedInteger.floorDivide"), ("fn:462", "UnsignedInteger.floorModulo"),
  ("fn:463", "UnsignedInteger.bitwiseAnd"), ("fn:464", "UnsignedInteger.bitwiseOr"),
  ("fn:465", "UnsignedInteger.bitwiseExclusiveOr"), ("fn:466", "UnsignedInteger.bitwiseNot"),
  ("fn:467", "UnsignedInteger.shiftLeft"), ("fn:468", "UnsignedInteger.shiftRight")]

/-- 実現するが Lean の判定だけでは受理されない行。 -/
def deferred : List String := []

/-- 束2。実装の行を持たないので、親辞書の位置は 0 である。 -/
def bundle : Bundle := { name := "2", rows, core, parents := 0, deferred }

-- 行の鍵は重複せず、種別ごとの件数は割り当ての表（関数 56・取得 16・メソッド 0・実装 0）と一致する。
#guard (rows.map (·.key)).eraseDups.length == 72
#guard bundle.count .function == 56 && bundle.count .accessor == 16 &&
  bundle.count .method == 0 && bundle.count .implementation == 0
-- 旧核の行は束の関数の行で、核の鍵は標準表の既存の核本体の鍵である。共有の対応表と同じ組であり、
-- 束の行のうち共有の対応表にある行は、すべてこの列にある。
#guard core.length == 27
#guard core.all fun (key, body) =>
  rows.any (fun r => r.key == key && r.kind == .function) &&
    (Benitoite.Release.Refinement.StandardStatic.coreFunctions.lookup body).isSome &&
    coreLinks.lookup key == some body
#guard rows.all fun r => (coreLinks.lookup r.key).isNone || (core.lookup r.key).isSome
-- 受理を待つ行は束の関数の行である。
#guard deferred.all fun key => rows.any fun r => r.key == key && r.kind == .function

end Benitoite.Exchange.StandardBodyBundles.Bundle2

/-! # 標準本体の束3

束3 の対象内の行（List の高階関数と `List.at`、NonEmptyList、Pair、Set の高階関数、Trait の表示の補助と
数値・文字の `Show` の実装）である。
鍵は標準本体の採取資料の入力内の鍵、表示名は同じ採取の定義名である。実装の行はメソッドと同じ束に置く。
束3 の実装は親辞書を持たない。List・Set・Pair・NonEmptyList の 25 行は旧核の本体を持ち、核の鍵と組にする。
検査の手順は `Check.lean` に置く。
（設計書 07-04「Properties proved」）
-/
namespace Benitoite.Exchange.StandardBodyBundles.Bundle3
open Benitoite.Exchange.StandardBodyBundles

/-- 束3 の行。モジュールごとに採取資料の鍵の昇順で並べる。 -/
def rows : List Row := [
  -- List（`List.at` 以外は旧核の本体を持つ）
  ⟨"fn:175", "List.map", .function⟩,
  ⟨"fn:176", "mapFrom", .function⟩,
  ⟨"fn:177", "List.filter", .function⟩,
  ⟨"fn:178", "filterFrom", .function⟩,
  ⟨"fn:179", "List.fold", .function⟩,
  ⟨"fn:180", "foldFrom", .function⟩,
  ⟨"fn:181", "List.forEach", .function⟩,
  ⟨"fn:182", "forEachFrom", .function⟩,
  ⟨"fn:183", "List.any", .function⟩,
  ⟨"fn:184", "anyFrom", .function⟩,
  ⟨"fn:185", "List.all", .function⟩,
  ⟨"fn:186", "allFrom", .function⟩,
  ⟨"fn:187", "List.find", .function⟩,
  ⟨"fn:188", "findFrom", .function⟩,
  ⟨"fn:189", "List.at", .function⟩,
  -- NonEmptyList（`Show[EmptyListError]` 以外は旧核の本体を持つ）
  ⟨"fn:1199", "NonEmptyList.fromList", .function⟩,
  ⟨"fn:1200", "NonEmptyList.toList", .function⟩,
  ⟨"fn:1201", "NonEmptyList.head", .function⟩,
  ⟨"fn:1202", "NonEmptyList.tail", .function⟩,
  ⟨"fn:1203", "NonEmptyList.map", .function⟩,
  ⟨"fn:1204", "Show[EmptyListError].show", .method⟩,
  ⟨"impl:15323", "Show[EmptyListError] supers", .implementation⟩,
  -- Pair（旧核の本体を持つ）
  ⟨"fn:242", "Pair.first", .function⟩,
  ⟨"fn:243", "Pair.second", .function⟩,
  -- Set（旧核の本体を持つ）
  ⟨"fn:217", "Set.map", .function⟩,
  ⟨"fn:218", "Set.filter", .function⟩,
  ⟨"fn:219", "Set.fold", .function⟩,
  ⟨"fn:220", "Set.forEach", .function⟩,
  -- Trait（表示の補助）
  ⟨"fn:666", "limited", .function⟩,
  ⟨"fn:667", "prefix", .function⟩,
  ⟨"fn:668", "quoted", .function⟩,
  ⟨"fn:669", "fitQuoted", .function⟩,
  ⟨"fn:670", "renderStrings", .function⟩,
  ⟨"fn:671", "atQuoted", .function⟩,
  ⟨"fn:672", "atFitQuoted", .function⟩,
  ⟨"fn:673", "atWords", .function⟩,
  ⟨"fn:674", "atWordsLoop", .function⟩,
  ⟨"fn:675", "atBase", .function⟩,
  ⟨"fn:676", "atFailure", .function⟩,
  ⟨"fn:677", "atPath", .function⟩,
  ⟨"fn:678", "atAddress", .function⟩,
  ⟨"fn:679", "atHostTarget", .function⟩,
  ⟨"fn:680", "atHostPattern", .function⟩,
  ⟨"fn:681", "atAtom", .function⟩,
  ⟨"fn:682", "atExpression", .function⟩,
  ⟨"fn:683", "atOriginal", .function⟩,
  ⟨"fn:684", "atTarget", .function⟩,
  ⟨"fn:685", "atSecrets", .function⟩,
  -- Trait（数値・文字の `Show`）
  ⟨"fn:694", "Show[Integer16].show", .method⟩,
  ⟨"fn:695", "Show[Integer32].show", .method⟩,
  ⟨"fn:696", "Show[UnsignedInteger16].show", .method⟩,
  ⟨"fn:697", "Show[UnsignedInteger32].show", .method⟩,
  ⟨"fn:698", "Show[UnsignedInteger64].show", .method⟩,
  ⟨"fn:699", "Show[Float32].show", .method⟩,
  ⟨"fn:700", "Show[Decimal].show", .method⟩,
  ⟨"fn:701", "Show[Byte].show", .method⟩,
  ⟨"fn:702", "Show[Character].show", .method⟩,
  ⟨"fn:703", "Show[String].show", .method⟩,
  ⟨"impl:6619", "Show[Integer16] supers", .implementation⟩,
  ⟨"impl:6632", "Show[Integer32] supers", .implementation⟩,
  ⟨"impl:6645", "Show[UnsignedInteger16] supers", .implementation⟩,
  ⟨"impl:6658", "Show[UnsignedInteger32] supers", .implementation⟩,
  ⟨"impl:6671", "Show[UnsignedInteger64] supers", .implementation⟩,
  ⟨"impl:6684", "Show[Float32] supers", .implementation⟩,
  ⟨"impl:6697", "Show[Decimal] supers", .implementation⟩,
  ⟨"impl:6710", "Show[Byte] supers", .implementation⟩,
  ⟨"impl:6723", "Show[Character] supers", .implementation⟩,
  ⟨"impl:6736", "Show[String] supers", .implementation⟩]

/-- 旧核の本体を持つ行と核の鍵（共有の対応表 `coreLinks` の組）。 -/
def core : List (String × String) := [
  ("fn:175", "%List.map.refined"), ("fn:176", "%List.mapFrom.refined"),
  ("fn:177", "%List.filter.refined"), ("fn:178", "%List.filterFrom.refined"),
  ("fn:179", "List.fold"), ("fn:180", "List.foldFrom"), ("fn:181", "List.forEach"),
  ("fn:182", "List.forEachFrom"), ("fn:183", "List.any"), ("fn:184", "List.anyFrom"),
  ("fn:185", "List.all"), ("fn:186", "List.allFrom"), ("fn:187", "List.find"),
  ("fn:188", "List.findFrom"),
  ("fn:1199", "NonEmptyList.fromList"), ("fn:1200", "NonEmptyList.toList"),
  ("fn:1201", "NonEmptyList.head"), ("fn:1202", "NonEmptyList.tail"),
  ("fn:1203", "%NonEmptyList.map.refined"),
  ("fn:242", "Pair.first"), ("fn:243", "Pair.second"),
  ("fn:217", "%Set.map.refined"), ("fn:218", "%Set.filter.refined"),
  ("fn:219", "Set.fold"), ("fn:220", "Set.forEach")]

/-- 固定証明書を用いた検査で受理を待つ行。 -/
def deferred : List String := []

/-- 束3。束の実装は親辞書を持たない。 -/
def bundle : Bundle := { name := "3", rows, core, parents := 0, deferred }

-- 行の鍵は重複せず、種別ごとの件数は割り当ての表（関数 46・取得 0・メソッド 11・実装 11）と一致する。
#guard (rows.map (·.key)).eraseDups.length == 68
#guard bundle.count .function == 46 && bundle.count .accessor == 0 &&
  bundle.count .method == 11 && bundle.count .implementation == 11
-- 旧核の行は束の関数の行で、核の鍵は標準表の既存の核本体の鍵である。共有の対応表と同じ組であり、
-- 束の行のうち共有の対応表にある行は、すべてこの列にある。
#guard core.length == 25 && (core.map Prod.fst).eraseDups.length == 25
#guard core.all fun (key, body) =>
  rows.any (fun r => r.key == key && r.kind == .function) &&
    (Benitoite.Release.Refinement.StandardStatic.coreFunctions.lookup body).isSome &&
    coreLinks.lookup key == some body
#guard rows.all fun r => (coreLinks.lookup r.key).isNone || (core.lookup r.key).isSome
-- 受理を待つ行は束の関数の行である。
#guard deferred.all fun key => rows.any fun r => r.key == key && r.kind == .function

end Benitoite.Exchange.StandardBodyBundles.Bundle3

/-! # 標準本体の束4

束4 の対象内の行（Log の `ToLogValue` の実装、Option、Range の検査と取得、Time の取得、Trait の `Show`・`Order` の実装の一部）
である。鍵は標準本体の採取資料の入力内の鍵、表示名は同じ採取の定義名である。実装の行はメソッドと同じ束に置き、
束の実装は親辞書を持たない。Range の 20 行は旧核の本体を持ち、核の鍵と組にする。検査の手順は `Check.lean` に置く。
（設計書 07-04「Properties proved」）
-/
namespace Benitoite.Exchange.StandardBodyBundles.Bundle4
open Benitoite.Exchange.StandardBodyBundles

/-- 束4 の行。モジュールごとに採取資料の鍵の昇順で並べ、実装の行はメソッドの後に置く。 -/
def rows : List Row := [
  -- Log
  ⟨"fn:528", "ToLogValue[Integer].toLogValue", .method⟩,
  ⟨"fn:529", "ToLogValue[UnsignedInteger64].toLogValue", .method⟩,
  ⟨"fn:530", "ToLogValue[Float].toLogValue", .method⟩,
  ⟨"fn:531", "ToLogValue[Integer8].toLogValue", .method⟩,
  ⟨"fn:532", "ToLogValue[Integer16].toLogValue", .method⟩,
  ⟨"fn:533", "ToLogValue[Integer32].toLogValue", .method⟩,
  ⟨"fn:534", "ToLogValue[Byte].toLogValue", .method⟩,
  ⟨"fn:535", "ToLogValue[UnsignedInteger16].toLogValue", .method⟩,
  ⟨"fn:536", "ToLogValue[UnsignedInteger32].toLogValue", .method⟩,
  ⟨"fn:537", "ToLogValue[Float32].toLogValue", .method⟩,
  ⟨"impl:4538", "ToLogValue[Integer] supers", .implementation⟩,
  ⟨"impl:4551", "ToLogValue[UnsignedInteger64] supers", .implementation⟩,
  ⟨"impl:4564", "ToLogValue[Float] supers", .implementation⟩,
  ⟨"impl:4579", "ToLogValue[Integer8] supers", .implementation⟩,
  ⟨"impl:4594", "ToLogValue[Integer16] supers", .implementation⟩,
  ⟨"impl:4609", "ToLogValue[Integer32] supers", .implementation⟩,
  ⟨"impl:4624", "ToLogValue[Byte] supers", .implementation⟩,
  ⟨"impl:4639", "ToLogValue[UnsignedInteger16] supers", .implementation⟩,
  ⟨"impl:4654", "ToLogValue[UnsignedInteger32] supers", .implementation⟩,
  ⟨"impl:4669", "ToLogValue[Float32] supers", .implementation⟩,
  -- Option
  ⟨"fn:224", "Option.map", .function⟩,
  ⟨"fn:225", "Option.andThen", .function⟩,
  ⟨"fn:226", "Option.unwrapOr", .function⟩,
  ⟨"fn:227", "Option.isSome", .function⟩,
  ⟨"fn:228", "Option.isNone", .function⟩,
  ⟨"fn:229", "Option.okOr", .function⟩,
  -- Range（旧核の本体を持つ）
  ⟨"fn:1158", "Range.CheckedInteger.minimum", .accessor⟩,
  ⟨"fn:1159", "Range.CheckedInteger.maximum", .accessor⟩,
  ⟨"fn:1160", "Range.CheckedInteger.value", .accessor⟩,
  ⟨"fn:1164", "Range.checkInteger", .function⟩,
  ⟨"fn:1165", "Range.minimum", .function⟩,
  ⟨"fn:1166", "Range.maximum", .function⟩,
  ⟨"fn:1167", "Range.value", .function⟩,
  ⟨"fn:1170", "Range.CheckedLength.minimum", .accessor⟩,
  ⟨"fn:1171", "Range.CheckedLength.maximum", .accessor⟩,
  ⟨"fn:1172", "Range.CheckedLength.length", .accessor⟩,
  ⟨"fn:1173", "Range.CheckedLength.values", .accessor⟩,
  ⟨"fn:1177", "Range.checkLength", .function⟩,
  ⟨"fn:1178", "Range.lengthMinimum", .function⟩,
  ⟨"fn:1179", "Range.lengthMaximum", .function⟩,
  ⟨"fn:1180", "Range.checkedLength", .function⟩,
  ⟨"fn:1181", "Range.lengthValues", .function⟩,
  ⟨"fn:1183", "Range.CheckedIndex.values", .accessor⟩,
  ⟨"fn:1184", "Range.CheckedIndex.index", .accessor⟩,
  ⟨"fn:1185", "Range.CheckedIndex.element", .accessor⟩,
  ⟨"fn:1188", "Range.checkIndex", .function⟩,
  -- Time
  ⟨"fn:761", "Time.Instant.unixNanoseconds", .accessor⟩,
  ⟨"fn:763", "Time.DateTime.year", .accessor⟩,
  ⟨"fn:764", "Time.DateTime.month", .accessor⟩,
  ⟨"fn:765", "Time.DateTime.day", .accessor⟩,
  ⟨"fn:766", "Time.DateTime.hour", .accessor⟩,
  ⟨"fn:767", "Time.DateTime.minute", .accessor⟩,
  ⟨"fn:768", "Time.DateTime.second", .accessor⟩,
  ⟨"fn:769", "Time.DateTime.nanosecond", .accessor⟩,
  ⟨"fn:770", "Time.DateTime.offsetMinutes", .accessor⟩,
  -- Trait
  ⟨"fn:704", "Show[Boolean].show", .method⟩,
  ⟨"fn:705", "Show[Unit].show", .method⟩,
  ⟨"fn:706", "Show[List[T]].show", .method⟩,
  ⟨"fn:707", "Show[Option[T]].show", .method⟩,
  ⟨"fn:708", "Show[Pair[A, B]].show", .method⟩,
  ⟨"fn:709", "Show[Triple[A, B, C]].show", .method⟩,
  ⟨"fn:710", "Order[Integer].compare", .method⟩,
  ⟨"fn:711", "Order[Float].compare", .method⟩,
  ⟨"fn:712", "Order[Integer8].compare", .method⟩,
  ⟨"fn:713", "Order[Integer16].compare", .method⟩,
  ⟨"impl:6752", "Show[Boolean] supers", .implementation⟩,
  ⟨"impl:6763", "Show[Unit] supers", .implementation⟩,
  ⟨"impl:6797", "Show[List[T]] supers", .implementation⟩,
  ⟨"impl:6828", "Show[Option[T]] supers", .implementation⟩,
  ⟨"impl:6864", "Show[Pair[A, B]] supers", .implementation⟩,
  ⟨"impl:6911", "Show[Triple[A, B, C]] supers", .implementation⟩,
  ⟨"impl:6937", "Order[Integer] supers", .implementation⟩,
  ⟨"impl:6984", "Order[Float] supers", .implementation⟩,
  ⟨"impl:7010", "Order[Integer8] supers", .implementation⟩,
  ⟨"impl:7036", "Order[Integer16] supers", .implementation⟩]

/-- 旧核の本体を持つ行と核の鍵（旧核の b016・b020・b025、b092〜b098、b117〜b126）。精密と通常の両方を持つ行は、
共有の対応表と同じく精密側の鍵を使う。 -/
def core : List (String × String) := [
  ("fn:1158", "Benitoite.Range.CheckedInteger.minimum"),
  ("fn:1159", "Benitoite.Range.CheckedInteger.maximum"),
  ("fn:1160", "Benitoite.Range.CheckedInteger.value"),
  ("fn:1164", "Range.checkInteger"),
  ("fn:1165", "%Range.minimum.refined"),
  ("fn:1166", "%Range.maximum.refined"),
  ("fn:1167", "%Range.value.refined"),
  ("fn:1170", "Benitoite.Range.CheckedLength.minimum"),
  ("fn:1171", "Benitoite.Range.CheckedLength.maximum"),
  ("fn:1172", "Benitoite.Range.CheckedLength.length"),
  ("fn:1173", "Benitoite.Range.CheckedLength.values"),
  ("fn:1177", "Range.checkLength"),
  ("fn:1178", "%Range.lengthMinimum.refined"),
  ("fn:1179", "%Range.lengthMaximum.refined"),
  ("fn:1180", "%Range.checkedLength.refined"),
  ("fn:1181", "%Range.lengthValues.refined"),
  ("fn:1183", "Benitoite.Range.CheckedIndex.values"),
  ("fn:1184", "Benitoite.Range.CheckedIndex.index"),
  ("fn:1185", "Benitoite.Range.CheckedIndex.element"),
  ("fn:1188", "Range.checkIndex")]

/-- 固定証明書を用いた検査で受理を待つ行。 -/
def deferred : List String := []

/-- 束4。束の実装はどれも親辞書を持たない。 -/
def bundle : Bundle := { name := "4", rows, core, parents := 0, deferred }

-- 行の鍵は重複せず、種別ごとの件数は割り当ての表（関数 16・取得 19・メソッド 20・実装 20）と一致する。
#guard (rows.map (·.key)).eraseDups.length == 75
#guard bundle.count .function == 16 && bundle.count .accessor == 19 &&
  bundle.count .method == 20 && bundle.count .implementation == 20
-- 旧核の行は束の関数か取得の行で、核の鍵は標準表の既存の核本体の鍵である。共有の対応表と同じ組であり、
-- 束の行のうち共有の対応表にある行は、すべてこの列にある。
#guard core.all fun (key, body) =>
  rows.any (fun r => r.key == key && (r.kind == .function || r.kind == .accessor)) &&
    (Benitoite.Release.Refinement.StandardStatic.coreFunctions.lookup body).isSome &&
    coreLinks.lookup key == some body
#guard rows.all fun r => (coreLinks.lookup r.key).isNone || (core.lookup r.key).isSome
-- 受理を待つ行は束の関数の行で、旧核の本体を持つ。
#guard deferred.all fun key => rows.any fun r => r.key == key && r.kind == .function
#guard deferred.all fun key => (core.lookup key).isSome

end Benitoite.Exchange.StandardBodyBundles.Bundle4

/-! # 標準本体の束5

束5 の対象内の行（Integer64、Json.Codec の一部、Regex の一部、Test.Property の一部、Triple）である。
鍵は標準本体の採取資料の入力内の鍵、表示名は同じ採取の定義名である。実装の行はメソッドと親辞書を同じ束に置く。
Integer64 の 15 行は旧核の本体を持ち、核の鍵と組にする。検査の手順は `Check.lean` に置く。
（設計書 07-04「Properties proved」）
-/
namespace Benitoite.Exchange.StandardBodyBundles.Bundle5
open Benitoite.Exchange.StandardBodyBundles

/-- 束5 の行。モジュールごとに採取資料の鍵の昇順で並べる。 -/
def rows : List Row := [
  -- Integer64（旧核の本体を持つ）
  ⟨"fn:372", "Integer64.toString", .function⟩,
  ⟨"fn:373", "Integer64.parse", .function⟩,
  ⟨"fn:374", "Integer64.toFloat", .function⟩,
  ⟨"fn:375", "Integer64.floorDivide", .function⟩,
  ⟨"fn:376", "Integer64.floorModulo", .function⟩,
  ⟨"fn:377", "Integer64.absolute", .function⟩,
  ⟨"fn:378", "Integer64.minimum", .function⟩,
  ⟨"fn:379", "Integer64.maximum", .function⟩,
  ⟨"fn:380", "Integer64.bitwiseAnd", .function⟩,
  ⟨"fn:381", "Integer64.bitwiseOr", .function⟩,
  ⟨"fn:382", "Integer64.bitwiseExclusiveOr", .function⟩,
  ⟨"fn:383", "Integer64.bitwiseNot", .function⟩,
  ⟨"fn:384", "Integer64.shiftLeft", .function⟩,
  ⟨"fn:385", "Integer64.shiftRight", .function⟩,
  ⟨"fn:386", "Integer64.shiftRightUnsigned", .function⟩,
  -- Json.Codec
  ⟨"fn:940", "finite", .function⟩,
  ⟨"fn:941", "Codec.encodeOption", .function⟩,
  ⟨"fn:942", "Codec.decodeOption", .function⟩,
  ⟨"fn:943", "Codec.encodeList", .function⟩,
  ⟨"fn:944", "Codec.decodeList", .function⟩,
  ⟨"fn:945", "convertList", .function⟩,
  ⟨"fn:946", "Codec.encodeMap", .function⟩,
  ⟨"fn:947", "Codec.decodeMap", .function⟩,
  ⟨"fn:948", "convertMap", .function⟩,
  ⟨"fn:949", "Show[ConversionError].show", .method⟩,
  ⟨"fn:950", "some", .function⟩,
  ⟨"fn:951", "array", .function⟩,
  ⟨"fn:952", "object", .function⟩,
  ⟨"impl:10916", "Show[ConversionError] supers", .implementation⟩,
  -- Regex
  ⟨"fn:832", "Regex.findAll", .function⟩,
  ⟨"fn:839", "Regex.replaceAll", .function⟩,
  ⟨"fn:840", "Regex.split", .function⟩,
  ⟨"fn:841", "Regex.replaceAllWith", .function⟩,
  ⟨"fn:845", "findAllFrom", .function⟩,
  ⟨"fn:846", "splitFrom", .function⟩,
  ⟨"fn:847", "replaceAllFrom", .function⟩,
  ⟨"fn:848", "replaceFrom", .function⟩,
  ⟨"fn:849", "appendPart", .function⟩,
  ⟨"fn:850", "finishParts", .function⟩,
  ⟨"fn:851", "sliceOrEmpty", .function⟩,
  -- Test.Property
  ⟨"fn:1024", "mapShrinker", .function⟩,
  ⟨"fn:1025", "mapShrinkSteps", .function⟩,
  ⟨"fn:1026", "deleteMapSteps", .function⟩,
  ⟨"fn:1027", "replaceMapSteps", .function⟩,
  ⟨"fn:1028", "Property.check", .function⟩,
  ⟨"fn:1029", "trials", .function⟩,
  ⟨"fn:1030", "reduce", .function⟩,
  ⟨"fn:1031", "budgetReached", .function⟩,
  ⟨"fn:1032", "advance", .function⟩,
  ⟨"fn:1033", "tryCandidates", .function⟩,
  ⟨"fn:1034", "Property.formatFailure", .function⟩,
  -- Triple
  ⟨"fn:246", "Triple.first", .function⟩,
  ⟨"fn:247", "Triple.second", .function⟩,
  ⟨"fn:248", "Triple.third", .function⟩]

/-- 旧核の本体を持つ行と核の鍵（旧核の b034〜b048）。 -/
def core : List (String × String) := [
  ("fn:372", "Integer64.toString"), ("fn:373", "Integer64.parse"), ("fn:374", "Integer64.toFloat"),
  ("fn:375", "Integer64.floorDivide"), ("fn:376", "Integer64.floorModulo"), ("fn:377", "Integer64.absolute"),
  ("fn:378", "Integer64.minimum"), ("fn:379", "Integer64.maximum"), ("fn:380", "Integer64.bitwiseAnd"),
  ("fn:381", "Integer64.bitwiseOr"), ("fn:382", "Integer64.bitwiseExclusiveOr"), ("fn:383", "Integer64.bitwiseNot"),
  ("fn:384", "Integer64.shiftLeft"), ("fn:385", "Integer64.shiftRight"),
  ("fn:386", "Integer64.shiftRightUnsigned")]

/-- 実現するが Lean の判定だけでは受理されない行。 -/
def deferred : List String := []

/-- 束5。親辞書の位置は 0 である（`Show[ConversionError]` は親を持たない）。 -/
def bundle : Bundle := { name := "5", rows, core, parents := 0, deferred }

-- 行の鍵は重複せず、種別ごとの件数は割り当ての表（関数 52・取得 0・メソッド 1・実装 1）と一致する。
#guard (rows.map (·.key)).eraseDups.length == 54
#guard bundle.count .function == 52 && bundle.count .accessor == 0 &&
  bundle.count .method == 1 && bundle.count .implementation == 1
-- 旧核の行は束の関数の行で、核の鍵は標準表の既存の核本体の鍵である。共有の対応表と同じ組であり、
-- 束の行のうち共有の対応表にある行は、すべてこの列にある。
#guard core.all fun (key, body) =>
  rows.any (fun r => r.key == key && r.kind == .function) &&
    (Benitoite.Release.Refinement.StandardStatic.coreFunctions.lookup body).isSome &&
    coreLinks.lookup key == some body
#guard rows.all fun r => (coreLinks.lookup r.key).isNone || (core.lookup r.key).isSome
-- 受理を待つ行は束の関数の行である。
#guard deferred.all fun key => rows.any fun r => r.key == key && r.kind == .function

end Benitoite.Exchange.StandardBodyBundles.Bundle5

/-! # 標準本体の束6

束6 の対象内の行（Map、Result、Scope の一部、Trait の Show・Order の実装と List・Option の補助）である。
鍵は標準本体の採取資料の入力内の鍵、表示名は同じ採取の定義名である。実装の行はメソッドと親辞書を同じ束に置く。
Map の 4 行は旧核の本体を持ち、核の鍵と組にする。検査の手順は `Check.lean` に置く。
（設計書 07-04「Properties proved」）
-/
namespace Benitoite.Exchange.StandardBodyBundles.Bundle6
open Benitoite.Exchange.StandardBodyBundles

/-- 束6 の行。モジュールごとに採取資料の鍵の昇順で並べる。 -/
def rows : List Row := [
  -- Map（旧核の本体を持つ）
  ⟨"fn:202", "Map.map", .function⟩,
  ⟨"fn:203", "Map.filter", .function⟩,
  ⟨"fn:204", "Map.fold", .function⟩,
  ⟨"fn:205", "Map.forEach", .function⟩,
  -- Result
  ⟨"fn:233", "Result.map", .function⟩,
  ⟨"fn:234", "Result.mapError", .function⟩,
  ⟨"fn:235", "Result.andThen", .function⟩,
  ⟨"fn:236", "Result.unwrapOr", .function⟩,
  ⟨"fn:237", "Result.isOk", .function⟩,
  ⟨"fn:238", "Result.isError", .function⟩,
  ⟨"fn:239", "Result.ok", .function⟩,
  -- Scope
  ⟨"fn:1106", "Scope.CIDR.family", .accessor⟩,
  ⟨"fn:1107", "Scope.CIDR.network", .accessor⟩,
  ⟨"fn:1108", "Scope.CIDR.prefixLength", .accessor⟩,
  ⟨"fn:1119", "Scope.PortRange.minimum", .accessor⟩,
  ⟨"fn:1120", "Scope.PortRange.maximum", .accessor⟩,
  ⟨"fn:1122", "Scope.Endpoint.host", .accessor⟩,
  ⟨"fn:1123", "Scope.Endpoint.port", .accessor⟩,
  ⟨"fn:1125", "Scope.EndpointPattern.host", .accessor⟩,
  ⟨"fn:1126", "Scope.EndpointPattern.ports", .accessor⟩,
  ⟨"fn:1137", "Scope.checkHost", .function⟩,
  ⟨"fn:1138", "Scope.checkPath", .function⟩,
  ⟨"fn:1143", "Scope.checkEndpoint", .function⟩,
  ⟨"fn:1144", "Scope.host", .function⟩,
  ⟨"fn:1145", "Scope.hostPattern", .function⟩,
  ⟨"fn:1146", "Scope.path", .function⟩,
  ⟨"fn:1147", "Scope.pathPattern", .function⟩,
  ⟨"fn:1148", "Scope.endpointHost", .function⟩,
  ⟨"fn:1149", "Scope.endpointHostPattern", .function⟩,
  ⟨"fn:1150", "Scope.endpointPort", .function⟩,
  ⟨"fn:1151", "Scope.endpointMinimumPort", .function⟩,
  -- Trait（Show の実装 6 件と、List・Option の実装の補助）
  ⟨"fn:686", "atAtoms", .function⟩,
  ⟨"fn:687", "renderAt", .function⟩,
  ⟨"fn:688", "Show[ScopeError].show", .method⟩,
  ⟨"fn:689", "Show[IOError].show", .method⟩,
  ⟨"fn:690", "Show[NetworkError].show", .method⟩,
  ⟨"fn:691", "Show[Integer].show", .method⟩,
  ⟨"fn:692", "Show[Float].show", .method⟩,
  ⟨"fn:693", "Show[Integer8].show", .method⟩,
  ⟨"fn:726", "compareListsFrom", .function⟩,
  ⟨"fn:743", "applyFrom", .function⟩,
  ⟨"fn:745", "flatMapFrom", .function⟩,
  ⟨"fn:748", "traverseFrom", .function⟩,
  ⟨"fn:759", "appendToList", .function⟩,
  ⟨"impl:6541", "Show[ScopeError] supers", .implementation⟩,
  ⟨"impl:6554", "Show[IOError] supers", .implementation⟩,
  ⟨"impl:6567", "Show[NetworkError] supers", .implementation⟩,
  ⟨"impl:6580", "Show[Integer] supers", .implementation⟩,
  ⟨"impl:6593", "Show[Float] supers", .implementation⟩,
  ⟨"impl:6606", "Show[Integer8] supers", .implementation⟩,
  -- Trait（Order の実装 10 件）
  ⟨"fn:714", "Order[Integer32].compare", .method⟩,
  ⟨"fn:715", "Order[UnsignedInteger16].compare", .method⟩,
  ⟨"fn:716", "Order[UnsignedInteger32].compare", .method⟩,
  ⟨"fn:717", "Order[UnsignedInteger64].compare", .method⟩,
  ⟨"fn:718", "Order[Float32].compare", .method⟩,
  ⟨"fn:719", "Order[Decimal].compare", .method⟩,
  ⟨"fn:720", "Order[Byte].compare", .method⟩,
  ⟨"fn:721", "Order[Character].compare", .method⟩,
  ⟨"fn:722", "Order[String].compare", .method⟩,
  ⟨"fn:723", "Order[Boolean].compare", .method⟩,
  ⟨"impl:7062", "Order[Integer32] supers", .implementation⟩,
  ⟨"impl:7088", "Order[UnsignedInteger16] supers", .implementation⟩,
  ⟨"impl:7114", "Order[UnsignedInteger32] supers", .implementation⟩,
  ⟨"impl:7140", "Order[UnsignedInteger64] supers", .implementation⟩,
  ⟨"impl:7187", "Order[Float32] supers", .implementation⟩,
  ⟨"impl:7213", "Order[Decimal] supers", .implementation⟩,
  ⟨"impl:7239", "Order[Byte] supers", .implementation⟩,
  ⟨"impl:7265", "Order[Character] supers", .implementation⟩,
  ⟨"impl:7291", "Order[String] supers", .implementation⟩,
  ⟨"impl:7315", "Order[Boolean] supers", .implementation⟩]

/-- 旧核の本体を持つ行と核の鍵（旧核の b108・b109・b010・b011）。精密と通常の両方を持つ行は精密側の鍵を引く。 -/
def core : List (String × String) := [
  ("fn:202", "%Map.map.refined"), ("fn:203", "%Map.filter.refined"), ("fn:204", "Map.fold"),
  ("fn:205", "Map.forEach")]

/-- 固定証明書を用いた検査で受理を待つ行。 -/
def deferred : List String := []

/-- 束6。親辞書の位置は 0 である（束の Show・Order の実装は親を持たない）。 -/
def bundle : Bundle := { name := "6", rows, core, parents := 0, deferred }

-- 行の鍵は重複せず、種別ごとの件数は割り当ての表（関数 29・取得 9・メソッド 16・実装 16）と一致する。
#guard (rows.map (·.key)).eraseDups.length == 70
#guard bundle.count .function == 29 && bundle.count .accessor == 9 &&
  bundle.count .method == 16 && bundle.count .implementation == 16
-- 旧核の行は束の関数の行で、核の鍵は標準表の既存の核本体の鍵である。共有の対応表と同じ組であり、
-- 束の行のうち共有の対応表にある行は、すべてこの列にある。
#guard core.all fun (key, body) =>
  rows.any (fun r => r.key == key && r.kind == .function) &&
    (Benitoite.Release.Refinement.StandardStatic.coreFunctions.lookup body).isSome &&
    coreLinks.lookup key == some body
#guard rows.all fun r => (coreLinks.lookup r.key).isNone || (core.lookup r.key).isSome
-- 受理を待つ行は束の関数の行である。
#guard deferred.all fun key => rows.any fun r => r.key == key && r.kind == .function

end Benitoite.Exchange.StandardBodyBundles.Bundle6

/-! # 標準本体の束7

束7の行は Csv の取得と表示、IO.Process と Json.Codec の一部、SourceLocation の取得、Test.Property の一部、
Trait の Order・Semigroup・Monoid・Functor の一部である。
鍵と表示名は標準本体の採取資料から取る。実装の行はそのメソッドと同じ束に置く。
検査の手順は `Check.lean` に置く。
（設計書 07-04「Properties proved」）
-/
namespace Benitoite.Exchange.StandardBodyBundles.Bundle7
open Benitoite.Exchange.StandardBodyBundles

/-- 束7の行。モジュールごとに入力内の鍵の番号順に並べ、実装の行はメソッドの後に置く。 -/
def rows : List Row := [
  -- Csv
  ⟨"fn:853", "Csv.ParseError.line", .accessor⟩,
  ⟨"fn:854", "Csv.ParseError.message", .accessor⟩,
  ⟨"fn:860", "Show[ParseError].show", .method⟩,
  ⟨"impl:9551", "Show[ParseError] supers", .implementation⟩,
  -- String
  ⟨"fn:153", "String.PatternError.position", .accessor⟩,
  ⟨"fn:154", "String.PatternError.reason", .accessor⟩,
  ⟨"fn:155", "String.parsePattern", .function⟩,
  ⟨"fn:157", "patternError", .function⟩,
  -- IO.Process
  ⟨"fn:624", "Process.Command.program", .accessor⟩,
  ⟨"fn:625", "Process.Command.arguments", .accessor⟩,
  ⟨"fn:626", "Process.Command.workingDirectory", .accessor⟩,
  ⟨"fn:627", "Process.Command.environment", .accessor⟩,
  ⟨"fn:628", "Process.Command.input", .accessor⟩,
  ⟨"fn:630", "Process.Output.exitCode", .accessor⟩,
  ⟨"fn:631", "Process.Output.standardOutput", .accessor⟩,
  ⟨"fn:632", "Process.Output.standardError", .accessor⟩,
  ⟨"fn:633", "Process.command", .function⟩,
  -- Json.Codec
  ⟨"fn:920", "Codec.ConversionError.path", .accessor⟩,
  ⟨"fn:921", "Codec.ConversionError.expected", .accessor⟩,
  ⟨"fn:922", "Codec.ConversionError.found", .accessor⟩,
  ⟨"fn:923", "Codec.ConversionError.reason", .accessor⟩,
  ⟨"fn:924", "Codec.kind", .function⟩,
  ⟨"fn:925", "Codec.error", .function⟩,
  ⟨"fn:926", "Codec.prepend", .function⟩,
  ⟨"fn:927", "Codec.decodeObject", .function⟩,
  ⟨"fn:928", "Codec.decodeField", .function⟩,
  ⟨"fn:929", "Codec.missing", .function⟩,
  ⟨"fn:930", "Codec.rejectExtra", .function⟩,
  ⟨"fn:931", "rejectExtraFrom", .function⟩,
  ⟨"fn:932", "Codec.encodeString", .function⟩,
  ⟨"fn:933", "Codec.decodeString", .function⟩,
  ⟨"fn:934", "Codec.encodeBoolean", .function⟩,
  ⟨"fn:935", "Codec.decodeBoolean", .function⟩,
  ⟨"fn:936", "Codec.encodeInteger", .function⟩,
  ⟨"fn:937", "Codec.decodeInteger", .function⟩,
  ⟨"fn:938", "Codec.encodeFloat", .function⟩,
  ⟨"fn:939", "Codec.decodeFloat", .function⟩,
  -- SourceLocation
  ⟨"fn:498", "SourceLocation.Location.file", .accessor⟩,
  ⟨"fn:499", "SourceLocation.Location.line", .accessor⟩,
  ⟨"fn:500", "SourceLocation.Location.column", .accessor⟩,
  -- Test.Property
  ⟨"fn:954", "Property.Gen.run", .accessor⟩,
  ⟨"fn:956", "Property.Shrinker.candidates", .accessor⟩,
  ⟨"fn:961", "Property.mapSteps", .function⟩,
  ⟨"fn:962", "Property.appendSteps", .function⟩,
  ⟨"fn:963", "refineSteps", .function⟩,
  ⟨"fn:964", "Property.refineShrinker", .function⟩,
  ⟨"fn:966", "Property.Config.seed", .accessor⟩,
  ⟨"fn:967", "Property.Config.trials", .accessor⟩,
  ⟨"fn:968", "Property.Config.size", .accessor⟩,
  ⟨"fn:969", "Property.Config.maxShrinks", .accessor⟩,
  ⟨"fn:970", "Property.Config.maxShrinkWork", .accessor⟩,
  ⟨"fn:972", "Property.Counterexample.config", .accessor⟩,
  ⟨"fn:973", "Property.Counterexample.trial", .accessor⟩,
  ⟨"fn:974", "Property.Counterexample.original", .accessor⟩,
  ⟨"fn:975", "Property.Counterexample.reduced", .accessor⟩,
  ⟨"fn:976", "Property.Counterexample.originalMessage", .accessor⟩,
  ⟨"fn:977", "Property.Counterexample.message", .accessor⟩,
  ⟨"fn:978", "Property.Counterexample.shrinks", .accessor⟩,
  ⟨"fn:979", "Property.Counterexample.shrinkWork", .accessor⟩,
  ⟨"fn:980", "Property.Counterexample.limitReached", .accessor⟩,
  -- Trait
  ⟨"fn:724", "Order[Unit].compare", .method⟩,
  ⟨"fn:725", "Order[List[T]].compare", .method⟩,
  ⟨"fn:727", "Order[Option[T]].compare", .method⟩,
  ⟨"fn:728", "Order[Pair[A, B]].compare", .method⟩,
  ⟨"fn:729", "Order[Triple[A, B, C]].compare", .method⟩,
  ⟨"fn:730", "Semigroup[String].combine", .method⟩,
  ⟨"fn:731", "Monoid[String].empty", .method⟩,
  ⟨"fn:732", "Semigroup[List[T]].combine", .method⟩,
  ⟨"fn:733", "Monoid[List[T]].empty", .method⟩,
  ⟨"fn:734", "Functor[Option].map", .method⟩,
  ⟨"impl:7328", "Order[Unit] supers", .implementation⟩,
  ⟨"impl:7350", "Order[List[T]] supers", .implementation⟩,
  ⟨"impl:7474", "Order[Option[T]] supers", .implementation⟩,
  ⟨"impl:7522", "Order[Pair[A, B]] supers", .implementation⟩,
  ⟨"impl:7589", "Order[Triple[A, B, C]] supers", .implementation⟩,
  ⟨"impl:7604", "Semigroup[String] supers", .implementation⟩,
  ⟨"impl:7613", "Monoid[String] supers", .implementation⟩,
  ⟨"impl:7634", "Semigroup[List[T]] supers", .implementation⟩,
  ⟨"impl:7646", "Monoid[List[T]] supers", .implementation⟩,
  ⟨"impl:7671", "Functor[Option] supers", .implementation⟩]

/-- 束7 には旧核の本体を持つ行がない。 -/
def core : List (String × String) := []

/-- 局所検査では `rejectExtraFrom` の条件分岐の真偽両枝に証明書を添える。
`Codec.rejectExtra` が呼ぶ本体を含めて実入口で検査し、受理待ちの行はない。 -/
def deferred : List String := []

/-- 束7。親辞書の位置は 2 件である。 -/
def bundle : Bundle := { name := "7", rows, core, parents := 2, deferred }

-- 行の鍵は重複せず、種別ごとの件数は L.06g の割り当て表と一致する。
#guard (rows.map (·.key)).eraseDups.length == 80
#guard bundle.count .function == 23 && bundle.count .accessor == 35 &&
  bundle.count .method == 11 && bundle.count .implementation == 11
#guard core.isEmpty && rows.all (fun r => (coreLinks.lookup r.key).isNone)
#guard deferred == (rows.map (·.key)).filter deferred.contains

end Benitoite.Exchange.StandardBodyBundles.Bundle7

/-! # 標準本体の束8

束8の行は Log・Range・Refinement・Scope の一部、Trait の Result の実装と Map・Set の Show・Semigroup・Monoid の実装である。
鍵と表示名は標準本体の採取資料から取る。実装の行はそのメソッドと同じ束に置く。
検査の手順は `Check.lean` に置く。
（設計書 07-04「Properties proved」）
-/
namespace Benitoite.Exchange.StandardBodyBundles.Bundle8
open Benitoite.Exchange.StandardBodyBundles

/-- 束8の行。モジュールごとに入力内の鍵の番号順に並べ、実装の行はメソッドの後に置く。 -/
def rows : List Row := [
  -- Log
  ⟨"fn:514", "Log.Attribute.key", .accessor⟩,
  ⟨"fn:515", "Log.Attribute.value", .accessor⟩,
  ⟨"fn:517", "Log.Record.level", .accessor⟩,
  ⟨"fn:518", "Log.Record.message", .accessor⟩,
  ⟨"fn:519", "Log.Record.attributes", .accessor⟩,
  ⟨"fn:520", "Log.Record.location", .accessor⟩,
  ⟨"fn:526", "ToLogValue[String].toLogValue", .method⟩,
  ⟨"fn:527", "ToLogValue[Boolean].toLogValue", .method⟩,
  ⟨"fn:538", "Log.attribute", .function⟩,
  ⟨"fn:539", "Log.debug", .function⟩,
  ⟨"fn:540", "Log.info", .function⟩,
  ⟨"fn:541", "Log.warn", .function⟩,
  ⟨"fn:542", "Log.error", .function⟩,
  ⟨"fn:543", "rank", .function⟩,
  ⟨"fn:545", "Log.withAttributes", .function⟩,
  ⟨"fn:546", "Log.withTextLogger", .function⟩,
  ⟨"fn:547", "Log.withSinks", .function⟩,
  ⟨"impl:4512", "ToLogValue[String] supers", .implementation⟩,
  ⟨"impl:4525", "ToLogValue[Boolean] supers", .implementation⟩,
  -- Range
  ⟨"fn:1168", "Show[RangeError].show", .method⟩,
  ⟨"fn:1189", "Range.indexValue", .function⟩,
  ⟨"fn:1190", "Range.indexValues", .function⟩,
  ⟨"fn:1191", "Range.get", .function⟩,
  ⟨"fn:1193", "Range.getFrom", .function⟩,
  ⟨"fn:1194", "Show[LengthError].show", .method⟩,
  ⟨"fn:1195", "Show[IndexError].show", .method⟩,
  ⟨"impl:14640", "Show[RangeError] supers", .implementation⟩,
  ⟨"impl:15135", "Show[LengthError] supers", .implementation⟩,
  ⟨"impl:15155", "Show[IndexError] supers", .implementation⟩,
  -- Refinement
  ⟨"fn:1206", "Refinement.CheckError.expected", .accessor⟩,
  ⟨"fn:1208", "Show[CheckError].show", .method⟩,
  ⟨"impl:15354", "Show[CheckError] supers", .implementation⟩,
  -- Scope
  ⟨"fn:1038", "Scope.CheckedHost.pattern", .accessor⟩,
  ⟨"fn:1039", "Scope.CheckedHost.host", .accessor⟩,
  ⟨"fn:1041", "Scope.CheckedPath.pattern", .accessor⟩,
  ⟨"fn:1042", "Scope.CheckedPath.path", .accessor⟩,
  ⟨"fn:1044", "Scope.CheckedEndpoint.hostPattern", .accessor⟩,
  ⟨"fn:1045", "Scope.CheckedEndpoint.host", .accessor⟩,
  ⟨"fn:1046", "Scope.CheckedEndpoint.minimumPort", .accessor⟩,
  ⟨"fn:1047", "Scope.CheckedEndpoint.maximumPort", .accessor⟩,
  ⟨"fn:1048", "Scope.CheckedEndpoint.port", .accessor⟩,
  ⟨"fn:1050", "Scope.AtDetail.failure", .accessor⟩,
  ⟨"fn:1051", "Scope.AtDetail.originalPattern", .accessor⟩,
  ⟨"fn:1052", "Scope.AtDetail.originalTarget", .accessor⟩,
  ⟨"fn:1053", "Scope.AtDetail.parsedPattern", .accessor⟩,
  ⟨"fn:1054", "Scope.AtDetail.parsedTarget", .accessor⟩,
  ⟨"fn:1055", "Scope.AtDetail.resolvedPatterns", .accessor⟩,
  ⟨"fn:1056", "Scope.AtDetail.resolvedTarget", .accessor⟩,
  ⟨"fn:1057", "Scope.AtDetail.patternBase", .accessor⟩,
  ⟨"fn:1058", "Scope.AtDetail.targetBase", .accessor⟩,
  ⟨"fn:1103", "Scope.IPAddress.family", .accessor⟩,
  ⟨"fn:1104", "Scope.IPAddress.bytes", .accessor⟩,
  -- Trait
  ⟨"fn:749", "Functor2[Result].map", .method⟩,
  ⟨"fn:750", "Applicative2[Result].pure", .method⟩,
  ⟨"fn:751", "Applicative2[Result].apply", .method⟩,
  ⟨"fn:752", "Monad2[Result].flatMap", .method⟩,
  ⟨"fn:753", "Show[Map[K, V]].show", .method⟩,
  ⟨"fn:754", "Show[Set[T]].show", .method⟩,
  ⟨"fn:755", "Semigroup[Map[K, V]].combine", .method⟩,
  ⟨"fn:756", "Monoid[Map[K, V]].empty", .method⟩,
  ⟨"fn:757", "Semigroup[Set[T]].combine", .method⟩,
  ⟨"fn:758", "Monoid[Set[T]].empty", .method⟩,
  ⟨"impl:8183", "Functor2[Result] supers", .implementation⟩,
  ⟨"impl:8241", "Applicative2[Result] supers", .implementation⟩,
  ⟨"impl:8271", "Monad2[Result] supers", .implementation⟩,
  ⟨"impl:8311", "Show[Map[K, V]] supers", .implementation⟩,
  ⟨"impl:8347", "Show[Set[T]] supers", .implementation⟩,
  ⟨"impl:8400", "Semigroup[Map[K, V]] supers", .implementation⟩,
  ⟨"impl:8416", "Monoid[Map[K, V]] supers", .implementation⟩,
  ⟨"impl:8437", "Semigroup[Set[T]] supers", .implementation⟩,
  ⟨"impl:8450", "Monoid[Set[T]] supers", .implementation⟩]

/-- 旧核の本体を持つ Range の行と核の鍵。通常側と精密側がある行は精密側の鍵を使う。 -/
def core : List (String × String) := [
  ("fn:1189", "%Range.indexValue.refined"),
  ("fn:1190", "%Range.indexValues.refined"),
  ("fn:1191", "Range.get")]

/-- 固定証明書を用いた検査で受理を待つ行。 -/
def deferred : List String := []

/-- 束8。親辞書の位置は 4 件である。 -/
def bundle : Bundle := { name := "8", rows, core, parents := 4, deferred }

-- 行の鍵は重複せず、種別ごとの件数は L.06g の割り当て表と一致する。
#guard (rows.map (·.key)).eraseDups.length == 71
#guard bundle.count .function == 13 && bundle.count .accessor == 27 &&
  bundle.count .method == 16 && bundle.count .implementation == 15
#guard core.length == 3 && (core.map Prod.fst).eraseDups.length == 3
#guard core.all fun (key, body) =>
  rows.any (fun r => r.key == key && r.kind == .function) &&
    (Benitoite.Release.Refinement.StandardStatic.coreFunctions.lookup body).isSome &&
    coreLinks.lookup key == some body
#guard rows.all fun r => (coreLinks.lookup r.key).isNone || (core.lookup r.key).isSome
#guard deferred == (rows.map (·.key)).filter deferred.contains

end Benitoite.Exchange.StandardBodyBundles.Bundle8

namespace Benitoite.Exchange.StandardBodyBundles

/-- 束の検査と実入口で使う全ての束。 -/
def bundles : List Bundle :=
  [Bundle1.bundle, Bundle2.bundle, Bundle3.bundle, Bundle4.bundle,
    Bundle5.bundle, Bundle6.bundle, Bundle7.bundle, Bundle8.bundle]

end Benitoite.Exchange.StandardBodyBundles
