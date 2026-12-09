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
  ⟨"fn:898", "Failure.fromResult", .function⟩,
  ⟨"fn:899", "Failure.toResult", .function⟩,
  -- Float64（旧核の本体を持つ）
  ⟨"fn:473", "Float64.toString", .function⟩,
  ⟨"fn:474", "Float64.parse", .function⟩,
  ⟨"fn:475", "Float64.truncate", .function⟩,
  ⟨"fn:476", "Float64.isNaN", .function⟩,
  ⟨"fn:477", "Float64.absolute", .function⟩,
  ⟨"fn:478", "Float64.floor", .function⟩,
  ⟨"fn:479", "Float64.ceiling", .function⟩,
  ⟨"fn:480", "Float64.round", .function⟩,
  ⟨"fn:481", "Float64.squareRoot", .function⟩,
  -- Json
  ⟨"fn:797", "Json.ParseError.line", .accessor⟩,
  ⟨"fn:798", "Json.ParseError.column", .accessor⟩,
  ⟨"fn:799", "Json.ParseError.message", .accessor⟩,
  ⟨"fn:803", "Json.get", .function⟩,
  ⟨"fn:804", "Json.at", .function⟩,
  ⟨"fn:805", "Json.asString", .function⟩,
  ⟨"fn:806", "Json.asInteger", .function⟩,
  ⟨"fn:807", "Json.asFloat", .function⟩,
  ⟨"fn:808", "Json.asBoolean", .function⟩,
  ⟨"fn:809", "Json.asArray", .function⟩,
  ⟨"fn:810", "Json.asObject", .function⟩,
  ⟨"fn:811", "Show[ParseError].show", .method⟩,
  ⟨"impl:8762", "Show[ParseError] supers", .implementation⟩,
  -- Test.Property
  ⟨"fn:966", "Property.Counterexample.libraryVersion", .accessor⟩,
  ⟨"fn:970", "Property.constant", .function⟩,
  ⟨"fn:971", "Property.map", .function⟩,
  ⟨"fn:972", "Property.both", .function⟩,
  ⟨"fn:973", "Property.integer", .function⟩,
  ⟨"fn:974", "Property.boolean", .function⟩,
  ⟨"fn:975", "Property.float", .function⟩,
  ⟨"fn:976", "Property.string", .function⟩,
  ⟨"fn:977", "character", .function⟩,
  ⟨"fn:978", "Property.list", .function⟩,
  ⟨"fn:979", "listFrom", .function⟩,
  ⟨"fn:980", "listOfLengthFrom", .function⟩,
  ⟨"fn:981", "Property.listOfLength", .function⟩,
  ⟨"fn:982", "Property.stringOfLength", .function⟩,
  ⟨"fn:983", "Property.option", .function⟩,
  ⟨"fn:984", "Property.stringMap", .function⟩,
  ⟨"fn:985", "firstValues", .function⟩,
  ⟨"fn:986", "firstValuesFrom", .function⟩,
  ⟨"fn:987", "charactersToString", .function⟩,
  ⟨"fn:988", "some", .function⟩,
  -- Trait（Option と List の Applicative・Monad・Foldable・Traversable と Functor[List]）
  ⟨"fn:720", "Applicative[Option].pure", .method⟩,
  ⟨"fn:721", "Applicative[Option].apply", .method⟩,
  ⟨"fn:722", "Monad[Option].flatMap", .method⟩,
  ⟨"fn:723", "Foldable[Option].fold", .method⟩,
  ⟨"fn:724", "Traversable[Option].traverse", .method⟩,
  ⟨"fn:725", "Functor[List].map", .method⟩,
  ⟨"fn:726", "Applicative[List].pure", .method⟩,
  ⟨"fn:727", "Applicative[List].apply", .method⟩,
  ⟨"fn:729", "Monad[List].flatMap", .method⟩,
  ⟨"fn:731", "Foldable[List].fold", .method⟩,
  ⟨"fn:732", "Traversable[List].traverse", .method⟩,
  ⟨"impl:7568", "Applicative[Option] supers", .implementation⟩,
  ⟨"impl:7594", "Monad[Option] supers", .implementation⟩,
  ⟨"impl:7631", "Foldable[Option] supers", .implementation⟩,
  ⟨"impl:7680", "Traversable[Option] supers", .implementation⟩,
  ⟨"impl:7705", "Functor[List] supers", .implementation⟩,
  ⟨"impl:7744", "Applicative[List] supers", .implementation⟩,
  ⟨"impl:7822", "Monad[List] supers", .implementation⟩,
  ⟨"impl:7899", "Foldable[List] supers", .implementation⟩,
  ⟨"impl:7932", "Traversable[List] supers", .implementation⟩]

/-- 旧核の本体を持つ行と核の鍵（旧核の b076〜b084）。 -/
def core : List (String × String) := [
  ("fn:473", "Float64.toString"), ("fn:474", "Float64.parse"), ("fn:475", "Float64.truncate"),
  ("fn:476", "Float64.isNaN"), ("fn:477", "Float64.absolute"), ("fn:478", "Float64.floor"),
  ("fn:479", "Float64.ceiling"), ("fn:480", "Float64.round"), ("fn:481", "Float64.squareRoot")]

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
  ⟨"fn:582", "File.copy", .function⟩,
  ⟨"fn:585", "File.Info.kind", .accessor⟩,
  ⟨"fn:586", "File.Info.size", .accessor⟩,
  ⟨"fn:587", "File.Info.modified", .accessor⟩,
  -- Network.Http
  ⟨"fn:863", "Http.Request.method", .accessor⟩,
  ⟨"fn:864", "Http.Request.path", .accessor⟩,
  ⟨"fn:865", "Http.Request.query", .accessor⟩,
  ⟨"fn:866", "Http.Request.headers", .accessor⟩,
  ⟨"fn:867", "Http.Request.body", .accessor⟩,
  ⟨"fn:869", "Http.Response.status", .accessor⟩,
  ⟨"fn:870", "Http.Response.headers", .accessor⟩,
  ⟨"fn:871", "Http.Response.body", .accessor⟩,
  ⟨"fn:873", "Http.ClientRequest.method", .accessor⟩,
  ⟨"fn:874", "Http.ClientRequest.url", .accessor⟩,
  ⟨"fn:875", "Http.ClientRequest.headers", .accessor⟩,
  ⟨"fn:876", "Http.ClientRequest.body", .accessor⟩,
  ⟨"fn:877", "Http.ClientRequest.timeoutMilliseconds", .accessor⟩,
  ⟨"fn:890", "Http.text", .function⟩,
  ⟨"fn:891", "Http.html", .function⟩,
  ⟨"fn:892", "Http.json", .function⟩,
  ⟨"fn:893", "Http.header", .function⟩,
  ⟨"fn:894", "Http.clientRequest", .function⟩,
  ⟨"fn:895", "Http.get", .function⟩,
  -- Scope
  ⟨"fn:1137", "Scope.endpointMaximumPort", .function⟩,
  ⟨"fn:1141", "stringError", .function⟩,
  -- Test.Property
  ⟨"fn:989", "Property.shrinkInteger", .function⟩,
  ⟨"fn:990", "integerSteps", .function⟩,
  ⟨"fn:991", "integerHalves", .function⟩,
  ⟨"fn:992", "Property.shrinkFloat", .function⟩,
  ⟨"fn:993", "floatSteps", .function⟩,
  ⟨"fn:994", "Property.shrinkBoolean", .function⟩,
  ⟨"fn:995", "booleanSteps", .function⟩,
  ⟨"fn:996", "Property.shrinkOption", .function⟩,
  ⟨"fn:997", "optionSteps", .function⟩,
  ⟨"fn:998", "Property.shrinkList", .function⟩,
  ⟨"fn:999", "listShrinkSteps", .function⟩,
  ⟨"fn:1000", "deleteSteps", .function⟩,
  ⟨"fn:1001", "removePart", .function⟩,
  ⟨"fn:1002", "replaceSteps", .function⟩,
  ⟨"fn:1003", "uniqueSteps", .function⟩,
  ⟨"fn:1004", "compareSeen", .function⟩,
  ⟨"fn:1005", "Property.shrinkString", .function⟩,
  ⟨"fn:1006", "characterSteps", .function⟩,
  ⟨"fn:1007", "scalarSteps", .function⟩,
  ⟨"fn:1008", "Property.shrinkStringMap", .function⟩,
  -- UnsignedInteger（旧核の本体を持つ）
  ⟨"fn:436", "UnsignedInteger.fromInteger", .function⟩,
  ⟨"fn:437", "UnsignedInteger.toInteger", .function⟩,
  ⟨"fn:438", "UnsignedInteger.parse", .function⟩,
  ⟨"fn:439", "UnsignedInteger.toString", .function⟩,
  ⟨"fn:440", "UnsignedInteger.toFloat", .function⟩,
  ⟨"fn:441", "UnsignedInteger.toDecimal", .function⟩,
  ⟨"fn:442", "UnsignedInteger.fromDecimal", .function⟩,
  ⟨"fn:443", "UnsignedInteger.absolute", .function⟩,
  ⟨"fn:444", "UnsignedInteger.minimum", .function⟩,
  ⟨"fn:445", "UnsignedInteger.maximum", .function⟩,
  ⟨"fn:446", "UnsignedInteger.floorDivide", .function⟩,
  ⟨"fn:447", "UnsignedInteger.floorModulo", .function⟩,
  ⟨"fn:448", "UnsignedInteger.bitwiseAnd", .function⟩,
  ⟨"fn:449", "UnsignedInteger.bitwiseOr", .function⟩,
  ⟨"fn:450", "UnsignedInteger.bitwiseExclusiveOr", .function⟩,
  ⟨"fn:451", "UnsignedInteger.bitwiseNot", .function⟩,
  ⟨"fn:452", "UnsignedInteger.shiftLeft", .function⟩,
  ⟨"fn:453", "UnsignedInteger.shiftRight", .function⟩,
  -- UnsignedInteger8（旧核の本体を持つ）
  ⟨"fn:373", "UnsignedInteger8.fromInteger", .function⟩,
  ⟨"fn:374", "UnsignedInteger8.toInteger", .function⟩,
  ⟨"fn:375", "UnsignedInteger8.toString", .function⟩,
  ⟨"fn:376", "UnsignedInteger8.bitwiseAnd", .function⟩,
  ⟨"fn:377", "UnsignedInteger8.bitwiseOr", .function⟩,
  ⟨"fn:378", "UnsignedInteger8.bitwiseExclusiveOr", .function⟩,
  ⟨"fn:379", "UnsignedInteger8.bitwiseNot", .function⟩,
  ⟨"fn:380", "UnsignedInteger8.shiftLeft", .function⟩,
  ⟨"fn:381", "UnsignedInteger8.shiftRight", .function⟩]

/-- 旧核の本体を持つ行と核の鍵。 -/
def core : List (String × String) := [
  ("fn:373", "UnsignedInteger8.fromInteger"), ("fn:374", "UnsignedInteger8.toInteger"),
  ("fn:375", "UnsignedInteger8.toString"), ("fn:376", "UnsignedInteger8.bitwiseAnd"),
  ("fn:377", "UnsignedInteger8.bitwiseOr"), ("fn:378", "UnsignedInteger8.bitwiseExclusiveOr"),
  ("fn:379", "UnsignedInteger8.bitwiseNot"), ("fn:380", "UnsignedInteger8.shiftLeft"),
  ("fn:381", "UnsignedInteger8.shiftRight"),
  ("fn:436", "UnsignedInteger.fromInteger"), ("fn:437", "UnsignedInteger.toInteger"),
  ("fn:438", "UnsignedInteger.parse"), ("fn:439", "UnsignedInteger.toString"),
  ("fn:440", "UnsignedInteger.toFloat"), ("fn:441", "UnsignedInteger.toDecimal"),
  ("fn:442", "UnsignedInteger.fromDecimal"), ("fn:443", "UnsignedInteger.absolute"),
  ("fn:444", "UnsignedInteger.minimum"), ("fn:445", "UnsignedInteger.maximum"),
  ("fn:446", "UnsignedInteger.floorDivide"), ("fn:447", "UnsignedInteger.floorModulo"),
  ("fn:448", "UnsignedInteger.bitwiseAnd"), ("fn:449", "UnsignedInteger.bitwiseOr"),
  ("fn:450", "UnsignedInteger.bitwiseExclusiveOr"), ("fn:451", "UnsignedInteger.bitwiseNot"),
  ("fn:452", "UnsignedInteger.shiftLeft"), ("fn:453", "UnsignedInteger.shiftRight")]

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
  ⟨"fn:160", "List.map", .function⟩,
  ⟨"fn:161", "mapFrom", .function⟩,
  ⟨"fn:162", "List.filter", .function⟩,
  ⟨"fn:163", "filterFrom", .function⟩,
  ⟨"fn:164", "List.fold", .function⟩,
  ⟨"fn:165", "foldFrom", .function⟩,
  ⟨"fn:166", "List.forEach", .function⟩,
  ⟨"fn:167", "forEachFrom", .function⟩,
  ⟨"fn:168", "List.any", .function⟩,
  ⟨"fn:169", "anyFrom", .function⟩,
  ⟨"fn:170", "List.all", .function⟩,
  ⟨"fn:171", "allFrom", .function⟩,
  ⟨"fn:172", "List.find", .function⟩,
  ⟨"fn:173", "findFrom", .function⟩,
  ⟨"fn:174", "List.at", .function⟩,
  -- NonEmptyList（`Show[EmptyListError]` 以外は旧核の本体を持つ）
  ⟨"fn:1184", "NonEmptyList.fromList", .function⟩,
  ⟨"fn:1185", "NonEmptyList.toList", .function⟩,
  ⟨"fn:1186", "NonEmptyList.head", .function⟩,
  ⟨"fn:1187", "NonEmptyList.tail", .function⟩,
  ⟨"fn:1188", "NonEmptyList.map", .function⟩,
  ⟨"fn:1189", "Show[EmptyListError].show", .method⟩,
  ⟨"impl:15165", "Show[EmptyListError] supers", .implementation⟩,
  -- Pair（旧核の本体を持つ）
  ⟨"fn:227", "Pair.first", .function⟩,
  ⟨"fn:228", "Pair.second", .function⟩,
  -- Set（旧核の本体を持つ）
  ⟨"fn:202", "Set.map", .function⟩,
  ⟨"fn:203", "Set.filter", .function⟩,
  ⟨"fn:204", "Set.fold", .function⟩,
  ⟨"fn:205", "Set.forEach", .function⟩,
  -- Trait（表示の補助）
  ⟨"fn:651", "limited", .function⟩,
  ⟨"fn:652", "prefix", .function⟩,
  ⟨"fn:653", "quoted", .function⟩,
  ⟨"fn:654", "fitQuoted", .function⟩,
  ⟨"fn:655", "renderStrings", .function⟩,
  ⟨"fn:656", "atQuoted", .function⟩,
  ⟨"fn:657", "atFitQuoted", .function⟩,
  ⟨"fn:658", "atWords", .function⟩,
  ⟨"fn:659", "atWordsLoop", .function⟩,
  ⟨"fn:660", "atBase", .function⟩,
  ⟨"fn:661", "atFailure", .function⟩,
  ⟨"fn:662", "atPath", .function⟩,
  ⟨"fn:663", "atAddress", .function⟩,
  ⟨"fn:664", "atHostTarget", .function⟩,
  ⟨"fn:665", "atHostPattern", .function⟩,
  ⟨"fn:666", "atAtom", .function⟩,
  ⟨"fn:667", "atExpression", .function⟩,
  ⟨"fn:668", "atOriginal", .function⟩,
  ⟨"fn:669", "atTarget", .function⟩,
  ⟨"fn:670", "atSecrets", .function⟩,
  -- Trait（数値・文字の `Show`）
  ⟨"fn:679", "Show[Integer16].show", .method⟩,
  ⟨"fn:680", "Show[Integer32].show", .method⟩,
  ⟨"fn:681", "Show[UnsignedInteger16].show", .method⟩,
  ⟨"fn:682", "Show[UnsignedInteger32].show", .method⟩,
  ⟨"fn:683", "Show[UnsignedInteger64].show", .method⟩,
  ⟨"fn:684", "Show[Float32].show", .method⟩,
  ⟨"fn:685", "Show[Decimal].show", .method⟩,
  ⟨"fn:686", "Show[Byte].show", .method⟩,
  ⟨"fn:687", "Show[Character].show", .method⟩,
  ⟨"fn:688", "Show[String].show", .method⟩,
  ⟨"impl:6461", "Show[Integer16] supers", .implementation⟩,
  ⟨"impl:6474", "Show[Integer32] supers", .implementation⟩,
  ⟨"impl:6487", "Show[UnsignedInteger16] supers", .implementation⟩,
  ⟨"impl:6500", "Show[UnsignedInteger32] supers", .implementation⟩,
  ⟨"impl:6513", "Show[UnsignedInteger64] supers", .implementation⟩,
  ⟨"impl:6526", "Show[Float32] supers", .implementation⟩,
  ⟨"impl:6539", "Show[Decimal] supers", .implementation⟩,
  ⟨"impl:6552", "Show[Byte] supers", .implementation⟩,
  ⟨"impl:6565", "Show[Character] supers", .implementation⟩,
  ⟨"impl:6578", "Show[String] supers", .implementation⟩]

/-- 旧核の本体を持つ行と核の鍵（共有の対応表 `coreLinks` の組）。 -/
def core : List (String × String) := [
  ("fn:160", "%List.map.refined"), ("fn:161", "%List.mapFrom.refined"),
  ("fn:162", "%List.filter.refined"), ("fn:163", "%List.filterFrom.refined"),
  ("fn:164", "List.fold"), ("fn:165", "List.foldFrom"), ("fn:166", "List.forEach"),
  ("fn:167", "List.forEachFrom"), ("fn:168", "List.any"), ("fn:169", "List.anyFrom"),
  ("fn:170", "List.all"), ("fn:171", "List.allFrom"), ("fn:172", "List.find"),
  ("fn:173", "List.findFrom"),
  ("fn:1184", "NonEmptyList.fromList"), ("fn:1185", "NonEmptyList.toList"),
  ("fn:1186", "NonEmptyList.head"), ("fn:1187", "NonEmptyList.tail"),
  ("fn:1188", "%NonEmptyList.map.refined"),
  ("fn:227", "Pair.first"), ("fn:228", "Pair.second"),
  ("fn:202", "%Set.map.refined"), ("fn:203", "%Set.filter.refined"),
  ("fn:204", "Set.fold"), ("fn:205", "Set.forEach")]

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
  ⟨"fn:513", "ToLogValue[Integer].toLogValue", .method⟩,
  ⟨"fn:514", "ToLogValue[UnsignedInteger64].toLogValue", .method⟩,
  ⟨"fn:515", "ToLogValue[Float].toLogValue", .method⟩,
  ⟨"fn:516", "ToLogValue[Integer8].toLogValue", .method⟩,
  ⟨"fn:517", "ToLogValue[Integer16].toLogValue", .method⟩,
  ⟨"fn:518", "ToLogValue[Integer32].toLogValue", .method⟩,
  ⟨"fn:519", "ToLogValue[Byte].toLogValue", .method⟩,
  ⟨"fn:520", "ToLogValue[UnsignedInteger16].toLogValue", .method⟩,
  ⟨"fn:521", "ToLogValue[UnsignedInteger32].toLogValue", .method⟩,
  ⟨"fn:522", "ToLogValue[Float32].toLogValue", .method⟩,
  ⟨"impl:4380", "ToLogValue[Integer] supers", .implementation⟩,
  ⟨"impl:4393", "ToLogValue[UnsignedInteger64] supers", .implementation⟩,
  ⟨"impl:4406", "ToLogValue[Float] supers", .implementation⟩,
  ⟨"impl:4421", "ToLogValue[Integer8] supers", .implementation⟩,
  ⟨"impl:4436", "ToLogValue[Integer16] supers", .implementation⟩,
  ⟨"impl:4451", "ToLogValue[Integer32] supers", .implementation⟩,
  ⟨"impl:4466", "ToLogValue[Byte] supers", .implementation⟩,
  ⟨"impl:4481", "ToLogValue[UnsignedInteger16] supers", .implementation⟩,
  ⟨"impl:4496", "ToLogValue[UnsignedInteger32] supers", .implementation⟩,
  ⟨"impl:4511", "ToLogValue[Float32] supers", .implementation⟩,
  -- Option
  ⟨"fn:209", "Option.map", .function⟩,
  ⟨"fn:210", "Option.andThen", .function⟩,
  ⟨"fn:211", "Option.unwrapOr", .function⟩,
  ⟨"fn:212", "Option.isSome", .function⟩,
  ⟨"fn:213", "Option.isNone", .function⟩,
  ⟨"fn:214", "Option.okOr", .function⟩,
  -- Range（旧核の本体を持つ）
  ⟨"fn:1143", "Range.CheckedInteger.minimum", .accessor⟩,
  ⟨"fn:1144", "Range.CheckedInteger.maximum", .accessor⟩,
  ⟨"fn:1145", "Range.CheckedInteger.value", .accessor⟩,
  ⟨"fn:1149", "Range.checkInteger", .function⟩,
  ⟨"fn:1150", "Range.minimum", .function⟩,
  ⟨"fn:1151", "Range.maximum", .function⟩,
  ⟨"fn:1152", "Range.value", .function⟩,
  ⟨"fn:1155", "Range.CheckedLength.minimum", .accessor⟩,
  ⟨"fn:1156", "Range.CheckedLength.maximum", .accessor⟩,
  ⟨"fn:1157", "Range.CheckedLength.length", .accessor⟩,
  ⟨"fn:1158", "Range.CheckedLength.values", .accessor⟩,
  ⟨"fn:1162", "Range.checkLength", .function⟩,
  ⟨"fn:1163", "Range.lengthMinimum", .function⟩,
  ⟨"fn:1164", "Range.lengthMaximum", .function⟩,
  ⟨"fn:1165", "Range.checkedLength", .function⟩,
  ⟨"fn:1166", "Range.lengthValues", .function⟩,
  ⟨"fn:1168", "Range.CheckedIndex.values", .accessor⟩,
  ⟨"fn:1169", "Range.CheckedIndex.index", .accessor⟩,
  ⟨"fn:1170", "Range.CheckedIndex.element", .accessor⟩,
  ⟨"fn:1173", "Range.checkIndex", .function⟩,
  -- Time
  ⟨"fn:746", "Time.Instant.unixNanoseconds", .accessor⟩,
  ⟨"fn:748", "Time.DateTime.year", .accessor⟩,
  ⟨"fn:749", "Time.DateTime.month", .accessor⟩,
  ⟨"fn:750", "Time.DateTime.day", .accessor⟩,
  ⟨"fn:751", "Time.DateTime.hour", .accessor⟩,
  ⟨"fn:752", "Time.DateTime.minute", .accessor⟩,
  ⟨"fn:753", "Time.DateTime.second", .accessor⟩,
  ⟨"fn:754", "Time.DateTime.nanosecond", .accessor⟩,
  ⟨"fn:755", "Time.DateTime.offsetMinutes", .accessor⟩,
  -- Trait
  ⟨"fn:689", "Show[Boolean].show", .method⟩,
  ⟨"fn:690", "Show[Unit].show", .method⟩,
  ⟨"fn:691", "Show[List[T]].show", .method⟩,
  ⟨"fn:692", "Show[Option[T]].show", .method⟩,
  ⟨"fn:693", "Show[Pair[A, B]].show", .method⟩,
  ⟨"fn:694", "Show[Triple[A, B, C]].show", .method⟩,
  ⟨"fn:695", "Order[Integer].compare", .method⟩,
  ⟨"fn:696", "Order[Float].compare", .method⟩,
  ⟨"fn:697", "Order[Integer8].compare", .method⟩,
  ⟨"fn:698", "Order[Integer16].compare", .method⟩,
  ⟨"impl:6594", "Show[Boolean] supers", .implementation⟩,
  ⟨"impl:6605", "Show[Unit] supers", .implementation⟩,
  ⟨"impl:6639", "Show[List[T]] supers", .implementation⟩,
  ⟨"impl:6670", "Show[Option[T]] supers", .implementation⟩,
  ⟨"impl:6706", "Show[Pair[A, B]] supers", .implementation⟩,
  ⟨"impl:6753", "Show[Triple[A, B, C]] supers", .implementation⟩,
  ⟨"impl:6779", "Order[Integer] supers", .implementation⟩,
  ⟨"impl:6826", "Order[Float] supers", .implementation⟩,
  ⟨"impl:6852", "Order[Integer8] supers", .implementation⟩,
  ⟨"impl:6878", "Order[Integer16] supers", .implementation⟩]

/-- 旧核の本体を持つ行と核の鍵（旧核の b016・b020・b025、b092〜b098、b117〜b126）。精密と通常の両方を持つ行は、
共有の対応表と同じく精密側の鍵を使う。 -/
def core : List (String × String) := [
  ("fn:1143", "Benitoite.Range.CheckedInteger.minimum"),
  ("fn:1144", "Benitoite.Range.CheckedInteger.maximum"),
  ("fn:1145", "Benitoite.Range.CheckedInteger.value"),
  ("fn:1149", "Range.checkInteger"),
  ("fn:1150", "%Range.minimum.refined"),
  ("fn:1151", "%Range.maximum.refined"),
  ("fn:1152", "%Range.value.refined"),
  ("fn:1155", "Benitoite.Range.CheckedLength.minimum"),
  ("fn:1156", "Benitoite.Range.CheckedLength.maximum"),
  ("fn:1157", "Benitoite.Range.CheckedLength.length"),
  ("fn:1158", "Benitoite.Range.CheckedLength.values"),
  ("fn:1162", "Range.checkLength"),
  ("fn:1163", "%Range.lengthMinimum.refined"),
  ("fn:1164", "%Range.lengthMaximum.refined"),
  ("fn:1165", "%Range.checkedLength.refined"),
  ("fn:1166", "%Range.lengthValues.refined"),
  ("fn:1168", "Benitoite.Range.CheckedIndex.values"),
  ("fn:1169", "Benitoite.Range.CheckedIndex.index"),
  ("fn:1170", "Benitoite.Range.CheckedIndex.element"),
  ("fn:1173", "Range.checkIndex")]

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
  ⟨"fn:357", "Integer64.toString", .function⟩,
  ⟨"fn:358", "Integer64.parse", .function⟩,
  ⟨"fn:359", "Integer64.toFloat", .function⟩,
  ⟨"fn:360", "Integer64.floorDivide", .function⟩,
  ⟨"fn:361", "Integer64.floorModulo", .function⟩,
  ⟨"fn:362", "Integer64.absolute", .function⟩,
  ⟨"fn:363", "Integer64.minimum", .function⟩,
  ⟨"fn:364", "Integer64.maximum", .function⟩,
  ⟨"fn:365", "Integer64.bitwiseAnd", .function⟩,
  ⟨"fn:366", "Integer64.bitwiseOr", .function⟩,
  ⟨"fn:367", "Integer64.bitwiseExclusiveOr", .function⟩,
  ⟨"fn:368", "Integer64.bitwiseNot", .function⟩,
  ⟨"fn:369", "Integer64.shiftLeft", .function⟩,
  ⟨"fn:370", "Integer64.shiftRight", .function⟩,
  ⟨"fn:371", "Integer64.shiftRightUnsigned", .function⟩,
  -- Json.Codec
  ⟨"fn:925", "finite", .function⟩,
  ⟨"fn:926", "Codec.encodeOption", .function⟩,
  ⟨"fn:927", "Codec.decodeOption", .function⟩,
  ⟨"fn:928", "Codec.encodeList", .function⟩,
  ⟨"fn:929", "Codec.decodeList", .function⟩,
  ⟨"fn:930", "convertList", .function⟩,
  ⟨"fn:931", "Codec.encodeMap", .function⟩,
  ⟨"fn:932", "Codec.decodeMap", .function⟩,
  ⟨"fn:933", "convertMap", .function⟩,
  ⟨"fn:934", "Show[ConversionError].show", .method⟩,
  ⟨"fn:935", "some", .function⟩,
  ⟨"fn:936", "array", .function⟩,
  ⟨"fn:937", "object", .function⟩,
  ⟨"impl:10758", "Show[ConversionError] supers", .implementation⟩,
  -- Regex
  ⟨"fn:817", "Regex.findAll", .function⟩,
  ⟨"fn:824", "Regex.replaceAll", .function⟩,
  ⟨"fn:825", "Regex.split", .function⟩,
  ⟨"fn:826", "Regex.replaceAllWith", .function⟩,
  ⟨"fn:830", "findAllFrom", .function⟩,
  ⟨"fn:831", "splitFrom", .function⟩,
  ⟨"fn:832", "replaceAllFrom", .function⟩,
  ⟨"fn:833", "replaceFrom", .function⟩,
  ⟨"fn:834", "appendPart", .function⟩,
  ⟨"fn:835", "finishParts", .function⟩,
  ⟨"fn:836", "sliceOrEmpty", .function⟩,
  -- Test.Property
  ⟨"fn:1009", "mapShrinker", .function⟩,
  ⟨"fn:1010", "mapShrinkSteps", .function⟩,
  ⟨"fn:1011", "deleteMapSteps", .function⟩,
  ⟨"fn:1012", "replaceMapSteps", .function⟩,
  ⟨"fn:1013", "Property.check", .function⟩,
  ⟨"fn:1014", "trials", .function⟩,
  ⟨"fn:1015", "reduce", .function⟩,
  ⟨"fn:1016", "budgetReached", .function⟩,
  ⟨"fn:1017", "advance", .function⟩,
  ⟨"fn:1018", "tryCandidates", .function⟩,
  ⟨"fn:1019", "Property.formatFailure", .function⟩,
  -- Triple
  ⟨"fn:231", "Triple.first", .function⟩,
  ⟨"fn:232", "Triple.second", .function⟩,
  ⟨"fn:233", "Triple.third", .function⟩]

/-- 旧核の本体を持つ行と核の鍵（旧核の b034〜b048）。 -/
def core : List (String × String) := [
  ("fn:357", "Integer64.toString"), ("fn:358", "Integer64.parse"), ("fn:359", "Integer64.toFloat"),
  ("fn:360", "Integer64.floorDivide"), ("fn:361", "Integer64.floorModulo"), ("fn:362", "Integer64.absolute"),
  ("fn:363", "Integer64.minimum"), ("fn:364", "Integer64.maximum"), ("fn:365", "Integer64.bitwiseAnd"),
  ("fn:366", "Integer64.bitwiseOr"), ("fn:367", "Integer64.bitwiseExclusiveOr"), ("fn:368", "Integer64.bitwiseNot"),
  ("fn:369", "Integer64.shiftLeft"), ("fn:370", "Integer64.shiftRight"),
  ("fn:371", "Integer64.shiftRightUnsigned")]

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
  ⟨"fn:187", "Map.map", .function⟩,
  ⟨"fn:188", "Map.filter", .function⟩,
  ⟨"fn:189", "Map.fold", .function⟩,
  ⟨"fn:190", "Map.forEach", .function⟩,
  -- Result
  ⟨"fn:218", "Result.map", .function⟩,
  ⟨"fn:219", "Result.mapError", .function⟩,
  ⟨"fn:220", "Result.andThen", .function⟩,
  ⟨"fn:221", "Result.unwrapOr", .function⟩,
  ⟨"fn:222", "Result.isOk", .function⟩,
  ⟨"fn:223", "Result.isError", .function⟩,
  ⟨"fn:224", "Result.ok", .function⟩,
  -- Scope
  ⟨"fn:1091", "Scope.CIDR.family", .accessor⟩,
  ⟨"fn:1092", "Scope.CIDR.network", .accessor⟩,
  ⟨"fn:1093", "Scope.CIDR.prefixLength", .accessor⟩,
  ⟨"fn:1104", "Scope.PortRange.minimum", .accessor⟩,
  ⟨"fn:1105", "Scope.PortRange.maximum", .accessor⟩,
  ⟨"fn:1107", "Scope.Endpoint.host", .accessor⟩,
  ⟨"fn:1108", "Scope.Endpoint.port", .accessor⟩,
  ⟨"fn:1110", "Scope.EndpointPattern.host", .accessor⟩,
  ⟨"fn:1111", "Scope.EndpointPattern.ports", .accessor⟩,
  ⟨"fn:1122", "Scope.checkHost", .function⟩,
  ⟨"fn:1123", "Scope.checkPath", .function⟩,
  ⟨"fn:1128", "Scope.checkEndpoint", .function⟩,
  ⟨"fn:1129", "Scope.host", .function⟩,
  ⟨"fn:1130", "Scope.hostPattern", .function⟩,
  ⟨"fn:1131", "Scope.path", .function⟩,
  ⟨"fn:1132", "Scope.pathPattern", .function⟩,
  ⟨"fn:1133", "Scope.endpointHost", .function⟩,
  ⟨"fn:1134", "Scope.endpointHostPattern", .function⟩,
  ⟨"fn:1135", "Scope.endpointPort", .function⟩,
  ⟨"fn:1136", "Scope.endpointMinimumPort", .function⟩,
  -- Trait（Show の実装 6 件と、List・Option の実装の補助）
  ⟨"fn:671", "atAtoms", .function⟩,
  ⟨"fn:672", "renderAt", .function⟩,
  ⟨"fn:673", "Show[ScopeError].show", .method⟩,
  ⟨"fn:674", "Show[IOError].show", .method⟩,
  ⟨"fn:675", "Show[NetworkError].show", .method⟩,
  ⟨"fn:676", "Show[Integer].show", .method⟩,
  ⟨"fn:677", "Show[Float].show", .method⟩,
  ⟨"fn:678", "Show[Integer8].show", .method⟩,
  ⟨"fn:711", "compareListsFrom", .function⟩,
  ⟨"fn:728", "applyFrom", .function⟩,
  ⟨"fn:730", "flatMapFrom", .function⟩,
  ⟨"fn:733", "traverseFrom", .function⟩,
  ⟨"fn:744", "appendToList", .function⟩,
  ⟨"impl:6383", "Show[ScopeError] supers", .implementation⟩,
  ⟨"impl:6396", "Show[IOError] supers", .implementation⟩,
  ⟨"impl:6409", "Show[NetworkError] supers", .implementation⟩,
  ⟨"impl:6422", "Show[Integer] supers", .implementation⟩,
  ⟨"impl:6435", "Show[Float] supers", .implementation⟩,
  ⟨"impl:6448", "Show[Integer8] supers", .implementation⟩,
  -- Trait（Order の実装 10 件）
  ⟨"fn:699", "Order[Integer32].compare", .method⟩,
  ⟨"fn:700", "Order[UnsignedInteger16].compare", .method⟩,
  ⟨"fn:701", "Order[UnsignedInteger32].compare", .method⟩,
  ⟨"fn:702", "Order[UnsignedInteger64].compare", .method⟩,
  ⟨"fn:703", "Order[Float32].compare", .method⟩,
  ⟨"fn:704", "Order[Decimal].compare", .method⟩,
  ⟨"fn:705", "Order[Byte].compare", .method⟩,
  ⟨"fn:706", "Order[Character].compare", .method⟩,
  ⟨"fn:707", "Order[String].compare", .method⟩,
  ⟨"fn:708", "Order[Boolean].compare", .method⟩,
  ⟨"impl:6904", "Order[Integer32] supers", .implementation⟩,
  ⟨"impl:6930", "Order[UnsignedInteger16] supers", .implementation⟩,
  ⟨"impl:6956", "Order[UnsignedInteger32] supers", .implementation⟩,
  ⟨"impl:6982", "Order[UnsignedInteger64] supers", .implementation⟩,
  ⟨"impl:7029", "Order[Float32] supers", .implementation⟩,
  ⟨"impl:7055", "Order[Decimal] supers", .implementation⟩,
  ⟨"impl:7081", "Order[Byte] supers", .implementation⟩,
  ⟨"impl:7107", "Order[Character] supers", .implementation⟩,
  ⟨"impl:7133", "Order[String] supers", .implementation⟩,
  ⟨"impl:7157", "Order[Boolean] supers", .implementation⟩]

/-- 旧核の本体を持つ行と核の鍵（旧核の b108・b109・b010・b011）。精密と通常の両方を持つ行は精密側の鍵を引く。 -/
def core : List (String × String) := [
  ("fn:187", "%Map.map.refined"), ("fn:188", "%Map.filter.refined"), ("fn:189", "Map.fold"),
  ("fn:190", "Map.forEach")]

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
  ⟨"fn:838", "Csv.ParseError.line", .accessor⟩,
  ⟨"fn:839", "Csv.ParseError.message", .accessor⟩,
  ⟨"fn:845", "Show[ParseError].show", .method⟩,
  ⟨"impl:9393", "Show[ParseError] supers", .implementation⟩,
  -- IO.Process
  ⟨"fn:609", "Process.Command.program", .accessor⟩,
  ⟨"fn:610", "Process.Command.arguments", .accessor⟩,
  ⟨"fn:611", "Process.Command.workingDirectory", .accessor⟩,
  ⟨"fn:612", "Process.Command.environment", .accessor⟩,
  ⟨"fn:613", "Process.Command.input", .accessor⟩,
  ⟨"fn:615", "Process.Output.exitCode", .accessor⟩,
  ⟨"fn:616", "Process.Output.standardOutput", .accessor⟩,
  ⟨"fn:617", "Process.Output.standardError", .accessor⟩,
  ⟨"fn:618", "Process.command", .function⟩,
  -- Json.Codec
  ⟨"fn:905", "Codec.ConversionError.path", .accessor⟩,
  ⟨"fn:906", "Codec.ConversionError.expected", .accessor⟩,
  ⟨"fn:907", "Codec.ConversionError.found", .accessor⟩,
  ⟨"fn:908", "Codec.ConversionError.reason", .accessor⟩,
  ⟨"fn:909", "Codec.kind", .function⟩,
  ⟨"fn:910", "Codec.error", .function⟩,
  ⟨"fn:911", "Codec.prepend", .function⟩,
  ⟨"fn:912", "Codec.decodeObject", .function⟩,
  ⟨"fn:913", "Codec.decodeField", .function⟩,
  ⟨"fn:914", "Codec.missing", .function⟩,
  ⟨"fn:915", "Codec.rejectExtra", .function⟩,
  ⟨"fn:916", "rejectExtraFrom", .function⟩,
  ⟨"fn:917", "Codec.encodeString", .function⟩,
  ⟨"fn:918", "Codec.decodeString", .function⟩,
  ⟨"fn:919", "Codec.encodeBoolean", .function⟩,
  ⟨"fn:920", "Codec.decodeBoolean", .function⟩,
  ⟨"fn:921", "Codec.encodeInteger", .function⟩,
  ⟨"fn:922", "Codec.decodeInteger", .function⟩,
  ⟨"fn:923", "Codec.encodeFloat", .function⟩,
  ⟨"fn:924", "Codec.decodeFloat", .function⟩,
  -- SourceLocation
  ⟨"fn:483", "SourceLocation.Location.file", .accessor⟩,
  ⟨"fn:484", "SourceLocation.Location.line", .accessor⟩,
  ⟨"fn:485", "SourceLocation.Location.column", .accessor⟩,
  -- Test.Property
  ⟨"fn:939", "Property.Gen.run", .accessor⟩,
  ⟨"fn:941", "Property.Shrinker.candidates", .accessor⟩,
  ⟨"fn:946", "Property.mapSteps", .function⟩,
  ⟨"fn:947", "Property.appendSteps", .function⟩,
  ⟨"fn:948", "refineSteps", .function⟩,
  ⟨"fn:949", "Property.refineShrinker", .function⟩,
  ⟨"fn:951", "Property.Config.seed", .accessor⟩,
  ⟨"fn:952", "Property.Config.trials", .accessor⟩,
  ⟨"fn:953", "Property.Config.size", .accessor⟩,
  ⟨"fn:954", "Property.Config.maxShrinks", .accessor⟩,
  ⟨"fn:955", "Property.Config.maxShrinkWork", .accessor⟩,
  ⟨"fn:957", "Property.Counterexample.config", .accessor⟩,
  ⟨"fn:958", "Property.Counterexample.trial", .accessor⟩,
  ⟨"fn:959", "Property.Counterexample.original", .accessor⟩,
  ⟨"fn:960", "Property.Counterexample.reduced", .accessor⟩,
  ⟨"fn:961", "Property.Counterexample.originalMessage", .accessor⟩,
  ⟨"fn:962", "Property.Counterexample.message", .accessor⟩,
  ⟨"fn:963", "Property.Counterexample.shrinks", .accessor⟩,
  ⟨"fn:964", "Property.Counterexample.shrinkWork", .accessor⟩,
  ⟨"fn:965", "Property.Counterexample.limitReached", .accessor⟩,
  -- Trait
  ⟨"fn:709", "Order[Unit].compare", .method⟩,
  ⟨"fn:710", "Order[List[T]].compare", .method⟩,
  ⟨"fn:712", "Order[Option[T]].compare", .method⟩,
  ⟨"fn:713", "Order[Pair[A, B]].compare", .method⟩,
  ⟨"fn:714", "Order[Triple[A, B, C]].compare", .method⟩,
  ⟨"fn:715", "Semigroup[String].combine", .method⟩,
  ⟨"fn:716", "Monoid[String].empty", .method⟩,
  ⟨"fn:717", "Semigroup[List[T]].combine", .method⟩,
  ⟨"fn:718", "Monoid[List[T]].empty", .method⟩,
  ⟨"fn:719", "Functor[Option].map", .method⟩,
  ⟨"impl:7170", "Order[Unit] supers", .implementation⟩,
  ⟨"impl:7192", "Order[List[T]] supers", .implementation⟩,
  ⟨"impl:7316", "Order[Option[T]] supers", .implementation⟩,
  ⟨"impl:7364", "Order[Pair[A, B]] supers", .implementation⟩,
  ⟨"impl:7431", "Order[Triple[A, B, C]] supers", .implementation⟩,
  ⟨"impl:7446", "Semigroup[String] supers", .implementation⟩,
  ⟨"impl:7455", "Monoid[String] supers", .implementation⟩,
  ⟨"impl:7476", "Semigroup[List[T]] supers", .implementation⟩,
  ⟨"impl:7488", "Monoid[List[T]] supers", .implementation⟩,
  ⟨"impl:7513", "Functor[Option] supers", .implementation⟩]

/-- 束7 には旧核の本体を持つ行がない。 -/
def core : List (String × String) := []

/-- 局所検査では `rejectExtraFrom` の条件分岐の真偽両枝に証明書を添える。
`Codec.rejectExtra` が呼ぶ本体を含めて実入口で検査し、受理待ちの行はない。 -/
def deferred : List String := []

/-- 束7。親辞書の位置は 2 件である。 -/
def bundle : Bundle := { name := "7", rows, core, parents := 2, deferred }

-- 行の鍵は重複せず、種別ごとの件数は L.06g の割り当て表と一致する。
#guard (rows.map (·.key)).eraseDups.length == 76
#guard bundle.count .function == 21 && bundle.count .accessor == 33 &&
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
  ⟨"fn:499", "Log.Attribute.key", .accessor⟩,
  ⟨"fn:500", "Log.Attribute.value", .accessor⟩,
  ⟨"fn:502", "Log.Record.level", .accessor⟩,
  ⟨"fn:503", "Log.Record.message", .accessor⟩,
  ⟨"fn:504", "Log.Record.attributes", .accessor⟩,
  ⟨"fn:505", "Log.Record.location", .accessor⟩,
  ⟨"fn:511", "ToLogValue[String].toLogValue", .method⟩,
  ⟨"fn:512", "ToLogValue[Boolean].toLogValue", .method⟩,
  ⟨"fn:523", "Log.attribute", .function⟩,
  ⟨"fn:524", "Log.debug", .function⟩,
  ⟨"fn:525", "Log.info", .function⟩,
  ⟨"fn:526", "Log.warn", .function⟩,
  ⟨"fn:527", "Log.error", .function⟩,
  ⟨"fn:528", "rank", .function⟩,
  ⟨"fn:530", "Log.withAttributes", .function⟩,
  ⟨"fn:531", "Log.withTextLogger", .function⟩,
  ⟨"fn:532", "Log.withSinks", .function⟩,
  ⟨"impl:4354", "ToLogValue[String] supers", .implementation⟩,
  ⟨"impl:4367", "ToLogValue[Boolean] supers", .implementation⟩,
  -- Range
  ⟨"fn:1153", "Show[RangeError].show", .method⟩,
  ⟨"fn:1174", "Range.indexValue", .function⟩,
  ⟨"fn:1175", "Range.indexValues", .function⟩,
  ⟨"fn:1176", "Range.get", .function⟩,
  ⟨"fn:1178", "Range.getFrom", .function⟩,
  ⟨"fn:1179", "Show[LengthError].show", .method⟩,
  ⟨"fn:1180", "Show[IndexError].show", .method⟩,
  ⟨"impl:14482", "Show[RangeError] supers", .implementation⟩,
  ⟨"impl:14977", "Show[LengthError] supers", .implementation⟩,
  ⟨"impl:14997", "Show[IndexError] supers", .implementation⟩,
  -- Refinement
  ⟨"fn:1191", "Refinement.CheckError.expected", .accessor⟩,
  ⟨"fn:1193", "Show[CheckError].show", .method⟩,
  ⟨"impl:15196", "Show[CheckError] supers", .implementation⟩,
  -- Scope
  ⟨"fn:1023", "Scope.CheckedHost.pattern", .accessor⟩,
  ⟨"fn:1024", "Scope.CheckedHost.host", .accessor⟩,
  ⟨"fn:1026", "Scope.CheckedPath.pattern", .accessor⟩,
  ⟨"fn:1027", "Scope.CheckedPath.path", .accessor⟩,
  ⟨"fn:1029", "Scope.CheckedEndpoint.hostPattern", .accessor⟩,
  ⟨"fn:1030", "Scope.CheckedEndpoint.host", .accessor⟩,
  ⟨"fn:1031", "Scope.CheckedEndpoint.minimumPort", .accessor⟩,
  ⟨"fn:1032", "Scope.CheckedEndpoint.maximumPort", .accessor⟩,
  ⟨"fn:1033", "Scope.CheckedEndpoint.port", .accessor⟩,
  ⟨"fn:1035", "Scope.AtDetail.failure", .accessor⟩,
  ⟨"fn:1036", "Scope.AtDetail.originalPattern", .accessor⟩,
  ⟨"fn:1037", "Scope.AtDetail.originalTarget", .accessor⟩,
  ⟨"fn:1038", "Scope.AtDetail.parsedPattern", .accessor⟩,
  ⟨"fn:1039", "Scope.AtDetail.parsedTarget", .accessor⟩,
  ⟨"fn:1040", "Scope.AtDetail.resolvedPatterns", .accessor⟩,
  ⟨"fn:1041", "Scope.AtDetail.resolvedTarget", .accessor⟩,
  ⟨"fn:1042", "Scope.AtDetail.patternBase", .accessor⟩,
  ⟨"fn:1043", "Scope.AtDetail.targetBase", .accessor⟩,
  ⟨"fn:1088", "Scope.IPAddress.family", .accessor⟩,
  ⟨"fn:1089", "Scope.IPAddress.bytes", .accessor⟩,
  -- Trait
  ⟨"fn:734", "Functor2[Result].map", .method⟩,
  ⟨"fn:735", "Applicative2[Result].pure", .method⟩,
  ⟨"fn:736", "Applicative2[Result].apply", .method⟩,
  ⟨"fn:737", "Monad2[Result].flatMap", .method⟩,
  ⟨"fn:738", "Show[Map[K, V]].show", .method⟩,
  ⟨"fn:739", "Show[Set[T]].show", .method⟩,
  ⟨"fn:740", "Semigroup[Map[K, V]].combine", .method⟩,
  ⟨"fn:741", "Monoid[Map[K, V]].empty", .method⟩,
  ⟨"fn:742", "Semigroup[Set[T]].combine", .method⟩,
  ⟨"fn:743", "Monoid[Set[T]].empty", .method⟩,
  ⟨"impl:8025", "Functor2[Result] supers", .implementation⟩,
  ⟨"impl:8083", "Applicative2[Result] supers", .implementation⟩,
  ⟨"impl:8113", "Monad2[Result] supers", .implementation⟩,
  ⟨"impl:8153", "Show[Map[K, V]] supers", .implementation⟩,
  ⟨"impl:8189", "Show[Set[T]] supers", .implementation⟩,
  ⟨"impl:8242", "Semigroup[Map[K, V]] supers", .implementation⟩,
  ⟨"impl:8258", "Monoid[Map[K, V]] supers", .implementation⟩,
  ⟨"impl:8279", "Semigroup[Set[T]] supers", .implementation⟩,
  ⟨"impl:8292", "Monoid[Set[T]] supers", .implementation⟩]

/-- 旧核の本体を持つ Range の行と核の鍵。通常側と精密側がある行は精密側の鍵を使う。 -/
def core : List (String × String) := [
  ("fn:1174", "%Range.indexValue.refined"),
  ("fn:1175", "%Range.indexValues.refined"),
  ("fn:1176", "Range.get")]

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
