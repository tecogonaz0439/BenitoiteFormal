import Benitoite.Release.Refinement.StandardKeyTyping

/-! # 標準 data の正規宣言

処理系の型検査済みの宣言順と構成子タグ順を保持する。検査の lookup、完成表の要約、
Map と Set の鍵順は同じ宣言の列から得る（設計書 07-04「Correspondence with 01-12」）。
-/
namespace Benitoite.Release.Refinement.StandardStatic

/-- 構成子の欄、依存するレコードの宣言、生成した取得と tester の鍵。 -/
structure ConstructorRow where
  args : List Ty
  fields : Option (List (String × Ty))
  accessors : List (Nat × FunName)
  tester : Option FunName

/-- 変性と制約は型検査後の metadata を保持し、構成子は宣言順で保持する。 -/
structure DataRow where
  declaration : String
  isRecord : Bool
  extensible : Bool
  metadata : DataVarianceDecl
  constructors : List (ConName × ConstructorRow)

/-- 同じ構成子の列から鍵の判定に使う宣言を作る。 -/
def DataRow.summaryDecl (key : DataName) (row : DataRow) : StandardKeyTyping.DataDecl :=
  ⟨key, row.metadata.arity, row.constructors.map fun (name, con) => (name, con.args)⟩

/-- 欄名を持たない data の構成子。 -/
def constructor (name : ConName) (args : List Ty) : ConName × ConstructorRow :=
  (name, ⟨args, none, [], none⟩)

/-- 欄名と取得の鍵を同じ列から持つ record の構成子。 -/
def record (name : ConName) (owner : String)
    (fields : List (String × Ty)) : ConName × ConstructorRow :=
  (name, ⟨fields.map Prod.snd, some fields,
    fields.zipIdx.map (fun ((field, _), index) => (index, owner ++ "." ++ field)), none⟩)

/-- `RoundingMode` の標準宣言。 -/
def roundingModeRow : DataRow :=
  ⟨"Benitoite.RoundingMode.RoundingMode", false, false, ⟨0, [], [], []⟩,
    [constructor "RoundingMode.HalfToEven" [],
     constructor "RoundingMode.HalfAwayFromZero" [],
     constructor "RoundingMode.TowardZero" [],
     constructor "RoundingMode.TowardNegativeInfinity" [],
     constructor "RoundingMode.TowardPositiveInfinity" []]⟩

/-- `ByteOrder` の標準宣言。 -/
def byteOrderRow : DataRow :=
  ⟨"Benitoite.ByteOrder.ByteOrder", false, false, ⟨0, [], [], []⟩,
    [constructor "ByteOrder.BigEndian" [],
     constructor "ByteOrder.LittleEndian" []]⟩

/-- `Refinement.CheckError` の標準宣言。 -/
def checkErrorRow : DataRow :=
  ⟨"Benitoite.Refinement.CheckError", true, false, ⟨0, [], [], []⟩,
    [record "Refinement.CheckError" "Benitoite.Refinement.CheckError" [("expected", (.base .string))]]⟩

/-- 標準 Result の構成子と推論済み変性。 -/
def resultRow : DataRow :=
  ⟨"Benitoite.Result.Result", false, false, ⟨2, [.covariant, .covariant], [], []⟩,
    [constructor "Result.Ok" [(.tvar 0)],
     constructor "Result.Error" [(.tvar 1)]]⟩

/-- 処理系の既定構成の型検査済み標準 data。 -/
def dataRows : List (DataName × DataRow) := [
  ("RoundingMode", roundingModeRow),
  ("Option", ⟨"Benitoite.Option.Option", false, false, ⟨1, [.covariant], [], []⟩,
    [constructor "Option.Some" [(.tvar 0)],
     constructor "Option.None" []]⟩),
  ("Result", resultRow),
  ("Pair", ⟨"Benitoite.Pair.Pair", false, false, ⟨2, [.covariant, .covariant], [], []⟩,
    [constructor "Pair.Pair" [(.tvar 0), (.tvar 1)]]⟩),
  ("Benitoite.Triple.Triple", ⟨"Benitoite.Triple.Triple", false, false, ⟨3, [.covariant, .covariant, .covariant], [], []⟩,
    [constructor "Benitoite.Triple.Triple.Triple" [(.tvar 0), (.tvar 1), (.tvar 2)]]⟩),
  ("Benitoite.IOErrorKind.IOErrorKind", ⟨"Benitoite.IOErrorKind.IOErrorKind", false, true, ⟨0, [], [], []⟩,
    [constructor "Benitoite.IOErrorKind.IOErrorKind.NotFound" [],
     constructor "Benitoite.IOErrorKind.IOErrorKind.PermissionDenied" [],
     constructor "Benitoite.IOErrorKind.IOErrorKind.AlreadyExists" [],
     constructor "Benitoite.IOErrorKind.IOErrorKind.IsDirectory" [],
     constructor "Benitoite.IOErrorKind.IOErrorKind.NotDirectory" [],
     constructor "Benitoite.IOErrorKind.IOErrorKind.DirectoryNotEmpty" [],
     constructor "Benitoite.IOErrorKind.IOErrorKind.InvalidUTF8" [],
     constructor "Benitoite.IOErrorKind.IOErrorKind.InvalidInput" [],
     constructor "Benitoite.IOErrorKind.IOErrorKind.Other" []]⟩),
  ("ByteOrder", byteOrderRow),
  ("Benitoite.NetworkErrorKind.NetworkErrorKind", ⟨"Benitoite.NetworkErrorKind.NetworkErrorKind", false, true, ⟨0, [], [], []⟩,
    [constructor "Benitoite.NetworkErrorKind.NetworkErrorKind.HostNotFound" [],
     constructor "Benitoite.NetworkErrorKind.NetworkErrorKind.ConnectionRefused" [],
     constructor "Benitoite.NetworkErrorKind.NetworkErrorKind.ConnectionReset" [],
     constructor "Benitoite.NetworkErrorKind.NetworkErrorKind.TimedOut" [],
     constructor "Benitoite.NetworkErrorKind.NetworkErrorKind.AddressInUse" [],
     constructor "Benitoite.NetworkErrorKind.NetworkErrorKind.InvalidHTTPData" [],
     constructor "Benitoite.NetworkErrorKind.NetworkErrorKind.InvalidInput" [],
     constructor "Benitoite.NetworkErrorKind.NetworkErrorKind.PermissionDenied" [],
     constructor "Benitoite.NetworkErrorKind.NetworkErrorKind.Other" []]⟩),
  ("Benitoite.SourceLocation.Location", ⟨"Benitoite.SourceLocation.Location", true, false, ⟨0, [], [], []⟩,
    [record "Benitoite.SourceLocation.Location" "Benitoite.SourceLocation.Location" [("file", (.base .string)), ("line", (.base .integer)), ("column", (.base .integer))]]⟩),
  ("Benitoite.Log.Level", ⟨"Benitoite.Log.Level", false, false, ⟨0, [], [], []⟩,
    [constructor "Benitoite.Log.Level.Debug" [],
     constructor "Benitoite.Log.Level.Info" [],
     constructor "Benitoite.Log.Level.Warn" [],
     constructor "Benitoite.Log.Level.Error" []]⟩),
  ("Benitoite.Log.Value", ⟨"Benitoite.Log.Value", false, false, ⟨0, [], [], []⟩,
    [constructor "Benitoite.Log.Value.Text" [(.base .string)],
     constructor "Benitoite.Log.Value.Boolean" [(.base .boolean)],
     constructor "Benitoite.Log.Value.Integer" [(.base .integer)],
     constructor "Benitoite.Log.Value.UnsignedInteger" [(.base .unsignedInteger64)],
     constructor "Benitoite.Log.Value.Float" [(.base .float)]]⟩),
  ("Benitoite.Log.Attribute", ⟨"Benitoite.Log.Attribute", true, false, ⟨0, [], [], []⟩,
    [record "Benitoite.Log.Attribute" "Benitoite.Log.Attribute" [("key", (.base .string)), ("value", (.data "Benitoite.Log.Value" []))]]⟩),
  ("Benitoite.Log.Record", ⟨"Benitoite.Log.Record", true, false, ⟨0, [], [], []⟩,
    [record "Benitoite.Log.Record" "Benitoite.Log.Record" [("level", (.data "Benitoite.Log.Level" [])), ("message", (.base .string)), ("attributes", (.list (.data "Benitoite.Log.Attribute" []))), ("location", (.data "Benitoite.SourceLocation.Location" []))]]⟩),
  ("Benitoite.Scope.CheckedHost", ⟨"Benitoite.Scope.CheckedHost", true, false, ⟨0, [], [], []⟩,
    [record "Benitoite.Scope.CheckedHost" "Benitoite.Scope.CheckedHost" [("pattern", (.base .string)), ("host", (.base .string))]]⟩),
  ("Benitoite.Scope.CheckedPath", ⟨"Benitoite.Scope.CheckedPath", true, false, ⟨0, [], [], []⟩,
    [record "Benitoite.Scope.CheckedPath" "Benitoite.Scope.CheckedPath" [("pattern", (.base .string)), ("path", (.base .string))]]⟩),
  ("Benitoite.Scope.CheckedEndpoint", ⟨"Benitoite.Scope.CheckedEndpoint", true, false, ⟨0, [], [], []⟩,
    [record "Benitoite.Scope.CheckedEndpoint" "Benitoite.Scope.CheckedEndpoint" [("hostPattern", (.base .string)), ("host", (.base .string)), ("minimumPort", (.base .integer)), ("maximumPort", (.base .integer)), ("port", (.base .integer))]]⟩),
  ("Scope.AtDetail", ⟨"Benitoite.Scope.AtDetail", true, false, ⟨0, [], [], []⟩,
    [record "Scope.AtDetail" "Benitoite.Scope.AtDetail" [("failure", (.data "Scope.AtFailure" [])), ("originalPattern", (.data "Scope.AtInput" [])), ("originalTarget", (.data "Scope.AtInput" [])), ("parsedPattern", (.data "Option" [(.data "Scope.RangeExpression" [])])), ("parsedTarget", (.data "Option" [(.data "Scope.TargetInput" [])])), ("resolvedPatterns", (.data "Option" [(.list (.data "Scope.RangeAtom" []))])), ("resolvedTarget", (.data "Option" [(.data "Scope.Target" [])])), ("patternBase", (.data "Option" [(.data "Scope.PathBase" [])])), ("targetBase", (.data "Option" [(.data "Scope.PathBase" [])]))]]⟩),
  ("Scope.AtInput", ⟨"Benitoite.Scope.AtInput", false, false, ⟨0, [], [], []⟩,
    [constructor "Scope.AtInput.Text" [(.base .string)],
     constructor "Scope.AtInput.Pattern" [(.data "Scope.RangeExpression" [])]]⟩),
  ("Scope.PathBase", ⟨"Benitoite.Scope.PathBase", false, false, ⟨0, [], [], []⟩,
    [constructor "Scope.PathBase.Root" [],
     constructor "Scope.PathBase.Cwd" [],
     constructor "Scope.PathBase.Home" [],
     constructor "Scope.PathBase.Work" [],
     constructor "Scope.PathBase.Tmp" []]⟩),
  ("Scope.AtFailure", ⟨"Benitoite.Scope.AtFailure", false, false, ⟨0, [], [], []⟩,
    [constructor "Scope.AtFailure.Unbound" [(.data "Scope.PathBase" [])],
     constructor "Scope.AtFailure.SecretsUnbound" [],
     constructor "Scope.AtFailure.InvalidPattern" [],
     constructor "Scope.AtFailure.InvalidTarget" [],
     constructor "Scope.AtFailure.DynamicCondition" [],
     constructor "Scope.AtFailure.StaticIndex" []]⟩),
  ("Scope.RangeExpression", ⟨"Benitoite.Scope.RangeExpression", false, false, ⟨0, [], [], []⟩,
    [constructor "Scope.RangeExpression.Absolute" [(.data "Scope.RangeAtom" [])],
     constructor "Scope.RangeExpression.Based" [(.data "Scope.PathBase" []), (.data "Scope.PathPattern" [])],
     constructor "Scope.RangeExpression.Secrets" []]⟩),
  ("Scope.TargetInput", ⟨"Benitoite.Scope.TargetInput", false, false, ⟨0, [], [], []⟩,
    [constructor "Scope.TargetInput.Absolute" [(.data "Scope.Target" [])],
     constructor "Scope.TargetInput.RelativePath" [(.list (.base .string))],
     constructor "Scope.TargetInput.HomePath" [(.list (.base .string))]]⟩),
  ("Scope.RangeAtom", ⟨"Benitoite.Scope.RangeAtom", false, false, ⟨0, [], [], []⟩,
    [constructor "Scope.RangeAtom.Top" [],
     constructor "Scope.RangeAtom.Path" [(.data "Scope.PathPattern" [])],
     constructor "Scope.RangeAtom.Host" [(.data "Scope.HostPattern" [])],
     constructor "Scope.RangeAtom.Endpoint" [(.data "Scope.EndpointPattern" [])]]⟩),
  ("Scope.Target", ⟨"Benitoite.Scope.Target", false, false, ⟨0, [], [], []⟩,
    [constructor "Scope.Target.Path" [(.list (.base .string))],
     constructor "Scope.Target.Host" [(.data "Scope.HostTarget" [])],
     constructor "Scope.Target.Endpoint" [(.data "Scope.Endpoint" [])]]⟩),
  ("Scope.PathPattern", ⟨"Benitoite.Scope.PathPattern", false, false, ⟨0, [], [], []⟩,
    [constructor "Scope.PathPattern.Exact" [(.list (.base .string))],
     constructor "Scope.PathPattern.Tree" [(.list (.base .string))]]⟩),
  ("Scope.NamePattern", ⟨"Benitoite.Scope.NamePattern", false, false, ⟨0, [], [], []⟩,
    [constructor "Scope.NamePattern.Exact" [(.list (.base .string))],
     constructor "Scope.NamePattern.One" [(.list (.base .string))],
     constructor "Scope.NamePattern.Many" [(.list (.base .string))]]⟩),
  ("Scope.IPFamily", ⟨"Benitoite.Scope.IPFamily", false, false, ⟨0, [], [], []⟩,
    [constructor "Scope.IPFamily.V4" [],
     constructor "Scope.IPFamily.V6" []]⟩),
  ("Scope.IPAddress", ⟨"Benitoite.Scope.IPAddress", true, false, ⟨0, [], [], []⟩,
    [record "Scope.IPAddress" "Benitoite.Scope.IPAddress" [("family", (.data "Scope.IPFamily" [])), ("bytes", .bytes)]]⟩),
  ("Scope.CIDR", ⟨"Benitoite.Scope.CIDR", true, false, ⟨0, [], [], []⟩,
    [record "Scope.CIDR" "Benitoite.Scope.CIDR" [("family", (.data "Scope.IPFamily" [])), ("network", .bytes), ("prefixLength", (.base .integer))]]⟩),
  ("Scope.IPPattern", ⟨"Benitoite.Scope.IPPattern", false, false, ⟨0, [], [], []⟩,
    [constructor "Scope.IPPattern.Exact" [(.data "Scope.IPAddress" [])],
     constructor "Scope.IPPattern.CIDR" [(.data "Scope.CIDR" [])]]⟩),
  ("Scope.HostTarget", ⟨"Benitoite.Scope.HostTarget", false, false, ⟨0, [], [], []⟩,
    [constructor "Scope.HostTarget.Name" [(.list (.base .string))],
     constructor "Scope.HostTarget.IP" [(.data "Scope.IPAddress" [])]]⟩),
  ("Scope.HostPattern", ⟨"Benitoite.Scope.HostPattern", false, false, ⟨0, [], [], []⟩,
    [constructor "Scope.HostPattern.Name" [(.data "Scope.NamePattern" [])],
     constructor "Scope.HostPattern.IP" [(.data "Scope.IPPattern" [])]]⟩),
  ("Scope.PortRange", ⟨"Benitoite.Scope.PortRange", true, false, ⟨0, [], [], []⟩,
    [record "Scope.PortRange" "Benitoite.Scope.PortRange" [("minimum", (.base .integer)), ("maximum", (.base .integer))]]⟩),
  ("Scope.Endpoint", ⟨"Benitoite.Scope.Endpoint", true, false, ⟨0, [], [], []⟩,
    [record "Scope.Endpoint" "Benitoite.Scope.Endpoint" [("host", (.data "Scope.HostTarget" [])), ("port", (.base .integer))]]⟩),
  ("Scope.EndpointPattern", ⟨"Benitoite.Scope.EndpointPattern", true, false, ⟨0, [], [], []⟩,
    [record "Scope.EndpointPattern" "Benitoite.Scope.EndpointPattern" [("host", (.data "Scope.HostPattern" [])), ("ports", (.data "Scope.PortRange" []))]]⟩),
  ("Scope.ScopeError", ⟨"Benitoite.Scope.ScopeError", false, false, ⟨0, [], [], []⟩,
    [constructor "Scope.ScopeError.InvalidPattern" [(.base .string), (.base .string)],
     constructor "Scope.ScopeError.InvalidTarget" [(.base .string), (.base .string)],
     constructor "Scope.ScopeError.InvalidPortRange" [(.base .integer), (.base .integer)],
     constructor "Scope.ScopeError.InvalidPort" [(.base .integer)],
     constructor "Scope.ScopeError.OutsideScope" [(.base .string), (.base .string)],
     constructor "Scope.ScopeError.PortOutsideScope" [(.base .integer), (.base .integer), (.base .integer)],
     constructor "Scope.ScopeError.At" [(.data "Scope.AtDetail" [])]]⟩),
  ("Benitoite.IO.File.Info", ⟨"Benitoite.IO.File.Info", true, false, ⟨0, [], [], []⟩,
    [record "Benitoite.IO.File.Info" "Benitoite.IO.File.Info" [("kind", (.data "Benitoite.IO.File.EntryKind" [])), ("size", (.base .integer)), ("modified", (.data "Benitoite.Time.Instant" []))]]⟩),
  ("Benitoite.IO.File.EntryKind", ⟨"Benitoite.IO.File.EntryKind", false, false, ⟨0, [], [], []⟩,
    [constructor "Benitoite.IO.File.EntryKind.RegularFile" [],
     constructor "Benitoite.IO.File.EntryKind.Directory" [],
     constructor "Benitoite.IO.File.EntryKind.SymbolicLink" [],
     constructor "Benitoite.IO.File.EntryKind.Other" []]⟩),
  ("Benitoite.IO.File.WriteMode", ⟨"Benitoite.IO.File.WriteMode", false, false, ⟨0, [], [], []⟩,
    [constructor "Benitoite.IO.File.WriteMode.Replace" [],
     constructor "Benitoite.IO.File.WriteMode.Append" []]⟩),
  ("Benitoite.Network.Http.Request", ⟨"Benitoite.Network.Http.Request", true, false, ⟨0, [], [], []⟩,
    [record "Benitoite.Network.Http.Request" "Benitoite.Network.Http.Request" [("method", (.base .string)), ("path", (.base .string)), ("query", (.list (.data "Pair" [(.base .string), (.base .string)]))), ("headers", (.list (.data "Pair" [(.base .string), (.base .string)]))), ("body", .bytes)]]⟩),
  ("Http.Response", ⟨"Benitoite.Network.Http.Response", true, false, ⟨0, [], [], []⟩,
    [record "Http.Response" "Benitoite.Network.Http.Response" [("status", (.base .integer)), ("headers", (.list (.data "Pair" [(.base .string), (.base .string)]))), ("body", .bytes)]]⟩),
  ("Http.ClientRequest", ⟨"Benitoite.Network.Http.ClientRequest", true, false, ⟨0, [], [], []⟩,
    [record "Http.ClientRequest" "Benitoite.Network.Http.ClientRequest" [("method", (.base .string)), ("url", (.base .string)), ("headers", (.list (.data "Pair" [(.base .string), (.base .string)]))), ("body", .bytes), ("timeoutMilliseconds", (.base .integer))]]⟩),
  ("Http.RequestCheckError", ⟨"Benitoite.Network.Http.RequestCheckError", false, false, ⟨0, [], [], []⟩,
    [constructor "Http.RequestCheckError.InvalidUrl" [(.base .string)],
     constructor "Http.RequestCheckError.Scope" [(.data "Scope.ScopeError" [])]]⟩),
  ("Benitoite.Time.Instant", ⟨"Benitoite.Time.Instant", true, false, ⟨0, [], [], []⟩,
    [record "Benitoite.Time.Instant" "Benitoite.Time.Instant" [("unixNanoseconds", (.base .integer))]]⟩),
  ("Benitoite.Time.DateTime", ⟨"Benitoite.Time.DateTime", true, false, ⟨0, [], [], []⟩,
    [record "Benitoite.Time.DateTime" "Benitoite.Time.DateTime" [("year", (.base .integer)), ("month", (.base .integer)), ("day", (.base .integer)), ("hour", (.base .integer)), ("minute", (.base .integer)), ("second", (.base .integer)), ("nanosecond", (.base .integer)), ("offsetMinutes", (.base .integer))]]⟩),
  ("Benitoite.Json.Value", ⟨"Benitoite.Json.Value", false, false, ⟨0, [], [], []⟩,
    [constructor "Benitoite.Json.Value.Null" [],
     constructor "Benitoite.Json.Value.Boolean" [(.base .boolean)],
     constructor "Benitoite.Json.Value.Integer" [(.base .integer)],
     constructor "Benitoite.Json.Value.Float" [(.base .float)],
     constructor "Benitoite.Json.Value.String" [(.base .string)],
     constructor "Benitoite.Json.Value.Array" [(.list (.data "Benitoite.Json.Value" []))],
     constructor "Benitoite.Json.Value.Object" [(.map (.base .string) (.data "Benitoite.Json.Value" []))]]⟩),
  ("Benitoite.Json.ParseError", ⟨"Benitoite.Json.ParseError", true, true, ⟨0, [], [], []⟩,
    [record "Benitoite.Json.ParseError" "Benitoite.Json.ParseError" [("line", (.base .integer)), ("column", (.base .integer)), ("message", (.base .string))]]⟩),
  ("Benitoite.String.PatternErrorReason", ⟨"Benitoite.String.PatternErrorReason", false, true, ⟨0, [], [], []⟩,
    [constructor "Benitoite.String.PatternErrorReason.Malformed" [],
     constructor "Benitoite.String.PatternErrorReason.OutsideDialect" [],
     constructor "Benitoite.String.PatternErrorReason.NestedQuantifier" [],
     constructor "Benitoite.String.PatternErrorReason.RepeatLimit" [],
     constructor "Benitoite.String.PatternErrorReason.SizeLimit" [],
     constructor "Benitoite.String.PatternErrorReason.DepthLimit" []]⟩),
  ("Benitoite.String.PatternError", ⟨"Benitoite.String.PatternError", true, true, ⟨0, [], [], []⟩,
    [record "Benitoite.String.PatternError" "Benitoite.String.PatternError" [("position", (.base .integer)), ("reason", (.data "Benitoite.String.PatternErrorReason" []))]]⟩),
  ("Benitoite.Trait.Ordering", ⟨"Benitoite.Trait.Ordering", false, false, ⟨0, [], [], []⟩,
    [constructor "Benitoite.Trait.Ordering.Less" [],
     constructor "Benitoite.Trait.Ordering.Equal" [],
     constructor "Benitoite.Trait.Ordering.Greater" []]⟩),
  ("Benitoite.IO.Process.Command", ⟨"Benitoite.IO.Process.Command", true, false, ⟨0, [], [], []⟩,
    [record "Benitoite.IO.Process.Command" "Benitoite.IO.Process.Command" [("program", (.base .string)), ("arguments", (.list (.base .string))), ("workingDirectory", (.data "Option" [(.base .string)])), ("environment", (.map (.base .string) (.base .string))), ("input", (.data "Option" [(.base .string)]))]]⟩),
  ("Benitoite.IO.Process.Output", ⟨"Benitoite.IO.Process.Output", true, false, ⟨0, [], [], []⟩,
    [record "Benitoite.IO.Process.Output" "Benitoite.IO.Process.Output" [("exitCode", (.base .integer)), ("standardOutput", (.base .string)), ("standardError", (.base .string))]]⟩),
  ("Benitoite.Csv.ParseError", ⟨"Benitoite.Csv.ParseError", true, true, ⟨0, [], [], []⟩,
    [record "Benitoite.Csv.ParseError" "Benitoite.Csv.ParseError" [("line", (.base .integer)), ("message", (.base .string))]]⟩),
  ("Benitoite.Json.Codec.PathPart", ⟨"Benitoite.Json.Codec.PathPart", false, false, ⟨0, [], [], []⟩,
    [constructor "Benitoite.Json.Codec.PathPart.Field" [(.base .string)],
     constructor "Benitoite.Json.Codec.PathPart.Index" [(.base .integer)],
     constructor "Benitoite.Json.Codec.PathPart.Key" [(.base .string)]]⟩),
  ("Benitoite.Json.Codec.ConversionError", ⟨"Benitoite.Json.Codec.ConversionError", true, true, ⟨0, [], [], []⟩,
    [record "Benitoite.Json.Codec.ConversionError" "Benitoite.Json.Codec.ConversionError" [("path", (.list (.data "Benitoite.Json.Codec.PathPart" []))), ("expected", (.base .string)), ("found", (.base .string)), ("reason", (.base .string))]]⟩),
  ("Benitoite.Test.Property.Gen", ⟨"Benitoite.Test.Property.Gen", true, false, ⟨1, [.covariant], [], []⟩,
    [record "Benitoite.Test.Property.Gen" "Benitoite.Test.Property.Gen" [("run", (.fn ["generator", "size"] [(.opaque "Benitoite.IO.Random.Generator" .top), (.base .integer)] (.data "Pair" [(.tvar 0), (.opaque "Benitoite.IO.Random.Generator" .top)]) Eff.empty))]]⟩),
  ("Benitoite.Test.Property.Shrinker", ⟨"Benitoite.Test.Property.Shrinker", true, false, ⟨1, [.invariant], [], []⟩,
    [record "Benitoite.Test.Property.Shrinker" "Benitoite.Test.Property.Shrinker" [("candidates", (.fn ["value"] [(.tvar 0)] (.data "Benitoite.Test.Property.ShrinkStep" [(.tvar 0)]) Eff.empty))]]⟩),
  ("Benitoite.Test.Property.ShrinkStep", ⟨"Benitoite.Test.Property.ShrinkStep", false, false, ⟨1, [.covariant], [], []⟩,
    [constructor "Benitoite.Test.Property.ShrinkStep.Done" [],
     constructor "Benitoite.Test.Property.ShrinkStep.Yield" [(.tvar 0), (.fn [] [] (.data "Benitoite.Test.Property.ShrinkStep" [(.tvar 0)]) Eff.empty)],
     constructor "Benitoite.Test.Property.ShrinkStep.Skip" [(.fn [] [] (.data "Benitoite.Test.Property.ShrinkStep" [(.tvar 0)]) Eff.empty)]]⟩),
  ("Benitoite.Test.Property.Config", ⟨"Benitoite.Test.Property.Config", true, false, ⟨0, [], [], []⟩,
    [record "Benitoite.Test.Property.Config" "Benitoite.Test.Property.Config" [("seed", (.base .integer)), ("trials", (.base .integer)), ("size", (.base .integer)), ("maxShrinks", (.base .integer)), ("maxShrinkWork", (.base .integer))]]⟩),
  ("Benitoite.Test.Property.Counterexample", ⟨"Benitoite.Test.Property.Counterexample", true, false, ⟨1, [.covariant], [], []⟩,
    [record "Benitoite.Test.Property.Counterexample" "Benitoite.Test.Property.Counterexample" [("config", (.data "Benitoite.Test.Property.Config" [])), ("trial", (.base .integer)), ("original", (.tvar 0)), ("reduced", (.tvar 0)), ("originalMessage", (.base .string)), ("message", (.base .string)), ("shrinks", (.base .integer)), ("shrinkWork", (.base .integer)), ("limitReached", (.base .boolean)), ("libraryVersion", (.base .string))]]⟩),
  ("Benitoite.Test.Property.CheckFailure", ⟨"Benitoite.Test.Property.CheckFailure", false, false, ⟨1, [.covariant], [], []⟩,
    [constructor "Benitoite.Test.Property.CheckFailure.InvalidConfig" [(.base .string)],
     constructor "Benitoite.Test.Property.CheckFailure.Falsified" [(.data "Benitoite.Test.Property.Counterexample" [(.tvar 0)])]]⟩),
  ("Benitoite.Range.CheckedInteger", ⟨"Benitoite.Range.CheckedInteger", true, false, ⟨0, [], [], []⟩,
    [record "Benitoite.Range.CheckedInteger" "Benitoite.Range.CheckedInteger" [("minimum", (.base .integer)), ("maximum", (.base .integer)), ("value", (.base .integer))]]⟩),
  ("Benitoite.Range.RangeError", ⟨"Benitoite.Range.RangeError", false, false, ⟨0, [], [], []⟩,
    [constructor "Benitoite.Range.RangeError.InvalidBounds" [(.base .integer), (.base .integer)],
     constructor "Benitoite.Range.RangeError.OutOfRange" [(.base .integer), (.base .integer), (.base .integer)]]⟩),
  ("Benitoite.Range.CheckedLength", ⟨"Benitoite.Range.CheckedLength", true, false, ⟨1, [.invariant], [], []⟩,
    [record "Benitoite.Range.CheckedLength" "Benitoite.Range.CheckedLength" [("minimum", (.base .integer)), ("maximum", (.base .integer)), ("length", (.base .integer)), ("values", (.list (.tvar 0)))]]⟩),
  ("Benitoite.Range.LengthError", ⟨"Benitoite.Range.LengthError", false, false, ⟨0, [], [], []⟩,
    [constructor "Benitoite.Range.LengthError.InvalidBounds" [(.base .integer), (.base .integer)],
     constructor "Benitoite.Range.LengthError.OutOfRange" [(.base .integer), (.base .integer), (.base .integer)]]⟩),
  ("Benitoite.Range.CheckedIndex", ⟨"Benitoite.Range.CheckedIndex", true, false, ⟨1, [.invariant], [], []⟩,
    [record "Benitoite.Range.CheckedIndex" "Benitoite.Range.CheckedIndex" [("values", (.list (.tvar 0))), ("index", (.base .integer)), ("element", (.tvar 0))]]⟩),
  ("Benitoite.Range.IndexError", ⟨"Benitoite.Range.IndexError", false, false, ⟨0, [], [], []⟩,
    [constructor "Benitoite.Range.IndexError.OutOfBounds" [(.base .integer), (.base .integer)]]⟩),
  ("Benitoite.NonEmptyList.EmptyListError", ⟨"Benitoite.NonEmptyList.EmptyListError", false, false, ⟨0, [], [], []⟩,
    [constructor "Benitoite.NonEmptyList.EmptyListError.EmptyList" []]⟩),
  ("Refinement.CheckError", checkErrorRow)]

end Benitoite.Release.Refinement.StandardStatic
