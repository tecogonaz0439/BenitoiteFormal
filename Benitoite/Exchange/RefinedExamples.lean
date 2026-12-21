import Benitoite.Exchange.Convert
import Benitoite.Exchange.FormationTypes

/-! # 篩・依存列・証明書の交換の例

構文の読者と変換の境界で、篩と束縛の位置を保持し、未知の欄と証明書の重複する鍵を拒否する。
-/
namespace Benitoite.Exchange.RefinedExamples
open Lean Benitoite.Release.Refinement

/-! JSON の字面は encodeTy と RefinedJson の派生 ToJson の欄名から書く。
期待値は TermSyntax の構成子から独立に書き、符号化した値を入力に使わない。
ここで確かめるのは構文の交換であり、述語の sort や型形成の受理ではない。
-/

private def predicateJsonExamples : List (String × Pred) := [
  -- Benitoite.Release.Refinement.Pred.truth
  (r#""truth""#, .truth),
  -- Benitoite.Release.Refinement.Pred.falsity
  (r#""falsity""#, .falsity),
  -- Benitoite.Release.Refinement.Pred.eq
  (r#"{"eq":{"left":{"var":{"index":0}},"right":{"integer":{"value":2}}}}"#,
    .eq (.var 0) (.integer 2)),
  -- Benitoite.Release.Refinement.Pred.le
  (r#"{"le":{"left":{"integer":{"value":0}},"right":{"var":{"index":0}}}}"#,
    .le (.integer 0) (.var 0)),
  -- Benitoite.Release.Refinement.Pred.lt
  (r#"{"lt":{"left":{"var":{"index":0}},"right":{"integer":{"value":3}}}}"#,
    .lt (.var 0) (.integer 3)),
  -- Benitoite.Release.Refinement.Pred.compare
  (r#"{"compare":{"sort":"character","operation":"ne","left":{"var":{"index":0}},"right":{"character":{"value":97}}}}"#,
    .compare .character .ne (.var 0) (.character 'a')),
  -- Benitoite.Release.Refinement.Pred.floatClass
  (r#"{"floatClass":{"width":"binary32","category":"negativeZero","value":{"var":{"index":0}}}}"#,
    .floatClass .binary32 .negativeZero (.var 0)),
  -- Benitoite.Release.Refinement.Pred.decimalRepresented
  (r#"{"decimalRepresented":{"value":{"var":{"index":0}}}}"#,
    .decimalRepresented (.var 0)),
  -- Benitoite.Release.Refinement.Pred.charactersIn
  (r#"{"charactersIn":{"text":{"var":{"index":0}},"lo":97,"hi":122}}"#,
    .charactersIn (.var 0) 'a' 'z'),
  -- Benitoite.Release.Refinement.Pred.member
  (r#"{"member":{"kind":"path","value":{"var":{"index":0}},"range":"secrets"}}"#,
    .member .path (.var 0) .secrets),
  -- Benitoite.Release.Refinement.Pred.constructorIs
  (r#"{"constructorIs":{"value":{"var":{"index":0}},"constructor":"Option.Some"}}"#,
    .constructorIs (.var 0) "Option.Some"),
  -- Benitoite.Release.Refinement.Pred.and
  (r#"{"and":{"left":"truth","right":"falsity"}}"#, .and .truth .falsity),
  -- Benitoite.Release.Refinement.Pred.or
  (r#"{"or":{"left":"falsity","right":"truth"}}"#, .or .falsity .truth),
  -- Benitoite.Release.Refinement.Pred.not
  (r#"{"not":{"argument":"falsity"}}"#, .not .falsity)
]

private def termJsonExamples : List (String × Benitoite.Release.Refinement.Term) := [
  -- Benitoite.Release.Refinement.Term.var
  (r#"{"var":{"index":2}}"#, .var 2),
  -- Benitoite.Release.Refinement.Term.integer
  (r#"{"integer":{"value":-3}}"#, .integer (-3)),
  -- Benitoite.Release.Refinement.Term.character
  (r#"{"character":{"value":12354}}"#, .character 'あ'),
  -- Benitoite.Release.Refinement.Term.float64
  (r#"{"float64":{"bits":"7"}}"#, .float64 7),
  -- Benitoite.Release.Refinement.Term.float32
  (r#"{"float32":{"bits":9}}"#, .float32 9),
  -- Benitoite.Release.Refinement.Term.decimal
  (r#"{"decimal":{"coefficient":-12,"scale":1}}"#, .decimal (-12) 1),
  -- Benitoite.Release.Refinement.Term.boolean
  (r#"{"boolean":{"value":false}}"#, .boolean false),
  -- Benitoite.Release.Refinement.Term.unitValue
  (r#""unitValue""#, .unitValue),
  -- Benitoite.Release.Refinement.Term.string
  (r#"{"string":{"value":"あ"}}"#, .string "あ"),
  -- Benitoite.Release.Refinement.Term.listValue
  (r#"{"listValue":{"elements":[{"integer":{"value":1}},null]}}"#,
    .listValue [some (.integer 1), none]),
  -- Benitoite.Release.Refinement.Term.bytesValue
  (r#"{"bytesValue":{"bytes":[0,255]}}"#, .bytesValue [0, 255]),
  -- Benitoite.Release.Refinement.Term.mapValue
  (r#"{"mapValue":{"keys":[{"integer":{"value":1}}],"values":[null]}}"#,
    .mapValue [some (.integer 1)] [none]),
  -- Benitoite.Release.Refinement.Term.setValue
  (r#"{"setValue":{"elements":[null,{"integer":{"value":2}}]}}"#,
    .setValue [none, some (.integer 2)]),
  -- Benitoite.Release.Refinement.Term.dataValue
  (r#"{"dataValue":{"constructor":"Option.Some","fields":[null]}}"#,
    .dataValue "Option.Some" [none]),
  -- Benitoite.Release.Refinement.Term.targetValue
  (r#"{"targetValue":{"bases":{"root":[],"cwd":["data"],"home":[],"work":null,"tmp":null,"secrets":null},"target":{"path":{"w":["data","file"]}}}}"#,
    .targetValue (some ⟨[], ["data"], [], none, none, none⟩) (.path ["data", "file"])),
  -- Benitoite.Release.Refinement.Term.field
  (r#"{"field":{"ref":{"owner":"Pair","constructor":"Pair.Pair","position":1,"result":"integer"},"receiver":{"var":{"index":0}}}}"#,
    .field ⟨"Pair", "Pair.Pair", 1, .integer⟩ (.var 0)),
  -- Benitoite.Release.Refinement.Term.measure
  (r#"{"measure":{"operation":"listLength","argument":{"var":{"index":0}}}}"#,
    .measure .listLength (.var 0)),
  -- Benitoite.Release.Refinement.Term.add
  (r#"{"add":{"left":{"var":{"index":0}},"right":{"integer":{"value":1}}}}"#,
    .add (.var 0) (.integer 1)),
  -- Benitoite.Release.Refinement.Term.neg
  (r#"{"neg":{"argument":{"var":{"index":0}}}}"#, .neg (.var 0)),
  -- Benitoite.Release.Refinement.Term.scale
  (r#"{"scale":{"coefficient":-2,"argument":{"var":{"index":1}}}}"#,
    .scale (-2) (.var 1))
]

private def refinedJsonText (predicate : String) : String :=
  r#"{"refined":{"base":{"base":{"name":"Integer"}},"predicate":"# ++ predicate ++ "}}"

private def predicateJsonPreserved (text : String) (expected : Pred) : Bool :=
  match Json.parse (refinedJsonText text) with
  | .error _ => false
  | .ok input => match decodeTy input with
    | .error _ => false
    | .ok ty =>
      ty == .refined (.base "Integer") expected &&
      encodeTy ty == input &&
      match ty.toRelease with
      | .ok (.refined (.base .integer) actual) =>
        predEq actual expected &&
        match fromTy [] (.refined (.base .integer) actual) with
        | .ok back => back == ty
        | .error _ => false
      | _ => false

#guard predicateJsonExamples.all fun (text, expected) => predicateJsonPreserved text expected

-- Term の各行も同じ decodeTy の入口へ通し、eq の左項の構造を全て比較する。
#guard termJsonExamples.all fun (text, expected) =>
  predicateJsonPreserved
    (r#"{"eq":{"left":"# ++ text ++ r#", "right":{"var":{"index":0}}}}"#)
    (.eq expected (.var 0))

private def invalidPredicateJsonExamples : List String := [
  -- Pred: 未知のタグ、二項述語の必須の右項の欠落。
  r#"{"unknownPredicate":{}}"#,
  r#"{"eq":{"left":{"var":{"index":0}}}}"#,
  -- Term: 未知のタグ、Unicode のサロゲート、負の binary32 のビット列。
  r#"{"decimalRepresented":{"value":{"unknownTerm":{}}}}"#,
  r#"{"charactersIn":{"text":{"var":{"index":0}},"lo":55296,"hi":122}}"#,
  r#"{"floatClass":{"width":"binary32","category":"finite","value":{"float32":{"bits":-1}}}}"#
]

#guard invalidPredicateJsonExamples.all fun text =>
  match Json.parse (refinedJsonText text) with
  | .ok input => !(decodeTy input).isOk
  | .error _ => false

private def dependentType : Ty :=
  .dependentFn ["limit", "value"] [.base "Integer", .refined (.base "Integer") (.le (.var 0) (.var 1))]
    (.refined (.base "Integer") (.le (.var 0) (.var 2))) []

#guard match (fromJson? (toJson dependentType) : Except String Ty) with
  | .ok actual => actual == dependentType
  | .error _ => false
#guard match dependentType.toRelease >>= fromTy [] with
  | .ok actual => actual == dependentType
  | .error _ => false

#guard match FormationTypes.formedTy [] dependentType with
  | .ok ⟨.dependentFn (.param "limit" (.base .integer)
      (.param "value" (.refined (.base .integer) (.le (.var 0) (.var 1)))
        (.done (.refined (.base .integer) (.le (.var 0) (.var 2))) _))), _⟩ => true
  | _ => false

private def nestedFailure : Eff := [.fail (.fn [] [] (.base "Integer") [.rho 0])]
#guard !(FormationTypes.formedEff [] nestedFailure).isOk
#guard (FormationTypes.formedEff [.rho 0] nestedFailure).isOk

private def scopedType : Ty := .scoped "Scope.PathIn" .path (.fixed (.based .work (.tree ["data"])))
#guard match scopedType.toRelease with
  | .ok (.scoped "Scope.PathIn" .path (.fixed (.based .work (.tree ["data"])))) => true
  | _ => false

#guard match FormationTypes.formedTys [] [.refined (.base "Integer8") .truth, scopedType] with
  | .ok ⟨[.refined (.base .integer8) .truth, .scoped "Scope.PathIn" .path _], _⟩ => true
  | _ => false

private def header : Header := {
  tparams := [(false, false)], tparamKinds := [.constructor 1], neffs := 0, effParams := [],
  names := ["value"], params := [.base "Integer"], ret := .base "Integer", eff := [],
  rangeParams := [.host], proofSteps := some 17 }
#guard header.typeContext.isOk
#guard !(({header with tparamKinds := []} : Header).typeContext).isOk
#guard (validateSyntaxFields (toJson header)).isOk
private def extraHeader : Json := match toJson header with
  | .obj xs => Json.mkObj (xs.toArray.toList ++ [("extra", Json.null)])
  | j => j
#guard !(validateSyntaxFields extraHeader).isOk

/-! Rust が型付きの入力を作る前に拒否した入力の行は、書き出しと同じ形の `rustDiagnostic` を持ってよい。
検査済みの行の同じ欄と、形の違う診断は拒否する。 -/
private def rejectedInput (excluded : List String) : Benitoite.Exchange.Input := {
  dataTypes := [], group := "golden", name := "rejected.bnt", excluded, definitions := [],
  constants := [], ops := [], effects := [], primOps := [], classes := [], impls := [],
  scopeAcceptance := .null, issuerEffects := [], handlerObservations := [] }
private def withRustDiagnostic (excluded : List String) (diagnostic : Json) : Json :=
  (toJson (rejectedInput excluded)).mergeObj (Json.mkObj [("rustDiagnostic", diagnostic)])
private def rustLocation (path : Json) : Json :=
  Json.mkObj [("source", toJson "testdata/rejected.bnt"), ("start", toJson (73 : Nat)), ("end", toJson (84 : Nat)),
    ("path", path), ("index", .null)]
#guard (validateSyntaxFields (withRustDiagnostic ["Some(E0108)"]
  (Json.mkObj [("code", toJson "E0108"), ("location", rustLocation .null)]))).isOk
#guard (validateSyntaxFields (withRustDiagnostic ["Some(E0922)"]
  (Json.mkObj [("code", toJson "E0922"), ("location", .null)]))).isOk
#guard !(validateSyntaxFields (withRustDiagnostic []
  (Json.mkObj [("code", toJson "E0108"), ("location", rustLocation .null)]))).isOk
#guard !(validateSyntaxFields (withRustDiagnostic ["Some(E0108)"]
  (Json.mkObj [("code", toJson "E0108"), ("location", rustLocation (toJson [(0 : Nat)]))]))).isOk
#guard !(validateSyntaxFields (withRustDiagnostic ["Some(E0108)"]
  (Json.mkObj [("code", toJson "E0108"), ("location", .null), ("detail", .null)]))).isOk

#guard (validateIntegerConstants (toJson (Benitoite.Release.Refinement.Term.integer 9223372036854775808))).isOk
#guard !(validateIntegerConstants (toJson (Expr.literal (.integer 9223372036854775808)))).isOk

#guard ((fromHeader [] [] 0 [] [] (.base .unit) Benitoite.Release.Refinement.Eff.empty [.host]).map (·.rangeParams)).toOption == some [Benitoite.Scope.Domain.Kind.host]

private def method : SurfaceDef := {
  package := "root", coverageView := [], header := {header with rangeParams := [], proofSteps := none},
  body := .empty, dictParams := [], implementation := some "Implementation", method := some "method", supers := [] }
#guard method.toSurface.isOk
#guard (({method with header := {method.header with rangeParams := [.host]}} : SurfaceDef).toSurface.map (·.rangeParams)).toOption == some [Benitoite.Scope.Domain.Kind.host]
#guard !(({method with header := {method.header with proofSteps := some 17}} : SurfaceDef).toSurface).isOk

private def certificate : LogicCertificateEntry := ⟨[0, 0, 1, 0], 0, .use 0, []⟩
#guard (LogicCertificateEntry.validate [certificate]).isOk
#guard !(LogicCertificateEntry.validate [certificate, certificate]).isOk
#guard (LogicCertificateEntry.validate [certificate, {certificate with index := 1}]).isOk

#guard match (Expr.externalName 3 []).toSurface with
  | .ok (.externalName (.mk 3) []) => true
  | _ => false
#guard match (Ty.external 2 []).toRelease with
  | .ok (.external (.mk 2) []) => true
  | _ => false

/-! 正規表現の木の JSON は後置の並びであり、連接と選択の子を書いた順に読む。
期待値は構成子で書き、符号化した値を入力に使わない。 -/
private def regexJsonExamples : List (String × Regex) := [
  ("[2, 97, 97, 2, 98, 98, 4, 2]", .concat [.charClass [(97, 97)], .charClass [(98, 98)]]),
  ("[2, 97, 97, 2, 98, 98, 2, 99, 99, 5, 3]",
    .alt [.charClass [(97, 97)], .charClass [(98, 98)], .charClass [(99, 99)]]),
  ("[2, 97, 97, 2, 98, 98, 9, 1, 0, 4, 2]",
    .concat [.charClass [(97, 97)], .repeat (.charClass [(98, 98)]) 1 none]),
  ("[2, 97, 97, 3, 2, 48, 57, 97, 122, 9, 1, 4, 4, 2]",
    .concat [.charClass [(97, 97)], .repeat (.charClass [(48, 57), (97, 122)]) 1 (some 3)])
]

#guard regexJsonExamples.all fun (text, expected) =>
  match (Json.parse text >>= fromJson? : Except String Regex) with
  | .ok r => decide (r = expected)
  | .error _ => false

#guard regexJsonExamples.all fun (_, expected) =>
  match (fromJson? (toJson expected) : Except String Regex) with
  | .ok r => decide (r = expected)
  | .error _ => false

/-! 処理系が `ab` から `ab+` への包含に出す証人を、JSON から読んで検査する。 -/
private def inclusionWitnessJson : String :=
  "[{\"pos\": [[2, 97, 97, 2, 98, 98, 4, 2]], \"neg\": [[2, 97, 97, 2, 98, 98, 9, 1, 0, 4, 2]]}, " ++
  "{\"pos\": [[0]], \"neg\": []}, " ++
  "{\"pos\": [[2, 98, 98]], \"neg\": [[2, 98, 98, 9, 1, 0]]}, " ++
  "{\"pos\": [[1]], \"neg\": [[2, 98, 98, 9, 0, 0]]}]"

#guard match (Json.parse inclusionWitnessJson >>= fromJson? : Except String (List RegexState)),
    Regex.parse "ab", Regex.parse "ab+" with
  | .ok witness, some pos, some neg => Regex.checkWitness [pos] [neg] witness
  | _, _, _ => false

end Benitoite.Exchange.RefinedExamples
