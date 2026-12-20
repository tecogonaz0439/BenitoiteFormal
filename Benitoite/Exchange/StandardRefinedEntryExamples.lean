import Benitoite.Exchange.ProofRecheck
import Benitoite.Exchange.StandardCatalog

/-! # 精密な標準宣言を持つ交換入力の実入口の例

JSON の字面は Exchange.Syntax.encodeTy と RefinedJson の欄から書き、
同じ復号結果を prepare と checkProgramAccepted へ渡す（設計書 07-04「Properties proved」）。
-/
namespace Benitoite.Exchange.StandardRefinedEntryExamples
open Lean hiding Term
open CheckInput
open Benitoite.Release.Refinement.Surface

private def mapJson : String := r#"
{
  "input": {
    "dataTypes": [],
    "group": "refinement_domains",
    "name": "map",
    "excluded": [],
    "definitions": [
      {
        "name": "probe (fn:0)",
        "annotations": {},
        "scope": {
          "inScope": {
            "surface": {
              "package": "root",
              "coverageView": [],
              "header": {
                "tparams": [],
                "tparamKinds": [],
                "neffs": 0,
                "effParams": [],
                "names": ["xs","f"],
                "params": [
                  {"list":{"elem":{"base":{"name":"Integer"}}}},
                  {"fn":{"names":["value"],"params":[{"base":{"name":"Integer"}}],"ret":{"base":{"name":"Integer"}},"eff":[]}}
                ],
                "ret": {"refined":{"base":{"list":{"elem":{"base":{"name":"Integer"}}}},"predicate":{"eq":{"left":{"measure":{"operation":"listLength","argument":{"var":{"index":0}}}},"right":{"measure":{"operation":"listLength","argument":{"var":{"index":2}}}}}}}},
                "eff": [],
                "rangeParams": [],
                "proofSteps": null
              },
              "body": {
                "last": {
                  "expr": {
                    "call": {
                      "callee": {"funName":{"name":"fn:103","tys":[{"base":{"name":"Integer"}},{"base":{"name":"Integer"}}],"effs":[[]],"ranges":[]}},
                      "labels": ["xs","f"],
                      "positions": [0,1],
                      "args": [{"local":{"index":1}},{"local":{"index":0}}]
                    }
                  }
                }
              },
              "dictParams": [],
              "implementation": null,
              "method": null,
              "supers": []
            },
            "core": {
              "header": {
                "tparams": [],
                "tparamKinds": [],
                "neffs": 0,
                "effParams": [],
                "names": ["xs","f"],
                "params": [
                  {"list":{"elem":{"base":{"name":"Integer"}}}},
                  {"fn":{"names":["value"],"params":[{"base":{"name":"Integer"}}],"ret":{"base":{"name":"Integer"}},"eff":[]}}
                ],
                "ret": {"refined":{"base":{"list":{"elem":{"base":{"name":"Integer"}}}},"predicate":{"eq":{"left":{"measure":{"operation":"listLength","argument":{"var":{"index":0}}}},"right":{"measure":{"operation":"listLength","argument":{"var":{"index":2}}}}}}}},
                "eff": [],
                "rangeParams": [],
                "proofSteps": null
              },
              "body": {"ret":{"value":{"const":{"value":"unit"}}}},
              "lambdaEffects": [],
              "supers": []
            }
          }
        }
      }
    ],
    "constants": [],
    "ops": [],
    "effects": [],
    "primOps": [],
    "classes": [],
    "impls": [],
    "scopeAcceptance": null,
    "patternConstants": [],
    "candidates": [],
    "aliases": [],
    "records": [],
    "testers": [],
    "externals": [],
    "issuerEffects": [],
    "handlerObservations": [],
    "logicCertificates": []
  },
  "builtins": {
    "group": "refinement_domains",
    "name": "map",
    "prims": [],
    "effects": [],
    "resources": [],
    "dataDecls": [],
    "summaries": [],
    "statePure": [],
    "supplementalData": [],
    "supplementalPrims": [],
    "effKinds": [],
    "valKinds": [],
    "admitsR": [],
    "valContents": [],
    "opaqueNames": []
  },
  "stdlib": {
    "group": "refinement_domains",
    "name": "map",
    "functions": [
      {
        "name": "fn:103",
        "bodyKey":"%List.map.refined",
        "header": {
          "tparams": [[false,false],[false,false]],
          "tparamKinds": ["value","value"],
          "neffs": 1,
          "effParams": [{"noFail":false}],
          "names": ["xs","f"],
          "params": [
            {"list":{"elem":{"tvar":{"index":0}}}},
            {"fn":{"names":["value"],"params":[{"tvar":{"index":0}}],"ret":{"tvar":{"index":1}},"eff":[{"rho":{"index":0}}]}}
          ],
          "ret": {"refined":{"base":{"list":{"elem":{"tvar":{"index":1}}}},"predicate":{"eq":{"left":{"measure":{"operation":"listLength","argument":{"var":{"index":0}}}},"right":{"measure":{"operation":"listLength","argument":{"var":{"index":2}}}}}}}},
          "eff": [{"rho":{"index":0}}],
          "rangeParams": [],
          "proofSteps": null
        },
        "dictParams": []
      }
    ],
    "impls": []
  },
  "operators": []
}
"#

private def headJson : String := r#"
{
  "input": {
    "dataTypes": [
      {
        "builtin": "option",
        "package": "stdlib",
        "name": "Option",
        "typeName": "Option",
        "isRecord": false,
        "extensible": false,
        "constructors": [["Option.None","None"],["Option.Some","Some"]]
      }
    ],
    "group": "refinement_domains",
    "name": "head",
    "excluded": [],
    "definitions": [
      {
        "name": "probe (fn:0)",
        "annotations": {},
        "scope": {
          "inScope": {
            "surface": {
              "package": "root",
              "coverageView": [],
              "header": {
                "tparams": [],
                "tparamKinds": [],
                "neffs": 0,
                "effParams": [],
                "names": ["xs"],
                "params": [{"list":{"elem":{"base":{"name":"Integer"}}}}],
                "ret": {"base":{"name":"Unit"}},
                "eff": [],
                "rangeParams": [],
                "proofSteps": null
              },
              "body": {
                "last": {
                  "expr": {
                    "matchE": {
                      "ret": {"base":{"name":"Unit"}},
                      "scrutinee": {
                        "call": {
                          "callee": {"primName":{"name":"List.head","tys":[{"base":{"name":"Integer"}}],"effs":[],"ranges":[]}},
                          "labels": ["xs"],
                          "positions": [0],
                          "args": [{"local":{"index":0}}]
                        }
                      },
                      "arms": [
                        {
                          "mk": {
                            "alts": [{"pat":{"con":{"name":"Option.None","args":[]}},"slots":[]}],
                            "guard": null,
                            "body": {
                              "bind": {
                                "shadow": false,
                                "ty": {"refined":{"base":{"list":{"elem":{"base":{"name":"Integer"}}}},"predicate":{"eq":{"left":{"measure":{"operation":"listLength","argument":{"var":{"index":0}}}},"right":{"integer":{"value":0}}}}}},
                                "expr": {"local":{"index":0}},
                                "rest": {"last":{"expr":{"literal":{"value":"unit"}}}}
                              }
                            }
                          }
                        },
                        {
                          "mk": {
                            "alts": [{"pat":{"con":{"name":"Option.Some","args":["wild"]}},"slots":[]}],
                            "guard": null,
                            "body": {"last":{"expr":{"literal":{"value":"unit"}}}}
                          }
                        }
                      ]
                    }
                  }
                }
              },
              "dictParams": [],
              "implementation": null,
              "method": null,
              "supers": []
            },
            "core": {
              "header": {
                "tparams": [],
                "tparamKinds": [],
                "neffs": 0,
                "effParams": [],
                "names": ["xs"],
                "params": [{"list":{"elem":{"base":{"name":"Integer"}}}}],
                "ret": {"base":{"name":"Unit"}},
                "eff": [],
                "rangeParams": [],
                "proofSteps": null
              },
              "body": {"ret":{"value":{"const":{"value":"unit"}}}},
              "lambdaEffects": [],
              "supers": []
            }
          }
        }
      }
    ],
    "constants": [],
    "ops": [],
    "effects": [],
    "primOps": [],
    "classes": [],
    "impls": [],
    "scopeAcceptance": null,
    "patternConstants": [],
    "candidates": [],
    "aliases": [],
    "records": [],
    "testers": [],
    "externals": [],
    "issuerEffects": [],
    "handlerObservations": [],
    "logicCertificates": [
      {
        "path": [0,0,1,0,1,0,0],
        "index": 0,
        "certificate": {
          "cases": {
            "left": {
              "refute": {
                "proof": {
                  "consume": {
                    "next": {
                      "consume": {
                        "next": {"consume":{"next":{"consume":{"next":{"closeAtom":{"positive":1,"negative":0}}}}}}
                      }
                    }
                  }
                }
              }
            },
            "right": {"use":{"index":0}}
          }
        },
        "actions": []
      }
    ]
  },
  "builtins": {
    "group": "refinement_domains",
    "name": "head",
    "prims": [
      {
        "name": "List.head",
        "tparams": [{"equality":false,"key":false,"ordered":false}],
        "tparamKinds": ["value"],
        "neffs": 0,
        "effParams": [],
        "names": ["xs"],
        "params": [{"list":{"elem":{"tvar":{"index":0}}}}],
        "ret": {"refined":{"base":{"data":{"name":"Option","args":[{"tvar":{"index":0}}]}},"predicate":{"or":{"left":{"not":{"argument":{"constructorIs":{"value":{"var":{"index":0}},"constructor":"Option.None"}}}},"right":{"eq":{"left":{"measure":{"operation":"listLength","argument":{"var":{"index":1}}}},"right":{"integer":{"value":0}}}}}}}},
        "eff": [],
        "kind": "pure",
        "opEff": null,
        "classConstraints": [],
        "unconvertibleTypes": [],
        "rkinds": [],
        "shape": "untargeted"
      }
    ],
    "effects": [],
    "resources": [],
    "dataDecls": [
      {
        "builtin": "option",
        "package": "stdlib",
        "typeName": "Option",
        "isRecord": false,
        "extensible": false,
        "name": "Option",
        "ntys": 1,
        "ctors": [
          {"constructorName":"None","fields":null,"name":"Option.None","args":[]},
          {"constructorName":"Some","fields":null,"name":"Option.Some","args":[{"tvar":{"index":0}}]}
        ],
        "variances": ["covariant"],
        "requirements": [],
        "publicBoundary": []
      }
    ],
    "summaries": [],
    "statePure": [],
    "supplementalData": [],
    "supplementalPrims": [],
    "effKinds": [],
    "valKinds": [],
    "admitsR": [],
    "valContents": [],
    "opaqueNames": []
  },
  "stdlib": {"group":"refinement_domains","name":"head","functions":[],"impls":[]},
  "operators": []
}
"#

private def decoded (text : String) : Except String (Input × BuiltinInput × StdlibInput × List OperatorEntry) := do
  let j ← Json.parse text
  return (← j.getObjValAs? Input "input", ← j.getObjValAs? BuiltinInput "builtins",
    ← j.getObjValAs? StdlibInput "stdlib", ← j.getObjValAs? (List OperatorEntry) "operators")

private def prepared (text : String) : Except String Prepared := do
  let (i,b,s,ops) ← decoded text
  prepare i b s ops

private def ready (p : Prepared) : Bool :=
  p.outside.isEmpty && p.constructors && p.records && p.implNames

-- Exchange.decodeTy: header と組込みの型の期待は符号化の出力から作らない。
#guard match decoded mapJson with
  | .ok (_,_,s,_) => match s.functions with
    | [f] => f.header.ret == .refined (.list (.tvar 1))
        (.eq (.measure .listLength (.var 0)) (.measure .listLength (.var 2)))
    | _ => false
  | .error _ => false
#guard match decoded headJson with
  | .ok (_,b,_,_) => match b.prims with
    | [p] => p.ret == .refined (.data "Option" [.tvar 0])
        (.or (.not (.constructorIs (.var 0) "Option.None"))
          (.eq (.measure .listLength (.var 1)) (.integer 0)))
    | _ => false
  | .error _ => false

-- CheckInput.prepare と SurfaceCheck.Main.run の表検査を、同じ入力について要求する。
#guard match prepared mapJson with
  | .ok p => ready p
  | .error _ => false
#guard match prepared headJson with
  | .ok p => ready p && p.closure.prims == ["List.head"] && p.unknownBuiltins.isEmpty
  | .error _ => false

-- CheckAccept.checkProgramAccepted: List.map の長さの等号を結果型で使う。
#guard match prepared mapJson with
  | .ok p => ready p && (CheckAccept.checkProgramAccepted p.input p.accept p.materials.program).isOk
  | .error _ => false
-- 証明書の cases の左枝は not None と None の矛盾、右枝は前提の長さの等号を使う。
-- 同じ証明書を長さ1の負例へ渡しても、右枝の use が一致せず拒否される。
-- CheckAccept.checkProgramAccepted: List.head の None の腕で元の列の長さ0を使う。
#guard match prepared headJson with
  | .ok p => ready p && (CheckAccept.checkProgramAccepted p.input p.accept p.materials.program).isOk
  | .error _ => false

-- 否定の入力も字面から作る。map は利用者の結果型だけ、head は None の腕の要求だけを変える。
private def mapBeyondJson : String :=
  mapJson.replace r#"{"refined":{"base":{"list":{"elem":{"base":{"name":"Integer"}}}},"predicate":{"eq":{"left":{"measure":{"operation":"listLength","argument":{"var":{"index":0}}}},"right":{"measure":{"operation":"listLength","argument":{"var":{"index":2}}}}}}}}"#
    r#"{"refined":{"base":{"list":{"elem":{"base":{"name":"Integer"}}}},"predicate":{"eq":{"left":{"measure":{"operation":"listLength","argument":{"var":{"index":0}}}},"right":{"add":{"left":{"measure":{"operation":"listLength","argument":{"var":{"index":2}}}},"right":{"integer":{"value":1}}}}}}}}"#

private def headBeyondJson : String :=
  headJson.replace r#"{"refined":{"base":{"list":{"elem":{"base":{"name":"Integer"}}}},"predicate":{"eq":{"left":{"measure":{"operation":"listLength","argument":{"var":{"index":0}}}},"right":{"integer":{"value":0}}}}}}"#
    r#"{"refined":{"base":{"list":{"elem":{"base":{"name":"Integer"}}}},"predicate":{"eq":{"left":{"measure":{"operation":"listLength","argument":{"var":{"index":0}}}},"right":{"integer":{"value":1}}}}}}"#

private def headBadSignatureJson : String :=
  headJson.replace r#"{"refined":{"base":{"data":{"name":"Option","args":[{"tvar":{"index":0}}]}},"predicate":{"or":{"left":{"not":{"argument":{"constructorIs":{"value":{"var":{"index":0}},"constructor":"Option.None"}}}},"right":{"eq":{"left":{"measure":{"operation":"listLength","argument":{"var":{"index":1}}}},"right":{"integer":{"value":0}}}}}}}}"#
    r#"{"refined":{"base":{"data":{"name":"Option","args":[{"tvar":{"index":0}}]}},"predicate":{"or":{"left":{"not":{"argument":{"constructorIs":{"value":{"var":{"index":0}},"constructor":"Option.None"}}}},"right":{"eq":{"left":{"measure":{"operation":"listLength","argument":{"var":{"index":1}}}},"right":{"integer":{"value":1}}}}}}}}"#

private def claimRejected (text : String) : Bool :=
  match prepared text with
  | .error _ => false
  | .ok p => ready p && match CheckAccept.checkProgramAccepted p.input p.accept p.materials.program with
    | .error (.typing e) => e.kind == .rejected
    | _ => false

-- CheckAccept.checkProgramAccepted: 長さが1多い要求は、準備の成功後に型検査で拒否する。
#guard claimRejected mapBeyondJson
#guard claimRejected headBeyondJson

-- CheckInput.prepare / BuiltinAgreement.standardCheck: 述語だけの差を署名の不一致として拒否する。
#guard match decoded headBadSignatureJson with
  | .error _ => false
  | .ok (i,b,s,ops) => match prepare i b s ops with
    | .error message => message == "builtin signature disagrees with the standard table: [List.head]"
    | .ok _ => false

-- FunEntry.convert / StandardModel.Body.b103 / program.defs: trustedFuns の tel と合成表の実宣言を照らす。
#guard match prepared mapJson with
  | .error _ => false
  | .ok p => match p.materials.trustedFuns.lookup "fn:103",
      (Benitoite.Release.Refinement.StandardModel.program []).defs "%List.map.refined" with
    | some actual, some standard =>
      Benitoite.Release.Refinement.StandardModel.Body.b103.key == "%List.map.refined" &&
      actual.tparams.length == standard.tparams.length &&
      (actual.tparams.zip standard.tparams).all (fun (a,b) =>
        a.constraints.equality == b.constraints.equality && a.constraints.key == b.constraints.key &&
        decide (a.kind = b.kind)) &&
      actual.neffs == standard.neffs && actual.rangeParams == standard.rkinds &&
      actual.dictParams.isEmpty &&
      CheckCompare.rawTelEq p.input.formation.atoms actual.tel standard.tel
    | _, _ => false

open Benitoite.Release.Refinement (Certificate Pred RangeIx Refutation Term)

private def integer : Ty := .base "Integer"
private def unit : Ty := .base "Unit"
private def boolean : Ty := .base "Boolean"
private def zero : Ty := .refined integer (.eq (.var 0) (.integer 0))
private def nonnegative : Ty := .refined integer (.le (.integer 0) (.var 0))
private def below (slot : Nat) : Ty := .refined integer (.lt (.var 0) (.var slot))
private def negative : Ty := .refined integer (.lt (.var 0) (.integer 0))

private def defn (id : Nat) (params : List (String × Ty)) (ret : Ty) (body : Block)
    (ranges : List Benitoite.Scope.Domain.Kind := []) : Definition :=
  let header : Header := {
    tparams := [], neffs := 0, effParams := [],
    names := params.map Prod.fst, params := params.map Prod.snd, ret, eff := [], rangeParams := ranges }
  ⟨s!"probe (fn:{id})", Json.mkObj [],
    .inScope {
      package := "root", coverageView := ["Benitoite.String.PatternErrorReason", "Benitoite.String.PatternError",
      "Benitoite.IOErrorKind.IOErrorKind", "Benitoite.NetworkErrorKind.NetworkErrorKind",
      "Benitoite.Json.ParseError", "Benitoite.Csv.ParseError", "Benitoite.Json.Codec.ConversionError"], header, body, dictParams := [],
      implementation := none, method := none, supers := [], effectiveProofSteps := none }
      { header, body := .ret (.const .unit), lambdaEffects := [], supers := [] }⟩

private def call (id : Nat) (labels : List String) (args : List Expr) : Expr :=
  .call (.funName s!"fn:{id}" [] []) (labels.map some) (List.range args.length) args

-- 同じ標準表で未変換の本体を検査する。核の本文はこの入口では検査対象に入らない。
-- この独立入力の利用者本体は上限を指定せず、corpus 29 には null を書く（設計書 07-04「Exchange format versions」）。
private def originalEntry (doc : V19.StandardDocument) (name : String)
    (definitions : List Definition) (primitives : List V19.BuiltinRef := [])
    (functions : List V19.FunctionRef := []) : Except String Prepared := do
  let input : Input := {
    group := "entry-acceptance", name, definitions, dataTypes := [], excluded := [],
    constants := [], ops := [], effects := [], primOps := [], classes := [], impls := [],
    scopeAcceptance := toJson ({
      patterns := [], hosts := [],
      limits := ⟨⟨1000,1000⟩,⟨1000,1000⟩⟩} : ScopeAcceptanceEntry),
    issuerEffects := [], handlerObservations := [] }
  let document (version : Nat) (row : Json) : Json :=
    Json.mkObj [("version", toJson version), ("standardTable", toJson doc.catalog.identity),
      ("inputs", Json.arr #[row])]
  let builtinRow := Json.mkObj [("group", toJson input.group), ("name", toJson name),
    ("primitives", toJson (primitives.map fun ref => Json.mkObj [
      ("name", toJson ref.name), ("kind", toJson ref.kind), ("owner", toJson ref.owner)])),
    ("effects", Json.arr #[]), ("dataDecls", Json.arr #[])]
  let refs : V19.StdlibInput := ⟨input.group, name, functions, [], []⟩
  let (_, rows) ← doc.readInputs (document V19.corpusVersion (toJson input)) (document 10 builtinRow)
    (document 10 (toJson refs))
  let [(entry, builtinRow, refs)] := rows | throw "expected one entry"
  let normalized ← normalizeV19 doc.catalog entry refs
  let (entry, b, s) ← doc.materialize builtinRow refs normalized
  let p ← prepareCanonical entry b s doc.operators
  unless ready p && p.unknownBuiltins.isEmpty do throw "entry was not fully prepared"
  return p

private def checkOriginal (p : Prepared) : ProofRecheck.Verdict :=
  CheckAccept.checkProgramAccepted p.input p.accept p.materials.program

private def queries (p : Prepared) : Except String ProofQueries.Report := do
  let scan ← (CertificateScan.collect p.input p.materials.program 1).mapError reprStr
  ProofQueries.report scan 1

private def boolIs (term : Term) (value : Bool) : Pred :=
  .compare .boolean .eq term (.boolean value)

private def condition (flag : Term) (slot : Nat) : Pred :=
  .or (.and (boolIs flag true) (.le (.integer 0) (.var slot)))
    (.and (boolIs flag false) (.lt (.var slot) (.integer 0)))

-- 範囲変数 R を持つ本体で、真の腕は x >= 0、偽の腕は x < 0 を必要とする。
private def branchEntry (doc : V19.StandardDocument) : Except String Prepared :=
  originalEntry doc "open-boolean-branches" [
    defn 0 [("x", nonnegative)] unit (.last .unit),
    defn 1 [("x", negative)] unit (.last .unit),
    defn 2 [("path", .opaqueApp "Scope.PathIn" [] (.rvar 0)),
      ("x", integer), ("flag", .refined boolean (condition (.var 0) 1))] unit
      (.last (.ite (.local 0)
        (.last (call 0 ["x"] [.local 1]))
        (.last (call 1 ["x"] [.local 1])))) [.path]]

private def joinEntry (doc : V19.StandardDocument) (reverse : Bool) : Except String Prepared :=
  let yes := if reverse then 2 else 1
  let no := if reverse then 1 else 2
  originalEntry doc "open-join" [
    defn 0 [("path", .opaqueApp "Scope.PathIn" [] (.rvar 0)),
      ("z", zero), ("n", nonnegative), ("flag", boolean)] nonnegative
      (.last (.ite (.local 0) (.last (.local yes)) (.last (.local no)))) [.path]]

-- zeroE() の値を受けるスロットはラムダの宣言時の Γ に無い。
-- ラムダの x の型には閉じた x < 0 を置き、apply の引数の逆変の位置で n = 0 を使う。
private def mixedEntry (doc : V19.StandardDocument) (precise openRange : Bool)
    (parameter : Ty := negative) : Except String Prepared :=
  let params := if openRange then [("path", .opaqueApp "Scope.PathIn" [] (.rvar 0))] else []
  let ranges := if openRange then [Benitoite.Scope.Domain.Kind.path] else []
  originalEntry doc (if openRange then "open-mixed-lambda" else "mixed-lambda") [
    defn 0 [] (if precise then zero else integer) (.last (.returnE integer (.literal (.integer 0)))),
    defn 1 [("n", integer), ("g", .fn ["x"] [below 1] unit [])] unit (.last .unit),
    defn 2 [("n", integer), ("k", below 1)] unit (.last .unit),
    defn 3 params unit (.last (call 1 ["n", "g"] [call 0 [] [],
      .lam ["x"] [parameter] unit [] (.last (call 2 ["n", "k"] [.literal (.integer 0), .local 0]))])) ranges]

private def listAtHead : Expr := .funName "fn:100" [integer] []

private def listAtEntry (doc : V19.StandardDocument) (head xs : Expr) (index : Int)
    (localHead : Bool := false) : Except String Prepared :=
  let list := Ty.list integer
  let position := Ty.refined integer
    (.and (.le (.integer 0) (.var 0)) (.lt (.var 0) (.measure .listLength (.var 1))))
  let body := Block.last (.call head [some "xs", some "i"] [0,1] [xs, .literal (.integer index)])
  let body := if localHead then
    .bind false (.dependentFn ["xs", "i"] [list, position] integer []) listAtHead body else body
  originalEntry doc "list-at-head" [defn 0 [] integer body]
    [⟨"List.getFront", "primitive", none⟩] [⟨"fn:100", "Benitoite.List.at"⟩]

private def literalList : Expr :=
  .list integer [.literal (.integer 1), .literal (.integer 2)]

private def listIndexGoal (index xs : Term) : Pred :=
  .and (.le (.integer 0) index) (.lt index (.measure .listLength xs))

private def string : Ty := .base "String"
private def pathType (ix : RangeIx) : Ty := .opaqueApp "Scope.PathIn" [] ix

private def scopeCall (name : String) (ranges : List RangeIx) (labels : List String)
    (args : List Expr) : Expr :=
  .call (.primName name [] [] ranges) (labels.map some) (List.range args.length) args

private def project (ix : RangeIx) (slot : Nat) : Expr :=
  scopeCall "Scope.pathInValue" [ix] ["path"] [.local slot]

private def atEntry (doc : V19.StandardDocument) (name : String) (ix : RangeIx)
    (ranges : List Benitoite.Scope.Domain.Kind) (ok : Block) : Except String Prepared :=
  let result := Ty.data "Result" [pathType ix, .data "Scope.ScopeError" []]
  let check := scopeCall "Scope.checkPathInAt" [ix] ["bases", "pattern", "path"] [.local 2, .local 1, .local 0]
  let body := Block.bind false result check (.last (.matchE string (.local 0) [
    .mk [⟨.con "Result.Ok" [.var], [0]⟩] none ok,
    .mk [⟨.wild, []⟩] none (.last (.literal (.string "error")))]))
  originalEntry doc name [defn 0 [("other", pathType ix), ("bases", .pathBases),
    ("pattern", string), ("input", string)] string body ranges]
    (["Scope.checkPathInAt", "Scope.pathInValue", "Scope.widenPathIn"].map
      fun name => ⟨name, "primitive", none⟩)

-- 交換の Ok の腕は束縛した成功値を 0、関数の引数 other を 5 で参照する。
private def atReturn (ix : RangeIx) (outside inside : Nat) : Block :=
  .discard (project ix outside) (.last (.returnE string (project ix inside)))

private def atWiden (source destination : RangeIx) : Block :=
  .bind false (pathType destination) (scopeCall "Scope.widenPathIn" [source, destination] ["path"] [.local 0])
    (.last (project destination 0))

private def require (name : String) (condition : Bool) : IO Unit := do
  unless condition do throw (IO.userError name)

private def typeRejection (path : List Nat) (reason : String) : ProofRecheck.Verdict → Bool
  | .error (.typing e) => e.kind == .rejected && e.path == path && e.reason == reason
  | _ => false

private def coverRejection (position : Nat) : ProofRecheck.Verdict → Bool
  | .error (.cover key .unknownSource) => decide (key = ⟨"fn:0", position⟩)
  | _ => false

private def proofRejection (path : List Nat) : ProofRecheck.Verdict → Bool :=
  typeRejection path "type or certificate check failed"

private def sameField {α : Type} [ToJson α] (j : Json) (field : String) (expected : α) : Bool :=
  match j.getObjVal? field with
  | .ok value => value == toJson expected
  | .error _ => false

-- 問い合わせの値スロットには範囲変数も PathIn の値も残らない。真偽の事実を立てる位置では、
-- 条件の値が 0、その外側の flag が 1、x が 2 になる。腕の引数では flag が 0、x が 1 に戻る。
private def branchQuery (row : ProofQueries.Entry) : Bool :=
  let bounds (slot : Nat) := [
    Pred.le (.integer (-9223372036854775808)) (.var slot),
    Pred.le (.var slot) (.integer 9223372036854775807)]
  let check (sorts : List String) (premises : List Pred) (goal : Pred) :=
    sameField row.query "sorts" sorts && sameField row.query "premises" premises &&
      sameField row.query "goal" goal
  let arm (value : Bool) :=
    check ["boolean","integer"]
      ([condition (.var 0) 1] ++ bounds 1 ++ [condition (.boolean value) 1])
      (if value then .le (.integer 0) (.var 1) else .lt (.var 1) (.integer 0))
  match row.key.path, row.key.index with
  | [0,2,1,0], 1 | [0,2,1,0], 2 =>
    let value := row.key.index == 1
    row.omitted == [3] && check ["boolean","boolean","integer"]
      ([condition (.var 0) 2, condition (.var 1) 2] ++ bounds 2 ++ [boolIs (.var 0) value])
      (condition (.boolean value) 2)
  | [0,2,1,0,1,0,1], 0 => row.omitted == [2] && arm true
  | [0,2,1,0,2,0,1], 0 => row.omitted == [2] && arm false
  | _, _ => false

private def consumeSteps : Nat → Refutation → Refutation
  | 0, proof => proof
  | n+1, proof => .consume (consumeSteps n proof)

private def closeSum (width : Nat) (facts : List Nat) (result : Nat) : Refutation :=
  .derive (.combine (facts.map (·, 1)) ⟨List.replicate width 0, -1⟩) (.closeLinear result)

private def branchArmCertificate (value : Bool) : Certificate :=
  -- 最後の前提だけを使う。対応する選言では整数の境界と目標の否定を足し、
  -- 他方の選言では true と false の等式を閉じた述語の葉で否定する。
  let matching := consumeSteps 4 (closeSum 3 [1, 2] 3)
  let impossible := consumeSteps 2
    (.builtin ⟨.not (boolIs (.boolean value) (!value)), .closed, [], []⟩
      (.consume (.closeAtom 0 1)))
  let proof := if value then Refutation.cases matching impossible else .cases impossible matching
  .discard (.discard (.discard (.refute (.consume proof))))

private def checkBranchArm (row : ProofQueries.Entry) (value : Bool) : IO Unit := do
  let decode (certificate : Certificate) : IO LogicCertificateEntry :=
    IO.ofExcept (fromJson? (toJson ({
      path := row.key.path, index := row.key.index, certificate,
      actions := [.work .checkCertificate .node] } : LogicCertificateEntry)))
  let matching ← decode (branchArmCertificate value)
  let swapped ← decode (branchArmCertificate (!value))
  let premises ← IO.ofExcept (row.query.getObjValAs? (List Pred) "premises")
  let goal ← IO.ofExcept (row.query.getObjValAs? Pred "goal")
  require "open branch: matching certificate replays"
    (ProofAnswerData.replay row matching.actions matching.certificate).isOk
  require "open branch: the other arm's certificate fails the logical check"
    (!swapped.certificate.check [] .empty [] premises goal &&
      !(ProofAnswerData.replay row swapped.actions swapped.certificate).isOk)

private def recheck (p : Prepared) (entries : List LogicCertificateEntry) : ProofRecheck.Verdict :=
  ProofRecheck.checkTable p.input p.accept p.materials.program 1 entries

private def proofAt (path : List Nat) (index : Nat) (proof : Refutation) : LogicCertificateEntry :=
  ⟨path, index, .refute proof, []⟩

private def mixedKey : List Nat := [0,3,1,0,2,3,0]

private def mixedProof : LogicCertificateEntry :=
  -- n = 0 の等式の一方向と x < n、目標の否定 0 <= x を加え、0 <= -1 で閉じる。
  proofAt mixedKey 0 (consumeSteps 15 (closeSum 8 [7,0,5] 8))

private def joinKey : List Nat := [0,0,1,0,3]

private def joinProofs (reverse : Bool) : List LogicCertificateEntry :=
  let arm := proofAt [0,0,1,0,if reverse then 1 else 2,0] 0
    (consumeSteps 15 (closeSum 7 [6,7] 8))
  if reverse then [proofAt joinKey 0 (consumeSteps 23 (closeSum 10 [1,11] 12)), arm]
  else [arm]

#eval do
  let doc ← V19.loadStandardDocument
  let root : RangeIx := .fixed (.based .root (.exact ["data", "a"]))
  let tree : RangeIx := .fixed (.based .root (.tree ["data"]))
  let cwd : RangeIx := .fixed (.based .cwd (.tree ["data"]))
  for (name, ix, ranges) in [("fixed", root, []), ("open", .rvar 0, [Benitoite.Scope.Domain.Kind.path])] do
    for (side, outside, inside, expected) in [
        ("both", 0, 0, Except.isOk), ("outside", 5, 0, coverRejection 7),
        ("inside", 0, 5, coverRejection 11)] do
      let key := s!"at-return-{name}-{side}"
      let p ← IO.ofExcept (atEntry doc key ix ranges (atReturn ix outside inside))
      let result := checkOriginal p
      require s!"{key}: {reprStr result}" (expected result)
      IO.println s!"{key}: {reprStr result}"
  for (name, source, destination, expected) in [
      ("same-base", root, tree, Except.isOk),
      ("different-base", root, cwd, typeRejection [0,0,1,1,0,1,0,0] "call signature is invalid"),
      ("reverse", tree, root, typeRejection [0,0,1,1,0,1,0,0] "call signature is invalid")] do
    let key := s!"at-widen-{name}"
    let p ← IO.ofExcept (atEntry doc key source [] (atWiden source destination))
    let result := checkOriginal p
    require s!"{key}: {reprStr result}" (expected result)
    IO.println s!"{key}: {reprStr result}"

#eval do
  let doc ← V19.loadStandardDocument
  let branch ← IO.ofExcept (branchEntry doc)
  let report ← IO.ofExcept (queries branch)
  -- 枝の事実（`[0,2,1,0]` の番号 1・2）は、推論が条件の自己の事実と `flag = value` だけから
  -- 構造的な証明書で示すので、照会にならない。残るのは二つの腕の照会である。
  require "open branches: 12 C2 rows with the expected contexts"
    (!report.incomplete && report.errors.isEmpty && report.rows.size == 12 &&
      report.rows.all branchQuery &&
      report.rows.all (fun (row : ProofQueries.Entry) => row.key.path != [0,2,1,0]))
  let branchKeys : List (List Nat × Nat × Option Bool) :=
    [([0,2,1,0,1,0,1], 0, some true), ([0,2,1,0,2,0,1], 0, some false)]
  for (path, index, arm) in branchKeys do
    let rows := report.rows.filter (fun (row : ProofQueries.Entry) =>
      row.key.path == path && row.key.index == index)
    require s!"open branches: six rows at {path}, {index}" (rows.size == 6)
    if let some value := arm then
      for row in rows do
        checkBranchArm row value
  require "open branches: the strict entry requires proof"
    (proofRejection [0,2,1] (checkOriginal branch))
  IO.println "open branches: 6 C2 rows per key; 12 matching arm proofs accepted, 12 swapped rejected"
  for reverse in [false, true] do
    let join ← IO.ofExcept (joinEntry doc reverse)
    let report ← IO.ofExcept (queries join)
    let goal : Pred := if reverse then .le (.integer 0) (.var 0) else .eq (.var 0) (.integer 0)
    require s!"open join: C2 direction {reverse}"
      (!report.incomplete && report.errors.isEmpty && report.rows.size == 12 &&
        (report.rows.filter (fun (row : ProofQueries.Entry) =>
          row.key.path == joinKey && row.key.index == 0)).size == 6 &&
        report.rows.all (fun (row : ProofQueries.Entry) => row.key.path != joinKey ||
          (sameField row.query "sorts" (["integer","boolean","integer","integer"] : List String) &&
            sameField row.query "goal" goal)))
    require s!"open join: missing proof {reverse}" (proofRejection [0,0,1] (checkOriginal join))
    let repaired := recheck join (joinProofs reverse)
    require s!"open join: recheck {reverse}: {reprStr repaired}" repaired.isOk
    require s!"open join: proofs from swapped arms {reverse}"
      (proofRejection [0,0,1] (recheck join (joinProofs (!reverse))))
    IO.println s!"open join: reverse arms={reverse}; 12 C2 rows; accepted with matching proofs"
  for openRange in [false, true] do
    let refined ← IO.ofExcept (mixedEntry doc true openRange)
    let plain ← IO.ofExcept (mixedEntry doc false openRange)
    let q ← IO.ofExcept (queries refined)
    require s!"mixed lambda: contravariant goal and the fact for n, open={openRange}"
      (!q.incomplete && q.errors.isEmpty && q.rows.size == 6 && q.rows.all (fun (row : ProofQueries.Entry) =>
        row.key.path == mixedKey && row.key.index == 0 &&
        sameField row.query "sorts" (["integer","integer"] : List String) &&
        sameField row.query "goal" (Pred.lt (.var 0) (.integer 0)) &&
        (match row.query.getObjValAs? (List Pred) "premises" with
          | .ok ps => ps.head? == some (Pred.lt (.var 0) (.var 1)) &&
              ps.getLast? == some (Pred.eq (.var 1) (.integer 0))
          | .error _ => false)))
    require s!"mixed lambda: missing proof, open={openRange}"
      (proofRejection [0,3,1] (checkOriginal refined))
    let result := recheck refined [mixedProof]
    require s!"mixed lambda: refined callee result, open={openRange}: {reprStr result}" result.isOk
    require s!"mixed lambda: plain callee result, open={openRange}"
      (proofRejection [0,3,1] (recheck plain [mixedProof]))
    IO.println s!"mixed lambda: open={openRange}; 6 contravariant C2 rows; n = 0 required"
  require "mixed lambda: a call slot is outside the declaration context"
    (match mixedEntry doc true false (below 1) with
      | .error reason => reason == "invalid function body scope"
      | .ok _ => false)
  let unrefined ← IO.ofExcept (mixedEntry doc true false integer)
  require "mixed lambda: the outer proof cannot provide the missing refinement of x"
    (proofRejection [0,3,1] (recheck unrefined [mixedProof]))
  let report ← IO.ofExcept (queries unrefined)
  require "mixed lambda: the unresolved obligation is inside the lambda"
    (!report.incomplete && report.errors.isEmpty && report.rows.size == 6 &&
      report.rows.all (fun (row : ProofQueries.Entry) =>
        row.key.path == [0,3,1,0,0,1,0,0,0,2,1] && row.key.index == 0 &&
        sameField row.query "sorts" (["integer"] : List String) &&
        sameField row.query "goal" (Pred.lt (.var 0) (.integer 0))))
  IO.println "mixed lambda: rejected an out-of-scope annotation and an erased refinement"

#eval do
  let doc ← V19.loadStandardDocument
  for (name, head, xs, index, localHead, expected) in [
      ("bare", listAtHead, literalList, 1, false, Except.isOk),
      ("argument-paren", listAtHead, .paren literalList, 1, false, Except.isOk),
      ("head-paren", .paren listAtHead, literalList, 1, false, proofRejection [0,0,1]),
      ("nested", .paren (.paren listAtHead), .paren literalList, 1, false, proofRejection [0,0,1]),
      ("local", .local 0, literalList, 1, true, proofRejection [0,0,1]),
      ("outside", listAtHead, literalList, 2, false, proofRejection [0,0,1])] do
    let p ← IO.ofExcept (listAtEntry doc head xs index localHead)
    let result := checkOriginal p
    require s!"List.at {name}: {reprStr result}" (expected result)
    let report ← IO.ofExcept (queries p)
    let literals : Term := .listValue [some (.integer 1), some (.integer 2)]
    require s!"List.at {name}: the C2 walk reached the argument check"
      (!report.incomplete && report.errors.isEmpty)
    if name == "bare" || name == "argument-paren" || name == "outside" then
      require s!"List.at {name}: direct argument uses a list value"
        (report.seen.size == 6 && report.seen.all (fun (row : ProofQueries.Entry) =>
          row.key.path == [0,0,1,0,2,1] && row.key.index == 0 &&
          sameField row.query "goal" (listIndexGoal (.integer index) literals)))
    else
      let path := if localHead then [0,0,1,1,0,22,2,1] else [0,0,1,0,22,2,1]
      require s!"List.at {name}: indirect argument uses a list slot"
        ((report.rows.filter (fun (row : ProofQueries.Entry) =>
          row.key.path == path && row.key.index == 0 &&
          sameField row.query "goal" (listIndexGoal (.var 0) (.var 1)))).size == 6)
    IO.println s!"List.at {name}: {reprStr result}"


/-! ## 結合の案内の欄を使う実入口の例

経路の表は、交換の入力の `.ite` に書いた `join` を `CheckInput.prepare` が
`JoinGuides.block` で集めて作る。手で経路の表を書かずに、変換が作った表を検査器が引くことを確かめる。 -/

private def joinPrimitives : List V19.BuiltinRef := [
  ⟨"%Integer.greaterOrEqual.refined", "primitive", none⟩,
  ⟨"%Integer.lessOrEqual.refined", "primitive", none⟩,
  ⟨"%Integer.equal.refined", "primitive", none⟩]

private def intLit (n : Int) : Expr := .literal (.integer n)

private def geInt (a b : Expr) : Expr := .binary "ge" integer a b
private def leInt (a b : Expr) : Expr := .binary "le" integer a b
private def eqInt (a b : Expr) : Expr := .binary "eq" integer a b
private def zeroTy : Ty := .refined integer (.eq (.var 0) (.integer 0))

private def joinGuideRejectedFor (p : Prepared) (reason : String) : Bool :=
  match checkOriginal p with
  | .error (.typing e) => e.kind == .rejected && e.reason == reason
  | _ => false

private def joinGuideRejected (p : Prepared) : Bool :=
  match checkOriginal p with
  | .error (.typing e) => e.kind == .rejected
  | _ => false

private def joinNeedDef : Definition :=
  defn 0 [("k", nonnegative)] integer (.last (.local 0))

private def joinArgIfDef (join : Option Ty) : Definition :=
  defn 1 [("x", integer)] integer
    (.last (call 0 ["k"] [.ite (geInt (.local 0) (intLit 0))
      (.last (.local 0)) (.last (intLit 0)) join]))

private def joinArgIfElseDef : Definition :=
  defn 1 [("x", integer)] integer
    (.last (call 0 ["k"] [.ite (geInt (.local 0) (intLit 0))
      (.last (intLit 0)) (.last (.local 0)) (some nonnegative)]))

private def joinArgBindDef : Definition :=
  defn 1 [("x", integer)] integer
    (.last (call 0 ["k"] [.ite (geInt (.local 0) (intLit 0))
      (.bind false integer (.local 0) (.last (.local 0))) (.last (intLit 0))
      (some (.refined integer (.lt (.integer 0) (.var 2))))]))

private def joinNeed2Def : Definition :=
  defn 0 [("a", integer), ("k", nonnegative)] integer (.last (.local 0))

private def joinNeed2ArgDef (join : Option Ty) : Definition :=
  defn 1 [("x", integer)] integer
    (.last (call 0 ["a", "k"] [.local 0, .ite (geInt (.local 0) (intLit 0))
      (.last (.local 0)) (.last (intLit 0)) join]))

private def joinNeed3Def : Definition :=
  defn 0 [("a", integer), ("k", nonnegative), ("m", zeroTy)] integer (.last (.local 0))

private def joinNeed3ArgDef (second : Option Ty) : Definition :=
  defn 1 [("x", integer)] integer
    (.last (call 0 ["a", "k", "m"] [.local 0,
      .ite (geInt (.local 0) (intLit 0)) (.last (.local 0)) (.last (intLit 0)) (some nonnegative),
      .ite (geInt (.local 0) (intLit 0)) (.last (intLit 0)) (.last (intLit 0)) second]))

private def joinIsNonnegDef : Definition :=
  defn 0 [("k", nonnegative)] boolean (.last (.literal (.boolean true)))

private def joinFReturns (condition : Expr) : Definition :=
  defn 1 [("x", integer), ("y", integer), ("c", boolean)] unit
    (.last (.ifOnly condition (.last .unit)))

private def joinAndCondition : Expr :=
  let leX := leInt (intLit 0) (.local 2)
  let leY := leInt (intLit 0) (.local 1)
  let callIf := call 0 ["k"] [.ite (.local 0) (.last (intLit 1)) (.last (intLit 2))
    (some nonnegative)]
  .and (.and leX leY) callIf

private def joinOrCondition : Expr :=
  let leX := leInt (intLit 0) (.local 2)
  let callIf := call 0 ["k"] [.ite (.local 0) (.last (intLit 1)) (.last (intLit 2))
    (some nonnegative)]
  .or leX callIf

#eval do
  let doc ← V19.loadStandardDocument
  let accepted (p : Prepared) := (checkOriginal p).isOk
  let argIf ← IO.ofExcept (originalEntry doc "join-arg-if"
    [joinNeedDef, joinArgIfDef (some nonnegative)] joinPrimitives)
  require "argIfGuideAccepted" (accepted argIf &&
    (argIf.input.joinGuides [0,1,1,0,0,0]).isSome)
  let argNoGuide ← IO.ofExcept (originalEntry doc "join-arg-if-no-guide"
    [joinNeedDef, joinArgIfDef none] joinPrimitives)
  require "argIf without its guide rejected" (joinGuideRejected argNoGuide)
  let argIfElse ← IO.ofExcept (originalEntry doc "join-arg-if-else"
    [joinNeedDef, joinArgIfElseDef] joinPrimitives)
  require "argIfGuideBranchRejected" (joinGuideRejected argIfElse)
  let argBind ← IO.ofExcept (originalEntry doc "join-arg-bind" [joinNeedDef, joinArgBindDef] joinPrimitives)
  require "argIfGuideFormationRejected"
    (joinGuideRejectedFor argBind "join guide is not a valid type")
  let argEffect ← IO.ofExcept (originalEntry doc "join-arg-effect"
    [joinNeedDef, joinArgIfDef (some (.fn ["y"] [integer] integer []))] joinPrimitives)
  require "argIfGuideEffectRejected"
    (joinGuideRejectedFor argEffect "join guide type is not supported")
  let afterValue ← IO.ofExcept (originalEntry doc "join-after-value"
    [joinNeed2Def, joinNeed2ArgDef (some nonnegative)] joinPrimitives)
  require "value argument before if" (accepted afterValue &&
    (afterValue.input.joinGuides [0,1,1,0,0,0]).isSome)
  let twoIfs ← IO.ofExcept (originalEntry doc "join-two-ifs"
    [joinNeed3Def, joinNeed3ArgDef (some zeroTy)] joinPrimitives)
  require "two ifs after a value argument" (accepted twoIfs &&
    (twoIfs.input.joinGuides [0,1,1,0,0,0]).isSome &&
    (twoIfs.input.joinGuides [0,1,1,0,0,1,0]).isSome)
  let missingSecond ← IO.ofExcept (originalEntry doc "join-missing-second"
    [joinNeed3Def, joinNeed3ArgDef none] joinPrimitives)
  require "second if without its guide" (joinGuideRejected missingSecond)
  let andEntry ← IO.ofExcept (originalEntry doc "join-and-right"
    [joinIsNonnegDef, joinFReturns joinAndCondition] joinPrimitives)
  require "refined and right nested if" (accepted andEntry)
  let andNoGuide ← IO.ofExcept (originalEntry doc "join-and-right-no-guide"
    [joinIsNonnegDef, joinFReturns (.and (.and (leInt (intLit 0) (.local 2))
      (leInt (intLit 0) (.local 1)))
      (call 0 ["k"] [.ite (.local 0) (.last (intLit 1)) (.last (intLit 2))]))]
    joinPrimitives)
  require "and right nested if without its guide rejected" (joinGuideRejected andNoGuide)
  let orEntry ← IO.ofExcept (originalEntry doc "join-or-right"
    [joinIsNonnegDef, joinFReturns joinOrCondition] joinPrimitives)
  require "refined or right nested if" (accepted orEntry)
  let orNoGuide ← IO.ofExcept (originalEntry doc "join-or-right-no-guide"
    [joinIsNonnegDef, joinFReturns (.or (leInt (intLit 0) (.local 2))
      (call 0 ["k"] [.ite (.local 0) (.last (intLit 1)) (.last (intLit 2))]))]
    joinPrimitives)
  require "or right nested if without its guide rejected" (joinGuideRejected orNoGuide)
  IO.println "join guides: value arguments, two ifs, and/or right nested ifs"

end Benitoite.Exchange.StandardRefinedEntryExamples
