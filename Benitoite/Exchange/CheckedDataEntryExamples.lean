import Benitoite.Exchange.CheckInput
import Benitoite.Release.Refinement.PublicNames

/-! # Checked 型を四つの位置に持つ交換入力の例

data の構成子の宣言は通常の欄を持ち、篩は使用位置の型に残す。
JSON の字面を復号した同じ入力を prepare と checkProgramAccepted へ渡す
（設計書 07-04「Scope of the formalization with refinements」）。
-/
namespace Benitoite.Exchange.CheckedDataEntryExamples
open Lean CheckInput
open Benitoite.Release.Refinement.Surface
open Benitoite.Release

-- 連言の含意の証明書は、前提の二つの不等式とゴールの否定を非負結合する。
-- 証明書の有限構文だけを渡し、検査器は前提・ゴール・会計を再検査する。
-- 鍵 [0,0,1,0,1] は実引数の篩の導入の義務、[0,0,1,0,3] は実引数の型から期待型への部分型の義務
-- （`CheckInfer.argumentObligation`。呼び出しの位置 [0,0,1,0] の結果の義務と別の鍵）である。
private def standardHeaderJson : String := r#"
{
  "input": {
    "dataTypes": [{"builtin":"ordinary","package":"stdlib","name":"Benitoite.Range.CheckedInteger","typeName":"CheckedInteger","isRecord":true,"extensible":false,"constructors":[["Benitoite.Range.CheckedInteger","CheckedInteger"]]}],
    "group": "refinement_domains",
    "name": "checked_standard_header",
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
              "header": {"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["c"],"params":[{"refined":{"base":{"data":{"name":"Benitoite.Range.CheckedInteger","args":[]}},"predicate":{"and":{"left":{"le":{"left":{"field":{"ref":{"owner":"Benitoite.Range.CheckedInteger","constructor":"Benitoite.Range.CheckedInteger","position":0,"result":"integer"},"receiver":{"var":{"index":0}}}},"right":{"field":{"ref":{"owner":"Benitoite.Range.CheckedInteger","constructor":"Benitoite.Range.CheckedInteger","position":2,"result":"integer"},"receiver":{"var":{"index":0}}}}}},"right":{"le":{"left":{"field":{"ref":{"owner":"Benitoite.Range.CheckedInteger","constructor":"Benitoite.Range.CheckedInteger","position":2,"result":"integer"},"receiver":{"var":{"index":0}}}},"right":{"field":{"ref":{"owner":"Benitoite.Range.CheckedInteger","constructor":"Benitoite.Range.CheckedInteger","position":1,"result":"integer"},"receiver":{"var":{"index":0}}}}}}}}}}],"ret":{"base":{"name":"Integer"}},"eff":[],"rangeParams":[],"proofSteps":null},
              "body": {"last":{"expr":{"call":{"callee":{"funName":{"name":"fn:92","tys":[],"effs":[],"ranges":[]}},"labels":["checked"],"positions":[0],"args":[{"local":{"index":0}}]}}}},
              "dictParams": [],
              "implementation": null,
              "method": null,
              "supers": []
            },
            "core": {
              "header": {"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["c"],"params":[{"refined":{"base":{"data":{"name":"Benitoite.Range.CheckedInteger","args":[]}},"predicate":{"and":{"left":{"le":{"left":{"field":{"ref":{"owner":"Benitoite.Range.CheckedInteger","constructor":"Benitoite.Range.CheckedInteger","position":0,"result":"integer"},"receiver":{"var":{"index":0}}}},"right":{"field":{"ref":{"owner":"Benitoite.Range.CheckedInteger","constructor":"Benitoite.Range.CheckedInteger","position":2,"result":"integer"},"receiver":{"var":{"index":0}}}}}},"right":{"le":{"left":{"field":{"ref":{"owner":"Benitoite.Range.CheckedInteger","constructor":"Benitoite.Range.CheckedInteger","position":2,"result":"integer"},"receiver":{"var":{"index":0}}}},"right":{"field":{"ref":{"owner":"Benitoite.Range.CheckedInteger","constructor":"Benitoite.Range.CheckedInteger","position":1,"result":"integer"},"receiver":{"var":{"index":0}}}}}}}}}}],"ret":{"base":{"name":"Integer"}},"eff":[],"rangeParams":[],"proofSteps":null},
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
        "path": [0,0,1,0,1],
        "index": 0,
        "certificate": {"refute":{"proof":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"cases":{"left":{"consume":{"next":{"derive":{"next":{"closeLinear":{"index":3}},"step":{"combine":{"expected":{"bound":-1,"coefficients":[0,0,0,0,0,0,0,0]},"terms":[[0,1],[2,1]]}}}}}},"right":{"consume":{"next":{"derive":{"next":{"closeLinear":{"index":3}},"step":{"combine":{"expected":{"bound":-1,"coefficients":[0,0,0,0,0,0,0,0]},"terms":[[1,1],[2,1]]}}}}}}}}}}}}}}}}}},
        "actions": []
      },
      {
        "path": [0,0,1,0,3],
        "index": 0,
        "certificate": {"refute":{"proof":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"cases":{"left":{"consume":{"next":{"derive":{"next":{"closeLinear":{"index":7}},"step":{"combine":{"expected":{"bound":-1,"coefficients":[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]},"terms":[[0,1],[6,1]]}}}}}},"right":{"consume":{"next":{"derive":{"next":{"closeLinear":{"index":7}},"step":{"combine":{"expected":{"bound":-1,"coefficients":[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]},"terms":[[1,1],[6,1]]}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}},
        "actions": []
      }
    ]
  },
  "builtins": {
    "group": "refinement_domains",
    "name": "checked_standard_header",
    "prims": [],
    "effects": [],
    "resources": [],
    "dataDecls": [
      {
        "builtin": "ordinary",
        "package": "stdlib",
        "typeName": "CheckedInteger",
        "isRecord": true,
        "extensible": false,
        "name": "Benitoite.Range.CheckedInteger",
        "ntys": 0,
        "ctors": [
          {
            "constructorName": "CheckedInteger",
            "fields": ["minimum","maximum","value"],
            "name": "Benitoite.Range.CheckedInteger",
            "args": [{"base":{"name":"Integer"}},{"base":{"name":"Integer"}},{"base":{"name":"Integer"}}]
          }
        ],
        "variances": [],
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
  "stdlib": {
    "group": "refinement_domains",
    "name": "checked_standard_header",
    "functions": [
      {
        "name": "fn:92",
        "bodyKey":"%Range.minimum.refined",
        "header": {"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["checked"],"params":[{"refined":{"base":{"data":{"name":"Benitoite.Range.CheckedInteger","args":[]}},"predicate":{"and":{"left":{"le":{"left":{"field":{"ref":{"owner":"Benitoite.Range.CheckedInteger","constructor":"Benitoite.Range.CheckedInteger","position":0,"result":"integer"},"receiver":{"var":{"index":0}}}},"right":{"field":{"ref":{"owner":"Benitoite.Range.CheckedInteger","constructor":"Benitoite.Range.CheckedInteger","position":2,"result":"integer"},"receiver":{"var":{"index":0}}}}}},"right":{"le":{"left":{"field":{"ref":{"owner":"Benitoite.Range.CheckedInteger","constructor":"Benitoite.Range.CheckedInteger","position":2,"result":"integer"},"receiver":{"var":{"index":0}}}},"right":{"field":{"ref":{"owner":"Benitoite.Range.CheckedInteger","constructor":"Benitoite.Range.CheckedInteger","position":1,"result":"integer"},"receiver":{"var":{"index":0}}}}}}}}}}],"ret":{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"eq":{"left":{"var":{"index":0}},"right":{"field":{"ref":{"owner":"Benitoite.Range.CheckedInteger","constructor":"Benitoite.Range.CheckedInteger","position":0,"result":"integer"},"receiver":{"var":{"index":1}}}}}}}},"eff":[],"rangeParams":[],"proofSteps":null},
        "dictParams": []
      }
    ],
    "impls": []
  },
  "operators": []
}
"#

private def userHeaderJson : String := r#"
{
  "input": {
    "dataTypes": [{"builtin":"ordinary","package":"stdlib","name":"Benitoite.Range.CheckedLength","typeName":"CheckedLength","isRecord":true,"extensible":false,"constructors":[["Benitoite.Range.CheckedLength","CheckedLength"]]}],
    "group": "refinement_domains",
    "name": "checked_user_header",
    "excluded": [],
    "definitions": [
      {
        "name": "lengthSummary (fn:0)",
        "annotations": {},
        "scope": {
          "inScope": {
            "surface": {
              "package": "root",
              "coverageView": [],
              "header": {"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["value"],"params":[{"refined":{"base":{"data":{"name":"Benitoite.Range.CheckedLength","args":[{"base":{"name":"Integer"}}]}},"predicate":{"and":{"left":{"eq":{"left":{"field":{"ref":{"owner":"Benitoite.Range.CheckedLength","constructor":"Benitoite.Range.CheckedLength","position":2,"result":"integer"},"receiver":{"var":{"index":0}}}},"right":{"measure":{"operation":"listLength","argument":{"field":{"ref":{"owner":"Benitoite.Range.CheckedLength","constructor":"Benitoite.Range.CheckedLength","position":3,"result":"list"},"receiver":{"var":{"index":0}}}}}}}},"right":{"and":{"left":{"le":{"left":{"field":{"ref":{"owner":"Benitoite.Range.CheckedLength","constructor":"Benitoite.Range.CheckedLength","position":0,"result":"integer"},"receiver":{"var":{"index":0}}}},"right":{"field":{"ref":{"owner":"Benitoite.Range.CheckedLength","constructor":"Benitoite.Range.CheckedLength","position":2,"result":"integer"},"receiver":{"var":{"index":0}}}}}},"right":{"le":{"left":{"field":{"ref":{"owner":"Benitoite.Range.CheckedLength","constructor":"Benitoite.Range.CheckedLength","position":2,"result":"integer"},"receiver":{"var":{"index":0}}}},"right":{"field":{"ref":{"owner":"Benitoite.Range.CheckedLength","constructor":"Benitoite.Range.CheckedLength","position":1,"result":"integer"},"receiver":{"var":{"index":0}}}}}}}}}}}}],"ret":{"base":{"name":"Unit"}},"eff":[],"rangeParams":[],"proofSteps":null},
              "body": {"bind":{"shadow":false,"ty":{"refined":{"base":{"data":{"name":"Benitoite.Range.CheckedLength","args":[{"base":{"name":"Integer"}}]}},"predicate":{"and":{"left":{"eq":{"left":{"field":{"ref":{"owner":"Benitoite.Range.CheckedLength","constructor":"Benitoite.Range.CheckedLength","position":2,"result":"integer"},"receiver":{"var":{"index":0}}}},"right":{"measure":{"operation":"listLength","argument":{"field":{"ref":{"owner":"Benitoite.Range.CheckedLength","constructor":"Benitoite.Range.CheckedLength","position":3,"result":"list"},"receiver":{"var":{"index":0}}}}}}}},"right":{"and":{"left":{"le":{"left":{"field":{"ref":{"owner":"Benitoite.Range.CheckedLength","constructor":"Benitoite.Range.CheckedLength","position":0,"result":"integer"},"receiver":{"var":{"index":0}}}},"right":{"field":{"ref":{"owner":"Benitoite.Range.CheckedLength","constructor":"Benitoite.Range.CheckedLength","position":2,"result":"integer"},"receiver":{"var":{"index":0}}}}}},"right":{"le":{"left":{"field":{"ref":{"owner":"Benitoite.Range.CheckedLength","constructor":"Benitoite.Range.CheckedLength","position":2,"result":"integer"},"receiver":{"var":{"index":0}}}},"right":{"field":{"ref":{"owner":"Benitoite.Range.CheckedLength","constructor":"Benitoite.Range.CheckedLength","position":1,"result":"integer"},"receiver":{"var":{"index":0}}}}}}}}}}}},"expr":{"local":{"index":0}},"rest":{"last":{"expr":{"literal":{"value":"unit"}}}}}},
              "dictParams": [],
              "implementation": null,
              "method": null,
              "supers": []
            },
            "core": {
              "header": {"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["value"],"params":[{"refined":{"base":{"data":{"name":"Benitoite.Range.CheckedLength","args":[{"base":{"name":"Integer"}}]}},"predicate":{"and":{"left":{"eq":{"left":{"field":{"ref":{"owner":"Benitoite.Range.CheckedLength","constructor":"Benitoite.Range.CheckedLength","position":2,"result":"integer"},"receiver":{"var":{"index":0}}}},"right":{"measure":{"operation":"listLength","argument":{"field":{"ref":{"owner":"Benitoite.Range.CheckedLength","constructor":"Benitoite.Range.CheckedLength","position":3,"result":"list"},"receiver":{"var":{"index":0}}}}}}}},"right":{"and":{"left":{"le":{"left":{"field":{"ref":{"owner":"Benitoite.Range.CheckedLength","constructor":"Benitoite.Range.CheckedLength","position":0,"result":"integer"},"receiver":{"var":{"index":0}}}},"right":{"field":{"ref":{"owner":"Benitoite.Range.CheckedLength","constructor":"Benitoite.Range.CheckedLength","position":2,"result":"integer"},"receiver":{"var":{"index":0}}}}}},"right":{"le":{"left":{"field":{"ref":{"owner":"Benitoite.Range.CheckedLength","constructor":"Benitoite.Range.CheckedLength","position":2,"result":"integer"},"receiver":{"var":{"index":0}}}},"right":{"field":{"ref":{"owner":"Benitoite.Range.CheckedLength","constructor":"Benitoite.Range.CheckedLength","position":1,"result":"integer"},"receiver":{"var":{"index":0}}}}}}}}}}}}],"ret":{"base":{"name":"Unit"}},"eff":[],"rangeParams":[],"proofSteps":null},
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
    "name": "checked_user_header",
    "prims": [],
    "effects": [],
    "resources": [],
    "dataDecls": [
      {
        "builtin": "ordinary",
        "package": "stdlib",
        "typeName": "CheckedLength",
        "isRecord": true,
        "extensible": false,
        "name": "Benitoite.Range.CheckedLength",
        "ntys": 1,
        "ctors": [
          {
            "constructorName": "CheckedLength",
            "fields": ["minimum","maximum","length","values"],
            "name": "Benitoite.Range.CheckedLength",
            "args": [{"base":{"name":"Integer"}},{"base":{"name":"Integer"}},{"base":{"name":"Integer"}},{"list":{"elem":{"tvar":{"index":0}}}}]
          }
        ],
        "variances": ["invariant"],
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
  "stdlib": {"group":"refinement_domains","name":"checked_user_header","functions":[],"impls":[]},
  "operators": []
}
"#

private def okBindingJson : String := r#"
{
  "input": {
    "dataTypes": [{"builtin":"ordinary","package":"stdlib","name":"Benitoite.Range.CheckedInteger","typeName":"CheckedInteger","isRecord":true,"extensible":false,"constructors":[["Benitoite.Range.CheckedInteger","CheckedInteger"]]},{"builtin":"ordinary","package":"stdlib","name":"Result","typeName":"Result","isRecord":false,"extensible":false,"constructors":[["Result.Ok","Ok"],["Result.Error","Error"]]},{"builtin":"ordinary","package":"stdlib","name":"Benitoite.Range.RangeError","typeName":"RangeError","isRecord":false,"extensible":false,"constructors":[["Benitoite.Range.RangeError.InvalidBounds","InvalidBounds"],["Benitoite.Range.RangeError.OutOfRange","OutOfRange"]]}],
    "group": "refinement_domains",
    "name": "checked_ok_binding",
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
              "header": {"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["v"],"params":[{"base":{"name":"Integer"}}],"ret":{"base":{"name":"Unit"}},"eff":[],"rangeParams":[],"proofSteps":null},
              "body": {"last":{"expr":{"matchE":{"ret":{"base":{"name":"Unit"}},"scrutinee":{"call":{"callee":{"funName":{"name":"fn:16","tys":[],"effs":[],"ranges":[]}},"labels":["minimum","maximum","value"],"positions":[0,1,2],"args":[{"literal":{"value":{"integer":{"value":0}}}},{"literal":{"value":{"integer":{"value":9}}}},{"local":{"index":0}}]}},"arms":[{"mk":{"alts":[{"pat":{"con":{"name":"Result.Ok","args":["var"]}},"slots":[0]}],"guard":null,"body":{"bind":{"shadow":false,"ty":{"refined":{"base":{"data":{"name":"Benitoite.Range.CheckedInteger","args":[]}},"predicate":{"and":{"left":{"le":{"left":{"field":{"ref":{"owner":"Benitoite.Range.CheckedInteger","constructor":"Benitoite.Range.CheckedInteger","position":0,"result":"integer"},"receiver":{"var":{"index":0}}}},"right":{"field":{"ref":{"owner":"Benitoite.Range.CheckedInteger","constructor":"Benitoite.Range.CheckedInteger","position":2,"result":"integer"},"receiver":{"var":{"index":0}}}}}},"right":{"le":{"left":{"field":{"ref":{"owner":"Benitoite.Range.CheckedInteger","constructor":"Benitoite.Range.CheckedInteger","position":2,"result":"integer"},"receiver":{"var":{"index":0}}}},"right":{"field":{"ref":{"owner":"Benitoite.Range.CheckedInteger","constructor":"Benitoite.Range.CheckedInteger","position":1,"result":"integer"},"receiver":{"var":{"index":0}}}}}}}}}},"expr":{"local":{"index":0}},"rest":{"last":{"expr":{"literal":{"value":"unit"}}}}}}}},{"mk":{"alts":[{"pat":{"con":{"name":"Result.Error","args":["wild"]}},"slots":[]}],"guard":null,"body":{"last":{"expr":{"literal":{"value":"unit"}}}}}}]}}}},
              "dictParams": [],
              "implementation": null,
              "method": null,
              "supers": []
            },
            "core": {
              "header": {"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["v"],"params":[{"base":{"name":"Integer"}}],"ret":{"base":{"name":"Unit"}},"eff":[],"rangeParams":[],"proofSteps":null},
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
    "name": "checked_ok_binding",
    "prims": [],
    "effects": [],
    "resources": [],
    "dataDecls": [
      {
        "builtin": "ordinary",
        "package": "stdlib",
        "typeName": "CheckedInteger",
        "isRecord": true,
        "extensible": false,
        "name": "Benitoite.Range.CheckedInteger",
        "ntys": 0,
        "ctors": [
          {
            "constructorName": "CheckedInteger",
            "fields": ["minimum","maximum","value"],
            "name": "Benitoite.Range.CheckedInteger",
            "args": [{"base":{"name":"Integer"}},{"base":{"name":"Integer"}},{"base":{"name":"Integer"}}]
          }
        ],
        "variances": [],
        "requirements": [],
        "publicBoundary": []
      },
      {
        "builtin": "ordinary",
        "package": "stdlib",
        "typeName": "Result",
        "isRecord": false,
        "extensible": false,
        "name": "Result",
        "ntys": 2,
        "ctors": [
          {"constructorName":"Ok","fields":null,"name":"Result.Ok","args":[{"tvar":{"index":0}}]},
          {
            "constructorName": "Error",
            "fields": null,
            "name": "Result.Error",
            "args": [{"tvar":{"index":1}}]
          }
        ],
        "variances": ["covariant","covariant"],
        "requirements": [],
        "publicBoundary": []
      },
      {
        "builtin": "ordinary",
        "package": "stdlib",
        "typeName": "RangeError",
        "isRecord": false,
        "extensible": false,
        "name": "Benitoite.Range.RangeError",
        "ntys": 0,
        "ctors": [
          {
            "constructorName": "InvalidBounds",
            "fields": null,
            "name": "Benitoite.Range.RangeError.InvalidBounds",
            "args": [{"base":{"name":"Integer"}},{"base":{"name":"Integer"}}]
          },
          {
            "constructorName": "OutOfRange",
            "fields": null,
            "name": "Benitoite.Range.RangeError.OutOfRange",
            "args": [{"base":{"name":"Integer"}},{"base":{"name":"Integer"}},{"base":{"name":"Integer"}}]
          }
        ],
        "variances": [],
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
  "stdlib": {
    "group": "refinement_domains",
    "name": "checked_ok_binding",
    "functions": [
      {
        "name": "fn:16",
        "bodyKey":"Range.checkInteger",
        "header": {"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["minimum","maximum","value"],"params":[{"base":{"name":"Integer"}},{"base":{"name":"Integer"}},{"base":{"name":"Integer"}}],"ret":{"data":{"name":"Result","args":[{"refined":{"base":{"data":{"name":"Benitoite.Range.CheckedInteger","args":[]}},"predicate":{"and":{"left":{"le":{"left":{"field":{"ref":{"owner":"Benitoite.Range.CheckedInteger","constructor":"Benitoite.Range.CheckedInteger","position":0,"result":"integer"},"receiver":{"var":{"index":0}}}},"right":{"field":{"ref":{"owner":"Benitoite.Range.CheckedInteger","constructor":"Benitoite.Range.CheckedInteger","position":2,"result":"integer"},"receiver":{"var":{"index":0}}}}}},"right":{"le":{"left":{"field":{"ref":{"owner":"Benitoite.Range.CheckedInteger","constructor":"Benitoite.Range.CheckedInteger","position":2,"result":"integer"},"receiver":{"var":{"index":0}}}},"right":{"field":{"ref":{"owner":"Benitoite.Range.CheckedInteger","constructor":"Benitoite.Range.CheckedInteger","position":1,"result":"integer"},"receiver":{"var":{"index":0}}}}}}}}}},{"data":{"name":"Benitoite.Range.RangeError","args":[]}}]}},"eff":[],"rangeParams":[],"proofSteps":null},
        "dictParams": []
      }
    ],
    "impls": []
  },
  "operators": []
}
"#

private def typeArgumentJson : String := r#"
{
  "input": {
    "dataTypes": [{"builtin":"ordinary","package":"stdlib","name":"Benitoite.Range.CheckedIndex","typeName":"CheckedIndex","isRecord":true,"extensible":false,"constructors":[["Benitoite.Range.CheckedIndex","CheckedIndex"]]},{"builtin":"option","package":"stdlib","name":"Option","typeName":"Option","isRecord":false,"extensible":false,"constructors":[["Option.None","None"],["Option.Some","Some"]]}],
    "group": "refinement_domains",
    "name": "checked_type_argument",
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
              "header": {"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["value"],"params":[{"refined":{"base":{"data":{"name":"Benitoite.Range.CheckedIndex","args":[{"base":{"name":"Integer"}}]}},"predicate":{"and":{"left":{"le":{"left":{"integer":{"value":0}},"right":{"field":{"ref":{"owner":"Benitoite.Range.CheckedIndex","constructor":"Benitoite.Range.CheckedIndex","position":1,"result":"integer"},"receiver":{"var":{"index":0}}}}}},"right":{"lt":{"left":{"field":{"ref":{"owner":"Benitoite.Range.CheckedIndex","constructor":"Benitoite.Range.CheckedIndex","position":1,"result":"integer"},"receiver":{"var":{"index":0}}}},"right":{"measure":{"operation":"listLength","argument":{"field":{"ref":{"owner":"Benitoite.Range.CheckedIndex","constructor":"Benitoite.Range.CheckedIndex","position":0,"result":"list"},"receiver":{"var":{"index":0}}}}}}}}}}}}],"ret":{"data":{"name":"Option","args":[{"refined":{"base":{"data":{"name":"Benitoite.Range.CheckedIndex","args":[{"base":{"name":"Integer"}}]}},"predicate":{"and":{"left":{"le":{"left":{"integer":{"value":0}},"right":{"field":{"ref":{"owner":"Benitoite.Range.CheckedIndex","constructor":"Benitoite.Range.CheckedIndex","position":1,"result":"integer"},"receiver":{"var":{"index":0}}}}}},"right":{"lt":{"left":{"field":{"ref":{"owner":"Benitoite.Range.CheckedIndex","constructor":"Benitoite.Range.CheckedIndex","position":1,"result":"integer"},"receiver":{"var":{"index":0}}}},"right":{"measure":{"operation":"listLength","argument":{"field":{"ref":{"owner":"Benitoite.Range.CheckedIndex","constructor":"Benitoite.Range.CheckedIndex","position":0,"result":"list"},"receiver":{"var":{"index":0}}}}}}}}}}}}]}},"eff":[],"rangeParams":[],"proofSteps":null},
              "body": {"last":{"expr":{"conCall":{"name":"Option.Some","tys":[{"refined":{"base":{"data":{"name":"Benitoite.Range.CheckedIndex","args":[{"base":{"name":"Integer"}}]}},"predicate":{"and":{"left":{"le":{"left":{"integer":{"value":0}},"right":{"field":{"ref":{"owner":"Benitoite.Range.CheckedIndex","constructor":"Benitoite.Range.CheckedIndex","position":1,"result":"integer"},"receiver":{"var":{"index":0}}}}}},"right":{"lt":{"left":{"field":{"ref":{"owner":"Benitoite.Range.CheckedIndex","constructor":"Benitoite.Range.CheckedIndex","position":1,"result":"integer"},"receiver":{"var":{"index":0}}}},"right":{"measure":{"operation":"listLength","argument":{"field":{"ref":{"owner":"Benitoite.Range.CheckedIndex","constructor":"Benitoite.Range.CheckedIndex","position":0,"result":"list"},"receiver":{"var":{"index":0}}}}}}}}}}}}],"args":[{"local":{"index":0}}]}}}},
              "dictParams": [],
              "implementation": null,
              "method": null,
              "supers": []
            },
            "core": {
              "header": {"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["value"],"params":[{"refined":{"base":{"data":{"name":"Benitoite.Range.CheckedIndex","args":[{"base":{"name":"Integer"}}]}},"predicate":{"and":{"left":{"le":{"left":{"integer":{"value":0}},"right":{"field":{"ref":{"owner":"Benitoite.Range.CheckedIndex","constructor":"Benitoite.Range.CheckedIndex","position":1,"result":"integer"},"receiver":{"var":{"index":0}}}}}},"right":{"lt":{"left":{"field":{"ref":{"owner":"Benitoite.Range.CheckedIndex","constructor":"Benitoite.Range.CheckedIndex","position":1,"result":"integer"},"receiver":{"var":{"index":0}}}},"right":{"measure":{"operation":"listLength","argument":{"field":{"ref":{"owner":"Benitoite.Range.CheckedIndex","constructor":"Benitoite.Range.CheckedIndex","position":0,"result":"list"},"receiver":{"var":{"index":0}}}}}}}}}}}}],"ret":{"data":{"name":"Option","args":[{"refined":{"base":{"data":{"name":"Benitoite.Range.CheckedIndex","args":[{"base":{"name":"Integer"}}]}},"predicate":{"and":{"left":{"le":{"left":{"integer":{"value":0}},"right":{"field":{"ref":{"owner":"Benitoite.Range.CheckedIndex","constructor":"Benitoite.Range.CheckedIndex","position":1,"result":"integer"},"receiver":{"var":{"index":0}}}}}},"right":{"lt":{"left":{"field":{"ref":{"owner":"Benitoite.Range.CheckedIndex","constructor":"Benitoite.Range.CheckedIndex","position":1,"result":"integer"},"receiver":{"var":{"index":0}}}},"right":{"measure":{"operation":"listLength","argument":{"field":{"ref":{"owner":"Benitoite.Range.CheckedIndex","constructor":"Benitoite.Range.CheckedIndex","position":0,"result":"list"},"receiver":{"var":{"index":0}}}}}}}}}}}}]}},"eff":[],"rangeParams":[],"proofSteps":null},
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
        "path": [0,0,1,0,1],
        "index": 0,
        "certificate": {"refute":{"proof":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"cases":{"left":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"cases":{"left":{"consume":{"next":{"derive":{"next":{"closeLinear":{"index":8}},"step":{"combine":{"expected":{"bound":-1,"coefficients":[0,0,0,0,0,0,0,0,0]},"terms":[[0,1],[7,1]]}}}}}},"right":{"consume":{"next":{"derive":{"next":{"closeLinear":{"index":8}},"step":{"combine":{"expected":{"bound":-1,"coefficients":[0,0,0,0,0,0,0,0,0]},"terms":[[1,1],[7,1]]}}}}}}}}}}}}}}}}}}}}}}}},"right":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"cases":{"left":{"consume":{"next":{"derive":{"next":{"closeLinear":{"index":8}},"step":{"combine":{"expected":{"bound":-1,"coefficients":[0,0,0,0,0,0,0,0,0]},"terms":[[0,1],[7,1]]}}}}}},"right":{"consume":{"next":{"derive":{"next":{"closeLinear":{"index":8}},"step":{"combine":{"expected":{"bound":-1,"coefficients":[0,0,0,0,0,0,0,0,0]},"terms":[[1,1],[7,1]]}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}},
        "actions": []
      },
      {
        "path": [0,0,1,0,3],
        "index": 0,
        "certificate": {"refute":{"proof":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"cases":{"left":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"cases":{"left":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"cases":{"left":{"consume":{"next":{"derive":{"next":{"closeLinear":{"index":15}},"step":{"combine":{"expected":{"bound":-1,"coefficients":[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]},"terms":[[0,1],[14,1]]}}}}}},"right":{"consume":{"next":{"derive":{"next":{"closeLinear":{"index":15}},"step":{"combine":{"expected":{"bound":-1,"coefficients":[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]},"terms":[[1,1],[14,1]]}}}}}}}}}}}}}}}}}}}}}}}},"right":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"closeAtom":{"negative":10,"positive":5}}}}}}}}}}}}}}}}}}}}}}}}}}}}}},"right":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"cases":{"left":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"closeAtom":{"negative":5,"positive":10}}}}}}}},"right":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"cases":{"left":{"consume":{"next":{"derive":{"next":{"closeLinear":{"index":15}},"step":{"combine":{"expected":{"bound":-1,"coefficients":[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]},"terms":[[0,1],[14,1]]}}}}}},"right":{"consume":{"next":{"derive":{"next":{"closeLinear":{"index":15}},"step":{"combine":{"expected":{"bound":-1,"coefficients":[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]},"terms":[[1,1],[14,1]]}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}},
        "actions": []
      }
    ]
  },
  "builtins": {
    "group": "refinement_domains",
    "name": "checked_type_argument",
    "prims": [],
    "effects": [],
    "resources": [],
    "dataDecls": [
      {
        "builtin": "ordinary",
        "package": "stdlib",
        "typeName": "CheckedIndex",
        "isRecord": true,
        "extensible": false,
        "name": "Benitoite.Range.CheckedIndex",
        "ntys": 1,
        "ctors": [
          {
            "constructorName": "CheckedIndex",
            "fields": ["values","index","element"],
            "name": "Benitoite.Range.CheckedIndex",
            "args": [{"list":{"elem":{"tvar":{"index":0}}}},{"base":{"name":"Integer"}},{"tvar":{"index":0}}]
          }
        ],
        "variances": ["invariant"],
        "requirements": [],
        "publicBoundary": []
      },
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
  "stdlib": {"group":"refinement_domains","name":"checked_type_argument","functions":[],"impls":[]},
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
  p.outside.isEmpty && p.constructors && p.records && p.implNames && p.unknownBuiltins.isEmpty

private def accepted (text : String) : Bool :=
  match prepared text with
  | .error _ => false
  | .ok p => ready p && (CheckAccept.checkProgramAccepted p.input p.accept p.materials.program).isOk

private def rejected (text : String) : Bool :=
  match prepared text with
  | .error _ => false
  | .ok p => ready p && match CheckAccept.checkProgramAccepted p.input p.accept p.materials.program with
    | .error (.typing e) => e.kind == .rejected
    | _ => false

private def sameType (actual : Ty) (expected : Refinement.Ty) : Bool :=
  match actual.toRelease with
  | .error _ => false
  | .ok ty => CheckCompare.rawTyEq [] ty expected

private def integerType : Refinement.Ty :=
  Refinement.InternalContracts.checkedIntegerType Refinement.StandardSafe.names
private def lengthType : Refinement.Ty :=
  Refinement.InternalContracts.checkedLengthType Refinement.StandardSafe.names (.base .integer)
private def indexType : Refinement.Ty :=
  Refinement.InternalContracts.checkedIndexType Refinement.StandardSafe.names (.base .integer)

-- InternalContracts.checkedIntegerType / checkedIntegerProjection: 標準 header の引数を篩付きで復号する。
#guard (match decoded standardHeaderJson with
  | .ok (_,_,s,_) => match s.functions with
    | [f] => match f.header.params with
      | [ty] => sameType ty integerType
      | _ => false
    | _ => false
  | .error _ => false) && accepted standardHeaderJson

-- InternalContracts.checkedLengthType / FunEntry.convert: 利用者 header の引数を篩付きで実入口へ渡す。
#guard (match decoded userHeaderJson with
  | .ok (i,_,_,_) => match i.definitions with
    | [d] => match d.scope with
      | .inScope s _ => match s.header.params with
        | [ty] => sameType ty lengthType
        | _ => false
      | _ => false
    | _ => false
  | .error _ => false) && accepted userHeaderJson

-- InternalContracts.checkInteger / checkedIntegerType: Ok の値の束縛の注釈を保つ。
#guard (match decoded okBindingJson with
  | .ok (i,_,_,_) => match i.definitions with
    | [d] => match d.scope with
      | .inScope s _ => match s.body with
        | .last (.matchE _ _ [.mk _ _ (.bind _ ty _ _), _]) => sameType ty integerType
        | _ => false
      | _ => false
    | _ => false
  | .error _ => false) && accepted okBindingJson

-- InternalContracts.checkedIndexType / Expr.conCall: 式の型引数の篩も同じ入口へ渡す。
#guard (match decoded typeArgumentJson with
  | .ok (i,_,_,_) => match i.definitions with
    | [d] => match d.scope with
      | .inScope s _ => match s.body with
        | .last (.conCall "Option.Some" [ty] _) => sameType ty indexType
        | _ => false
      | _ => false
    | _ => false
  | .error _ => false) && accepted typeArgumentJson

-- FunEntry.convert / StandardModel.Body.b092: 交換した標準 header を実際の精密な本体の依存列と照らす。
#guard match prepared standardHeaderJson with
  | .error _ => false
  | .ok p => match p.materials.trustedFuns.lookup "fn:92",
      (Refinement.StandardModel.program []).defs "%Range.minimum.refined" with
    | some actual, some standard =>
      (Refinement.PublicNames.safeEntries.find? (·.publicName == "Range.minimum")).any
        (fun e => e.composed == some "%Range.minimum.refined") &&
      actual.tparams.isEmpty && standard.tparams.isEmpty && actual.neffs == standard.neffs &&
      actual.rangeParams == standard.rkinds && actual.dictParams.isEmpty &&
      CheckCompare.rawTelEq p.input.formation.atoms actual.tel standard.tel
    | _, _ => false

-- InternalContracts.checkInteger / StandardModel.Body.b016: 成功型の篩を実際の公開の本体と照らす。
#guard match prepared okBindingJson with
  | .error _ => false
  | .ok p => match p.materials.trustedFuns.lookup "fn:16",
      (Refinement.StandardModel.program []).defs "Range.checkInteger" with
    | some actual, some standard => actual.tparams.isEmpty && standard.tparams.isEmpty &&
      actual.neffs == standard.neffs && actual.rangeParams == standard.rkinds &&
      actual.dictParams.isEmpty && CheckCompare.rawTelEq p.input.formation.atoms actual.tel standard.tel
    | _, _ => false

-- ConDecl / StandardModel.program.cons: 構成子の欄は篩を含まない元の型と一致する。
private def ordinaryConstructor (text name : String) (ntys : Nat) (fields : List Refinement.Ty) : Bool :=
  match prepared text with
  | .error _ => false
  | .ok p => ready p && match p.materials.program.cons name,
      (Refinement.StandardModel.program []).cons name with
    | some actual, some standard => actual.data == name && actual.ntys == ntys &&
      actual.args.length == fields.length && standard.data == name && standard.ntys == ntys &&
      standard.args.length == fields.length &&
      (actual.args.zip fields).all (fun (a,b) => CheckCompare.rawTyEq [] a b) &&
      (standard.args.zip fields).all (fun (a,b) => CheckCompare.rawTyEq [] a b)
    | _, _ => false

-- StandardOrdinaryCoreBodies.Record.fields: 各入力が使う構成子を必ず表で照合する。
#guard ordinaryConstructor standardHeaderJson "Benitoite.Range.CheckedInteger" 0
    [.base .integer,.base .integer,.base .integer] &&
  ordinaryConstructor userHeaderJson "Benitoite.Range.CheckedLength" 1
    [.base .integer,.base .integer,.base .integer,.list (.tvar 0)] &&
  ordinaryConstructor okBindingJson "Benitoite.Range.CheckedInteger" 0
    [.base .integer,.base .integer,.base .integer] &&
  ordinaryConstructor typeArgumentJson "Benitoite.Range.CheckedIndex" 1
    [.list (.tvar 0),.base .integer,.tvar 0]

private inductive DataDependency where
  | unused | requirement | publicBoundary

-- CheckedInteger を使う同じ本体に、別の標準宣言 CheckedLength を一件加える。
private def fullDataTable (dependency : DataDependency) (firstField : Ty)
    (variance : Refinement.Variance) : Except String (List String × Except String Unit) := do
  let (i,b,s,ops) ← decoded standardHeaderJson
  let (_,lengthTable,_,_) ← decoded userHeaderJson
  let [integer] := b.dataDecls | throw "expected one CheckedInteger declaration"
  let [length] := lengthTable.dataDecls | throw "expected one CheckedLength declaration"
  let [ctor] := length.ctors | throw "expected one CheckedLength constructor"
  let _ :: fields := ctor.args | throw "expected a CheckedLength field"
  let target : Ty := .data "Benitoite.Range.CheckedLength" [.base "Integer"]
  let integer := match dependency with
    | .unused => integer
    | .requirement => { integer with requirements := [target] }
    | .publicBoundary => { integer with publicBoundary := [(.positive, target)] }
  let length := { length with ctors := [{ ctor with args := firstField :: fields }], variances := [variance] }
  let b := { b with dataDecls := [integer, length] }
  let i := { i with dataTypes := b.dataDecls.map DataEntry.info }
  let result : Except String Unit := do
    let p ← (prepare i b s ops).mapError ("preparation: " ++ ·)
    if !ready p then throw "invalid declaration tables"
    match CheckAccept.checkProgramAccepted p.input p.accept p.materials.program with
    | .ok () => pure ()
    | .error (.typing e) => throw s!"typing: {e.reason}"
    | .error (.cover ..) => throw "scope acceptance failed"
  return ((closureOf i b s ops).data, result)

-- 閉包の外でも、List の欄の反変宣言は準備で拒否する。
#guard match fullDataTable .unused (.base "Integer") .contravariant with
  | .ok (["Benitoite.Range.CheckedInteger"], .error reason) => reason == "preparation: invalid data variance"
  | _ => false

-- 変性を保つ欄の型の差も、参照が制約か公開境界にあれば標準表との照合で拒否する。
#guard match fullDataTable .unused (.base "String") .invariant with
  | .ok (["Benitoite.Range.CheckedInteger"], .ok ()) => true
  | _ => false

#guard [DataDependency.requirement, .publicBoundary].all fun dependency =>
  match fullDataTable dependency (.base "String") .invariant with
  | .ok (["Benitoite.Range.CheckedInteger", "Benitoite.Range.CheckedLength"], .error reason) =>
    reason == "preparation: data declaration disagrees with the standard table: [Benitoite.Range.CheckedLength]"
  | _ => false


-- CheckAccept.checkProgramAccepted: 準備の成功後に、必要な篩の欠落と契約を越える要求を拒否する。
private def standardMissingJson : String :=
  standardHeaderJson.replace r#""names":["c"],"params":[{"refined":{"base":{"data":{"name":"Benitoite.Range.CheckedInteger","args":[]}},"predicate":{"and":{"left":{"le":{"left":{"field":{"ref":{"owner":"Benitoite.Range.CheckedInteger","constructor":"Benitoite.Range.CheckedInteger","position":0,"result":"integer"},"receiver":{"var":{"index":0}}}},"right":{"field":{"ref":{"owner":"Benitoite.Range.CheckedInteger","constructor":"Benitoite.Range.CheckedInteger","position":2,"result":"integer"},"receiver":{"var":{"index":0}}}}}},"right":{"le":{"left":{"field":{"ref":{"owner":"Benitoite.Range.CheckedInteger","constructor":"Benitoite.Range.CheckedInteger","position":2,"result":"integer"},"receiver":{"var":{"index":0}}}},"right":{"field":{"ref":{"owner":"Benitoite.Range.CheckedInteger","constructor":"Benitoite.Range.CheckedInteger","position":1,"result":"integer"},"receiver":{"var":{"index":0}}}}}}}}}}]"#
    r#""names":["c"],"params":[{"data":{"name":"Benitoite.Range.CheckedInteger","args":[]}}]"#

private def userBeyondJson : String :=
  userHeaderJson.replace r#""ty":{"refined":{"base":{"data":{"name":"Benitoite.Range.CheckedLength","args":[{"base":{"name":"Integer"}}]}},"predicate":{"and":{"left":{"eq":{"left":{"field":{"ref":{"owner":"Benitoite.Range.CheckedLength","constructor":"Benitoite.Range.CheckedLength","position":2,"result":"integer"},"receiver":{"var":{"index":0}}}},"right":{"measure":{"operation":"listLength","argument":{"field":{"ref":{"owner":"Benitoite.Range.CheckedLength","constructor":"Benitoite.Range.CheckedLength","position":3,"result":"list"},"receiver":{"var":{"index":0}}}}}}}},"right":{"and":{"left":{"le":{"left":{"field":{"ref":{"owner":"Benitoite.Range.CheckedLength","constructor":"Benitoite.Range.CheckedLength","position":0,"result":"integer"},"receiver":{"var":{"index":0}}}},"right":{"field":{"ref":{"owner":"Benitoite.Range.CheckedLength","constructor":"Benitoite.Range.CheckedLength","position":2,"result":"integer"},"receiver":{"var":{"index":0}}}}}},"right":{"le":{"left":{"field":{"ref":{"owner":"Benitoite.Range.CheckedLength","constructor":"Benitoite.Range.CheckedLength","position":2,"result":"integer"},"receiver":{"var":{"index":0}}}},"right":{"field":{"ref":{"owner":"Benitoite.Range.CheckedLength","constructor":"Benitoite.Range.CheckedLength","position":1,"result":"integer"},"receiver":{"var":{"index":0}}}}}}}}}}}},"expr""#
    r#""ty":{"refined":{"base":{"refined":{"base":{"data":{"name":"Benitoite.Range.CheckedLength","args":[{"base":{"name":"Integer"}}]}},"predicate":{"and":{"left":{"eq":{"left":{"field":{"ref":{"owner":"Benitoite.Range.CheckedLength","constructor":"Benitoite.Range.CheckedLength","position":2,"result":"integer"},"receiver":{"var":{"index":0}}}},"right":{"measure":{"operation":"listLength","argument":{"field":{"ref":{"owner":"Benitoite.Range.CheckedLength","constructor":"Benitoite.Range.CheckedLength","position":3,"result":"list"},"receiver":{"var":{"index":0}}}}}}}},"right":{"and":{"left":{"le":{"left":{"field":{"ref":{"owner":"Benitoite.Range.CheckedLength","constructor":"Benitoite.Range.CheckedLength","position":0,"result":"integer"},"receiver":{"var":{"index":0}}}},"right":{"field":{"ref":{"owner":"Benitoite.Range.CheckedLength","constructor":"Benitoite.Range.CheckedLength","position":2,"result":"integer"},"receiver":{"var":{"index":0}}}}}},"right":{"le":{"left":{"field":{"ref":{"owner":"Benitoite.Range.CheckedLength","constructor":"Benitoite.Range.CheckedLength","position":2,"result":"integer"},"receiver":{"var":{"index":0}}}},"right":{"field":{"ref":{"owner":"Benitoite.Range.CheckedLength","constructor":"Benitoite.Range.CheckedLength","position":1,"result":"integer"},"receiver":{"var":{"index":0}}}}}}}}}}}},"predicate":{"lt":{"left":{"field":{"ref":{"owner":"Benitoite.Range.CheckedLength","constructor":"Benitoite.Range.CheckedLength","position":2,"result":"integer"},"receiver":{"var":{"index":0}}}},"right":{"integer":{"value":0}}}}}},"expr""#

private def okBeyondJson : String :=
  okBindingJson.replace r#""ty":{"refined":{"base":{"data":{"name":"Benitoite.Range.CheckedInteger","args":[]}},"predicate":{"and":{"left":{"le":{"left":{"field":{"ref":{"owner":"Benitoite.Range.CheckedInteger","constructor":"Benitoite.Range.CheckedInteger","position":0,"result":"integer"},"receiver":{"var":{"index":0}}}},"right":{"field":{"ref":{"owner":"Benitoite.Range.CheckedInteger","constructor":"Benitoite.Range.CheckedInteger","position":2,"result":"integer"},"receiver":{"var":{"index":0}}}}}},"right":{"le":{"left":{"field":{"ref":{"owner":"Benitoite.Range.CheckedInteger","constructor":"Benitoite.Range.CheckedInteger","position":2,"result":"integer"},"receiver":{"var":{"index":0}}}},"right":{"field":{"ref":{"owner":"Benitoite.Range.CheckedInteger","constructor":"Benitoite.Range.CheckedInteger","position":1,"result":"integer"},"receiver":{"var":{"index":0}}}}}}}}}},"expr""#
    r#""ty":{"refined":{"base":{"refined":{"base":{"data":{"name":"Benitoite.Range.CheckedInteger","args":[]}},"predicate":{"and":{"left":{"le":{"left":{"field":{"ref":{"owner":"Benitoite.Range.CheckedInteger","constructor":"Benitoite.Range.CheckedInteger","position":0,"result":"integer"},"receiver":{"var":{"index":0}}}},"right":{"field":{"ref":{"owner":"Benitoite.Range.CheckedInteger","constructor":"Benitoite.Range.CheckedInteger","position":2,"result":"integer"},"receiver":{"var":{"index":0}}}}}},"right":{"le":{"left":{"field":{"ref":{"owner":"Benitoite.Range.CheckedInteger","constructor":"Benitoite.Range.CheckedInteger","position":2,"result":"integer"},"receiver":{"var":{"index":0}}}},"right":{"field":{"ref":{"owner":"Benitoite.Range.CheckedInteger","constructor":"Benitoite.Range.CheckedInteger","position":1,"result":"integer"},"receiver":{"var":{"index":0}}}}}}}}}},"predicate":{"lt":{"left":{"field":{"ref":{"owner":"Benitoite.Range.CheckedInteger","constructor":"Benitoite.Range.CheckedInteger","position":2,"result":"integer"},"receiver":{"var":{"index":0}}}},"right":{"field":{"ref":{"owner":"Benitoite.Range.CheckedInteger","constructor":"Benitoite.Range.CheckedInteger","position":0,"result":"integer"},"receiver":{"var":{"index":0}}}}}}}},"expr""#

private def typeArgumentMissingJson : String :=
  typeArgumentJson.replace r#""names":["value"],"params":[{"refined":{"base":{"data":{"name":"Benitoite.Range.CheckedIndex","args":[{"base":{"name":"Integer"}}]}},"predicate":{"and":{"left":{"le":{"left":{"integer":{"value":0}},"right":{"field":{"ref":{"owner":"Benitoite.Range.CheckedIndex","constructor":"Benitoite.Range.CheckedIndex","position":1,"result":"integer"},"receiver":{"var":{"index":0}}}}}},"right":{"lt":{"left":{"field":{"ref":{"owner":"Benitoite.Range.CheckedIndex","constructor":"Benitoite.Range.CheckedIndex","position":1,"result":"integer"},"receiver":{"var":{"index":0}}}},"right":{"measure":{"operation":"listLength","argument":{"field":{"ref":{"owner":"Benitoite.Range.CheckedIndex","constructor":"Benitoite.Range.CheckedIndex","position":0,"result":"list"},"receiver":{"var":{"index":0}}}}}}}}}}}}]"#
    r#""names":["value"],"params":[{"data":{"name":"Benitoite.Range.CheckedIndex","args":[{"base":{"name":"Integer"}}]}}]"#

-- InternalContracts.checkedIntegerProjection: 篩のない data の値は標準の引数へ渡せない。
#guard rejected standardMissingJson
-- InternalContracts.checkedLengthType: 長さが負であるという追加の主張は導けない。
#guard rejected userBeyondJson
-- InternalContracts.checkInteger: 成功値から value < minimum は導けない。
#guard rejected okBeyondJson
-- InternalContracts.checkedIndexType / Expr.conCall: 型引数の篩を元の引数の事実にしない。
#guard rejected typeArgumentMissingJson

/-- 前提の下限を 0 + 0 と書き、ゴールの下限との構文上一致を外す。
線形式に直すと同じなので、元の証明書を同じ鍵で再検査できる。 -/
private def argumentCertificateCase (misplaced : Option Nat) : Except String Prepared := do
  let (i, table, stdlib, ops) ← decoded typeArgumentJson
  let [d] := i.definitions | throw "expected one definition"
  let .inScope surface core := d.scope | throw "expected source and core bodies"
  let [.refined base (.and (.le (.integer 0) index) upper)] := surface.header.params
    | throw "expected the CheckedIndex bounds"
  let params := [Ty.refined base (.and (.le (.add (.integer 0) (.integer 0)) index) upper)]
  let surface := {surface with header := {surface.header with params}}
  let core := {core with header := {core.header with params}}
  let d := {d with scope := .inScope surface core}
  let certificates := match misplaced with
    | none => i.logicCertificates
    | some child => i.logicCertificates.flatMap fun entry =>
      if entry.path == [0, 0, 1, 0, child] then
        let moved := {entry with path := [0, 0, 1, 0, 9, child]}
        -- 子 3 は子 1 で導入した篩を前提に持つ。元の鍵の証明書を優先することを確かめる。
        if child == 3 then [{entry with certificate := .use 0}, moved] else [moved]
      else [entry]
  prepare {i with definitions := [d], logicCertificates := certificates} table stdlib ops

-- 同じ構成子の引数で、値の篩の導入と型の部分型は別の鍵で検査する。
-- 基の入力は証明書つきで受理し、証明書を置き違えた入力だけを拒否する（下の二行）。
#guard match argumentCertificateCase none with
  | .error _ => false
  | .ok p => ready p && (CheckAccept.checkProgramAccepted p.input p.accept p.materials.program).isOk

private def misplacedArgumentCertificate (child : Nat) : Bool :=
  match argumentCertificateCase (some child) with
  | .error _ => false
  | .ok p => ready p && match CheckAccept.checkProgramAccepted p.input p.accept p.materials.program with
    | .error (.typing e) => e.kind == .rejected && e.reason == "type or certificate check failed"
    | _ => false

#guard misplacedArgumentCertificate 1
#guard misplacedArgumentCertificate 3

-- 元の前提に目標の二つの部分がある場合は、外部の証明書なしで閉じる。
#guard match (do
    let (i, table, stdlib, ops) ← decoded typeArgumentJson
    prepare {i with logicCertificates := []} table stdlib ops) with
  | .error _ => false
  | .ok p => ready p && (CheckAccept.checkProgramAccepted p.input p.accept p.materials.program).isOk

#print axioms misplacedArgumentCertificate

end Benitoite.Exchange.CheckedDataEntryExamples
