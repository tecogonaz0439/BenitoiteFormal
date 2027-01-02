import Benitoite.Exchange.Builtins
import Benitoite.Interval.Exchange

/-!
# 署名の型引数の列を交換しないことの例

外から受ける版付きの交換文書の読み手（corpus の `V19.readCorpus`、網羅性と資料の `validateBody`、組込みの表の
`Builtins.lean` の `V19.readBuiltinRows`、区間の交換の `Interval/Exchange.lean` の `decodeCorpus`、証明書の応答の
`ProofAnswerData.lean` の `decode`）は、記号の署名の欄 `typeArgs` を、空の列 `"typeArgs": []` も含めて断る
（`rejectUnexchangedTypeArgs`）。証明書の応答の読み手は照会と組で読むので、その例は証明書の再検査の試験
（`tests/test_proof_recheck.py`）に置き、ここではほかの読み手を確かめる。各読み手について、通る文書を
基準にし、篩の述語の中の記号の適用の署名にだけ欄を足した文書を読ませる。欄の無い署名は今までどおり読む。
汎用の JSON の読み書き（`RefinedJson.lean`）は、空でない型引数の列を持つ署名を今までどおり読み書きする。
-/
namespace Benitoite.Exchange.TypeArgsExchangeExamples
open Lean
open Benitoite.Release.Refinement (SymbolSig SymbolRef Pred LogicBuiltin SortSlot listAtSig)

/-! ## 署名・述語と、欄を足す写し -/

private def intSig : SymbolSig := { arguments := [.fixed .integer], result := .fixed .integer, resultData := none }

/-- 調べる記号と、型引数の列を持たない署名の適用。組込みの二つ（`intDiv`・`listAt`）と、組込み以外の二つ
（`defined`・`param`）である。 -/
private def applications : List (SymbolRef × Benitoite.Release.Refinement.Term) := [
  (.builtin .intDiv, .app (.builtin .intDiv) LogicBuiltin.intDiv.signature [some (.var 0), some (.integer 2)]),
  (.builtin .listAt, .app (.builtin .listAt) (listAtSig .integer) [some (.listValue []), some (.integer 0)]),
  (.defined "f", .app (.defined "f") intSig [some (.var 0)]),
  (.param 0, .app (.param 0) intSig [some (.var 0)])]

/-- 述語の上の位置に適用を置く。 -/
private def flatPred (t : Benitoite.Release.Refinement.Term) : Pred := .eq (.var 0) t

/-- 述語の中の適用の引数の中に適用を置き、連言と否定の内側に入れる。外側の記号は `defined "outer"` である。 -/
private def nestedPred (t : Benitoite.Release.Refinement.Term) : Pred :=
  .and .truth (.not (.eq (.var 0) (.app (.defined "outer") intSig [some t])))

private def refinedTy (p : Pred) : Benitoite.Exchange.Ty := .refined (.base "Integer") p

/-- 記号 `f` の適用の署名にだけ、欄 `typeArgs` を値 `ta` で足す。ほかの記号の適用と、記号の適用でない欄は変えない。 -/
private partial def addTypeArgs (f ta : Json) : Json → Json
  | .arr xs => .arr (xs.map (addTypeArgs f ta))
  | .obj kvs => Json.mkObj (kvs.toArray.toList.map fun (k, v) =>
      let v := addTypeArgs f ta v
      (k, if k == "app" then patch v else v))
  | j => j
where
  patch (v : Json) : Json :=
    match v.getObjVal? "symbol", v.getObjVal? "sig" with
    | .ok g, .ok s => if g == f then v.setObjVal! "sig" (s.setObjVal! "typeArgs" ta) else v
    | _, _ => v

/-- 文書のどこかに欄 `typeArgs` があるか。 -/
private partial def hasTypeArgs : Json → Bool
  | .arr xs => xs.any hasTypeArgs
  | .obj kvs => kvs.toArray.any fun (k, v) => k == "typeArgs" || hasTypeArgs v
  | _ => false

/-- 足す型引数の列: 空の列、固定の sort 一つ、型変数一つ、観測の無い位置一つ、重複を含む複数。 -/
private def typeArgLists : List Json := [
  Json.arr #[],
  toJson ([.fixed .integer] : List SortSlot),
  toJson ([.tvar 0] : List SortSlot),
  toJson ([.unobserved] : List SortSlot),
  toJson ([.fixed .integer, .tvar 0, .fixed .integer, .unobserved, .unobserved] : List SortSlot)]

/-- 断る文が欄 `typeArgs` の拒否であること（ほかの形の誤りで落ちていないこと）。 -/
private def rejectsTypeArgs (r : Except String Unit) : Bool :=
  match r with
  | .error e => e == "unsupported exchange field: typeArgs"
  | .ok _ => false

/-! ## 読み手ごとの通る文書 -/

private def identity : Benitoite.Release.Refinement.StandardStatic.Identity := ⟨1, "example", "".pushn '0' 64⟩

private def header (p : Pred) : Header := {
  tparams := [], neffs := 0, effParams := [], names := ["x"], params := [refinedTy p],
  ret := .base "Unit", eff := [], proofSteps := none }

private def input : Input := {
  dataTypes := [], group := "exchange-example", name := "type-args", excluded := [], definitions := [],
  constants := [], ops := [], effects := [], primOps := [], classes := [], impls := [],
  scopeAcceptance := toJson ({patterns := [], hosts := [], limits := ⟨⟨1, 1⟩, ⟨1, 1⟩⟩} : ScopeAcceptanceEntry),
  issuerEffects := [], handlerObservations := [] }

/-- corpus の入力の行。定義の引数の型（表層と核の両方の頭部）に篩の述語 `p` を置く。 -/
private def corpusRow (p : Pred) : Json :=
  let surface := Json.mkObj [
    ("package", .str "root"), ("coverageView", .arr #[]), ("header", toJson (header p)),
    ("body", toJson (Block.last .unit)), ("dictParams", .arr #[]),
    ("implementation", Json.null), ("method", Json.null), ("supers", .arr #[]),
    ("effectiveProofSteps", Json.null)]
  let core : CoreDef := {header := header p, body := .ret (.const .unit), lambdaEffects := [], supers := []}
  let scope := Json.mkObj [("inScope", Json.mkObj [("surface", surface), ("core", toJson core)])]
  let definition := Json.mkObj [("name", .str "probe (fn:0)"), ("scope", scope), ("annotations", Json.mkObj [])]
  (toJson input).setObjVal! "definitions" (.arr #[definition])

/-- corpus 29（`V19.readCorpus`）。 -/
private def corpusDoc (p : Pred) : Json :=
  Json.mkObj [("version", toJson (29 : Nat)), ("standardTable", toJson identity), ("inputs", .arr #[corpusRow p])]

/-- 交換の外で組み立てた corpus の資料（`validateBody "corpus"` と `readCorpusMaterial`）。 -/
private def materialDoc (p : Pred) : Json :=
  Json.mkObj [("operators", .arr #[]), ("inputs", .arr #[corpusRow p])]

/-- プログラムの網羅性の文書（版 9。`exchangeJson "coverage-program"`）。match の対象の型に述語を置く。 -/
private def coverageProgramDoc (p : Pred) : Json :=
  let row := Json.mkObj [("package", .str "root"), ("coverageView", .arr #[]), ("node", toJson (0 : Nat)),
    ("rangeParams", .arr #[]), ("scrutineeTy", toJson (refinedTy p)), ("arms", .arr #[])]
  Json.mkObj [("version", toJson Refined.coverageProgramVersion), ("inputs", .arr #[Json.mkObj [
    ("group", .str "exchange-example"), ("name", .str "type-args"),
    ("matches", .arr #[row]), ("bindings", .arr #[])]])]

/-- 入力で宣言する data。構成子の引数の型に述語を置く。 -/
private def dataEntry (p : Pred) : DataEntry := {
  builtin := .ordinary, package := "root", typeName := "Holder", isRecord := false, extensible := false,
  name := "root.Holder", ntys := 0,
  ctors := [{ constructorName := some "Holder", fields := none, name := "root.Holder", args := [refinedTy p] }] }

/-- 組込みの表の読み手が照合する標準のカタログの識別子。 -/
private def standardIdentity : Except String Benitoite.Release.Refinement.StandardStatic.Identity := do
  let data ← Json.parse V19.standardCatalogText
  return ⟨← data.getObjValAs? Nat "revision", ← data.getObjValAs? String "profile", V19.standardCatalogDigest⟩

/-- 組込みの表（`readBuiltins`。`V19.readBuiltinRows` を通る）。入力の data の宣言に述語を置く。 -/
private def builtinsDoc (p : Pred) : Json :=
  let row := Json.mkObj [("group", .str "exchange-example"), ("name", .str "type-args"),
    ("primitives", .arr #[]), ("effects", .arr #[]), ("dataDecls", toJson [dataEntry p])]
  Json.mkObj [("version", toJson V19.tableVersion),
    ("standardTable", match standardIdentity with | .ok i => toJson i | .error _ => Json.null),
    ("inputs", .arr #[row])]

/-- 交換の外で組み立てた組込みの表の行（`readBuiltinMaterial`。`validateBody "builtins"` を通る）。 -/
private def builtinMaterialDoc (p : Pred) : Json :=
  let row : BuiltinInput := {
    group := "exchange-example", name := "type-args", prims := [], effects := [], resources := [],
    dataDecls := [dataEntry p], summaries := [], statePure := [], supplementalData := [], supplementalPrims := [],
    effKinds := [], valKinds := [], admitsR := [], valContents := [] }
  Json.mkObj [("inputs", toJson [row])]

/-- 区間の交換の文書。`Interval/ExchangeExamples.lean` の例と同じ形で、定義の型と、型の表の根（鍵 0）の型に
同じ述語を置く。 -/
private def intervalSample : String := r#"{
  "kind":"interval-corpus", "version":4, "surfaceVersion":20,
  "traversalVersion":1, "profile":"base",
  "inputs":[{
    "name":"division", "fuel":"100",
    "limits":{"body":{"operations":"100000","items":"100000"},
              "whole":{"operations":"1000000","items":"1000000"}},
    "initial":{"body":{"operations":"0","temporary":"0","saved":"0","peak":"0"},
               "whole":{"operations":"0","saved":"0","peak":"0"}},
    "constants":[], "standards":[], "apiAt":[],
    "modules":[{"name":"Main", "definitions":[{
      "name":"Main.divide", "kind":"function", "rangeParams":[], "params":[],
      "type":{"base":{"name":"Integer"}},
      "body":{"last":{"expr":{"paren":{"inner":{"binary":{
        "op":"intDiv", "operand":{"base":{"name":"Integer"}},
        "lhs":{"literal":{"value":{"integer":{"value":8}}}},
        "rhs":{"literal":{"value":{"integer":{"value":0}}}}
      }}}}}},
      "types":[
        {"key":["Main.divide","0"],"type":{"base":{"name":"Integer"}}},
        {"key":["Main.divide","1"],"type":{"base":{"name":"Integer"}}},
        {"key":["Main.divide","2"],"type":{"base":{"name":"Integer"}}},
        {"key":["Main.divide","3"],"type":{"base":{"name":"Integer"}}},
        {"key":["Main.divide","4"],"type":{"base":{"name":"Integer"}}}
      ],
      "sourceKeys":[["Main.divide","2"]],
      "expected":{
        "integer":"top", "boolean":[false,false], "other":false,"mayFail":true,
        "nonIntegerOther":false,"returnedInteger":"bottom",
        "widths":{"Integer8":"bottom","Integer16":"bottom","Integer32":"bottom",
                  "UnsignedInteger16":"bottom","UnsignedInteger32":"bottom","UnsignedInteger64":"bottom"},
        "returnedWidths":{"Integer8":"bottom","Integer16":"bottom","Integer32":"bottom",
                          "UnsignedInteger16":"bottom","UnsignedInteger32":"bottom","UnsignedInteger64":"bottom"},
        "warnings":[{"key":["Main.divide","2"],
          "operation":{"binary":"intDiv","type":{"base":{"name":"Integer"}}},
          "cause":"zeroDivisor"}],
        "coverage":"complete", "returnUnknown":false,
        "after":{"body":{"operations":"0","temporary":"0","saved":"0","peak":"0"},
                 "whole":{"operations":"0","saved":"0","peak":"0"}}
      }
    }]}]
  }]
}"#

/-- 文書の道 `path` の値を `value` に替える。 -/
private def replaceAt : List String → Json → Json → Option Json
  | [], value, _ => some value
  | key :: rest, value, .obj fields => do
      let previous ← fields[key]?
      let next ← replaceAt rest value previous
      pure (Json.mkObj (fields.toArray.toList.map fun (k,v) => (k, if k == key then next else v)))
  | key :: rest, value, .arr values => do
      let index ← key.toNat?
      let previous ← values[index]?
      let next ← replaceAt rest value previous
      pure (.arr (values.set! index next))
  | _, _, _ => none

private def intervalDoc (p : Pred) : Json :=
  let definition := ["inputs", "0", "modules", "0", "definitions", "0"]
  let ty := toJson (refinedTy p)
  match (Benitoite.Interval.Exchange.UniqueJson.parse intervalSample).toOption.bind (replaceAt (definition ++ ["type"]) ty)
      |>.bind (replaceAt (definition ++ ["types", "0", "type"]) ty) with
  | some j => j
  | none => Json.null

private def asUnit {α : Type} (r : Except String α) : Except String Unit := r.map fun _ => ()

/-- 読み手と、述語から作る通る文書。 -/
private def readers : List (String × (Json → Except String Unit) × (Pred → Json)) := [
  ("corpus", fun j => asUnit (V19.readCorpus identity j), corpusDoc),
  ("validateBody", validateBody "corpus", materialDoc),
  ("readCorpusMaterial", fun j => do
    let _ ← readCorpusMaterial (← j.getObjVal? "operators") (← j.getObjVal? "inputs"), materialDoc),
  ("coverage-program", fun j => asUnit (exchangeJson "coverage-program" j), coverageProgramDoc),
  ("builtins", fun j => asUnit (readBuiltins j), builtinsDoc),
  ("readBuiltinMaterial", fun j => do let _ ← readBuiltinMaterial (← j.getObjVal? "inputs"), builtinMaterialDoc),
  ("interval", fun j => asUnit (Benitoite.Interval.Exchange.decodeCorpus j), intervalDoc)]

/-! ## 陽性の対照: 欄の無い署名は今までどおり読む -/

#guard readers.all fun (_, read, doc) => applications.all fun (_, t) =>
  !hasTypeArgs (doc (flatPred t)) && (read (doc (flatPred t))).isOk
#guard readers.all fun (_, read, doc) => applications.all fun (_, t) =>
  !hasTypeArgs (doc (nestedPred t)) && (read (doc (nestedPred t))).isOk
-- 資料の読み手（`readCorpusMaterial`）でも、定義を一つ持つ入力を読める。
#guard match readCorpusMaterial (.arr #[]) (.arr #[corpusRow (flatPred (.app (.defined "f") intSig [some (.var 0)]))]) with
  | .ok (_, [i]) => i.definitions.length == 1
  | _ => false
-- 資料の読み手は、表層と核の頭部の引数の型に、`defined "f"` の適用とその署名を持つ篩の述語を残す。
private def fPred : Pred := flatPred (.app (.defined "f") intSig [some (.var 0)])
#guard match readCorpusMaterial (.arr #[]) (.arr #[corpusRow fPred]) with
  | .ok (_, [i]) => match i.definitions with
    | [d] => match d.scope with
      | .inScope s c => toJson s.header.params == toJson [refinedTy fPred] &&
          toJson c.header.params == toJson [refinedTy fPred]
      | _ => false
    | _ => false
  | _ => false

/-! ## 欄を足した署名は、空の列も含めて断る -/

-- 述語の上の位置の適用の署名。組込み（`intDiv`・`listAt`）と組込み以外（`defined`・`param`）の両方。
#guard readers.all fun (_, read, doc) => applications.all fun (f, t) => typeArgLists.all fun ta =>
  let j := addTypeArgs (toJson f) ta (doc (flatPred t))
  hasTypeArgs j && rejectsTypeArgs (read j)
-- 入れ子の項（述語の中の適用の引数の中の適用）の署名だけに欄がある。
#guard readers.all fun (_, read, doc) => applications.all fun (f, t) => typeArgLists.all fun ta =>
  let j := addTypeArgs (toJson f) ta (doc (nestedPred t))
  hasTypeArgs j && rejectsTypeArgs (read j)
-- 外側の適用の署名の欄だけでも断る（入れ子の内側の記号を区別して足していることの対照）。
#guard readers.all fun (_, read, doc) => typeArgLists.all fun ta =>
  let j := addTypeArgs (toJson (SymbolRef.defined "outer")) ta (doc (nestedPred (.app (.param 0) intSig [some (.var 0)])))
  hasTypeArgs j && rejectsTypeArgs (read j)

-- 断るのは欄の名前によるので、汎用の JSON の読み手は同じ署名を読める（形の誤りで落ちていない）。
#guard typeArgLists.all fun ta =>
  match (fromJson? (intSig |> toJson |>.setObjVal! "typeArgs" ta) : Except String SymbolSig) with
  | .ok _ => true
  | .error _ => false

/-! ## 汎用の JSON の読み書きは変えない -/

-- 空でない型引数の列を持つ署名を入れ子に含む篩の型は、汎用の JSON で書き出して読み直すと同じ JSON になる。
private def withTypeArgs (ta : List SortSlot) : Benitoite.Exchange.Ty :=
  refinedTy (nestedPred (.app (.defined "f") { intSig with typeArgs := ta } [some (.var 0)]))
#guard ([[.fixed .integer], [.tvar 0], [.unobserved], [.fixed .integer, .tvar 0, .fixed .integer]] :
    List (List SortSlot)).all fun ta =>
  hasTypeArgs (toJson (withTypeArgs ta)) &&
  match (fromJson? (toJson (withTypeArgs ta)) : Except String Benitoite.Exchange.Ty) with
  | .ok t => toJson t == toJson (withTypeArgs ta)
  | .error _ => false
-- 空の列の署名は欄を持たない形に書き出す。
#guard !hasTypeArgs (toJson (withTypeArgs []))

/-! ## 結果の位置が観測を持たない組込みの記号の適用は断る

観測を持たない欄の射影（`fieldProj`）と、観測を持たない要素の `listAt` は、当面は交換に出さない
（`rejectUnobservedBuiltinResults`）。述語の上の位置と入れ子の位置のどちらでも、七つの読み手が断る。 -/

private def unobservedApplications : List Benitoite.Release.Refinement.Term := [
  .app (.builtin .listAt) Benitoite.Release.Refinement.listAtUnobservedSig [some (.listValue []), some (.integer 0)],
  .app (.builtin (.fieldProj "root.Holder" "Holder" 0)) Benitoite.Release.Refinement.fieldProjSig [some (.var 0)]]

private def rejectsUnobserved (r : Except String Unit) : Bool :=
  match r with
  | .error e => e == "unsupported exchange application: builtin symbol with unobserved result"
  | .ok _ => false

#guard readers.all fun (_, read, doc) => unobservedApplications.all fun t =>
  rejectsUnobserved (read (doc (flatPred t))) && rejectsUnobserved (read (doc (nestedPred t)))
-- 署名の結果を固定の sort に書き換えた `fieldProj` の適用も、同じ文言で断る。
#guard readers.all fun (_, read, doc) =>
  let t : Benitoite.Release.Refinement.Term := .app (.builtin (.fieldProj "root.Holder" "Holder" 0))
    { Benitoite.Release.Refinement.fieldProjSig with result := .fixed .integer } [some (.var 0)]
  rejectsUnobserved (read (doc (flatPred t))) && rejectsUnobserved (read (doc (nestedPred t)))
-- 結果の位置が固定の sort の `listAt`（上の `applications`）は読む。組込みでない記号の結果の位置は調べない。
#guard readers.all fun (_, read, doc) =>
  (read (doc (flatPred (.app (.defined "f") { intSig with result := .unobserved } [some (.var 0)])))).isOk
-- 同じ文書に欄 `typeArgs` もあれば、`typeArgs` の拒否を先に返す。
#guard readers.all fun (_, read, doc) => unobservedApplications.all fun t =>
  rejectsTypeArgs (read (addTypeArgs (toJson (SymbolRef.defined "outer")) (Json.arr #[]) (doc (nestedPred t))))

/-! ## 誤りの優先順位 -/

private def errorOf (r : Except String Unit) : String :=
  match r with
  | .error e => e
  | .ok _ => ""

-- 旧版の corpus（版 28）に欄があっても、版の誤りを先に返す（欄の無い同じ文書と同じ誤り）。
private def oldCorpus (j : Json) : Json := j.setObjVal! "version" (toJson (28 : Nat))
#guard applications.all fun (f, t) =>
  let j := addTypeArgs (toJson f) (Json.arr #[]) (corpusDoc (flatPred t))
  let e := errorOf (asUnit (V19.readCorpus identity (oldCorpus j)))
  hasTypeArgs j && e != "" && !rejectsTypeArgs (.error e) &&
    e == errorOf (asUnit (V19.readCorpus identity (oldCorpus (corpusDoc (flatPred t)))))

-- 欄 `refs` と欄 `typeArgs` が別々の子にあると、`refs` の拒否を先に返す。`typeArgs` は表層の頭部（`header`）に、
-- `refs` は文書の走査でその後に来る表層の `supers` に置く。
private def definitionPath : List String := ["inputs", "0", "definitions", "0", "scope", "inScope", "surface"]
private def withRefs (j : Json) : Json :=
  ((replaceAt (definitionPath ++ ["supers"]) (Json.arr #[Json.mkObj [("refs", Json.arr #[])]]) j).getD Json.null)
#guard typeArgLists.all fun ta =>
  let jc := withRefs (addTypeArgs (toJson (SymbolRef.defined "f")) ta (corpusDoc fPred))
  let jm := withRefs (addTypeArgs (toJson (SymbolRef.defined "f")) ta (materialDoc fPred))
  hasTypeArgs jc && hasTypeArgs jm &&
    errorOf (asUnit (V19.readCorpus identity jc)) == "unsupported exchange field: refs" &&
    errorOf (validateBody "corpus" jm) == "unsupported exchange field: refs"
-- `refs` を置かなければ、同じ文書は `typeArgs` の拒否になる（上の例の対照）。
#guard typeArgLists.all fun ta =>
  rejectsTypeArgs (asUnit (V19.readCorpus identity (addTypeArgs (toJson (SymbolRef.defined "f")) ta (corpusDoc fPred)))) &&
  rejectsTypeArgs (validateBody "corpus" (addTypeArgs (toJson (SymbolRef.defined "f")) ta (materialDoc fPred)))

/-! ## 独立の網羅性（版 8）

独立の網羅性の文書の型（`ty`）は篩の述語を持たない形なので、記号の署名を入れる正規の位置が無い。通る文書を読めることと、
使われない子を含めて文書の全体で欄を断ることを、別々に確かめる。 -/

private def coverageSample : String := r#"{
  "version": 8, "seedXor": 0, "randomCases": 0, "boundaryCases": 1, "kinds": {},
  "cases": [{
    "name": "integer", "decls": [], "ty": {"kind": "integer", "args": []},
    "arms": [{"guarded": false, "alts": [{"kind": "wild"}]}],
    "pattern": {"kind": "wild"},
    "expected": {"exhaustive": true, "uncovered": null, "unreachable": []},
    "irrefutable": true, "irrefutableWitness": null, "coverageView": [], "package": "author"
  }]
}"#

private def coverageDoc : Json :=
  ((Json.parse coverageSample).toOption.getD Json.null).setObjVal! "version" (toJson Refined.coverageVersion)
private def readCoverage (j : Json) : Except String Unit := asUnit (exchangeJson "coverage" j)
/-- 腕の選択肢（`cases[0].arms[0].alts[0]`）に欄 `k` を足す。 -/
private def withAltField (k : String) (v : Json) (j : Json) : Json :=
  (replaceAt ["cases", "0", "arms", "0", "alts", "0"] (Json.mkObj [("kind", .str "wild"), (k, v)]) j).getD Json.null
private def oldCoverage (j : Json) : Json := j.setObjVal! "version" (toJson (Refined.coverageVersion - 1))

-- 欄の無い通る文書を読む。
#guard !hasTypeArgs coverageDoc && (readCoverage coverageDoc).isOk
-- 使われない子（`kinds` の表と、腕の選択肢）に欄を置くと、文書の全体を断る。
#guard typeArgLists.all fun ta =>
  rejectsTypeArgs (readCoverage (coverageDoc.setObjVal! "kinds" (Json.mkObj [("typeArgs", ta)]))) &&
  rejectsTypeArgs (readCoverage (withAltField "typeArgs" ta coverageDoc))
-- 旧版では、欄があっても版の誤りを先に返す（欄の無い同じ文書と同じ誤り）。
#guard typeArgLists.all fun ta =>
  let j := oldCoverage (withAltField "typeArgs" ta coverageDoc)
  let e := errorOf (readCoverage j)
  hasTypeArgs j && e != "" && !rejectsTypeArgs (.error e) && e == errorOf (readCoverage (oldCoverage coverageDoc))
-- 欄 `refs` を `kinds` に、欄 `typeArgs` を走査で先に来る `cases` の中に置くと、`refs` の拒否を先に返す。
#guard typeArgLists.all fun ta =>
  let j := withAltField "typeArgs" ta (coverageDoc.setObjVal! "kinds" (Json.mkObj [("refs", Json.arr #[])]))
  hasTypeArgs j && errorOf (readCoverage j) == "unsupported exchange field: refs"

end Benitoite.Exchange.TypeArgsExchangeExamples
