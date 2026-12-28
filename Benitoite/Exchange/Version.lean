import Benitoite.Exchange.Refined
import Benitoite.Exchange.Observe
import Benitoite.Exchange.CanonicalNames
import Benitoite.Release.Refinement.StandardStatic

/-! # 交換の版と入力の完全性

文書ごとに現行版を読み、欄の欠落と未知の欄を拒否する。型と範囲の位置は新しい判断へ直接写す。
-/
namespace Benitoite.Exchange
open Lean Benitoite.Release.Refinement

namespace V19

/-- 本体別と定数の宣言元の上限を持つ corpus の版（設計書 07-04「Exchange format versions」）。 -/
def corpusVersion : Nat := Refined.corpusVersion
def tableVersion : Nat := Refined.tableVersion
def coverageVersion : Nat := Refined.coverageVersion
def proofStepsVersion : String := ProofContract.stepsVersion

deriving instance ToJson for StandardStatic.Identity, StandardStatic.KeyKind

/-- 異なる種別の名前は、同じ表記でも別々に解決する。 -/
structure StandardRef where
  kind : StandardStatic.KeyKind
  /-- 入力内の鍵、正規鍵の順。 -/
  keys : String × String
  deriving ToJson

/-- 既存の正規本体の鍵を、入力ごとの関数の束縛番号に対応させる。 -/
structure FunctionRef where
  name : String
  bodyKey : String
  deriving ToJson

/-- メソッドと super の列は、実装が所有する本体の鍵を宣言順で保持する。 -/
structure ImplBodyKeys where
  implementation : String
  cls : String
  methods : List (String × String)
  supers : List (String × String)
  deriving ToJson

structure ImplRef where
  name : String
  bodyKeys : ImplBodyKeys
  deriving ToJson

structure StdlibInput where
  group : String
  name : String
  functions : List FunctionRef
  impls : List ImplRef
  standardRefs : List StandardRef
  deriving ToJson

/-- corpus と二つの表に共通の必須欄。版の値と各文書に固有の欄は文書ごとに検査する。 -/
structure DocumentHeader where
  version : Nat
  standardTable : StandardStatic.Identity
  deriving ToJson

end V19

/-- 禁止された欄を、未使用の子の中まで検査する。 -/
partial def rejectFields (keys : List String) : Json → Except String Unit
  | .arr xs => xs.toList.forM (rejectFields keys)
  | .obj xs => xs.toArray.toList.forM fun (k, v) => do
      if keys.contains k then throw s!"unsupported exchange field: {k}"
      rejectFields keys v
  | _ => pure ()

/-- 結果の位置が観測を持たない（`"result": "unobserved"`）組込みの記号の適用を交換しないことを確かめる。観測を持たない
欄の射影 `fieldProj` と、観測を持たない要素の `listAt` は、篩型の写しの中（Lean の中）だけで使い、当面は交換に出さない。
生の JSON の欄 `app` の値で、記号（`symbol`）が組込み（`builtin`）で署名（`sig`）の結果が `"unobserved"` のものと、
組込みの値が `fieldProj` の対象のもの（署名の結果を書き換えた文書）を、使われない子の中まで探して断る。 -/
partial def rejectUnobservedBuiltinResults : Json → Except String Unit
  | .arr xs => xs.toList.forM rejectUnobservedBuiltinResults
  | .obj xs => xs.toArray.toList.forM fun (k, v) => do
      if k == "app" then
        match v.getObjVal? "symbol", v.getObjVal? "sig" with
        | .ok g, .ok s =>
          let unobserved := match s.getObjVal? "result" with
            | .ok (.str "unobserved") => true
            | _ => false
          let builtin := g.getObjVal? "builtin"
          let proj := match builtin with
            | .ok b => (b.getObjVal? "fieldProj").toBool || (b.getObjVal? "b" >>= (·.getObjVal? "fieldProj")).toBool
            | .error _ => false
          if (builtin.toBool && unobserved) || proj then
            throw "unsupported exchange application: builtin symbol with unobserved result"
        | _, _ => pure ()
      rejectUnobservedBuiltinResults v
  | _ => pure ()

/-- 記号の署名の型引数の列（欄 `typeArgs`）を交換しないことを確かめる。空でない型引数の列を持つ署名は Lean の中（定義の
表と項）だけで使い、外から受ける版付きの交換文書では、空の列 `"typeArgs": []` を書いた署名も断る。欄の無い署名は今までどおり
読む（型引数の列は空になる）。汎用の JSON の読み書き（`RefinedJson.lean`）は欄を読み書きするので、復号の前の生の JSON を
調べる。呼ぶ所は外から受ける五つの読み手（`validateBody`、`V19.readCorpus`、`Builtins.lean` の `V19.readBuiltinRows`、
`Interval/Exchange.lean` の `decodeCorpus`、`ProofAnswerData.lean` の証明書の応答の `decode`）である。交換の版が型引数を
受け取るようにするときは、この検査とその五つを見直す。同じ五つの読み手で、結果の位置が観測を持たない組込みの記号の
適用も断る（`rejectUnobservedBuiltinResults`。欄 `typeArgs` の拒否を先に返す）。 -/
def rejectUnexchangedTypeArgs (j : Json) : Except String Unit := do
  rejectFields ["typeArgs"] j
  rejectUnobservedBuiltinResults j

/-- 必須欄が揃い、指定した欄のほかを持たないことを確かめる。 -/
def exactFields (keys : List String) (j : Json) : Except String Unit := do
  let obj ← j.getObj?
  for k in keys do
    if !obj.contains k then throw s!"missing exchange field: {k}"
  for (k, _) in obj.toArray do
    if !keys.contains k then throw s!"unexpected exchange field: {k}"

namespace V19

private def readIdentity (j : Json) : Except String StandardStatic.Identity := do
  exactFields ["revision", "profile", "digest"] j
  let revision ← j.getObjValAs? Nat "revision"
  let profile ← j.getObjValAs? String "profile"
  let digest ← j.getObjValAs? String "digest"
  if profile.isEmpty then throw "empty standard table profile"
  if digest.length != 64 ||
      !digest.toList.all (fun c => ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')) then
    throw "standard table digest must be 64 lowercase hexadecimal digits"
  return ⟨revision, profile, digest⟩

/-- 標準表を持つ文書の版と識別子を、読者が使う表と照合する。 -/
def readHeader (expected : StandardStatic.Identity) (kind : String) (j : Json) :
    Except String DocumentHeader := do
  let version ← match kind with
    | "corpus" => pure corpusVersion
    | "builtins" | "stdlib" => pure tableVersion
    | _ => throw s!"unknown standard table exchange kind: {kind}"
  -- 旧版は標準表の欄の有無によらず、先に版の誤りとして拒否する（設計書 07-04「Exchange format versions」）。
  Refined.readExpectedVersion kind version j
  let standardTable ← readIdentity (← j.getObjVal? "standardTable")
  unless standardTable == expected do throw s!"{kind} standard table identity mismatch"
  return ⟨version, standardTable⟩

private def readRef (j : Json) : Except String StandardRef := do
  exactFields ["kind", "keys"] j
  let tag ← j.getObjValAs? String "kind"
  let kind ← match tag with
    | "class" => pure .class
    | "method" => pure .method
    | "data" => pure .data
    | "constructor" => pure .constructor
    | "opaque" => pure .opaque
    | "constant" => pure .constant
    | "alias" => pure .alias
    | "accessor" => pure .accessor
    | "tester" => pure .tester
    | "primitive" => pure .primitive
    | "operation" => pure .operation
    | "effect" => pure .effect
    | _ => throw s!"unknown standard reference kind: {tag}"
  return ⟨kind, ← j.getObjValAs? (String × String) "keys"⟩

private def readFunctionRef (j : Json) : Except String FunctionRef := do
  exactFields ["name", "bodyKey"] j
  return ⟨← j.getObjValAs? String "name", ← j.getObjValAs? String "bodyKey"⟩

private def readImplRef (j : Json) : Except String ImplRef := do
  exactFields ["name", "bodyKeys"] j
  let keys ← j.getObjVal? "bodyKeys"
  exactFields ["implementation", "cls", "methods", "supers"] keys
  return ⟨← j.getObjValAs? String "name", ⟨
    ← keys.getObjValAs? String "implementation", ← keys.getObjValAs? String "cls",
    ← keys.getObjValAs? (List (String × String)) "methods",
    ← keys.getObjValAs? (List (String × String)) "supers"⟩⟩

/-- stdlib 表では、入力内の鍵から標準宣言・本体への参照だけを読む。 -/
def readStdlib (expected : StandardStatic.Identity) (j : Json) : Except String (List StdlibInput) := do
  let _ ← readHeader expected "stdlib" j
  exactFields ["version", "standardTable", "inputs"] j
  let rows ← (j.getObjValAs? (List Json) "inputs").bind (·.mapM fun row => do
    exactFields ["group", "name", "functions", "impls", "standardRefs"] row
    return ({
      group := ← row.getObjValAs? String "group"
      name := ← row.getObjValAs? String "name"
      functions := ← (← row.getObjValAs? (List Json) "functions").mapM readFunctionRef
      impls := ← (← row.getObjValAs? (List Json) "impls").mapM readImplRef
      standardRefs := ← (← row.getObjValAs? (List Json) "standardRefs").mapM readRef } : StdlibInput))
  let inputs := rows.map fun row => (row.group, row.name)
  if inputs.eraseDups.length != inputs.length then throw "duplicate stdlib input identity"
  return rows

/-- stdlib の参照列を、表層と核とで共有する対応にする。 -/
def StdlibInput.canonicalNames (row : StdlibInput) (table : StandardStatic.Catalog) :
    Except String CanonicalNames.V19.Names :=
  CanonicalNames.V19.makeNames table
    (row.standardRefs.map fun r => (r.kind, r.keys))
    (row.functions.map fun f => (f.name, f.bodyKey))
    (row.impls.map fun i => (i.name, i.bodyKeys.implementation, i.bodyKeys.cls,
      i.bodyKeys.methods, i.bodyKeys.supers))

end V19

/-- 行の一覧は宣言した個数と完全に対応し、真偽値以外を参照として解釈しない。 -/
partial def validateBatch2 : Json → Except String Unit
  | .arr xs => xs.toList.forM validateBatch2
  | j@(.obj xs) => do
      if let .ok ne := j.getObjValAs? Nat "neffs" then
        let rows ← (j.getObjValAs? (List EffParam) "effParams").mapError (fun e => s!"effParams/noFail: {e}")
        if rows.length != ne then throw "NoFail row count mismatch"
      if (j.getObjVal? "op").isOk && (j.getObjVal? "arity").isOk then
        let count ← (j.getObjValAs? Nat "dictCount").mapError (fun e => s!"dictCount: {e}")
        if !(← j.getObj?).contains "failureType" then throw "missing failureType"
        let failure ← (j.getObjVal? "failureType").mapError (fun e => s!"failureType: {e}")
        if failure == Json.null then
          if (← j.getObjVal? "op") == toJson "fail" then throw "Fail clause requires failureType"
        else
          let _ ← decodeTy failure
          if (← j.getObjVal? "op") != toJson "fail" || count != 0 ||
              (← j.getObjValAs? Nat "arity") != 1 || (← j.getObjValAs? Nat "ntys") != 1 ||
              (← j.getObjValAs? Nat "nranges") != 0 then
            throw "invalid Fail clause signature"
      if (j.getObjVal? "kind").toOption == some (toJson "fail") then
        let _ ← decodeAtom j
      if let .ok os := (j.getObjVal? "ops").bind Json.getArr? then
        for o in os do
          if (o.getObjVal? "header").isOk then
            let _ ← o.getObjValAs? (List (String × Nat)) "dictParams"
            if (← o.getObjValAs? String "effectKind") != "ordinary" then
              throw "user operation must be ordinary"
      if let .ok os := (j.getObjVal? "primOps").bind Json.getArr? then
        for o in os do
          if (← o.getObjValAs? String "effectKind") != "ordinary" then
            throw "primitive operation must be ordinary"
      xs.toArray.toList.forM (fun (_,v) => validateBatch2 v)
  | _ => pure ()


/-- 書き出しの統計は既知の三分類と二つの自然数だけを持つ。 -/
def validateAnnotations (j : Json) : Except String Unit := do
  let obj ← j.getObj?
  for (kind, value) in obj.toArray do
    if !["resultMatch", "resultReturn", "tailMatch"].contains kind then
      throw s!"unknown annotation class: {kind}"
    let pair : List Nat ← fromJson? value
    if pair.length != 2 then throw "annotation count must have two elements"

/-- Rust が型付きの入力を作る前に拒否した入力（`excluded` が空でない行）の `rustDiagnostic` を検査し、
取り除いた行を返す。欄は先頭のエラーの符号 `code`（文字列か null）と一次位置 `location`（null か
`{source,start,end,path,index}`。Rust の位置なので `path`・`index` は null）だけを持つ。比較の台本が
除外の期待と照合する欄であり、Lean の判定には使わない（設計書 07-04「Exchange format versions」）。
`excluded` が空の行の同じ欄は拒否する。 -/
def stripRustDiagnostic (j : Json) : Except String Json := do
  let obj ← j.getObj?
  let some d := obj.get? "rustDiagnostic" | return j
  let excluded ← j.getObjValAs? (List String) "excluded"
  if excluded.isEmpty then throw "rustDiagnostic on a checked input"
  exactFields ["code", "location"] d
  match ← d.getObjVal? "code" with
  | .null | .str _ => pure ()
  | _ => throw "rustDiagnostic code must be a string or null"
  match ← d.getObjVal? "location" with
  | .null => pure ()
  | location => do
    exactFields ["source", "start", "end", "path", "index"] location
    let _ ← location.getObjValAs? String "source"
    let start ← location.getObjValAs? Nat "start"
    let stop ← location.getObjValAs? Nat "end"
    if stop < start then throw "rustDiagnostic location ends before it starts"
    unless (← location.getObjVal? "path") == .null && (← location.getObjVal? "index") == .null do
      throw "rustDiagnostic location must not carry a Lean key"
  return Json.mkObj (obj.toArray.toList.filter (·.1 != "rustDiagnostic"))

private def mapInputSurfaces (row : Json) (f : Json → Except String Json) : Except String Json := do
  let definitions ← row.getObjValAs? (List Json) "definitions"
  let definitions ← definitions.mapM fun d => do
    let scope ← d.getObjVal? "scope"
    let scopeFields ← scope.getObj?
    let some body := scopeFields.get? "inScope" | return d
    let surface ← f (← body.getObjVal? "surface")
    return d.setObjVal! "scope" (scope.setObjVal! "inScope" (body.setObjVal! "surface" surface))
  return row.setObjVal! "definitions" (toJson definitions)

private def readEffectiveSteps (row : Json) : Except String (Option Nat) := do
  let obj ← row.getObj?
  unless obj.contains "effectiveProofSteps" do throw "missing exchange field: effectiveProofSteps"
  let raw ← row.getObjVal? "effectiveProofSteps"
  if raw == Json.null then return none
  let n ← raw.getNat?.mapError (fun _ => "effectiveProofSteps must be a positive u64 or null")
  unless 0 < n && n ≤ 18446744073709551615 do
    throw "effectiveProofSteps must be a positive u64 or null"
  return some n

/-- 版付き文書では欠落と明示の null を区別し、選択済みの値を属性と照合する
（設計書 07-04「Exchange format versions」）。 -/
private def checkCorpusSurface (surface : Json) : Except String Json := do
  let effective ← readEffectiveSteps surface
  let header ← surface.getObjVal? "header"
  let explicitSteps ← header.getObjValAs? (Option Nat) "proofSteps"
  if explicitSteps.isSome then
    let impl ← surface.getObjValAs? (Option String) "implementation"
    let method ← surface.getObjValAs? (Option String) "method"
    unless impl.isSome == method.isSome do
      throw "proofSteps requires both implementation and method keys for an implementation member"
    unless explicitSteps == effective do throw "header.proofSteps differs from effectiveProofSteps"
  return surface

/-- 版を持たない採取資料には新しい欄を要求しない。固定本体の上限を採取資料で指定せず、内部で
組み立てた同じ材料の null とだけ同一視する（設計書 07-04「Exchange format versions」）。 -/
private def materialSurface (surface : Json) : Except String Json := do
  match (← surface.getObj?).get? "effectiveProofSteps" with
  | none => return surface.setObjVal! "effectiveProofSteps" Json.null
  | some .null => return surface
  | some _ => throw "unexpected effectiveProofSteps in unversioned corpus material"

private def mapInputConstants (row : Json) (versioned : Bool) : Except String Json := do
  let constants ← row.getObjValAs? (List Json) "constants"
  let constants ← constants.mapM fun c => do
    let c ← if versioned then pure c else materialSurface c
    exactFields ["package", "name", "ty", "body", "effectiveProofSteps"] c
    let _ ← readEffectiveSteps c
    return c
  return row.setObjVal! "constants" (toJson constants)

private partial def validateSyntaxFieldsWith (corpusDocument : Bool) : Json → Except String Unit
  | .arr xs => xs.toList.forM (validateSyntaxFieldsWith corpusDocument)
  | j@(.obj xs) => do
      if let .ok annotations := j.getObjVal? "annotations" then validateAnnotations annotations
      if xs.contains "effParams" && xs.contains "tparams" && !xs.contains "rkinds" then
        exactFields ["tparams", "tparamKinds", "neffs", "effParams", "names", "params", "ret", "eff", "rangeParams", "proofSteps"] j
        let h : Header ← fromJson? j
        if h.tparams.length != h.tparamKinds.length then throw "type parameter kind count mismatch"
        if toJson h != j then throw "unexpected header fields"
      if xs.contains "definitions" && xs.contains "constants" then
        -- Rust の拒否の診断は除外の行だけが持つ。取り除いた行で残りの欄を厳密に照合する。
        let row ← stripRustDiagnostic j
        exactFields ["dataTypes", "group", "name", "excluded", "definitions", "constants", "candidates", "ops", "effects", "primOps", "classes", "impls", "scopeAcceptance", "aliases", "records", "testers", "externals", "logicCertificates", "patternConstants", "issuerEffects", "handlerObservations"] row
        let row ← mapInputSurfaces row (if corpusDocument then checkCorpusSurface else materialSurface)
        let row ← mapInputConstants row corpusDocument
        let i : Input ← fromJson? row
        LogicCertificateEntry.validate i.logicCertificates
        if toJson i != row then throw "unexpected input syntax fields"
      if xs.contains "argumentKind" && xs.contains "methods" && xs.contains "supers" then
        exactFields ["name", "argumentKind", "supers", "methods"] j
      xs.toArray.toList.forM (fun (_, v) => validateSyntaxFieldsWith corpusDocument v)
  | _ => pure ()

/-- 版を持たない材料の型・効果・表層・期待コアを、書き戻した形との一致で検査する
（設計書 07-04「Exchange format versions」）。 -/
def validateSyntaxFields (j : Json) : Except String Unit := validateSyntaxFieldsWith false j

/-- 値とパターンの定数だけを i64 に制限する。論理の項と線形式の係数は数学的な整数である。 -/
private def validateIntegerConstant (j : Json) : Except String Unit := do
  if let .ok value := j.getObjVal? "integer" then
    let n ← value.getObjValAs? Int "value"
    if !(Benitoite.Release.min64 ≤ n && n ≤ Benitoite.Release.max64) then throw "integer outside i64"

partial def validateIntegerConstants : Json → Except String Unit
  | .arr xs => xs.toList.forM validateIntegerConstants
  | j@(.obj xs) => do
      if xs.toArray.size == 1 then
        for tag in ["literal", "const"] do
          if let .ok body := j.getObjVal? tag then validateIntegerConstant (← body.getObjVal? "value")
        if let .ok body := j.getObjVal? "range" then
          validateIntegerConstant (← body.getObjVal? "lo")
          validateIntegerConstant (← body.getObjVal? "hi")
      xs.toArray.toList.forM (fun (_, v) => validateIntegerConstants v)
  | _ => pure ()

/-- 範囲の位置・宣言・実引数と、表のデータの欄。 -/
def rangeFields : List String :=
  ["ix", "ranges", "rkinds", "rangeParams", "rparams", "shape", "effKinds", "valKinds", "admitsR", "valContents", "scopeAcceptance", "declaredRange"]

/-- 記号付きの範囲も、実行時の環境を読む前に構文の整形式と正規形を検査する。 -/
def checkRefinedRangeInput (range : RangeExpr) : Except String Unit :=
  if range.WF ∧ range.Canonical then .ok () else .error "range is not well-formed and canonical"

def checkRefinedIxInput (depth : Nat) : RangeIx → Except String Unit
  | .fixed range => checkRefinedRangeInput range
  | .rvar i => if i < depth then .ok () else .error "range variable outside declaration"

theorem checkRefinedRangeInput_sound {range : RangeExpr}
    (h : checkRefinedRangeInput range = .ok ()) : range.WF ∧ range.Canonical := by
  unfold checkRefinedRangeInput at h
  split at h
  · assumption
  · cases h

/-- 成功した位置は宣言の深さに収まり、固定の範囲は同じ構文の検査を通っている。 -/
theorem checkRefinedIxInput_sound {depth ix} (h : checkRefinedIxInput depth ix = .ok ()) :
    ix.WF depth ∧ ∀ range, ix = .fixed range → range.WF ∧ range.Canonical := by
  cases ix with
  | fixed range =>
      refine ⟨checkRefinedRangeInput_sound h, ?_⟩
      intro r hr
      cases hr
      exact checkRefinedRangeInput_sound h
  | rvar i =>
      simp only [checkRefinedIxInput] at h
      split at h
      · exact ⟨‹i < depth›, fun _ h => by cases h⟩
      · cases h

/- 期待コアのラムダを、書き出しと同じ前順で辿る。節の範囲束縛はその本体だけで増やす。 -/
mutual
  partial def lambdaDepthsVal (depth : Nat) : Val → List Nat
    | .lam _ _ body | .dependentLam _ body => depth :: lambdaDepthsComp depth body
    | .con _ _ args | .list args | .dict _ _ args _ => args.flatMap (lambdaDepthsVal depth)
    | .super d _ => lambdaDepthsVal depth d
    | _ => []
  partial def lambdaDepthsComp (depth : Nat) : Comp → List Nat
    | .builderLet _ body | .lazyC body => lambdaDepthsComp depth body
    | .builderOp _ _ _ args | .externalCall _ _ args => args.flatMap (lambdaDepthsVal depth)
    | .ret value | .escape value | .resume _ value => lambdaDepthsVal depth value
    | .letIn bound body => lambdaDepthsComp depth bound ++ lambdaDepthsComp depth body
    | .app callee args => lambdaDepthsVal depth callee ++ args.flatMap (lambdaDepthsVal depth)
    | .meth dict _ _ _ args _ => lambdaDepthsVal depth dict ++ args.flatMap (lambdaDepthsVal depth)
    | .ite cond yes no => lambdaDepthsVal depth cond ++ lambdaDepthsComp depth yes ++ lambdaDepthsComp depth no
    | .matchC value arms => lambdaDepthsVal depth value ++ arms.flatMap (lambdaDepthsArm depth)
    | .use resource body => lambdaDepthsVal depth resource ++ lambdaDepthsComp depth body
    | .handle body clauses => lambdaDepthsComp depth body ++ clauses.flatMap (lambdaDepthsClause depth)
    | _ => []
  partial def lambdaDepthsArm (depth : Nat) : CoreArm → List Nat
    | .mk _ guard body => (guard.toList.flatMap (lambdaDepthsComp depth)) ++ lambdaDepthsComp depth body
  partial def lambdaDepthsClause (depth : Nat) : CoreClause → List Nat
    | .mk _ _ _ body _ _ nranges => lambdaDepthsComp (depth + nranges) body
end

/-- 宣言した範囲の文脈を本体へ渡し、全ての範囲の位置と実引数を同じ深さで検査する。実装の行の範囲の
文脈は、その行の `rparams`（範囲で量化した実装の範囲パラメータ）の個数である。 -/
partial def validateRanges (bound : Nat) : Json → Except String Unit
  | .arr xs => xs.toList.forM (validateRanges bound)
  | j@(.obj xs) => do
      let own := ((j.getObjVal? "rangeParams").bind Json.getArr?).toOption.map (·.size)
      let own := own.or (((j.getObjVal? "rkinds").bind Json.getArr?).toOption.map (·.size))
      let own := own.or (((j.getObjVal? "rparams").bind Json.getArr?).toOption.map (·.size))
      let own := own.or (((j.getObjVal? "header").bind (fun h => h.getObjVal? "rangeParams") >>= Json.getArr?).toOption.map (·.size))
      let depth := own.getD bound
      let clauseRanges ← if (j.getObjVal? "op").isOk && (j.getObjVal? "arity").isOk &&
          (j.getObjVal? "ntys").isOk then j.getObjValAs? Nat "nranges" else pure 0
      let coreDefinition := xs.contains "lambdaEffects" && xs.contains "header" && xs.contains "body"
      if coreDefinition then
        let core : CoreDef ← fromJson? j
        let depths := lambdaDepthsComp depth core.body
        if depths.length != core.lambdaEffects.length then throw "lambda effect count mismatch"
        for (effect, localDepth) in core.lambdaEffects.zip depths do
          validateRanges localDepth (toJson effect)
      if let .ok member := j.getObjVal? "member" then
        checkRefinedRangeInput (← member.getObjValAs? RangeExpr "range")
      xs.toArray.toList.forM fun (k, v) => do
        if k == "ix" then checkRefinedIxInput depth (← decodeRefinedIxStrict v)
        if k == "declaredRange" then checkRefinedIxInput depth (← decodeRefinedIxStrict v)
        if k == "ranges" then
          let rs : List RangeIx ← fromJson? v
          rs.forM (checkRefinedIxInput depth)
        if k == "handlerObservations" then
          let rows : List HandlerObservation ← fromJson? v
          for row in rows do
            match row.effect with
            | .name _ (.fixed range) => checkRefinedRangeInput range
            | .name _ (.rvar _) => pure ()
            | _ => throw "handler observation requires a named effect"
        else if !(coreDefinition && k == "lambdaEffects") then
          validateRanges (if k == "body" then depth + clauseRanges else depth) v
  | _ => pure ()

/-- Top 以外の固定の範囲と範囲変数の出現数。 -/
partial def countNonTopRanges : Json → Nat
  | .arr xs => xs.foldl (fun n v => n + countNonTopRanges v) 0
  | .obj xs => xs.toArray.foldl (fun n (k, v) =>
      let own := if k == "ix" || k == "declaredRange" then
          (match decodeRefinedIxStrict v with | .ok (.fixed .top) => 0 | .ok _ => 1 | _ => 0)
        else if k == "ranges" then (match (fromJson? v : Except String (List RangeIx)) with
          | .ok rs => (rs.filter (fun r => r != .fixed .top)).length | _ => 0)
        else 0
      n + own + countNonTopRanges v) 0
  | _ => 0

def validateBuiltinRanges (input : Json) : Except String Unit := do
  let prims ← (← input.getObjVal? "prims").getArr?
  let mut counts : List (String × Nat) := []
  for p in prims do
    let n := (← (← p.getObjVal? "rkinds").getArr?).size
    validateRanges n p
    counts := counts ++ [(← p.getObjValAs? String "name", n)]
  for e in ← (← input.getObjVal? "admitsR").getArr? do
    let name ← e.getObjValAs? String "name"
    let some (_, n) := counts.find? (·.1 == name) | throw s!"admitsR entry without a primitive: {name}"
    checkAdmitsRuleInput n (← e.getObjValAs? AdmitsRule "rule")
  match input with
  | .obj xs => xs.toArray.toList.forM fun (k, v) => if k == "prims" then pure () else validateRanges 0 v
  | _ => pure ()

def validateScopeAcceptance (input : Json) : Except String Unit := do
  let raw ← input.getObjVal? "scopeAcceptance"
  if raw == Json.null then throw "missing scopeAcceptance"
  let s : ScopeAcceptanceEntry ← fromJson? raw
  s.patterns.forM fun p => checkRangeInput p.range
  s.hosts.forM fun h => checkRangeInput (.host h.pattern)

private def validateCoverageProgramRanges (input : Json) : Except String Unit := do
  exactFields ["group", "name", "matches", "bindings"] input
  for (member, fields) in [
      ("matches", ["scrutineeTy", "arms"]), ("bindings", ["kind", "ty", "pattern"])] do
    for row in ← input.getObjValAs? (List Json) member do
      exactFields (["package", "coverageView", "node", "rangeParams"] ++ fields) row
      let kinds ← row.getObjValAs? (List Benitoite.Scope.Domain.Kind) "rangeParams"
      for field in fields do
        let value ← row.getObjVal? field
        rejectFields ["rangeParams", "rkinds", "header"] value
        validateRanges kinds.length value

def validateRangeInput (kind : String) (j : Json) : Except String Unit := do
  let inputs := ((j.getObjVal? "inputs").bind Json.getArr?).toOption.getD #[]
  if kind == "builtins" then
    for i in inputs do validateBuiltinRanges i
  else if kind == "coverage-program" then
    for i in ← j.getObjValAs? (List Json) "inputs" do validateCoverageProgramRanges i
  else
    validateRanges 0 j
    if kind == "corpus" then
      for i in inputs do validateScopeAcceptance i

/-- 交換の本文の欄・範囲・整数の検査。版と文書の上位の欄は呼び出し側が検査する。 -/
def validateBody (kind : String) (j : Json) : Except String Unit := do
  rejectFields ["refs", "newRef", "getRef", "setRef"] j
  rejectUnexchangedTypeArgs j
  validateBatch2 j
  validateSyntaxFields j
  validateIntegerConstants j
  validateRangeInput kind j

/-- 網羅性の文書（独立の網羅性は版8、プログラムの網羅性は版9）を読む。
corpus と表は標準表を持つ新版の読者（`V19.readCorpus`、`readBuiltins`、
`V19.readStdlib`）だけが読み、この入口では受けない。 -/
def exchangeJson (kind : String) (j : Json) : Except String Json := do
  let fields ← match kind with
    | "coverage-program" => pure ["version", "inputs"]
    | "coverage" => pure ["version", "seedXor", "randomCases", "boundaryCases", "kinds", "cases"]
    | _ => throw s!"unknown exchange kind: {kind}"
  Refined.readVersion kind j
  let optional := if kind == "coverage" then ["budget"] else []
  let obj ← j.getObj?
  for k in fields do
    if !obj.contains k then throw s!"missing exchange field: {k}"
  for (k, _) in obj.toArray do
    if !(fields ++ optional).contains k then throw s!"unexpected exchange field: {k}"
  validateBody kind j
  return j

def validateDataTypes (ds : List DataTypeInfo) : Except String Unit := do
  if (ds.map (·.name)).eraseDups.length != ds.length then throw "duplicate data type metadata"
  if ds.any (fun d => d.name.isEmpty || d.typeName.isEmpty || d.package.isEmpty) then
    throw "empty data type name or package"
  -- 解決された標準の型の識別で判定し、表示名は使わない。
  if ds.any (fun d => d.builtin != .ordinary && d.extensible) then
    throw "Result/Option must be closed"

  -- 表示名ではなく builtin の印に対し、一意性と標準の所属を検査する。
  for builtin in [BuiltinData.result, BuiltinData.option] do
    let entries := ds.filter (·.builtin == builtin)
    if entries.length > 1 then throw "duplicate builtin data type"
    if entries.any (·.package != "stdlib") then throw "builtin data type must belong to stdlib"

/-- 構成子名と型パラメータの位置を照合する。型・構成子の識別名は推測しない。 -/
def validateBuiltinShape (builtin : BuiltinData) (ntys : Nat) (record : Bool)
    (ctors : List (String × List (Option Nat))) : Except String Unit := do
  if builtin == .ordinary then return
  let expected := if builtin == .result then [("Ok", [some 0]), ("Error", [some 1])]
    else [("Some", [some 0]), ("None", [])]
  let params := if builtin == .result then 2 else 1
  if record || ntys != params || ctors.length != 2 ||
      expected.any (fun c => !ctors.contains c) then throw "invalid builtin constructor shape"

partial def validateConstantBody : Json → Except String Unit
  | .arr xs => xs.toList.forM validateConstantBody
  | .obj xs => xs.toArray.toList.forM fun (k,v) => do
      if ["matchE", "bind", "lastBind", "bindPat", "lastPat", "builderBind", "builderOp"].contains k then
        throw "source match/binding in constant"
      validateConstantBody v
  | _ => pure ()

/-- 解決済みの所属から Lean でも view を計算し、受け取った一覧を完全に照合する。 -/
def coverageView (ds : List DataTypeInfo) (package : String) (names : List String) :
    Except String Benitoite.Release.CoverageView := do
  validateDataTypes ds
  if package.isEmpty then throw "empty body package"
  if names.eraseDups.length != names.length then throw "duplicate coverage view type"
  for n in names do
    let some d := ds.find? (·.name == n) | throw s!"unknown coverage view type: {n}"
    if !d.extensible then throw s!"coverage view type is not extensible: {n}"
  let expected := ds.filter fun d => d.extensible && d.package != package
  if names.length != expected.length || expected.any (fun d => !names.contains d.name) then
    throw "coverage view/package mismatch"
  return fun d => names.contains d

def Input.validateViews (i : Input) : Except String Unit := do
  validateDataTypes i.dataTypes
  for c in i.constants do
    if c.package.isEmpty then throw "empty constant package"
  for d in i.definitions do
    if let .inScope s _ := d.scope then
      let _ ← coverageView i.dataTypes s.package s.coverageView

/-- 型引数の内側や定数の本体を含め、交換された data 型の識別名を漏らさない。 -/
partial def referencedData : Json → List String
  | .arr xs => xs.toList.flatMap referencedData
  | j@(.obj xs) =>
      let own := ((j.getObjVal? "data").bind (fun d => d.getObjValAs? String "name")).toOption.toList
      own ++ xs.toArray.toList.flatMap (fun (_,v) => referencedData v)
  | _ => []

/-- 交換文書の外で組み立てた入力の列（標準本体の採取資料と例）を、corpus の本文と同じ欄・範囲・整数・view の検査に
通して読む。版と標準表の識別子を持たないので、外部から受け取る文書には使わない（外部の文書は `V19.readCorpus` が
版と標準表を照合して読む）。Result の構成子の名前は篩付きの表層の名前へ写す（`CanonicalNames.resultJson`）。 -/
def readCorpusMaterial (operators inputs : Json) : Except String (List OperatorEntry × List Input) := do
  let inputs := match inputs.getArr? with
    | .ok rows => Json.arr (rows.map fun row =>
        match row.getObj? with
        | .ok obj =>
          if obj.contains "patternConstants" then row
          else row.setObjVal! "patternConstants" (Json.arr #[])
        | .error _ => row)
    | .error _ => inputs
  let j := Json.mkObj [("operators", operators), ("inputs", inputs)]
  validateBody "corpus" j
  let j := CanonicalNames.resultJson j
  let operators ← j.getObjValAs? (List OperatorEntry) "operators"
  let inputs : List Input ← (← j.getObjValAs? (List Json) "inputs").mapM fun row => do
    fromJson? (← mapInputConstants row false)
  inputs.forM Input.validateViews
  for i in inputs do
    for constant in i.constants do
      validateConstantBody (toJson constant.body)
    for n in referencedData (toJson i) do
      if !i.dataTypes.any (·.name == n) then throw s!"missing data type metadata: {n}"
  return (operators, inputs)

namespace V19

structure CorpusDocument where
  header : DocumentHeader
  annotations : Option Json
  inputs : List Input

/-- corpus 29 を読み、本体別と定数の宣言元の上限を保持する。標準 data の参照は後の正規化でカタログと照合する
（設計書 07-04「Exchange format versions」）。 -/
def readCorpus (expected : StandardStatic.Identity) (j : Json) : Except String CorpusDocument := do
  let header ← readHeader expected "corpus" j
  let fields := ["version", "standardTable", "inputs"]
  let annotations := (← j.getObj?).get? "annotations"
  exactFields (fields ++ annotations.toList.map (fun _ => "annotations")) j
  rejectFields ["refs", "newRef", "getRef", "setRef"] j
  rejectUnexchangedTypeArgs j
  validateBatch2 j
  validateSyntaxFieldsWith true j
  validateIntegerConstants j
  validateRanges 0 j
  let inputs ← j.getObjValAs? (List Input) "inputs"
  let keys := inputs.map fun i => (i.group, i.name)
  if keys.eraseDups.length != keys.length then throw "duplicate corpus input identity"
  for i in inputs do
    if i.excluded.isEmpty then
      validateScopeAcceptance (toJson i)
    validateDataTypes i.dataTypes
    for constant in i.constants do
      validateConstantBody (toJson constant.body)
  return ⟨header, annotations, inputs⟩

end V19
end Benitoite.Exchange
