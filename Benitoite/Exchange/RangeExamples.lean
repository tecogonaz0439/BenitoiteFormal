import Benitoite.Exchange.Convert

/-!
# 範囲と篩の交換境界の例

固定の範囲と記号付きの範囲を読み書きし、版・必須欄・宣言の深さ・原子の一覧の境界を確かめる
（設計書 07-04「Exchange format versions」）。
-/
namespace Benitoite.Exchange.RangeExamples
open Lean Benitoite.Scope.Domain Benitoite.Scope.Signature
open Benitoite.Release.Refinement

private def dataTree : Range := .path (.tree ["data"])
private def v4cidr : Range := .host (.ip (.cidr ⟨.v4, ⟨0xc0000200, by decide⟩, 24⟩))
private def apiEndpoint : Range := .endpoint ⟨.name (.many ["example", "com"]), ⟨443, 443⟩⟩

#guard [Range.top, dataTree, v4cidr, apiEndpoint].all fun r =>
  match decodeRangeStrict (encodeRange r) with | .ok r' => r' == r | .error _ => false
#guard ([RangeIx.top, .fixed (.absolute dataTree), .rvar 1,
    .fixed (.based .work (.tree ["data"])), .fixed .secrets] : List RangeIx).all fun ix =>
  match decodeRefinedIxStrict (encodeRefinedIx ix) with | .ok ix' => ix' == ix | .error _ => false

#guard !(decodeRangeStrict (Json.mkObj [("path", Json.mkObj [("tree", encodeWord ["data"])]),
  ("extra", Json.null)])).isOk
#guard !(decodeIPAddr (Json.mkObj [("family", .str "v4"), ("bits", encodeNat (2 ^ 32))])).isOk
#guard !(decodePort (encodeNat 65536)).isOk

private def writeAtom : Atom := .name "File.Write" (.fixed (.absolute dataTree))
private def pathIn : Ty := .scoped "Scope.PathIn" .path (.fixed (.absolute dataTree))

#guard match (fromJson? (toJson writeAtom) : Except String Atom) with
  | .ok a => a == writeAtom | .error _ => false
#guard match (fromJson? (toJson pathIn) : Except String Ty) with
  | .ok t => t == pathIn | .error _ => false
#guard !(fromJson? (Json.mkObj [("name", Json.mkObj [("value", .str "File.Write")])]) : Except String Atom).isOk
#guard !(fromJson? (Json.mkObj [("opaque", Json.mkObj [("name", .str "IOError")])]) : Except String Ty).isOk

/-- 例の標準表の識別子。読者には同じ識別子を渡す。 -/
private def identity : StandardStatic.Identity := ⟨1, "example", "".pushn '0' 64⟩

private def document (version : Nat) (extra : List (String × Json) := []) : Json := Json.mkObj ([
  ("version", toJson version), ("standardTable", toJson identity), ("inputs", Json.arr #[])] ++ extra)

private def versionError {α : Type} (r : Except String α) (kind : String) (version current : Nat) : Bool :=
  match r with
  | .error e => e == s!"unsupported {kind} exchange version: {version}; regenerate with version {current}"
  | .ok _ => false

-- corpus は版 29 を受け、旧版は標準表の識別子の有無にかかわらず版の誤りで断る（設計書 07-04「Exchange format versions」）。
#guard (V19.readCorpus identity (document 29)).isOk
#guard [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28].all fun n => versionError (V19.readCorpus identity (document n)) "corpus" n 29
#guard versionError (V19.readCorpus identity (Json.mkObj [("version", toJson (18 : Nat)),
  ("operators", Json.arr #[]), ("inputs", Json.arr #[])])) "corpus" 18 29
-- 版 29 でも、標準表の識別子の欠落・相違、旧版の欄と未知の欄を拒否する（設計書 07-04「Exchange format versions」）。
#guard !(V19.readCorpus identity (Json.mkObj [("version", toJson (22 : Nat)), ("inputs", Json.arr #[])])).isOk
#guard !(V19.readCorpus { identity with revision := 2 } (document 29)).isOk
#guard !(V19.readCorpus identity (document 25 [("operators", Json.arr #[])])).isOk
#guard !(V19.readCorpus identity (document 25 [("extra", Json.null)])).isOk

-- 組込みの表と標準宣言の表は版11だけを受け、旧版8・9・10を版の誤りで断る。
#guard ["builtins", "stdlib"].all fun kind => (V19.readHeader identity kind (document 11)).isOk
#guard ["builtins", "stdlib"].all fun kind =>
  [8, 9, 10].all fun n => versionError (V19.readHeader identity kind (document n)) kind n 11
#guard (V19.readStdlib identity (document 11)).isOk
#guard [8, 9, 10].all fun n => versionError (V19.readStdlib identity (document n)) "stdlib" n 11
-- 旧版の形（標準表の識別子を持たない表9）も同じく版の誤りで断る。
#guard versionError (V19.readStdlib identity (Json.mkObj [("version", toJson (9 : Nat)),
  ("inputs", Json.arr #[])])) "stdlib" 9 11
#guard versionError (V19.readHeader identity "builtins" (Json.mkObj [("version", toJson (9 : Nat)),
  ("inputs", Json.arr #[])])) "builtins" 9 11
#guard !(V19.readStdlib identity (Json.mkObj [("version", toJson (10 : Nat)), ("inputs", Json.arr #[])])).isOk
#guard !(V19.readStdlib { identity with profile := "other" } (document 11)).isOk
-- 網羅性の文書だけを読む入口は、corpus と表の現行版も受け付けない（設計書 07-04「Exchange format versions」）。
#guard ["corpus", "builtins", "stdlib"].all fun kind =>
  !(exchangeJson kind (document (if kind == "corpus" then 21 else 10))).isOk

-- 範囲変数は宣言した深さの中だけに置ける。関数の範囲文脈は本体にも渡す。
#guard (validateRanges 1 (toJson (Atom.name "File.Write" (.rvar 0)))).isOk
#guard !(validateRanges 1 (toJson (Atom.name "File.Write" (.rvar 1)))).isOk
#guard !(validateRanges 0 (toJson (Atom.name "File.Write" (.rvar 0)))).isOk
#guard (validateRanges 0 (Json.mkObj [
  ("header", Json.mkObj [("rangeParams", toJson [Kind.path])]),
  ("body", toJson (Atom.name "File.Write" (.rvar 0)))])).isOk

-- 組込みの表の行の範囲変数は、行の `rkinds` の深さの中だけに置ける（`validateBody "builtins"`）。
private def primWith (rkinds : List Kind) (eff : List Atom) : Json :=
  Json.mkObj [("inputs", Json.arr #[Json.mkObj [
    ("prims", Json.arr #[Json.mkObj [("name", .str "File.writeTextIn"), ("rkinds", toJson rkinds), ("eff", toJson eff)]]),
    ("admitsR", Json.arr #[])]])]
#guard (validateBody "builtins" (primWith [.path] [Atom.name "File.Write" (.rvar 0)])).isOk
#guard !(validateBody "builtins" (primWith [.path] [Atom.name "File.Write" (.rvar 1)])).isOk
#guard !(validateBody "builtins" (primWith [] [Atom.name "File.Write" (.rvar 0)])).isOk

private def missingRanges : Json := Json.mkObj [("prim", Json.mkObj [("name", .str "File.readText"),
  ("tys", Json.arr #[]), ("effs", Json.arr #[])])]
#guard !(decodeVal missingRanges).isOk

private def atoms : Eff := [.name "State" .top, writeAtom, .name "File.Read" .top]

#guard match fromVal atoms (fun _ => 0) (.prim "File.writeTextIn" [] [] [.fixed (.absolute dataTree)]) with
  | .ok v => v == .prim "File.writeTextIn" [] [] [.fixed (.absolute dataTree)] | .error _ => false

private def writeEff : Benitoite.Release.Refinement.Eff :=
  .mk (fun a => decide (a = .name "File.Write" (.fixed (.absolute dataTree)))) []

#guard match fromEff atoms writeEff with
  | .ok e => e == [writeAtom] | .error _ => false
#guard !(fromEff [.name "State" .top] writeEff [.name "File.Write" (.fixed (.absolute dataTree))]).isOk
#guard match fromEff atoms (Eff.namesToRelease [.name "File.Read" .top, .name "State" .top]) with
  | .ok e => (Eff.namesToRelease e).atoms (.nameTop "File.Read") && (Eff.namesToRelease e).atoms (.nameTop "State") && e.length == 2
  | .error _ => false

private def admits : List AdmitsEntry :=
  [⟨"Scope.widenPathIn", .covers 0 1⟩, ⟨"File.writeTextIn", .any⟩]

#guard AdmitsEntry.admitsRDec admits "Scope.widenPathIn" [.path (.tree ["data", "x"]), .absolute dataTree]
#guard !AdmitsEntry.admitsRDec admits "Scope.widenPathIn" [.absolute dataTree, .path (.tree ["data", "x"])]
#guard AdmitsEntry.admitsRDec admits "File.writeTextIn" [.absolute dataTree]
#guard !AdmitsEntry.admitsRDec admits "File.readTextIn" [.absolute dataTree]

#guard [IOShape.untargeted, .topTargeted .path, .single .endpoint 0].all fun s =>
  match (fromJson? (toJson s) : Except String IOShape) with | .ok s' => s' == s | .error _ => false
#guard match (fromJson? (toJson admits) : Except String (List AdmitsEntry)) with
  | .ok xs => xs.map (·.rule) == admits.map (·.rule) | .error _ => false

#guard instAtoms [.name "File.Write" (.rvar 0), .name "State" .top] [.fixed (.absolute dataTree)] == [writeAtom]
#guard instAtoms [.name "File.Write" (.rvar 1)] [.fixed (.absolute dataTree)] == []

-- 核の操作・メソッド・節から、非空の範囲列と束縛数を省略せず書き出す。
#guard match fromVal [] (fun _ => 0) (.op "fetch" [] [.rvar 0, .fixed .secrets]) with
  | .ok (.op "fetch" [] [.rvar 0, .fixed .secrets]) => true
  | _ => false
#guard match fromComp [] (fun _ => 0) (.meth (.var 0) "read" [] [] [.var 1] [.rvar 0]) with
  | .ok (.meth (.var 0) "read" [] [] [.var 1] [.rvar 0]) => true
  | _ => false
#guard match fromClause [] (fun _ => 0) (.mk (.user "fetch") 1 0 (.ret (.var 1)) 1) with
  | .ok (.mk (.user "fetch") 1 0 (.ret (.var 1)) 0 none 1) => true
  | _ => false
#guard match fromClause [] (fun _ => 0) (.fail (.base .unit) (.ret (.var 1))) with
  | .ok (.mk .fail 1 1 (.ret (.var 1)) 0 (some (.base "Unit")) 0) => true
  | _ => false
#guard ((encodeVal (.op "fetch" [] [.rvar 0])).getObjVal? "op" >>= fun j =>
  j.getObjValAs? (List RangeIx) "ranges").toOption == some [.rvar 0]
#guard ((encodeComp (.meth (.var 0) "read" [] [] [] [.rvar 0])).getObjVal? "meth" >>= fun j =>
  j.getObjValAs? (List RangeIx) "ranges").toOption == some [.rvar 0]
#guard ((encodeCoreClause (.mk (.user "fetch") 1 0 (.ret (.var 1)) 0 none 1)).getObjValAs? Nat "nranges").toOption == some 1
#guard (validateBatch2 (encodeCoreClause (.mk .fail 1 1 (.ret (.var 1)) 0 (some (.base "Unit")) 0))).isOk
#guard !(validateBatch2 (encodeCoreClause (.mk .fail 1 1 (.ret (.var 1)) 0 (some (.base "Unit")) 1))).isOk

private def parseCoreVal (text : String) : Except String Val := do
  decodeVal (← Json.parse text)
private def parseCoreComp (text : String) : Except String Comp := do
  decodeComp (← Json.parse text)
private def parseCoreClause (text : String) : Except String CoreClause := do
  decodeCoreClause (← Json.parse text)

-- 生の入力を読み、同じ列・束縛数を含む具体構成子であることを確認する。
#guard match parseCoreVal "{\"op\":{\"name\":\"fetch\",\"tys\":[],\"ranges\":[{\"rvar\":0}]}}" with
  | .ok (.op "fetch" [] [.rvar 0]) => true
  | _ => false
#guard match parseCoreComp "{\"meth\":{\"dict\":{\"var\":{\"index\":0}},\"name\":\"read\",\"tys\":[],\"effs\":[],\"args\":[],\"ranges\":[{\"rvar\":0}]}}" with
  | .ok (.meth (.var 0) "read" [] [] [] [.rvar 0]) => true
  | _ => false
#guard match parseCoreClause "{\"op\":{\"user\":{\"name\":\"fetch\"}},\"arity\":1,\"ntys\":0,\"body\":{\"ret\":{\"value\":{\"var\":{\"index\":1}}}},\"dictCount\":0,\"failureType\":null,\"nranges\":1}" with
  | .ok (.mk (.user "fetch") 1 0 (.ret (.var 1)) 0 none 1) => true
  | _ => false
#guard !(parseCoreVal "{\"op\":{\"name\":\"fetch\",\"tys\":[]}}").isOk
#guard !(parseCoreComp "{\"meth\":{\"dict\":{\"var\":{\"index\":0}},\"name\":\"read\",\"tys\":[],\"effs\":[],\"args\":[]}}").isOk
#guard !(parseCoreClause "{\"op\":{\"user\":{\"name\":\"fetch\"}},\"arity\":1,\"ntys\":0,\"body\":{\"ret\":{\"value\":{\"var\":{\"index\":1}}}},\"dictCount\":0,\"failureType\":null}").isOk

end Benitoite.Exchange.RangeExamples
