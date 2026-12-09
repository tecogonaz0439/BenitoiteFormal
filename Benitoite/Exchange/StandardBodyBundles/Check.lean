import Benitoite.Exchange.CheckInput
import Benitoite.Exchange.StandardBodyBundles.CatalogKeys
import Benitoite.Exchange.StandardBodyBundles.Inventory
import Std.Data.HashSet

/-! # 標準本体の束を実入口で検査する

Rust が型検査・脱糖した標準本体の採取資料（`standard-bodies-input.json`、組込みの表、演算子の列）から、
束の行とその依存の閉包を一つの入力に選び、正規名の実入口 `CheckInput.checkCanonical` で検査する。
確かめるのは次の四つである。

- 実現: 束の各行が正規名の準備の被検査の材料（定義・取得関数・実装のメソッドと親辞書）に入る。親辞書は同じ入力の
  実装を指す。取得関数の構成子と位置は、準備と同じ写し（`CheckInput.canonicalInput`）を施した入力の組と比べる。
  信頼する実装と対象外は空であり、信頼する関数は旧核の本体を持つ依存（`coreLinks`）の鍵だけである。
- 受理: 証明書を待つ行（`Bundle.deferred`）を除いた閉包を実入口が受理し、残る束の行が受理した材料に入る。
  証明書を待つ行は、項目ごとの判定で証明書の不足を含む型の検査の失敗（理由の文言がちょうど
  `type or certificate check failed`）として拒否されることを確かめる。
- 照合: 旧核の本体を持つ束の行について、本体を除いた同じ入力に採取した署名を核の鍵の宣言として渡すと、
  核の本体の署名と一致する（`CompletionAgreement.checkFunction`）。証明書を待つ旧核の行も照合する。その行の
  本体の受理は、証明書の照会と応答を実入口に接続した後に確かめる。
- 負例（`negative`・`swappedCore`）: 親辞書を除く、依存の本体を除く、核の鍵を取り違えると、同じ入口が拒否する。

束の外の依存は、旧核の本体を持つなら核の鍵の宣言として渡し、持たないなら本体を同じ入力に置いて検査する。
束の行と期待の件数は束ごとのファイル（`Bundle1.lean` など）に置き、検査の出力からは作らない。
（設計書 07-04「Properties proved」）
-/
namespace Benitoite.Exchange.StandardBodyBundles
open Lean Benitoite.Exchange Benitoite.Exchange.CheckInput
open Benitoite.Release.Refinement.Surface.CheckTables (Materials lookup)

/-- Rust の採取資料。入力は一件、組込みの表はその入力の行である。 -/
structure Material where
  input : Json
  builtins : Json
  operators : Json

/-- 種別ごとの件数。 -/
structure Counts where
  functions : Nat
  accessors : Nat
  methods : Nat
  implementations : Nat
  parents : Nat
  deriving BEq

/-- 検査の結果。`realized` は準備の材料に入った束の行、`accepted` は実入口の受理した材料に入った束の行の件数である。
`dependencies` は本体を置いた束の外の行、`coreDependencies` は核の鍵で渡した束の外の行、`rejected` は項目ごとの判定で
拒否された行と理由である。 -/
structure Summary where
  realized : Counts
  accepted : Counts
  selected : Nat
  dependencies : List String
  coreDependencies : List String
  rejected : List (String × String)
  core : Nat

/-- 採取資料の定義名 `表示名 (鍵)` を表示名と鍵に分ける。 -/
def splitName (name : String) : Except String (String × String) := do
  match (name.splitOn " (").reverse with
  | last :: rest@(_ :: _) =>
    unless last.endsWith ")" do throw s!"standard body row without key: {name}"
    let key := toString (last.dropEnd 1)
    unless key.startsWith "fn:" || key.startsWith "impl:" do
      throw s!"standard body row without key: {name}"
    return (" (".intercalate rest.reverse, key)
  | _ => throw s!"standard body row without key: {name}"

/-- 本体の行が属する実装の鍵。実装に属さない行と取得関数は `none`。 -/
private def owner (row : Json) : Option String :=
  (((row.getObjValD "scope").getObjValD "inScope").getObjValD "surface"
    |>.getObjValAs? String "implementation").toOption

/-- 採取資料の行を鍵で引く表と、実装ごとの全行（メソッドと親辞書の行）の表。 -/
structure Index where
  rows : List (String × Json)
  groups : List (String × List String)

def index (definitions : List Json) : Except String Index := do
  let mut rows : List (String × Json) := []
  for d in definitions do
    let (_, key) ← splitName (← d.getObjValAs? String "name")
    if (lookup rows key).isSome then throw s!"duplicate standard body key: {key}"
    rows := rows ++ [(key, d)]
  let owners := (rows.filterMap fun (key, d) => (owner d).map (·, key))
  let groups := (owners.map Prod.fst).eraseDups.map fun i =>
    (i, (owners.filter (·.1 == i)).map Prod.snd)
  return ⟨rows, groups⟩

def Material.index (m : Material) : Except String Index := do
  StandardBodyBundles.index (← m.input.getObjValAs? (Array Json) "definitions").toList

/-- 閉包。`bodies` は本体を置く行、`core` は核の鍵の宣言として渡す束の外の行である。 -/
structure Selection where
  bodies : List String
  core : List String

/-- 本体を置く行が値として持つ文字列のうち、採取資料の行と実装の鍵を一段だけ加える。実装を参照する行には、その実装の
全行を加える。束の外の行で `coreLinks` にあるものは核の鍵で渡し、その本体の参照は辿らない。 -/
def step (ix : Index) (seed : List String) (bodies core : Std.HashSet String) :
    Std.HashSet String × Std.HashSet String := Id.run do
  let mut nextBodies := bodies
  let mut nextCore := core
  for (key, d) in ix.rows do
    if bodies.contains key then
      for w in jsonStrings d ++ (owner d).toList do
        let members := (if (lookup ix.rows w).isSome then [w] else []) ++ (lookup ix.groups w).getD []
        for k in members do
          if !seed.contains k && (lookup coreLinks k).isSome then nextCore := nextCore.insert k
          else nextBodies := nextBodies.insert k
  return (nextBodies, nextCore)

/-- 束の行から始めて参照の閉包を求める。行の数より多く広がることはないので、その回数で不動点に達しなければ誤りとする。 -/
def closure (ix : Index) (seed : List String) : Except String Selection := do
  let mut bodies : Std.HashSet String := Std.HashSet.ofList seed
  let mut core : Std.HashSet String := {}
  for _ in List.range (ix.rows.length + 1) do
    let (nextBodies, nextCore) := step ix seed bodies core
    if nextBodies.size == bodies.size && nextCore.size == core.size then
      let ordered := fun (s : Std.HashSet String) =>
        ix.rows.filterMap fun (key, _) => if s.contains key then some key else none
      return ⟨ordered bodies, ordered core⟩
    bodies := nextBodies
    core := nextCore
  throw "standard body closure did not reach a fixed point"

/-- 受理を確かめる閉包。`deferred` の行を種にしない。 -/
def acceptedSelection (b : Bundle) (ix : Index) : Except String Selection :=
  closure ix ((b.rows.filter fun r => !b.deferred.contains r.key).map (·.key))

/-- 交換の定義から種別を読む。 -/
private def kindOf (key : String) (d : Definition) : Except String Kind :=
  match d.scope with
  | .accessor .. => pure .accessor
  | .inScope s _ => match s.implementation, s.method with
    | none, none => pure .function
    | some _, some _ => pure .method
    | some i, none => if i == key then pure .implementation else throw s!"implementation row key mismatch: {key}"
    | none, some _ => throw s!"method row without implementation: {key}"
  | .outOfScope _ => throw s!"standard body row is out of scope: {key}"

/-- 選んだ行と、その行が持つ実装の宣言だけを持つ入力を作る。他の欄（data・定数・型クラス・効果・採用上限）は採取資料のまま使う。 -/
def selectInput (m : Material) (ix : Index) (keys : List String)
    (edit : String → Json → Json := fun _ d => d) : Except String Json := do
  let definitions := keys.filterMap fun k => (lookup ix.rows k).map (edit k)
  let implKeys := keys.filter fun k => (lookup ix.groups k).isSome
  let impls ← (← m.input.getObjValAs? (Array Json) "impls").toList.filterM fun i => do
    return implKeys.contains (← i.getObjValAs? String "name")
  unless impls.length == implKeys.length do throw "implementation declaration missing from the standard bodies"
  return (m.input.setObjVal! "definitions" (toJson definitions)).setObjVal! "impls" (toJson impls)

/-- 組込みの表を、選んだ入力と演算子の列が名前で参照する組込みに限る。採取資料の表は全標準本体の参照を集めた表であり、
利用者の入力の表と同じく、入力が参照する組込みだけを持つ表にそろえる。入力・演算子の列・効果の所属（操作と発行）に
名前が文字列として現れる組込みはすべて残すので、参照の解決と所属の照合に使う行は除かれない。 -/
def tableFor (m : Material) (input : Json) : Except String Json := do
  let words := Std.HashSet.ofList (jsonStrings input ++ jsonStrings m.operators ++
    jsonStrings (m.builtins.getObjValD "effects"))
  let keep := fun (field : String) => do
    let rows ← m.builtins.getObjValAs? (Array Json) field
    rows.toList.filterM fun row => do return words.contains (← row.getObjValAs? String "name")
  let prims ← keep "prims"
  let admits ← keep "admitsR"
  return (m.builtins.setObjVal! "prims" (toJson prims)).setObjVal! "admitsR" (toJson admits)

open Benitoite.Release.Refinement in
/-- 採取資料には通常の加算がある。標準本体の写しが参照する内部行は、その宣言と合成した結果型から形成する。 -/
private def withIntegerAdd (b : BuiltinInput) (input : Json) : Except String BuiltinInput := do
  let entry := StandardOperatorPrecision.Entry.add .integer64
  unless (jsonStrings input).contains entry.name do return b
  if b.prims.any (·.name == entry.name) then return b
  let [ordinary] := b.prims.filter (·.name == entry.original)
    | throw s!"expected exactly one captured signature for {entry.original}"
  let precise := {ordinary with name := entry.name, ret := ← fromTy [] entry.signature.ret}
  return {b with prims := b.prims ++ [precise]}

/-- 交換の本文と同じ欄・範囲・整数・view の検査と、組込みの表の行の検査を通して、入口の三つの材料を得る。
採取資料は交換文書ではないので、版と標準表の識別子は持たない（`readCorpusMaterial`、`readBuiltinMaterial`）。 -/
def readMaterial (m : Material) (input : Json) : Except String (Input × BuiltinInput × List OperatorEntry) := do
  let rows ← input.getObjValAs? (List Json) "definitions"
  let rows ← rows.mapM fun row => do
    return row.setObjVal! "scope" (← StandardBodies.prepareScope (← row.getObjVal? "scope"))
  let input := input.setObjVal! "definitions" (toJson rows)
  let (operators, inputs) ← readCorpusMaterial m.operators (Json.arr #[input])
  let [i] := inputs | throw "expected one standard body input"
  let operators := operators.map fun row =>
    if row.name == "%Integer.add.refined" then {row with name := "%Integer.add"} else row
  let tables ← readBuiltinMaterial (Json.arr #[← tableFor {m with operators := toJson operators} input])
  let [b] := tables | throw "expected one builtin table row"
  return (i, ← withIntegerAdd b input, operators)

/-- 核の鍵で渡す行の宣言。署名は同じ読者で復号した採取の署名を使い、核の鍵は `links` から引く。 -/
def coreEntries (m : Material) (ix : Index) (links : List (String × String)) (keys : List String) :
    Except String (List FunEntry) := do
  if keys.isEmpty then return []
  let (i, _, _) ← readMaterial m (← selectInput m ix keys)
  keys.mapM fun key => do
    let some body := lookup links key | throw s!"no core body key: {key}"
    let some d := i.definitions.find? fun d => ((splitName d.name).toOption.map Prod.snd) == some key
      | throw s!"missing core row: {key}"
    match d.scope with
    | .inScope surface _ =>
      return { name := key, bodyKey := body, header := surface.header, dictParams := surface.dictParams }
    | .accessor _ _ _ _ core => return { name := key, bodyKey := body, header := core.header, dictParams := [] }
    | .outOfScope _ => throw s!"core row is out of scope: {key}"

/-- 実入口で検査し、受理した材料を返す。 -/
def accept (m : Material) (input : Json) (functions : List FunEntry := []) : Except String Materials := do
  let (i, b, operators) ← readMaterial m input
  let names ← i.definitions.mapM fun d => do return (d.name, (← splitName d.name).2)
  let i ← StandardProofs.attach i names true
  let entry ← checkCanonical i b { group := i.group, name := i.name, functions, impls := [] } operators
  unless entry.val.outside.isEmpty do throw s!"out of scope definitions: {entry.val.outside.map Prod.fst}"
  return entry.val.materials

private def itemChecks (m : Material) (input : Json) (functions : List FunEntry)
    (steps := StandardProofs.limit) :
    Except String (List (String × Option Benitoite.Release.Refinement.Surface.Check.Error)) := do
  let (i, b, operators) ← readMaterial m input
  let names ← i.definitions.mapM fun d => do return (d.name, (← splitName d.name).2)
  let i ← StandardProofs.attach i names true steps
  let p ← prepareCanonical i b { group := i.group, name := i.name, functions, impls := [] } operators
  let ready := Benitoite.Release.Refinement.Surface.CheckPreparation.prepare p.input p.materials.program
  let q := ready.input
  let prog := ready.program
  let rejected := fun (r : Benitoite.Release.Refinement.Surface.Check.Result Unit) => match r with
    | .ok () => none
    | .error e => some e
  let defs := q.defs.zipIdx.filterMap fun (n, k) => (prog.defs n).map fun d =>
    (n, rejected (Benitoite.Release.Refinement.Surface.CheckDeclarations.checkDef
      {q with D := q.D.withView (prog.functionViews n), proofSteps := q.functionSteps n} [0, k] d))
  let impls := q.impls.zipIdx.filterMap fun (n, k) => (prog.impls n).map fun id =>
    (n, rejected (Benitoite.Release.Refinement.Surface.CheckDeclarations.checkImpl q n [1, k] id (prog.methodViews n)))
  return defs ++ impls

private def describeError (e : Benitoite.Release.Refinement.Surface.Check.Error) : String :=
  s!"{e.path} {e.reason}"

/-- 実入口と同じ準備の後、全プログラムの検査（`CheckTables.checkPreparedProgram`）が順に検査する定義と実装を、
一つずつ同じ判定にかけた結果。受理の可否を項目ごとに報告するための診断であり、受理の判定は `accept` が行う。 -/
def itemResults (m : Material) (input : Json) (functions : List FunEntry := []) :
    Except String (List (String × Option String)) := do
  return (← itemChecks m input functions).map fun (n, e) => (n, e.map describeError)

/-- 同じ固定証明書を本番の上限で検査し、対象の各定義の判定と位置を返す。 -/
def productionResults (b : Bundle) (m : Material) (keys : List String) :
    Except String (List (String × Option String)) := do
  let ix ← m.index
  let sel ← closure ix (b.rows.map (·.key))
  let input ← selectInput m ix sel.bodies
  let deps ← coreEntries m ix coreLinks sel.core
  let results ← itemChecks m input deps defaultProofSteps
  keys.mapM fun key => do
    let some (_, e) := results.find? (·.1 == key)
      | throw s!"missing production comparison definition: {key}"
    return (key, e.map describeError)

/-- 正規名の準備が材料を読む入力（`CheckInput.canonicalInput`。準備と同じ写し）の取得関数の行の、鍵ごとの構成子と位置。
準備が材料の取得関数の表を作るときと同じく、入力の定義から取得関数の行を選ぶ。 -/
private def canonicalAccessors (m : Material) (input : Json) (functions : List FunEntry) :
    Except String (List (String × (String × Nat))) := do
  let (i, b, operators) ← readMaterial m input
  let c ← canonicalInput i b { group := i.group, name := i.name, functions, impls := [] } operators
  return c.definitions.filterMap fun d => match d.scope with
    | .accessor name con k _ _ => some (name, (con, k))
    | _ => none

/-- 信頼する関数の鍵が、渡した核の鍵とちょうど一致し、核の鍵で渡した行に本体が残っていないことを確かめる。 -/
private def trustedExactly (mat : Materials) (entries : List FunEntry) : Except String Unit := do
  let trusted := mat.trustedFuns.map Prod.fst
  unless trusted.length == entries.length && entries.all (trusted.contains ·.bodyKey) do
    throw s!"trusted standard functions differ from the core keys: {trusted}"
  unless mat.trustedImpls.isEmpty do throw "standard implementations fell into the trusted columns"
  if entries.any fun e => (lookup mat.defs e.name).isSome then
    throw "a row passed by its core key remained as a checked body"

/-- 指定の行が被検査の材料に入ったことを確かめ、種別ごとに数える。`canonical` は材料と同じ入力・核の鍵から
`canonicalAccessors` で読んだ取得関数の行である。 -/
private def realized (rows : List Row) (defs : List (String × Definition))
    (canonical : List (String × (String × Nat))) (mat : Materials) : Except String Counts := do
  let mut s : Counts := ⟨0, 0, 0, 0, 0⟩
  for r in rows do
    let some d := lookup defs r.key | throw s!"bundle row missing from the selected input: {r.key}"
    match r.kind, d.scope with
    | .function, _ =>
      unless (lookup mat.defs r.key).isSome do throw s!"function body not realized: {r.key}"
      s := { s with functions := s.functions + 1 }
    | .accessor, .accessor _ _ k _ _ =>
      -- 正規名の準備は標準表に載る data の構成子を標準の名前へ写すので、材料の組は同じ写しを施した入力の組と比べる。
      -- 写しは位置を変えない。
      let some (con, kC) := lookup canonical r.key | throw s!"accessor missing from the canonical input: {r.key}"
      unless kC == k do throw s!"accessor position changed by the canonical names: {r.key}"
      unless lookup mat.accessors r.key == some (con, k) do throw s!"accessor not realized: {r.key}"
      s := { s with accessors := s.accessors + 1 }
    | .method, .inScope surface _ =>
      let (some i, some meth) := (surface.implementation, surface.method)
        | throw s!"method row without owner: {r.key}"
      let some impl := lookup mat.impls i | throw s!"implementation not realized: {i}"
      unless (lookup impl.methods meth).isSome do throw s!"method body not realized: {r.key}"
      s := { s with methods := s.methods + 1 }
    | .implementation, .inScope surface _ =>
      let some impl := lookup mat.impls r.key | throw s!"implementation not realized: {r.key}"
      unless impl.supers.map Prod.fst == surface.supers.map Prod.fst do
        throw s!"parent dictionaries not realized: {r.key}"
      for (cls, ev) in impl.supers do
        let .impl parent _ _ := ev | throw s!"parent dictionary is not an implementation: {r.key} {cls}"
        unless (lookup mat.impls parent).isSome do throw s!"parent implementation not realized: {parent}"
      s := { s with implementations := s.implementations + 1, parents := s.parents + impl.supers.length }
    | _, _ => throw s!"bundle row kind mismatch: {r.key}"
  return s

/-- 正規名の準備だけを行い、材料を返す。実現の確認に使う。 -/
def prepared (m : Material) (input : Json) (functions : List FunEntry := []) : Except String Materials := do
  let (i, b, operators) ← readMaterial m input
  let p ← prepareCanonical i b { group := i.group, name := i.name, functions, impls := [] } operators
  unless p.outside.isEmpty do throw s!"out of scope definitions: {p.outside.map Prod.fst}"
  return p.materials

/-- 項目ごとの判定で、ある行の結果を引く項目の鍵。メソッドの行は所有する実装の項目で判定される。取得関数は項目を持たない。 -/
private def itemKey (r : Row) (d : Definition) : Option String :=
  match r.kind, d.scope with
  | .method, .inScope surface _ => surface.implementation
  | .accessor, _ => none
  | _, _ => some r.key

/-- 束を検査する。次の順に確かめる。

1. 採取資料の表示名・種別が束の行と一致する。
2. 閉包の全行を置いた入力の準備が成功し、束の全行が被検査の材料に入る（実現）。
3. 同じ入力の項目ごとの判定で、拒否される行がちょうど `deferred` の行であり、理由の文言がちょうど
   `type or certificate check failed`（証明書の不足を含む型の検査の失敗）である。
4. `deferred` の行を種とせずに求めた閉包が `deferred` の行を本体として含まず、実入口が受理し、残る束の全行が材料に
   入る（受理）。
5. 旧核の本体を持つ束の行は、`deferred` の行も含めて、4 の入力から本体を除き、採取した署名を核の鍵の宣言として渡しても
   受理される（照合）。`deferred` の旧核の行の本体の受理は、証明書の照会と応答を実入口に接続した後に確かめる。 -/
def check (b : Bundle) (m : Material) : Except String Summary := do
  let ix ← m.index
  unless ix.rows.map Prod.fst == captureKeys do
    throw "standard body capture order disagrees with catalog keys"
  for r in b.rows do
    let some d := lookup ix.rows r.key | throw s!"bundle row missing from the standard bodies: {r.key}"
    let (label, _) ← splitName (← d.getObjValAs? String "name")
    unless label == r.label do throw s!"bundle row label mismatch: {r.key} {label}"
  unless b.deferred.all fun k => b.rows.any (·.key == k) do throw "deferred row is not a bundle row"
  -- 2. 実現
  let sel ← closure ix (b.rows.map (·.key))
  let input ← selectInput m ix sel.bodies
  let (i, _, _) ← readMaterial m input
  let defs ← i.definitions.mapM fun d => do return ((← splitName d.name).2, d)
  for r in b.rows do
    let some d := lookup defs r.key | throw s!"bundle row missing from the selected input: {r.key}"
    unless (← kindOf r.key d) == r.kind do throw s!"bundle row kind mismatch: {r.key}"
  let dependencyEntries ← coreEntries m ix coreLinks sel.core
  let whole ← prepared m input dependencyEntries
  trustedExactly whole dependencyEntries
  let realizedCounts ← realized b.rows defs (← canonicalAccessors m input dependencyEntries) whole
  -- 3. 項目ごとの判定
  let items ← itemChecks m input dependencyEntries
  let rejected := items.filterMap fun (n, r) => r.map (n, ·)
  let mut rejectedRows : List (String × Benitoite.Release.Refinement.Surface.Check.Error) := []
  for r in b.rows do
    let some d := lookup defs r.key | throw s!"bundle row missing from the selected input: {r.key}"
    if let some item := itemKey r d then
      if let some e := lookup rejected item then rejectedRows := rejectedRows ++ [(r.key, e)]
  let reported := rejectedRows.map fun (key, e) => (key, describeError e)
  unless rejectedRows.map Prod.fst == b.deferred do
    throw s!"rejected bundle rows differ from the deferred rows: {reported}"
  unless rejectedRows.all fun (_, e) => e.reason == "type or certificate check failed" do
    throw s!"deferred rows were rejected for another reason: {reported}"
  unless rejected.length == rejectedRows.length do
    throw s!"dependency items were rejected: {rejected.map fun (key, e) => (key, describeError e)}"
  -- 4. 受理
  let rows := b.rows.filter fun r => !b.deferred.contains r.key
  let acceptedSel ← acceptedSelection b ix
  if acceptedSel.bodies.any b.deferred.contains then throw "accepted closure depends on a deferred row"
  let acceptedEntries ← coreEntries m ix coreLinks acceptedSel.core
  let acceptedInput ← selectInput m ix acceptedSel.bodies
  let bodies ← accept m acceptedInput acceptedEntries
  trustedExactly bodies acceptedEntries
  let acceptedCounts ← realized rows defs (← canonicalAccessors m acceptedInput acceptedEntries) bodies
  -- 5. 旧核の本体を持つ束の行: 本体を除き、採取した署名を束が指定した核の鍵の宣言として渡す。
  -- 4 で受理待ちの行を依存として渡した場合も、ここでは束が指定した核の鍵に置き換える。
  let coreKeys := b.core.map Prod.fst
  let ownEntries ← coreEntries m ix b.core coreKeys
  let collatedEntries := (acceptedEntries.filter fun f => !coreKeys.contains f.name) ++ ownEntries
  let rest := acceptedSel.bodies.filter fun k => !coreKeys.contains k
  let collated ← accept m (← selectInput m ix rest) collatedEntries
  trustedExactly collated collatedEntries
  return ⟨realizedCounts, acceptedCounts, sel.bodies.length,
    sel.bodies.filter (fun k => !(b.rows.map (·.key)).contains k), sel.core, reported, ownEntries.length⟩

/-- 束のファイルの行から数えた種別ごとの件数。`parents` は束のファイルの値を使う。 -/
def expected (rows : List Row) (parents : Nat) : Counts :=
  let count := fun k => (rows.filter (·.kind == k)).length
  ⟨count .function, count .accessor, count .method, count .implementation, parents⟩

/-- 期待の件数（束のファイルから数えた値）と結果を比べる。受理の期待は `deferred` の行を除いた行から数え、
`deferred` の行は親辞書を持たない行であることを前提にする（持てば一致しない）。 -/
def Summary.agrees (s : Summary) (b : Bundle) : Bool :=
  s.realized == expected b.rows b.parents &&
    s.accepted == expected (b.rows.filter fun r => !b.deferred.contains r.key) b.parents &&
    s.core == b.core.length

/-- 負例: 実装の行の親辞書を両側（表層と核）から除く。 -/
def withoutParents (implementation : String) : String → Json → Json := fun key d =>
  if key != implementation then d else
    let scope := d.getObjValD "scope"
    let inner := scope.getObjValD "inScope"
    let side := fun (name : String) => (inner.getObjValD name).setObjVal! "supers" (Json.arr #[])
    d.setObjVal! "scope" (scope.setObjVal! "inScope"
      ((inner.setObjVal! "surface" (side "surface")).setObjVal! "core" (side "core")))

/-- 負例の入力。受理を確かめる閉包から `drop` の行を除き、`edit` を施して、閉包の核の依存とともに検査する。 -/
def negative (b : Bundle) (m : Material) (drop : List String := [])
    (edit : String → Json → Json := fun _ d => d) : Except String Unit := do
  let ix ← m.index
  let sel ← acceptedSelection b ix
  let entries ← coreEntries m ix coreLinks sel.core
  let _ ← accept m (← selectInput m ix (sel.bodies.filter (!drop.contains ·)) edit) entries
  return ()

/-- 負例: 旧核の本体を持つ束の行に、別の核の鍵を渡す。 -/
def swappedCore (b : Bundle) (m : Material) (key body : String) : Except String Unit := do
  let ix ← m.index
  let sel ← acceptedSelection b ix
  let entries ← coreEntries m ix coreLinks (sel.core.filter (· != key))
  let swapped ← coreEntries m ix [(key, body)] [key]
  let _ ← accept m (← selectInput m ix (sel.bodies.filter (· != key))) (entries ++ swapped)
  return ()

/-- 採取資料の三つのファイルを読む。 -/
def load (input builtins operators : String) : IO Material := do
  let read := fun (file : String) => do IO.ofExcept (Json.parse (← IO.FS.readFile file))
  return ⟨← read input, ← read builtins, ← read operators⟩

end Benitoite.Exchange.StandardBodyBundles
