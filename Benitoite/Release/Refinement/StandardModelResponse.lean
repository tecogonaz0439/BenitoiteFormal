import Benitoite.Release.Refinement.StandardModelPrimitiveLookup
import Benitoite.Release.Refinement.ExternalModelTransport
import Benitoite.Release.Refinement.Model

/-! # 既存の応答を参照する合成表の骨格 -/
namespace Benitoite.Release.Refinement.StandardModel
noncomputable section

/-- 本体や応答の算法を複製せず、選ばれた元の応答を読む。 -/
def delta (b : String) (ts : List Ty) (es : List Eff) (rs : List RangeExpr) (ws : List Val) : Option Outcome :=
  (primitive b).bind (fun row => row.provider.delta b ts es rs ws)

def ioResponse (b : String) (ts : List Ty) (es : List Eff) (ws : List Val)
    (out : Outcome) (obs : List Benitoite.Scope.Domain.Target) : Prop :=
  ∃ row, primitive b = some row ∧ row.provider.ioResponse b ts es ws out obs

/-- 全操作の有限の所属は、採用した署名のopEffと同じ表から求める。 -/
def effects (label : Benitoite.Release.EffName) : Option (List String) :=
  if label = stateEff then some [] else
  let rows := Primitive.all.filter (fun row => row.signature.opEff == some label)
  if rows.isEmpty then none else some (rows.map Primitive.name)

def baseBuiltins : Builtins := {signatureBase with
  sig := signature
  delta := delta
  ioResponse := ioResponse
  effects := effects}

def builtins (P : Program) : Builtins := ExternalModel.builtins P baseBuiltins
  (ResourceRelease.response baseBuiltins.isResource)

/-- 純粋な応答の計算は、選んだ行の元の δ と一致する。 -/
theorem delta_of_primitive {b row} (P : Program) (found : primitive b = some row)
    (ts : List Ty) (es : List Eff) (rs : List RangeExpr) (ws : List Val) :
    (builtins P).delta b ts es rs ws = row.provider.delta b ts es rs ws := by
  change delta b ts es rs ws = _
  simp only [delta, found, Option.bind_some]

/-- 合成表の非資源 IO は、選んだ行の結果と対象観測を保ち、資源表を変更しない。 -/
theorem nonResourceIO_of_primitive {b row ts es ws R out obs R'}
    (P : Program) (reply : Builtins.StatefulResponses)
    (key : ResourceOperation.lookup b = none) (found : primitive b = some row) :
    (reply.withNonResourceIO (builtins P)).ioResponse b ts es ws R out obs R' ↔
      row.provider.ioResponse b ts es ws out obs ∧ R' = R := by
  rw [Builtins.StatefulResponses.withNonResourceIO_iff key]
  change (∃ other, primitive b = some other ∧ other.provider.ioResponse b ts es ws out obs) ∧ R' = R ↔ _
  constructor
  · rintro ⟨⟨other, lookup, response⟩, same⟩
    cases Option.some.inj (found.symm.trans lookup)
    exact ⟨response, same⟩
  · rintro ⟨response, same⟩
    exact ⟨⟨row, found, response⟩, same⟩

/-- 組込みの全lookupは、名前と署名を持つ台帳へ双方向に対応する。 -/
theorem builtins_lookup_iff (P : Program) (name : String) (s : PrimSig) :
    (builtins P).sig name = some s ↔ ∃ row ∈ Primitive.all, name = row.name ∧ s = row.signature :=
  signatures_iff name s

/-- 資源の名前は証拠を持つFile.Handleだけである。 -/
theorem resource_iff (P : Program) (name : String) :
    (builtins P).isResource name = true ↔ name = "File.Handle" := by
  change (name == "File.Handle") = true ↔ name = "File.Handle"
  exact beq_iff_eq

/-- getの許容述語を簡約すると、通常helperが読む同じ署名になる。 -/
theorem get_signature (P : Program) : (builtins P).sig "List.get" = some StandardBodies.listGetSig := by
  change some (StandardListRemainingResponse.API.signature signatureBase.sat .get) = some StandardBodies.listGetSig
  simp [StandardListRemainingResponse.API.signature,StandardListRemainingResponse.API.constraint,
    StandardListRemainingResponse.API.names,StandardListRemainingResponse.API.inputs,
    StandardListRemainingResponse.API.result,StandardBodies.listGetSig]
  rfl

/-- 実際の合成表が、結果と元の列の長さとの等号を返す。 -/
theorem length_signature (P : Program) :
    (builtins P).sig "List.length" = some StandardListLengthResponse.signature := rfl

/-- 精密化によって、既存の provider の応答の算法を変えない。 -/
theorem length_provider_delta :
    Primitive.p262.provider.delta = (StandardListResponse.table signatureBase).delta := rfl

example (P : Program) :
    ((builtins P).sig "List.length").map PrimSig.tel = some
      (.param "xs" (.list (.tvar 0))
        (.done (.refined (.base .integer)
          (.eq (.var 0) (.measure .listLength (.var 1)))) Eff.empty)) := rfl

/-- 実際の合成表が、結果の文字数と元の文字の列の長さとの等号を返す。 -/
theorem fromCharacters_signature (P : Program) :
    (builtins P).sig "String.fromCharacters" =
      some StandardStringOrdinaryResponse.FromCharacters.signature := rfl

/-- 精密化によって、既存のStringの provider の応答の算法を変えない。 -/
theorem fromCharacters_provider_delta :
    Primitive.p309.provider.delta = (StandardStringOrdinaryResponse.table signatureBase).delta := rfl

example (P : Program) :
    ((builtins P).sig "String.fromCharacters").map PrimSig.tel = some
      (.param "cs" (.list (.base .character))
        (.done (.refined (.base .string)
          (.eq (.measure .stringCharacters (.var 0)) (.measure .listLength (.var 1)))) Eff.empty)) := rfl

/-- 実際の合成表が、Bytes と String の長さ・相互変換の五つの名前に、入力との長さの関係を持つ
精密な署名を返す。 -/
theorem bytesPrecise_signature (P : Program) (api : StandardBytesResponse.API) :
    (builtins P).sig api.name = some (StandardBytesPreciseResponse.signature api) := by
  cases api <;> rfl

/-- 精密化によって、既存の Bytes・String の長さの provider の応答の算法を変えない。 -/
theorem bytesPrecise_provider_delta :
    Primitive.p125.provider.delta = (StandardBytesResponse.table signatureBase).delta ∧
    Primitive.p129.provider.delta = (StandardBytesResponse.table signatureBase).delta ∧
    Primitive.p135.provider.delta = (StandardBytesResponse.table signatureBase).delta ∧
    Primitive.p295.provider.delta = (StandardBytesResponse.table signatureBase).delta ∧
    Primitive.p298.provider.delta = (StandardBytesResponse.table signatureBase).delta :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

example (P : Program) : ((builtins P).sig "String.byteLength").map PrimSig.tel = some
    (.param "s" (.base .string)
      (.done (.refined (.base .integer) (.eq (.var 0) (.measure .stringBytes (.var 1)))) Eff.empty)) :=
  rfl
example (P : Program) : ((builtins P).sig "String.characterCount").map PrimSig.tel = some
    (.param "s" (.base .string)
      (.done (.refined (.base .integer) (.eq (.var 0) (.measure .stringCharacters (.var 1))))
        Eff.empty)) :=
  rfl
example (P : Program) : ((builtins P).sig "Bytes.length").map PrimSig.tel = some
    (.param "b" .bytes
      (.done (.refined (.base .integer) (.eq (.var 0) (.measure .bytesLength (.var 1)))) Eff.empty)) :=
  rfl
example (P : Program) : ((builtins P).sig "Bytes.fromList").map PrimSig.tel = some
    (.param "bs" (.list (.base .byte))
      (.done (.refined .bytes (.eq (.measure .bytesLength (.var 0)) (.measure .listLength (.var 1))))
        Eff.empty)) :=
  rfl
example (P : Program) : ((builtins P).sig "Bytes.toList").map PrimSig.tel = some
    (.param "b" .bytes
      (.done (.refined (.list (.base .byte))
        (.eq (.measure .listLength (.var 0)) (.measure .bytesLength (.var 1)))) Eff.empty)) :=
  rfl

/-- 実際の合成表が、空判定・前置き・連結・反転に、入力列の長さとの関係を持つ精密な署名を返す。 -/
theorem listRelation_signature (P : Program) (api : StandardListLengthRelations.API) :
    (builtins P).sig api.name = some api.signature := by
  cases api <;> rfl

/-- 四つの精密化によって、既存の provider の応答の算法を変えない。 -/
theorem listRelation_provider_delta :
    Primitive.p256.provider.delta = (StandardListResponse.table signatureBase).delta ∧
    Primitive.p261.provider.delta = (StandardListResponse.table signatureBase).delta ∧
    Primitive.p263.provider.delta = (StandardListResponse.table signatureBase).delta ∧
    Primitive.p265.provider.delta = (StandardListResponse.table signatureBase).delta := ⟨rfl, rfl, rfl, rfl⟩

-- List.isEmpty: `Boolean{r | r ⇔ List.length(xs) = 0}`（p261）。
example (P : Program) :
    ((builtins P).sig "List.isEmpty").map PrimSig.tel = some
      (.param "xs" (.list (.tvar 0))
        (.done (.refined (.base .boolean)
          (.or (.and (.compare .boolean .eq (.var 0) (.boolean true))
                  (.eq (.measure .listLength (.var 1)) (.integer 0)))
               (.and (.not (.compare .boolean .eq (.var 0) (.boolean true)))
                  (.not (.eq (.measure .listLength (.var 1)) (.integer 0)))))) Eff.empty)) := rfl

-- List.prepend: `List[T]{r | List.length(r) = List.length(xs) + 1}`（p263）。
example (P : Program) :
    ((builtins P).sig "List.prepend").map PrimSig.tel = some
      (.param "xs" (.list (.tvar 0)) (.param "x" (.tvar 0)
        (.done (.refined (.list (.tvar 0))
          (.eq (.measure .listLength (.var 0)) (.add (.measure .listLength (.var 2)) (.integer 1)))) Eff.empty))) := rfl

-- List.concatenate: `List[T]{r | List.length(r) = List.length(xs) + List.length(ys)}`（p256）。
example (P : Program) :
    ((builtins P).sig "List.concatenate").map PrimSig.tel = some
      (.param "xs" (.list (.tvar 0)) (.param "ys" (.list (.tvar 0))
        (.done (.refined (.list (.tvar 0))
          (.eq (.measure .listLength (.var 0))
            (.add (.measure .listLength (.var 2)) (.measure .listLength (.var 1))))) Eff.empty))) := rfl

-- List.reverse: `List[T]{r | List.length(r) = List.length(xs)}`（p265）。
example (P : Program) :
    ((builtins P).sig "List.reverse").map PrimSig.tel = some
      (.param "xs" (.list (.tvar 0))
        (.done (.refined (.list (.tvar 0))
          (.eq (.measure .listLength (.var 0)) (.measure .listLength (.var 1)))) Eff.empty)) := rfl

/-- 実際の合成表が、Map の大きさ・設定・削除・鍵と値の列に、入力の Map の大きさとの関係を持つ精密な署名を返す。 -/
theorem mapRelation_signature (P : Program) (api : StandardMapSizeRelations.API) :
    (builtins P).sig api.name = some (StandardMapSizeRelations.API.signature signatureBase.sat api) := by
  cases api <;> rfl

/-- 五つの精密化によって、既存の provider（Map・Set の通常の行）の応答の算法を変えない。 -/
theorem mapRelation_provider_delta :
    Primitive.p273.provider.delta = collectionProvider.delta ∧
    Primitive.p274.provider.delta = collectionProvider.delta ∧
    Primitive.p275.provider.delta = collectionProvider.delta ∧
    Primitive.p276.provider.delta = collectionProvider.delta ∧
    Primitive.p278.provider.delta = collectionProvider.delta := ⟨rfl, rfl, rfl, rfl, rfl⟩

-- Map.size: `Integer{r | r = Map.size(m)}`（p276）。
example (P : Program) :
    ((builtins P).sig "Map.size").map PrimSig.tel = some
      (.param "m" (.map (.tvar 0) (.tvar 1))
        (.done (.refined (.base .integer) (.eq (.var 0) (.measure .mapSize (.var 1)))) Eff.empty)) := rfl

-- Map.set: `Map[K, V]{r | Map.size(r) = Map.size(m) or Map.size(r) = Map.size(m) + 1}`（p275）。
example (P : Program) :
    ((builtins P).sig "Map.set").map PrimSig.tel = some
      (.param "m" (.map (.tvar 0) (.tvar 1)) (.param "k" (.tvar 0) (.param "value" (.tvar 1)
        (.done (.refined (.map (.tvar 0) (.tvar 1))
          (.or (.eq (.measure .mapSize (.var 0)) (.measure .mapSize (.var 3)))
            (.eq (.measure .mapSize (.var 0)) (.add (.measure .mapSize (.var 3)) (.integer 1))))) Eff.empty)))) := rfl

-- Map.remove: `Map[K, V]{r | Map.size(r) = Map.size(m) or Map.size(r) = Map.size(m) - 1}`（p274）。
-- `Map.size(m) - 1` は処理系の篩の写しと同じ `M(m) + (-1)` である。
example (P : Program) :
    ((builtins P).sig "Map.remove").map PrimSig.tel = some
      (.param "m" (.map (.tvar 0) (.tvar 1)) (.param "k" (.tvar 0)
        (.done (.refined (.map (.tvar 0) (.tvar 1))
          (.or (.eq (.measure .mapSize (.var 0)) (.measure .mapSize (.var 2)))
            (.eq (.measure .mapSize (.var 0)) (.add (.measure .mapSize (.var 2)) (.integer (-1)))))) Eff.empty))) := rfl

-- Map.keys: `List[K]{r | List.length(r) = Map.size(m)}`（p273）。
example (P : Program) :
    ((builtins P).sig "Map.keys").map PrimSig.tel = some
      (.param "m" (.map (.tvar 0) (.tvar 1))
        (.done (.refined (.list (.tvar 0))
          (.eq (.measure .listLength (.var 0)) (.measure .mapSize (.var 1)))) Eff.empty)) := rfl

-- Map.values: `List[V]{r | List.length(r) = Map.size(m)}`（p278）。
example (P : Program) :
    ((builtins P).sig "Map.values").map PrimSig.tel = some
      (.param "m" (.map (.tvar 0) (.tvar 1))
        (.done (.refined (.list (.tvar 1))
          (.eq (.measure .listLength (.var 0)) (.measure .mapSize (.var 1)))) Eff.empty)) := rfl

/-- 実際の合成表が、Set の大きさ・追加・削除・集合演算に、入力の Set の大きさとの関係を持つ精密な署名を返す。 -/
theorem setRelation_signature (P : Program) (api : StandardSetSizeRelations.API) :
    (builtins P).sig api.name = some (StandardSetSizeRelations.API.signature signatureBase.sat api) := by
  cases api <;> rfl

/-- 六つの精密化によって、既存の provider（Map・Set の通常の行）の応答の算法を変えない。 -/
theorem setRelation_provider_delta :
    Primitive.p284.provider.delta = collectionProvider.delta ∧
    Primitive.p286.provider.delta = collectionProvider.delta ∧
    Primitive.p289.provider.delta = collectionProvider.delta ∧
    Primitive.p290.provider.delta = collectionProvider.delta ∧
    Primitive.p291.provider.delta = collectionProvider.delta ∧
    Primitive.p293.provider.delta = collectionProvider.delta := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

-- Set.size: `Integer{r | r = Set.size(s)}`（p291）。
example (P : Program) :
    ((builtins P).sig "Set.size").map PrimSig.tel = some
      (.param "s" (.set (.tvar 0))
        (.done (.refined (.base .integer) (.eq (.var 0) (.measure .setSize (.var 1)))) Eff.empty)) := rfl

-- Set.add: `Set[T]{r | Set.size(r) = Set.size(s) or Set.size(r) = Set.size(s) + 1}`（p284）。
example (P : Program) :
    ((builtins P).sig "Set.add").map PrimSig.tel = some
      (.param "s" (.set (.tvar 0)) (.param "x" (.tvar 0)
        (.done (.refined (.set (.tvar 0))
          (.or (.eq (.measure .setSize (.var 0)) (.measure .setSize (.var 2)))
            (.eq (.measure .setSize (.var 0)) (.add (.measure .setSize (.var 2)) (.integer 1))))) Eff.empty))) := rfl

-- Set.remove: `Set[T]{r | Set.size(r) = Set.size(s) or Set.size(r) = Set.size(s) - 1}`（p290）。
-- `Set.size(s) - 1` は処理系の篩の写しと同じ `S(s) + (-1)` である。
example (P : Program) :
    ((builtins P).sig "Set.remove").map PrimSig.tel = some
      (.param "s" (.set (.tvar 0)) (.param "x" (.tvar 0)
        (.done (.refined (.set (.tvar 0))
          (.or (.eq (.measure .setSize (.var 0)) (.measure .setSize (.var 2)))
            (.eq (.measure .setSize (.var 0)) (.add (.measure .setSize (.var 2)) (.integer (-1)))))) Eff.empty))) := rfl

-- Set.union: `Set[T]{r | Set.size(a) <= Set.size(r) and Set.size(b) <= Set.size(r) and
-- Set.size(r) <= Set.size(a) + Set.size(b)}`（p293）。連言は右結合（Lean の型の正規形）である。
example (P : Program) :
    ((builtins P).sig "Set.union").map PrimSig.tel = some
      (.param "a" (.set (.tvar 0)) (.param "b" (.set (.tvar 0))
        (.done (.refined (.set (.tvar 0))
          (.and (.le (.measure .setSize (.var 2)) (.measure .setSize (.var 0)))
            (.and (.le (.measure .setSize (.var 1)) (.measure .setSize (.var 0))) (.le (.measure .setSize (.var 0)) (.add (.measure .setSize (.var 2)) (.measure .setSize (.var 1))))))) Eff.empty))) := rfl

-- Set.intersection: `Set[T]{r | Set.size(r) <= Set.size(a) and Set.size(r) <= Set.size(b)}`（p289）。
example (P : Program) :
    ((builtins P).sig "Set.intersection").map PrimSig.tel = some
      (.param "a" (.set (.tvar 0)) (.param "b" (.set (.tvar 0))
        (.done (.refined (.set (.tvar 0))
          (.and (.le (.measure .setSize (.var 0)) (.measure .setSize (.var 2))) (.le (.measure .setSize (.var 0)) (.measure .setSize (.var 1))))) Eff.empty))) := rfl

-- Set.difference: `Set[T]{r | Set.size(r) <= Set.size(a)}`（p286）。
example (P : Program) :
    ((builtins P).sig "Set.difference").map PrimSig.tel = some
      (.param "a" (.set (.tvar 0)) (.param "b" (.set (.tvar 0))
        (.done (.refined (.set (.tvar 0)) (.le (.measure .setSize (.var 0)) (.measure .setSize (.var 2)))) Eff.empty))) := rfl

/-- 生の外部応答の三条件は、この同じ合成表の上でも成り立つ。 -/
theorem external_assumptions (P : Program) : Builtins.ExternalAssumptions P (builtins P) :=
  ExternalModel.external_assumptions P _ _
/-- 任意の宣言表と生の入力について、同じ表が選んだ外部応答を読む。 -/
example (P : Program) (f : ExternalFunctionId) (ts : List Ty) (ws : List Val) :
    (builtins P).externalResponse f ts ws ((builtins P).selectExternal f ts ws).1
      ((builtins P).selectExternal f ts ws).2 :=
  Builtins.selectExternal_response (ExternalModel.response_exists P baseBuiltins f ts ws)

/-- 通常側と精密側の鍵は、それぞれ元のtelを保つ。通常側の鍵は処理系の署名にそろえた精密側の本体を共有し、
精密側の名前の写像（`Body.renaming`）で関数参照を写す。 -/
example (externals : List (ExternalKey × ExternalDecl)) :
    (program externals).defs "%List.mapFrom.ordinary" = some Body.b129.definition ∧
    (program externals).defs "%List.mapFrom.refined" = some Body.b101.definition ∧
    Body.b129.definition.tel = Body.b129.original.tel ∧
    Body.b101.definition.tel = Body.b101.original.tel ∧
    Body.b129.definition = FunctionNames.definition (FunctionNames.rename true) Body.b129.original ∧
    Body.b101.definition = FunctionNames.definition (FunctionNames.rename true) Body.b101.original ∧
    Body.b129.key = FunctionNames.rename false "List.mapFrom" ∧
    Body.b101.key = FunctionNames.rename true "List.mapFrom" :=
  ⟨body_lookup externals .b129,body_lookup externals .b101,Body.tel .b129,Body.tel .b101,
    Body.correspondence .b129,Body.correspondence .b101,
    Body.key_correspondence .b129,Body.key_correspondence .b101⟩

example (P : Program) :
    (∃ row ∈ Primitive.all, "List.get" = row.name ∧ StandardBodies.listGetSig = row.signature) ∧
    (builtins P).isResource "File.Handle" = true :=
  ⟨(builtins_lookup_iff P _ _).mp (get_signature P),(resource_iff P _).mpr rfl⟩

example {P Ψ f d ts ws a e} (hw : P.ExternalWF) (lookup : P.externalFunction f = some d)
    (args : ExternalArgs P (builtins P) Ψ d ts ws a e) :
    (builtins P).externalResponse f ts ws ((builtins P).selectExternal f ts ws).1
      ((builtins P).selectExternal f ts ws).2 ∧ ((builtins P).selectExternal f ts ws).2 = [] := by
  have h := external_assumptions P
  have selected := Builtins.selectExternal_response (h.external_exists _ _ _ _ _ _ _ hw lookup args)
  exact ⟨selected,h.external_no_targets _ _ _ _ _ _ _ _ _ hw lookup args selected⟩

end
end Benitoite.Release.Refinement.StandardModel
