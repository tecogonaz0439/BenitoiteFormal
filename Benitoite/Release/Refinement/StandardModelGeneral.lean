import Benitoite.Release.Refinement.StandardModelResponse
import Benitoite.Release.Refinement.ProgramExtensionTransport
import Benitoite.Release.Refinement.Surface.CheckVariance

/-! # 合成表の行を任意の表で述べるための土台

合成表の行の証明は、行の名前の lookup・δ・IO 応答と、プログラムの共有の宣言（Option・Result・Pair・要求・丸め方式・
写像の鍵の宣言表と変性の検査）だけを読む。これらを満たす任意のプログラムと組込みの表で行の契約を述べるため、
行の lookup の条件（`RowLookup`）と、宣言の条件（`RowEnv`）を置く（設計書 07-04「Correspondence with 01-12」）。

型の制約（等値・鍵）の判定を読む29行（`%Map.replaceValues` と `Map.replaceValues` 2・等号と不等号2・List 5・Map 10・Set 10）の署名は、表の
制約の判定で作る（`Primitive.signatureWith`）。この28は信頼条件の31条件とは別の数である。合成表の制約の
判定は合成プログラムの宣言の要約であり、利用者のプログラムの表では利用者のプログラムの全宣言の要約である。 -/
namespace Benitoite.Release.Refinement.StandardStatic

@[simp] theorem DataRow.summaryDecl_ntys (key : DataName) (row : DataRow) :
    (row.summaryDecl key).ntys = row.metadata.arity := rfl

end Benitoite.Release.Refinement.StandardStatic

namespace Benitoite.Release.Refinement.StandardModel
noncomputable section
open StandardKeyTyping StandardCollections

/-- 行の署名を、型の制約の判定 sat で作る。制約を読む29行だけが sat に依り、他の行は合成表の署名である。 -/
def Primitive.signatureWith (sat : List TParam → Ty → TParam → Prop) : Primitive → PrimSig
  | .p076 => StandardMapReplaceValues.signature sat
  | .p461 => StandardMapReplaceValues.signature sat
  | .p109 => StandardEqualityResponse.fullSignature sat
  | .p110 => StandardEqualityResponse.fullSignature sat
  | .p257 => StandardListRemainingResponse.API.signature sat .contains
  | .p258 => StandardListRemainingResponse.API.signature sat .drop
  | .p259 => StandardListRemainingResponse.API.signature sat .get
  | .p266 => StandardListRemainingResponse.API.signature sat .sort
  | .p268 => StandardListRemainingResponse.API.signature sat .take
  | .p269 => MapAPI.signature sat .contains
  | .p270 => MapAPI.signature sat .empty
  | .p271 => StandardCollectionPrecision.signature sat true true
  | .p272 => MapAPI.signature sat .get
  | .p273 => StandardMapSizeRelations.API.signature sat .keys
  | .p274 => StandardMapSizeRelations.API.signature sat .remove
  | .p275 => StandardMapSizeRelations.API.signature sat .set
  | .p276 => StandardMapSizeRelations.API.signature sat .size
  | .p277 => StandardCollectionPrecision.signature sat true false
  | .p278 => StandardMapSizeRelations.API.signature sat .values
  | .p284 => StandardSetSizeRelations.API.signature sat .add
  | .p285 => SetAPI.signature sat .contains
  | .p286 => StandardSetSizeRelations.API.signature sat .difference
  | .p287 => SetAPI.signature sat .empty
  | .p288 => StandardCollectionPrecision.signature sat false true
  | .p289 => StandardSetSizeRelations.API.signature sat .intersection
  | .p290 => StandardSetSizeRelations.API.signature sat .remove
  | .p291 => StandardSetSizeRelations.API.signature sat .size
  | .p292 => StandardCollectionPrecision.signature sat false false
  | .p293 => StandardSetSizeRelations.API.signature sat .union
  | row => row.signature

/-- 署名の許容が制約の判定を読む29行。 -/
def Primitive.readsSat : Primitive → Bool
  | .p076 | .p461 | .p109 | .p110 | .p257 | .p258 | .p259 | .p266 | .p268 | .p269 | .p270 | .p271 | .p272 | .p273
  | .p274 | .p275 | .p276 | .p277 | .p278 | .p284 | .p285 | .p286 | .p287 | .p288 | .p289 | .p290 | .p291
  | .p292 | .p293 => true
  | _ => false

theorem Primitive.signatureWith_of_not_readsSat {row : Primitive} (h : row.readsSat = false)
    (sat : List TParam → Ty → TParam → Prop) : row.signatureWith sat = row.signature := by
  cases row <;> first | rfl | (exfalso; revert h; decide)

/-- 合成表の制約の判定で作った署名は、合成表の署名である。 -/
theorem Primitive.signatureWith_base (row : Primitive) : row.signatureWith signatureBase.sat = row.signature := by
  cases row <;> rfl

/-- 鍵の符号化に構成子の並びを読む22行（精密な Map・Set の変換、%Map.replaceValues と Map.replaceValues、Map・Set の通常の行）。 -/
def Primitive.readsKeys : Primitive → Bool
  | .p076 | .p461 | .p269 | .p270 | .p271 | .p272 | .p273 | .p274 | .p275 | .p276 | .p277 | .p278
  | .p284 | .p285 | .p286 | .p287 | .p288 | .p289 | .p290 | .p291 | .p292 | .p293 => true
  | _ => false

/-- 精密なコレクションの行の δ を、構成子の並び cs で作る。 -/
def precisionDelta (cs : List ConName) (name : PrimName) (ts : List Ty) (es : List Eff) (rs : List RangeExpr)
    (ws : List Val) : Option Outcome :=
  if name = "%Map.replaceValues" ∨ name = "Map.replaceValues" then
    StandardMapReplaceValues.delta cs "%Map.replaceValues" ts es rs ws
  else if name = "Map.fromList" ∨ name = "Map.toList" then StandardCollections.mapDelta cs name ts es rs ws
  else StandardCollections.setDelta cs name ts es rs ws

/-- Map・Set の通常の行の δ を、構成子の並び cs で作る。 -/
def collectionDelta (cs : List ConName) (name : PrimName) (ts : List Ty) (es : List Eff) (rs : List RangeExpr)
    (ws : List Val) : Option Outcome :=
  if name.startsWith "Map." then StandardCollections.mapDelta cs name ts es rs ws
  else StandardCollections.setDelta cs name ts es rs ws

/-- 行の δ を、鍵の符号化が読む構成子の並び cs で作る。鍵を読む22行だけが cs に依る。 -/
def Primitive.deltaWith (cs : List ConName) (row : Primitive) :
    PrimName → List Ty → List Eff → List RangeExpr → List Val → Option Outcome :=
  match row with
  | .p076 | .p461 | .p271 | .p277 | .p288 | .p292 => precisionDelta cs
  | .p269 | .p270 | .p272 | .p273 | .p274 | .p275 | .p276 | .p278
  | .p284 | .p285 | .p286 | .p287 | .p289 | .p290 | .p291 | .p293 => collectionDelta cs
  | row => row.provider.delta

/-- 合成プログラムの構成子の並びで作った δ は、合成表の行の δ である。 -/
theorem Primitive.deltaWith_base (row : Primitive) : row.deltaWith constructorNames = row.provider.delta := by
  cases row <;> rfl

theorem Primitive.deltaWith_of_not_readsKeys {row : Primitive} (h : row.readsKeys = false) (cs : List ConName) :
    row.deltaWith cs = row.provider.delta := by
  cases row <;> first | rfl | (exfalso; revert h; decide)

/-- 制約の判定 sat で署名を作り、構成子の並び cs で鍵を読む δ を作った合成表。IO 応答・効果の表は合成表のもの
である。 -/
def baseBuiltinsFor (sat : List TParam → Ty → TParam → Prop) (cs : List ConName) : Builtins := {signatureBase with
  sat := sat
  sig := fun b => (primitive b).map (Primitive.signatureWith sat)
  delta := fun b => (primitive b).elim (fun _ _ _ _ => none) (fun row => row.deltaWith cs b)
  ioResponse := ioResponse
  effects := effects}

theorem baseBuiltinsFor_base : baseBuiltinsFor signatureBase.sat constructorNames = baseBuiltins := by
  have hs : (fun b => (primitive b).map (Primitive.signatureWith signatureBase.sat)) = signature := by
    funext b
    simp only [signature]
    congr 1
    funext row
    exact Primitive.signatureWith_base row
  have hd : (fun b => (primitive b).elim (fun _ _ _ _ => none) (fun row => row.deltaWith constructorNames b)) =
      delta := by
    funext b ts es rs ws
    simp only [delta]
    cases primitive b with
    | none => rfl
    | some row => simp [Primitive.deltaWith_base]
  simp only [baseBuiltinsFor, baseBuiltins, hs, hd]

/-- 行の名前の lookup・δ・IO 応答が、表の制約の判定で作った合成表の行と一致する表。 -/
class RowLookup (B : Builtins) : Prop where
  sig : ∀ row : Primitive, B.sig row.name = some (row.signatureWith B.sat)
  valKind : B.valKind = signatureBase.valKind
  valContent : B.valContent = signatureBase.valContent
  admitsR : B.admitsR = signatureBase.admitsR
  delta : ∀ row : Primitive, row.readsKeys = false → B.delta row.name = row.provider.delta row.name
  io : ∀ (row : Primitive) ts es ws out obs,
    B.ioResponse row.name ts es ws out obs ↔ row.provider.ioResponse row.name ts es ws out obs

/-- 表の lookup は、台帳の行の名前でだけ署名を持つ。 -/
theorem primitive_name {b : PrimName} {row : Primitive} (h : primitive b = some row) : b = row.name := by
  have hs : signature b = some row.signature := by simp [signature, h]
  obtain ⟨row', _, hn, _⟩ := lookup_primitive hs
  have := (primitive_lookup row').symm.trans (hn ▸ h)
  cases Option.some.inj this
  exact hn

theorem RowLookup.sig_primitive {B : Builtins} [RowLookup B] {n : PrimName} {row : Primitive}
    (h : primitive n = some row) : B.sig n = some (row.signatureWith B.sat) := by
  rw [primitive_name h]; exact RowLookup.sig row

theorem RowLookup.sig_with {B : Builtins} [RowLookup B] {n : PrimName} {s : PrimSig} (row : Primitive)
    (h : primitive n = some row) (hs : row.signatureWith B.sat = s) : B.sig n = some s := by
  rw [RowLookup.sig_primitive h, hs]

/-- 制約を読まない行の名前では、表の署名は合成表の署名である。 -/
theorem RowLookup.sig_eq {B : Builtins} [RowLookup B] {n : PrimName} {s : PrimSig}
    (h : signature n = some s) (hr : (primitive n).map Primitive.readsSat = some false) : B.sig n = some s := by
  obtain ⟨row, hrow, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [hrow] at hr
  rw [RowLookup.sig_primitive hrow, Primitive.signatureWith_of_not_readsSat (Option.some.inj hr)]

instance RowLookup.builtins (P : Program) : RowLookup (builtins P) where
  valKind := rfl
  valContent := rfl
  admitsR := rfl
  sig row := by
    show signature row.name = some (row.signatureWith signatureBase.sat)
    rw [Primitive.signatureWith_base]
    simp only [signature, primitive_lookup, Option.map_some]
  delta row _ := by
    funext ts es rs ws
    show (primitive row.name).bind (fun r => r.provider.delta row.name ts es rs ws) = _
    rw [primitive_lookup]
    rfl
  io row ts es ws out obs := by
    show (∃ r, primitive row.name = some r ∧ r.provider.ioResponse row.name ts es ws out obs) ↔ _
    rw [primitive_lookup]
    simp

/-! ## 共有の宣言 -/

set_option maxRecDepth 4096 in
private theorem constructorNames_nodup : (constructors.map Prod.fst).Nodup := by decide

/-- 合成プログラムは、範囲付きのHTTPのモデルが読むResult・ScopeError・Pair・要求・要求の誤り・応答を、
同じ構成子とarityで宣言する。 -/
theorem http_declarations (externals : List (ExternalKey × ExternalDecl)) :
    ScopeDeclarations.HasHttp (program externals) := by
  have keys := constructorNames_nodup
  have lookup_of_mem : ∀ {c cd}, (c, cd) ∈ constructors → (program externals).cons c = some cd := by
    intro c cd h
    change constructors.lookup c = some cd
    revert h keys
    generalize constructors = xs
    intro keys h
    induction xs with
    | nil => cases h
    | cons x xs ih =>
      rcases x with ⟨k', v'⟩
      simp only [List.map_cons, List.nodup_cons] at keys
      simp only [List.lookup]
      rcases List.mem_cons.mp h with eq | mem
      · cases eq; simp
      · have ne : c ≠ k' := by
          intro eq; subst eq
          exact keys.1 (List.mem_map.mpr ⟨(c, cd), mem, rfl⟩)
        have hb : (c == k') = false := by simpa using ne
        rw [hb]
        exact ih keys.2 mem
  have arity : ∀ d ∈ ScopeDeclarations.http, (program externals).DataArity d.name d.ntys := by
    intro d hd
    refine ⟨?_, ?_⟩
    · rcases ScopeDeclarations.mem_http hd with hd | rfl | hd
      · simp only [ScopeDeclarations.base, ScopeDeclarations.file, List.cons_append, List.nil_append,
          List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨"Result.Ok", _, rfl, rfl⟩
        · exact ⟨"Scope.ScopeError.InvalidPattern", _, rfl, rfl⟩
        · exact ⟨"Pair.Pair", _, rfl, rfl⟩
        · exact ⟨"Http.ClientRequest", _, rfl, rfl⟩
        · exact ⟨"Http.RequestCheckError.InvalidUrl", _, rfl, rfl⟩
        · exact ⟨"Http.Response", _, rfl, rfl⟩
      · exact ⟨"Option.Some", _, rfl, rfl⟩
      · obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hd
        have ne : D.constructors.length ≠ 0 :=
          (show ∀ D ∈ ScopePublic.declarations, D.constructors.length ≠ 0 by decide) D hD
        obtain ⟨e, rest, he⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (Nat.pos_of_ne_zero ne))
        refine ⟨e.1, _, lookup_of_mem (List.mem_flatMap.mpr ⟨ScopeDeclarations.publicDecl D,
          publicDeclaration_mem (List.mem_map_of_mem hD), List.mem_map.mpr ⟨(e.1, e.2.map ScopePublic.PublicTy.ty),
            by simp [ScopeDeclarations.publicDecl, he], rfl⟩⟩), rfl⟩
    · intro c cd lookup owner
      change constructors.lookup c = some cd at lookup
      obtain ⟨before, after, eq, _⟩ := List.lookup_eq_some_iff.mp lookup
      have mem : (c, cd) ∈ constructors := by rw [eq]; exact List.mem_append_right _ List.mem_cons_self
      obtain ⟨decl, member, entry⟩ := List.mem_flatMap.mp mem
      obtain ⟨field, _, same⟩ := List.mem_map.mp entry
      cases same
      have all : ∀ d ∈ ScopeDeclarations.http, ∀ decl ∈ declarations, decl.name = d.name →
          decl.ntys = d.ntys := by decide
      exact all d hd decl member owner
  intro d hd
  refine ⟨arity d hd, ?_⟩
  rcases ScopeDeclarations.mem_http hd with hd | rfl | hd
  · simp only [ScopeDeclarations.base, ScopeDeclarations.file, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      intro c hc
      simp only [StandardKeyTyping.DataDecl.entries, ScopeDeclarations.result, ScopeDeclarations.scopeError,
        ScopeDeclarations.pair, ScopeDeclarations.clientRequest, ScopeDeclarations.requestCheckError, ScopeDeclarations.response,
        List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hc
      repeat' (rcases hc with rfl | hc)
      all_goals first | rfl | (subst hc; rfl)
  · intro c hc
    simp only [ScopeDeclarations.option, StandardKeyTyping.DataDecl.entries, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> rfl
  · intro c hc
    exact lookup_of_mem (List.mem_flatMap.mpr ⟨d, publicDeclaration_mem hd, hc⟩)

/-- 合成プログラムは明示的な検査の誤りと標準 Result を宣言する。 -/
theorem check_declarations (externals : List (ExternalKey × ExternalDecl)) :
    RefinementCheck.Declarations (program externals) := by
  refine ⟨(http_declarations externals).file,rfl,⟨⟨"Refinement.CheckError",_,rfl,rfl⟩,?_⟩⟩
  intro c cd hc owner
  have mem : (c,cd) ∈ constructors := by
    change constructors.lookup c = some cd at hc
    obtain ⟨before,after,he,_⟩ := List.lookup_eq_some_iff.mp hc
    rw [he]; exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨decl,hd,entry⟩ := List.mem_flatMap.mp mem
  obtain ⟨field,_,he⟩ := List.mem_map.mp entry
  cases he
  have all : ∀ d ∈ declarations, d.name = "Refinement.CheckError" → d.ntys = 0 := by decide
  exact all decl hd owner

/-- 合成プログラムはDecimalの応答が読むOptionと丸めの五方式を宣言し、丸め方式のデータ名を持つ
構成子は五つの方式に限る。 -/
theorem rounding_declarations (externals : List (ExternalKey × ExternalDecl)) :
    StandardDecimalResponse.Declarations (program externals) := by
  have options := option_declarations externals
  refine ⟨options.some_decl, options.none_decl, options.arity, ?_⟩
  intro c cd lookup owner
  change constructors.lookup c = some cd at lookup
  obtain ⟨before, after, eq, _⟩ := List.lookup_eq_some_iff.mp lookup
  have mem : (c, cd) ∈ constructors := by rw [eq]; exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨decl, member, entry⟩ := List.mem_flatMap.mp mem
  obtain ⟨field, inside, same⟩ := List.mem_map.mp entry
  cases same
  have row : decl ∈ declarations.filter (fun d => d.name == "RoundingMode") :=
    List.mem_filter.mpr ⟨member, by simpa only [beq_iff_eq] using owner⟩
  change decl ∈ [roundingMode] at row
  cases List.mem_singleton.mp row
  simp only [roundingMode, StandardStatic.roundingModeRow, StandardStatic.DataRow.summaryDecl,
    StandardStatic.constructor, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl
  · exact ⟨rfl, .halfToEven, rfl⟩
  · exact ⟨rfl, .halfAwayFromZero, rfl⟩
  · exact ⟨rfl, .towardZero, rfl⟩
  · exact ⟨rfl, .towardNegativeInfinity, rfl⟩
  · exact ⟨rfl, .towardPositiveInfinity, rfl⟩

/-- 宣言の供給は任意の外部宣言の表で成り立つ。ファイルの表もHTTPの表と同じResultと誤りを使う。 -/
example (externals : List (ExternalKey × ExternalDecl)) :
    ScopeDeclarations.HasFile (program externals) ∧
      (program externals).DataArity "Pair" 2 ∧ (program externals).DataArity "Result" 2 ∧
      (program externals).cons "RoundingMode.TowardZero" = some ⟨"RoundingMode", 0, []⟩ :=
  ⟨(http_declarations externals).file,
    ((http_declarations externals) ScopeDeclarations.pair (by simp [ScopeDeclarations.http])).1,
    ((http_declarations externals) ScopeDeclarations.result (by simp [ScopeDeclarations.http,
      ScopeDeclarations.file])).1, rfl⟩


set_option maxRecDepth 4096 in
/-- 合成プログラムの宣言表は、合成表の制約の判定と同じ要約を持つ。 -/
def table (externals : List (ExternalKey × ExternalDecl)) :
    StandardKeyTyping.Table (program externals) (builtins (program externals)) :=
  ⟨declarations, constructorNames_nodup, by decide, rfl, by decide, fun _ _ _ => Iff.rfl⟩

/-- 合成プログラムの構成子のlookupの結果は、合成プログラムの構成子の並びに入る。 -/
theorem cons_mem {externals c cd} (h : (program externals).cons c = some cd) :
    (c, cd) ∈ constructors := by
  change constructors.lookup c = some cd at h
  obtain ⟨before, after, eq, _⟩ := List.lookup_eq_some_iff.mp h
  rw [eq]
  exact List.mem_append_right _ List.mem_cons_self

/-- 成功した metadata の lookup は正規列に含まれる。 -/
theorem metadata_mem {externals d info} (h : (program externals).dataInfo d = some info) :
    (d, info) ∈ metadata := by
  change metadata.lookup d = some info at h
  obtain ⟨before, after, eq, _⟩ := List.lookup_eq_some_iff.mp h
  rw [eq]
  exact List.mem_append_right _ List.mem_cons_self

/-- 所属する構成子を持つ標準型にも、同じ正規列から metadata を登録する。 -/
theorem metadata_of_hasData {externals d} (h : (program externals).HasData d) :
    (metadata.lookup d).isSome := by
  rcases h with ⟨c, cd, found, owner⟩ | h
  · obtain ⟨decl, member, hc⟩ := List.mem_flatMap.mp (cons_mem found)
    obtain ⟨ctor, _, shape⟩ := List.mem_map.mp hc
    cases shape
    obtain ⟨⟨key, row⟩, hr, rfl⟩ := List.mem_map.mp member
    have same : key = d := owner
    exact List.lookup_isSome_iff.mpr ⟨(key, row.metadata),
      List.mem_map_of_mem hr, beq_iff_eq.mpr same.symm⟩
  · exact h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
/-- 標準の欄に現れる効果は空であり、行変数も範囲変数も参照しない。 -/
theorem constructor_fields (atoms : List Atom) :
    ∀ row ∈ constructors, ∀ a ∈ row.2.args,
      a.Support (· ∈ atoms) ∧ a.RowsIn (· < 0) ∧ a.RangesScoped 0 := by
  simp [constructors, declarations, dataRows,
    StandardStatic.dataRows, StandardStatic.roundingModeRow, StandardStatic.byteOrderRow,
    StandardStatic.checkErrorRow, StandardStatic.resultRow, StandardStatic.DataRow.summaryDecl,
    StandardStatic.constructor, StandardStatic.record, StandardKeyTyping.DataDecl.entries,
    Ty.Support,
    Ty.SupportList, Ty.RowsIn, Ty.RowsInList, Ty.RangesScoped, rangesScopedTypes,
    Eff.empty, Eff.Support, Eff.RowsIn, Eff.RangesScoped, RangeIx.WF]

private def varianceInput : Surface.CheckFormation.Input :=
  ⟨[], (fun d => (constructors.filter (fun row => row.2.data == d)).map Prod.fst), [], .runtime⟩

private theorem varianceInput_sound (externals : List (ExternalKey × ExternalDecl)) :
    varianceInput.Sound (program externals) where
  ctors _ _ h := List.mem_map_of_mem (f := Prod.fst) (constructor_mem_for (cons_mem h) rfl)
  fields _ _ h := Ty.SupportList.iff.mpr fun a ha => (constructor_fields [] _ (cons_mem h) a ha).1

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
/-- 標準 data の変性は、標準と利用者の宣言に使う同じ有限検査を満たす。 -/
theorem variance_valid (externals : List (ExternalKey × ExternalDecl)) :
    (program externals).VarianceValid :=
  Surface.CheckVariance.check_sound (varianceInput_sound externals)
    (fun d info h => List.mem_map_of_mem (f := Prod.fst) (metadata_mem h))
    (fun c cd h => List.mem_map_of_mem (f := Prod.fst) (cons_mem h)) (by rfl)

/-- 合成プログラムはMapとSetの応答が読むPairとOptionの宣言を持つ。 -/
theorem map_set_declarations (externals : List (ExternalKey × ExternalDecl)) :
    StandardCollections.MapSetDeclarations (program externals) := by
  have http := http_declarations externals
  have options := option_declarations externals
  have pair : (program externals).DataArity "Pair" 2 :=
    (http ScopeDeclarations.pair (by simp [ScopeDeclarations.http])).1
  refine ⟨rfl, pair, ?_, options.some_decl, options.none_decl, options.arity⟩
  intro c cd h owner
  have hc := constructor_mem_for (cons_mem h) owner
  change (c, cd) ∈ [("Pair.Pair", ⟨"Pair", 2, [.tvar 0, .tvar 1]⟩)] at hc
  exact congrArg Prod.fst (List.mem_singleton.mp hc)

/-- 行の証明が読むプログラムの共有の宣言と、写像の鍵の宣言表・変性の検査。 -/
class RowEnv (P : Program) (B : Builtins) extends RowLookup B where
  options : StandardActualListBodies.ListOptionDeclarations P
  http : ScopeDeclarations.HasHttp P
  check : RefinementCheck.Declarations P
  rounding : StandardDecimalResponse.Declarations P
  mapSet : StandardCollections.MapSetDeclarations P
  keys : StandardKeyTyping.Table P B
  valid : P.VarianceValid
  /-- 篩の論理の定義の表は空である。 -/
  logic : P.logic = []
  /-- 鍵を読む行の δ は、宣言表の構成子の並びで作った δ である。 -/
  keyDelta : ∀ row : Primitive, B.delta row.name =
    row.deltaWith ((keys.declarations.flatMap StandardKeyTyping.DataDecl.entries).map Prod.fst) row.name

instance RowEnv.base (externals : List (ExternalKey × ExternalDecl)) :
    RowEnv (program externals) (builtins (program externals)) where
  options := option_declarations externals
  http := http_declarations externals
  check := check_declarations externals
  rounding := rounding_declarations externals
  mapSet := map_set_declarations externals
  keys := table externals
  valid := variance_valid externals
  logic := rfl
  keyDelta row := by
    funext ts es rs ws
    show (primitive row.name).bind (fun r => r.provider.delta row.name ts es rs ws) = _
    rw [primitive_lookup, Option.bind_some]
    exact (congrFun (congrFun (congrFun (congrFun (congrFun (Primitive.deltaWith_base row) row.name) ts) es) rs) ws).symm

/-- 合成プログラムの本体の型付けが読む環境。行の環境に加え、プログラムが合成プログラムの宣言を同じ値で持つ。 -/
class BodyEnv (externals : outParam (List (ExternalKey × ExternalDecl))) (P : Program) (B : outParam Builtins)
    extends RowEnv P B where
  extends_ : Program.Extends (program externals) P

instance BodyEnv.base (externals : List (ExternalKey × ExternalDecl)) :
    BodyEnv externals (program externals) (builtins (program externals)) where
  toRowEnv := RowEnv.base externals
  extends_ := Program.Extends.refl _

/-- 行の環境の表の制約の判定は、宣言表の要約による制約の骨格の判定である。 -/
theorem RowEnv.sat_eq {P : Program} {B : Builtins} [env : RowEnv P B] :
    B.sat = ModelConstraints.sat (Benitoite.Release.dataSummaries
      (env.keys.declarations.map StandardKeyTyping.DataDecl.summaryInput)) := by
  funext C a p
  exact propext (env.keys.sat_eq C a p)

theorem RowEnv.sat_empty {P : Program} {B : Builtins} [RowEnv P B] (C : List TParam) (a : Ty) : B.sat C a {} := by
  rw [RowEnv.sat_eq (P := P)]; exact ModelConstraints.sat_unconstrained _ _ _

end
end Benitoite.Release.Refinement.StandardModel
