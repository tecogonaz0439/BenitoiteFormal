import Benitoite.Exchange.CompletionAgreement
import Benitoite.Release.Refinement.Surface.ReflectPrimSignatures
import Benitoite.Release.Refinement.Surface.ReflectPrimRet

/-! # 交換の組込みの表と、本体の写しの組込みの結果の sort

正規名の準備は、交換の組込みの表の署名を、合成の名前（`StandardModel.nameLists.composed`）では標準の表の署名に
置き換える（`catalogBuiltins`）。本体の写しが扱う組込みの名前（`reflectPrimResultSlots`）は全て合成の名前なので、
置き換えた表は、交換の表の中身によらず、写しの結果の sort と同じ sort の結果の型を持ち、署名の結果の型の形の判定
（`reflectPrimRetOk`）を通る。 -/
namespace Benitoite.Exchange.CompletionAgreement
open Benitoite.Release.Refinement
open Benitoite.Release.Refinement.Surface

set_option maxRecDepth 16384

private theorem slot_of_map {B : Builtins} {b : String} {slot : SortSlot} {s : PrimSig}
    (h : (B.sig b).map (fun s => s.ret.reflectSlot) = some slot) (hs : B.sig b = some s) :
    s.ret.reflectSlot = slot := by
  rw [hs] at h
  simpa using h

/-- 置き換えた表は、写しの扱う全ての名前で、写しの結果の sort と同じ sort の結果の型を持つ。 -/
theorem catalogBuiltins_reflectPrim (S : Benitoite.Release.SummaryTable) (raw : Builtins) :
    ReflectPrimTableAgree (catalogBuiltins S raw) := by
  intro b slot s hb hs
  have hm := ScopeSignatures.lookup_mem hb
  simp only [reflectPrimResultSlots, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  refine slot_of_map ?_ hs
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ <;>
    · simp only [catalogBuiltins]
      split
      · rfl
      · rename_i h
        exact (h (by decide)).elim

/-- 置き換えた表を持つ交換の構成元（`.checkedCustom`）と、その上に接頭辞 `%Predicate.` の名前だけの内部行を重ねた
構成元でも、写しの扱う名前の署名は写しの結果の sort と合う。 -/
theorem catalogBuiltins_reflectPrim_resolved (S : Benitoite.Release.SummaryTable) (raw : Builtins)
    (ranges : Check.RangeAdmission (catalogBuiltins S raw)) (rows : PredicateProjection.Table.Rows)
    (prefixed : rows.all (fun row => row.1.startsWith "%Predicate.") = true) :
    ReflectPrimTableAgree (Check.BuiltinSource.resolved (.checkedCustom (catalogBuiltins S raw) ranges) rows).builtins :=
  ReflectPrimTableAgree.overlay (catalogBuiltins_reflectPrim S raw) prefixed

/-- 写しの扱う名前は、全て合成の名前である。 -/
theorem reflectPrim_composed {b : String} {slot : SortSlot} (hb : reflectPrimResultSlot b = some slot) :
    b ∈ StandardModel.nameLists.composed := by
  have hm := ScopeSignatures.lookup_mem hb
  simp only [reflectPrimResultSlots, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ <;> decide

/-- 静的な完成表（内部行の無いもの）は、合成の名前で、仮定側の欄によらず data の表の合成の署名を引く。 -/
theorem staticBuiltins_sig_composed (A : StaticAssumed) {P : Benitoite.Release.Refinement.Program}
    (T : StandardModel.DataTable P) {name : String}
    (h : name ∈ StandardModel.nameLists.composed) :
    (staticBuiltins A [] T).sig name = T.base.sig name := by
  change (if name ∈ StandardModel.nameLists.composed then T.base.sig name
    else if name ∈ StandardModel.nameLists.assumed then A.sig name else none) = _
  rw [ite_eq_left h]

/-- 静的な完成表（内部行の無いもの）は、写しの扱う全ての名前で、写しの結果の sort と同じ sort の結果の型を持つ。
正規名の準備の検査器の表は、この表と型付けの七射影が一致する。 -/
theorem staticBuiltins_reflectPrim (A : StaticAssumed) {P : Benitoite.Release.Refinement.Program}
    (T : StandardModel.DataTable P) :
    ReflectPrimTableAgree (staticBuiltins A [] T) := by
  intro b slot s hb hs
  have composed := reflectPrim_composed hb
  let S := Benitoite.Release.dataSummaries (T.declarations.map StandardKeyTyping.DataDecl.summaryInput)
  have fields := catalogBuiltins_fields S T.base T rfl
  have same : (staticBuiltins A [] T).sig b = (catalogBuiltins S T.base).sig b := by
    rw [staticBuiltins_sig_composed A T composed, congrFun fields.sig b,
      staticBuiltins_sig_composed _ T composed]
  rw [same] at hs
  exact catalogBuiltins_reflectPrim S T.base b slot s hb hs

/-- 置き換えた表は、写しの扱う全ての名前で、署名の形の判定を通る。 -/
theorem catalogBuiltins_reflectPrimRet (S : Benitoite.Release.SummaryTable) (raw : Builtins) :
    ReflectPrimRetAgree (catalogBuiltins S raw) := by
  intro b slot sg hb hs
  have hm := ScopeSignatures.lookup_mem hb
  simp only [reflectPrimResultSlots, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  have key : ((catalogBuiltins S raw).sig b).map (reflectPrimRetOk b) = some true := by
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ <;>
      · simp only [catalogBuiltins]
        split
        · first | rfl | decide
        · rename_i h
          exact (h (by decide)).elim
  rw [hs] at key
  simpa using key

/-- 静的な完成表（内部行の無いもの）は、写しの扱う全ての名前で、署名の形の判定を通る。 -/
theorem staticBuiltins_reflectPrimRet (A : StaticAssumed) {P : Benitoite.Release.Refinement.Program}
    (T : StandardModel.DataTable P) :
    ReflectPrimRetAgree (staticBuiltins A [] T) := by
  intro b slot s hb hs
  have composed := reflectPrim_composed hb
  let S := Benitoite.Release.dataSummaries (T.declarations.map StandardKeyTyping.DataDecl.summaryInput)
  have fields := catalogBuiltins_fields S T.base T rfl
  have same : (staticBuiltins A [] T).sig b = (catalogBuiltins S T.base).sig b := by
    rw [staticBuiltins_sig_composed A T composed, congrFun fields.sig b,
      staticBuiltins_sig_composed _ T composed]
  rw [same] at hs
  exact catalogBuiltins_reflectPrimRet S T.base b slot s hb hs

/-- 置き換えた表は、写しの扱う全ての名前に署名を持つ。 -/
theorem catalogBuiltins_reflectPrim_sig (S : Benitoite.Release.SummaryTable) (raw : Builtins) {b : String}
    {slot : SortSlot} (hb : reflectPrimResultSlot b = some slot) : ∃ sg, (catalogBuiltins S raw).sig b = some sg := by
  have hm := ScopeSignatures.lookup_mem hb
  simp only [reflectPrimResultSlots, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  have key : ((catalogBuiltins S raw).sig b).isSome = true := by
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ <;>
      · simp only [catalogBuiltins]
        split
        · first | rfl | decide
        · rename_i h
          exact (h (by decide)).elim
  exact Option.isSome_iff_exists.mp key

/-- 静的な完成表（内部行の無いもの）は、写しの扱う全ての名前に署名を持つ。 -/
theorem staticBuiltins_reflectPrim_sig (A : StaticAssumed) {P : Benitoite.Release.Refinement.Program}
    (T : StandardModel.DataTable P) {b : String} {slot : SortSlot} (hb : reflectPrimResultSlot b = some slot) :
    ∃ sg, (staticBuiltins A [] T).sig b = some sg := by
  have composed := reflectPrim_composed hb
  let S := Benitoite.Release.dataSummaries (T.declarations.map StandardKeyTyping.DataDecl.summaryInput)
  have fields := catalogBuiltins_fields S T.base T rfl
  have same : (staticBuiltins A [] T).sig b = (catalogBuiltins S T.base).sig b := by
    rw [staticBuiltins_sig_composed A T composed, congrFun fields.sig b,
      staticBuiltins_sig_composed _ T composed]
  rw [same]
  exact catalogBuiltins_reflectPrim_sig S T.base hb

end Benitoite.Exchange.CompletionAgreement
