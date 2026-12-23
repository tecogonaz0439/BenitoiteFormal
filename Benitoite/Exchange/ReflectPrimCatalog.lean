import Benitoite.Exchange.CompletionAgreement
import Benitoite.Release.Refinement.Surface.ReflectPrimSignatures

/-! # 交換の組込みの表と、本体の写しの組込みの結果の sort

正規名の準備は、交換の組込みの表の署名を、合成の名前（`StandardModel.nameLists.composed`）では標準の表の署名に
置き換える（`catalogBuiltins`）。本体の写しが扱う組込みの名前（`reflectPrimResultSlots`）は全て合成の名前なので、
置き換えた表は、交換の表の中身によらず、写しの結果の sort と同じ sort の結果の型を持つ。 -/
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

end Benitoite.Exchange.CompletionAgreement
