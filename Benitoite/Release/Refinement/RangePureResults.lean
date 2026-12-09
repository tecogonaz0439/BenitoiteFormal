import Benitoite.Release.Refinement.StandardPureResults
import Benitoite.Release.Refinement.RangeResponse
import Benitoite.Release.Refinement.RangeScopeBasic

/-! # 純粋な標準応答の共通符号化による範囲閉性 -/
namespace Benitoite.Release.Refinement.StandardPureResults
noncomputable section

/-- 共通の返却形式が保存する型注釈に自由な範囲変数はない。 -/
theorem Kind.type_rangesScoped (k : Kind) : k.type.RangesScoped 0 := by
  induction k with
  | list k ih => exact ih
  | option k ih => exact ⟨ih, trivial⟩
  | _ => trivial

/-- 共通符号化は、入れ子のリストと Option の保持値も範囲について閉じる。 -/
theorem Kind.encode_rangesScoped (k : Kind) (value : k.Payload) :
    (k.encode value).RangesScoped 0 := by
  induction k with
  | list k ih =>
    change Val.RangesScopedList 0 (value.map k.encode)
    induction value with
    | nil => trivial
    | cons x xs tail => exact ⟨ih x, tail⟩
  | option k ih =>
    have types : ∀ a ∈ [k.type], a.RangesScoped 0 := by
      intro a ha
      cases List.mem_singleton.mp ha
      exact k.type_rangesScoped
    cases value with
    | none => exact ⟨types, trivial⟩
    | some x => exact ⟨types, ih x, trivial⟩
  | _ => trivial

/-- 共通の実際の返却関数は、入力値の範囲閉性を仮定せず閉じた応答を返す。 -/
theorem reply_rangesClosed (k : Kind) (value : Except String k.Payload) :
    (reply k value).RangesClosed := by
  cases value with
  | error message => trivial
  | ok value => exact k.encode_rangesScoped value

end
end Benitoite.Release.Refinement.StandardPureResults
