import Benitoite.Release.Refinement.ScopedIOResponse
import Benitoite.Release.Refinement.RangeResponse
import Benitoite.Release.Refinement.RangeScopeBasic

/-! # 範囲付き IO の具体的応答の範囲閉性

応答の値と Result の型注釈は具体的に構築されるので、型付けの仮定を追加せず範囲閉性を得る。
-/
namespace Benitoite.Release.Refinement
noncomputable section
namespace ScopedIOResponse

/-- 応答 record は三欄と Pair の型引数も含め、範囲変数を持たない。 -/
theorem HttpResponse.rangesScoped (status : Integer64Value) (headers : List (String × String))
    (body : List Nat) (nr : Nat) : (HttpResponse.value status headers body).RangesScoped nr := by
  have hs : Val.RangesScopedList nr (headers.map HttpResponse.header) := by
    induction headers with
    | nil => trivial
    | cons h hs ih => exact ⟨by simp [HttpResponse.header,Val.RangesScoped,Val.RangesScopedList,Ty.RangesScoped,rangesScopedTypes],ih⟩
  exact ⟨by simp,trivial,hs,trivial,trivial⟩

/-- 成功値は三欄の応答 record も含め、範囲変数を持たない。 -/
theorem Payload.rangesScoped {k v} {nr : Nat} (h : Payload k v) : v.RangesScoped nr := by
  cases h with
  | text | bytes | unit => trivial
  | http status headers body hb => exact HttpResponse.rangesScoped status headers body nr

/-- Result の注釈も含め、具体的な応答は範囲閉である。 -/
theorem Reply.rangesClosed {k out} (h : Reply k out) : out.RangesClosed := by
  cases h with
  | ok payload =>
    have hv := payload.rangesScoped (nr := 0)
    cases k <;>
      simp [Outcome.RangesClosed, ScopeDelta.resultValue, Val.RangesScoped, Val.RangesScopedList,
        ResultKind.type, Ty.RangesScoped, rangesScopedTypes, RangeIx.top, RangeIx.WF, hv]
  | error id =>
    cases k <;>
      simp [Outcome.RangesClosed, ScopeDelta.resultValue, Val.RangesScoped, Val.RangesScopedList,
        ResultKind.type, Ty.RangesScoped, rangesScopedTypes, RangeIx.top, RangeIx.WF]
  | err reason => trivial

/-- 観測対象の条件とは独立に、IO 応答の値は範囲閉である。 -/
theorem ioResponse_rangesClosed {b ts es ws out obs}
    (h : ioResponse b ts es ws out obs) : out.RangesClosed := by
  obtain ⟨op, _, _, _, reply, _⟩ := h
  exact reply.rangesClosed

end ScopedIOResponse
end
end Benitoite.Release.Refinement
