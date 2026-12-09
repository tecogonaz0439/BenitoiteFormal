import Benitoite.Release.Refinement.RangeResponse
import Benitoite.Release.Refinement.BuiltinResponse

/-! # 実装の返却値の範囲閉性を表す補助の述語

Core の必須条件にはせず、実際の関数・関係について各行を検査するための強い補助仕様として使う。
-/
namespace Benitoite.Release.Refinement

/-- 型・行・実引数が範囲について閉じているときの、実 δ 関数の返却値。 -/
def DeltaRangesClosed
    (δ : PrimName → List Ty → List Eff → List RangeExpr → List Val → Option Outcome) : Prop :=
  ∀ b ts es rs ws out, (∀ t ∈ ts, t.RangesScoped 0) →
    (∀ e ∈ es, Eff.RangesScoped 0 e) → Val.RangesScopedList 0 ws →
    δ b ts es rs ws = some out → out.RangesClosed

/-- 型・行・実引数が範囲について閉じているときの、実 IO 関係の返却値。 -/
def IORangesClosed
    (io : PrimName → List Ty → List Eff → List Val → Outcome → List Scope.Domain.Target → Prop) : Prop :=
  ∀ b ts es ws out obs, (∀ t ∈ ts, t.RangesScoped 0) →
    (∀ e ∈ es, Eff.RangesScoped 0 e) → Val.RangesScopedList 0 ws →
    io b ts es ws out obs → out.RangesClosed

/-- 有限な部分表から最初に選んだ実応答の閉性。評価関数自体は展開しない。 -/
theorem outcomeRanges_of_findSome {α : Type} (items : List α) (f : α → Option Outcome)
    (hf : ∀ x out, f x = some out → out.RangesClosed) {out : Outcome}
    (h : items.findSome? f = some out) : out.RangesClosed := by
  induction items with
  | nil => simp [List.findSome?] at h
  | cons x xs ih =>
    simp only [List.findSome?] at h
    cases hx : f x with
    | none =>
      simp only [hx] at h
      exact ih h
    | some result =>
      simp only [hx,Option.some.injEq] at h
      subst out
      exact hf x result hx

/-- 実関数の強い補助仕様から、登録済みの型付き入力に限定した Core の条件を供給する。 -/
theorem Builtins.NormalRangeAssumptions.of_raw {P B}
    (hδ : DeltaRangesClosed B.delta) (hio : IORangesClosed B.ioResponse) :
    Builtins.NormalRangeAssumptions P B where
  delta_ranges := by
    intro Ψ b sg ts es rs ws a e v _ _ args hw reply
    exact hδ b ts es rs ws (.val v) args.signature.typeRanges args.signature.rowRanges hw reply
  io_ranges := by
    intro Ψ b sg ts es rs ws a e v obs _ _ args hw reply
    exact hio b ts es ws (.val v) obs args.signature.typeRanges args.signature.rowRanges hw reply

end Benitoite.Release.Refinement
