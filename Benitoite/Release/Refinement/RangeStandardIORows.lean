import Benitoite.Release.Refinement.RangeModelIOResponses
import Benitoite.Release.Refinement.StandardModelIORows

/-! # 標準モデルの全 IO 行の実応答の範囲閉性

行の出典の IO 関係をそのまま読む。入力の型付けとは独立に、実際に構築された応答の範囲閉性を示す。
-/
namespace Benitoite.Release.Refinement.StandardModel
noncomputable section

/-- 全459行の出典の IO 応答は、値の注釈も含めて範囲閉である。 -/
theorem Primitive.provider_ioResponse_rangesClosed (row : Primitive) {b ts es ws out obs}
    (h : row.provider.ioResponse b ts es ws out obs) : out.RangesClosed := by
  cases row <;> first
    | exact ModelTargets.ioResponse_rangesClosed h
    | exact ModelHttp.ioResponse_rangesClosed h
    | exact False.elim h

/-- 合成関係は選択した出典の応答だけを含むため、その返却値は範囲閉である。 -/
theorem ioResponse_rangesClosed {b ts es ws out obs}
    (h : ioResponse b ts es ws out obs) : out.RangesClosed := by
  obtain ⟨row, _, response⟩ := h
  exact row.provider_ioResponse_rangesClosed response

/-- 生の合成 IO 関係は、型付けを前提とする条件より強い範囲閉性を持つ。 -/
theorem io_rangesClosed : IORangesClosed ioResponse := by
  intro b ts es ws out obs _ _ _ response
  exact ioResponse_rangesClosed response

/-- 外部モデルによる拡張は通常の IO 関係を変えない。 -/
theorem builtins_ioResponse_rangesClosed (P : Program) {b ts es ws out obs}
    (h : (builtins P).ioResponse b ts es ws out obs) : out.RangesClosed :=
  ioResponse_rangesClosed h

/-- 標準モデルの実 IO 関係に対する強い補助仕様。 -/
theorem builtins_io_rangesClosed (P : Program) : IORangesClosed (builtins P).ioResponse := by
  intro b ts es ws out obs _ _ _ response
  exact builtins_ioResponse_rangesClosed P response

end
end Benitoite.Release.Refinement.StandardModel
