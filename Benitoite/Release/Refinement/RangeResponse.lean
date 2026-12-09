import Benitoite.Release.Refinement.RangeScope

/-! # 正常応答の範囲閉性

失敗・終了には実行用の値がない。正常応答については値の注釈と保持値も検査する。
-/
namespace Benitoite.Release.Refinement

def Outcome.RangesClosed : Outcome → Prop
  | .val v => v.RangesScoped 0
  | .err _ | .exit _ => True

end Benitoite.Release.Refinement
