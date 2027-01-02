import Benitoite.Release.Refinement.CoreScope
import Benitoite.Release.Refinement.Transport
import Benitoite.Release.Refinement.ClosedClaimsBind

/-! # 核の照会の範囲と置換の行き先

閉じた部分の範囲の照会を、置換の行き先へ移す。`Transport` は変えず、その事実の欄（空の範囲の照会）は
`Entails.ofEmpty` で持ち上げる。
-/

namespace Benitoite.Release.Refinement

/-- 閉じた部分の範囲の照会を、置換の行き先へ移す（`Transport` は変えない。事実は空の表から移す）。 -/
theorem Transport.entails_closed {L : LogicDefs} {θ Γ Φ Δ Ξ p} {A : ResultScope} (ht : Transport θ Γ Φ Δ Ξ)
    (h : Entails L A.closedPart Γ.sortTable (Γ.facts ++ Φ) p) :
    Entails L (A.rawBind θ).closedPart Δ.sortTable (Δ.facts ++ Ξ) (predBind θ.values p) := by
  apply (h.rawBindClosed θ ht.allSigs ht.values.sortPreserving).cut
  intro q hq
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
  exact Entails.ofEmpty (ht.facts r hr)

end Benitoite.Release.Refinement
