import Benitoite.Release.Refinement.CertificateData

/-!
# 停止の義務の証明書

定義の表 `LogicDefs` の各定義は、停止の義務の記述の列（`LogicDef.obligations`）を持つ。ここでは、その列と同じ
番号で対応する証明書の列を、表と同じ順に持つ（設計書 01-12「Refinement logic and its soundness」）。証明書は
`Certificate` で、その定義（`CertificateData`）は定義の表（`LogicDefs`）を読む。表に証明書を置くと読み込みが
循環するので、証明書を表から分けて置く。証明書が義務を示すことの検査は、ここには置かない。
-/
namespace Benitoite.Release.Refinement

/-- 表の定義ごとに、停止の義務の記述の列と同じ長さの証明書の列を、表と同じ順に持つ。 -/
structure TerminationEvidence (L : LogicDefs) where
  certificates : List (List Certificate)
  aligned : certificates.map List.length = L.map fun d => d.2.obligations.length

/-- `@reflect` の関数の無いプログラムの停止の証拠。 -/
def TerminationEvidence.nil : TerminationEvidence [] := ⟨[], rfl⟩

/-- 証明書の列は、表と同じ数だけある。 -/
theorem TerminationEvidence.length_eq {L : LogicDefs} (E : TerminationEvidence L) :
    E.certificates.length = L.length := by
  have h := congrArg List.length E.aligned
  simpa using h

end Benitoite.Release.Refinement
