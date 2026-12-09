import Benitoite.Release.Refinement.Surface.CheckArguments
import Benitoite.Release.Refinement.StandardOperatorPrecision

namespace Benitoite.Release.Refinement.Surface.OperatorPrecisionSupport

/-- 精密な署名は効果原子を追加しない。どの有限原子一覧でも支持される。 -/
theorem signature (atoms : List Atom) (entry : StandardOperatorPrecision.Entry) :
    CheckArguments.SignatureSupport atoms entry.signature.params entry.signature.ret entry.signature.eff entry.signature.tel := by
  cases unary : entry.unary <;>
    simp [CheckArguments.SignatureSupport,StandardOperatorPrecision.Entry.signature,
      StandardOperatorArguments.signature,StandardOperatorPrecision.Entry.result,unary,
      PrimSig.tel,signatureTel,Ty.Support,Ty.SupportList,Tel.Support,Eff.Support,Eff.empty]

end Benitoite.Release.Refinement.Surface.OperatorPrecisionSupport
