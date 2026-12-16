import Benitoite.Release.Refinement.Surface.CheckArguments
import Benitoite.Release.Refinement.StandardOperatorPrecision
import Benitoite.Release.Refinement.StandardEqualityPrecision
import Benitoite.Release.Refinement.StandardDivModPrecision

namespace Benitoite.Release.Refinement.Surface.OperatorPrecisionSupport

/-- 精密な署名は効果原子を追加しない。どの有限原子一覧でも支持される。 -/
theorem signature (atoms : List Atom) (entry : StandardOperatorPrecision.Entry) :
    CheckArguments.SignatureSupport atoms entry.signature.params entry.signature.ret entry.signature.eff entry.signature.tel := by
  cases unary : entry.unary <;>
    simp [CheckArguments.SignatureSupport,StandardOperatorPrecision.Entry.signature,
      StandardOperatorArguments.signature,StandardOperatorPrecision.Entry.result,unary,
      PrimSig.tel,signatureTel,Ty.Support,Ty.SupportList,Tel.Support,Eff.Support,Eff.empty]

/-- スカラーの等号と不等号の精密な署名も効果原子を追加しない。 -/
theorem equality (atoms : List Atom) (entry : StandardEqualityPrecision.Entry) :
    CheckArguments.SignatureSupport atoms entry.signature.params entry.signature.ret entry.signature.eff entry.signature.tel := by
  simp [CheckArguments.SignatureSupport,StandardEqualityPrecision.Entry.signature,
    StandardEqualityPrecision.Entry.result,PrimSig.tel,signatureTel,Ty.Support,Ty.SupportList,Tel.Support,
    Eff.Support,Eff.empty]

/-- 整数の商と余りの精密な署名も効果原子を追加しない。 -/
theorem divMod (atoms : List Atom) (entry : StandardDivModPrecision.Entry) :
    CheckArguments.SignatureSupport atoms entry.signature.params entry.signature.ret entry.signature.eff entry.signature.tel := by
  simp [CheckArguments.SignatureSupport,StandardDivModPrecision.Entry.signature,
    StandardDivModPrecision.Entry.result,StandardDivModPrecision.Entry.predicate,
    StandardDivModPrecision.Entry.app,StandardDivModPrecision.logicSig,PrimSig.tel,signatureTel,
    Ty.Support,Ty.SupportList,Tel.Support,Eff.Support,Eff.empty]

end Benitoite.Release.Refinement.Surface.OperatorPrecisionSupport
