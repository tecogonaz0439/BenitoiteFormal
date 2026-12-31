import Benitoite.Release.Refinement.ProgramExtensionTransport

/-! # 旧宣言の移送の例

旧宣言の移送の下で、空の文脈の定数の値の型付けを移す例。
-/

namespace Benitoite.Release.Refinement
noncomputable section
variable {P P' : Program}

example {P P' : Program} {B : Builtins}
    (h : P.Extends P') (hf : Program.FreshEffects P P' B) (hwf : P.WellFormed) :
    HasTypeVQ P' B StoreTy.empty Qempty [] [] [] (.const .unit) (.base .unit) :=
  (Program.extends_typing_declared_context h hf hwf).1 _ _ _ _ _ _ _
    (fun i a hi => by cases hi) (.V_Const trivial)

end
end Benitoite.Release.Refinement
