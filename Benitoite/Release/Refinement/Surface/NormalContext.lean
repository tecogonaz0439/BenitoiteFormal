import Benitoite.Release.Refinement.ContextNormEq
import Benitoite.Release.Refinement.ContextNormTransport

/-! # 正規化した束縛型から元の文脈への型付けの移送

核側の移送を、既存の表層の名前と言明で参照する。
-/
namespace Benitoite.Release.Refinement.Surface.NormalContext
noncomputable section

theorem comp {P B store Q C Γ Δ Φ R m a e L}
    (h : HasTypeCQ P B store Q C Γ Φ R m a e L)
    (hA : Builtins.ValueAssumptions P B) (hw : store.WF)
    (hn : Γ.NormEq Δ)
    (hΓ : ∀ (i : Nat) (a : Ty), Γ[i]? = some (some a) → a.norm = a)
    (hΔ : ∀ (i : Nat) (a : Ty), Δ[i]? = some (some a) →
      a.Ordinary ∨ (∃ b t e, a = .cont b t e) ∨ a.norm = a) :
    HasTypeCQ P B store Q C Δ Φ R m a e L :=
  ContextNormTransport.comp h hA hw hn hΓ hΔ

theorem clause_shape {sg : OpSig} (hw : sg.WF) {Γ : Ctx}
    (hn : ∀ (i : Nat) (a : Ty), Γ[i]? = some (some a) → a.norm = a) (t : Ty) (e : Eff) :
    ∀ (i : Nat) (a : Ty), (sg.context Γ t e)[i]? = some (some a) →
      a.Ordinary ∨ (∃ b t e, a = .cont b t e) ∨ a.norm = a :=
  ContextNormTransport.clause_shape hw hn t e

end
end Benitoite.Release.Refinement.Surface.NormalContext
