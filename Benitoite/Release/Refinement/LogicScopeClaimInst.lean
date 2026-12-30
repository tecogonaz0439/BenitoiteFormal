import Benitoite.Release.Refinement.LogicScope
import Benitoite.Release.Refinement.ValueExchange
import Benitoite.Release.Refinement.Bind

/-!
# 主張の型の写しを一つの値の代入に畳む

検査の範囲の型の主張 `(t, a)` は、導出の範囲では `Ty.ClaimInst ν a b` の像 `b` で現れる。`Ty.ClaimInst` は、型変数を
動かさない生の代入（`step`）と述語の署名への型の代入（`sigs`）を何度か当てたものである。ここでは、数学の意味が読まない
子（効果、範囲の添字、観測の形だけを読む型の子）を忘れた型 `Ty.mathSkel` の上で、像の型が元の型に合成の値の置換 `ν` を
一度当てた型であることを示す（`Ty.ClaimInst.mathSkel_eq`）。途中の置換の像の環境では読めない変数があっても、合成の
置換は値を持ちうるので、主張の意味は合成の置換で読む。
-/
namespace Benitoite.Release.Refinement

/-- 忘れた型の効果の行。 -/
def Ty.effSkel : Eff := .mk (fun _ => false) []

mutual
  /-- 数学の意味が読まない子を忘れた型。効果と範囲の添字を消し、観測の sort だけを読む型の子を `Bytes` に替える。
  リスト・data の子、型構成子の適用の引数、篩は残す。 -/
  def Ty.mathSkel : Ty → Ty
    | .base b => .base b
    | .opaque o _ => .opaque o (.rvar 0)
    | .data d as => .data d (Ty.mathSkelTys as)
    | .list a => .list a.mathSkel
    | .fn _ _ _ _ => .fn [] [] .bytes Ty.effSkel
    | .tvar i => .tvar i
    | .reference _ => .reference .bytes
    | .lazy _ => .lazy .bytes
    | .cont _ _ _ => .cont .bytes .bytes Ty.effSkel
    | .map _ _ => .map .bytes .bytes
    | .set _ => .set .bytes
    | .bytes => .bytes
    | .dict cl _ => .dict cl .bytes
    | .tapp i as => .tapp i (Ty.mathSkelTys as)
    | .ctor φ => .ctor φ
    | .refined a p => .refined a.mathSkel p
    | .dependentFn _ => .dependentFn (.done .bytes Ty.effSkel)
    | .external id _ => .external id []
    | .scoped o k _ => .scoped o k (.rvar 0)
    | .pathBases => .pathBases
    | .scopePattern k => .scopePattern k
  def Ty.mathSkelTys : List Ty → List Ty
    | [] => []
    | a :: as => a.mathSkel :: Ty.mathSkelTys as
end

mutual
  /-- 型変数を動かさない生の代入は、忘れた型の上では値の生の代入である。 -/
  theorem Ty.mathSkel_rawBind {θ : SubstEnv} (hθ : θ.types = Ty.tvar) :
      (a : Ty) → (a.rawBind θ).mathSkel = a.mathSkel.rawSubstV θ.values
    | .tvar i => by simp only [Ty.rawBind, hθ, Ty.mathSkel, Ty.rawSubstV]
    | .tapp i as => by
      simp only [Ty.rawBind, hθ, rawApply, Ty.mathSkel, Ty.rawSubstV, Ty.mathSkelTys_rawBind hθ as]
    | .refined b p => by simp only [Ty.rawBind, Ty.mathSkel, Ty.rawSubstV, Ty.mathSkel_rawBind hθ b]
    | .list b => by simp only [Ty.rawBind, Ty.mathSkel, Ty.rawSubstV, Ty.mathSkel_rawBind hθ b]
    | .data d as => by simp only [Ty.rawBind, Ty.mathSkel, Ty.rawSubstV, Ty.mathSkelTys_rawBind hθ as]
    | .base _ | .bytes | .ctor _ | .pathBases | .scopePattern _ | .opaque _ _ | .scoped _ _ _ => by
      simp only [Ty.rawBind, Ty.mathSkel, Ty.rawSubstV]
    | .fn _ _ _ _ | .cont _ _ _ | .dependentFn _ => by
      simp [Ty.rawBind, Ty.mathSkel, Ty.rawSubstV, Tel.rawSubstV, Eff.rawSubstV, Ty.effSkel, substVTys]
    | .reference _ | .lazy _ | .map _ _ | .set _ | .dict _ _ | .external _ _ => by
      simp [Ty.rawBind, Ty.mathSkel, Ty.rawSubstV, substVTys]
  theorem Ty.mathSkelTys_rawBind {θ : SubstEnv} (hθ : θ.types = Ty.tvar) :
      (as : List Ty) → Ty.mathSkelTys (rawBindTys θ as) = substVTys θ.values (Ty.mathSkelTys as)
    | [] => rfl
    | a :: as => by
      simp only [rawBindTys, Ty.mathSkelTys, substVTys, Ty.mathSkel_rawBind hθ a, Ty.mathSkelTys_rawBind hθ as]
end

mutual
  /-- 篩の述語の写しは、忘れる前と後で可換である。 -/
  theorem Ty.mathSkel_mapPreds (F : Pred → Pred) : (a : Ty) → (a.mapPreds F).mathSkel = a.mathSkel.mapPreds F
    | .refined b p => by simp only [Ty.mapPreds, Ty.mathSkel, Ty.mathSkel_mapPreds F b]
    | .list b => by simp only [Ty.mapPreds, Ty.mathSkel, Ty.mathSkel_mapPreds F b]
    | .data d as => by simp only [Ty.mapPreds, Ty.mathSkel, Ty.mathSkelTys_mapPreds F as]
    | .tapp i as => by simp only [Ty.mapPreds, Ty.mathSkel, Ty.mathSkelTys_mapPreds F as]
    | .base _ | .bytes | .ctor _ | .pathBases | .scopePattern _ | .opaque _ _ | .scoped _ _ _ | .tvar _ => by
      simp only [Ty.mapPreds, Ty.mathSkel]
    | .fn _ _ _ _ | .cont _ _ _ | .dependentFn _ | .reference _ | .lazy _ | .map _ _ | .set _ | .dict _ _
    | .external _ _ => by
      simp [Ty.mapPreds, Ty.mathSkel, Tel.mapPreds, Eff.mapPreds, Ty.effSkel, Ty.mapPredsTys]
  theorem Ty.mathSkelTys_mapPreds (F : Pred → Pred) :
      (as : List Ty) → Ty.mathSkelTys (Ty.mapPredsTys F as) = Ty.mapPredsTys F (Ty.mathSkelTys as)
    | [] => rfl
    | a :: as => by
      simp only [Ty.mapPredsTys, Ty.mathSkelTys, Ty.mathSkel_mapPreds F a, Ty.mathSkelTys_mapPreds F as]
end

/-- 一つずらした値の置換と、項の署名の写しの可換。 -/
theorem upValues_mapSigs (G : SymbolSig → SymbolSig) (σ : ObservationEnv) :
    upValues (σ.mapSigs G) = (upValues σ).mapSigs G := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    simp only [upValues, ObservationEnv.mapSigs, Option.map_map]
    congr 1
    funext t
    have hsh : ObservationEnv.mapSigs G (fun j => some (.var (j+1))) = (fun j => some (.var (j+1))) := by
      funext j; rfl
    simpa [hsh] using Term.termBind_mapSigs G (fun j => some (.var (j+1))) t

mutual
  /-- 署名の写しと値の生の代入の可換（置換の項にも同じ写しを当てる）。 -/
  theorem Ty.mapPreds_rawSubstV (G : SymbolSig → SymbolSig) (σ : ObservationEnv) (a : Ty) :
      (a.rawSubstV σ).mapPreds (Pred.mapSigs G) = (a.mapPreds (Pred.mapSigs G)).rawSubstV (σ.mapSigs G) := by
    cases a <;> simp only [Ty.rawSubstV, Ty.mapPreds, Ty.mapPreds_rawSubstV, mapPredsTys_rawSubstV,
      Tel.mapPreds_rawSubstV, Eff.mapPreds_rawSubstV, upValues_mapSigs, Pred.predBind_mapSigs]
  theorem Tel.mapPreds_rawSubstV (G : SymbolSig → SymbolSig) (σ : ObservationEnv) (t : Tel) :
      (Tel.rawSubstV σ t).mapPreds (Pred.mapSigs G) =
        Tel.rawSubstV (σ.mapSigs G) (t.mapPreds (Pred.mapSigs G)) := by
    cases t <;> simp only [Tel.rawSubstV, Tel.mapPreds, Ty.mapPreds_rawSubstV, Tel.mapPreds_rawSubstV,
      Eff.mapPreds_rawSubstV, upValues_mapSigs]
  theorem mapPredsTys_rawSubstV (G : SymbolSig → SymbolSig) (σ : ObservationEnv) (as : List Ty) :
      Ty.mapPredsTys (Pred.mapSigs G) (substVTys σ as) =
        substVTys (σ.mapSigs G) (Ty.mapPredsTys (Pred.mapSigs G) as) := by
    cases as <;> simp only [substVTys, Ty.mapPredsTys, Ty.mapPreds_rawSubstV, mapPredsTys_rawSubstV]
  theorem Eff.mapPreds_rawSubstV (G : SymbolSig → SymbolSig) (σ : ObservationEnv) (e : Eff) :
      (Eff.rawSubstV σ e).mapPreds (Pred.mapSigs G) = Eff.rawSubstV (σ.mapSigs G) (e.mapPreds (Pred.mapSigs G)) := by
    cases e <;> simp only [Eff.rawSubstV, Eff.mapPreds, mapPredsTys_rawSubstV]
end

mutual
  /-- 値の生の代入の合成。 -/
  theorem Ty.rawSubstV_rawSubstV (ν σ : ObservationEnv) (a : Ty) :
      (a.rawSubstV ν).rawSubstV σ = a.rawSubstV (fun i => (ν i).bind (termBind? σ)) := by
    cases a <;> simp only [Ty.rawSubstV, Ty.rawSubstV_rawSubstV, substVTys_rawSubstV, Tel.rawSubstV_rawSubstV,
      Eff.rawSubstV_rawSubstV, predBind_comp, upValues_comp]
  theorem Tel.rawSubstV_rawSubstV (ν σ : ObservationEnv) (t : Tel) :
      Tel.rawSubstV σ (Tel.rawSubstV ν t) = Tel.rawSubstV (fun i => (ν i).bind (termBind? σ)) t := by
    cases t <;> simp only [Tel.rawSubstV, Ty.rawSubstV_rawSubstV, Tel.rawSubstV_rawSubstV, Eff.rawSubstV_rawSubstV,
      upValues_comp]
  theorem substVTys_rawSubstV (ν σ : ObservationEnv) (as : List Ty) :
      substVTys σ (substVTys ν as) = substVTys (fun i => (ν i).bind (termBind? σ)) as := by
    cases as <;> simp only [substVTys, Ty.rawSubstV_rawSubstV, substVTys_rawSubstV]
  theorem Eff.rawSubstV_rawSubstV (ν σ : ObservationEnv) (e : Eff) :
      Eff.rawSubstV σ (Eff.rawSubstV ν e) = Eff.rawSubstV (fun i => (ν i).bind (termBind? σ)) e := by
    cases e <;> simp only [Eff.rawSubstV, substVTys_rawSubstV]
end

/-- 主張の型の像は、忘れた型の上で、元の型に合成の値の置換を一度当てた型である。 -/
theorem Ty.ClaimInst.mathSkel_eq {ν : ObservationEnv} {a b : Ty} (h : Ty.ClaimInst ν a b) :
    b.mathSkel = a.mathSkel.rawSubstV ν := by
  induction h with
  | refl a =>
    rw [Ty.rawSubstV_eq_rawBind]
    exact (Ty.rawBind_id _).symm
  | step θ hθ _ ih => rw [Ty.mathSkel_rawBind hθ, ih, Ty.rawSubstV_rawSubstV]
  | sigs c ts _ ih =>
    have hF : (Pred.substTypeAt c ts) = Pred.mapSigs (SymbolSig.substTypeAt c ts) := rfl
    rw [Ty.mathSkel_mapPreds, Ty.mathSkel_mapPreds, ih, hF, Ty.mapPreds_rawSubstV]

end Benitoite.Release.Refinement
