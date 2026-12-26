import Benitoite.Release.Refinement.MathReadingBodyMeaning
import Benitoite.Release.Refinement.KindValues
import Benitoite.Release.Refinement.TypeFormation
import Benitoite.Release.Refinement.Surface.ReflectFragment

/-!
# 多相の呼出しの型引数が型変数の適用を持たないこと

`@reflect` の関数の型パラメータは値の kind に限る（`Surface.FunDecl.reflectSignatureOk`）。本体の型付けで、呼出しの
型引数の列は呼ぶ側の型文脈の kind で照合される（`TypeArgsKinded`）ので、呼ぶ側の型文脈の kind が全て値の kind なら、
型引数は型変数の適用（`Ty.tapp`）を持たない（`Ty.HasKind.noTapp`）。これにより、`LogicDefs.CallArgsPre` の型引数の
列の候補 `as.map (·.subst ts [])` の sort の一致（`reflectInstSig_resolvedTypeArgs_subst`）の前提 `NoTapp` を、
署名の条件と本体の型付けから得る。
-/

namespace Benitoite.Release.Refinement

/-- 型パラメータの kind が全て値の kind の型文脈の kind の列は、値の kind の繰り返しである。 -/
theorem TypeCtx.kinds_eq_replicate_of_values {C : TypeCtx} (h : ∀ p ∈ C, p.kind = .value) :
    TypeCtx.kinds C = List.replicate C.length .value := by
  rw [TypeCtx.kinds_eq_map, List.eq_replicate_iff]
  refine ⟨by simp, ?_⟩
  intro k hk
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hk
  exact h p hp

/-- 呼ぶ側の型文脈の kind が全て値の kind なら、その文脈で照合した型引数は型変数の適用を持たない。 -/
theorem TypeArgsKinded.noTapp_of_values {P : Program} {C : TypeCtx} {ts : List Ty} {ks : List TyKind}
    (hk : TypeArgsKinded P C ts ks) (hC : ∀ p ∈ C, p.kind = .value) : ∀ a ∈ ts, a.NoTapp := by
  intro a ha
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ha
  have hil : i < ks.length := by
    have := (List.getElem?_eq_some_iff.mp hi).1
    rw [← hk.1]; exact this
  have h := (hk.2 i a ks[i] hi (List.getElem?_eq_getElem hil)).1
  rw [TypeCtx.kinds_eq_replicate_of_values hC] at h
  exact Ty.HasKind.noTapp h

/-- 署名の条件に通る関数の型パラメータは、全て値の kind である。 -/
theorem Surface.FunDecl.reflectSignatureOk_tparams_value {U : ReflectUniverse} {d : Surface.FunDecl}
    (h : d.reflectSignatureOk U = true) : ∀ p ∈ d.tparams, p.kind = .value := by
  unfold Surface.FunDecl.reflectSignatureOk at h
  simp only [Bool.and_eq_true] at h
  intro p hp
  have hp' := List.all_eq_true.mp h.1.1.2 p hp
  simp only [Bool.and_eq_true, beq_iff_eq] at hp'
  exact hp'.2

/-- 署名の条件に通る関数の本体で、その型パラメータの文脈で照合した呼出しの型引数 `as` について、写しの署名の型引数の
sort の割当は、`as` に呼ぶ側の型引数 `ts` を代入した列の sort である（`CallArgsPre` の型引数の列の候補の sort の一致）。 -/
theorem reflectInstSig_resolvedTypeArgs_subst_of_kinded {U : ReflectUniverse} {d : Surface.FunDecl}
    (hsig : d.reflectSignatureOk U = true) {P : Program} {as : List Ty} {ks : List TyKind}
    (hk : TypeArgsKinded P d.tparams as ks) (ι : SymbolModel) (ts : List Ty) (args : List ErasedTy)
    (res : ErasedTy) :
    (Surface.reflectInstSig (as.map Ty.erase) args res).resolvedTypeArgs (ι.withTypeArgs (Ty.typeArgSorts ts)) =
      Ty.typeArgSorts (as.map (·.subst ts [])) :=
  reflectInstSig_resolvedTypeArgs_subst ι ts as args res
    (TypeArgsKinded.noTapp_of_values hk (Surface.FunDecl.reflectSignatureOk_tparams_value hsig))

end Benitoite.Release.Refinement
