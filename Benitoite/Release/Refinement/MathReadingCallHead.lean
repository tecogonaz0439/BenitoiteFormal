import Benitoite.Release.Refinement.MathReadingCallTypeArgs
import Benitoite.Release.Refinement.Surface.OpenSurface

/-!
# 反映する本体の呼出しの頭の型付けから型引数の条件を取り出す

本体の型付けの名前付き関数の呼出しの頭（閉じた本体の型付けの `Surface.CallHeadTy` と、範囲パラメータの無い開いた本体の
型付けの `Surface.OpenSurface.CallHeadTy`）は、署名の具体化（`SignatureInstance`）を持ち、呼出しの型引数を呼ばれる側の
型パラメータの kind で照合する（`TypeArgsKinded`）。`@reflect` の関数の本体（型文脈は宣言の型パラメータ）では、
`MathReadingCallTypeArgs.lean` の定理と組んで、`LogicDefs.CallArgsPre` の型引数の列の候補 `as.map (·.subst ts [])` に
ついて次を得る。

- 型引数は型変数の適用を持たず、本体の文脈で整形式で、継続の型でない。
- 候補の列の sort は、写しの署名の型引数の sort と一致する。
- 型引数が値の変数を参照しなければ、候補の列は閉じていて継続の型を持たない。

型引数が値の変数を参照しないこと（`WF 0 _ 0`）は、本体の型付けの照合（`WF 0 _ Γ.length`）からは出ないので、
前提に置く。
-/

namespace Benitoite.Release.Refinement

/-! ## 本体の型付けの呼出しの頭から型引数の照合を取り出す -/

/-- 閉じた本体の型付けの、名前付き関数の呼出しの頭は、呼出しの型引数を呼ばれる側の型パラメータの kind で照合する。 -/
theorem Surface.CallHeadTy.funName_signature {D : Surface.Declarations} {B : Builtins} {Q : NoFailCtx}
    {C : TypeCtx} {Γ : Ctx} {f : FunName} {as : List Ty} {es : List Eff} {xs : List RangeIx} {t : Tel}
    {ds : List DictEv} (h : Surface.CallHeadTy D B Q C Γ (.funName f as es xs) t ds) :
    ∃ fd rs, D.funs f = some fd ∧ SignatureInstance D.core C Γ (rangeTel rs fd.tel) (TypeCtx.kinds fd.tparams) as es := by
  cases h with
  | fn hf _ _ _ _ hs => exact ⟨_, _, hf, hs⟩

/-- 範囲の文脈が空の開いた本体の型付けの版。 -/
theorem Surface.OpenSurface.CallHeadTy.funName_signature_nil {D : Surface.Declarations} {B : Builtins}
    {Q : NoFailCtx} {C : TypeCtx} {Γ : Ctx} {f : FunName} {as : List Ty} {es : List Eff} {xs : List RangeIx}
    {t : Tel} {ds : List DictEv} (h : Surface.OpenSurface.CallHeadTy D B [] Q C Γ (.funName f as es xs) t ds) :
    ∃ fd, D.funs f = some fd ∧
      SignatureInstance D.core C Γ (Surface.OpenSurface.openRangeTel xs fd.tel) (TypeCtx.kinds fd.tparams) as es := by
  cases h with
  | fn hf _ _ _ _ _ _ hs =>
    have hi := hs ⟨[], RangesFit.nil_iff.mpr rfl⟩
    have e1 : rangeTy [] = id := funext fun _ => rfl
    have e2 : rangeEff [] = id := funext fun _ => rfl
    simp only [rangeCtx, rangeTel, e1, e2, List.map_id] at hi
    exact ⟨_, hf, hi⟩

theorem Surface.CallHeadTy.funName_kinded {D : Surface.Declarations} {B : Builtins} {Q : NoFailCtx}
    {C : TypeCtx} {Γ : Ctx} {f : FunName} {as : List Ty} {es : List Eff} {xs : List RangeIx} {t : Tel}
    {ds : List DictEv} (h : Surface.CallHeadTy D B Q C Γ (.funName f as es xs) t ds) :
    ∃ fd, D.funs f = some fd ∧ TypeArgsKinded D.core C as (TypeCtx.kinds fd.tparams) := by
  obtain ⟨fd, _, hf, hs⟩ := h.funName_signature
  exact ⟨fd, hf, hs.kinds⟩

theorem Surface.OpenSurface.CallHeadTy.funName_kinded_nil {D : Surface.Declarations} {B : Builtins}
    {Q : NoFailCtx} {C : TypeCtx} {Γ : Ctx} {f : FunName} {as : List Ty} {es : List Eff} {xs : List RangeIx}
    {t : Tel} {ds : List DictEv} (h : Surface.OpenSurface.CallHeadTy D B [] Q C Γ (.funName f as es xs) t ds) :
    ∃ fd, D.funs f = some fd ∧ TypeArgsKinded D.core C as (TypeCtx.kinds fd.tparams) := by
  obtain ⟨fd, hf, hs⟩ := h.funName_signature_nil
  exact ⟨fd, hf, hs.kinds⟩

/-- `@reflect` の関数の本体（型文脈は宣言の型パラメータ）の呼出しの頭の型引数は、型変数の適用を持たず、継続の型で
なく、宣言の型パラメータと本体の値の文脈の範囲にあり、`CallArgsPre` の型引数の列の候補の sort が写しの署名の
型引数の sort と一致する（閉じた本体の型付け）。 -/
theorem Surface.CallHeadTy.reflect_typeArgs {U : ReflectUniverse} {d : Surface.FunDecl}
    (hsig : d.reflectSignatureOk U = true) {D : Surface.Declarations} {B : Builtins} {Q : NoFailCtx} {Γ : Ctx}
    {f : FunName} {as : List Ty} {es : List Eff} {xs : List RangeIx} {t : Tel} {ds : List DictEv}
    (h : Surface.CallHeadTy D B Q d.tparams Γ (.funName f as es xs) t ds) :
    (∀ a ∈ as, a.NoTapp) ∧ (∀ a ∈ as, a.WF 0 d.tparams.length Γ.length ∧ Ordinary a) ∧
      ∀ (ι : SymbolModel) (ts : List Ty) (args : List ErasedTy) (res : ErasedTy),
        (Surface.reflectInstSig (as.map Ty.erase) args res).resolvedTypeArgs (ι.withTypeArgs (Ty.typeArgSorts ts)) =
          Ty.typeArgSorts (as.map (·.subst ts [])) := by
  obtain ⟨fd, _, _, hs⟩ := h.funName_signature
  exact ⟨hs.kinds.noTapp_of_values (Surface.FunDecl.reflectSignatureOk_tparams_value hsig), hs.typeScope,
    reflectInstSig_resolvedTypeArgs_subst_of_kinded hsig hs.kinds⟩

/-- 範囲の文脈が空の開いた本体の型付けの版。 -/
theorem Surface.OpenSurface.CallHeadTy.reflect_typeArgs_nil {U : ReflectUniverse} {d : Surface.FunDecl}
    (hsig : d.reflectSignatureOk U = true) {D : Surface.Declarations} {B : Builtins} {Q : NoFailCtx} {Γ : Ctx}
    {f : FunName} {as : List Ty} {es : List Eff} {xs : List RangeIx} {t : Tel} {ds : List DictEv}
    (h : Surface.OpenSurface.CallHeadTy D B [] Q d.tparams Γ (.funName f as es xs) t ds) :
    (∀ a ∈ as, a.NoTapp) ∧ (∀ a ∈ as, a.WF 0 d.tparams.length Γ.length ∧ Ordinary a) ∧
      ∀ (ι : SymbolModel) (ts : List Ty) (args : List ErasedTy) (res : ErasedTy),
        (Surface.reflectInstSig (as.map Ty.erase) args res).resolvedTypeArgs (ι.withTypeArgs (Ty.typeArgSorts ts)) =
          Ty.typeArgSorts (as.map (·.subst ts [])) := by
  obtain ⟨fd, _, hs⟩ := h.funName_signature_nil
  exact ⟨hs.kinds.noTapp_of_values (Surface.FunDecl.reflectSignatureOk_tparams_value hsig), hs.typeScope,
    reflectInstSig_resolvedTypeArgs_subst_of_kinded hsig hs.kinds⟩

/-- 型引数が値の変数を参照しなければ（`WF 0 _ 0`）、呼ぶ側の閉じた型引数を代入した列は `ArgsPre` の型引数の欄の
条件（閉じていて継続の型でない）を満たす。 -/
theorem Surface.CallHeadTy.reflect_typeArgs_closed {U : ReflectUniverse} {d : Surface.FunDecl}
    (hsig : d.reflectSignatureOk U = true) {D : Surface.Declarations} {B : Builtins} {Q : NoFailCtx} {Γ : Ctx}
    {f : FunName} {as : List Ty} {es : List Eff} {xs : List RangeIx} {t : Tel} {ds : List DictEv}
    (h : Surface.CallHeadTy D B Q d.tparams Γ (.funName f as es xs) t ds)
    {ts : List Ty} (hl : ts.length = d.tparams.length) (hts : ∀ t ∈ ts, t.WF 0 0 0) (hto : ∀ t ∈ ts, t.Ordinary)
    (hv : ∀ a ∈ as, a.WF 0 d.tparams.length 0) :
    (∀ t ∈ as.map (·.subst ts []), t.WF 0 0 0) ∧ (∀ t ∈ as.map (·.subst ts []), t.Ordinary) := by
  obtain ⟨_, ho, _⟩ := h.reflect_typeArgs hsig
  exact typeArgs_subst_closed hts hto (by rw [hl]; exact hv) (fun a ha => (ho a ha).2)

end Benitoite.Release.Refinement
