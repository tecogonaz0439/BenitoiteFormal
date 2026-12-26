import Benitoite.Release.Refinement.MathReadingCallHead
import Benitoite.Release.Refinement.MathReadingSubstMeaning

/-!
# 本体の型付けの呼出しから読む位置の呼出しの前提へ（型引数と引数の列の読み替え）

読む位置の呼出しの前提 `LogicDefs.CallArgsPre` を本体の型付けから得る段のうち、次を置く。

- 呼出しの型付けの逆転（`Surface.HasTypeQ.callHead_funName`、開いた型付けの版）: 名前付き関数の直接の呼出しの型付けの
  導出は、呼出しの頭の型付け `CallHeadTy` を持つ。直接の呼出しの二つの規則（`E_CallDirect`・`E_CallDirectValues`）から
  取り出し、包摂（`E_Sub`）を越えて辿る。ほかの規則は、式の形、`directCallee`（`E_Call`）、`Expr.valueOf?`（`E_Refine`）、
  `dictValueSig`（`E_DictValueDep`）が合わない。
- 逆転と `MathReadingCallHead.lean` の定理の組み合わせ（`reflect_typeArgs_of_call` など）: 本体の型付けの呼出しの型引数の
  `NoTapp`・範囲・sort の一致。型引数が値の変数を参照しないこと（`hv`）は前提に残す。本体の型付けが与える型引数の範囲は
  `WF 0 C.length Γ.length` までで、`@reflect` の写しの型引数の照合（`ReflectTermEnv.tysScoped`）も型変数の番号だけを見る。
- 引数の列の意味の読み替え（`MathArgs.substWithSigs_iff`）と、仮引数の列の代入の合成（`Ty.subst_subst_typeArgs_list`。
  依存しない仮引数の場合）。
-/

namespace Benitoite.Release.Refinement
namespace Surface

set_option maxHeartbeats 1600000 in
/-- 名前付き関数の直接の呼出しの型付けの導出は、呼出しの頭の型付けを持つ（直接の呼出しの二つの規則から取り出し、包摂を
越えて辿る。ほかの規則は式の形、`directCallee`、`Expr.valueOf?`、`dictValueSig` が合わない）。 -/
theorem HasTypeQ.callHead_funName {D B opPrim Q Δ C Γ Φ R p e b ε}
    (h : HasTypeQ D B opPrim Q Δ C Γ Φ R p e b ε) :
    ∀ {f as es xs labels positions args}, e = .call (.funName f as es xs) labels positions args →
      ∃ t ds, CallHeadTy D B Q C Γ (.funName f as es xs) t ds :=
  match e, h with
  | _, .E_BuilderOp .. => fun he => by cases he
  | _, .E_Local .. => fun he => by cases he
  | _, .E_Const .. => fun he => by cases he
  | _, .E_Fun .. => fun he => by cases he
  | _, .E_FunDicts .. => fun he => by cases he
  | _, .E_MethName .. => fun he => by cases he
  | _, .E_Prim .. => fun he => by cases he
  | _, .E_Raise .. => fun he => by cases he
  | _, .E_HandleFail .. => fun he => by cases he
  | _, .E_Op .. => fun he => by cases he
  | _, .E_OpDicts .. => fun he => by cases he
  | _, .E_DictValueDep hs .. => fun he => by subst he; simp [dictValueSig] at hs
  | _, .E_ExternalName .. => fun he => by cases he
  | _, .E_NullCon .. => fun he => by cases he
  | _, .E_ConValue .. => fun he => by cases he
  | _, .E_Refine _ hv .. => fun he => by subst he; simp [Expr.valueOf?] at hv
  | _, .E_Literal .. => fun he => by cases he
  | _, .E_NegInt .. => fun he => by cases he
  | _, .E_NegFloat .. => fun he => by cases he
  | _, .E_NegDecimal .. => fun he => by cases he
  | _, .E_NegInteger8 .. => fun he => by cases he
  | _, .E_NegInteger16 .. => fun he => by cases he
  | _, .E_NegInteger32 .. => fun he => by cases he
  | _, .E_NegFloat32 .. => fun he => by cases he
  | _, .E_Unit .. => fun he => by cases he
  | _, .E_Block .. => fun he => by cases he
  | _, .E_Paren .. => fun he => by cases he
  | _, .E_Record .. => fun he => by cases he
  | _, .E_RecordUpdate .. => fun he => by cases he
  | _, .E_RecordRefined .. => fun he => by cases he
  | _, .E_RecordUpdateRefined .. => fun he => by cases he
  | _, .E_ConCall .. => fun he => by cases he
  | _, .E_CallDirect hh .. => fun he => by cases he; exact ⟨_, _, hh⟩
  | _, .E_CallDirectValues hh .. => fun he => by cases he; exact ⟨_, _, hh⟩
  | _, .E_PredicateCall .. => fun he => by cases he
  | _, .E_PredicateProject .. => fun he => by cases he
  | _, .E_CallExternal .. => fun he => by cases he
  | _, .E_CallExternalValues .. => fun he => by cases he
  | _, .E_Call hd .. => fun he => by cases he; simp [directCallee] at hd
  | _, .E_PipeConCall .. => fun he => by cases he
  | _, .E_PipeConValue .. => fun he => by cases he
  | _, .E_PipeCallDirect .. => fun he => by cases he
  | _, .E_PipeCall .. => fun he => by cases he
  | _, .E_PipeApplyDirect .. => fun he => by cases he
  | _, .E_PipeApply .. => fun he => by cases he
  | _, .E_PartialCallDirect .. => fun he => by cases he
  | _, .E_PartialCall .. => fun he => by cases he
  | _, .E_PartialCallDirectDep .. => fun he => by cases he
  | _, .E_PartialCallDep .. => fun he => by cases he
  | _, .E_PartialCon .. => fun he => by cases he
  | _, .E_Binary .. => fun he => by cases he
  | _, .E_Neg .. => fun he => by cases he
  | _, .E_Not .. => fun he => by cases he
  | _, .E_And .. => fun he => by cases he
  | _, .E_Or .. => fun he => by cases he
  | _, .E_List .. => fun he => by cases he
  | _, .E_ListRefined .. => fun he => by cases he
  | _, .E_ListSpread .. => fun he => by cases he
  | _, .E_Interpolation .. => fun he => by cases he
  | _, .E_Lam .. => fun he => by cases he
  | _, .E_If .. => fun he => by cases he
  | _, .E_ElseIf .. => fun he => by cases he
  | _, .E_IfOnly .. => fun he => by cases he
  | _, .E_IfOnlyFacts .. => fun he => by cases he
  | _, .E_Match .. => fun he => by cases he
  | _, .E_ReturnTail .. => fun he => by cases he
  | _, .E_ReturnOther .. => fun he => by cases he
  | _, .E_TryResult .. => fun he => by cases he
  | _, .E_TryOption .. => fun he => by cases he
  | _, .E_TryResultDie .. => fun he => by cases he
  | _, .E_TryResultDieMessage .. => fun he => by cases he
  | _, .E_TryOptionDie .. => fun he => by cases he
  | _, .E_TryOptionDieMessage .. => fun he => by cases he
  | _, .E_With .. => fun he => by cases he
  | _, .E_Lazy .. => fun he => by cases he
  | _, .E_Handle .. => fun he => by cases he
  | _, .E_Resume .. => fun he => by cases he
  | _, .E_Sub h0 .. => fun he => HasTypeQ.callHead_funName h0 he
termination_by structural h

namespace OpenSurface

set_option maxHeartbeats 1600000 in
/-- 開いた本体の型付けの版。 -/
theorem HasTypeQ.callHead_funName {D B ks opPrim Q Δ C Γ Φ R p e b ε}
    (h : HasTypeQ D B ks opPrim Q Δ C Γ Φ R p e b ε) :
    ∀ {f as es xs labels positions args}, e = .call (.funName f as es xs) labels positions args →
      ∃ t ds, CallHeadTy D B ks Q C Γ (.funName f as es xs) t ds :=
  match e, h with
  | _, .E_BuilderOp .. => fun he => by cases he
  | _, .E_Local .. => fun he => by cases he
  | _, .E_Const .. => fun he => by cases he
  | _, .E_Fun .. => fun he => by cases he
  | _, .E_FunDicts .. => fun he => by cases he
  | _, .E_MethName .. => fun he => by cases he
  | _, .E_Prim .. => fun he => by cases he
  | _, .E_Raise .. => fun he => by cases he
  | _, .E_HandleFail .. => fun he => by cases he
  | _, .E_Op .. => fun he => by cases he
  | _, .E_OpDicts .. => fun he => by cases he
  | _, .E_DictValueDep hs .. => fun he => by subst he; simp [dictValueSig] at hs
  | _, .E_ExternalName .. => fun he => by cases he
  | _, .E_NullCon .. => fun he => by cases he
  | _, .E_ConValue .. => fun he => by cases he
  | _, .E_Refine _ hv .. => fun he => by subst he; simp [Expr.valueOf?] at hv
  | _, .E_Literal .. => fun he => by cases he
  | _, .E_NegInt .. => fun he => by cases he
  | _, .E_NegFloat .. => fun he => by cases he
  | _, .E_NegDecimal .. => fun he => by cases he
  | _, .E_NegInteger8 .. => fun he => by cases he
  | _, .E_NegInteger16 .. => fun he => by cases he
  | _, .E_NegInteger32 .. => fun he => by cases he
  | _, .E_NegFloat32 .. => fun he => by cases he
  | _, .E_Unit .. => fun he => by cases he
  | _, .E_Block .. => fun he => by cases he
  | _, .E_Paren .. => fun he => by cases he
  | _, .E_Record .. => fun he => by cases he
  | _, .E_RecordUpdate .. => fun he => by cases he
  | _, .E_RecordRefined .. => fun he => by cases he
  | _, .E_RecordUpdateRefined .. => fun he => by cases he
  | _, .E_ConCall .. => fun he => by cases he
  | _, .E_CallDirect hh .. => fun he => by cases he; exact ⟨_, _, hh⟩
  | _, .E_CallDirectValues hh .. => fun he => by cases he; exact ⟨_, _, hh⟩
  | _, .E_PredicateCall .. => fun he => by cases he
  | _, .E_PredicateProject .. => fun he => by cases he
  | _, .E_CallExternal .. => fun he => by cases he
  | _, .E_CallExternalValues .. => fun he => by cases he
  | _, .E_Call hd .. => fun he => by cases he; simp [directCallee] at hd
  | _, .E_PipeConCall .. => fun he => by cases he
  | _, .E_PipeConValue .. => fun he => by cases he
  | _, .E_PipeCallDirect .. => fun he => by cases he
  | _, .E_PipeCall .. => fun he => by cases he
  | _, .E_PipeApplyDirect .. => fun he => by cases he
  | _, .E_PipeApply .. => fun he => by cases he
  | _, .E_PartialCallDirect .. => fun he => by cases he
  | _, .E_PartialCall .. => fun he => by cases he
  | _, .E_PartialCallDirectDep .. => fun he => by cases he
  | _, .E_PartialCallDep .. => fun he => by cases he
  | _, .E_PartialCon .. => fun he => by cases he
  | _, .E_Binary .. => fun he => by cases he
  | _, .E_Neg .. => fun he => by cases he
  | _, .E_Not .. => fun he => by cases he
  | _, .E_And .. => fun he => by cases he
  | _, .E_Or .. => fun he => by cases he
  | _, .E_List .. => fun he => by cases he
  | _, .E_ListRefined .. => fun he => by cases he
  | _, .E_ListSpread .. => fun he => by cases he
  | _, .E_Interpolation .. => fun he => by cases he
  | _, .E_Lam .. => fun he => by cases he
  | _, .E_If .. => fun he => by cases he
  | _, .E_ElseIf .. => fun he => by cases he
  | _, .E_IfOnly .. => fun he => by cases he
  | _, .E_IfOnlyFacts .. => fun he => by cases he
  | _, .E_Match .. => fun he => by cases he
  | _, .E_ReturnTail .. => fun he => by cases he
  | _, .E_ReturnOther .. => fun he => by cases he
  | _, .E_TryResult .. => fun he => by cases he
  | _, .E_TryOption .. => fun he => by cases he
  | _, .E_TryResultDie .. => fun he => by cases he
  | _, .E_TryResultDieMessage .. => fun he => by cases he
  | _, .E_TryOptionDie .. => fun he => by cases he
  | _, .E_TryOptionDieMessage .. => fun he => by cases he
  | _, .E_With .. => fun he => by cases he
  | _, .E_Lazy .. => fun he => by cases he
  | _, .E_Handle .. => fun he => by cases he
  | _, .E_Resume .. => fun he => by cases he
  | _, .E_Sub h0 .. => fun he => HasTypeQ.callHead_funName h0 he
termination_by structural h

end OpenSurface
end Surface

/-! ## 本体の型付けの呼出しから型引数の条件へ -/

/-- 本体の型付けの名前付き関数の呼出しの型引数は、型変数の適用を持たず、宣言の型パラメータと本体の値の文脈の範囲にあり、
写しの署名の型引数の sort が型引数を代入した列の sort である（`Surface.CallHeadTy.reflect_typeArgs` を、呼出しの型付けの
導出から頭の型付けを取り出して使う）。 -/
theorem Surface.HasTypeQ.reflect_typeArgs_of_call {U : ReflectUniverse} {d : Surface.FunDecl}
    (hsig : d.reflectSignatureOk U = true) {D : Surface.Declarations} {B : Builtins} {opPrim : Surface.OpPrim}
    {Q : NoFailCtx} {Δ : Surface.BuilderCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Surface.Position}
    {f : FunName} {as : List Ty} {es : List Eff} {xs : List RangeIx} {labels : List (Option String)}
    {positions : List Nat} {args : Surface.Exprs} {b : Ty} {ε : Eff}
    (h : Surface.HasTypeQ D B opPrim Q Δ d.tparams Γ Φ R p (.call (.funName f as es xs) labels positions args) b ε) :
    (∀ a ∈ as, a.NoTapp) ∧ (∀ a ∈ as, a.WF 0 d.tparams.length Γ.length ∧ Ordinary a) ∧
      ∀ (ι : SymbolModel) (ts : List Ty) (args : List ErasedTy) (res : ErasedTy),
        (Surface.reflectInstSig (as.map Ty.erase) args res).resolvedTypeArgs (ι.withTypeArgs (Ty.typeArgSorts ts)) =
          Ty.typeArgSorts (as.map (·.subst ts [])) := by
  obtain ⟨_, _, hh⟩ := h.callHead_funName rfl
  exact hh.reflect_typeArgs hsig

/-- 開いた本体の型付けで範囲の文脈が空の版。 -/
theorem Surface.OpenSurface.HasTypeQ.reflect_typeArgs_of_call_nil {U : ReflectUniverse} {d : Surface.FunDecl}
    (hsig : d.reflectSignatureOk U = true) {D : Surface.Declarations} {B : Builtins} {opPrim : Surface.OpPrim}
    {Q : NoFailCtx} {Δ : Surface.BuilderCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Surface.Position}
    {f : FunName} {as : List Ty} {es : List Eff} {xs : List RangeIx} {labels : List (Option String)}
    {positions : List Nat} {args : Surface.Exprs} {b : Ty} {ε : Eff}
    (h : Surface.OpenSurface.HasTypeQ D B [] opPrim Q Δ d.tparams Γ Φ R p
      (.call (.funName f as es xs) labels positions args) b ε) :
    (∀ a ∈ as, a.NoTapp) ∧ (∀ a ∈ as, a.WF 0 d.tparams.length Γ.length ∧ Ordinary a) ∧
      ∀ (ι : SymbolModel) (ts : List Ty) (args : List ErasedTy) (res : ErasedTy),
        (Surface.reflectInstSig (as.map Ty.erase) args res).resolvedTypeArgs (ι.withTypeArgs (Ty.typeArgSorts ts)) =
          Ty.typeArgSorts (as.map (·.subst ts [])) := by
  obtain ⟨_, _, hh⟩ := h.callHead_funName rfl
  exact hh.reflect_typeArgs_nil hsig

/-- 閉じた型引数の版: 呼ぶ側の閉じた型引数を代入した呼出しの型引数の列は閉じていて、継続の型を持たない（型引数が値の
変数を参照しないこと `hv` は前提）。 -/
theorem Surface.HasTypeQ.reflect_typeArgs_closed_of_call {U : ReflectUniverse} {d : Surface.FunDecl}
    (hsig : d.reflectSignatureOk U = true) {D : Surface.Declarations} {B : Builtins} {opPrim : Surface.OpPrim}
    {Q : NoFailCtx} {Δ : Surface.BuilderCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Surface.Position}
    {f : FunName} {as : List Ty} {es : List Eff} {xs : List RangeIx} {labels : List (Option String)}
    {positions : List Nat} {args : Surface.Exprs} {b : Ty} {ε : Eff}
    (h : Surface.HasTypeQ D B opPrim Q Δ d.tparams Γ Φ R p (.call (.funName f as es xs) labels positions args) b ε)
    {ts : List Ty} (hl : ts.length = d.tparams.length) (hts : ∀ t ∈ ts, t.WF 0 0 0) (hto : ∀ t ∈ ts, t.Ordinary)
    (hv : ∀ a ∈ as, a.WF 0 d.tparams.length 0) :
    (∀ t ∈ as.map (·.subst ts []), t.WF 0 0 0) ∧ (∀ t ∈ as.map (·.subst ts []), t.Ordinary) := by
  obtain ⟨_, _, hh⟩ := h.callHead_funName rfl
  exact hh.reflect_typeArgs_closed hsig hl hts hto hv

/-! ## 引数の列の意味の読み替えと代入の合成 -/

/-- 引数の列の意味の読み替え（`MathMeaning.substWithSigs_iff` の位置ごとの版）: 型引数の sort の列の割当で読む、仮引数の
型に型引数を代入した列の意味は、外の記号の意味で読む、署名に型引数を当てて代入した列の意味と同値である。位置 `i` の
連言は、前の位置の引数の観測の環境（`os.take i`）で `SubstWithSigsAligned` を満たすことを求める。 -/
theorem MathArgs.substWithSigs_iff {cons : ConName → Option ConDecl} (hcons : ConsFieldsNoTVar cons)
    (hread : ConsFieldsReadable cons) {ι : SymbolModel} {ts as : List Ty} {os : List (Option Observation)}
    (hG : ∀ a ∈ as, (a.substWithSigs ts).AllPredsNoTVar)
    (ha : ∀ (i : Nat) (a : Ty), as[i]? = some a →
      a.ReadPredsAt (SubstWithSigsAligned cons ι (ObservationEnvModel.ofArgs (os.take i)) ts)) :
    MathArgs cons (ι.withTypeArgs (Ty.typeArgSorts ts)) (as.map (·.subst ts [])) os ↔
      MathArgs cons ι (as.map (·.substWithSigs ts)) os := by
  unfold MathArgs
  simp only [List.length_map, List.getElem?_map]
  refine and_congr Iff.rfl ⟨fun h i b o hb ho => ?_, fun h i b o hb ho => ?_⟩
  · obtain ⟨a, hai, rfl⟩ := Option.map_eq_some_iff.mp hb
    exact (MathMeaning.substWithSigs_iff hcons hread (hG a (List.mem_of_getElem? hai)) (ha i a hai)).mp
      (h i _ o (by rw [hai]; rfl) ho)
  · obtain ⟨a, hai, rfl⟩ := Option.map_eq_some_iff.mp hb
    exact (MathMeaning.substWithSigs_iff hcons hread (hG a (List.mem_of_getElem? hai)) (ha i a hai)).mpr
      (h i _ o (by rw [hai]; rfl) ho)

/-- 仮引数の列の代入の合成: 呼ばれる側の仮引数の型に呼出しの型引数 `as` を代入し、さらに呼ぶ側の型引数 `ts` を代入した
列は、`as` に `ts` を代入した列を代入した列である（値の変数と行の変数を持たない仮引数の型。依存する仮引数は扱わない）。 -/
theorem Ty.subst_subst_typeArgs_list {nt : Nat} {ps as : List Ty} (hw : ∀ a ∈ ps, a.WF 0 nt 0)
    (hn : nt ≤ as.length) (hr : ∀ a ∈ ps, a.RowsIn (· < 0)) (ts : List Ty) :
    (ps.map (·.subst as [])).map (·.subst ts []) = ps.map (·.subst (as.map (·.subst ts [])) []) := by
  rw [List.map_map]
  exact List.map_congr_left fun a ha => Ty.subst_subst_typeArgs (hw a ha) hn (hr a ha) ts

end Benitoite.Release.Refinement
