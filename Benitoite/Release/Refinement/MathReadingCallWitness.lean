import Benitoite.Release.Refinement.MathReadingCallArgs

/-!
# 読む位置の呼出しの前提の型引数の証人と、依存する仮引数の代入の合成

読む位置の呼出しの前提 `LogicDefs.CallArgsPre` は型引数の列を `∃ ts'` で持つ。本体の呼出しの型引数 `as` に呼ぶ側の
閉じた型引数 `ts` を代入した列は、型引数の篩が本体の値の変数を参照すると閉じない（本体の型付けが与える範囲は
`WF 0 C.length Γ.length` までで、`@reflect` の写しの照合 `ReflectTermEnv.tysScoped` も型変数の番号だけを見る）。そこで
証人を、代入した列の篩を深く消した列（`Ty.closeRefinements`）にする。

- `Ty.closeRefinements`: 篩を全て消し、関数型・継続の型・依存する関数型は閉じた代わりの型にする。sort は変わらず
  （`Ty.sort?_closeRefinements`）、消した型（述語の項の型引数の位置に置く型）も変わらず（`Ty.erase_closeRefinements`）、
  値の変数を持たず（`Ty.closeRefinements_wf`）、継続の型を持たない。
- `Surface.HasTypeQ.reflect_typeArgs_witness`: 本体の型付けの呼出しから、証人の三つの欄（閉じていること、継続の型を
  持たないこと、sort が写しの署名の型引数の sort であること）を得る。型引数が値の変数を参照しないことは前提に置かない。
- 依存する仮引数の代入の合成は、依存列のまま `instantiatedTel_substAt` で行う（`instantiatedTel_subst_typeArgs`）。
  閉じた型引数で具体化した依存列は、仮引数の各々に型引数を代入した署名の依存列である
  （`instantiatedTel_signatureTel_closed`。値の束縛の下で閉じた型引数を持ち上げても変わらない）。

証人で読む `ArgsPre` の `MathArgs` は、仮引数の型に篩を消した型引数を代入した型で読む。そこへ、呼出しの型付けの型
（篩を消す前の型引数で具体化した依存列）の意味から移る段（数学の意味が型引数の篩を消すと弱まること）は、まだ示していない。
-/

namespace Benitoite.Release.Refinement

/-- 関数型の代わりに置く閉じた型（観測を持たず、篩と値の変数を持たない）。 -/
def Ty.closedStandIn : Ty := .fn [] [] (.base .unit) Eff.empty

mutual
  /-- 型引数の篩を深く消す: 篩を全て消し、関数型・継続の型・依存する関数型は閉じた代わりの型にする。sort は変わらず、
  値の変数を持たない（`ArgsPre` の型引数の欄の証人）。 -/
  def Ty.closeRefinements : Ty → Ty
    | .refined a _ => Ty.closeRefinements a
    | .data d as => .data d (Ty.closeRefinementsList as)
    | .external f as => .external f (Ty.closeRefinementsList as)
    | .tapp i as => .tapp i (Ty.closeRefinementsList as)
    | .list a => .list (Ty.closeRefinements a)
    | .set a => .set (Ty.closeRefinements a)
    | .reference a => .reference (Ty.closeRefinements a)
    | .lazy a => .lazy (Ty.closeRefinements a)
    | .dict c a => .dict c (Ty.closeRefinements a)
    | .map a b => .map (Ty.closeRefinements a) (Ty.closeRefinements b)
    | .fn .. | .cont .. | .dependentFn _ => Ty.closedStandIn
    | a => a
  def Ty.closeRefinementsList : List Ty → List Ty
    | [] => []
    | a :: as => Ty.closeRefinements a :: Ty.closeRefinementsList as
end

theorem Ty.closeRefinementsList_eq_map : (as : List Ty) → Ty.closeRefinementsList as = as.map Ty.closeRefinements
  | [] => rfl
  | a :: as => by simp [Ty.closeRefinementsList, Ty.closeRefinementsList_eq_map as]

/-- 篩を深く消しても sort は変わらない。 -/
theorem Ty.sort?_closeRefinements : (a : Ty) → (Ty.closeRefinements a).sort? = a.sort?
  | .refined a _ => by simp only [Ty.closeRefinements, Ty.sort?]; exact Ty.sort?_closeRefinements a
  | .base b => by cases b <;> rfl
  | .opaque .. | .data .. | .external .. | .tapp .. | .list _ | .set _ | .reference _ | .lazy _ | .dict .. | .map ..
  | .fn .. | .cont .. | .dependentFn _ | .tvar _ | .bytes | .ctor _ | .scoped .. | .pathBases | .scopePattern _ => rfl

theorem Ty.typeArgSorts_closeRefinements (ts : List Ty) :
    Ty.typeArgSorts (ts.map Ty.closeRefinements) = Ty.typeArgSorts ts := by
  simp only [Ty.typeArgSorts, List.map_map]
  exact List.map_congr_left fun a _ => Ty.sort?_closeRefinements a

mutual
  /-- 篩を深く消した型は値の変数を持たない。 -/
  theorem Ty.closeRefinements_wf {nr nt nv : Nat} : (a : Ty) → a.WF nr nt nv → (Ty.closeRefinements a).WF nr nt 0
    | .refined a _, h => Ty.closeRefinements_wf a h.1
    | .data _ as, h => by
      simp only [Ty.closeRefinements, Ty.WF] at h ⊢; exact Ty.closeRefinementsList_wf as h
    | .external _ as, h => by
      simp only [Ty.closeRefinements, Ty.WF] at h ⊢; exact Ty.closeRefinementsList_wf as h
    | .tapp _ as, h => by
      simp only [Ty.closeRefinements, Ty.WF] at h ⊢; exact ⟨h.1, Ty.closeRefinementsList_wf as h.2⟩
    | .list a, h | .set a, h | .reference a, h | .lazy a, h | .dict _ a, h => by
      simp only [Ty.closeRefinements, Ty.WF] at h ⊢; exact Ty.closeRefinements_wf a h
    | .map a b, h => by
      simp only [Ty.closeRefinements, Ty.WF] at h ⊢
      exact ⟨Ty.closeRefinements_wf a h.1, Ty.closeRefinements_wf b h.2⟩
    | .fn .., _ | .cont .., _ | .dependentFn _, _ => by
      simp [Ty.closeRefinements, Ty.closedStandIn, Ty.WF, Ty.WFList, NamesWF, Eff.WF, Eff.empty, Eff.Canonical,
        Eff.norm, Ty.normTys]
    | .base _, _ | .bytes, _ | .ctor _, _ | .pathBases, _ | .scopePattern _, _ => by
      simp [Ty.closeRefinements, Ty.WF]
    | .tvar _, h => by simpa [Ty.closeRefinements, Ty.WF] using h
    | .opaque _ _, h | .scoped _ _ _, h => by simpa [Ty.closeRefinements, Ty.WF] using h
  theorem Ty.closeRefinementsList_wf {nr nt nv : Nat} :
      (as : List Ty) → Ty.WFList nr nt nv as → Ty.WFList nr nt 0 (Ty.closeRefinementsList as)
    | [], _ => by simp [Ty.closeRefinementsList, Ty.WFList]
    | a :: as, h => by
      simp only [Ty.closeRefinementsList, Ty.WFList] at h ⊢
      exact ⟨Ty.closeRefinements_wf a h.1, Ty.closeRefinementsList_wf as h.2⟩
end

/-- 篩を深く消した型は篩でも継続の型でもないので、継続の型を持たない。 -/
theorem Ty.closeRefinements_ordinary : (a : Ty) → (Ty.closeRefinements a).Ordinary
  | .refined a _ => by simp only [Ty.closeRefinements]; exact Ty.closeRefinements_ordinary a
  | .base _ | .opaque .. | .data .. | .external .. | .tapp .. | .list _ | .set _ | .reference _ | .lazy _ | .dict ..
  | .map .. | .fn .. | .cont .. | .dependentFn _ | .tvar _ | .bytes | .ctor _ | .scoped .. | .pathBases
  | .scopePattern _ => by
    intro b t e h
    simp [Ty.closeRefinements, Ty.closedStandIn, Ty.core] at h

/-- 呼ぶ側の閉じた型引数を代入した型引数の列の篩を深く消した列は、閉じていて、継続の型を持たない（値の変数を参照する
篩も消えるので、型引数が値の変数を参照しないことを前提に置かない）。 -/
theorem typeArgs_closeRefinements_closed {nt nv : Nat} {ts as : List Ty} (hl : ts.length = nt)
    (hts : ∀ t ∈ ts, t.WF 0 0 0) (hto : ∀ t ∈ ts, t.Ordinary) (has : ∀ a ∈ as, a.WF 0 nt nv) :
    (∀ t ∈ (as.map (·.subst ts [])).map Ty.closeRefinements, t.WF 0 0 0) ∧
      (∀ t ∈ (as.map (·.subst ts [])).map Ty.closeRefinements, t.Ordinary) := by
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ht
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    have hw : (a.subst ts []).WF 0 0 nv :=
      Ty.subst_wf ts [] (fun t ht => (hts t ht).weaken (Nat.le_refl 0) (Nat.zero_le nv))
        (by intro e he; cases he) hto a (by rw [hl]; exact has a ha)
    exact Ty.closeRefinements_wf _ hw
  · obtain ⟨b, _, rfl⟩ := List.mem_map.mp ht
    exact Ty.closeRefinements_ordinary b

/-- 本体の型付けの名前付き関数の呼出しから、読む位置の呼出しの前提 `CallArgsPre` の型引数の列の証人
`(as.map (·.subst ts [])).map Ty.closeRefinements` の三つの欄（閉じていること、継続の型を持たないこと、sort が写しの
署名の型引数の sort であること）を得る。型引数が値の変数を参照しないこと（`hv`）は要らない。 -/
theorem Surface.HasTypeQ.reflect_typeArgs_witness {U : ReflectUniverse} {d : Surface.FunDecl}
    (hsig : d.reflectSignatureOk U = true) {D : Surface.Declarations} {B : Builtins} {opPrim : Surface.OpPrim}
    {Q : NoFailCtx} {Δ : Surface.BuilderCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Surface.Position}
    {f : FunName} {as : List Ty} {es : List Eff} {xs : List RangeIx} {labels : List (Option String)}
    {positions : List Nat} {args : Surface.Exprs} {b : Ty} {ε : Eff}
    (h : Surface.HasTypeQ D B opPrim Q Δ d.tparams Γ Φ R p (.call (.funName f as es xs) labels positions args) b ε)
    {ts : List Ty} (hl : ts.length = d.tparams.length) (hts : ∀ t ∈ ts, t.WF 0 0 0) (hto : ∀ t ∈ ts, t.Ordinary) :
    (∀ t ∈ (as.map (·.subst ts [])).map Ty.closeRefinements, t.WF 0 0 0) ∧
      (∀ t ∈ (as.map (·.subst ts [])).map Ty.closeRefinements, t.Ordinary) ∧
      ∀ (ι : SymbolModel) (args : List ErasedTy) (res : ErasedTy),
        Ty.typeArgSorts ((as.map (·.subst ts [])).map Ty.closeRefinements) =
          (Surface.reflectInstSig (as.map Ty.erase) args res).resolvedTypeArgs (ι.withTypeArgs (Ty.typeArgSorts ts)) := by
  obtain ⟨_, hwf, hres⟩ := h.reflect_typeArgs_of_call hsig
  obtain ⟨hw, ho⟩ := typeArgs_closeRefinements_closed hl hts hto (fun a ha => (hwf a ha).1)
  exact ⟨hw, ho, fun ι args res => by rw [Ty.typeArgSorts_closeRefinements, hres ι ts args res]⟩

/-- 開いた本体の型付けで範囲の文脈が空の版。 -/
theorem Surface.OpenSurface.HasTypeQ.reflect_typeArgs_witness_nil {U : ReflectUniverse} {d : Surface.FunDecl}
    (hsig : d.reflectSignatureOk U = true) {D : Surface.Declarations} {B : Builtins} {opPrim : Surface.OpPrim}
    {Q : NoFailCtx} {Δ : Surface.BuilderCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Surface.Position}
    {f : FunName} {as : List Ty} {es : List Eff} {xs : List RangeIx} {labels : List (Option String)}
    {positions : List Nat} {args : Surface.Exprs} {b : Ty} {ε : Eff}
    (h : Surface.OpenSurface.HasTypeQ D B [] opPrim Q Δ d.tparams Γ Φ R p
      (.call (.funName f as es xs) labels positions args) b ε)
    {ts : List Ty} (hl : ts.length = d.tparams.length) (hts : ∀ t ∈ ts, t.WF 0 0 0) (hto : ∀ t ∈ ts, t.Ordinary) :
    (∀ t ∈ (as.map (·.subst ts [])).map Ty.closeRefinements, t.WF 0 0 0) ∧
      (∀ t ∈ (as.map (·.subst ts [])).map Ty.closeRefinements, t.Ordinary) ∧
      ∀ (ι : SymbolModel) (args : List ErasedTy) (res : ErasedTy),
        Ty.typeArgSorts ((as.map (·.subst ts [])).map Ty.closeRefinements) =
          (Surface.reflectInstSig (as.map Ty.erase) args res).resolvedTypeArgs (ι.withTypeArgs (Ty.typeArgSorts ts)) := by
  obtain ⟨_, hwf, hres⟩ := h.reflect_typeArgs_of_call_nil hsig
  obtain ⟨hw, ho⟩ := typeArgs_closeRefinements_closed hl hts hto (fun a ha => (hwf a ha).1)
  exact ⟨hw, ho, fun ι args res => by rw [Ty.typeArgSorts_closeRefinements, hres ι ts args res]⟩

/-! ## 依存する仮引数の代入の合成（依存列のまま） -/

/-- 閉じた型引数の代入の環境は、値の束縛の下へ持ち上げても変わらない。 -/
theorem typeEnvAt_up_closed {ts : List Ty} (hts : ∀ t ∈ ts, t.WF 0 0 0) :
    (typeEnvAt 0 ts []).up = typeEnvAt 0 ts [] := by
  simp only [SubstEnv.up, typeEnvAt, upValues_id, List.map_nil]
  congr 1
  funext i
  simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, shiftTypes_zero]
  split
  · next hi =>
    have hm : ts[i] ∈ ts := List.getElem_mem hi
    rw [List.getElem?_eq_getElem hi, Option.getD_some]
    exact Ty.shiftV_of_wf_zero (hts _ hm) 1 0
  · rfl

/-- 閉じた型引数で具体化した署名の依存列は、仮引数・結果の型・効果の各々に型引数を代入した署名の依存列である（値の束縛の
下で型引数を持ち上げても変わらないため）。`ArgsPre` の `MathArgs` が読む仮引数の型の列 `d.params.map (·.subst ts' [])` と、
呼出しの型付けの依存列 `instantiatedTel` を結ぶ。 -/
theorem instantiatedTel_signatureTel_closed {ts : List Ty} (hts : ∀ t ∈ ts, t.WF 0 0 0) :
    (ns : List String) → (ps : List Ty) → (r : Ty) → (e : Eff) →
      instantiatedTel (signatureTel ns ps r e) ts [] =
        signatureTel ns (ps.map (·.subst ts [])) (r.subst ts []) (e.subst ts [])
  | n :: ns, a :: ps, r, e => by
    have ih := instantiatedTel_signatureTel_closed hts ns ps r e
    simp only [instantiatedTel, Tel.bind] at ih ⊢
    simp only [signatureTel, List.map_cons, Tel.rawBind, Tel.norm, typeEnvAt_up_closed hts, ih]
    rfl
  | [], _, r, e | _ :: _, [], r, e => by
    simp only [instantiatedTel, Tel.bind, signatureTel, List.map_nil, Tel.rawBind, Tel.norm]
    rfl

/-- 依存する仮引数の代入の合成: 呼ばれる側の署名の依存列を呼出しの型引数 `as` で具体化し、さらに呼ぶ側の型引数 `ts` を
代入した依存列は、`as` に `ts` を代入した列で具体化した依存列である（`instantiatedTel_substAt` の `c = 0` の場合）。 -/
theorem instantiatedTel_subst_typeArgs {nt : Nat} {t : Tel} (hw : (Ty.dependentFn t).WF 0 nt 0)
    {as : List Ty} {es : List Eff} (hn : nt ≤ as.length) (hr : t.RowsIn (· < es.length)) (ts : List Ty) :
    Tel.substAt 0 ts [] (instantiatedTel t as es) =
      instantiatedTel t (as.map (Ty.substAt 0 ts [])) (es.map (Eff.substAt 0 ts [])) :=
  instantiatedTel_substAt hw as es hn hr 0 ts []

mutual
  /-- 篩を深く消しても、消した型（述語の項の型引数の位置に置く型）は変わらない。 -/
  theorem Ty.erase_closeRefinements : (a : Ty) → (Ty.closeRefinements a).erase = a.erase
    | .refined a _ => by rw [Ty.closeRefinements, Ty.erase_closeRefinements a, Ty.erase]
    | .data d as => by rw [Ty.closeRefinements, Ty.erase, Ty.erase, Ty.eraseList_closeRefinements as]
    | .list a => by rw [Ty.closeRefinements, Ty.erase, Ty.erase, Ty.erase_closeRefinements a]
    | .set a => by rw [Ty.closeRefinements, Ty.erase, Ty.erase, Ty.erase_closeRefinements a]
    | .map a b => by
      rw [Ty.closeRefinements, Ty.erase, Ty.erase, Ty.erase_closeRefinements a, Ty.erase_closeRefinements b]
    | .base _ | .opaque .. | .external .. | .tapp .. | .reference _ | .lazy _ | .dict .. | .fn .. | .cont ..
    | .dependentFn _ | .tvar _ | .bytes | .ctor _ | .scoped .. | .pathBases | .scopePattern _ => by
      simp [Ty.closeRefinements, Ty.closedStandIn, Ty.erase]
  theorem Ty.eraseList_closeRefinements : (as : List Ty) →
      Ty.eraseList (Ty.closeRefinementsList as) = Ty.eraseList as
    | [] => by rw [Ty.closeRefinementsList]
    | a :: as => by
      rw [Ty.closeRefinementsList, Ty.eraseList, Ty.eraseList, Ty.erase_closeRefinements a,
        Ty.eraseList_closeRefinements as]
end

end Benitoite.Release.Refinement
