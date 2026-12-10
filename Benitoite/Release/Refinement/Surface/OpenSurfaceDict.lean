import Benitoite.Release.Refinement.Surface.OpenRangeCode
import Benitoite.Release.Refinement.Surface.OpenPatterns
import Benitoite.Release.Refinement.Surface.OpenSignatureExchange
import Benitoite.Release.Refinement.Surface.OpenRangeExchange
import Benitoite.Release.Refinement.RangeSourceProperties

/-! # 開いた範囲文脈の辞書の具体化

宣言した実装の範囲閉性と、表層が検査した型引数・辞書の列から、具体化後の核の辞書を型付ける。
-/
namespace Benitoite.Release.Refinement.Surface.OpenSurface
noncomputable section

theorem rangeTy_dict (rs : List RangeExpr) (cl : ClassName) (a : Ty) :
    rangeTy rs (.dict cl a) = .dict cl (rangeTy rs a) := by cases rs <;> rfl

/-- 閉じた宣言の型への型引数の代入は、呼出し元の範囲の具体化と交換する。 -/
theorem rangeTy_subst_closed (rs : List RangeExpr) (a : Ty) (hc : a.RangesScoped 0) (ts : List Ty) :
    rangeTy rs (a.subst ts []) = a.subst (ts.map (rangeTy rs)) [] := by
  cases rs with
  | nil =>
    have hr : rangeTy [] = id := rfl
    simp only [rangeTy, hr, List.map_id]
  | cons r rs =>
    have closed := a.rawMapRanges_of_rangesClosed hc (rangeAt 0 (r :: rs))
    have comm := Ty.substAt_mapRanges a 0 ts [] (rangeAt 0 (r :: rs))
    rw [show a.mapRanges (rangeAt 0 (r :: rs)) = a.norm from congrArg Ty.norm closed] at comm
    have hn : ts.map (rangeTy (r :: rs)) = Ty.normTys (ts.map (Ty.rawMapRanges (rangeAt 0 (r :: rs)))) := by
      rw [Ty.normTys_eq_map, List.map_map]
      rfl
    rw [hn, Ty.subst_norm_images]
    simpa only [rangeTy, Ty.instR, Ty.substRAt, Ty.subst, Ty.substAt_norm_source,
      List.map_nil] using comm

/-- 型引数の代入は、呼出し元の範囲の具体化と交換する。 -/
theorem rangeTy_subst (rs : List RangeExpr) (a : Ty) (ts : List Ty) :
    rangeTy rs (a.subst ts []) = (rangeTy rs a).subst (ts.map (rangeTy rs)) [] := by
  cases rs with
  | nil =>
    have hr : rangeTy [] = id := rfl
    simp only [rangeTy, hr, List.map_id]
  | cons r rs =>
    have comm := Ty.substAt_mapRanges a 0 ts [] (rangeAt 0 (r :: rs))
    have hn : ts.map (rangeTy (r :: rs)) = Ty.normTys (ts.map (Ty.rawMapRanges (rangeAt 0 (r :: rs)))) := by
      rw [Ty.normTys_eq_map, List.map_map]
      rfl
    rw [hn, Ty.subst_norm_images]
    simpa only [rangeTy, Ty.instR, Ty.substRAt, Ty.subst, List.map_nil] using comm

/-- 開いた範囲の列で置き換えた実装の対象型は、呼出し元の範囲の具体化で、閉じた範囲の列で具体化した対象型になる。 -/
theorem targetOpen_subst_range {ks xs σ ts} {is : ImplSig}
    (hx : RangeArguments ks xs is.rparams) (hr : RangesFit σ ks)
    (hs : is.target.RangesScoped is.rparams.length) :
    rangeTy σ ((is.targetOpen xs).subst ts []) =
      (is.targetAt (xs.map (closeRange σ))).subst (ts.map (rangeTy σ)) [] := by
  cases xs with
  | nil =>
    have hk : is.rparams.length = 0 := hx.1.symm
    simp only [ImplSig.targetOpen, List.map_nil, ImplSig.targetAt]
    exact rangeTy_subst_closed σ is.target (hk ▸ hs) ts
  | cons x xs =>
    rw [rangeTy_subst]
    congr 1
    have he := openRangeTy_instR (a := is.target) hx hr hs
    simp only [ImplSig.targetOpen, List.map_cons, ImplSig.targetAt] at he ⊢
    cases σ with
    | nil =>
      simp only [rangeTy]
      rw [← he]
      simp only [Ty.instR, Ty.substRAt, Ty.mapRanges, rangeAt_nil, Ty.rawMapRanges_id, Ty.norm_idem]
    | cons s σ => exact he

/-- 種類の合う閉じた範囲の列で具体化した対象型は、範囲の深さ 0 で整形式である。 -/
theorem ImplSig.targetAt_wf {is : ImplSig} {rs : List RangeExpr} {nt : Nat}
    (h : is.target.WF is.rparams.length nt 0) (hr : RangesFit rs is.rparams) :
    (is.targetAt rs).WF 0 nt 0 := by
  cases rs with
  | nil =>
    have hk : is.rparams.length = 0 := by simpa using hr.1.symm
    simpa only [ImplSig.targetAt, hk] using h
  | cons r rs =>
    show ((is.target.rawMapRanges (rangeAt 0 (r :: rs))).norm).WF 0 nt 0
    exact annotation_range_wf _ h _ (fun ix hix =>
      (RangeMapOk.of_rangeAt hr.2.2).wf_mapIx (by rw [hr.1]; exact hix))

theorem range_types_kinded {P C ts kinds} (h : TypeArgsKinded P C ts kinds) (rs : List RangeExpr) :
    TypeArgsKinded P C (ts.map (rangeTy rs)) kinds := by
  refine ⟨by simpa only [List.length_map] using h.1, ?_⟩
  intro i a k ha hk
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp (by simpa only [List.getElem?_map] using ha)
  obtain ⟨hbkind, hbordinary⟩ := h.2 i b k hb hk
  cases rs with
  | nil => exact ⟨hbkind, hbordinary⟩
  | cons r rs => exact ⟨(hbkind.rawMapRanges (rangeAt 0 (r :: rs))).norm,
      fun hvalue => rangeTy_ordinary (hbordinary hvalue) (r :: rs)⟩

private theorem dictTys_rangesClosed (is : ImplSig) : ∀ a ∈ is.dictTys, a.RangesScoped 0 := by
  intro a ha
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp ha
  trivial

private theorem val_rangesList_eq (rs : List RangeExpr) (vs : List Val) :
    (match rs with | [] => vs | _ => Val.mapRangesListN (rangeAt 0 rs) vs) = vs.map (Val.instR rs) := by
  cases rs with
  | nil => exact (List.map_id vs).symm
  | cons r rs =>
    induction vs with
    | nil => rfl
    | cons v vs ih => simp only [Val.mapRangesListN, List.map_cons, Val.instR, Val.substR] at ih ⊢; rw [ih]

theorem val_dict_instR (rs : List RangeExpr) (i : ImplName) (ts : List Ty) (vs : List Val) :
    (Val.dict i ts vs).instR rs = .dict i (ts.map (rangeTy rs)) (vs.map (Val.instR rs)) := by
  cases rs with
  | nil =>
    have ht : rangeTy [] = id := rfl
    have hv : Val.instR [] = id := by funext v; exact Val.instR_nil v
    simp only [Val.instR_nil, ht, hv, List.map_id]
  | cons r rs =>
    simp only [Val.instR, Val.substR, Val.mapRangesN]
    congr 1
    exact val_rangesList_eq (r :: rs) vs

theorem val_super_instR (rs : List RangeExpr) (v : Val) (cl : ClassName) :
    (Val.super v cl).instR rs = .super (v.instR rs) cl := by cases rs <;> rfl

theorem val_var_instR (rs : List RangeExpr) (i : Nat) : (Val.var i).instR rs = .var i := by cases rs <;> rfl

/-- 開いた範囲の列を持つ辞書の値の範囲の具体化。 -/
theorem val_dict_instR_ranges {ks xs kinds} (σ : Instance ks) (hx : RangeArguments ks xs kinds)
    (i : ImplName) (ts : List Ty) (vs : List Val) :
    (Val.dict i ts vs xs).instR σ.val =
      .dict i (ts.map (rangeTy σ.val)) (vs.map (Val.instR σ.val)) ((xs.map (closeRange σ.val)).map RangeIx.fixed) := by
  rw [← ranges_close hx σ.property]
  cases hσ : σ.val with
  | nil =>
    have hid : ∀ ix : RangeIx, ix.inst [] = ix := by
      intro ix; cases ix <;> simp [RangeIx.inst]
    have ht : rangeTy [] = id := rfl
    have hv : Val.instR [] = id := by funext v; exact Val.instR_nil v
    simp only [Val.instR_nil, ht, hv, List.map_id, hid, List.map_id']
  | cons r rs =>
    simp only [Val.instR, Val.substR, Val.mapRangesN, mapIx_rangeAt]
    congr 1
    exact val_rangesList_eq (r :: rs) vs

mutual
  theorem DictEv.HasType.core {P B ks Q C Γ Φ d a D}
      (h : DictEv.HasType D B ks C Γ d a) (hR : D.Realizes P) (σ : Instance ks) :
      HasTypeVQ P B StoreTy.empty Q C (rangeCtx σ.val Γ) Φ (d.toVal.instR σ.val) (rangeTy σ.val a) := by
    match h with
    | .impl (is := is) (ts := ts) (xs := xs) hi hs ht hk hw ht' hclosed hds ha hx =>
      obtain ⟨id, hid, htp, hdp, hcl, htg⟩ := hR.impls _ is hi
      have hrp : id.rparams = is.rparams := hR.implRanges _ is hi id hid
      have hdt : id.dictTys = is.dictTys := by simp only [ImplDecl.dictTys, ImplSig.dictTys, hdp]
      have hfit : RangesFit (xs.map (closeRange σ.val)) is.rparams := ranges_fit_close hx σ.property
      have hta : id.targetAt (xs.map (closeRange σ.val)) = is.targetAt (xs.map (closeRange σ.val)) := by
        cases xs.map (closeRange σ.val) <;> simp only [ImplDecl.targetAt, ImplSig.targetAt, htg]
      have hargs := DictEv.HasTypes.core (Q := Q) (Φ := Φ) hds hR σ
      have he : (is.dictTys.map (Ty.subst ts [])).map (rangeTy σ.val) =
          is.dictTys.map (Ty.subst (ts.map (rangeTy σ.val)) []) := by
        rw [List.map_map]
        exact List.map_congr_left (fun a ha => rangeTy_subst_closed σ.val a (dictTys_rangesClosed is a ha) ts)
      rw [he] at hargs
      have hann := annotation (B := B) (annotation_sameTypes ha hR.types) σ
      rw [rangeTy_dict, targetOpen_subst_range hx σ.property hclosed] at hann
      simp only [DictEv.toVal]
      rw [val_dict_instR_ranges σ hx, rangeTy_dict, targetOpen_subst_range hx σ.property hclosed]
      rw [← hcl, ← hta] at hann ⊢
      refine .V_Dict hid (htp ▸ hs σ) ?_ (by rw [htp]; exact range_types_kinded (hk.sameTypes hR.types) σ.val)
        (by rw [hdt, htp]; exact hw) (by rw [htp, hta]; exact ImplSig.targetAt_wf ht' hfit) ?_ hann (hrp ▸ hfit)
      · intro a ha
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
        exact annotation (B := B) (annotation_sameTypes (ht b hb) hR.types) σ
      · rw [hdt]; exact hargs
    | .local hj =>
      simp only [DictEv.toVal, val_var_instR, rangeTy_dict]
      exact .V_Var (by simpa only [rangeTy_dict] using rangeCtx_lookup hj σ.val)
        (by intro b t e; simp [Ty.core])
    | .clause hj =>
      simp only [DictEv.toVal, val_var_instR, rangeTy_dict]
      exact .V_Var (by simpa only [rangeTy_dict] using rangeCtx_lookup hj σ.val)
        (by intro b t e; simp [Ty.core])
    | .super hd hc hs hτ =>
      simp only [DictEv.toVal, val_super_instR, rangeTy_dict]
      exact .V_Super (by simpa only [rangeTy_dict] using DictEv.HasType.core (Q := Q) (Φ := Φ) hd hR σ)
        (hR.classes ▸ hc) hs (rangeCtx_declared (B := B) (hτ.sameTypes hR.types) σ.val)
  theorem DictEv.HasTypes.core {P B ks Q C Γ Φ ds as D}
      (h : DictEv.HasTypes D B ks C Γ ds as) (hR : D.Realizes P) (σ : Instance ks) :
      HasTypeVsQ P B StoreTy.empty Q C (rangeCtx σ.val Γ) Φ
        ((Surface.DictEv.toValList ds).map (Val.instR σ.val)) (as.map (rangeTy σ.val)) := by
    match h with
    | .nil => exact .nil
    | .cons hd hds => exact .cons (DictEv.HasType.core (Q := Q) (Φ := Φ) hd hR σ) (DictEv.HasTypes.core (Q := Q) (Φ := Φ) hds hR σ)
end

/-- 空の範囲文脈は、空の範囲の列だけで具体化する。 -/
theorem rangesFit_nil : RangesFit [] [] :=
  ⟨rfl, by intro i r k h; simp at h, by intro r h; simp at h⟩

mutual
  /-- 空の範囲文脈の辞書の型付けは、閉じた辞書の型付け（`Rules.lean` の `DictEv.HasType`）である。
  空の範囲文脈では実装の範囲パラメータへ渡す範囲の列が全て閉じており、範囲の列で置き換えた対象型は
  閉じた範囲の列で具体化した対象型と同じである（設計書 01-12「Type classes」の V-Dict）。 -/
  theorem DictEv.HasType.closed {D B C Γ d a}
      (h : DictEv.HasType D B [] C Γ d a) : Surface.DictEv.HasType D B C Γ d a := by
    match h with
    | .impl (is := is) (ts := ts) (xs := xs) hi hs ht hk hw ht' hclosed hds ha hx =>
      have hid : ∀ ix : RangeIx, ix.inst [] = ix := by
        intro ix; cases ix <;> simp [RangeIx.inst]
      have hxs : xs = (xs.map (closeRange [])).map RangeIx.fixed := by
        have he := ranges_close hx rangesFit_nil
        simpa only [hid, List.map_id'] using he
      have hfit : RangesFit (xs.map (closeRange [])) is.rparams := ranges_fit_close hx rangesFit_nil
      have hty : (is.targetOpen xs).subst ts [] = (is.targetAt (xs.map (closeRange []))).subst ts [] := by
        have he := targetOpen_subst_range (ts := ts) hx rangesFit_nil hclosed
        have hr : rangeTy [] = id := rfl
        rw [hr, List.map_id] at he
        exact he
      have hsat : SatAll B C ts is.tparams := by
        have h0 : SatAll B C (ts.map (rangeTy [])) is.tparams := hs ⟨[], rangesFit_nil⟩
        have hr : rangeTy [] = id := rfl
        simpa only [hr, List.map_id] using h0
      have hann : TypeAnnotations D.core C Γ ts := fun t htm => Ty.annotationR_nil.mp (ht t htm)
      have hdict : Ty.Annotation D.core C Γ (.dict is.cls ((is.targetAt (xs.map (closeRange []))).subst ts [])) := by
        rw [← hty]; exact Ty.annotationR_nil.mp ha
      have hres := Surface.DictEv.HasType.impl (B := B) hi hsat hann hk hw (ImplSig.targetAt_wf ht' hfit)
        (DictEv.HasTypes.closed hds) hdict hfit
      rw [hty]
      rw [← hxs] at hres
      exact hres
    | .local hj => exact .local hj
    | .clause hj => exact .clause hj
    | .super hd hc hs hτ => exact .super (DictEv.HasType.closed hd) hc hs hτ
  theorem DictEv.HasTypes.closed {D B C Γ ds as}
      (h : DictEv.HasTypes D B [] C Γ ds as) : Surface.DictEv.HasTypes D B C Γ ds as := by
    match h with
    | .nil => exact .nil
    | .cons hd hds => exact .cons (DictEv.HasType.closed hd) (DictEv.HasTypes.closed hds)
end

end
end Benitoite.Release.Refinement.Surface.OpenSurface
