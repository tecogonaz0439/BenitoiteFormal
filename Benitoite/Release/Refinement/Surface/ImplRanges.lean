import Benitoite.Release.Refinement.Surface.OpenSurfaceDict
import Benitoite.Release.Refinement.Surface.ClauseRangeExchange
import Benitoite.Release.Refinement.RangeValueShift
import Benitoite.Release.Refinement.TypeValueExchange
import Benitoite.Release.Refinement.MethodArguments
import Benitoite.Release.Refinement.TypeSubstCallSites
import Benitoite.Release.Refinement.Surface.ScopeShift
import Benitoite.Release.Refinement.Surface.Property1Partial

/-! # 範囲で量化した実装の本体と上位の辞書の具体化（設計書 01-12「Type classes」D-Impl）

表層は、実装のメソッドの本体を、メソッド自身の範囲パラメータの外側に実装の範囲パラメータを置いた範囲文脈で一度だけ
検査する。核は、実装の範囲パラメータを先に閉じた範囲で具体化した本体を、メソッド自身の範囲パラメータについて検査する。
この文書は、二つの判断の間の範囲の具体化の交換を示す。
-/
namespace Benitoite.Release.Refinement.Surface
noncomputable section

/-- メソッドの本体を検査する範囲文脈。メソッド自身の範囲パラメータの外側に実装の範囲パラメータを置く。範囲パラメータを
持たない実装では、メソッド自身の範囲パラメータだけである。 -/
def implMethodRanges (ks : List Scope.Domain.Kind) (ms : MethSig) : List Scope.Domain.Kind :=
  match ks with | [] => ms.rkinds | _ => ms.rkinds ++ ks

/-- メソッドの本体の範囲文脈で読む実装の対象型。実装の範囲変数をメソッドの範囲パラメータの数だけ外側へ移す。 -/
def implMethodTarget (ks : List Scope.Domain.Kind) (target : Ty) (ms : MethSig) : Ty :=
  match ks with | [] => target | _ => target.shiftR ms.rkinds.length 0

@[simp] theorem implMethodRanges_length (ks : List Scope.Domain.Kind) (ms : MethSig) :
    (implMethodRanges ks ms).length = ms.rkinds.length + ks.length := by
  cases ks <;> simp [implMethodRanges]

theorem telBinders_implMethodTel (k g : Nat) (T : Ty) (ms : MethSig) (hn : NamesWF ms.names ms.params) :
    telBinders (Tel.shiftV k 0 (Tel.bind (typeEnvAt g [T] []) ms.tel)) = ms.params.length := by
  rw [telBinders_shiftV, telBinders_bind, MethSig.tel, telBinders_signatureTel _ _ _ _ hn.1]

/-- クラスの宣言の整形式から、メソッドの依存列がメソッド自身の範囲変数だけを読むことを取り出す。 -/
theorem MethSig.Scoped.tel_rangesScoped {P : Refinement.Program} {k : TyKind} {ms : MethSig} (h : ms.Scoped P k) :
    ms.tel.RangesScoped ms.rkinds.length := h.2.1.2.2

/-- メソッド自身の範囲パラメータを持たないか、実装が範囲パラメータを持たないとき、メソッドの範囲文脈で読む対象型の代入は
対象型そのものの代入と同じ依存列を作る。 -/
theorem implMethodTarget_bind {ks : List Scope.Domain.Kind} {target : Ty} {ms : MethSig}
    (h : ks = [] ∨ ms.rkinds = []) (g : Nat) (t : Tel) :
    Tel.bind (typeEnvAt g [implMethodTarget ks target ms] []) t = Tel.bind (typeEnvAt g [target] []) t := by
  cases ks with
  | nil => rfl
  | cons k ks =>
    have hk : ms.rkinds = [] := h.resolve_left (by simp)
    have hid : (fun i => RangeIx.rvar (shiftIndex 0 0 i)) = RangeIx.rvar := by
      funext i; simp [shiftIndex]
    have he : implMethodTarget (k :: ks) target ms = target.norm := by
      simp only [implMethodTarget, hk, List.length_nil, Ty.shiftR, Ty.mapRanges, hid, Ty.rawMapRanges_id]
    rw [he]
    have hn := Tel.substAt_norm_images_all t g [target] []
    simpa only [Tel.substAt, List.map_cons, List.map_nil] using hn

theorem RangesFit.append {rs rs' : List RangeExpr} {ks ks' : List Scope.Domain.Kind}
    (h : RangesFit rs ks) (h' : RangesFit rs' ks') : RangesFit (rs ++ rs') (ks ++ ks') := by
  refine ⟨by simp [h.1, h'.1], ?_, ?_⟩
  · intro i r k hr hk
    by_cases hi : i < rs.length
    · rw [List.getElem?_append_left hi] at hr
      rw [List.getElem?_append_left (h.1 ▸ hi)] at hk
      exact h.2.1 i r k hr hk
    · rw [List.getElem?_append_right (by omega)] at hr
      rw [List.getElem?_append_right (by rw [← h.1]; omega)] at hk
      rw [h.1] at hr
      exact h'.2.1 _ r k hr hk
  · intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact h.2.2 r hr
    · exact h'.2.2 r hr

/-- 全ての適合する具体化での本体の判断から、範囲文脈の判断を得る。 -/
theorem TelBodyTyR.of_instances {P B Ψ Q ks C Γ Φ t body}
    (h : ∀ rs, RangesFit rs ks → TelBodyTy P B Ψ Q C (rangeCtx rs Γ) Φ (rangeTel rs t) (body.instR rs)) :
    TelBodyTyR P B Ψ Q ks C Γ Φ t body := by
  by_cases hk : ks = []
  · subst ks
    have h0 := h [] (RangesFit.nil_iff.mpr rfl)
    simpa only [TelBodyTyR, ite_true, rangeCtx, rangeTel, Comp.instR_nil] using h0
  · simp only [TelBodyTyR, hk, ite_false]
    exact h

/-- 外側の範囲変数を先に具体化してから内側を具体化した本体は、二つの列を並べて一度に具体化した本体と等しい。 -/
theorem Comp.instR_substR_split (m : Comp) (rs rsI : List RangeExpr) :
    (m.substR rs.length rsI).instR rs = m.instR (rs ++ rsI) := by
  cases rsI with
  | nil => simp only [Comp.substR, List.append_nil]
  | cons r rsI =>
    cases rs with
    | nil => simp only [Comp.instR, Comp.substR, List.nil_append, List.length_nil]
    | cons q rs =>
      simp only [Comp.instR, Comp.substR, List.cons_append]
      rw [Comp.mapRangesN_comp]
      congr 1
      funext i
      by_cases hi : i < rs.length + 1
      · have h1 : (q :: (rs ++ r :: rsI))[i]? = (q :: rs)[i]? := by
          rw [← List.cons_append]; exact List.getElem?_append_left (by simpa using hi)
        simp only [rangeAt, List.length_cons, hi, ite_true, mapIx, Nat.not_lt_zero, ite_false,
          Nat.sub_zero, h1]
      · have h1 : (q :: (rs ++ r :: rsI))[i]? = (r :: rsI)[i - (rs.length + 1)]? := by
          rw [← List.cons_append]
          simpa using List.getElem?_append_right (l₁ := q :: rs) (l₂ := r :: rsI) (by simp; omega)
        have h2 : (q :: rs)[i]? = none := List.getElem?_eq_none (by simp; omega)
        cases h3 : (r :: rsI)[i - (rs.length + 1)]? with
        | none =>
          simp only [rangeAt, List.length_cons, hi, ite_false, h3, mapIx, Nat.not_lt_zero,
            Nat.sub_zero, h2, h1]
        | some x =>
          simp only [rangeAt, List.length_cons, hi, ite_false, h3, mapIx, Nat.not_lt_zero,
            Nat.sub_zero, h1]

private theorem ty_mapRanges_congr {nr : Nat} {ρ σ : Nat → RangeIx}
    (a : Ty) (h : a.RangesScoped nr) (he : ∀ i, i < nr → ρ i = σ i) :
    a.mapRanges ρ = a.mapRanges σ :=
  congrArg Ty.norm (Ty.rawMapRanges_congr_of_rangesScoped a h ρ σ he)

private theorem tel_mapRanges_congr {nr : Nat} {ρ σ : Nat → RangeIx}
    (t : Tel) (h : t.RangesScoped nr) (he : ∀ i, i < nr → ρ i = σ i) :
    Tel.mapRanges ρ t = Tel.mapRanges σ t :=
  congrArg Tel.norm (Tel.rawMapRanges_congr_of_rangesScoped t h ρ σ he)

/-- 型クラスの引数を一つの型で代入した依存列の範囲写像は、代入する型の範囲写像と交換する。 -/
theorem tel_mapRanges_bind_one (ρ : Nat → RangeIx) (g : Nat) (T : Ty) (t : Tel) :
    Tel.mapRanges ρ (Tel.bind (typeEnvAt g [T] []) t) =
      Tel.bind (typeEnvAt g [T.mapRanges ρ] []) (Tel.mapRanges ρ t) := by
  have h : Tel.mapRanges ρ (Tel.bind (typeEnvAt g [T] []) t) =
      Tel.bind ((typeEnvAt g [T] []).mapRanges ρ) (Tel.mapRanges ρ t) := by
    simp only [Tel.mapRanges, Tel.bind, Tel.norm_rawMapRanges, Tel.norm_rawBind]
    rw [Tel.rawBind_mapRanges t _ rfl rfl ρ]
  rw [h, typeEnvAt_mapRanges]
  have hn := Tel.substAt_norm_images_all (Tel.mapRanges ρ t) g [T.rawMapRanges ρ] []
  simpa only [Tel.substAt, List.map_cons, List.map_nil, Ty.mapRanges] using hn.symm

theorem rangeTel_of_ne_nil {rs : List RangeExpr} (h : rs ≠ []) (t : Tel) :
    rangeTel rs t = Tel.mapRanges (rangeAt 0 rs) t := by
  cases rs with
  | nil => exact absurd rfl h
  | cons _ _ => rfl

/-- メソッドの範囲と実装の範囲を並べた具体化は、実装の範囲を先に具体化した対象型で代入した依存列の、メソッドの範囲の
具体化と等しい。 -/
theorem tel_range_split (n g : Nat) (target : Ty) (tel : Tel) (rs rsI : List RangeExpr)
    (hI : rsI ≠ []) (htg : target.RangesScoped rsI.length) (htel : tel.RangesScoped rs.length) :
    rangeTel (rs ++ rsI) (Tel.shiftV n 0 (Tel.bind (typeEnvAt g [target.shiftR rs.length 0] []) tel)) =
      rangeTel rs (Tel.shiftV n 0 (Tel.bind (typeEnvAt g [target.instR rsI] []) tel)) := by
  have hne : rs ++ rsI ≠ [] := by simp [hI]
  -- 対象型: 移した範囲変数は、並べた列の後ろの部分で具体化される。
  have htarget : (target.shiftR rs.length 0).mapRanges (rangeAt 0 (rs ++ rsI)) = target.instR rsI := by
    simp only [Ty.shiftR, Ty.instR, Ty.substRAt, Ty.mapRanges_comp]
    apply ty_mapRanges_congr target htg
    intro i hi
    have hj : rs.length + i < (rs ++ rsI).length := by simp; omega
    simp only [mapIx, shiftIndex, Nat.not_lt_zero, ite_false, rangeAt, Nat.sub_zero]
    rw [show i + rs.length = rs.length + i by omega, List.getElem?_append_right (by omega),
      show rs.length + i - rs.length = i by omega, List.getElem?_eq_getElem hi]
  -- 依存列: メソッドの範囲変数だけを読む。
  have htelEq : Tel.mapRanges (rangeAt 0 (rs ++ rsI)) tel = Tel.mapRanges (rangeAt 0 rs) tel := by
    apply tel_mapRanges_congr tel htel
    intro i hi
    simp only [rangeAt, Nat.not_lt_zero, ite_false, Nat.sub_zero, List.getElem?_append_left hi]
  -- 実装の範囲で閉じた対象型は、メソッドの範囲の具体化で変わらない。
  have hclosed : (target.instR rsI).mapRanges (rangeAt 0 rs) = target.instR rsI := by
    simp only [Ty.instR, Ty.substRAt, Ty.mapRanges_comp]
    apply ty_mapRanges_congr target htg
    intro i hi
    simp [rangeAt, mapIx, List.getElem?_eq_getElem hi]
  have hl : rangeTel (rs ++ rsI) (Tel.shiftV n 0 (Tel.bind (typeEnvAt g [target.shiftR rs.length 0] []) tel)) =
      Tel.shiftV n 0 (Tel.bind (typeEnvAt g [target.instR rsI] []) (Tel.mapRanges (rangeAt 0 rs) tel)) := by
    rw [rangeTel_of_ne_nil hne, Surface.OpenRangeRename.tel_mapRanges_shift, tel_mapRanges_bind_one, htarget, htelEq]
  rw [hl]
  cases rs with
  | nil =>
    simp only [rangeTel, rangeAt_nil]
    congr 1
    simp only [Tel.mapRanges, Tel.rawMapRanges_id]
    exact Tel.bind_norm tel _
  | cons r rs =>
    show _ = Tel.mapRanges (rangeAt 0 (r :: rs)) _
    rw [Surface.OpenRangeRename.tel_mapRanges_shift, tel_mapRanges_bind_one, hclosed]

/-- 上位の辞書を型付ける辞書の文脈は、実装の範囲の具体化で変わらない。 -/
theorem implSuper_context_range_fixed (id : Refinement.ImplDecl) (rs : List RangeExpr) :
    rangeCtx rs (bindParams [] id.dictTys) = bindParams [] id.dictTys := by
  cases rs with
  | nil => rfl
  | cons r rs =>
    simp only [rangeCtx, Ctx.mapRanges, bindParams, List.map_nil,
      List.append_nil, List.map_reverse, List.map_map, Function.comp_def]
    congr 1
    apply List.map_congr_left
    intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    simp [Ty.bind, Ty.rawBind, Ty.norm, Ty.rawMapRanges, Ty.mapRanges, Ty.shiftV, shiftIndex]

/-- 表層の一度の検査から、核の実装の範囲の全ての具体化でのメソッドの本体の判断を得る。 -/
theorem implMethod_body_split {P B Q C n g ks target} {ms : MethSig} {cid : Refinement.ImplDecl} {body : Comp}
    {rsI : List RangeExpr}
    (hd : TelBodyTyR P B StoreTy.empty Q (implMethodRanges ks ms) C
      (bindParams [] (cid.dictTys.map (Ty.shift g 0))) []
      (Tel.shiftV n 0 (Tel.bind (typeEnvAt g [implMethodTarget ks target ms] []) ms.tel)) body)
    (hI : RangesFit rsI ks) (htel : ms.tel.RangesScoped ms.rkinds.length)
    (htg : target.RangesScoped ks.length) :
    TelBodyTyR P B StoreTy.empty Q ms.rkinds C (bindParams [] (cid.dictTys.map (Ty.shift g 0))) []
      (Tel.shiftV n 0 (Tel.bind (typeEnvAt g [rangeTy rsI target] []) ms.tel))
      (body.substR ms.rkinds.length rsI) := by
  cases ks with
  | nil =>
    have hr : rsI = [] := List.eq_nil_of_length_eq_zero hI.1
    subst rsI
    simpa only [implMethodRanges, implMethodTarget, rangeTy, Comp.substR] using hd
  | cons k ks =>
    have hne : rsI ≠ [] := by
      intro h; subst h; exact absurd hI.1 (by simp)
    apply TelBodyTyR.of_instances
    intro rs hr
    have hfit : RangesFit (rs ++ rsI) (implMethodRanges (k :: ks) ms) := RangesFit.append hr hI
    have h := hd.instR hfit
    have hlen : rs.length = ms.rkinds.length := hr.1
    rw [Refinement.ImplDecl.method_context_range_fixed, ← Comp.instR_substR_split] at h
    rw [Refinement.ImplDecl.method_context_range_fixed]
    have htg' : target.RangesScoped rsI.length := by rw [hI.1]; exact htg
    have htel' : ms.tel.RangesScoped rs.length := by rw [hlen]; exact htel
    have hsplit := tel_range_split n g target ms.tel rs rsI hne htg' htel'
    have hrt : rangeTy rsI target = target.instR rsI := by
      cases rsI with
      | nil => exact absurd rfl hne
      | cons _ _ => rfl
    simp only [implMethodTarget] at h
    rw [← hlen, hsplit, hlen] at h
    rw [hrt]
    exact h

end
end Benitoite.Release.Refinement.Surface
