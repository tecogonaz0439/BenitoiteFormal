import Benitoite.Release.Refinement.ReflectLeafFieldMono

/-!
# 一方向の照らし `ReflectLeaf.fits` の健全性

結果の篩の葉は、範囲の主張 `(u, a)` の型 `a`（呼ぶ側の型変数を持ち、外の閉じた型引数 `ts_out` で読む）と、呼ばれる側の
仮引数の型 `p` を葉の型引数 `ts` で具体化した型を、`ReflectLeaf.fits` で一方向に照らす。照らしが真なら、呼ぶ側の像の環境
`η₁` での `a` の意味から、前の引数の置換 `σ` の像の環境での `p` の意味（型引数は証人の列 `ReflectLeaf.witnesses ts_out ts`）
を得る。

- 型変数の位置は、葉の型引数を型へ戻した型（`ReflectLeaf.openTy`）と照らす。その型の意味から、外の型引数で閉じた型
  （`ErasedTy.closeWith`）の意味を得る（`ReflectLeaf.fits_openTy_sound`）。
- 篩の位置は、具体化した篩の連言を置換で写した述語が `a` の篩の連言に構文で入ることから、像の環境で真になる。仮引数の型の
  篩は署名に型変数を持たない（`d.declSigsClosed?`）ので、具体化は読みを変えない。
- data の型は、型引数の列の一方向の対応から欄の型の対応を得る（`MathMeaning.data_of_args`）。
- `top = true` の照らしは、仮引数の型の最上位の篩を除いた型（`Ty.core`）の意味を与える（`ReflectLeaf.fits_top_sound`）。
-/
namespace Benitoite.Release.Refinement
namespace ReflectLeaf

/-! ## 生の代入と篩・核 -/

/-- 値の置換が恒等の生の代入は、型の篩の連言を保つ。 -/
theorem mem_refinementPredicates_rawBind {θ : SubstEnv} (hv : θ.values = (fun i => some (.var i))) :
    (a : Ty) → ∀ r ∈ a.refinementPredicates, r ∈ (a.rawBind θ).refinementPredicates
  | .refined a p, r, hr => by
    simp only [Ty.rawBind, hv, upValues_id, predBind_id, Ty.refinementPredicates, List.mem_append] at hr ⊢
    rcases hr with hr | hr
    · exact Or.inl (mem_refinementPredicates_rawBind hv a r hr)
    · exact Or.inr hr
  | .base _, r, hr | .opaque .., r, hr | .data .., r, hr | .list _, r, hr | .fn .., r, hr | .tvar _, r, hr
  | .reference _, r, hr | .lazy _, r, hr | .cont .., r, hr | .map .., r, hr | .set _, r, hr | .bytes, r, hr
  | .dict .., r, hr | .tapp .., r, hr | .ctor _, r, hr | .dependentFn _, r, hr | .external .., r, hr
  | .scoped .., r, hr | .pathBases, r, hr | .scopePattern _, r, hr => by
    simp [Ty.refinementPredicates] at hr

/-- 生の代入の意味は、篩の連言の読みを含む。 -/
theorem pred_of_rawBind {cons ι η o} {θ : SubstEnv} (hv : θ.values = (fun i => some (.var i))) {a : Ty}
    (h : MathMeaning cons ι η (a.rawBind θ) o) {r : Pred} (hr : r ∈ a.refinementPredicates) :
    r.interpret ι (η.withSelf o) = true := by
  cases h with
  | mk _ hp =>
    rw [Ty.predicates_norm] at hp
    exact hp r (mem_refinementPredicates_rawBind hv a r hr)

/-- 値の置換が恒等の生の代入の意味は、核の型の生の代入の意味を含む。 -/
theorem core_of_rawBind {cons ι η o} {θ : SubstEnv} (hv : θ.values = (fun i => some (.var i))) :
    (a : Ty) → MathMeaning cons ι η (a.rawBind θ) o → MathMeaning cons ι η (a.core.rawBind θ) o
  | .refined a p, h => by
    simp only [Ty.rawBind, hv, upValues_id, predBind_id, Ty.core] at h ⊢
    exact core_of_rawBind hv a (MathMeaning.refined_iff.mp h).1
  | .base _, h | .opaque .., h | .data .., h | .list _, h | .fn .., h | .tvar _, h | .reference _, h | .lazy _, h
  | .cont .., h | .map .., h | .set _, h | .bytes, h | .dict .., h | .tapp .., h | .ctor _, h | .dependentFn _, h
  | .external .., h | .scoped .., h | .pathBases, h | .scopePattern _, h => h

/-- 署名の閉じた述語の連言の項も、署名が閉じている。 -/
theorem predSigsClosed_of_mem_conjuncts :
    (p : Pred) → Surface.CheckVariance.predSigsClosed p = true → ∀ q ∈ p.conjuncts,
      Surface.CheckVariance.predSigsClosed q = true
  | .truth, _, q, hq => by simp [Pred.conjuncts] at hq
  | .and p₁ p₂, h, q, hq => by
    simp only [Surface.CheckVariance.predSigsClosed, Bool.and_eq_true] at h
    simp only [Pred.conjuncts, List.mem_append] at hq
    rcases hq with hq | hq
    · exact predSigsClosed_of_mem_conjuncts p₁ h.1 q hq
    · exact predSigsClosed_of_mem_conjuncts p₂ h.2 q hq
  | .falsity, h, q, hq | .eq _ _, h, q, hq | .le _ _, h, q, hq | .lt _ _, h, q, hq | .compare _ _ _ _, h, q, hq
  | .obsEq _ _ _, h, q, hq | .floatClass _ _ _, h, q, hq | .decimalRepresented _, h, q, hq
  | .charactersIn _ _ _, h, q, hq | .member _ _ _, h, q, hq | .constructorIs _ _, h, q, hq | .or _ _, h, q, hq
  | .not _, h, q, hq => by
    simp only [Pred.conjuncts, List.mem_singleton] at hq
    subst hq; exact h

/-- 外の型引数の代入の環境（外の型変数の位置に `ts_out` の要素）。 -/
abbrev outerEnv (ts_out : List Ty) : SubstEnv := typeEnvAt 0 ts_out []

/-- 篩の無い、data でもリストでもない型への照らしの最後の場合: 照らす型の sort を、主張の型が持つ。 -/
theorem other_sound {cons ι η₁ η₂ o} {θ : SubstEnv} {a b : Ty} (hp : b.refinementPredicates = [])
    (hd : b.sort? ≠ some .data) (hl : b.sort? ≠ some .list)
    (hf : ∀ s, b.sort? = some s → a.sort? = some s) (hm : MathMeaning cons ι η₁ (a.rawBind θ) o) :
    MathMeaning cons ι η₂ b o := by
  cases hps : b.sort? with
  | none => exact MathMeaning.of_unobserved hps hp
  | some s =>
    have has : a.sort? = some s := hf s hps
    have hra : (a.rawBind θ).sort? = some s := by
      rw [Ty.sort?_rawBind_of_isSome θ a (by simp [has])]; exact has
    obtain ⟨ob, rfl, hob⟩ := hm.observed hra
    exact MathMeaning.of_scalar hps (fun e => hd (by rw [hps, e])) (fun e => hl (by rw [hps, e])) hob (by simp [hp])

/-- 篩の無い、観測を持たない型の意味は、どの観測でも成り立つ。 -/
theorem closedNoObs_meaning {cons ι η} (o : Option Observation) : MathMeaning cons ι η Ty.closedNoObs o :=
  MathMeaning.of_unobserved (by simp [Ty.closedNoObs, Ty.sort?]) (by simp [Ty.closedNoObs, Ty.refinementPredicates])

/-! ## 型変数の位置: 葉の型引数を型へ戻した型との照らし -/

mutual
  /-- 葉の型引数を型へ戻した型と照らして真なら、主張の型の意味から、外の型引数で閉じた型の意味を得る。 -/
  theorem fits_openTy_sound {cons : ConName → Option ConDecl} (hread : ConsFieldsReadable cons) {ι : SymbolModel}
      (hpar : ∀ τs os, ι.apply (.param 0) τs os = none) {ts_out : List Ty} (hout : ∀ t ∈ ts_out, t.WF 0 0 0)
      {σ : ObservationEnv} {η₁ η₂ : ObservationEnvModel} : (e : ErasedTy) → ∀ (a : Ty) (o : Option Observation),
      fits σ false a (openTy e) = true → MathMeaning cons ι η₁ (a.rawBind (outerEnv ts_out)) o →
        MathMeaning cons ι η₂ (e.closeWith ts_out) o
    | .sort s, a, o, hf, hm => by
      cases s with
      | list =>
        simp only [openTy, «Sort».closedTy, fits] at hf
        split at hf
        · rename_i a' hc
          have hm' := core_of_rawBind rfl a hm
          rw [hc] at hm'
          simp only [Ty.rawBind] at hm'
          simp only [ErasedTy.closeWith, «Sort».closedTy]
          exact MathMeaning.list_mono (n := Observation.optSizeOpt o) (B := Ty.closedNoObs)
            (fun o' _ _ => closedNoObs_meaning o') o (Nat.le_refl _) hm'
        · cases hf
      | data =>
        simp only [openTy, «Sort».closedTy, fits] at hf
        split at hf
        · rename_i d' as hc
          simp only [Bool.and_eq_true, beq_iff_eq, fitsList, List.isEmpty_iff] at hf
          obtain ⟨rfl, rfl⟩ := hf
          have hm' := core_of_rawBind rfl a hm
          rw [hc] at hm'
          simp only [Ty.rawBind, rawBindTys] at hm'
          simp only [ErasedTy.closeWith, «Sort».closedTy]
          exact MathMeaning.data_of_args hread rfl (fun i A B hA _ => by simp at hA) o hm'
        · cases hf
      | integer | character | float64 | float32 | decimal | boolean | unit | string | bytes | map | set | target _ =>
        simp only [openTy, ErasedTy.closeWith, «Sort».closedTy, fits] at hf ⊢
        exact other_sound (by simp [Ty.refinementPredicates]) (by simp [Ty.sort?]) (by simp [Ty.sort?])
          (fun s hs => by rw [hs] at hf; simpa using hf) hm
    | .data d es, a, o, hf, hm => by
      simp only [openTy, fits] at hf
      split at hf
      · rename_i d' as hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hf
        obtain ⟨rfl, hl⟩ := hf
        have hm' := core_of_rawBind rfl a hm
        rw [hc] at hm'
        simp only [Ty.rawBind] at hm'
        obtain ⟨hlen, hall⟩ := fitsList_openTys_sound hread hpar hout es as hl
        simp only [ErasedTy.closeWith]
        refine MathMeaning.data_of_args hread (by simp [rawBindTys_eq_map, hlen]) (fun i A B hA hB o' h' => ?_) o hm'
        rw [rawBindTys_eq_map, List.getElem?_map] at hA
        obtain ⟨a', ha', rfl⟩ := Option.map_eq_some_iff.mp hA
        exact hall i a' B ha' hB o' h'
      · cases hf
    | .list e, a, o, hf, hm => by
      simp only [openTy, fits] at hf
      split at hf
      · rename_i a' hc
        have hm' := core_of_rawBind rfl a hm
        rw [hc] at hm'
        simp only [Ty.rawBind] at hm'
        simp only [ErasedTy.closeWith]
        exact MathMeaning.list_mono (n := Observation.optSizeOpt o)
          (fun o' _ h' => fits_openTy_sound hread hpar hout e a' o' hf h') o (Nat.le_refl _) hm'
      · cases hf
    | .map k v, a, o, hf, hm => by
      simp only [ErasedTy.closeWith]
      simp only [openTy, fits] at hf
      exact other_sound (by simp [Ty.refinementPredicates]) (by simp [Ty.sort?]) (by simp [Ty.sort?])
        (fun s hs => by simp only [Ty.sort?, Option.some.injEq] at hs hf; subst hs; simpa using hf) hm
    | .set b, a, o, hf, hm => by
      simp only [ErasedTy.closeWith]
      simp only [openTy, fits] at hf
      exact other_sound (by simp [Ty.refinementPredicates]) (by simp [Ty.sort?]) (by simp [Ty.sort?])
        (fun s hs => by simp only [Ty.sort?, Option.some.injEq] at hs hf; subst hs; simpa using hf) hm
    | .tvar k, a, o, hf, hm => by
      simp only [openTy, fits] at hf
      split at hf
      · rename_i j hc
        simp only [beq_iff_eq] at hf
        subst hf
        have hm' := core_of_rawBind rfl a hm
        rw [hc] at hm'
        simp only [Ty.rawBind, outerEnv, typeEnvAt, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, shiftTypes_zero]
          at hm'
        simp only [ErasedTy.closeWith]
        split at hm'
        · rename_i hk
          rw [List.getElem?_eq_getElem hk] at hm' ⊢
          exact (MathMeaning.env_iff_of_wf hpar (hout _ (List.getElem_mem hk)) η₁ η₂ o).mp hm'
        · rename_i hk
          rw [List.getElem?_eq_none (Nat.le_of_not_lt hk)]
          exact closedNoObs_meaning o
      · cases hf
    | .other, _, o, _, _ => by
      simp only [ErasedTy.closeWith]
      exact closedNoObs_meaning o
  /-- 列の版: 照らしの列が真なら、長さが等しく、位置ごとに意味を移す。 -/
  theorem fitsList_openTys_sound {cons : ConName → Option ConDecl} (hread : ConsFieldsReadable cons) {ι : SymbolModel}
      (hpar : ∀ τs os, ι.apply (.param 0) τs os = none) {ts_out : List Ty} (hout : ∀ t ∈ ts_out, t.WF 0 0 0)
      {σ : ObservationEnv} {η₁ η₂ : ObservationEnvModel} : (es : ErasedTyList) → ∀ (as : List Ty),
      fitsList σ as (openTys es) = true →
        as.length = (ErasedTyList.closeWith ts_out es).length ∧
          ∀ (i : Nat) (a b : Ty), as[i]? = some a → (ErasedTyList.closeWith ts_out es)[i]? = some b →
            ∀ o, MathMeaning cons ι η₁ (a.rawBind (outerEnv ts_out)) o → MathMeaning cons ι η₂ b o
    | .nil, as, hf => by
      simp only [openTys, fitsList, List.isEmpty_iff] at hf
      subst hf
      exact ⟨rfl, fun i a b ha _ => by simp at ha⟩
    | .cons e es, as, hf => by
      simp only [openTys, fitsList] at hf
      split at hf
      · rename_i a as'
        simp only [Bool.and_eq_true] at hf
        obtain ⟨hlen, hall⟩ := fitsList_openTys_sound hread hpar hout es as' hf.2
        refine ⟨by simp [ErasedTyList.closeWith, hlen], fun i a' b ha hb o h => ?_⟩
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq, ErasedTyList.closeWith] at ha hb
          subst ha; subst hb
          exact fits_openTy_sound hread hpar hout e a o hf.1 h
        | succ i =>
          simp only [List.getElem?_cons_succ, ErasedTyList.closeWith] at ha hb
          exact hall i a' b ha hb o h
      · cases hf
end


/-! ## 仮引数の型との照らし -/

/-- 呼ばれる側の型引数の証人の列の代入の環境。 -/
noncomputable abbrev witnessEnv (ts_out : List Ty) (ts : List ErasedTy) : SubstEnv :=
  typeEnvAt 0 (ReflectLeaf.witnesses ts_out ts) []

theorem rawBind_refined_typeEnvAt (As : List Ty) (a : Ty) (p : Pred) :
    (Ty.refined a p).rawBind (typeEnvAt 0 As []) = .refined (a.rawBind (typeEnvAt 0 As [])) p := by
  simp only [Ty.rawBind]
  rw [show (typeEnvAt 0 As []).values = fun i => some (.var i) from rfl, upValues_id, predBind_id]

/-- 照らしの最後の場合（篩・型変数・リスト・data でない仮引数の型）。 -/
theorem fits_other_sound {cons ι η₁ η₂ o} {θ θ' : SubstEnv} {a p : Ty}
    (hs : (p.rawBind θ').sort? = p.sort?) (hp : (p.rawBind θ').refinementPredicates = [])
    (hd : p.sort? ≠ some .data) (hl : p.sort? ≠ some .list)
    (hf : ∀ s, p.sort? = some s → a.sort? = some s) (hm : MathMeaning cons ι η₁ (a.rawBind θ) o) :
    MathMeaning cons ι η₂ (p.rawBind θ') o :=
  other_sound hp (hs ▸ hd) (hs ▸ hl) (fun s h => hf s (hs ▸ h)) hm

mutual
  /-- 一方向の照らしの健全性（`top = false`）: 仮引数の型 `p` を葉の型引数で具体化した型と照らして真なら、主張の型の意味
  （呼ぶ側の像の環境 `η₁`、外の型引数の代入）から、前の引数の置換の像の環境での `p` の意味（証人の列の代入）を得る。 -/
  theorem fits_sound {cons : ConName → Option ConDecl} (hread : ConsFieldsReadable cons) {ι : SymbolModel}
      (hpar : ∀ τs os, ι.apply (.param 0) τs os = none) {ts_out : List Ty} (hout : ∀ t ∈ ts_out, t.WF 0 0 0)
      {ts : List ErasedTy} {σ : ObservationEnv} {η₁ : ObservationEnvModel} :
      (p : Ty) → Surface.CheckVariance.tySigsClosed p = true → p.ReadPredsAt (fun _ _ => True) →
        ∀ (a : Ty) (o : Option Observation), fits σ false a (instTy ts p) = true →
          MathMeaning cons ι η₁ (a.rawBind (outerEnv ts_out)) o →
          MathMeaning cons ι (σ.imageModel ι η₁) (p.rawBind (witnessEnv ts_out ts)) o
    | .refined p' q, hsc, hrd, a, o, hf, hm => by
      simp only [Surface.CheckVariance.tySigsClosed, Bool.and_eq_true] at hsc
      simp only [instTy, fits, Bool.false_or, Bool.and_eq_true, List.all_eq_true] at hf
      rw [witnessEnv, rawBind_refined_typeEnvAt]
      refine MathMeaning.refined_iff.mpr ⟨fits_sound hread hpar hout p' hsc.1 hrd.1 a o hf.2 hm, fun q'' hq'' => ?_⟩
      have hQ : q''.substTypeAt 0 ts ∈ (q.substTypeAt 0 ts).conjuncts := by
        rw [Pred.substTypeAt, Pred.conjuncts_mapSigs]
        exact List.mem_map_of_mem hq''
      obtain ⟨hb, hany⟩ := hf.1 _ hQ
      obtain ⟨r, hr, hreq⟩ := List.any_eq_true.mp hany
      rw [predEq_spec] at hreq
      have h := pred_of_rawBind rfl hm hr
      rw [← hreq, Pred.interpret_bind (Pred.readVarsIn_of_check _ hb), ObservationEnv.imageModel_upValues_withSelf,
        Pred.interpret_substTypeAt_of_sigsClosed (predSigsClosed_of_mem_conjuncts q hsc.2 q'' hq'')] at h
      exact h
    | .tvar k, _, _, a, o, hf, hm => by
      simp only [Ty.rawBind, witnessEnv, typeEnvAt, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, shiftTypes_zero]
      simp only [instTy] at hf
      have hlen : (ReflectLeaf.witnesses ts_out ts).length = ts.length := by simp [ReflectLeaf.witnesses]
      cases hk : ts[k]? with
      | none =>
        have hk' : ¬ k < (ReflectLeaf.witnesses ts_out ts).length := by
          rw [hlen]; exact fun h => by rw [List.getElem?_eq_getElem h] at hk; cases hk
        simp only [hk', ↓reduceIte]
        exact MathMeaning.of_unobserved (by simp [Ty.sort?]) (by simp [Ty.refinementPredicates])
      | some e =>
        rw [hk] at hf
        have hlt : k < ts.length := (List.getElem?_eq_some_iff.mp hk).1
        have hk' : k < (ReflectLeaf.witnesses ts_out ts).length := by rw [hlen]; exact hlt
        simp only [hk', ↓reduceIte]
        have hw : (ReflectLeaf.witnesses ts_out ts)[k]? = some ((e.closeWith ts_out).closeValues (fun _ => none)) := by
          simp [ReflectLeaf.witnesses, hk]
        rw [hw]
        exact (MathMeaning.closeValues_none_iff hread hpar (ErasedTy.closeWith_wf hout e) o).mpr
          (fits_openTy_sound hread hpar hout e a o hf hm)
    | .list p', hsc, hrd, a, o, hf, hm => by
      simp only [Surface.CheckVariance.tySigsClosed] at hsc
      simp only [instTy, fits] at hf
      split at hf
      · rename_i a' hc
        have hm' := core_of_rawBind rfl a hm
        rw [hc] at hm'
        simp only [Ty.rawBind] at hm' ⊢
        exact MathMeaning.list_mono (n := Observation.optSizeOpt o)
          (fun o' _ h' => fits_sound hread hpar hout p' hsc hrd a' o' hf h') o (Nat.le_refl _) hm'
      · cases hf
    | .data d bs, hsc, hrd, a, o, hf, hm => by
      simp only [Surface.CheckVariance.tySigsClosed] at hsc
      simp only [instTy, fits] at hf
      split at hf
      · rename_i d' as hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hf
        obtain ⟨rfl, hl⟩ := hf
        have hm' := core_of_rawBind rfl a hm
        rw [hc] at hm'
        simp only [Ty.rawBind] at hm' ⊢
        obtain ⟨hlen, hall⟩ := fitsList_sound hread hpar hout bs hsc hrd as hl
        refine MathMeaning.data_of_args hread (by simp [rawBindTys_eq_map, hlen]) (fun i A B hA hB o' h' => ?_) o hm'
        rw [rawBindTys_eq_map, List.getElem?_map] at hA hB
        obtain ⟨a', ha', rfl⟩ := Option.map_eq_some_iff.mp hA
        obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp hB
        exact hall i a' b' ha' hb' o' h'
      · cases hf
    | .tapp _ _, _, hrd, _, _, _, _ => hrd.elim
    | .base b, _, _, a, o, hf, hm => by
      simp only [instTy, fits] at hf
      exact fits_other_sound (by cases b <;> simp [Ty.rawBind, Ty.sort?]) (by simp [Ty.rawBind, Ty.refinementPredicates])
        (by cases b <;> simp [Ty.sort?]) (by cases b <;> simp [Ty.sort?])
        (fun s hs => by rw [hs] at hf; simpa using hf) hm
    | .opaque .., _, _, a, o, hf, hm | .fn .., _, _, a, o, hf, hm | .reference _, _, _, a, o, hf, hm
    | .lazy _, _, _, a, o, hf, hm | .cont .., _, _, a, o, hf, hm | .map .., _, _, a, o, hf, hm
    | .set _, _, _, a, o, hf, hm | .bytes, _, _, a, o, hf, hm | .dict .., _, _, a, o, hf, hm
    | .ctor _, _, _, a, o, hf, hm | .dependentFn _, _, _, a, o, hf, hm | .external .., _, _, a, o, hf, hm
    | .scoped .., _, _, a, o, hf, hm | .pathBases, _, _, a, o, hf, hm | .scopePattern _, _, _, a, o, hf, hm => by
      simp only [instTy, fits] at hf
      exact fits_other_sound (by simp [Ty.rawBind, Ty.sort?]) (by simp [Ty.rawBind, Ty.refinementPredicates])
        (by simp [Ty.sort?]) (by simp [Ty.sort?]) (fun s hs => by rw [hs] at hf; simpa using hf) hm
  /-- 列の版。 -/
  theorem fitsList_sound {cons : ConName → Option ConDecl} (hread : ConsFieldsReadable cons) {ι : SymbolModel}
      (hpar : ∀ τs os, ι.apply (.param 0) τs os = none) {ts_out : List Ty} (hout : ∀ t ∈ ts_out, t.WF 0 0 0)
      {ts : List ErasedTy} {σ : ObservationEnv} {η₁ : ObservationEnvModel} :
      (ps : List Ty) → Surface.CheckVariance.tysSigsClosed ps = true → Ty.ReadPredsAtList (fun _ _ => True) ps →
        ∀ (as : List Ty), fitsList σ as (instTys ts ps) = true →
          as.length = ps.length ∧
            ∀ (i : Nat) (a b : Ty), as[i]? = some a → ps[i]? = some b → ∀ o,
              MathMeaning cons ι η₁ (a.rawBind (outerEnv ts_out)) o →
              MathMeaning cons ι (σ.imageModel ι η₁) (b.rawBind (witnessEnv ts_out ts)) o
    | [], _, _, as, hf => by
      simp only [instTys, fitsList, List.isEmpty_iff] at hf
      subst hf
      exact ⟨rfl, fun i a b ha _ => by simp at ha⟩
    | p :: ps, hsc, hrd, as, hf => by
      simp only [Surface.CheckVariance.tysSigsClosed, Bool.and_eq_true] at hsc
      simp only [instTys, fitsList] at hf
      split at hf
      · rename_i a as'
        simp only [Bool.and_eq_true] at hf
        obtain ⟨hlen, hall⟩ := fitsList_sound hread hpar hout ps hsc.2 hrd.2 as' hf.2
        refine ⟨by simp [hlen], fun i a' b ha hb o h => ?_⟩
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at ha hb
          subst ha; subst hb
          exact fits_sound hread hpar hout p hsc.1 hrd.1 a o hf.1 h
        | succ i =>
          simp only [List.getElem?_cons_succ] at ha hb
          exact hall i a' b ha hb o h
      · cases hf
end

/-! ## 最上位の篩を読まない照らし -/

/-- 篩でない型の照らしは、最上位の篩を読むかに依らない。 -/
theorem fits_top_of_not_refined {σ : ObservationEnv} {a : Ty} (X : Ty) (h : ∀ b q, X ≠ .refined b q) :
    fits σ true a X = fits σ false a X := by
  cases X with
  | refined b q => exact absurd rfl (h b q)
  | _ => simp only [fits]

/-- 葉の型引数を型へ戻した型は篩でない。 -/
theorem openTy_not_refined (e : ErasedTy) : ∀ b q, openTy e ≠ .refined b q := by
  intro b q h
  cases e with
  | sort s => cases s <;> simp [openTy, «Sort».closedTy] at h
  | _ => simp [openTy, Ty.closedNoObs] at h

/-- 篩でない仮引数の型を具体化した型は篩でない。 -/
theorem instTy_not_refined (ts : List ErasedTy) (p : Ty) (hp : ∀ b q, p ≠ .refined b q) :
    ∀ b q, instTy ts p ≠ .refined b q := by
  intro b q h
  cases p with
  | refined b' q' => exact hp b' q' rfl
  | tvar k =>
    simp only [instTy] at h
    cases hk : ts[k]? with
    | none => rw [hk] at h; simp [Ty.closedNoObs] at h
    | some e => rw [hk] at h; exact openTy_not_refined e b q h
  | _ => simp [instTy] at h

/-- 篩でない型の核は、その型である。 -/
theorem core_of_not_refined (p : Ty) (hp : ∀ b q, p ≠ .refined b q) : p.core = p := by
  cases p with
  | refined b q => exact absurd rfl (hp b q)
  | _ => rfl

/-- 最上位の篩を読まない照らしの健全性: 照らしが真なら、仮引数の型の核の意味を得る。 -/
theorem fits_top_sound {cons : ConName → Option ConDecl} (hread : ConsFieldsReadable cons) {ι : SymbolModel}
    (hpar : ∀ τs os, ι.apply (.param 0) τs os = none) {ts_out : List Ty} (hout : ∀ t ∈ ts_out, t.WF 0 0 0)
    {ts : List ErasedTy} {σ : ObservationEnv} {η₁ : ObservationEnvModel} :
    (p : Ty) → Surface.CheckVariance.tySigsClosed p = true → p.ReadPredsAt (fun _ _ => True) →
      ∀ (a : Ty) (o : Option Observation), fits σ true a (instTy ts p) = true →
        MathMeaning cons ι η₁ (a.rawBind (outerEnv ts_out)) o →
        MathMeaning cons ι (σ.imageModel ι η₁) (p.core.rawBind (witnessEnv ts_out ts)) o := by
  intro p
  cases p with
  | refined p' q =>
    intro hsc hrd a o hf hm
    simp only [Surface.CheckVariance.tySigsClosed, Bool.and_eq_true] at hsc
    simp only [instTy, fits, Bool.true_or, Bool.true_and] at hf
    simp only [Ty.core]
    exact fits_top_sound hread hpar hout p' hsc.1 hrd.1 a o hf hm
  | _ =>
    intro hsc hrd a o hf hm
    rw [fits_top_of_not_refined _ (instTy_not_refined ts _ (by intro _ _ h; cases h))] at hf
    rw [core_of_not_refined _ (by intro _ _ h; cases h)]
    exact fits_sound hread hpar hout _ hsc hrd a o hf hm

end ReflectLeaf
end Benitoite.Release.Refinement
