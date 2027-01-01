import Benitoite.Release.Refinement.Surface.Property1BaseRealizes

/-! # 性質1の共通の補題: 値の束縛と移し

値の型付けの補題、引数の束縛の像の型付け `typedImages_bindValues`、条件の移し `transport_of_typedImages`・`transport_bindValues`、束縛した実引数の値の型付け `argVal_bind_core`・`valsTys_core_of_bind` と、レコードの欄の補題を置く。
-/

namespace Benitoite.Release.Refinement.Surface
variable {P : Refinement.Program} {B : Builtins} {Q : NoFailCtx} {C : TypeCtx}

/-- 型付きの値の型は継続でない（核の値の型は全て通常型である）。 -/
theorem HasTypeVQ.ordinary {P B Ψ Q C Γ Φ v a} (h : HasTypeVQ P B Ψ Q C Γ Φ v a) : Ordinary a := by
  match h with
  | .V_Var _ ho => exact ho
  | .V_Const _ => cases ‹Const› <;> simp [Const.type, Ordinary, Ty.core]
  | .V_Sub hv hle _ _ _ _ _ _ =>
    have hord := HasTypeVQ.ordinary hv
    exact (Ty.LeQ.notContCore hle).mp hord
  | .V_Normal hv =>
    have hord := HasTypeVQ.ordinary hv
    exact (Ty.notContCore_norm _).mpr hord
  | .V_Refine hv _ _ _ _ _ _ _ _ _ _ =>
    have hord := HasTypeVQ.ordinary hv
    intro b t e hcore
    exact hord b t e (by simpa [Ty.core] using hcore)
  | .V_AtError hd => rw [hd.errorType_eq]; show Ordinary (.data "Scope.ScopeError" []); simp [Ordinary, Ty.core]
  | .V_Lam .. | .V_DependentLam .. | .V_Closure .. | .V_Fun .. | .V_Prim .. | .V_Op ..
    | .V_OpR .. | .V_ExternalRef .. | .V_ExternalHandle .. | .V_PathBases ..
    | .V_ScopePattern .. | .V_Checked .. | .V_CheckedRequest .. | .V_CheckedAt ..
    | .V_Map .. | .V_Set .. | .V_Dict .. | .V_Raise .. | .V_LocRef .. | .V_LocLazy ..
    | .V_Bytes .. | .V_Con .. | .V_Super .. | .V_List .. => simp [Ordinary, Ty.core]

/-- 値の置換が上位の変数をそのまま移すとき、ずらした型の置換は元の型の正規形である。 -/
theorem substTyValues_shiftV_of_ge {a : Ty} {k : Nat} {σ : Nat → Val}
    (hσ : ∀ i, σ (i + k) = .var i) : substTyValues σ (a.shiftV k 0) = a.norm := by
  unfold substTyValues Ty.bind
  simp only [valEnv]
  change ((a.shiftV k 0).rawBind ⟨Ty.tvar, [], [], _⟩).norm = a.norm
  rw [← Ty.rawSubstV_eq_rawBind, Ty.shiftV_eq_renameTy, renameTy_eq_rawSubstV,
    Ty.rawSubstV_comp]
  have henv : (fun i => (some (Term.var (shiftIndex k 0 i))).bind
        (termBind? fun i => (σ i).toTerm?)) = (fun i => some (Term.var i)) := by
    funext i
    simp [termBind?, shiftIndex, hσ i, Val.toTerm?]
  rw [henv, Ty.rawSubstV_id]

/-- 型引数をずらして具体化した型は、具体化した型をずらしたものと一致する
（欄の型は値変数を持たない）。 -/
theorem subst_shiftTs_eq_shiftV {a : Ty} {nt : Nat} (hw : a.WF 0 nt 0) (ts : List Ty) (k : Nat) :
    a.subst (shiftTs k ts) [] = (a.subst ts []).shiftV k 0 := by
  induction k with
  | zero =>
    have h0 : shiftTs 0 ts = ts := by
      induction ts with
      | nil => rfl
      | cons t ts ih =>
        show (t.shiftV 0 0) :: ts.map (Ty.shiftV 0 0) = t :: ts
        rw [Ty.shiftV_zero]
        congr 1
    rw [h0, Ty.shiftV_zero]
  | succ k ih =>
    have hmap : shiftTs (k + 1) ts = (shiftTs k ts).map (Ty.shiftV 1 0) := by
      simp only [shiftTs, List.map_map, Function.comp_def]
      refine List.map_congr_left fun t _ => ?_
      rw [← Ty.shiftV_add t k 1]
    have hup := Ty.substAt_up a 0 (shiftTs k ts) []
    rw [Ty.shiftV_of_wf_zero hw 1 0] at hup
    simp only [List.map_nil] at hup
    change a.substAt 0 _ _ = _
    change a.substAt 0 _ _ = _ at ih
    rw [hmap, hup, ih]
    exact Ty.shiftV_add _ _ _

/-- 型引数をずらして具体化した欄の型を、束縛した値を元の値へ戻す置換で読むと、
具体化した欄の型そのものである。 -/
theorem substTyValues_fieldType {a : Ty} {nt k : Nat} {σ : Nat → Val} (hw : a.WF 0 nt 0)
    (ts : List Ty) (hσ : ∀ i, σ (i + k) = .var i) :
    substTyValues σ (a.subst (shiftTs k ts) []) = a.subst ts [] := by
  rw [subst_shiftTs_eq_shiftV hw ts k, substTyValues_shiftV_of_ge hσ]
  exact Ty.norm_idem _

/-- 型付きの値の列の第 i 要素の型付け。 -/
theorem HasTypeVsQ.getElem? {P B Ψ Q C Γ Φ vs as} {i : Nat} {v a} (h : HasTypeVsQ P B Ψ Q C Γ Φ vs as)
    (hv : vs[i]? = some v) (ha : as[i]? = some a) : HasTypeVQ P B Ψ Q C Γ Φ v a := by
  induction vs generalizing as i with
  | nil => cases hv
  | cons w vs ih =>
    cases as with
    | nil => cases ha
    | cons b as =>
      cases h with
      | cons hhead htail =>
        cases i with
        | zero =>
          simp at hv ha
          subst hv
          subst ha
          exact hhead
        | succ i => exact ih htail (by simpa using hv) (by simpa using ha)

/-- 値の列の第 i 要素の引数の型付けと包含。 -/
theorem ValsTys.getElem {D B C Γ0 k Γ Φ vs as} {i : Nat} {v a} (h : ValsTys D B C Γ0 k Γ Φ vs as)
    (hv : vs[i]? = some v) (ha : as[i]? = some a) :
    ∃ (av : Ty), ArgVal D B C Γ0 k Γ Φ v av ∧ Ty.LeQ D.core [] .empty Γ Φ av a ∧ Ty.Annotation D.core C Γ a := by
  induction vs generalizing as i with
  | nil => cases hv
  | cons w vs ih =>
    cases as with
    | nil => cases ha
    | cons b as =>
      cases h with
      | cons hann harg hle htail =>
        cases i with
        | zero =>
          simp at hv ha
          subst hv
          subst ha
          exact ⟨_, harg, hle, hann⟩
        | succ i => exact ih htail (by simpa using hv) (by simpa using ha)

/-- 束縛した文脈の第 i 要素（束縛の範囲内）。 -/
theorem bindParams_getElem?_lt {Γ : Ctx} {as : List Ty} {i : Nat} (hi : i < as.length) :
    (bindParams Γ as)[i]? =
      (as[as.length - 1 - i]?).map (fun a => some (a.shiftV as.length 0)) := by
  have hlt : as.length - 1 - i < as.length := by omega
  cases hidx : as[as.length - 1 - i]? with
  | none =>
    rw [List.getElem?_eq_some_iff.mpr ⟨hlt, rfl⟩] at hidx
    cases hidx
  | some a0 =>
    have hlt2 : i < (as.reverse.map (fun a => some (a.shiftV as.length 0))).length := by
      simp only [List.length_map, List.length_reverse]
      exact hi
    rw [show bindParams Γ as =
        (as.reverse.map (fun a => some (a.shiftV as.length 0))) ++
          Γ.map (Option.map (Ty.shiftV as.length 0)) from rfl,
      List.getElem?_append, if_pos hlt2, List.getElem?_map, List.getElem?_reverse hi, hidx]

/-- 束縛した文脈の第 i 要素（束縛の範囲外）。 -/
theorem bindParams_getElem?_ge {Γ : Ctx} {as : List Ty} {i : Nat} (hi : as.length ≤ i) :
    (bindParams Γ as)[i]? = (Γ[i - as.length]?).map (Option.map (Ty.shiftV as.length 0)) := by
  rw [show bindParams Γ as =
      (as.reverse.map (fun a => some (a.shiftV as.length 0))) ++
        Γ.map (Option.map (Ty.shiftV as.length 0)) from rfl,
    List.getElem?_append]
  have hlt : ¬ i < (as.reverse.map (fun a => some (a.shiftV as.length 0))).length := by
    simp only [List.length_map, List.length_reverse]
    omega
  rw [if_neg hlt]
  simp

/-- 束縛した文脈の値の列を元の値へ戻す置換は、型付きの像である。 -/
theorem typedImages_bindValues {Γ : Ctx} {Φ : List Pred} {as : List Ty} {vs : List Val} {σ : Nat → Val}
    (hvs : HasTypeVsQ P B StoreTy.empty Q C Γ Φ vs as) (hk : vs.length = as.length)
    (hσbound : ∀ (i : Nat) (a : Ty) (v : Val), i < as.length →
      as[as.length - 1 - i]? = some a → vs[as.length - 1 - i]? = some v → σ i = v)
    (hσge : ∀ i, σ (i + as.length) = .var i) :
    ∀ (i : Nat) (a : Ty), (bindParams Γ as)[i]? = some (some a) → Ordinary a →
      HasTypeVQ P B StoreTy.empty Q C Γ Φ (σ i) (substTyValues σ a) := by
  intro i a hi ho
  by_cases hik : i < as.length
  · rw [bindParams_getElem?_lt hik] at hi
    simp only [Option.map_eq_some_iff, Option.some.injEq] at hi
    obtain ⟨a0, ha0, rfl⟩ := hi
    have hlt : as.length - 1 - i < vs.length := by omega
    obtain ⟨v0, hv0⟩ : ∃ v, vs[as.length - 1 - i]? = some v :=
      ⟨vs[as.length - 1 - i]'hlt, List.getElem?_eq_some_iff.mpr ⟨hlt, rfl⟩⟩
    have hσi : σ i = v0 := hσbound i a0 v0 hik ha0 hv0
    rw [substTyValues_shiftV_of_ge hσge, hσi]
    exact (HasTypeVsQ.getElem? hvs hv0 ha0).V_Normal
  · rw [bindParams_getElem?_ge (by omega)] at hi
    simp only [Option.map_eq_some_iff] at hi
    obtain ⟨o, ha0, h2⟩ := hi
    cases o with
    | none => simp at h2
    | some a0 =>
      obtain ⟨a1, ha1, h2⟩ := h2
      simp only [Option.some.injEq] at ha1
      subst ha1
      rw [← h2]
      have ho0 : Ordinary a0 := by
        rw [← h2] at ho
        exact (Ty.ordinary_shiftV a0 as.length 0).mp ho
      have hσi : σ i = .var (i - as.length) := by
        have h := hσge (i - as.length)
        rwa [Nat.sub_add_cancel (by omega)] at h
      rw [substTyValues_shiftV_of_ge hσge, hσi]
      exact (HasTypeVQ.V_Var ha0 ho0).V_Normal

/-- 型付きの像を持つ置換は輸送である（`SubstTyping` の `TypedImages.transport` と同じ形）。 -/
theorem transport_of_typedImages {Γ Δ : Ctx} {Ξ Φ : List Pred} {σ : Nat → Val}
    (h : ∀ (i : Nat) (a : Ty), Γ[i]? = some (some a) → Ordinary a →
      HasTypeVQ P B StoreTy.empty Q C Δ Ξ (σ i) (substTyValues σ a))
    (hf : ∀ p ∈ Φ, Entails [] .empty Δ.sortTable (Δ.facts ++ Ξ) (predBind (valEnv σ).values p)) :
    Transport (valEnv σ) Γ Φ Δ Ξ := by
  have hvalues : Term.ImagesSorted Γ Δ (valEnv σ).values := by
    intro i a sort hi ha
    exact (h i a hi ha.ordinary).observation (Ty.hasSort_bind ha (valEnv σ))
  have hreferences : Term.ImageReferences Γ Δ (valEnv σ).values := by
    intro i a hi ho t ht
    exact (h i a hi ho).observation_references ht
  refine ⟨hvalues, hreferences, (by intro i; simp [valEnv]), ?_, valEnv_allSigs _ σ⟩
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨i, a, q, hi, hq, rfl⟩ := Ctx.mem_facts.mp hp
    have ht := h i a hi (Ty.assume_ordinary hq)
    have he := ht.assume_optional (predBind (upValues (valEnv σ).values) q)
      (Ty.assume_bind a (valEnv σ) (by intro i; simp [valEnv, Ordinary, Ty.core]) q hq)
    change Entails [] .empty _ _ (predBind (valEnv σ).values (q.openOptional (some (.var i))))
    rw [predBind_open_optional]
    exact he
  · exact hf p hp

/-- 型付きの像を持つ置換は宣言の像でもある。 -/
theorem declarationImages_of_typedImages {Γ Δ : Ctx} {Ξ : List Pred} {σ : Nat → Val}
    (h : ∀ (i : Nat) (a : Ty), Γ[i]? = some (some a) → Ordinary a →
      HasTypeVQ P B StoreTy.empty Q C Δ Ξ (σ i) (substTyValues σ a)) :
    DeclarationImages P C Γ Δ (valEnv σ).values := by
  constructor
  · intro i a hi ho t ht
    exact (h i a hi ho).observation_declared ht
  · exact DataImages.ofTyped σ h

/-- 値の項の置換の観測は、項の置換と一致する。 -/
theorem typedImages_observation {Γ Δ : Ctx} {Ξ : List Pred} {σ : Nat → Val} {v : Val} {t : Term} {sort : «Sort»}
    (h : ∀ (i : Nat) (a : Ty), Γ[i]? = some (some a) → Ordinary a →
      HasTypeVQ P B StoreTy.empty Q C Δ Ξ (σ i) (substTyValues σ a)) (ht : v.toTerm? = some t)
    (hs : t.HasSort Γ sort) (ρ : Nat → LocalRef) :
    (v.subst σ ρ).toTerm? = some (termBind (valEnv σ).values t) := by
  have hvalues : Term.ImagesSorted Γ Δ (valEnv σ).values := by
    intro i a sort hi ha
    exact (h i a hi ha.ordinary).observation (Ty.hasSort_bind ha (valEnv σ))
  have hreferences : Term.ImageReferences Γ Δ (valEnv σ).values := by
    intro i a hi ho t ht
    exact (h i a hi ho).observation_references ht
  rw [Val.toTerm_subst_optional, ht, Option.bind_some]
  obtain ⟨u, hu, _⟩ := Term.hasSort_bind hs _ hvalues hreferences
  simp only [hu, termBind, Option.getD_some]

/-- 束縛した文脈の値の列を元の値へ戻す置換は輸送である。 -/
theorem transport_bindValues {Γ : Ctx} {Φ : List Pred} {as : List Ty} {vs : List Val} {σ : Nat → Val}
    (hvs : HasTypeVsQ P B StoreTy.empty Q C Γ Φ vs as) (hk : vs.length = as.length)
    (hσbound : ∀ (i : Nat) (a : Ty) (v : Val), i < as.length →
      as[as.length - 1 - i]? = some a → vs[as.length - 1 - i]? = some v → σ i = v)
    (hσge : ∀ i, σ (i + as.length) = .var i) :
    Transport (valEnv σ) (bindParams Γ as) (liftMany as.length Φ) Γ Φ :=
  transport_of_typedImages (typedImages_bindValues hvs hk hσbound hσge) (by
    intro p hp
    rw [liftMany_eq] at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    have hbind : predBind (valEnv σ).values (q.shiftV as.length 0) = q := by
      simp [Pred.shiftV, predBind_comp, shiftIndex, termBind?, valEnv, hσge, Val.toTerm?]
    rw [hbind]
    exact .hyp (List.mem_append_right _ hq))

/-- 束縛した文脈で型付く局所と定数の引数の値は、元の値へ戻す置換の下でも型付く。 -/
theorem argVal_bind_core {D B C Γ Φ as vs} {σ : Nat → Val} {W av}
    (hR : D.Realizes P) (hA : Builtins.ValueAssumptions P B)
    (hvs : HasTypeVsQ P B StoreTy.empty Q C Γ Φ vs as) (hk : vs.length = as.length)
    (hσbound : ∀ (i : Nat) (a : Ty) (v : Val), i < as.length →
      as[as.length - 1 - i]? = some a → vs[as.length - 1 - i]? = some v → σ i = v)
    (hσge : ∀ i, σ (i + as.length) = .var i)
    (ht : Transport (valEnv σ) (bindParams Γ as) (liftMany as.length Φ) Γ Φ)
    (hti : ∀ (i : Nat) (a : Ty), (bindParams Γ as)[i]? = some (some a) → Ordinary a →
      HasTypeVQ P B StoreTy.empty Q C Γ Φ (σ i) (substTyValues σ a))
    (harg : ArgVal D B C Γ as.length (bindParams Γ as) (liftMany as.length Φ) W av)
    (hW : (∃ i, i < as.length ∧ W = .var i) ∨ (∃ c, W = .const c)) :
    HasTypeVQ P B StoreTy.empty Q C Γ Φ (W.subst σ LocalRef.bound) (substTyValues σ av) := by
  match harg with
  | .var hi ho =>
    rename_i i
    by_cases hik : i < as.length
    · rw [bindParams_getElem?_lt hik] at hi
      simp only [Option.map_eq_some_iff, Option.some.injEq] at hi
      obtain ⟨a0, ha0, rfl⟩ := hi
      have hlt : as.length - 1 - i < vs.length := by omega
      obtain ⟨v0, hv0⟩ : ∃ v, vs[as.length - 1 - i]? = some v :=
        ⟨vs[as.length - 1 - i]'hlt, List.getElem?_eq_some_iff.mpr ⟨hlt, rfl⟩⟩
      have hσi : σ i = v0 := hσbound i a0 v0 hik ha0 hv0
      show HasTypeVQ P B StoreTy.empty Q C Γ Φ (σ i) _
      rw [hσi, substTyValues_shiftV_of_ge hσge]
      exact (HasTypeVsQ.getElem? hvs hv0 ha0).V_Normal
    · rw [bindParams_getElem?_ge (by omega)] at hi
      simp only [Option.map_eq_some_iff] at hi
      obtain ⟨o, ha0, h2⟩ := hi
      cases o with
      | none => simp at h2
      | some a0 =>
        obtain ⟨a1, ha1, h2⟩ := h2
        simp only [Option.some.injEq] at ha1
        subst ha1
        rw [← h2]
        have ho0 : Ordinary a0 := by
          rw [← h2] at ho
          exact (Ty.ordinary_shiftV a0 as.length 0).mp ho
        have hσi : σ i = .var (i - as.length) := by
          have h := hσge (i - as.length)
          rwa [Nat.sub_add_cancel (by omega)] at h
        show HasTypeVQ P B StoreTy.empty Q C Γ Φ (σ i) _
        rw [hσi, substTyValues_shiftV_of_ge hσge]
        exact (HasTypeVQ.V_Var ha0 ho0).V_Normal
  | .const hc =>
    rw [substTyValues, Const.type_bind_values]
    exact .V_Const hc
  | .dict _ =>
    rename_i a0 d
    cases d <;> simp_all [DictEv.toVal, Val.rename] <;> omega
  | .con _ _ _ _ _ _ _ =>
    rcases hW with ⟨i, _, h⟩ | ⟨c, h⟩ <;> simp at h
  | .list _ _ =>
    rcases hW with ⟨i, _, h⟩ | ⟨c, h⟩ <;> simp at h
  | .refine hv htterm hs hp hw hent hd hpd =>
    rename_i a q t s
    have ih := argVal_bind_core hR hA hvs hk hσbound hσge ht hti hv hW
    have hdecl := declarationImages_of_typedImages hti
    obtain ⟨u, hu, hus⟩ := (hv.core (Q := Q) hR hA (ShiftMap.outer Γ as)).observation hs
    have hut : u = t := Option.some.inj (hu.symm.trans htterm)
    rw [hut] at hus
    have hs' := Pred.sorted_bind hp (valEnv σ).values (fun _ h => Ty.hasSort_bind h (valEnv σ))
      (fun h => Ty.ordinary_bind h (valEnv σ) ht.typeImages) ht.values ht.references
    rw [show substTyValues σ (.refined a q) =
      (Ty.refined (substTyValues σ a) (predBind (upValues (valEnv σ).values) q)).norm from by
        simp only [substTyValues, Ty.bind, Ty.rawBind, Ty.norm, Ty.norm_idem]]
    apply HasTypeVQ.V_Normal
    refine .V_Refine₀ ih (Ty.hasSort_bind hs (valEnv σ))
      (typedImages_observation hti htterm hus LocalRef.bound) hs' (Pred.wf_of_sorted hs') ?_
      ((Ty.Declared.sameTypes hd hR.types).bind_values hdecl) ((Pred.Declared.sameTypes hpd hR.types).bind_values hdecl)
    have hsuccess : termBind? (valEnv σ).values t = some (termBind (valEnv σ).values t) := by
      obtain ⟨u, hu, _⟩ := Term.hasSort_bind hus _ ht.values ht.references
      simp only [hu, termBind, Option.getD_some]
    rw [← predBind_open_of_some _ q t _ hsuccess]
    exact ht.entails hent
termination_by structural harg

/-- 束縛した文脈の値の列の引数の型付けは、元の値へ戻す置換の下でも核の型付けを持つ。 -/
theorem valsTys_core_of_bind {D B C Γ Φ as vs} {σ : Nat → Val} {W fields vs'}
    (hR : D.Realizes P) (hA : Builtins.ValueAssumptions P B)
    (ht : Transport (valEnv σ) (bindParams Γ as) (liftMany as.length Φ) Γ Φ)
    (hti : ∀ (i : Nat) (a : Ty), (bindParams Γ as)[i]? = some (some a) → Ordinary a →
      HasTypeVQ P B StoreTy.empty Q C Γ Φ (σ i) (substTyValues σ a))
    (hσbound : ∀ (i : Nat) (a : Ty) (v : Val), i < as.length →
      as[as.length - 1 - i]? = some a → vs[as.length - 1 - i]? = some v → σ i = v)
    (hσge : ∀ i, σ (i + as.length) = .var i) (hk : vs.length = as.length)
    (hvs : HasTypeVsQ P B StoreTy.empty Q C Γ Φ vs as)
    (hvals : ValsTys D B C Γ as.length (bindParams Γ as) (liftMany as.length Φ) W fields)
    (hW : ∀ w ∈ W, (∃ i, i < as.length ∧ w = .var i) ∨ (∃ c, w = .const c))
    (hW' : W.map (fun w => w.subst σ LocalRef.bound) = vs') :
    HasTypeVsQ P B StoreTy.empty Q C Γ Φ vs' (fields.map (fun f => f.bind (valEnv σ))) := by
  match hvals, hW' with
  | .nil, hW' =>
    simp at hW'
    subst hW'
    exact .nil
  | .cons hann harg hle htail, hW' =>
    simp only [List.map_cons] at hW'
    subst hW'
    have hhead := argVal_bind_core hR hA hvs hk hσbound hσge ht hti harg (hW _ List.mem_cons_self)
    have hdecl := declarationImages_of_typedImages hti
    have htail' := valsTys_core_of_bind hR hA ht hti hσbound hσge hk hvs htail
      (fun w hw => hW w (List.mem_cons_of_mem _ hw)) rfl
    refine .cons (.V_Sub₀ hhead ((hle.sameTypes hR.types).bind (valEnv σ) ht (ScopeLe.refl _))
      (by simpa only [substTyValues, valEnv_valuesOnly] using
        Ty.wf_bind_values hann.wf hann.sorted.references (valEnv σ).values ht.imageWF)
      (by simpa only [substTyValues, valEnv_valuesOnly] using
        Ty.sorted_bind_values hann.sorted (valEnv σ).values ht.values ht.references)
      (by simpa only [substTyValues, valEnv_valuesOnly] using
        (hann.declared.sameTypes hR.types).bind_values hdecl)) htail'
termination_by structural hvals

theorem mem_boundVars {k : Nat} {w : Val} (hw : w ∈ boundVars k) :
    ∃ i, i < k ∧ w = .var i := by
  simp [boundVars] at hw
  obtain ⟨i, hi, rfl⟩ := hw
  exact ⟨i, hi, rfl⟩

theorem fieldAt_map {α β : Type} (f : α → β) {i : Nat} {pos : List Nat} {W : List α} :
    (fieldAt i pos W).map f = fieldAt i pos (W.map f) := by
  induction pos generalizing W with
  | nil => cases W <;> rfl
  | cons j pos ih =>
    cases W with
    | nil => rfl
    | cons w W =>
      by_cases h : i = j <;> simp [fieldAt, h, ih]

theorem fieldAt_mem {α : Type} {i : Nat} {pos : List Nat} {W : List α} {v : α}
    (h : fieldAt i pos W = some v) : v ∈ W := by
  induction pos generalizing W with
  | nil => cases W <;> simp [fieldAt] at h
  | cons j pos ih =>
    cases W with
    | nil => simp [fieldAt] at h
    | cons w W =>
      by_cases hij : i = j
      · simp [fieldAt, hij] at h
        subst h
        simp
      · simp [fieldAt, hij] at h
        exact List.mem_cons_of_mem _ (ih h)

theorem mem_recordFields {n : Nat} {pos : List Nat} {ws : List Val} {w : Val}
    (hw : w ∈ recordFields n pos ws (.const .unit)) : w ∈ ws ∨ w = .const .unit := by
  simp only [recordFields, List.mem_range, List.mem_map] at hw
  obtain ⟨i, _, rfl⟩ := hw
  cases hfa : fieldAt i pos ws with
  | none => simp [hfa]
  | some v =>
    simp only [hfa, Option.getD_some]
    exact Or.inl (fieldAt_mem hfa)

theorem recordFields_map_subst {n : Nat} {pos : List Nat} {W : List Val} {σ : Nat → Val} :
    (recordFields n pos W (.const .unit)).map (fun w => w.subst σ LocalRef.bound) =
      recordFields n pos (W.map (fun w => w.subst σ LocalRef.bound)) (.const .unit) := by
  simp only [recordFields, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  cases hfa : fieldAt i pos W <;> simp [hfa, ← fieldAt_map, Val.subst]

theorem boundVars_map_subst {σ : Nat → Val} :
    ∀ {as : List Ty} {vs : List Val}, vs.length = as.length →
      (∀ (i : Nat) (a : Ty) (v : Val), i < as.length →
        as[as.length - 1 - i]? = some a → vs[as.length - 1 - i]? = some v → σ i = v) →
      (boundVars as.length).map (fun w => w.subst σ LocalRef.bound) = vs := by
  intro as
  induction as with
  | nil =>
    intro vs hk _
    cases vs with
    | nil => rfl
    | cons v vs => simp at hk
  | cons a as ih =>
    intro vs hk hσbound
    cases vs with
    | nil => simp at hk
    | cons v vs =>
      have hk' : vs.length = as.length := by simpa using hk
      have hσb : ∀ (i : Nat) (a0 : Ty) (v0 : Val), i < as.length →
          as[as.length - 1 - i]? = some a0 → vs[as.length - 1 - i]? = some v0 → σ i = v0 := by
        intro i a0 v0 hi ha hv
        have e1 : (a :: as).length - 1 - i = (as.length - 1 - i) + 1 := by
          simp only [List.length_cons]
          omega
        refine hσbound i a0 v0 (by simp; omega) ?_ ?_
        · rw [e1, List.getElem?_cons_succ]
          exact ha
        · rw [e1, List.getElem?_cons_succ]
          exact hv
      have hhead : σ as.length = v := by
        refine hσbound as.length a v (by simp) ?_ ?_ <;> simp
      have hsucc : boundVars (as.length + 1) = .var as.length :: boundVars as.length := by
        simp [boundVars, List.range_succ, List.reverse_append]
      calc (boundVars (a :: as).length).map (fun w => w.subst σ LocalRef.bound)
          = (σ as.length) :: (boundVars as.length).map (fun w => w.subst σ LocalRef.bound) := by
            simp only [List.length_cons, hsucc, List.map_cons]
            rfl
        _ = v :: vs := by rw [hhead, ih hk' hσb]

theorem HasTypeVsQ.each_of_replicate_norm {P B Ψ Q C Γ Φ vs a n}
    (h : HasTypeVsQ P B Ψ Q C Γ Φ vs (List.replicate n a.norm))
    (hw : Ty.WF 0 C.length Γ.length a) (hs : Ty.Sorted Γ a) (hd : Ty.Declared P C Γ a) :
    HasTypeEachQ P B Ψ Q C Γ Φ vs a := by
  induction vs generalizing n with
  | nil => exact .nil
  | cons v vs ih =>
    cases n with
    | zero => cases h
    | succ n =>
      cases h with
      | cons hv htail =>
        exact .cons (.V_Sub₀ hv (.convert (Ty.norm_idem a)) hw hs hd) (ih htail)

theorem substList_eq_map {σ : Nat → Val} (W : List Val) :
    Val.substList σ W LocalRef.bound = W.map (fun w => w.subst σ LocalRef.bound) := by
  induction W with
  | nil => rfl
  | cons w W ih => simp [Val.substList, ih]

theorem Exprs.fieldValues_of_elementValues {es : Exprs} {vs : List Val}
    (h : es.elementValues? = some vs) : es.fieldValues? = some vs := by
  cases es with
  | nil =>
    simp only [Exprs.elementValues?, Exprs.fieldValues?, Option.some.injEq] at h ⊢
    exact h
  | cons e es =>
    cases he : e.valueOf? with
    | none => simp [Exprs.elementValues?, he] at h
    | some v =>
      cases hr : es.elementValues? with
      | none => simp [Exprs.elementValues?, he, hr] at h
      | some rest =>
        simp only [Exprs.elementValues?, he, hr, Option.bind_eq_bind, Option.bind_some,
          Option.pure_def, Option.some.injEq] at h
        subst h
        simp [Exprs.fieldValues?, Expr.fieldValueOf_of_valueOf he,
          Exprs.fieldValues_of_elementValues hr]
termination_by structural es

end Benitoite.Release.Refinement.Surface
