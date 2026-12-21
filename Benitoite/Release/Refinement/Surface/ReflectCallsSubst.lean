import Benitoite.Release.Refinement.Surface.ReflectCalls
import Benitoite.Release.Refinement.TypeSubst
import Benitoite.Release.Refinement.TypeSupport

/-!
# 型の代入の後の呼出しの包含と、潜在効果の判定の健全性

型の引数を代入した後の型の篩に現れる呼出しは、元の型の呼出しと、代入した型・行の像の呼出しに含まれる。
等号は成り立たない（代入する型の篩の呼出しが加わる）。`@reflect` の辺は、宣言に書いた型と、呼出しと構成子に
書いた型引数の両方から集めるので、具体化した型の呼出しを覆う。

代入 `Ty.subst` は `rawBind` の後に `norm` を取る。正規化は呼出しを増やさない（篩の連言の並べ直しと、依存する
関数の型の畳みだけを行う）。値のずらしと型変数のずらしは呼出しを変えない。
-/

namespace Benitoite.Release.Refinement

/-! ## 列の所属 -/

theorem Ty.mem_reflectCallsList {f : FunName} {as : List Ty} :
    f ∈ Ty.reflectCallsList as ↔ ∃ a ∈ as, f ∈ a.reflectCalls := by
  induction as with
  | nil => simp [Ty.reflectCallsList]
  | cons a as ih => simp [Ty.reflectCallsList, ih]

theorem EffR.reflectCalls_eq (e : Eff) : EffR.reflectCalls e = Ty.reflectCallsList e.fails := by
  cases e; rfl

/-! ## 値の改名とずらし -/

mutual
  theorem Term.reflectCalls_rename (ξ : Nat → Nat) (t : Term) :
      (termBind (fun i => some (.var (ξ i))) t).reflectCalls = t.reflectCalls := by
    cases t with
    | app g sig xs =>
      cases g <;> simp only [termBind_app, Term.reflectCalls, Term.reflectCallsSlots_rename]
    | field r a => simp only [termBind_field, Term.reflectCalls, Term.reflectCalls_rename]
    | measure m a => simp only [termBind_measure, Term.reflectCalls, Term.reflectCalls_rename]
    | neg a => simp only [termBind_neg, Term.reflectCalls, Term.reflectCalls_rename]
    | scale c a => simp only [termBind_scale, Term.reflectCalls, Term.reflectCalls_rename]
    | add a b => simp only [termBind_add, Term.reflectCalls, Term.reflectCalls_rename]
    | listValue xs => simp only [termBind_listValue, Term.reflectCalls, Term.reflectCallsSlots_rename]
    | setValue xs => simp only [termBind_setValue, Term.reflectCalls, Term.reflectCallsSlots_rename]
    | dataValue c xs => simp only [termBind_dataValue, Term.reflectCalls, Term.reflectCallsSlots_rename]
    | mapValue ks vs => simp only [termBind_mapValue, Term.reflectCalls, Term.reflectCallsSlots_rename]
    | _ => simp [termBind, termBind?, Term.reflectCalls]
  theorem Term.reflectCallsSlot_rename (ξ : Nat → Nat) (o : Option Term) :
      Term.reflectCallsSlot (slotBind (fun i => some (.var (ξ i))) o) = Term.reflectCallsSlot o := by
    cases o with
    | none => rfl
    | some t => simp only [slotBind, termBind?_renaming, Term.reflectCallsSlot, Term.reflectCalls_rename]
  theorem Term.reflectCallsSlots_rename (ξ : Nat → Nat) (xs : List (Option Term)) :
      Term.reflectCallsSlots (bindSlots (fun i => some (.var (ξ i))) xs) = Term.reflectCallsSlots xs := by
    cases xs with
    | nil => rfl
    | cons x xs => simp only [bindSlots, Term.reflectCallsSlots, Term.reflectCallsSlot_rename,
        Term.reflectCallsSlots_rename]
end

theorem Pred.reflectCalls_rename (ξ : Nat → Nat) (p : Pred) :
    (predBind (fun i => some (.var (ξ i))) p).reflectCalls = p.reflectCalls := by
  induction p <;> simp only [predBind, Pred.reflectCalls, Term.reflectCalls_rename, *]

mutual
  theorem Ty.reflectCalls_shiftV (k c : Nat) (a : Ty) : (a.shiftV k c).reflectCalls = a.reflectCalls := by
    cases a with
    | refined a p =>
      simp only [Ty.shiftV, Ty.reflectCalls, Ty.reflectCalls_shiftV,
        Pred.reflectCalls_rename (fun i => if i < c + 1 then i else i + k)]
    | _ => simp only [Ty.shiftV, Ty.reflectCalls, Ty.reflectCalls_shiftV, Ty.reflectCallsList_shiftV,
        EffR.reflectCalls_shiftV, Tel.reflectCalls_shiftV]
  theorem Tel.reflectCalls_shiftV (k c : Nat) (t : Tel) : (Tel.shiftV k c t).reflectCalls = t.reflectCalls := by
    cases t <;> simp only [Tel.shiftV, Tel.reflectCalls, Ty.reflectCalls_shiftV, EffR.reflectCalls_shiftV,
      Tel.reflectCalls_shiftV]
  theorem Ty.reflectCallsList_shiftV (k c : Nat) (as : List Ty) :
      Ty.reflectCallsList (shiftVTys k c as) = Ty.reflectCallsList as := by
    cases as <;> simp only [shiftVTys, Ty.reflectCallsList, Ty.reflectCalls_shiftV, Ty.reflectCallsList_shiftV]
  theorem EffR.reflectCalls_shiftV (k c : Nat) (e : Eff) :
      EffR.reflectCalls (Eff.shiftV k c e) = EffR.reflectCalls e := by
    cases e; simp only [Eff.shiftV, EffR.reflectCalls, Ty.reflectCallsList_shiftV]
end

mutual
  theorem Ty.reflectCalls_shiftTypes (k c : Nat) (a : Ty) : (shiftTypes k c a).reflectCalls = a.reflectCalls := by
    cases a <;> simp only [shiftTypes, Ty.reflectCalls, Ty.reflectCalls_shiftTypes, Ty.reflectCallsList_shiftTypes,
      EffR.reflectCalls_shiftTypes, Tel.reflectCalls_shiftTypes]
  theorem Tel.reflectCalls_shiftTypes (k c : Nat) (t : Tel) :
      (shiftTelTypes k c t).reflectCalls = t.reflectCalls := by
    cases t <;> simp only [shiftTelTypes, Tel.reflectCalls, Ty.reflectCalls_shiftTypes, EffR.reflectCalls_shiftTypes,
      Tel.reflectCalls_shiftTypes]
  theorem Ty.reflectCallsList_shiftTypes (k c : Nat) (as : List Ty) :
      Ty.reflectCallsList (shiftTypesList k c as) = Ty.reflectCallsList as := by
    cases as <;> simp only [shiftTypesList, Ty.reflectCallsList, Ty.reflectCalls_shiftTypes,
      Ty.reflectCallsList_shiftTypes]
  theorem EffR.reflectCalls_shiftTypes (k c : Nat) (e : Eff) :
      EffR.reflectCalls (shiftRowsTypes k c e) = EffR.reflectCalls e := by
    cases e; simp only [shiftRowsTypes, EffR.reflectCalls, Ty.reflectCallsList_shiftTypes]
end

/-! ## 型の構成子への適用 -/

private theorem calls_headD {f : FunName} {as : List Ty} (h : f ∈ (as.headD (.base .unit)).reflectCalls) :
    f ∈ Ty.reflectCallsList as := by
  cases as with
  | nil => simp [Ty.reflectCalls] at h
  | cons a as => exact List.mem_append.mpr (.inl (by simpa using h))

private theorem calls_tail_headD {f : FunName} {as : List Ty}
    (h : f ∈ (as.tail.headD (.base .unit)).reflectCalls) : f ∈ Ty.reflectCallsList as := by
  cases as with
  | nil => simp [Ty.reflectCalls] at h
  | cons a as => exact List.mem_append.mpr (.inr (calls_headD (by simpa using h)))

theorem Ty.reflectCalls_rawApply (t : Ty) (as : List Ty) :
    ∀ f ∈ (rawApply t as).reflectCalls, f ∈ t.reflectCalls ∨ f ∈ Ty.reflectCallsList as := by
  intro f hf
  cases t with
  | ctor c =>
    right
    cases c <;> simp only [rawApply, Ty.reflectCalls, List.mem_append] at hf
    all_goals first
      | exact hf
      | exact calls_headD hf
      | (rcases hf with hf | hf; exact calls_headD hf; exact calls_tail_headD hf)
  | tvar i => right; simpa [rawApply, Ty.reflectCalls] using hf
  | refined a p =>
    simp only [rawApply, Ty.reflectCalls, List.mem_append] at hf ⊢
    rcases hf with hf | hf
    · exact (Ty.reflectCalls_rawApply a as f hf).imp Or.inl id
    · exact .inl (.inr hf)
  | _ => left; simpa [rawApply] using hf

/-! ## 型の代入（正規化の前） -/

/-- 代入の像の呼出しが `S` に入る。値の像は恒等（篩の述語を変えない）。 -/
structure SubstEnv.CallsIn (θ : SubstEnv) (S : FunName → Prop) : Prop where
  values : θ.values = fun i => some (.var i)
  types : ∀ i, ∀ f ∈ (θ.types i).reflectCalls, S f
  rows : ∀ e ∈ θ.rows, ∀ f ∈ EffR.reflectCalls e, S f

theorem SubstEnv.CallsIn.up {θ : SubstEnv} {S : FunName → Prop} (h : θ.CallsIn S) : θ.up.CallsIn S where
  values := by rw [SubstEnv.up_values, h.values, upValues_id]
  types i f hf := h.types i f (by simpa [Ty.reflectCalls_shiftV] using hf)
  rows e he f hf := by
    simp only [SubstEnv.up_rows, List.mem_map] at he
    obtain ⟨e', he', rfl⟩ := he
    exact h.rows e' he' f (by simpa [EffR.reflectCalls_shiftV] using hf)

private theorem calls_rowFails {S : FunName → Prop} {es : List Eff}
    (hR : ∀ e ∈ es, ∀ f ∈ EffR.reflectCalls e, S f) (a : Atom → Bool) :
    ∀ f ∈ Ty.reflectCallsList (rowFails es a), S f := by
  intro f hf
  obtain ⟨t, ht, hft⟩ := Ty.mem_reflectCallsList.mp hf
  simp only [rowFails, List.mem_flatMap, List.mem_filter, List.mem_range] at ht
  obtain ⟨i, ⟨hi, _⟩, ht⟩ := ht
  have hg : es[i]? = some es[i] := List.getElem?_eq_getElem hi
  rw [hg] at ht
  exact hR es[i] (List.getElem_mem hi) f
    (by rw [EffR.reflectCalls_eq]; exact Ty.mem_reflectCallsList.mpr ⟨t, ht, hft⟩)

private theorem reflectCallsList_append (as bs : List Ty) :
    Ty.reflectCallsList (as ++ bs) = Ty.reflectCallsList as ++ Ty.reflectCallsList bs := by
  induction as with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, Ty.reflectCallsList, ih, List.append_assoc]

mutual
  theorem Ty.reflectCalls_rawBind (θ : SubstEnv) (S : FunName → Prop) (h : θ.CallsIn S) (a : Ty) :
      ∀ f ∈ (a.rawBind θ).reflectCalls, f ∈ a.reflectCalls ∨ S f := by
    intro f hf
    cases a with
    | tvar i => exact .inr (h.types i f hf)
    | tapp i as =>
      simp only [Ty.rawBind] at hf
      rcases Ty.reflectCalls_rawApply _ _ f hf with hf | hf
      · exact .inr (h.types i f hf)
      · simpa only [Ty.reflectCalls] using Ty.reflectCallsList_rawBind θ S h as f hf
    | refined a p =>
      simp only [Ty.rawBind, h.values, upValues_id, predBind_id, Ty.reflectCalls, List.mem_append] at hf ⊢
      rcases hf with hf | hf
      · exact (Ty.reflectCalls_rawBind θ S h a f hf).imp Or.inl id
      · exact .inl (.inr hf)
    | data d as =>
      simpa only [Ty.rawBind, Ty.reflectCalls] using Ty.reflectCallsList_rawBind θ S h as f
        (by simpa only [Ty.rawBind, Ty.reflectCalls] using hf)
    | external d as =>
      simpa only [Ty.rawBind, Ty.reflectCalls] using Ty.reflectCallsList_rawBind θ S h as f
        (by simpa only [Ty.rawBind, Ty.reflectCalls] using hf)
    | list a =>
      simpa only [Ty.rawBind, Ty.reflectCalls] using Ty.reflectCalls_rawBind θ S h a f
        (by simpa only [Ty.rawBind, Ty.reflectCalls] using hf)
    | reference a =>
      simpa only [Ty.rawBind, Ty.reflectCalls] using Ty.reflectCalls_rawBind θ S h a f
        (by simpa only [Ty.rawBind, Ty.reflectCalls] using hf)
    | lazy a =>
      simpa only [Ty.rawBind, Ty.reflectCalls] using Ty.reflectCalls_rawBind θ S h a f
        (by simpa only [Ty.rawBind, Ty.reflectCalls] using hf)
    | set a =>
      simpa only [Ty.rawBind, Ty.reflectCalls] using Ty.reflectCalls_rawBind θ S h a f
        (by simpa only [Ty.rawBind, Ty.reflectCalls] using hf)
    | dict cl a =>
      simpa only [Ty.rawBind, Ty.reflectCalls] using Ty.reflectCalls_rawBind θ S h a f
        (by simpa only [Ty.rawBind, Ty.reflectCalls] using hf)
    | map a b =>
      simp only [Ty.rawBind, Ty.reflectCalls, List.mem_append] at hf ⊢
      rcases hf with hf | hf
      · exact (Ty.reflectCalls_rawBind θ S h a f hf).imp Or.inl id
      · exact (Ty.reflectCalls_rawBind θ S h b f hf).imp Or.inr id
    | fn ns ps r e =>
      simp only [Ty.rawBind, Ty.reflectCalls, List.mem_append] at hf ⊢
      rcases hf with (hf | hf) | hf
      · exact (Ty.reflectCallsList_rawBind θ S h ps f hf).imp (Or.inl ∘ Or.inl) id
      · exact (Ty.reflectCalls_rawBind θ S h r f hf).imp (Or.inl ∘ Or.inr) id
      · exact (EffR.reflectCalls_rawBind θ S h e f hf).imp Or.inr id
    | cont b t e =>
      simp only [Ty.rawBind, Ty.reflectCalls, List.mem_append] at hf ⊢
      rcases hf with (hf | hf) | hf
      · exact (Ty.reflectCalls_rawBind θ S h b f hf).imp (Or.inl ∘ Or.inl) id
      · exact (Ty.reflectCalls_rawBind θ S h t f hf).imp (Or.inl ∘ Or.inr) id
      · exact (EffR.reflectCalls_rawBind θ S h e f hf).imp Or.inr id
    | dependentFn t =>
      simpa only [Ty.rawBind, Ty.reflectCalls] using Tel.reflectCalls_rawBind θ S h t f
        (by simpa only [Ty.rawBind, Ty.reflectCalls] using hf)
    | _ => simp [Ty.rawBind, Ty.reflectCalls] at hf
  theorem Tel.reflectCalls_rawBind (θ : SubstEnv) (S : FunName → Prop) (h : θ.CallsIn S) (t : Tel) :
      ∀ f ∈ (Tel.rawBind θ t).reflectCalls, f ∈ t.reflectCalls ∨ S f := by
    intro f hf
    cases t with
    | done r e =>
      simp only [Tel.rawBind, Tel.reflectCalls, List.mem_append] at hf ⊢
      rcases hf with hf | hf
      · exact (Ty.reflectCalls_rawBind θ S h r f hf).imp Or.inl id
      · exact (EffR.reflectCalls_rawBind θ S h e f hf).imp Or.inr id
    | param n a t =>
      simp only [Tel.rawBind, Tel.reflectCalls, List.mem_append] at hf ⊢
      rcases hf with hf | hf
      · exact (Ty.reflectCalls_rawBind θ S h a f hf).imp Or.inl id
      · exact (Tel.reflectCalls_rawBind θ.up S h.up t f hf).imp Or.inr id
  theorem Ty.reflectCallsList_rawBind (θ : SubstEnv) (S : FunName → Prop) (h : θ.CallsIn S) (as : List Ty) :
      ∀ f ∈ Ty.reflectCallsList (rawBindTys θ as), f ∈ Ty.reflectCallsList as ∨ S f := by
    intro f hf
    cases as with
    | nil => simp [rawBindTys, Ty.reflectCallsList] at hf
    | cons a as =>
      simp only [rawBindTys, Ty.reflectCallsList, List.mem_append] at hf ⊢
      rcases hf with hf | hf
      · exact (Ty.reflectCalls_rawBind θ S h a f hf).imp Or.inl id
      · exact (Ty.reflectCallsList_rawBind θ S h as f hf).imp Or.inr id
  theorem EffR.reflectCalls_rawBind (θ : SubstEnv) (S : FunName → Prop) (h : θ.CallsIn S) (e : Eff) :
      ∀ f ∈ EffR.reflectCalls (Eff.rawBind θ e), f ∈ EffR.reflectCalls e ∨ S f := by
    intro f hf
    cases e with
    | mk a fs =>
      simp only [Eff.rawBind, EffR.reflectCalls, reflectCallsList_append, List.mem_append] at hf ⊢
      rcases hf with hf | hf
      · exact Ty.reflectCallsList_rawBind θ S h fs f hf
      · exact .inr (calls_rowFails h.rows a f hf)
end

/-! ## 型の代入（正規化の前）の後の data の名前

辺を集める data の辿りは、型に現れる data の名前（`Ty.reflectDataRefs`）から始まる。型の引数を代入した後の
型の data の名前は、元の型の名前と、代入した型・行の像の名前に含まれる（型構成子の変数に `.ctor (.data d)` を
代入すれば `d` が加わる）。 -/

theorem Ty.mem_reflectDataRefsList {x : DataName} {as : List Ty} :
    x ∈ Ty.reflectDataRefsList as ↔ ∃ a ∈ as, x ∈ a.reflectDataRefs := by
  induction as with
  | nil => simp [Ty.reflectDataRefsList]
  | cons a as ih => simp [Ty.reflectDataRefsList, ih]

theorem EffR.reflectDataRefs_eq (e : Eff) : EffR.reflectDataRefs e = Ty.reflectDataRefsList e.fails := by
  cases e; rfl

mutual
  theorem Ty.reflectDataRefs_shiftV (k c : Nat) (a : Ty) :
      (a.shiftV k c).reflectDataRefs = a.reflectDataRefs := by
    cases a <;> simp only [Ty.shiftV, Ty.reflectDataRefs, Ty.reflectDataRefs_shiftV, Ty.reflectDataRefsList_shiftV,
      EffR.reflectDataRefs_shiftV, Tel.reflectDataRefs_shiftV]
  theorem Tel.reflectDataRefs_shiftV (k c : Nat) (t : Tel) :
      (Tel.shiftV k c t).reflectDataRefs = t.reflectDataRefs := by
    cases t <;> simp only [Tel.shiftV, Tel.reflectDataRefs, Ty.reflectDataRefs_shiftV, EffR.reflectDataRefs_shiftV,
      Tel.reflectDataRefs_shiftV]
  theorem Ty.reflectDataRefsList_shiftV (k c : Nat) (as : List Ty) :
      Ty.reflectDataRefsList (shiftVTys k c as) = Ty.reflectDataRefsList as := by
    cases as <;> simp only [shiftVTys, Ty.reflectDataRefsList, Ty.reflectDataRefs_shiftV,
      Ty.reflectDataRefsList_shiftV]
  theorem EffR.reflectDataRefs_shiftV (k c : Nat) (e : Eff) :
      EffR.reflectDataRefs (Eff.shiftV k c e) = EffR.reflectDataRefs e := by
    cases e; simp only [Eff.shiftV, EffR.reflectDataRefs, Ty.reflectDataRefsList_shiftV]
end

private theorem refs_headD {x : DataName} {as : List Ty} (h : x ∈ (as.headD (.base .unit)).reflectDataRefs) :
    x ∈ Ty.reflectDataRefsList as := by
  cases as with
  | nil => simp [Ty.reflectDataRefs] at h
  | cons a as => exact List.mem_append.mpr (.inl (by simpa using h))

private theorem refs_tail_headD {x : DataName} {as : List Ty}
    (h : x ∈ (as.tail.headD (.base .unit)).reflectDataRefs) : x ∈ Ty.reflectDataRefsList as := by
  cases as with
  | nil => simp [Ty.reflectDataRefs] at h
  | cons a as => exact List.mem_append.mpr (.inr (refs_headD (by simpa using h)))

theorem Ty.reflectDataRefs_rawApply (t : Ty) (as : List Ty) :
    ∀ x ∈ (rawApply t as).reflectDataRefs, x ∈ t.reflectDataRefs ∨ x ∈ Ty.reflectDataRefsList as := by
  intro x hx
  cases t with
  | ctor c =>
    cases c with
    | data d =>
      simp only [rawApply, Ty.reflectDataRefs, List.mem_cons] at hx ⊢
      rcases hx with hx | hx
      · exact .inl (.inl hx)
      · exact .inr hx
    | _ =>
      right
      simp only [rawApply, Ty.reflectDataRefs, List.mem_append] at hx
      all_goals first
        | exact hx
        | exact refs_headD hx
        | (rcases hx with hx | hx; exact refs_headD hx; exact refs_tail_headD hx)
  | tvar i => right; simpa [rawApply, Ty.reflectDataRefs] using hx
  | refined a p =>
    simp only [rawApply, Ty.reflectDataRefs] at hx ⊢
    exact Ty.reflectDataRefs_rawApply a as x hx
  | _ => left; simpa [rawApply] using hx

/-- 代入の型・行の像の data の名前が `S` に入る。 -/
structure SubstEnv.DataRefsIn (θ : SubstEnv) (S : DataName → Prop) : Prop where
  types : ∀ i, ∀ x ∈ (θ.types i).reflectDataRefs, S x
  rows : ∀ e ∈ θ.rows, ∀ x ∈ EffR.reflectDataRefs e, S x

theorem SubstEnv.DataRefsIn.up {θ : SubstEnv} {S : DataName → Prop} (h : θ.DataRefsIn S) : θ.up.DataRefsIn S where
  types i x hx := h.types i x (by simpa [Ty.reflectDataRefs_shiftV] using hx)
  rows e he x hx := by
    simp only [SubstEnv.up_rows, List.mem_map] at he
    obtain ⟨e', he', rfl⟩ := he
    exact h.rows e' he' x (by simpa [EffR.reflectDataRefs_shiftV] using hx)

private theorem refs_rowFails {S : DataName → Prop} {es : List Eff}
    (hR : ∀ e ∈ es, ∀ x ∈ EffR.reflectDataRefs e, S x) (a : Atom → Bool) :
    ∀ x ∈ Ty.reflectDataRefsList (rowFails es a), S x := by
  intro x hx
  obtain ⟨t, ht, hxt⟩ := Ty.mem_reflectDataRefsList.mp hx
  simp only [rowFails, List.mem_flatMap, List.mem_filter, List.mem_range] at ht
  obtain ⟨i, ⟨hi, _⟩, ht⟩ := ht
  have hg : es[i]? = some es[i] := List.getElem?_eq_getElem hi
  rw [hg] at ht
  exact hR es[i] (List.getElem_mem hi) x
    (by rw [EffR.reflectDataRefs_eq]; exact Ty.mem_reflectDataRefsList.mpr ⟨t, ht, hxt⟩)

private theorem reflectDataRefsList_append (as bs : List Ty) :
    Ty.reflectDataRefsList (as ++ bs) = Ty.reflectDataRefsList as ++ Ty.reflectDataRefsList bs := by
  induction as with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, Ty.reflectDataRefsList, ih, List.append_assoc]

mutual
  theorem Ty.reflectDataRefs_rawBind (θ : SubstEnv) (S : DataName → Prop) (h : θ.DataRefsIn S) (a : Ty) :
      ∀ x ∈ (a.rawBind θ).reflectDataRefs, x ∈ a.reflectDataRefs ∨ S x := by
    intro x hx
    cases a with
    | tvar i => exact .inr (h.types i x hx)
    | tapp i as =>
      simp only [Ty.rawBind] at hx
      rcases Ty.reflectDataRefs_rawApply _ _ x hx with hx | hx
      · exact .inr (h.types i x hx)
      · simpa only [Ty.reflectDataRefs] using Ty.reflectDataRefsList_rawBind θ S h as x hx
    | refined a p =>
      simp only [Ty.rawBind, Ty.reflectDataRefs] at hx ⊢
      exact Ty.reflectDataRefs_rawBind θ S h a x hx
    | data d as =>
      simp only [Ty.rawBind, Ty.reflectDataRefs, List.mem_cons] at hx ⊢
      rcases hx with hx | hx
      · exact .inl (.inl hx)
      · exact (Ty.reflectDataRefsList_rawBind θ S h as x hx).imp Or.inr id
    | external d as =>
      simpa only [Ty.rawBind, Ty.reflectDataRefs] using Ty.reflectDataRefsList_rawBind θ S h as x
        (by simpa only [Ty.rawBind, Ty.reflectDataRefs] using hx)
    | list a =>
      simpa only [Ty.rawBind, Ty.reflectDataRefs] using Ty.reflectDataRefs_rawBind θ S h a x
        (by simpa only [Ty.rawBind, Ty.reflectDataRefs] using hx)
    | reference a =>
      simpa only [Ty.rawBind, Ty.reflectDataRefs] using Ty.reflectDataRefs_rawBind θ S h a x
        (by simpa only [Ty.rawBind, Ty.reflectDataRefs] using hx)
    | lazy a =>
      simpa only [Ty.rawBind, Ty.reflectDataRefs] using Ty.reflectDataRefs_rawBind θ S h a x
        (by simpa only [Ty.rawBind, Ty.reflectDataRefs] using hx)
    | set a =>
      simpa only [Ty.rawBind, Ty.reflectDataRefs] using Ty.reflectDataRefs_rawBind θ S h a x
        (by simpa only [Ty.rawBind, Ty.reflectDataRefs] using hx)
    | dict cl a =>
      simpa only [Ty.rawBind, Ty.reflectDataRefs] using Ty.reflectDataRefs_rawBind θ S h a x
        (by simpa only [Ty.rawBind, Ty.reflectDataRefs] using hx)
    | map a b =>
      simp only [Ty.rawBind, Ty.reflectDataRefs, List.mem_append] at hx ⊢
      rcases hx with hx | hx
      · exact (Ty.reflectDataRefs_rawBind θ S h a x hx).imp Or.inl id
      · exact (Ty.reflectDataRefs_rawBind θ S h b x hx).imp Or.inr id
    | fn ns ps r e =>
      simp only [Ty.rawBind, Ty.reflectDataRefs, List.mem_append] at hx ⊢
      rcases hx with (hx | hx) | hx
      · exact (Ty.reflectDataRefsList_rawBind θ S h ps x hx).imp (Or.inl ∘ Or.inl) id
      · exact (Ty.reflectDataRefs_rawBind θ S h r x hx).imp (Or.inl ∘ Or.inr) id
      · exact (EffR.reflectDataRefs_rawBind θ S h e x hx).imp Or.inr id
    | cont b t e =>
      simp only [Ty.rawBind, Ty.reflectDataRefs, List.mem_append] at hx ⊢
      rcases hx with (hx | hx) | hx
      · exact (Ty.reflectDataRefs_rawBind θ S h b x hx).imp (Or.inl ∘ Or.inl) id
      · exact (Ty.reflectDataRefs_rawBind θ S h t x hx).imp (Or.inl ∘ Or.inr) id
      · exact (EffR.reflectDataRefs_rawBind θ S h e x hx).imp Or.inr id
    | dependentFn t =>
      simpa only [Ty.rawBind, Ty.reflectDataRefs] using Tel.reflectDataRefs_rawBind θ S h t x
        (by simpa only [Ty.rawBind, Ty.reflectDataRefs] using hx)
    | ctor φ => exact .inl (by simpa only [Ty.rawBind] using hx)
    | _ => simp [Ty.rawBind, Ty.reflectDataRefs] at hx
  theorem Tel.reflectDataRefs_rawBind (θ : SubstEnv) (S : DataName → Prop) (h : θ.DataRefsIn S) (t : Tel) :
      ∀ x ∈ (Tel.rawBind θ t).reflectDataRefs, x ∈ t.reflectDataRefs ∨ S x := by
    intro x hx
    cases t with
    | done r e =>
      simp only [Tel.rawBind, Tel.reflectDataRefs, List.mem_append] at hx ⊢
      rcases hx with hx | hx
      · exact (Ty.reflectDataRefs_rawBind θ S h r x hx).imp Or.inl id
      · exact (EffR.reflectDataRefs_rawBind θ S h e x hx).imp Or.inr id
    | param n a t =>
      simp only [Tel.rawBind, Tel.reflectDataRefs, List.mem_append] at hx ⊢
      rcases hx with hx | hx
      · exact (Ty.reflectDataRefs_rawBind θ S h a x hx).imp Or.inl id
      · exact (Tel.reflectDataRefs_rawBind θ.up S h.up t x hx).imp Or.inr id
  theorem Ty.reflectDataRefsList_rawBind (θ : SubstEnv) (S : DataName → Prop) (h : θ.DataRefsIn S) (as : List Ty) :
      ∀ x ∈ Ty.reflectDataRefsList (rawBindTys θ as), x ∈ Ty.reflectDataRefsList as ∨ S x := by
    intro x hx
    cases as with
    | nil => simp [rawBindTys, Ty.reflectDataRefsList] at hx
    | cons a as =>
      simp only [rawBindTys, Ty.reflectDataRefsList, List.mem_append] at hx ⊢
      rcases hx with hx | hx
      · exact (Ty.reflectDataRefs_rawBind θ S h a x hx).imp Or.inl id
      · exact (Ty.reflectDataRefsList_rawBind θ S h as x hx).imp Or.inr id
  theorem EffR.reflectDataRefs_rawBind (θ : SubstEnv) (S : DataName → Prop) (h : θ.DataRefsIn S) (e : Eff) :
      ∀ x ∈ EffR.reflectDataRefs (Eff.rawBind θ e), x ∈ EffR.reflectDataRefs e ∨ S x := by
    intro x hx
    cases e with
    | mk a fs =>
      simp only [Eff.rawBind, EffR.reflectDataRefs, reflectDataRefsList_append, List.mem_append] at hx ⊢
      rcases hx with hx | hx
      · exact Ty.reflectDataRefsList_rawBind θ S h fs x hx
      · exact .inr (refs_rowFails h.rows a x hx)
end

/-! ## 正規化 -/

theorem Pred.reflectCalls_conjuncts (p : Pred) : ∀ q ∈ p.conjuncts, ∀ f ∈ q.reflectCalls, f ∈ p.reflectCalls := by
  intro q hq f hf
  induction p with
  | truth => simp [Pred.conjuncts] at hq
  | and p₁ p₂ ih₁ ih₂ =>
    simp only [Pred.conjuncts, List.mem_append] at hq
    simp only [Pred.reflectCalls, List.mem_append]
    rcases hq with hq | hq
    · exact .inl (ih₁ hq)
    · exact .inr (ih₂ hq)
  | _ => simp only [Pred.conjuncts, List.mem_singleton] at hq; subst hq; exact hf

theorem Ty.reflectCalls_core (a : Ty) : ∀ f ∈ a.core.reflectCalls, f ∈ a.reflectCalls := by
  intro f hf
  cases a with
  | refined a p =>
    simp only [Ty.core] at hf
    simp only [Ty.reflectCalls, List.mem_append]
    exact .inl (Ty.reflectCalls_core a f hf)
  | _ => simpa using hf

theorem Ty.reflectCalls_refinementPredicates (a : Ty) :
    ∀ q ∈ a.refinementPredicates, ∀ f ∈ q.reflectCalls, f ∈ a.reflectCalls := by
  intro q hq f hf
  cases a with
  | refined a p =>
    simp only [Ty.refinementPredicates, List.mem_append] at hq
    simp only [Ty.reflectCalls, List.mem_append]
    rcases hq with hq | hq
    · exact .inl (Ty.reflectCalls_refinementPredicates a q hq f hf)
    · exact .inr (Pred.reflectCalls_conjuncts p q hq f hf)
  | _ => simp [Ty.refinementPredicates] at hq

theorem Pred.reflectCalls_ofConjuncts (ps : List Pred) :
    ∀ f ∈ (Pred.ofConjuncts ps).reflectCalls, ∃ q ∈ ps, f ∈ q.reflectCalls := by
  intro f hf
  induction ps with
  | nil => simp [Pred.ofConjuncts, Pred.reflectCalls] at hf
  | cons p ps ih =>
    cases ps with
    | nil => exact ⟨p, List.mem_cons_self, hf⟩
    | cons q qs =>
      simp only [Pred.ofConjuncts, Pred.reflectCalls, List.mem_append] at hf
      rcases hf with hf | hf
      · exact ⟨p, List.mem_cons_self, hf⟩
      · obtain ⟨r, hr, hfr⟩ := ih hf
        exact ⟨r, List.mem_cons_of_mem p hr, hfr⟩

theorem Ty.reflectCalls_refineNorm (a : Ty) (p : Pred) :
    ∀ f ∈ (Ty.refineNorm a p).reflectCalls, f ∈ a.reflectCalls ∨ f ∈ p.reflectCalls := by
  intro f hf
  unfold Ty.refineNorm at hf
  cases hps : a.refinementPredicates ++ p.conjuncts with
  | nil => rw [hps] at hf; exact .inl (Ty.reflectCalls_core a f hf)
  | cons q qs =>
    rw [hps] at hf
    simp only [Ty.packRefinements, Ty.reflectCalls, List.mem_append] at hf
    rcases hf with hf | hf
    · exact .inl (Ty.reflectCalls_core a f hf)
    · obtain ⟨r, hr, hfr⟩ := Pred.reflectCalls_ofConjuncts _ f hf
      rw [← hps] at hr
      rcases List.mem_append.mp hr with hr | hr
      · exact .inl (Ty.reflectCalls_refinementPredicates a r hr f hfr)
      · exact .inr (Pred.reflectCalls_conjuncts p r hr f hfr)

theorem Ty.reflectCalls_toTel (ns : List String) :
    ∀ (ps : List Ty) (r : Ty) (e : Eff), ns.length = ps.length →
      ∀ f, f ∈ Ty.reflectCallsList ps ∨ f ∈ r.reflectCalls ∨ f ∈ EffR.reflectCalls e →
        f ∈ (Ty.toTel ns ps r e).reflectCalls := by
  induction ns with
  | nil =>
    intro ps r e hl f hf
    cases ps with
    | nil =>
      simp only [Ty.toTel, Tel.reflectCalls, List.mem_append]
      simpa [Ty.reflectCallsList] using hf
    | cons => simp at hl
  | cons n ns ih =>
    intro ps r e hl f hf
    cases ps with
    | nil => simp at hl
    | cons a ps =>
      simp only [Ty.toTel, Tel.reflectCalls, List.mem_append]
      simp only [Ty.reflectCallsList, List.mem_append] at hf
      have hl' : ns.length = ps.length := by simpa using hl
      rcases hf with (hf | hf) | hf
      · exact .inl hf
      · exact .inr (ih _ _ _ (by simpa [shiftVTys_eq_map] using hl') f (.inl (by rwa [Ty.reflectCallsList_shiftV])))
      · exact .inr (ih _ _ _ (by simpa [shiftVTys_eq_map] using hl') f (.inr (by
          rcases hf with hf | hf
          · exact .inl (by rwa [Ty.reflectCalls_shiftV])
          · exact .inr (by rwa [EffR.reflectCalls_shiftV]))))

theorem Ty.reflectCalls_foldFn (t : Tel) : ∀ f ∈ (Ty.foldFn t).reflectCalls, f ∈ t.reflectCalls := by
  intro f hf
  cases hv : t.fnView? with
  | none => simpa [Ty.foldFn, hv, Ty.reflectCalls] using hf
  | some v =>
    have ht := (Tel.fnView?_eq_some_iff t v).mp hv
    simp only [Ty.foldFn, hv, Ty.reflectCalls, List.mem_append] at hf
    rw [← ht]
    exact Ty.reflectCalls_toTel v.names v.params v.result v.effect v.names_wf.1 f
      (by rcases hf with (hf | hf) | hf <;> simp [hf])

mutual
  theorem Ty.reflectCalls_norm (a : Ty) : ∀ f ∈ a.norm.reflectCalls, f ∈ a.reflectCalls := by
    intro f hf
    cases a with
    | refined a p =>
      simp only [Ty.norm] at hf
      simp only [Ty.reflectCalls, List.mem_append]
      exact (Ty.reflectCalls_refineNorm a.norm p f hf).imp (Ty.reflectCalls_norm a f) id
    | dependentFn t =>
      simp only [Ty.norm] at hf
      simpa only [Ty.reflectCalls] using Tel.reflectCalls_norm t f (Ty.reflectCalls_foldFn _ f hf)
    | data d as =>
      simpa only [Ty.norm, Ty.reflectCalls] using Ty.reflectCallsList_norm as f
        (by simpa only [Ty.norm, Ty.reflectCalls] using hf)
    | external d as =>
      simpa only [Ty.norm, Ty.reflectCalls] using Ty.reflectCallsList_norm as f
        (by simpa only [Ty.norm, Ty.reflectCalls] using hf)
    | tapp i as =>
      simpa only [Ty.norm, Ty.reflectCalls] using Ty.reflectCallsList_norm as f
        (by simpa only [Ty.norm, Ty.reflectCalls] using hf)
    | list a =>
      simpa only [Ty.norm, Ty.reflectCalls] using Ty.reflectCalls_norm a f
        (by simpa only [Ty.norm, Ty.reflectCalls] using hf)
    | reference a =>
      simpa only [Ty.norm, Ty.reflectCalls] using Ty.reflectCalls_norm a f
        (by simpa only [Ty.norm, Ty.reflectCalls] using hf)
    | lazy a =>
      simpa only [Ty.norm, Ty.reflectCalls] using Ty.reflectCalls_norm a f
        (by simpa only [Ty.norm, Ty.reflectCalls] using hf)
    | set a =>
      simpa only [Ty.norm, Ty.reflectCalls] using Ty.reflectCalls_norm a f
        (by simpa only [Ty.norm, Ty.reflectCalls] using hf)
    | dict cl a =>
      simpa only [Ty.norm, Ty.reflectCalls] using Ty.reflectCalls_norm a f
        (by simpa only [Ty.norm, Ty.reflectCalls] using hf)
    | map a b =>
      simp only [Ty.norm, Ty.reflectCalls, List.mem_append] at hf ⊢
      exact hf.imp (Ty.reflectCalls_norm a f) (Ty.reflectCalls_norm b f)
    | fn ns ps r e =>
      simp only [Ty.norm, Ty.reflectCalls, List.mem_append] at hf ⊢
      exact hf.imp (Or.imp (Ty.reflectCallsList_norm ps f) (Ty.reflectCalls_norm r f)) (EffR.reflectCalls_norm e f)
    | cont b t e =>
      simp only [Ty.norm, Ty.reflectCalls, List.mem_append] at hf ⊢
      exact hf.imp (Or.imp (Ty.reflectCalls_norm b f) (Ty.reflectCalls_norm t f)) (EffR.reflectCalls_norm e f)
    | _ => simp [Ty.norm, Ty.reflectCalls] at hf
  theorem Tel.reflectCalls_norm (t : Tel) : ∀ f ∈ (Tel.norm t).reflectCalls, f ∈ t.reflectCalls := by
    intro f hf
    cases t with
    | done r e =>
      simp only [Tel.norm, Tel.reflectCalls, List.mem_append] at hf ⊢
      exact hf.imp (Ty.reflectCalls_norm r f) (EffR.reflectCalls_norm e f)
    | param n a t =>
      simp only [Tel.norm, Tel.reflectCalls, List.mem_append] at hf ⊢
      exact hf.imp (Ty.reflectCalls_norm a f) (Tel.reflectCalls_norm t f)
  theorem Ty.reflectCallsList_norm (as : List Ty) :
      ∀ f ∈ Ty.reflectCallsList (Ty.normTys as), f ∈ Ty.reflectCallsList as := by
    intro f hf
    cases as with
    | nil => simp [Ty.normTys, Ty.reflectCallsList] at hf
    | cons a as =>
      simp only [Ty.normTys, Ty.reflectCallsList, List.mem_append] at hf ⊢
      exact hf.imp (Ty.reflectCalls_norm a f) (Ty.reflectCallsList_norm as f)
  theorem EffR.reflectCalls_norm (e : Eff) : ∀ f ∈ EffR.reflectCalls (Eff.norm e), f ∈ EffR.reflectCalls e := by
    intro f hf
    cases e with
    | mk a fs =>
      simp only [Eff.norm, EffR.reflectCalls] at hf ⊢
      obtain ⟨t, ht, hft⟩ := Ty.mem_reflectCallsList.mp hf
      exact Ty.reflectCallsList_norm fs f
        (Ty.mem_reflectCallsList.mpr ⟨t, Order.mem_sortUnique.mp ht, hft⟩)
end

/-! ## 型の引数の代入 -/

theorem typeEnvAt_callsIn (c : Nat) (ts : List Ty) (es : List Eff) :
    (typeEnvAt c ts es).CallsIn
      (fun f => (∃ t ∈ ts, f ∈ t.reflectCalls) ∨ ∃ e ∈ es, f ∈ EffR.reflectCalls e) where
  values := rfl
  types i f hf := by
    simp only [typeEnvAt] at hf
    split at hf
    · simp [Ty.reflectCalls] at hf
    · split at hf
      · rw [Ty.reflectCalls_shiftTypes] at hf
        cases hg : ts[i - c]? with
        | none => rw [hg] at hf; simp [Ty.reflectCalls] at hf
        | some t => rw [hg] at hf; exact .inl ⟨t, List.mem_of_getElem? hg, hf⟩
      · simp [Ty.reflectCalls] at hf
  rows e he f hf := by
    simp only [typeEnvAt, List.mem_map] at he
    obtain ⟨e', he', rfl⟩ := he
    exact .inr ⟨e', he', by rwa [EffR.reflectCalls_shiftTypes] at hf⟩

/-- 型の引数の代入の後の呼出しは、元の型の呼出しと、代入する型・行の呼出しに含まれる。 -/
theorem Ty.reflectCalls_substAt (c : Nat) (ts : List Ty) (es : List Eff) (a : Ty) :
    ∀ f ∈ (a.substAt c ts es).reflectCalls,
      f ∈ a.reflectCalls ∨ (∃ t ∈ ts, f ∈ t.reflectCalls) ∨ ∃ e ∈ es, f ∈ EffR.reflectCalls e := by
  intro f hf
  exact Ty.reflectCalls_rawBind _ _ (typeEnvAt_callsIn c ts es) a f (Ty.reflectCalls_norm _ f hf)

theorem Ty.reflectCalls_subst (ts : List Ty) (es : List Eff) (a : Ty) :
    ∀ f ∈ (a.subst ts es).reflectCalls,
      f ∈ a.reflectCalls ∨ (∃ t ∈ ts, f ∈ t.reflectCalls) ∨ ∃ e ∈ es, f ∈ EffR.reflectCalls e :=
  Ty.reflectCalls_substAt 0 ts es a

/-! ## 型の引数の代入の後の data の名前 -/

theorem Ty.reflectDataRefs_core (a : Ty) : ∀ x ∈ a.core.reflectDataRefs, x ∈ a.reflectDataRefs := by
  intro x hx
  cases a with
  | refined a p =>
    simp only [Ty.core] at hx
    simp only [Ty.reflectDataRefs]
    exact Ty.reflectDataRefs_core a x hx
  | _ => simpa using hx

theorem Ty.reflectDataRefs_refineNorm (a : Ty) (p : Pred) :
    ∀ x ∈ (Ty.refineNorm a p).reflectDataRefs, x ∈ a.reflectDataRefs := by
  intro x hx
  unfold Ty.refineNorm at hx
  cases hps : a.refinementPredicates ++ p.conjuncts with
  | nil => rw [hps] at hx; exact Ty.reflectDataRefs_core a x hx
  | cons q qs =>
    rw [hps] at hx
    simp only [Ty.packRefinements, Ty.reflectDataRefs] at hx
    exact Ty.reflectDataRefs_core a x hx

theorem Ty.reflectDataRefs_toTel (ns : List String) :
    ∀ (ps : List Ty) (r : Ty) (e : Eff), ns.length = ps.length →
      ∀ x, x ∈ Ty.reflectDataRefsList ps ∨ x ∈ r.reflectDataRefs ∨ x ∈ EffR.reflectDataRefs e →
        x ∈ (Ty.toTel ns ps r e).reflectDataRefs := by
  induction ns with
  | nil =>
    intro ps r e hl x hx
    cases ps with
    | nil =>
      simp only [Ty.toTel, Tel.reflectDataRefs, List.mem_append]
      simpa [Ty.reflectDataRefsList] using hx
    | cons => simp at hl
  | cons n ns ih =>
    intro ps r e hl x hx
    cases ps with
    | nil => simp at hl
    | cons a ps =>
      simp only [Ty.toTel, Tel.reflectDataRefs, List.mem_append]
      simp only [Ty.reflectDataRefsList, List.mem_append] at hx
      have hl' : ns.length = ps.length := by simpa using hl
      rcases hx with (hx | hx) | hx
      · exact .inl hx
      · exact .inr (ih _ _ _ (by simpa [shiftVTys_eq_map] using hl') x
          (.inl (by rwa [Ty.reflectDataRefsList_shiftV])))
      · exact .inr (ih _ _ _ (by simpa [shiftVTys_eq_map] using hl') x (.inr (by
          rcases hx with hx | hx
          · exact .inl (by rwa [Ty.reflectDataRefs_shiftV])
          · exact .inr (by rwa [EffR.reflectDataRefs_shiftV]))))

theorem Ty.reflectDataRefs_foldFn (t : Tel) : ∀ x ∈ (Ty.foldFn t).reflectDataRefs, x ∈ t.reflectDataRefs := by
  intro x hx
  cases hv : t.fnView? with
  | none => simpa [Ty.foldFn, hv, Ty.reflectDataRefs] using hx
  | some v =>
    have ht := (Tel.fnView?_eq_some_iff t v).mp hv
    simp only [Ty.foldFn, hv, Ty.reflectDataRefs, List.mem_append] at hx
    rw [← ht]
    exact Ty.reflectDataRefs_toTel v.names v.params v.result v.effect v.names_wf.1 x
      (by rcases hx with (hx | hx) | hx <;> simp [hx])

mutual
  theorem Ty.reflectDataRefs_norm (a : Ty) : ∀ x ∈ a.norm.reflectDataRefs, x ∈ a.reflectDataRefs := by
    intro x hx
    cases a with
    | refined a p =>
      simp only [Ty.norm] at hx
      simp only [Ty.reflectDataRefs]
      exact Ty.reflectDataRefs_norm a x (Ty.reflectDataRefs_refineNorm a.norm p x hx)
    | dependentFn t =>
      simp only [Ty.norm] at hx
      simpa only [Ty.reflectDataRefs] using Tel.reflectDataRefs_norm t x (Ty.reflectDataRefs_foldFn _ x hx)
    | data d as =>
      simp only [Ty.norm, Ty.reflectDataRefs, List.mem_cons] at hx ⊢
      exact hx.imp id (Ty.reflectDataRefsList_norm as x)
    | external d as =>
      simpa only [Ty.norm, Ty.reflectDataRefs] using Ty.reflectDataRefsList_norm as x
        (by simpa only [Ty.norm, Ty.reflectDataRefs] using hx)
    | tapp i as =>
      simpa only [Ty.norm, Ty.reflectDataRefs] using Ty.reflectDataRefsList_norm as x
        (by simpa only [Ty.norm, Ty.reflectDataRefs] using hx)
    | list a =>
      simpa only [Ty.norm, Ty.reflectDataRefs] using Ty.reflectDataRefs_norm a x
        (by simpa only [Ty.norm, Ty.reflectDataRefs] using hx)
    | reference a =>
      simpa only [Ty.norm, Ty.reflectDataRefs] using Ty.reflectDataRefs_norm a x
        (by simpa only [Ty.norm, Ty.reflectDataRefs] using hx)
    | lazy a =>
      simpa only [Ty.norm, Ty.reflectDataRefs] using Ty.reflectDataRefs_norm a x
        (by simpa only [Ty.norm, Ty.reflectDataRefs] using hx)
    | set a =>
      simpa only [Ty.norm, Ty.reflectDataRefs] using Ty.reflectDataRefs_norm a x
        (by simpa only [Ty.norm, Ty.reflectDataRefs] using hx)
    | dict cl a =>
      simpa only [Ty.norm, Ty.reflectDataRefs] using Ty.reflectDataRefs_norm a x
        (by simpa only [Ty.norm, Ty.reflectDataRefs] using hx)
    | map a b =>
      simp only [Ty.norm, Ty.reflectDataRefs, List.mem_append] at hx ⊢
      exact hx.imp (Ty.reflectDataRefs_norm a x) (Ty.reflectDataRefs_norm b x)
    | fn ns ps r e =>
      simp only [Ty.norm, Ty.reflectDataRefs, List.mem_append] at hx ⊢
      exact hx.imp (Or.imp (Ty.reflectDataRefsList_norm ps x) (Ty.reflectDataRefs_norm r x))
        (EffR.reflectDataRefs_norm e x)
    | cont b t e =>
      simp only [Ty.norm, Ty.reflectDataRefs, List.mem_append] at hx ⊢
      exact hx.imp (Or.imp (Ty.reflectDataRefs_norm b x) (Ty.reflectDataRefs_norm t x))
        (EffR.reflectDataRefs_norm e x)
    | ctor φ => simpa only [Ty.norm] using hx
    | _ => simp [Ty.norm, Ty.reflectDataRefs] at hx
  theorem Tel.reflectDataRefs_norm (t : Tel) : ∀ x ∈ (Tel.norm t).reflectDataRefs, x ∈ t.reflectDataRefs := by
    intro x hx
    cases t with
    | done r e =>
      simp only [Tel.norm, Tel.reflectDataRefs, List.mem_append] at hx ⊢
      exact hx.imp (Ty.reflectDataRefs_norm r x) (EffR.reflectDataRefs_norm e x)
    | param n a t =>
      simp only [Tel.norm, Tel.reflectDataRefs, List.mem_append] at hx ⊢
      exact hx.imp (Ty.reflectDataRefs_norm a x) (Tel.reflectDataRefs_norm t x)
  theorem Ty.reflectDataRefsList_norm (as : List Ty) :
      ∀ x ∈ Ty.reflectDataRefsList (Ty.normTys as), x ∈ Ty.reflectDataRefsList as := by
    intro x hx
    cases as with
    | nil => simp [Ty.normTys, Ty.reflectDataRefsList] at hx
    | cons a as =>
      simp only [Ty.normTys, Ty.reflectDataRefsList, List.mem_append] at hx ⊢
      exact hx.imp (Ty.reflectDataRefs_norm a x) (Ty.reflectDataRefsList_norm as x)
  theorem EffR.reflectDataRefs_norm (e : Eff) :
      ∀ x ∈ EffR.reflectDataRefs (Eff.norm e), x ∈ EffR.reflectDataRefs e := by
    intro x hx
    cases e with
    | mk a fs =>
      simp only [Eff.norm, EffR.reflectDataRefs] at hx ⊢
      obtain ⟨t, ht, hxt⟩ := Ty.mem_reflectDataRefsList.mp hx
      exact Ty.reflectDataRefsList_norm fs x
        (Ty.mem_reflectDataRefsList.mpr ⟨t, Order.mem_sortUnique.mp ht, hxt⟩)
end

mutual
  theorem Ty.reflectDataRefs_shiftTypes (k c : Nat) (a : Ty) :
      (shiftTypes k c a).reflectDataRefs = a.reflectDataRefs := by
    cases a <;> simp only [shiftTypes, Ty.reflectDataRefs, Ty.reflectDataRefs_shiftTypes,
      Ty.reflectDataRefsList_shiftTypes, EffR.reflectDataRefs_shiftTypes, Tel.reflectDataRefs_shiftTypes]
  theorem Tel.reflectDataRefs_shiftTypes (k c : Nat) (t : Tel) :
      (shiftTelTypes k c t).reflectDataRefs = t.reflectDataRefs := by
    cases t <;> simp only [shiftTelTypes, Tel.reflectDataRefs, Ty.reflectDataRefs_shiftTypes,
      EffR.reflectDataRefs_shiftTypes, Tel.reflectDataRefs_shiftTypes]
  theorem Ty.reflectDataRefsList_shiftTypes (k c : Nat) (as : List Ty) :
      Ty.reflectDataRefsList (shiftTypesList k c as) = Ty.reflectDataRefsList as := by
    cases as <;> simp only [shiftTypesList, Ty.reflectDataRefsList, Ty.reflectDataRefs_shiftTypes,
      Ty.reflectDataRefsList_shiftTypes]
  theorem EffR.reflectDataRefs_shiftTypes (k c : Nat) (e : Eff) :
      EffR.reflectDataRefs (shiftRowsTypes k c e) = EffR.reflectDataRefs e := by
    cases e; simp only [shiftRowsTypes, EffR.reflectDataRefs, Ty.reflectDataRefsList_shiftTypes]
end

theorem typeEnvAt_dataRefsIn (c : Nat) (ts : List Ty) (es : List Eff) :
    (typeEnvAt c ts es).DataRefsIn
      (fun x => (∃ t ∈ ts, x ∈ t.reflectDataRefs) ∨ ∃ e ∈ es, x ∈ EffR.reflectDataRefs e) where
  types i x hx := by
    simp only [typeEnvAt] at hx
    split at hx
    · simp [Ty.reflectDataRefs] at hx
    · split at hx
      · rw [Ty.reflectDataRefs_shiftTypes] at hx
        cases hg : ts[i - c]? with
        | none => rw [hg] at hx; simp [Ty.reflectDataRefs] at hx
        | some t => rw [hg] at hx; exact .inl ⟨t, List.mem_of_getElem? hg, hx⟩
      · simp [Ty.reflectDataRefs] at hx
  rows e he x hx := by
    simp only [typeEnvAt, List.mem_map] at he
    obtain ⟨e', he', rfl⟩ := he
    exact .inr ⟨e', he', by rwa [EffR.reflectDataRefs_shiftTypes] at hx⟩

/-- 型の引数の代入の後の data の名前は、元の型の名前と、代入する型・行の名前に含まれる。辺を集める data の辿りは
宣言に書いた型と、呼出しと構成子に書いた型引数の両方から始まるので、具体化した型の data の名前を覆う。 -/
theorem Ty.reflectDataRefs_substAt (c : Nat) (ts : List Ty) (es : List Eff) (a : Ty) :
    ∀ x ∈ (a.substAt c ts es).reflectDataRefs,
      x ∈ a.reflectDataRefs ∨ (∃ t ∈ ts, x ∈ t.reflectDataRefs) ∨ ∃ e ∈ es, x ∈ EffR.reflectDataRefs e := by
  intro x hx
  exact Ty.reflectDataRefs_rawBind _ _ (typeEnvAt_dataRefsIn c ts es) a x (Ty.reflectDataRefs_norm _ x hx)

theorem Ty.reflectDataRefs_subst (ts : List Ty) (es : List Eff) (a : Ty) :
    ∀ x ∈ (a.subst ts es).reflectDataRefs,
      x ∈ a.reflectDataRefs ∨ (∃ t ∈ ts, x ∈ t.reflectDataRefs) ∨ ∃ e ∈ es, x ∈ EffR.reflectDataRefs e :=
  Ty.reflectDataRefs_substAt 0 ts es a

/-! ## 潜在効果の判定の健全性 -/

/-- 原子の全体 `U.atoms` が効果の支持を覆うとき、判定が真なら効果は空である。 -/
theorem EffR.reflectPure_sound {U : ReflectUniverse} {e : Eff} (hs : e.Support (· ∈ U.atoms))
    (hp : EffR.reflectPure U e = true) : e = .mk (fun _ => false) [] := by
  cases e with
  | mk as fs =>
    simp only [EffR.reflectPure, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
      List.isEmpty_iff] at hp
    obtain ⟨hall, rfl⟩ := hp
    have hsupp : ∀ x, as x = true → x ∈ U.atoms := hs.1
    congr 1
    funext x
    cases hx : as x with
    | false => rfl
    | true => have := hall x (hsupp x hx); rw [hx] at this; cases this

namespace Surface

/-- 構成子の欄の型を型引数で具体化した後の呼出しは、宣言の欄の型と型引数の呼出しに含まれる。`@reflect` の辺は
構成・更新する構成子の宣言の欄の型（`Program.conFieldTys`）と、構成子に書いた型引数の両方を辿るので、
具体化した欄の型の呼出しを覆う。 -/
theorem Program.reflectCalls_conFieldTys_subst (p : Program) (c : ConName) (ts : List Ty) (es : List Eff) :
    ∀ a ∈ p.conFieldTys c, ∀ f ∈ (a.subst ts es).reflectCalls,
      f ∈ Ty.reflectCallsList (p.conFieldTys c) ∨ f ∈ Ty.reflectCallsList ts ∨
        ∃ e ∈ es, f ∈ EffR.reflectCalls e := by
  intro a ha f hf
  rcases Ty.reflectCalls_subst ts es a f hf with h | ⟨t, ht, h⟩ | h
  · exact .inl (Ty.mem_reflectCallsList.mpr ⟨a, ha, h⟩)
  · exact .inr (.inl (Ty.mem_reflectCallsList.mpr ⟨t, ht, h⟩))
  · exact .inr (.inr h)

end Surface

end Benitoite.Release.Refinement
