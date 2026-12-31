import Benitoite.Release.Refinement.ProgramExtension

/-! # 旧宣言の移送: 宣言の照合

データと外部の宣言の参照、変性と部分型、宣言の照合、結果の形・外部の宣言・パターン・節の署名を移す。
-/

namespace Benitoite.Release.Refinement
noncomputable section
variable {P P' : Program}
namespace Program.Extends

theorem hasData (h : P.Extends P') {d : DataName} (hd : P.HasData d) : P'.HasData d := by
  rcases hd with ⟨c, cd, hc, he⟩ | hi
  · exact Or.inl ⟨c, cd, h.cons c cd hc, he⟩
  · obtain ⟨info, hi⟩ := Option.isSome_iff_exists.mp hi
    exact Or.inr (by simp [h.dataInfo d info hi])

theorem dataArity (h : P.Extends P') {d n} (hd : P.DataArity d n) : P'.DataArity d n := by
  obtain ⟨⟨c, cd, hc, he⟩, hall⟩ := hd
  refine ⟨⟨c, cd, h.cons c cd hc, he⟩, fun c' cd' hc' he' => hall c' cd' ?_ he'⟩
  exact h.consClosed c' cd' hc' (he' ▸ Or.inl ⟨c, cd, hc, he⟩)

theorem consData (h : P.Extends P') {c cd d} (hc : P'.cons c = some cd) (he : cd.data = d)
    (hd : P.HasData d) : P.cons c = some cd :=
  h.consClosed c cd hc (he ▸ hd)

theorem externalType (h : P.Extends P') (id : ExternalId) : P'.externalType id = P.externalType id := by
  simp only [Program.externalType, h.externals]

theorem externalFunction (h : P.Extends P') (f : ExternalFunctionId) :
    P'.externalFunction f = P.externalFunction f := by
  simp only [Program.externalFunction, h.externals]

end Program.Extends

theorem TyCon.arity_some_data {P : Program} {d n} (h : TyCon.arity P (.data d) = some n) : P.DataArity d n := by
  classical
  simp only [TyCon.arity] at h
  split at h
  · rename_i hex
    cases h
    exact Classical.choose_spec hex
  · cases h

theorem TyCon.arity_ofExtends (h : P.Extends P') {c : Benitoite.Release.TyCon} {n}
    (hc : TyCon.arity P c = some n) : TyCon.arity P' c = some n := by
  cases c with
  | data d => exact TyCon.arity_data (h.dataArity (TyCon.arity_some_data hc))
  | _ => exact hc

mutual
  theorem Ty.HasKind.ofExtends (h : P.Extends P') {K : KindCtx} {a : Ty} {k : TyKind}
      (hk : a.HasKind P K k) : a.HasKind P' K k := by
    cases k with
    | constructor n =>
      cases a <;> simp only [Ty.HasKind] at hk ⊢
      all_goals first | exact hk | exact TyCon.arity_ofExtends h hk
    | value =>
      cases a <;> simp only [Ty.HasKind] at hk ⊢
      all_goals first
        | trivial
        | exact hk
        | exact Ty.HasKind.ofExtends h hk
        | exact kindsList_ofExtends h hk
        | exact kindsTel_ofExtends h hk
        | skip
      case data d as => exact ⟨TyCon.arity_ofExtends h hk.1, kindsList_ofExtends h hk.2⟩
      case dict cl a =>
        obtain ⟨cd, hc, ha⟩ := hk
        exact ⟨cd, h.classes cl cd hc, Ty.HasKind.ofExtends h ha⟩
      case fn ns ps r e =>
        exact ⟨hk.1, kindsList_ofExtends h hk.2.1, Ty.HasKind.ofExtends h hk.2.2.1, kindsEff_ofExtends h hk.2.2.2⟩
      case cont b t e =>
        exact ⟨Ty.HasKind.ofExtends h hk.1, Ty.HasKind.ofExtends h hk.2.1, kindsEff_ofExtends h hk.2.2⟩
      case map a b => exact ⟨Ty.HasKind.ofExtends h hk.1, Ty.HasKind.ofExtends h hk.2⟩
      case tapp i as => exact ⟨hk.1, kindsList_ofExtends h hk.2⟩
      case refined a p => exact ⟨Ty.HasKind.ofExtends h hk.1, hk.2⟩
  theorem kindsTel_ofExtends (h : P.Extends P') {K : KindCtx} {t : Tel} (hk : kindsTel P K t) :
      kindsTel P' K t := by
    cases t with
    | done r e => exact ⟨Ty.HasKind.ofExtends h hk.1, kindsEff_ofExtends h hk.2⟩
    | param n a t => exact ⟨Ty.HasKind.ofExtends h hk.1, kindsTel_ofExtends h hk.2⟩
  theorem kindsList_ofExtends (h : P.Extends P') {K : KindCtx} {as : List Ty} (hk : kindsList P K as) :
      kindsList P' K as := by
    cases as with
    | nil => trivial
    | cons a as => exact ⟨Ty.HasKind.ofExtends h hk.1, kindsList_ofExtends h hk.2⟩
  theorem kindsEff_ofExtends (h : P.Extends P') {K : KindCtx} {e : Eff} (hk : kindsEff P K e) :
      kindsEff P' K e := by
    cases e with
    | mk atoms fs => exact kindsList_ofExtends h hk
end

theorem TypeArgsKinded.ofExtends (h : P.Extends P') {C ts ks} (hk : TypeArgsKinded P C ts ks) :
    TypeArgsKinded P' C ts ks :=
  ⟨hk.1, fun i a k ha hk' => ⟨(hk.2 i a k ha hk').1.ofExtends h, (hk.2 i a k ha hk').2⟩⟩

/-! ## 変性と部分型 -/

/-- P の変性の列は、P' の同じ data 型の変性の列と一致するか、不変の列である。 -/
theorem Program.Extends.variance (h : P.Extends P') (d : DataName) (n : Nat) :
    P'.varianceFor d n = P.varianceFor d n ∨ P.varianceFor d n = List.replicate n .invariant := by
  cases hd : P.dataInfo d with
  | none => exact Or.inr (by simp [Program.varianceFor, hd])
  | some info => exact Or.inl (by simp [Program.varianceFor, hd, h.dataInfo d info hd])

/-- 不変の列の比較（正規形の等号）は、同じ長さのどの変性の列の比較でもある。 -/
theorem TypeArgsLe.of_invariant {Q : Program} {Γ Φ} : ∀ {vs as bs},
    TypeArgsLe Q L A Γ Φ (List.replicate vs.length .invariant) as bs → TypeArgsLe Q L A Γ Φ vs as bs
  | [], _, _, hl => by cases hl; exact .nil
  | v :: vs, _, _, hl => by
    cases hl with
    | invariant_cons he hs =>
      have hs' := TypeArgsLe.of_invariant (vs := vs) hs
      cases v
      · exact .covariant_cons (.convert he) hs'
      · exact .contravariant_cons (.convert he.symm) hs'
      · exact .invariant_cons he hs'

mutual
  theorem Ty.LeQ.ofExtends (h : P.Extends P') {Γ Φ a b} (hl : Ty.LeQ P L A Γ Φ a b) : Ty.LeQ P' L A Γ Φ a b := by
    match hl with
    | .refl => exact .refl
    | .convert he => exact .convert he
    | .trans h₁ h₂ => exact .trans (h₁.ofExtends h) (h₂.ofExtends h)
    | .fn_effect hc => exact .fn_effect hc
    | .list hl => exact .list (hl.ofExtends h)
    | .lazy hl => exact .lazy (hl.ofExtends h)
    | .map_value hk hl => exact .map_value hk (hl.ofExtends h)
    | .forget => exact .forget
    | .introduce hcs hs he => exact .introduce (fun c hc => (hcs c hc).ofExtends h) hs he
    | .refine hl hcs hp hq he =>
      exact .refine (hl.ofExtends h) (fun c hc => (hcs c hc).ofExtends h) hp hq he
    | .dependentFn hc => exact .dependentFn (hc.ofExtends h)
    | .scoped hc => exact .scoped hc
    | .scoped_forget => exact .scoped_forget
    | .data (d := d) (as := as) ha =>
      have ha' := ha.ofExtends h
      rcases h.variance d as.length with he | he
      · exact .data (he ▸ ha')
      · rw [he] at ha'
        exact .data (TypeArgsLe.of_invariant (by simpa using ha'))
  theorem TelLe.ofExtends (h : P.Extends P') {Γ Φ t u} (hl : TelLe P L A Γ Φ t u) : TelLe P' L A Γ Φ t u := by
    match hl with
    | .done hr hc => exact .done (hr.ofExtends h) hc
    | .param ha hcs ht => exact .param (ha.ofExtends h) (fun c hc => (hcs c hc).ofExtends h) (ht.ofExtends h)
  theorem TelClosure.ofExtends (h : P.Extends P') {Γ Φ t u} (hl : TelClosure P L A Γ Φ t u) :
      TelClosure P' L A Γ Φ t u := by
    match hl with
    | .refl => exact .refl
    | .tail hc hl => exact .tail (hc.ofExtends h) (hl.ofExtends h)
  theorem TypeArgsLe.ofExtends (h : P.Extends P') {Γ Φ vs as bs} (hl : TypeArgsLe P L A Γ Φ vs as bs) :
      TypeArgsLe P' L A Γ Φ vs as bs := by
    match hl with
    | .nil => exact .nil
    | .covariant_cons ha hs => exact .covariant_cons (ha.ofExtends h) (hs.ofExtends h)
    | .contravariant_cons ha hs => exact .contravariant_cons (ha.ofExtends h) (hs.ofExtends h)
    | .invariant_cons ha hs => exact .invariant_cons ha (hs.ofExtends h)
end

theorem DataObservationLe.ofExtends (h : P.Extends P') {d as bs} (hl : DataObservationLe P d as bs) :
    DataObservationLe P' d as bs := by
  unfold DataObservationLe at hl ⊢
  have hl' := hl.ofExtends h
  rcases h.variance d as.length with he | he
  · exact he ▸ hl'
  · rw [he] at hl'
    exact TypeArgsLe.of_invariant (by simpa using hl')

/-! ## 宣言の照合 -/

mutual
  theorem Term.HasData.ofExtends (h : P.Extends P') {Γ t d ts} (hd : Term.HasData P Γ t d ts) :
      Term.HasData P' Γ t d ts := by
    match hd with
    | .var hi he => exact .var hi he
    | .value hc hd hn hl hs => exact .value (h.cons _ _ hc) hd hn hl (hs.ofExtends h)
    | .field hr hc hd hn ha hw hs hv => exact .field (hr.ofExtends h) (h.cons _ _ hc) hd hn ha hw hs hv
    | .widen hr hl => exact .widen (hr.ofExtends h) (hl.ofExtends h)
    | .app hr hf => exact .app hr hf
  theorem Term.SlotsFit.ofExtends (h : P.Extends P') {Γ ts xs as} (hs : Term.SlotsFit P Γ ts xs as) :
      Term.SlotsFit P' Γ ts xs as := by
    match hs with
    | .nil => exact .nil
    | .none hs => exact .none (hs.ofExtends h)
    | .some hw hf hs => exact .some hw (hf.ofExtends h) (hs.ofExtends h)
  theorem Term.SlotFits.ofExtends (h : P.Extends P') {Γ t a} (hs : Term.SlotFits P Γ t a) :
      Term.SlotFits P' Γ t a := by
    match hs with
    | .data hc hd => exact .data hc (hd.ofExtends h)
    | .sorted h1 h2 h3 => exact .sorted h1 h2 h3
    | .var h1 h2 => exact .var h1 h2
    | .rigid h1 h2 => exact .rigid h1 h2
end

theorem FieldRef.Declared.ofExtends (h : P.Extends P') {C Γ t ref} (hd : FieldRef.Declared P C Γ t ref) :
    FieldRef.Declared P' C Γ t ref := by
  obtain ⟨ts, cd, a, ht, hc, rest⟩ := hd
  exact ⟨ts, cd, a, ht.ofExtends h, h.cons _ _ hc, rest⟩

mutual
  theorem Term.Declared.ofExtends (h : P.Extends P') {C Γ} {t : Term} (hd : Term.Declared P C Γ t) :
      Term.Declared P' C Γ t := by
    cases t with
    | var i => exact hd
    | field ref t => exact ⟨Term.Declared.ofExtends h hd.1, hd.2.ofExtends h⟩
    | measure _ t | neg t | scale _ t => exact Term.Declared.ofExtends h (t := t) hd
    | add a b => exact ⟨Term.Declared.ofExtends h hd.1, Term.Declared.ofExtends h hd.2⟩
    | listValue xs | setValue xs | app _ _ xs => exact declaredSlots_ofExtends h hd
    | mapValue ks vs => exact ⟨declaredSlots_ofExtends h hd.1, declaredSlots_ofExtends h hd.2⟩
    | dataValue c xs =>
      obtain ⟨hs, cd, hc, hl⟩ := hd
      exact ⟨declaredSlots_ofExtends h hs, cd, h.cons _ _ hc, hl⟩
    | _ => trivial
  theorem declaredSlot_ofExtends (h : P.Extends P') {C Γ} {x : Option Term} (hd : declaredSlot P C Γ x) :
      declaredSlot P' C Γ x := by
    cases x with
    | none => trivial
    | some t => exact Term.Declared.ofExtends h (t := t) hd
  theorem declaredSlots_ofExtends (h : P.Extends P') {C Γ} {xs : List (Option Term)}
      (hd : declaredSlots P C Γ xs) : declaredSlots P' C Γ xs := by
    cases xs with
    | nil => trivial
    | cons x xs => exact ⟨declaredSlot_ofExtends h hd.1, declaredSlots_ofExtends h hd.2⟩
end

theorem Pred.Declared.ofExtends (h : P.Extends P') {C Γ self} {p : Pred} (hd : Pred.Declared P C Γ self p) :
    Pred.Declared P' C Γ self p := by
  cases p with
  | truth | falsity => trivial
  | eq a b | le a b | lt a b | compare _ _ a b | obsEq _ a b =>
    exact ⟨hd.1.ofExtends h, hd.2.ofExtends h⟩
  | floatClass _ _ a | decimalRepresented a | charactersIn a _ _ | member _ a _ => exact Term.Declared.ofExtends h hd
  | constructorIs a c =>
    obtain ⟨ht, d, ts, cd, hdat, hc, hn⟩ := hd
    exact ⟨ht.ofExtends h, d, ts, cd, hdat.ofExtends h, h.cons _ _ hc, hn⟩
  | and p q | or p q => exact ⟨Pred.Declared.ofExtends h (p := p) hd.1, Pred.Declared.ofExtends h (p := q) hd.2⟩
  | not p => exact Pred.Declared.ofExtends h (p := p) hd

mutual
  theorem Ty.Declared.ofExtends (h : P.Extends P') {C Γ} {a : Ty} (hd : Ty.Declared P C Γ a) :
      Ty.Declared P' C Γ a := by
    match a with
    | .base _ | .bytes | .opaque _ _ | .scoped _ _ _ | .pathBases | .scopePattern _ | .tvar _ => trivial
    | .data d as =>
      obtain ⟨⟨n, hn, hl⟩, has⟩ := hd
      exact ⟨⟨n, h.dataArity hn, hl⟩, declaredTys_ofExtends h has⟩
    | .external id as =>
      obtain ⟨⟨td, ht, hi, hl⟩, has⟩ := hd
      exact ⟨⟨td, (h.externalType id).trans ht, hi, hl⟩, declaredTys_ofExtends h has⟩
    | .tapp i as => exact ⟨hd.1, declaredTys_ofExtends h hd.2⟩
    | .ctor (.data d) =>
      obtain ⟨n, hn⟩ := hd
      exact ⟨n, h.dataArity hn⟩
    | .ctor .list | .ctor .set | .ctor .map | .ctor .reference | .ctor .lazy => trivial
    | .list a | .reference a | .lazy a | .set a | .dict _ a => exact Ty.Declared.ofExtends h (a := a) hd
    | .fn ns ps r e =>
      exact ⟨declaredTys_ofExtends h hd.1, Ty.Declared.ofExtends h hd.2.1, declaredEff_ofExtends h hd.2.2⟩
    | .dependentFn t => exact Tel.Declared.ofExtends h (t := t) hd
    | .cont b t e =>
      exact ⟨Ty.Declared.ofExtends h hd.1, Ty.Declared.ofExtends h hd.2.1, declaredEff_ofExtends h hd.2.2⟩
    | .map a b => exact ⟨Ty.Declared.ofExtends h hd.1, Ty.Declared.ofExtends h hd.2⟩
    | .refined a p => exact ⟨Ty.Declared.ofExtends h hd.1, hd.2.ofExtends h⟩
  theorem Tel.Declared.ofExtends (h : P.Extends P') {C Γ} {t : Tel} (hd : Tel.Declared P C Γ t) :
      Tel.Declared P' C Γ t := by
    cases t with
    | done r e => exact ⟨Ty.Declared.ofExtends h hd.1, declaredEff_ofExtends h hd.2⟩
    | param n a t => exact ⟨Ty.Declared.ofExtends h hd.1, Tel.Declared.ofExtends h hd.2⟩
  theorem declaredTys_ofExtends (h : P.Extends P') {C Γ} {as : List Ty} (hd : declaredTys P C Γ as) :
      declaredTys P' C Γ as := by
    cases as with
    | nil => trivial
    | cons a as => exact ⟨Ty.Declared.ofExtends h hd.1, declaredTys_ofExtends h hd.2⟩
  theorem declaredEff_ofExtends (h : P.Extends P') {C Γ} {e : Eff} (hd : declaredEff P C Γ e) :
      declaredEff P' C Γ e := by
    cases e with
    | mk atoms fs => exact declaredTys_ofExtends h hd
end

theorem Ty.Annotation.ofExtends (h : P.Extends P') {C Γ a} (ha : Ty.Annotation P C Γ a) :
    Ty.Annotation P' C Γ a :=
  ⟨ha.wf, ha.sorted, ha.declared.ofExtends h⟩

theorem Ty.AnnotationR.ofExtends (h : P.Extends P') {ks C Γ a} (ha : Ty.AnnotationR P ks C Γ a) :
    Ty.AnnotationR P' ks C Γ a :=
  ⟨ha.wf,ha.sorted,ha.declared.ofExtends h⟩

theorem TypeAnnotations.ofExtends (h : P.Extends P') {C Γ ts} (ha : TypeAnnotations P C Γ ts) :
    TypeAnnotations P' C Γ ts := fun t ht => (ha t ht).ofExtends h

theorem RowAnnotations.ofExtends (h : P.Extends P') {C Γ es} (ha : RowAnnotations P C Γ es) :
    RowAnnotations P' C Γ es := fun e he => (ha e he).ofExtends h

theorem SignatureInstance.ofExtends (h : P.Extends P') {C Γ t ks ts es}
    (hs : SignatureInstance P C Γ t ks ts es) : SignatureInstance P' C Γ t ks ts es :=
  ⟨hs.source, hs.types.ofExtends h, hs.kinds.ofExtends h, hs.rows.ofExtends h,
    fun e he => kindsEff_ofExtends h (hs.rowKinds e he), hs.result.ofExtends h,
    hs.typeRanges, hs.rowRanges⟩

theorem FactsWF.ofExtends (h : P.Extends P') {C Γ Φ} (hf : FactsWF P C Γ Φ) : FactsWF P' C Γ Φ :=
  fun p hp => ⟨(hf p hp).wf, (hf p hp).sorted, (hf p hp).declared.ofExtends h⟩

theorem Ty.CaptureDeclared.ofExtends (h : P.Extends P') {C Γ} {a : Ty} (hd : a.CaptureDeclared P C Γ) :
    a.CaptureDeclared P' C Γ := by
  cases a <;> simp only [Ty.CaptureDeclared] at hd ⊢
  all_goals first
    | exact Ty.Declared.ofExtends h hd
    | exact ⟨hd.1.ofExtends h, hd.2.ofExtends h⟩

/-! ## At の結果の形・外部の宣言・パターン・節の署名 -/

theorem Program.HasScopePublic.ofExtends (h : P.Extends P') (hs : P.HasScopePublic) : P'.HasScopePublic :=
  ⟨fun d hd => h.dataArity (hs.arity d hd), fun c d as hc => h.cons _ _ (hs.cons c d as hc),
    h.dataArity hs.optionArity, h.cons _ _ hs.optionSome, h.cons _ _ hs.optionNone⟩

theorem ResultShape.StandardError.ofExtends (h : P.Extends P') {shape : ResultShape}
    (hs : shape.StandardError P) : shape.StandardError P' := by
  obtain ⟨he, ha, ⟨cd, hc, rest⟩, hp⟩ := hs
  exact ⟨he, h.dataArity ha, ⟨cd, h.cons _ _ hc, rest⟩, hp.ofExtends h⟩

theorem ResultShape.Declared.ofExtends (h : P.Extends P') {shape : ResultShape}
    (hs : shape.Declared P) : shape.Declared P' := by
  obtain ⟨standard, arity, distinct, ⟨cd, hc, ok⟩, ⟨cd', hc', err⟩⟩ := hs
  exact ⟨standard.ofExtends h, h.dataArity arity, distinct, ⟨cd, h.cons _ _ hc, ok⟩,
    ⟨cd', h.cons _ _ hc', err⟩⟩

theorem ExternalValueType.ofExtends (h : P.Extends P') {component unit a}
    (hv : ExternalValueType P component unit a) : ExternalValueType P' component unit a := by
  match hv with
  | .scalar hs => exact .scalar hs
  | .unit => exact .unit
  | .bytes => exact .bytes
  | .handle ht hc hi ha hts => exact .handle ((h.externalType _).trans ht) hc hi ha hts
  | .list hv => exact .list (hv.ofExtends h)
  | .map hk hv => exact .map hk (hv.ofExtends h)
  | .flags (d := d) cs hn h1 h32 hm ha hargs =>
    have hd : P.HasData d := Or.inl ha.1
    refine .flags cs hn h1 h32 (fun c => ?_) (h.dataArity ha)
      (fun c cd hc he => hargs c cd (h.consData hc he hd) he)
    rw [hm c]
    exact ⟨fun ⟨cd, hc, he⟩ => ⟨cd, h.cons _ _ hc, he⟩, fun ⟨cd, hc, he⟩ => ⟨cd, h.consData hc he hd, he⟩⟩
  | .data (d := d) cs hn hne hm ha hargs =>
    have hd : P.HasData d := Or.inl ha.1
    refine .data cs hn hne (fun c => ?_) (h.dataArity ha)
      (fun c cd hc he a hm' => (hargs c cd (h.consData hc he hd) he a hm').ofExtends h)
    rw [hm c]
    exact ⟨fun ⟨cd, hc, he⟩ => ⟨cd, h.cons _ _ hc, he⟩, fun ⟨cd, hc, he⟩ => ⟨cd, h.consData hc he hd, he⟩⟩
  | .refined hv => exact .refined (hv.ofExtends h)

theorem ExternalTelWF.ofExtends (h : P.Extends P') {component effect t}
    (hw : ExternalTelWF P component effect t) : ExternalTelWF P' component effect t := by
  match hw with
  | .done hv he => exact .done (hv.ofExtends h) he
  | .param hv hr => exact .param (hv.ofExtends h) (hr.ofExtends h)

theorem ExternalOccurrence.ofExtends (h : P.Extends P') {a path id}
    (ho : ExternalOccurrence P a path id) : ExternalOccurrence P' a path id := by
  match ho with
  | .root => exact .root
  | .element ho => exact .element (ho.ofExtends h)
  | .key ho => exact .key (ho.ofExtends h)
  | .value ho => exact .value (ho.ofExtends h)
  | .field hc hd hn ha ho => exact .field (h.cons _ _ hc) hd hn ha (ho.ofExtends h)
  | .refined ho => exact .refined (ho.ofExtends h)

/-- 外部の写像の鍵の型は外部型を含まない。 -/
theorem ExternalMapKey.no_occurrence {Q : Program} : ∀ {k : Ty} {path id}, ExternalMapKey k →
    ¬ ExternalOccurrence Q k path id
  | .base _, _, _, _, ho => by cases ho
  | .refined k _, _, _, hk, ho => by
    cases ho with
    | refined ho => exact ExternalMapKey.no_occurrence (k := k) hk ho

/-- 外部の受渡し型の外部型の出現は、P' の出現が P の出現でもある（data 型の全構成子を受渡し型が読む）。 -/
theorem ExternalOccurrence.ofExtends_rev (h : P.Extends P') {component unit a path id}
    (hv : ExternalValueType P component unit a) (ho : ExternalOccurrence P' a path id) :
    ExternalOccurrence P a path id := by
  match hv, ho with
  | .handle _ _ _ _ _, .root => exact .root
  | .list hv, .element ho => exact .element (ho.ofExtends_rev h hv)
  | .map hk _, .key ho => exact absurd ho (ExternalMapKey.no_occurrence hk)
  | .map _ hv, .value ho => exact .value (ho.ofExtends_rev h hv)
  | .data (d := d) _ _ _ _ ha hargs, .field (cd := cd) hc hdata hn hi ho =>
    have hP : P.cons _ = some cd := h.consData hc hdata (Or.inl ha.1)
    exact .field hP hdata hn hi (ho.ofExtends_rev h (hargs _ cd hP hdata _ (List.mem_of_getElem? hi)))
  | .refined hv, .refined ho => exact .refined (ho.ofExtends_rev h hv)

theorem ExternalUseAt.ofExtends (h : P.Extends P') {n t use} (hu : ExternalUseAt P n t use) :
    ExternalUseAt P' n t use := by
  match hu with
  | .argument ho => exact .argument (ho.ofExtends h)
  | .next hu => exact .next (hu.ofExtends h)
  | .result ho => exact .result (ho.ofExtends h)

theorem ExternalUseAt.ofExtends_rev (h : P.Extends P') {component effect n t use}
    (hw : ExternalTelWF P component effect t) (hu : ExternalUseAt P' n t use) : ExternalUseAt P n t use := by
  match hw, hu with
  | .param hv _, .argument ho => exact .argument (ho.ofExtends_rev h hv)
  | .param _ hr, .next hu => exact .next (hu.ofExtends_rev h hr)
  | .done hv _, .result ho => exact .result (ho.ofExtends_rev h hv)

theorem ExternalSignature.WF.ofExtends (h : P.Extends P') {d : ExternalSignature} (hw : d.WF P) : d.WF P' :=
  ⟨hw.monomorphic, hw.kinds, hw.annotation.ofExtends h, hw.kinded.ofExtends h,
    fun use => (hw.uses_exact use).trans ⟨(·.ofExtends h), (·.ofExtends_rev h hw.shape)⟩,
    hw.uses_unique, hw.shape.ofExtends h, hw.sourceTelRows⟩

theorem ExternalCallAdmissible.ofExtends (h : P.Extends P') {B C d ts}
    (ha : ExternalCallAdmissible P B C d ts) : ExternalCallAdmissible P' B C d ts :=
  ⟨ha.count, ha.kinds.ofExtends h, ha.constraints, ha.types.ofExtends h, ha.signatureRanges⟩

theorem Program.ExternalWF.ofExtends (h : P.Extends P') (hw : P.ExternalWF) : P'.ExternalWF := by
  refine ⟨h.externals ▸ hw.unique, fun key decl hm => ?_⟩
  have := hw.keys key decl (h.externals ▸ hm)
  match key, decl, this with
  | .type _, .type _, hk => exact hk
  | .function _, .function _ _, hk => exact ⟨hk.1, hk.2.ofExtends h⟩

mutual
  theorem PatTy.ofExtends (h : P.Extends P') {p a δ} (hp : PatTy P p a δ) : PatTy P' p a δ := by
    match hp with
    | .P_Wild => exact .P_Wild
    | .P_Var => exact .P_Var
    | .P_Const hc => exact .P_Const hc
    | .P_RangeInt => exact .P_RangeInt
    | .P_RangeChar => exact .P_RangeChar
    | .P_List hb ha hr => exact .P_List (hb.ofExtends h) (ha.ofExtends h) hr
    | .P_Convert he hp => exact .P_Convert he (hp.ofExtends h)
    | .P_Refined hp => exact .P_Refined (hp.ofExtends h)
    | .P_Con hc hn hw hps => exact .P_Con (h.cons _ _ hc) hn hw (hps.ofExtends h)
  theorem PatTys.ofExtends (h : P.Extends P') {ps as δ} (hp : PatTys P ps as δ) : PatTys P' ps as δ := by
    match hp with
    | .nil => exact .nil
    | .cons hp hps => exact .cons (hp.ofExtends h) (hps.ofExtends h)
end

theorem AltsTy.ofExtends (h : P.Extends P') {alts a δ} (ha : AltsTy P alts a δ) : AltsTy P' alts a δ := by
  obtain ⟨hne, hl, hh, hall⟩ := ha
  exact ⟨hne, hl, hh, fun alt hm => let ⟨γ, hp, rest⟩ := hall alt hm; ⟨γ, hp.ofExtends h, rest⟩⟩

theorem opSigAt.ofExtends (h : P.Extends P') {B S o sg} (hs : opSigAt P B S o = some sg) :
    opSigAt P' B S o = some sg := by
  cases o with
  | fail => cases hs
  | prim b => exact hs
  | user o =>
    simp only [opSigAt] at hs ⊢
    obtain ⟨od, ho, rfl⟩ := Option.map_eq_some_iff.mp hs
    simp [h.ops o od ho]

theorem ClauseSig.ofExtends (h : P.Extends P') {B e o sg} (hc : ClauseSig P B e o sg) : ClauseSig P' B e o sg := by
  obtain ⟨S, hix, hs, hr, hu⟩ := hc
  refine ⟨S, hix, opSigAt.ofExtends h hs, hr, ?_⟩
  intro name od ho hd
  subst o
  obtain ⟨source, hl, _⟩ := Option.map_eq_some_iff.mp hs
  have he := Option.some.inj ((h.ops name source hl).symm.trans hd)
  subst od
  exact hu name source rfl hl

/-- 追加された効果のラベルが組込みの表に無ければ、ハンドラが処理済みとする効果は P' で小さくならない。 -/
theorem handled_ofExtends (h : P.Extends P') {B} (hf : Program.FreshEffects P P' B) (cs : List Clause) :
    Eff.Sub (handled P B cs) (handled P' B cs) := by
  refine ⟨fun a ha => ?_, fun t ht => by simp [Eff.memFail, handled, Eff.fails] at ht⟩
  cases a with
  | rho i => simp [handled, Eff.mem, Eff.test, Eff.atoms] at ha
  | name l ix =>
    have same : effOps P' B l = effOps P B l ∨ effOps P B l = none := by
      cases hp : P.effects l with
      | some os => exact Or.inl (by simp [effOps, hp, h.effects l os hp])
      | none =>
        cases hb : B.effects l with
        | none => exact Or.inr (by simp [effOps, hp, hb])
        | some bs =>
          left
          cases hp' : P'.effects l with
          | none => simp [effOps, hp, hp', hb]
          | some os => simp [hf l os hp hp'] at hb
    have hi : issuesSelected P' B l = issuesSelected P B l := by
      cases hp : P.effects l with
      | some os => simp [issuesSelected,hp,h.effects l os hp]
      | none =>
        cases hp' : P'.effects l with
        | none => simp [issuesSelected,hp,hp']
        | some os => simp [issuesSelected,hp,hp',Builtins.issuesIn,hf l os hp hp']
    rcases same with he | he
    · simpa [handled, Eff.mem, Eff.test, Eff.atoms, he,hi] using ha
    · simp [handled, Eff.mem, Eff.test, Eff.atoms, he] at ha

end
end Benitoite.Release.Refinement
