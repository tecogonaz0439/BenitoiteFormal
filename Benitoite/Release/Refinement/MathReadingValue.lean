import Benitoite.Release.Refinement.MathReadingSound
import Benitoite.Release.Refinement.ValueMeaning
import Benitoite.Release.Refinement.AtContracts

/-!
# 記号の意味を引数に持つ値の意味と、数学の意味への写し

`ValueMeaningWith ι` は、値の意味 `ValueMeaning` の篩と担い手の事実を記号の意味 `ι` で読む版である。範囲の値の形の
意味は、`ValueMeaning` と違って対象の整形式を持つ。`ι` に適用が値を持たない意味（`SymbolModel.empty`）を置くと、値が
保持する範囲の対象が整形式（`Val.TargetsWF`）のとき `ValueMeaning` と同じ命題になる（`ValueMeaning.toWith`・
`ValueMeaningWith.toEmpty`）。`ValueMeaning` の定義と、それを使う定理の言明は変えていない。

後半は、値の意味から数学の意味（`MathMeaning`）への写しを、スカラー・リスト・data の一段の場合で示し、終わりに深さに
よらない写し（`ValueMeaningWith.toMath`。四つの帰納型の相互の構造の再帰）を示す。`At` の誤りの
詳細の値の観測は、標準の誤りの型の宣言（`ResultShape.StandardError`）の構成子の表で、`Scope.ScopeError` の数学の意味を
満たす。型付けた値が保持する全ての範囲の対象は整形式である（`HasTypeVQ.targets_wf`。型付けの導出の相互の
帰納法）ので、写しの前提 `Val.TargetsWF` は型付けから得られる。それ以外は型付けの規則と主な定理にはつないでいない。
-/
namespace Benitoite.Release.Refinement

/-! ## 記号の意味を引数に持つ値の意味 -/

mutual
  /-- 値の意味の、篩と担い手の事実を記号の意味 `ι` で読む版。 -/
  inductive ValueMeaningWith (ι : SymbolModel) (P : Program) (η : ObservationEnvModel) : Ty → Val → Prop where
    | mk {a v} : ValueShapeMeaningWith ι P η a.norm.core v →
        (∀ p ∈ a.norm.refinementPredicates, p.interpret ι (selfModel η v) = true) →
        (∀ p ∈ a.carrierFacts, p.interpret ι (selfModel η v) = true) → ValueMeaningWith ι P η a v
  inductive ValueShapeMeaningWith (ι : SymbolModel) (P : Program) (η : ObservationEnvModel) : Ty → Val → Prop where
    | const {c} : ValueShapeMeaningWith ι P η c.type (.const c)
    | con {c ts tys args cd} : P.cons c = some cd → cd.ntys = ts.length →
        (∀ a ∈ cd.args, a.WF 0 cd.ntys 0) →
        ValueMeaningsWith ι P η (cd.args.map (Ty.subst ts [])) args →
        ValueShapeMeaningWith ι P η (.data cd.data ts) (.con c tys args)
    | atError {detail} : ResultShape.StandardError P
        ⟨"Result", "Ok", "Error", atErrorType⟩ →
        ValueShapeMeaningWith ι P η atErrorType (.atError detail)
    | list {a elems} : ValueMeaningEachWith ι P η a elems → ValueShapeMeaningWith ι P η (.list a) (.list elems)
    | fn {ns ps r e v} : ValueShapeMeaningWith ι P η (.fn ns ps r e) v
    | dependentFn {t v} : ValueShapeMeaningWith ι P η (.dependentFn t) v
    | tvar {i v} : ValueShapeMeaningWith ι P η (.tvar i) v
    | reference {a v} : ValueShapeMeaningWith ι P η (.reference a) v
    | lazy {a v} : ValueShapeMeaningWith ι P η (.lazy a) v
    | cont {b t e v} : ValueShapeMeaningWith ι P η (.cont b t e) v
    | map {a b ks vs} : ValueShapeMeaningWith ι P η (.map a b) (.mapV ks vs)
    | set {a vs} : ValueShapeMeaningWith ι P η (.set a) (.setV vs)
    | bytes {bs} : ValueShapeMeaningWith ι P η .bytes (.bytesV bs)
    | dict {cl a v} : ValueShapeMeaningWith ι P η (.dict cl a) v
    | tapp {i as v} : ValueShapeMeaningWith ι P η (.tapp i as) v
    | ctor {c v} : ValueShapeMeaningWith ι P η (.ctor c) v
    | external {id ts v} : ValueShapeMeaningWith ι P η (.external id ts) v
    | «scoped» {o k ix v} : ScopedValue ix v →
        (∃ ob, selfObservation v = some ob ∧ ob.sort = .target k) → (∀ t, v.target? = some t → t.WF) →
        ValueShapeMeaningWith ι P η (.scoped o k ix) v
    | pathBases {v} : ValueShapeMeaningWith ι P η .pathBases v
    | scopePattern {k v} : ValueShapeMeaningWith ι P η (.scopePattern k) v
    | checked {o r t} : ValueShapeMeaningWith ι P η (.opaque o (.fixed r)) (.checked t)
    | checkedRequest {o r t req} : ValueShapeMeaningWith ι P η (.opaque o (.fixed r)) (.checkedRequest t req)
    | checkedAtOpaque {o ix r snapshot target req} :
        ValueShapeMeaningWith ι P η (.opaque o ix) (.checkedAt r snapshot target req)
  inductive ValueMeaningsWith (ι : SymbolModel) (P : Program) (η : ObservationEnvModel) : List Ty → List Val → Prop where
    | nil : ValueMeaningsWith ι P η [] []
    | cons {a as v vs} : ValueMeaningWith ι P η a v → ValueMeaningsWith ι P η as vs →
        ValueMeaningsWith ι P η (a :: as) (v :: vs)
  inductive ValueMeaningEachWith (ι : SymbolModel) (P : Program) (η : ObservationEnvModel) : Ty → List Val → Prop where
    | nil {a} : ValueMeaningEachWith ι P η a []
    | cons {a v vs} : ValueMeaningWith ι P η a v → ValueMeaningEachWith ι P η a vs →
        ValueMeaningEachWith ι P η a (v :: vs)
end

/-! ## 値が保持する範囲の対象の整形式 -/

mutual
  /-- 値が保持する範囲の対象は、入れ子のリスト・構成子・写像・集合の要素を含めて整形式である。 -/
  def Val.TargetsWF : Val → Prop
    | .checked t => t.WF
    | .checkedRequest t _ => t.WF
    | .checkedAt _ _ t _ => t.WF
    | .con _ _ args => Val.TargetsWFList args
    | .list elems => Val.TargetsWFList elems
    | .mapV ks vs => Val.TargetsWFList ks ∧ Val.TargetsWFList vs
    | .setV vs => Val.TargetsWFList vs
    | _ => True
  /-- 値の列の全ての値が保持する範囲の対象は整形式である。 -/
  def Val.TargetsWFList : List Val → Prop
    | [] => True
    | v :: vs => Val.TargetsWF v ∧ Val.TargetsWFList vs
end

theorem Val.TargetsWFList.head {v : Val} {vs : List Val} (h : Val.TargetsWFList (v :: vs)) : v.TargetsWF := by
  simp only [Val.TargetsWFList] at h; exact h.1

theorem Val.TargetsWFList.tail {v : Val} {vs : List Val} (h : Val.TargetsWFList (v :: vs)) :
    Val.TargetsWFList vs := by
  simp only [Val.TargetsWFList] at h; exact h.2

theorem Val.TargetsWF.con_args {c : ConName} {tys : List Ty} {args : List Val}
    (h : (Val.con c tys args).TargetsWF) : Val.TargetsWFList args := by
  simpa only [Val.TargetsWF] using h

theorem Val.TargetsWF.list_elems {elems : List Val} (h : (Val.list elems).TargetsWF) :
    Val.TargetsWFList elems := by
  simpa only [Val.TargetsWF] using h

/-- 値の最上位の対象は、値の対象の整形式から整形式である。 -/
theorem Val.TargetsWF.target {v : Val} {t : Scope.Domain.Target} (h : v.TargetsWF) (ht : v.target? = some t) :
    t.WF := by
  cases v <;> simp only [Val.target?, Option.some.injEq, reduceCtorEq] at ht <;> subst ht <;>
    simpa only [Val.TargetsWF] using h

mutual
  /-- 値の意味は、値が保持する範囲の対象が整形式なら、適用が値を持たない記号の意味で読む版の値の意味である。 -/
  theorem ValueMeaning.toWith {P : Program} {η : ObservationEnvModel} {a : Ty} {v : Val}
      (h : ValueMeaning P η a v) (hw : v.TargetsWF) : ValueMeaningWith SymbolModel.empty P η a v :=
    match h with
    | .mk hs hp hc => .mk (ValueShapeMeaning.toWith hs hw) hp hc
  theorem ValueShapeMeaning.toWith {P : Program} {η : ObservationEnvModel} {a : Ty} {v : Val}
      (h : ValueShapeMeaning P η a v) (hw : v.TargetsWF) : ValueShapeMeaningWith SymbolModel.empty P η a v :=
    match h, hw with
    | .const, _ => .const
    | .con hc hn hf hs, hw => .con hc hn hf (ValueMeanings.toWith hs hw.con_args)
    | .atError hs, _ => .atError hs
    | .list hs, hw => .list (ValueMeaningEach.toWith hs hw.list_elems)
    | .fn, _ => .fn
    | .dependentFn, _ => .dependentFn
    | .tvar, _ => .tvar
    | .reference, _ => .reference
    | .lazy, _ => .lazy
    | .cont, _ => .cont
    | .map, _ => .map
    | .set, _ => .set
    | .bytes, _ => .bytes
    | .dict, _ => .dict
    | .tapp, _ => .tapp
    | .ctor, _ => .ctor
    | .external, _ => .external
    | .pathBases, _ => .pathBases
    | .scopePattern, _ => .scopePattern
    | .checked, _ => .checked
    | .checkedRequest, _ => .checkedRequest
    | .checkedAtOpaque, _ => .checkedAtOpaque
    | .scoped hs hk, hw => .scoped hs hk (fun _ ht => hw.target ht)
  theorem ValueMeanings.toWith {P : Program} {η : ObservationEnvModel} {as : List Ty} {vs : List Val}
      (h : ValueMeanings P η as vs) (hw : Val.TargetsWFList vs) :
      ValueMeaningsWith SymbolModel.empty P η as vs :=
    match h, hw with
    | .nil, _ => .nil
    | .cons h hs, hw => .cons (ValueMeaning.toWith h hw.head) (ValueMeanings.toWith hs hw.tail)
  theorem ValueMeaningEach.toWith {P : Program} {η : ObservationEnvModel} {a : Ty} {vs : List Val}
      (h : ValueMeaningEach P η a vs) (hw : Val.TargetsWFList vs) :
      ValueMeaningEachWith SymbolModel.empty P η a vs :=
    match h, hw with
    | .nil, _ => .nil
    | .cons h hs, hw => .cons (ValueMeaning.toWith h hw.head) (ValueMeaningEach.toWith hs hw.tail)
  /-- 適用が値を持たない記号の意味で読む版の値の意味は、値の意味である。 -/
  theorem ValueMeaningWith.toEmpty {P : Program} {η : ObservationEnvModel} {a : Ty} {v : Val}
      (h : ValueMeaningWith SymbolModel.empty P η a v) : ValueMeaning P η a v :=
    match h with
    | .mk hs hp hc => .mk (ValueShapeMeaningWith.toEmpty hs) hp hc
  theorem ValueShapeMeaningWith.toEmpty {P : Program} {η : ObservationEnvModel} {a : Ty} {v : Val}
      (h : ValueShapeMeaningWith SymbolModel.empty P η a v) : ValueShapeMeaning P η a v :=
    match h with
    | .const => .const
    | .con hc hn hw hs => .con hc hn hw (ValueMeaningsWith.toEmpty hs)
    | .atError hs => .atError hs
    | .list hs => .list (ValueMeaningEachWith.toEmpty hs)
    | .fn => .fn
    | .dependentFn => .dependentFn
    | .tvar => .tvar
    | .reference => .reference
    | .lazy => .lazy
    | .cont => .cont
    | .map => .map
    | .set => .set
    | .bytes => .bytes
    | .dict => .dict
    | .tapp => .tapp
    | .ctor => .ctor
    | .external => .external
    | .pathBases => .pathBases
    | .scopePattern => .scopePattern
    | .checked => .checked
    | .checkedRequest => .checkedRequest
    | .checkedAtOpaque => .checkedAtOpaque
    | .scoped hs hk _ => .scoped hs hk
  theorem ValueMeaningsWith.toEmpty {P : Program} {η : ObservationEnvModel} {as : List Ty} {vs : List Val}
      (h : ValueMeaningsWith SymbolModel.empty P η as vs) : ValueMeanings P η as vs :=
    match h with
    | .nil => .nil
    | .cons h hs => .cons (ValueMeaningWith.toEmpty h) (ValueMeaningsWith.toEmpty hs)
  theorem ValueMeaningEachWith.toEmpty {P : Program} {η : ObservationEnvModel} {a : Ty} {vs : List Val}
      (h : ValueMeaningEachWith SymbolModel.empty P η a vs) : ValueMeaningEach P η a vs :=
    match h with
    | .nil => .nil
    | .cons h hs => .cons (ValueMeaningWith.toEmpty h) (ValueMeaningEachWith.toEmpty hs)
end

/-- 値が保持する範囲の対象が整形式なら、値の意味と、適用が値を持たない記号の意味で読む版の値の意味は、同じ命題で
ある。 -/
theorem ValueMeaningWith.empty_iff {P : Program} {η : ObservationEnvModel} {a : Ty} {v : Val} (hw : v.TargetsWF) :
    ValueMeaningWith SymbolModel.empty P η a v ↔ ValueMeaning P η a v :=
  ⟨ValueMeaningWith.toEmpty, fun h => ValueMeaning.toWith h hw⟩

/-! ## 数学の意味への写し -/

/-- 値の自己の環境は、値の観測を自己に置いた環境である。 -/
theorem selfModel_eq_withSelf (η : ObservationEnvModel) (v : Val) :
    selfModel η v = η.withSelf (selfObservation v) := by
  funext i
  cases i <;> rfl

/-- 値の列の項の観測は、値ごとの観測の列である。 -/
theorem observeSlots_toTermSlots (vs : List Val) :
    observeSlots (fun _ => Option.none) (Val.toTermSlots vs) = vs.map selfObservation := by
  rw [Val.toTermSlots_eq_map]
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [List.map_cons, List.map_cons, ← ih]
    show observeSlots _ (v.toTerm? :: _) = (v.toTerm?).bind _ :: _
    cases v.toTerm? <;> rfl

/-- 要素の値の意味の写しから、要素ごとの意味の写しを作る。 -/
theorem ValueMeaningEachWith.math {ι P η a}
    (f : ∀ w, ValueMeaningWith ι P η a w → MathMeaning P.cons ι η a (selfObservation w)) :
    ∀ vs, ValueMeaningEachWith ι P η a vs → MathMeaningEach P.cons ι η a (vs.map selfObservation)
  | [], _ => .nil
  | v :: vs, h => by
    cases h with
    | cons hv hs => exact .cons (f v hv) (ValueMeaningEachWith.math f vs hs)

/-- 欄の値の意味の写しから、欄の列の意味の写しを作る。 -/
theorem ValueMeaningsWith.math {ι P η}
    (f : ∀ b w, ValueMeaningWith ι P η b w → MathMeaning P.cons ι η b (selfObservation w)) :
    ∀ as vs, ValueMeaningsWith ι P η as vs → MathMeanings P.cons ι η as (vs.map selfObservation)
  | [], [], _ => .nil
  | a :: as, v :: vs, h => by
    cases h with
    | cons hv hs => exact .cons (f a v hv) (ValueMeaningsWith.math f as vs hs)
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

private theorem Ty.sort?_norm_core_value (a : Ty) : a.norm.core.sort? = a.sort? := by
  rw [Ty.sort?_core]
  cases a <;> simp only [Ty.norm, Ty.sort?]
  case refined a p =>
    rw [←Ty.sort?_core, Ty.core_refineNorm, Ty.sort?_core]
    exact (Ty.sort?_core _).symm.trans (Ty.sort?_norm_core_value a)
  case dependentFn t => unfold Ty.foldFn; split <;> rfl

/-- 定数の値の観測は、定数の型の sort を持つ。 -/
theorem selfObservation_const_sort {c : Const} {s : «Sort»} (hs : c.type.sort? = some s) :
    ∃ ob, selfObservation (.const c) = some ob ∧ ob.sort = s := by
  cases c <;> simp_all [selfObservation, Val.toTerm?, Term.observe, Const.type, Ty.sort?, Observation.sort]

/-- 形の写しから意味の写しを作る（篩の述語は同じ環境で読む）。 -/
theorem ValueMeaningWith.math_of_shape {ι P η a v} (h : ValueMeaningWith ι P η a v)
    (hs : ValueShapeMeaningWith ι P η a.norm.core v → MathShape P.cons ι η a.norm.core (selfObservation v)) :
    MathMeaning P.cons ι η a (selfObservation v) := by
  cases h with
  | mk hshape hp _ =>
    exact .mk (hs hshape) (fun p hm => by rw [← selfModel_eq_withSelf]; exact hp p hm)

/-- スカラーの場合: data・リストでない sort を持つ型の値の意味は、数学の意味へ写る。 -/
theorem ValueMeaningWith.math_scalar {ι P η a v s} (h : ValueMeaningWith ι P η a v) (ha : a.sort? = some s)
    (hd : s ≠ .data) (hl : s ≠ .list) : MathMeaning P.cons ι η a (selfObservation v) := by
  refine h.math_of_shape fun hs => ?_
  have hc : a.norm.core.sort? = some s := by rw [Ty.sort?_norm_core_value]; exact ha
  have obs : ∃ ob, selfObservation v = some ob ∧ ob.sort = s := by
    generalize a.norm.core = t at hs hc
    cases hs with
    | const => exact selfObservation_const_sort hc
    | con => simp only [Ty.sort?, Option.some.injEq] at hc; exact absurd hc.symm hd
    | atError => simp only [atErrorType, Ty.sort?, Option.some.injEq] at hc; exact absurd hc.symm hd
    | list => simp only [Ty.sort?, Option.some.injEq] at hc; exact absurd hc.symm hl
    | map =>
      simp only [Ty.sort?, Option.some.injEq] at hc; subst hc
      exact ⟨_, rfl, rfl⟩
    | set =>
      simp only [Ty.sort?, Option.some.injEq] at hc; subst hc
      exact ⟨_, rfl, rfl⟩
    | bytes =>
      simp only [Ty.sort?, Option.some.injEq] at hc; subst hc
      exact ⟨_, rfl, rfl⟩
    | «scoped» _ hk _ => simp only [Ty.sort?, Option.some.injEq] at hc; subst hc; exact hk
    | _ => simp [Ty.sort?] at hc
  obtain ⟨ob, ho, hob⟩ := obs
  rw [ho]
  exact .sorted hc hd hl hob

/-- リストの場合: 要素の値の意味が数学の意味へ写るなら、リストの値の意味も写る。 -/
theorem ValueMeaningWith.math_list {ι P η a v} (h : ValueMeaningWith ι P η (.list a) v)
    (f : ∀ w, ValueMeaningWith ι P η a.norm w → MathMeaning P.cons ι η a.norm (selfObservation w)) :
    MathMeaning P.cons ι η (.list a) (selfObservation v) := by
  refine h.math_of_shape fun hs => ?_
  simp only [Ty.norm, Ty.core] at hs ⊢
  generalize he : Ty.list a.norm = t at hs
  cases hs with
  | @list _ elems hx =>
    cases he
    have hobs : selfObservation (.list elems) = some (.listValue (elems.map selfObservation)) := by
      rw [← observeSlots_toTermSlots]; simp [selfObservation, Val.toTerm?, Term.observe]
    rw [hobs]
    exact .list (ValueMeaningEachWith.math f elems hx)
  | @const c => cases c <;> simp [Const.type] at he
  | _ => cases he

/-- data の一段の場合: 欄の値の意味が数学の意味へ写るなら、構成子の値の形は `MathShape.data` を満たす。 -/
theorem ValueShapeMeaningWith.math_con {ι P η d ts c tys args}
    (h : ValueShapeMeaningWith ι P η (.data d ts) (.con c tys args))
    (f : ∀ b w, ValueMeaningWith ι P η b w → MathMeaning P.cons ι η b (selfObservation w)) :
    MathShape P.cons ι η (.data d ts) (selfObservation (.con c tys args)) := by
  generalize he : Ty.data d ts = t at h
  cases h with
  | con hc hn hw hs =>
    cases he
    have hobs : selfObservation (.con c tys args) = some (.dataValue c (args.map selfObservation)) := by
      rw [← observeSlots_toTermSlots]; simp [selfObservation, Val.toTerm?, Term.observe]
    rw [hobs]
    exact .data hc rfl hn hw (ValueMeaningsWith.math f _ args hs)
  | _ => cases he

/-! ## `At` の誤りの詳細の値 -/

namespace ScopePublic

mutual
  /-- 型付きの公開の値の観測は、公開の欄の型の数学の意味を満たす（構成子の表は `P.cons`）。 -/
  theorem PublicTree.Typed.mathMeaning {P : Program} (hp : P.HasScopePublic) (ι : SymbolModel)
      (η : ObservationEnvModel) {t : PublicTree} {a : PublicTy} (h : t.Typed a) :
      MathMeaning P.cons ι η a.ty (t.toTerm.observe (fun _ => Option.none)) := by
    refine .mk ?_ ?_
    · rw [PublicTy.norm_ty]
      match h with
      | .text _ => exact .sorted rfl (by decide) (by decide) rfl
      | .integer _ => exact .sorted rfl (by decide) (by decide) rfl
      | .bytes _ => exact .sorted rfl (by decide) (by decide) rfl
      | .list (a := a) _ hs =>
        exact .list (PublicTree.TypedEach.mathMeaningEach hp ι η hs)
      | .none (a := a) _ =>
        exact .data hp.optionNone rfl rfl (by simp) .nil
      | .some (a := a) _ hx =>
        refine .data hp.optionSome rfl rfl (by simp [Ty.WF]) ?_
        refine .cons ?_ .nil
        show MathMeaning _ _ _ ((Ty.tvar 0).subst [a.ty] []) _
        rw [Ty.subst_tvar_zero, PublicTy.norm_ty]
        exact PublicTree.Typed.mathMeaning hp ι η hx
      | .con (d := d) (as := as) hl hs =>
        refine .data (lookup_cons hp hl) rfl rfl ?_ ?_
        · intro b hb
          obtain ⟨x, _, rfl⟩ := List.mem_map.mp hb
          exact groundTy_wf x.ground
        have he : (as.map PublicTy.ty).map (Ty.subst [] []) = as.map PublicTy.ty := by
          induction as <;> simp_all [PublicTy.subst_ty]
        show MathMeanings _ _ _ ((as.map PublicTy.ty).map (Ty.subst [] [])) _
        rw [he]
        exact PublicTree.TypedAll.mathMeanings hp ι η hs
    · intro p hp'
      rw [PublicTy.norm_ty] at hp'
      cases a <;> simp [PublicTy.ty, Ty.refinementPredicates] at hp'
  theorem PublicTree.TypedAll.mathMeanings {P : Program} (hp : P.HasScopePublic) (ι : SymbolModel)
      (η : ObservationEnvModel) {ts : List PublicTree} {as : List PublicTy} (h : PublicTree.TypedAll ts as) :
      MathMeanings P.cons ι η (as.map PublicTy.ty) (observeSlots (fun _ => Option.none) (PublicTree.toTermSlots ts)) := by
    match h with
    | .nil => exact .nil
    | .cons hx hs =>
      exact .cons (PublicTree.Typed.mathMeaning hp ι η hx) (PublicTree.TypedAll.mathMeanings hp ι η hs)
  theorem PublicTree.TypedEach.mathMeaningEach {P : Program} (hp : P.HasScopePublic) (ι : SymbolModel)
      (η : ObservationEnvModel) {ts : List PublicTree} {a : PublicTy} (h : PublicTree.TypedEach ts a) :
      MathMeaningEach P.cons ι η a.ty (observeSlots (fun _ => Option.none) (PublicTree.toTermSlots ts)) := by
    match h with
    | .nil => exact .nil
    | .cons hx hs =>
      exact .cons (PublicTree.Typed.mathMeaning hp ι η hx) (PublicTree.TypedEach.mathMeaningEach hp ι η hs)
end

end ScopePublic

/-- `At` の誤りの値の観測は、標準の誤りの型の宣言の構成子の表で、`Scope.ScopeError` の数学の意味を満たす（欄は九欄の
公開形の `Scope.AtDetail` の値で、その公開の木の型付き `Detail.publicTree_typed` から欄の意味を得る）。 -/
theorem MathMeaning.atError {P : Program} (h : ResultShape.StandardError P ⟨"Result", "Ok", "Error", atErrorType⟩)
    (ι : SymbolModel) (η : ObservationEnvModel) (d : AtError) :
    MathMeaning P.cons ι η atErrorType (selfObservation (.atError d)) := by
  obtain ⟨_, _, ⟨cd, hc, hd, hn, ha⟩, hp⟩ := h
  have hobs : selfObservation (.atError d) =
      some (.dataValue "Scope.ScopeError.At" [d.publicTree.toTerm.observe (fun _ => Option.none)]) := by
    simp [selfObservation, Val.toTerm?, Term.observe, observeSlots]
  rw [hobs]
  refine .mk ?_ (by simp [atErrorType, Ty.norm, Ty.normTys, Ty.refinementPredicates])
  show MathShape P.cons ι η (Ty.data "Scope.ScopeError" (Ty.normTys [])).core _
  simp only [Ty.normTys, Ty.core]
  refine .data hc hd (by simp [hn]) (by simp [ha, atErrorFields, atDetailType, Ty.WF, Ty.WFList]) ?_
  rw [ha]
  refine .cons ?_ .nil
  rw [show atDetailType = (ScopePublic.PublicTy.data "Scope.AtDetail").ty from rfl, ScopePublic.PublicTy.subst_ty]
  exact (Detail.publicTree_typed d).mathMeaning hp ι η

/-- data の型の値の形の写し（一段）: 構成子の値と `At` の誤りの値のどちらでも、欄の値の意味が写るなら写る。 -/
theorem ValueShapeMeaningWith.math_data {ι P η d ts v} (h : ValueShapeMeaningWith ι P η (.data d ts) v)
    (f : ∀ b w, ValueMeaningWith ι P η b w → MathMeaning P.cons ι η b (selfObservation w)) :
    MathShape P.cons ι η (.data d ts) (selfObservation v) := by
  generalize he : Ty.data d ts = t at h
  cases h with
  | con hc hn hw hs => cases he; exact ValueShapeMeaningWith.math_con (.con hc hn hw hs) f
  | @const c => cases c <;> simp [Const.type] at he
  | atError hs =>
    simp only [atErrorType, Ty.data.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    cases MathMeaning.atError hs ι η _ with
    | mk hshape _ => simpa [atErrorType, Ty.norm, Ty.normTys, Ty.core] using hshape
  | _ => cases he

/-! ## 深い写し -/

private theorem Const.type_sort_scalar {c : Const} {s : «Sort»} (hs : c.type.sort? = some s) :
    s ≠ .data ∧ s ≠ .list := by
  cases c <;> simp only [Const.type, Ty.sort?] at hs <;> cases hs <;> exact ⟨by simp, by simp⟩

mutual
  /-- 値の意味は、深さによらず、値の観測の数学の意味へ写る（構成子の表は `P.cons`）。 -/
  theorem ValueMeaningWith.toMath {ι P η a v} (h : ValueMeaningWith ι P η a v) :
      MathMeaning P.cons ι η a (selfObservation v) :=
    match h with
    | .mk hs hp _ => .mk (ValueShapeMeaningWith.toMathShape hs)
        (fun p hm => by rw [← selfModel_eq_withSelf]; exact hp p hm)

  /-- 値の形の意味は、値の観測の数学の形へ写る。 -/
  theorem ValueShapeMeaningWith.toMathShape {ι P η t v} (h : ValueShapeMeaningWith ι P η t v) :
      MathShape P.cons ι η t (selfObservation v) :=
    match h with
    | @ValueShapeMeaningWith.const _ _ _ c => by
      cases hs : c.type.sort? with
      | none => exact .unobserved hs
      | some s =>
        obtain ⟨ob, ho, hob⟩ := selfObservation_const_sort hs
        rw [ho]
        exact .sorted hs (Const.type_sort_scalar hs).1 (Const.type_sort_scalar hs).2 hob
    | @ValueShapeMeaningWith.con _ _ _ c ts tys args cd hc hn hw hs => by
      have hobs : selfObservation (.con c tys args) = some (.dataValue c (args.map selfObservation)) := by
        rw [← observeSlots_toTermSlots]; simp [selfObservation, Val.toTerm?, Term.observe]
      rw [hobs]
      exact .data hc rfl hn hw (ValueMeaningsWith.toMath hs)
    | .atError hs => by
      cases MathMeaning.atError hs ι η _ with
      | mk hshape _ => simpa [atErrorType, Ty.norm, Ty.normTys, Ty.core] using hshape
    | @ValueShapeMeaningWith.list _ _ _ a elems hx => by
      have hobs : selfObservation (.list elems) = some (.listValue (elems.map selfObservation)) := by
        rw [← observeSlots_toTermSlots]; simp [selfObservation, Val.toTerm?, Term.observe]
      rw [hobs]
      exact .list (ValueMeaningEachWith.toMath hx)
    | .map => .sorted (s := .map) rfl (by decide) (by decide) rfl
    | .set => .sorted (s := .set) rfl (by decide) (by decide) rfl
    | .bytes => .sorted (s := .bytes) rfl (by decide) (by decide) rfl
    | @ValueShapeMeaningWith.scoped _ _ _ o k ix v _ hk _ => by
      obtain ⟨ob, ho, hob⟩ := hk
      rw [ho]
      exact .sorted (s := .target k) rfl (by simp) (by simp) hob
    | .fn => .unobserved rfl
    | .dependentFn => .unobserved rfl
    | .tvar => .unobserved rfl
    | .reference => .unobserved rfl
    | .lazy => .unobserved rfl
    | .cont => .unobserved rfl
    | .dict => .unobserved rfl
    | .tapp => .unobserved rfl
    | .ctor => .unobserved rfl
    | .external => .unobserved rfl
    | .pathBases => .unobserved rfl
    | .scopePattern => .unobserved rfl
    | .checked => .unobserved rfl
    | .checkedRequest => .unobserved rfl
    | .checkedAtOpaque => .unobserved rfl

  theorem ValueMeaningsWith.toMath {ι P η as vs} (h : ValueMeaningsWith ι P η as vs) :
      MathMeanings P.cons ι η as (vs.map selfObservation) :=
    match h with
    | .nil => .nil
    | .cons hv hs => .cons (ValueMeaningWith.toMath hv) (ValueMeaningsWith.toMath hs)

  theorem ValueMeaningEachWith.toMath {ι P η a vs} (h : ValueMeaningEachWith ι P η a vs) :
      MathMeaningEach P.cons ι η a (vs.map selfObservation) :=
    match h with
    | .nil => .nil
    | .cons hv hs => .cons (ValueMeaningWith.toMath hv) (ValueMeaningEachWith.toMath hs)
end

/-- 値の意味（適用が値を持たない記号の意味で読む）は、値が保持する範囲の対象が整形式なら、同じ記号の意味で値の観測の
数学の意味へ写る。 -/
theorem ValueMeaning.toMath {P η a v} (h : ValueMeaning P η a v) (hw : v.TargetsWF) :
    MathMeaning P.cons SymbolModel.empty η a (selfObservation v) :=
  (h.toWith hw).toMath

/-! ## 範囲の対象を要素に持つリストと `listAt` -/

/-- 値の観測が範囲の対象なら、値は保持値で、その対象を持つ。 -/
theorem selfObservation_targetValue {v : Val} {bs : Option PathEnv} {t : Scope.Domain.Target}
    (h : selfObservation v = some (.targetValue bs t)) : v.target? = some t := by
  cases v with
  | const c =>
    cases c <;> simp [selfObservation, Val.toTerm?, Term.observe] at h
  | checked t' => simp [selfObservation, Val.toTerm?, Term.observe] at h; simp [Val.target?, h.2]
  | checkedRequest t' _ => simp [selfObservation, Val.toTerm?, Term.observe] at h; simp [Val.target?, h.2]
  | checkedAt _ _ t' _ => simp [selfObservation, Val.toTerm?, Term.observe] at h; simp [Val.target?, h.2]
  | _ => simp [selfObservation, Val.toTerm?, Term.observe] at h

/-- 範囲の対象なら整形式の観測は、`filterTarget` で変わらない。 -/
theorem Observation.filterTarget_eq_self {o : Option Observation}
    (h : ∀ bs t, o = some (.targetValue bs t) → t.WF) : Observation.filterTarget o = o := by
  cases o with
  | none => rfl
  | some ob =>
    cases ob with
    | targetValue bs t => simp [Observation.filterTarget, h bs t rfl]
    | _ => rfl

/-- 保持する範囲の対象が整形式の値の観測は、`filterTarget` で落ちない。 -/
theorem Val.TargetsWF.filterTarget_self {v : Val} (h : v.TargetsWF) :
    Observation.filterTarget (selfObservation v) = selfObservation v :=
  Observation.filterTarget_eq_self (fun _ _ ho => h.target (selfObservation_targetValue ho))

theorem Val.TargetsWFList.get : ∀ {elems : List Val}, Val.TargetsWFList elems →
    ∀ {i : Nat} (hi : i < elems.length), (elems[i]'hi).TargetsWF
  | _ :: _, h, 0, _ => h.head
  | _ :: _, h, i + 1, hi => Val.TargetsWFList.get h.tail (i := i) (by simp at hi; omega)

theorem ValueMeaningEachWith.get {ι P η a} : ∀ {elems : List Val}, ValueMeaningEachWith ι P η a elems →
    ∀ {i : Nat} (hi : i < elems.length), ValueMeaningWith ι P η a (elems[i]'hi)
  | [], _, _, hi => by simp at hi
  | _ :: _, h, 0, _ => by cases h with | cons hv _ => exact hv
  | _ :: _, h, i + 1, hi => by
    cases h with
    | cons _ hs => exact ValueMeaningEachWith.get hs (i := i) (by simp at hi; omega)

/-- 保持する範囲の対象が整形式の値のリストの観測に `listAt` を当てると、範囲の内では要素の観測そのものを返す。 -/
theorem listAt_selfObservation {elems : List Val} (hw : Val.TargetsWFList elems) {i : Nat}
    (hi : i < elems.length) :
    LogicBuiltin.eval .listAt [selfObservation (.list elems), some (.integer i)] =
      selfObservation (elems[i]'hi) := by
  have hobs : selfObservation (.list elems) = some (.listValue (elems.map selfObservation)) := by
    rw [← observeSlots_toTermSlots]; simp [selfObservation, Val.toTerm?, Term.observe]
  rw [hobs]
  have hc : (0 : Int) ≤ (i : Int) ∧ (i : Int) < ((elems.map selfObservation).length : Int) := by
    simp only [List.length_map]; omega
  simp only [LogicBuiltin.eval, ite_eq_left hc]
  simpa [List.getElem?_eq_getElem hi] using (hw.get hi).filterTarget_self

/-- 保持する範囲の対象が整形式の値のリストの観測では、全域のモデルの `listAt`（濾さない読み）は、範囲の内で部分の観測の
`listAt` と同じ値である。 -/
theorem evalListAt_selfObservation {elems : List Val} (hw : Val.TargetsWFList elems) {i : Nat}
    (hi : i < elems.length) :
    LogicBuiltin.evalListAt [selfObservation (.list elems), some (.integer i)] =
      LogicBuiltin.eval .listAt [selfObservation (.list elems), some (.integer i)] := by
  rw [listAt_selfObservation hw hi]
  have hobs : selfObservation (.list elems) = some (.listValue (elems.map selfObservation)) := by
    rw [← observeSlots_toTermSlots]; simp [selfObservation, Val.toTerm?, Term.observe]
  rw [hobs]
  have hc : (0 : Int) ≤ (i : Int) ∧ (i : Int) < ((elems.map selfObservation).length : Int) := by
    simp only [List.length_map]; omega
  simp only [LogicBuiltin.evalListAt, ite_eq_left hc]
  simp [List.getElem?_eq_getElem hi]

/-- 葉の健全性の小さな例: 型 `a` の値のリストの要素は、保持する範囲の対象が整形式なら、`listAt` の値も型 `a` の
数学の意味を満たす（範囲の値を要素に持つリストの要素を `@reflect` の関数の引数にする場合）。 -/
theorem listAt_elem_meaning {ι P η a} {elems : List Val} (h : ValueMeaningEachWith ι P η a elems)
    (hw : Val.TargetsWFList elems) {i : Nat} (hi : i < elems.length) :
    MathMeaning P.cons ι η a (LogicBuiltin.eval .listAt [selfObservation (.list elems), some (.integer i)]) := by
  rw [listAt_selfObservation hw hi]
  exact (h.get hi).toMath

/-- 例: 整形式のパスの対象を要素に持つリストの位置 0 の `listAt` は、その対象を返す。 -/
theorem listAt_checked_example :
    LogicBuiltin.eval .listAt [selfObservation (.list [.checked (.path ["data"])]), some (.integer 0)] =
      some (.targetValue none (.path ["data"])) := by
  have h := listAt_selfObservation (elems := [.checked (.path ["data"])]) (i := 0)
    (by simp only [Val.TargetsWFList, Val.TargetsWF]; exact ⟨by decide, trivial⟩) (by simp)
  simpa using h

/-! ## 型付けた値の全ての対象の整形式 -/

private theorem checkedWitness_targetWF {P B Ψ o k r snapshot target req}
    (h : CheckedWitness P B Ψ o k r snapshot target req) : target.WF := by
  cases h with
  | plain _ _ _ _ hw => exact hw
  | request _ _ _ _ ht _ => exact Val.reqTarget_wf ht

mutual
  /-- 型付けた値が保持する全ての範囲の対象（入れ子のリスト・構成子・写像・集合の要素の中のものを含む）は整形式で
  ある。検査済みの値の対象の整形式は型付けの規則の前提であり（`V_Checked`・`CheckedWitness.plain`）、要求の対象は
  URL の解析から得る（`Val.reqTarget_wf`）。 -/
  theorem HasTypeVQ.targets_wf {P B Ψ Q C Γ Φ v T} (h : HasTypeVQ P B Ψ Q C Γ Φ v T) : v.TargetsWF := by
    match h with
    | .V_Checked _ _ _ _ hw => simpa only [Val.TargetsWF] using hw
    | .V_CheckedRequest _ _ _ _ ht _ _ => simpa only [Val.TargetsWF] using Val.reqTarget_wf ht
    | .V_CheckedAt hw _ => simpa only [Val.TargetsWF] using checkedWitness_targetWF hw
    | .V_Con _ _ _ _ hs _ => simpa only [Val.TargetsWF] using hs.targets_wf
    | .V_List hs _ _ _ => simpa only [Val.TargetsWF] using hs.targets_wf
    | .V_Map hk hv _ _ _ _ => simpa only [Val.TargetsWF] using And.intro hk.targets_wf hv.targets_wf
    | .V_Set hs _ _ => simpa only [Val.TargetsWF] using hs.targets_wf
    | .V_Normal h => exact h.targets_wf
    | .V_Sub h .. => exact h.targets_wf
    | .V_Refine h .. => exact h.targets_wf
    | .V_Var .. | .V_Const .. | .V_Lam .. | .V_DependentLam .. | .V_Closure .. |
        .V_Fun .. | .V_Prim .. | .V_Op .. | .V_OpR .. | .V_ExternalRef .. | .V_ExternalHandle .. |
        .V_PathBases .. | .V_ScopePattern .. |
        .V_AtError .. | .V_Dict .. | .V_Raise .. | .V_LocRef .. |
        .V_LocLazy .. | .V_Bytes .. | .V_Super .. => simp only [Val.TargetsWF]
  termination_by structural h
  /-- 値の列の版（構成子の欄）。 -/
  theorem HasTypeVsQ.targets_wf {P B Ψ Q C Γ Φ vs as} (h : HasTypeVsQ P B Ψ Q C Γ Φ vs as) :
      Val.TargetsWFList vs := by
    match h with
    | .nil => simp only [Val.TargetsWFList]
    | .cons h hs => exact ⟨h.targets_wf, hs.targets_wf⟩
  termination_by structural h
  /-- 同じ型の値の列の版（リスト・写像・集合の要素）。 -/
  theorem HasTypeEachQ.targets_wf {P B Ψ Q C Γ Φ vs a} (h : HasTypeEachQ P B Ψ Q C Γ Φ vs a) :
      Val.TargetsWFList vs := by
    match h with
    | .nil => simp only [Val.TargetsWFList]
    | .cons h hs => exact ⟨h.targets_wf, hs.targets_wf⟩
  termination_by structural h
end

/-- 入れ子のリストの中の検査済みの値の対象は、型付けから整形式である。 -/
theorem HasTypeVQ.nested_list_target_wf {P B Ψ Q C Γ Φ T t}
    (h : HasTypeVQ P B Ψ Q C Γ Φ (.list [.list [.checked t]]) T) : t.WF := by
  simpa only [Val.TargetsWF, Val.TargetsWFList, and_true] using h.targets_wf

/-- 構成子の欄の検査済みの要求の値の対象も同じ。 -/
theorem HasTypeVQ.con_field_target_wf {P B Ψ Q C Γ Φ T c ts t req w}
    (h : HasTypeVQ P B Ψ Q C Γ Φ (.con c ts [w, .checkedRequest t req]) T) : t.WF := by
  have hw := h.targets_wf
  simp only [Val.TargetsWF, Val.TargetsWFList, and_true] at hw
  exact hw.2

/-- 写像の鍵と値、集合の要素の中の検査済みの値の対象も同じ。 -/
theorem HasTypeVQ.map_set_target_wf {P B Ψ Q C Γ Φ T U t u w}
    (hm : HasTypeVQ P B Ψ Q C Γ Φ (.mapV [.checked t] [w]) T)
    (hs : HasTypeVQ P B Ψ Q C Γ Φ (.setV [.list [.checked u]]) U) : t.WF ∧ u.WF := by
  have h1 := hm.targets_wf
  have h2 := hs.targets_wf
  simp only [Val.TargetsWF, Val.TargetsWFList, and_true] at h1 h2
  exact ⟨h1.1, h2⟩

/-- 型付けた値の数学の意味への写し（`ValueMeaning.toMath`）は、対象の整形式の前提を型付けから得る。 -/
theorem ValueMeaning.toMath_of_typed {P η a v P' B Ψ Q C Γ Φ T} (h : ValueMeaning P η a v)
    (ht : HasTypeVQ P' B Ψ Q C Γ Φ v T) :
    MathMeaning P.cons SymbolModel.empty η a (selfObservation v) :=
  h.toMath ht.targets_wf

end Benitoite.Release.Refinement
