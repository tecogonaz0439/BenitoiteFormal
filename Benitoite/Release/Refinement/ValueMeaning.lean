import Benitoite.Release.Refinement.CarrierFacts
import Benitoite.Release.Refinement.Patterns

/-! # 正規形の値の意味と子値の意味 -/
namespace Benitoite.Release.Refinement

/-- 範囲付き型の意味に使う成功値の形。範囲の所属そのものは型付けが保持する。 -/
inductive ScopedValue : RangeIx → Val → Prop where
  | checked {r target} : ScopedValue (.fixed r) (.checked target)
  | checkedRequest {r target req} : ScopedValue (.fixed r) (.checkedRequest target req)
  | checkedAt {ix r snapshot target req} : ScopedValue ix (.checkedAt r snapshot target req)

theorem ScopedValue.covers {outer inner v} (hc : RangeIx.Covers outer inner)
    (h : ScopedValue inner v) : ScopedValue outer v := by
  cases outer <;> cases inner <;> simp only [RangeIx.Covers] at hc
  · cases h <;> first | exact .checked | exact .checkedRequest | exact .checkedAt
  · subst hc; exact h

mutual
  inductive ValueMeaning (P : Program) (η : ObservationEnvModel) : Ty → Val → Prop where
    | mk {a v} : ValueShapeMeaning P η a.norm.core v →
        (∀ p ∈ a.norm.refinementPredicates, p.interpret SymbolModel.empty (selfModel η v) = true) →
        (∀ p ∈ a.carrierFacts, p.interpret SymbolModel.empty (selfModel η v) = true) → ValueMeaning P η a v
  inductive ValueShapeMeaning (P : Program) (η : ObservationEnvModel) : Ty → Val → Prop where
    | const {c} : ValueShapeMeaning P η c.type (.const c)
    | con {c ts tys args cd} : P.cons c = some cd → cd.ntys = ts.length →
        (∀ a ∈ cd.args, a.WF 0 cd.ntys 0) →
        ValueMeanings P η (cd.args.map (Ty.subst ts [])) args →
        ValueShapeMeaning P η (.data cd.data ts) (.con c tys args)
    | atError {detail} : ResultShape.StandardError P
        ⟨"Result", "Ok", "Error", atErrorType⟩ →
        ValueShapeMeaning P η atErrorType (.atError detail)
    | list {a elems} : ValueMeaningEach P η a elems → ValueShapeMeaning P η (.list a) (.list elems)
    | fn {ns ps r e v} : ValueShapeMeaning P η (.fn ns ps r e) v
    | dependentFn {t v} : ValueShapeMeaning P η (.dependentFn t) v
    | tvar {i v} : ValueShapeMeaning P η (.tvar i) v
    | reference {a v} : ValueShapeMeaning P η (.reference a) v
    | lazy {a v} : ValueShapeMeaning P η (.lazy a) v
    | cont {b t e v} : ValueShapeMeaning P η (.cont b t e) v
    | map {a b ks vs} : ValueShapeMeaning P η (.map a b) (.mapV ks vs)
    | set {a vs} : ValueShapeMeaning P η (.set a) (.setV vs)
    | bytes {bs} : ValueShapeMeaning P η .bytes (.bytesV bs)
    | dict {cl a v} : ValueShapeMeaning P η (.dict cl a) v
    | tapp {i as v} : ValueShapeMeaning P η (.tapp i as) v
    | ctor {c v} : ValueShapeMeaning P η (.ctor c) v
    | external {id ts v} : ValueShapeMeaning P η (.external id ts) v
    | scoped {o k ix v} : ScopedValue ix v →
        (∃ ob, selfObservation v = some ob ∧ ob.sort = .target k) → ValueShapeMeaning P η (.scoped o k ix) v
    | pathBases {v} : ValueShapeMeaning P η .pathBases v
    | scopePattern {k v} : ValueShapeMeaning P η (.scopePattern k) v
    | checked {o r t} : ValueShapeMeaning P η (.opaque o (.fixed r)) (.checked t)
    | checkedRequest {o r t req} : ValueShapeMeaning P η (.opaque o (.fixed r)) (.checkedRequest t req)
    | checkedAtOpaque {o ix r snapshot target req} :
        ValueShapeMeaning P η (.opaque o ix) (.checkedAt r snapshot target req)
  inductive ValueMeanings (P : Program) (η : ObservationEnvModel) : List Ty → List Val → Prop where
    | nil : ValueMeanings P η [] []
    | cons {a as v vs} : ValueMeaning P η a v → ValueMeanings P η as vs → ValueMeanings P η (a :: as) (v :: vs)
  inductive ValueMeaningEach (P : Program) (η : ObservationEnvModel) : Ty → List Val → Prop where
    | nil {a} : ValueMeaningEach P η a []
    | cons {a v vs} : ValueMeaning P η a v → ValueMeaningEach P η a vs → ValueMeaningEach P η a (v :: vs)
end

noncomputable section

theorem ValueMeaning.norm_iff (P : Program) (η : ObservationEnvModel) (a : Ty) (v : Val) :
    ValueMeaning P η a.norm v ↔ ValueMeaning P η a v := by
  constructor <;> intro h <;> cases h with
  | mk hs hp hc =>
    exact .mk (by simpa only [Ty.norm_idem] using hs)
      (by simpa only [Ty.norm_idem] using hp)
      (by simpa only [Ty.carrierFacts_norm] using hc)

theorem ValueMeaning.assume {P η a v} (h : ValueMeaning P η a v) :
    ∀ p ∈ a.assume, p.interpret SymbolModel.empty (selfModel η v) = true := by
  intro p hp
  have ho := Ty.assume_ordinary hp
  rw [Ty.assume_eq_carrier_append ho] at hp
  cases h with
  | mk hs hr hc =>
    rcases List.mem_append.mp hp with hp | hp
    · exact hc p hp
    · exact hr p (by simpa only [Ty.predicates_norm] using hp)

theorem ScopedValue.forget {ix v} (P : Program) (η : ObservationEnvModel) (o : OpaqueName)
    (h : ScopedValue ix v) : ValueShapeMeaning P η (.opaque o ix) v := by
  cases h <;> first | exact .checked | exact .checkedRequest | exact .checkedAtOpaque

theorem ValueShapeMeaning.scoped_inv {P η a v} (h : ValueShapeMeaning P η a v) :
    ∀ o k ix, a = .scoped o k ix →
      ScopedValue ix v ∧ ∃ ob, selfObservation v = some ob ∧ ob.sort = .target k := by
  match h with
  | .scoped hs hk => intro o k ix he; cases he; exact ⟨hs, hk⟩
  | .const (c := c) => intro o k ix he; cases c <;> cases he
  | .con .. | .atError .. | .list .. | .fn | .dependentFn | .tvar | .reference | .lazy | .cont |
    .map | .set | .bytes | .dict | .tapp | .ctor | .external | .pathBases | .scopePattern |
    .checked | .checkedRequest | .checkedAtOpaque => intro o k ix he; cases he

theorem ValueMeaning.of_scoped {P η o k ix v} (h : ScopedValue ix v)
    (hk : ∃ ob, selfObservation v = some ob ∧ ob.sort = .target k) :
    ValueMeaning P η (.scoped o k ix) v := .mk (.scoped h hk) (by intro p hp; cases hp) (by intro p hp; cases hp)

theorem ValueMeaning.scoped_inv {P η o k ix v} (h : ValueMeaning P η (.scoped o k ix) v) :
    ScopedValue ix v ∧ ∃ ob, selfObservation v = some ob ∧ ob.sort = .target k := by
  cases h with
  | mk hs _ _ => exact hs.scoped_inv o k ix rfl

/-- 範囲を広げる部分型は、成功値の形を保つ。 -/
theorem ValueMeaning.scoped_covers {P η o k inner outer v}
    (hc : RangeIx.Covers outer inner) (h : ValueMeaning P η (.scoped o k inner) v) :
    ValueMeaning P η (.scoped o k outer) v := .of_scoped (h.scoped_inv.1.covers hc) h.scoped_inv.2

/-- scoped から opaque への部分型は、同じ添字の成功値の意味を持つ。 -/
theorem ValueMeaning.scoped_forget {P η o k ix v}
    (h : ValueMeaning P η (.scoped o k ix) v) : ValueMeaning P η (.opaque o ix) v :=
  .mk (h.scoped_inv.1.forget P η o) (by intro p hp; cases hp) (by intro p hp; cases hp)

/-- 対象の値の観測は、対象の値である。 -/
@[simp] theorem selfObservation_checked (t : Scope.Domain.Target) :
    selfObservation (.checked t) = some (.targetValue none t) := by
  simp [selfObservation, Val.toTerm?, Term.observe]
@[simp] theorem selfObservation_checkedRequest (t : Scope.Domain.Target) (req : Val) :
    selfObservation (.checkedRequest t req) = some (.targetValue none t) := by
  simp [selfObservation, Val.toTerm?, Term.observe]
@[simp] theorem selfObservation_checkedAt (r snapshot) (t : Scope.Domain.Target) (req) :
    selfObservation (.checkedAt r snapshot t req) = some (.targetValue snapshot t) := by
  simp [selfObservation, Val.toTerm?, Term.observe]

/-- map の形の値の意味は、map の値である。 -/
theorem ValueShapeMeaning.map_inv {P η a b v} (h : ValueShapeMeaning P η (.map a b) v) :
    ∃ ks vs, v = .mapV ks vs := by
  generalize he : Ty.map a b = t at h
  match h with
  | .map => exact ⟨_, _, rfl⟩
  | .const (c := c) => cases c <;> cases he
  | .con .. | .atError .. | .list .. | .fn | .dependentFn | .tvar | .reference | .lazy | .cont | .set |
    .bytes | .dict | .tapp | .ctor | .external | .scoped .. | .pathBases | .scopePattern |
    .checked | .checkedRequest | .checkedAtOpaque => cases he

private theorem Ty.sort?_norm_core (a : Ty) : a.norm.core.sort? = a.sort? := by
  rw [Ty.sort?_core]
  cases a <;> simp only [Ty.norm, Ty.sort?]
  case refined a p =>
    rw [←Ty.sort?_core, Ty.core_refineNorm, Ty.sort?_core]
    exact (Ty.sort?_core _).symm.trans (Ty.sort?_norm_core a)
  case dependentFn t => unfold Ty.foldFn; split <;> rfl

/-- 形の合う値の観測は、型の sort を持つ。 -/
theorem ValueShapeMeaning.selfSorted {P η a v} (h : ValueShapeMeaning P η a v) {s : «Sort»}
    (hs : a.sort? = some s) : ∃ o, selfObservation v = some o ∧ o.sort = s := by
  match h, hs with
  | .const (c := c), hs =>
    cases c <;> simp_all [Const.type, Ty.sort?, selfObservation, Val.toTerm?, Term.observe, Observation.sort]
  | .scoped _ hk, hs =>
    simp only [Ty.sort?, Option.some.injEq] at hs; subst hs; exact hk
  | .atError _, hs =>
    simp_all [atErrorType, Ty.sort?, selfObservation, Val.toTerm?, Term.observe, Observation.sort]
  | .con .., hs | .list _, hs | .map, hs | .set, hs | .bytes, hs =>
    simp_all [Ty.sort?, selfObservation, Val.toTerm?, Term.observe, Observation.sort]
  | .fn, hs | .dependentFn, hs | .tvar, hs | .reference, hs | .lazy, hs | .cont, hs | .dict, hs |
    .tapp, hs | .ctor, hs | .external, hs | .pathBases, hs | .scopePattern, hs | .checked, hs |
    .checkedRequest, hs | .checkedAtOpaque, hs => simp [Ty.sort?] at hs

/-- 意味を持つ値の観測は、型の sort を持つ。 -/
theorem ValueMeaning.selfSorted {P η a v} (h : ValueMeaning P η a v) {s : «Sort»}
    (hs : a.sort? = some s) : ∃ o, selfObservation v = some o ∧ o.sort = s := by
  cases h with
  | mk hm _ _ => exact hm.selfSorted (by rw [Ty.sort?_norm_core]; exact hs)

end
end Benitoite.Release.Refinement
