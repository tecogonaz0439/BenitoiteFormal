import Benitoite.Release.Refinement.Surface.PredicateSimulationIOProviders

/-! # 篩の解決前後の事象の対応 -/
namespace Benitoite.Release.Refinement.Surface.PredicateSimulation
noncomputable section

mutual
  /-- 事象に現れる値に、ラムダと閉包が含まれないことを調べる。 -/
  def closureFree : Val → Bool
    | .lam .. | .dependentLam .. | .closure .. => false
    | .con _ _ vs | .list vs | .setV vs | .dict _ _ vs _ => closureFreeList vs
    | .mapV keys values => closureFreeList keys && closureFreeList values
    | .super v _ | .checkedRequest _ v => closureFree v
    | .checkedAt _ _ _ v => closureFreeOption v
    | .atError d => closureFree d.originalPattern && closureFree d.originalTarget
    | .var _ | .const _ | .fnRef .. | .prim .. | .op .. | .raise .. | .loc _ | .bytesV _
    | .externalRef .. | .externalHandle .. | .pathBases _ | .scopePattern _ | .checked _ => true
  def closureFreeList : List Val → Bool
    | [] => true
    | v :: vs => closureFree v && closureFreeList vs
  def closureFreeOption : Option Val → Bool
    | none => true
    | some v => closureFree v
end

mutual
  theorem Value.eq_of_closureFree {source rows v w} (h : Value source rows v w)
      (free : closureFree v = true) : v = w := by
    cases h with
    | lam _ | dependentLam _ | closure _ => cases free
    | con hs | list hs | set hs | dictionary hs => rw [hs.eq_of_closureFree free]
    | map keys values =>
        obtain ⟨hk, hv⟩ := Bool.and_eq_true_iff.mp free
        rw [keys.eq_of_closureFree hk, values.eq_of_closureFree hv]
    | super hv | checkedRequest hv => rw [hv.eq_of_closureFree free]
    | checkedAt hv => rw [hv.eq_of_closureFree free]
    | _ => rfl
  theorem Values.eq_of_closureFree {source rows xs ys} (h : Values source rows xs ys)
      (free : closureFreeList xs = true) : xs = ys := by
    cases h with
    | nil => rfl
    | cons head tail =>
        obtain ⟨hh, ht⟩ := Bool.and_eq_true_iff.mp free
        rw [head.eq_of_closureFree hh, tail.eq_of_closureFree ht]
  theorem OptionalValue.eq_of_closureFree {source rows x y} (h : OptionalValue source rows x y)
      (free : closureFreeOption x = true) : x = y := by
    cases h with
    | none => rfl
    | some hv => rw [hv.eq_of_closureFree free]
end

mutual
  theorem Value.closureFree_eq {source rows v w} (h : Value source rows v w) :
      closureFree v = closureFree w := by
    cases h with
    | con hs | list hs | set hs | dictionary hs => exact hs.closureFree_eq
    | map keys values => simp only [closureFree, keys.closureFree_eq, values.closureFree_eq]
    | super hv | checkedRequest hv => exact hv.closureFree_eq
    | checkedAt hv => exact hv.closureFree_eq
    | _ => rfl
  theorem Values.closureFree_eq {source rows xs ys} (h : Values source rows xs ys) :
      closureFreeList xs = closureFreeList ys := by
    cases h with
    | nil => rfl
    | cons head tail => simp only [closureFreeList, head.closureFree_eq, tail.closureFree_eq]
  theorem OptionalValue.closureFree_eq {source rows x y} (h : OptionalValue source rows x y) :
      closureFreeOption x = closureFreeOption y := by
    cases h with
    | none => rfl
    | some hv => exact hv.closureFree_eq
end

/-- IO の引数と正常応答を値の対応で比べる。対象、解放の値と成否、起点の発行は等号で保つ。 -/
inductive EventRel (source : Program) (rows : PredicateProjection.Table.Rows) : Event → Event → Prop where
  | io {name xs ys before after observed} :
      Values source rows xs ys → OutcomeRel source rows before after →
      EventRel source rows (.io name xs before observed) (.io name ys after observed)
  | release (value error) : EventRel source rows (.release value error) (.release value error)
  | pathBases (name snapshot) : EventRel source rows (.pathBases name snapshot) (.pathBases name snapshot)

def outcomeClosureFree : Outcome → Bool
  | .val v => closureFree v
  | .err _ | .exit _ => true

def eventClosureFree : Event → Bool
  | .io _ ws out _ => closureFreeList ws && outcomeClosureFree out
  | .release v _ => closureFree v
  | .pathBases .. => true

theorem OutcomeRel.eq_of_closureFree {source rows before after} (h : OutcomeRel source rows before after)
    (free : outcomeClosureFree before = true) : before = after := by
  cases h with
  | value h => rw [h.eq_of_closureFree free]
  | error _ | exit _ => rfl

theorem OutcomeRel.closureFree_eq {source rows before after} (h : OutcomeRel source rows before after) :
    outcomeClosureFree before = outcomeClosureFree after := by
  cases h with
  | value h => exact h.closureFree_eq
  | error _ | exit _ => rfl

theorem EventRel.refl (source rows) (event : Event) : EventRel source rows event event := by
  cases event with
  | io _ args result _ => exact .io (Values.refl args) (OutcomeRel.refl result)
  | release v err => exact .release v err
  | pathBases n snapshot => exact .pathBases n snapshot

theorem EventRel.eq_of_closureFree {source rows before after} (h : EventRel source rows before after)
    (free : eventClosureFree before = true) : before = after := by
  cases h with
  | io args result =>
      obtain ⟨ha, hr⟩ := Bool.and_eq_true_iff.mp free
      rw [args.eq_of_closureFree ha, result.eq_of_closureFree hr]
  | release _ _ | pathBases _ _ => rfl

theorem EventRel.closureFree_eq {source rows before after} (h : EventRel source rows before after) :
    eventClosureFree before = eventClosureFree after := by
  cases h with
  | io args result => simp only [eventClosureFree, args.closureFree_eq, result.closureFree_eq]
  | release _ _ | pathBases _ _ => rfl

theorem EventRel.eq_of_closureFree_right {source rows before after} (h : EventRel source rows before after)
    (free : eventClosureFree after = true) : before = after :=
  h.eq_of_closureFree (h.closureFree_eq ▸ free)

theorem EventRel.targets {source rows before after} (h : EventRel source rows before after) :
    before.targets = after.targets := by
  cases h <;> rfl

theorem EventRel.covered {source rows before after} (h : EventRel source rows before after)
    (B : Builtins) (Γ : Ctx) (Φ : List Pred) (ε : Eff) :
    before.Covered B Γ Φ ε ↔ after.Covered B Γ Φ ε := by
  cases h <;> rfl

/-- 対応する事象を順に並べた二つの列。各事象にちょうど一つの対応先がある。 -/
inductive EventsRel (source : Program) (rows : PredicateProjection.Table.Rows) :
    List Event → List Event → Prop where
  | nil : EventsRel source rows [] []
  | cons {before after bs as} : EventRel source rows before after → EventsRel source rows bs as →
      EventsRel source rows (before :: bs) (after :: as)

theorem EventsRel.refl (source rows) (events : List Event) : EventsRel source rows events events := by
  induction events with
  | nil => exact .nil
  | cons e es ih => exact .cons (EventRel.refl source rows e) ih

theorem EventsRel.append {source rows bs as bs' as'} (head : EventsRel source rows bs as)
    (tail : EventsRel source rows bs' as') : EventsRel source rows (bs ++ bs') (as ++ as') := by
  induction head with
  | nil => exact tail
  | cons one _ ih => exact .cons one ih

theorem EventsRel.eq_of_closureFree {source rows bs as} (h : EventsRel source rows bs as)
    (free : ∀ e ∈ bs, eventClosureFree e = true) : bs = as := by
  induction h with
  | nil => rfl
  | cons head _ ih =>
      rw [head.eq_of_closureFree (free _ (by simp)), ih (fun e he => free e (List.mem_cons_of_mem _ he))]

theorem EventsRel.eq_of_closureFree_right {source rows bs as} (h : EventsRel source rows bs as)
    (free : ∀ e ∈ as, eventClosureFree e = true) : bs = as := by
  induction h with
  | nil => rfl
  | cons head _ ih =>
      rw [head.eq_of_closureFree_right (free _ (by simp)), ih (fun e he => free e (List.mem_cons_of_mem _ he))]

theorem EventsRel.targets {source rows bs as} (h : EventsRel source rows bs as) :
    bs.map Event.targets = as.map Event.targets := by
  induction h with
  | nil => rfl
  | cons head _ ih => simp only [List.map_cons, head.targets, ih]

theorem EventsRel.covered {source rows bs as} (h : EventsRel source rows bs as)
    {B D : Builtins} {Γ : Ctx} {Φ : List Pred} {ε : Eff}
    (coverage : ∀ e : Event, e.Covered B Γ Φ ε ↔ e.Covered D Γ Φ ε) :
    (∀ e ∈ bs, e.Covered B Γ Φ ε) ↔ (∀ e ∈ as, e.Covered D Γ Φ ε) := by
  induction h with
  | nil => simp
  | cons head _ ih =>
      simp only [List.forall_mem_cons]
      exact and_congr ((head.covered B Γ Φ ε).trans (coverage _)) ih

end
end Benitoite.Release.Refinement.Surface.PredicateSimulation
