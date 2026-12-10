import Benitoite.Release.RangeWF
import Benitoite.Release.Refinement.LegacyRangeAlgebra
import Benitoite.Release.Refinement.LegacyStateInputs
import Benitoite.Release.Refinement.RangeScopeBasic
import Benitoite.Release.Refinement.RangeScopeGround

/-! # 旧状態の閉じ方から得る埋め込みの範囲閉性

旧構文にも範囲変数があるので、型と行の注釈には旧 `VarsIn` の証拠を使う。
`checkedRequest` の要求値は旧 `VarsIn` が読まないため、既存の構造入力の
`groundVal` の証拠を使う。旧状態の入力には条件を足さない。
-/
namespace Benitoite.Release.Refinement
noncomputable section

private theorem legacy_type_vars_ranges {n : Nat} {pe : Nat → Prop}
    {a : Benitoite.Release.Ty} (h : a.VarsIn 0 n pe) :
    (embedTy a).RangesScoped 0 :=
  legacy_rangesTy_scoped a 0 ((Benitoite.Release.Ty.varsIn_iff_old 0 n pe a).mp h).2

private theorem legacy_types_vars_ranges {n : Nat} {pe : Nat → Prop}
    {ts : List Benitoite.Release.Ty} (h : Benitoite.Release.Ty.VarsInList 0 n pe ts) :
    ∀ a ∈ embedTys ts, a.RangesScoped 0 :=
  rangesScopedTypes_iff.mp (legacy_rangesTys_scoped ts 0
    ((Benitoite.Release.Ty.varsInList_iff_old 0 n pe ts).mp h).2)

private theorem legacy_rows_vars_ranges {n : Nat} {pe : Nat → Prop}
    {es : List Benitoite.Release.Eff} (h : Benitoite.Release.Eff.VarsInList 0 n pe es) :
    ∀ e ∈ es.map embedEff, e.RangesScoped 0 := by
  intro e he
  obtain ⟨old,ho,rfl⟩ := List.mem_map.mp he
  exact legacy_rangesEff_scoped old 0 ((Benitoite.Release.Eff.varsIn_iff_old 0 n pe old).mp
    (Benitoite.Release.Eff.VarsInList.iff.mp h old ho)).2

private theorem legacy_builder_vars_ranges {n : Nat} {pe : Nat → Prop}
    {k : Benitoite.Release.BuilderKind}
    (h : match k with | .list a => a.VarsIn 0 n pe | _ => True) :
    (embedBuilderKind k).RangesScoped 0 := by
  cases k with
  | string | bytes => trivial
  | list a => exact legacy_type_vars_ranges h

mutual
  theorem legacy_value_ranges {K P0 B0 B Δ} {n depth : Nat} {pe : Nat → Prop}
      (v : Benitoite.Release.Val) (h : v.VarsIn n pe depth)
      (input : LegacyValueInput K P0 B0 B Δ v) : (embedVal v).RangesScoped 0 := by
    cases v with
    | var _ | const _ | loc _ | bytesV _ | checked _ => trivial
    | fnRef f ts es =>
      exact ⟨legacy_types_vars_ranges h.1,legacy_rows_vars_ranges h.2,by simp⟩
    | prim b ts es rs =>
      refine ⟨legacy_types_vars_ranges h.1,legacy_rows_vars_ranges h.2,?_⟩
      intro ix hi
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hi
      trivial
    | lam ns ps body =>
      exact ⟨legacy_types_vars_ranges h.2.1,legacy_comp_ranges body h.2.2 input.2.2⟩
    | con c ts vs =>
      exact ⟨legacy_types_vars_ranges h.1,legacy_values_ranges vs h.2 input.2⟩
    | dict c ts vs =>
      exact ⟨legacy_types_vars_ranges h.1,legacy_values_ranges vs h.2 input.2,by simp⟩
    | list vs | setV vs => exact legacy_values_ranges vs h input
    | op o ts => exact ⟨legacy_types_vars_ranges h,by simp⟩
    | raise a e => exact ⟨legacy_type_vars_ranges h.1,legacy_type_vars_ranges h.2⟩
    | mapV ks vs =>
      exact ⟨legacy_values_ranges ks h.1 input.1,legacy_values_ranges vs h.2 input.2⟩
    | super v s => exact legacy_value_ranges v h input
    | checkedRequest target req =>
      change (embedVal req).RangesScoped 0
      exact groundVal_rangesScoped input.2.1

  theorem legacy_values_ranges {K P0 B0 B Δ} {n depth : Nat} {pe : Nat → Prop}
      (vs : List Benitoite.Release.Val) (h : Benitoite.Release.Val.VarsInList n pe vs depth)
      (input : LegacyValuesInput K P0 B0 B Δ vs) : Val.RangesScopedList 0 (embedVals vs) := by
    cases vs with
    | nil => trivial
    | cons v vs => exact ⟨legacy_value_ranges v h.1 input.1,legacy_values_ranges vs h.2 input.2⟩

  theorem legacy_comp_ranges {K P0 B0 B Δ} {n depth : Nat} {pe : Nat → Prop}
      (m : Benitoite.Release.Comp) (h : m.VarsIn n pe depth)
      (input : LegacyCompInput K P0 B0 B Δ m) : (embedComp m).RangesScoped 0 := by
    cases m with
    | builderLet k body =>
      exact ⟨legacy_builder_vars_ranges h.1,legacy_comp_ranges body h.2 input.2⟩
    | builderOp k op r vs =>
      exact ⟨legacy_builder_vars_ranges h.1,legacy_values_ranges vs h.2.2 input.2⟩
    | ret v | escape v => exact legacy_value_ranges v h input
    | letIn m n => exact ⟨legacy_comp_ranges m h.1 input.1,legacy_comp_ranges n h.2 input.2⟩
    | app v vs => exact ⟨legacy_value_ranges v h.1 input.1,legacy_values_ranges vs h.2 input.2⟩
    | ite v m n =>
      exact ⟨legacy_value_ranges v h.1 input.1,legacy_comp_ranges m h.2.1 input.2.1,
        legacy_comp_ranges n h.2.2 input.2.2⟩
    | «match» v arms =>
      exact ⟨legacy_value_ranges v h.1 input.1,legacy_arms_ranges arms h.2 input.2⟩
    | lazyC m => exact legacy_comp_ranges m h input
    | use v m => exact ⟨legacy_value_ranges v h.1 input.1,legacy_comp_ranges m h.2 input.2⟩
    | handle m cs => exact ⟨legacy_comp_ranges m h.1 input.1,legacy_clauses_ranges cs h.2 input.2⟩
    | resume k v => exact ⟨legacy_value_ranges k h.1 input.1,legacy_value_ranges v h.2 input.2⟩
    | meth v m ts es vs =>
      exact ⟨legacy_value_ranges v h.1 input.1,legacy_types_vars_ranges h.2.1,
        legacy_rows_vars_ranges h.2.2.1,legacy_values_ranges vs h.2.2.2 input.2.2.2,by simp⟩

  theorem legacy_arms_ranges {K P0 B0 B Δ} {n depth : Nat} {pe : Nat → Prop}
      (arms : List Benitoite.Release.Arm) (h : Benitoite.Release.Arm.VarsInList n pe arms depth)
      (input : LegacyArmsInput K P0 B0 B Δ arms) : Arm.RangesScopedList 0 (embedArms arms) := by
    cases arms with
    | nil => trivial
    | cons arm arms =>
      cases arm with
      | mk alts guard body =>
        cases guard with
        | none =>
          exact ⟨trivial,legacy_comp_ranges body h.1 input.2.1,legacy_arms_ranges arms h.2 input.2.2⟩
        | some g =>
          exact ⟨legacy_comp_ranges g h.1 input.1,legacy_comp_ranges body h.2.1 input.2.1,
            legacy_arms_ranges arms h.2.2 input.2.2⟩

  theorem legacy_clauses_ranges {K P0 B0 B Δ} {n depth : Nat} {pe : Nat → Prop}
      (cs : List Benitoite.Release.Clause) (h : Benitoite.Release.Clause.VarsInList n pe cs depth)
      (input : LegacyClausesInput K P0 B0 B Δ cs) : Clause.RangesScopedList 0 (embedClauses cs) := by
    cases cs with
    | nil => trivial
    | cons c cs =>
      cases c with
      | mk o arity k body =>
        obtain ⟨sg,lookup,hk,hn,sig,bodyInput⟩ := input.1
        exact ⟨legacy_comp_ranges body h.1 bodyInput,legacy_clauses_ranges cs h.2 input.2⟩
      | fail e body =>
        exact ⟨legacy_type_vars_ranges h.1,legacy_comp_ranges body h.2.1 input.2.1,
          legacy_clauses_ranges cs h.2.2 input.2.2⟩
end

theorem legacy_held_value_ranges {K P0 B0 B Δ} {n depth : Nat} {pe : Nat → Prop}
    (v : Benitoite.Release.Val) (h : v.VarsIn n pe depth)
    (input : LegacyValueInput K P0 B0 B Δ v) : (embedHeldVal v).RangesScoped 0 :=
  (legacy_value_ranges v h input).closeVal Capture.empty Capture.rangesClosed_empty_scope

private theorem legacy_cont_closed_tail {f : Benitoite.Release.Frame} {k : Benitoite.Release.Cont}
    (h : Benitoite.Release.Cont.Closed (f :: k)) : Benitoite.Release.Cont.Closed k :=
  fun g hg => h g (List.mem_cons_of_mem _ hg)

theorem legacy_cont_ranges {K P0 B0 B Ψ R e k a b out Re}
    {h : Benitoite.Release.ContTy P0 B0 Ψ R e k a b out Re}
    (input : LegacyContInput K P0 B0 B Ψ h) :
    Benitoite.Release.Cont.Closed k → (embedCont k).RangesClosed := by
  induction input with
  | empty reg => intro closed; exact Cont.rangesClosed_nil
  | letFrame reg code tail ih =>
    intro closed
    exact (ih (legacy_cont_closed_tail closed)).cons
      (Closure.pure_rangesClosed (legacy_comp_ranges _ (closed _ List.mem_cons_self) code.1.regular.2.1))
  | mark reg tail ih | update reg tail ih | drop reg tail ih =>
    intro closed
    exact (ih (legacy_cont_closed_tail closed)).cons True.intro
  | release reg value ground tail ih =>
    intro closed
    exact (ih (legacy_cont_closed_tail closed)).cons
      (legacy_value_ranges _ (closed _ List.mem_cons_self) value.regular.2.1)
  | handle reg code ordinary tail ih | handleFail reg code ordinary tail ih =>
    intro closed
    exact (ih (legacy_cont_closed_tail closed)).cons
      ⟨Capture.rangesClosed_empty_scope,
        legacy_clauses_ranges _ (closed _ List.mem_cons_self) code.regular.2.1⟩
  | guard reg code body tail ih =>
    intro closed
    have head := closed _ List.mem_cons_self
    exact (ih (legacy_cont_closed_tail closed)).cons
      ⟨legacy_held_value_ranges _ head.1 code.1.regular.2.1.1,Capture.rangesClosed_empty_scope,
        legacy_arms_ranges _ head.2.1 code.1.regular.2.1.2,
        Closure.pure_rangesClosed (legacy_comp_ranges _ head.2.2 body.1.regular.2.1)⟩
  | sub reg tail ih => exact ih

theorem legacy_cell_ranges {K P0 B0 B Ψ l c}
    (input : LegacyCellInput K P0 B0 B Ψ l c) (closed : Benitoite.Release.Cell.Closed c) :
    (embedCell c).RangesClosed := by
  cases c with
  | val v | done v =>
    obtain ⟨a,lookup,value,ground⟩ := input
    exact legacy_value_ranges v closed value.regular.2.1
  | thunk m =>
    obtain ⟨a,lookup,code⟩ := input
    exact Closure.pure_rangesClosed (legacy_comp_ranges m closed code.1.regular.2.1)
  | cont k =>
    obtain ⟨b,t,e,R,lookup,ends,R',e',h,cont⟩ := input
    exact legacy_cont_ranges cont closed
  | used => trivial
  | builder c =>
    obtain ⟨kind,lookup,old,kindInput,contents⟩ := input
    cases c with
    | string _ | bytes _ => trivial
    | list a vs => exact legacy_values_ranges vs closed.2 contents.1.regular.2.1

theorem legacy_store_ranges {K P0 B0 B Ψ μ}
    (input : LegacyStoreInput K P0 B0 B Ψ μ) (closed : Benitoite.Release.Store.Closed μ) :
    (embedStore μ).RangesClosed := by
  intro l c hc
  obtain ⟨old,ho,rfl⟩ := Option.map_eq_some_iff.mp hc
  exact legacy_cell_ranges (input.2.2 l old ho) (closed l old ho)

theorem legacy_state_ranges {K P0 B0 B Eb s}
    (input : LegacyStateInput K P0 B0 B Eb s) : (embedState s).RangesClosed := by
  cases s with
  | run m k μ =>
    obtain ⟨Ψ,R,a,b,e,e1,hk,store,code,sub,cont,closed,kclosed,μclosed⟩ := input
    exact ⟨Closure.pure_rangesClosed (legacy_comp_ranges m closed code.1.regular.2.1),
      legacy_cont_ranges cont kclosed,legacy_store_ranges store μclosed⟩
  | matchRun v arms next k μ =>
    obtain ⟨Ψ,R,a,b,e,e1,hk,store,code,sub,cont,closed,kclosed,μclosed,hprefix⟩ := input
    exact ⟨legacy_held_value_ranges v closed.1 code.1.regular.2.1.1,Capture.rangesClosed_empty_scope,
      legacy_arms_ranges arms closed.2 code.1.regular.2.1.2,
      legacy_cont_ranges cont kclosed,legacy_store_ranges store μclosed⟩
  | error rs k μ | exit n rs k μ =>
    obtain ⟨Ψ,R,a,b,e,hk,store,cont,kclosed,μclosed⟩ := input
    exact ⟨legacy_cont_ranges cont kclosed,legacy_store_ranges store μclosed⟩

end
end Benitoite.Release.Refinement
