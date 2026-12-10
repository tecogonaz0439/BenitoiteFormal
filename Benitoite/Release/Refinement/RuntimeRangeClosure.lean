import Benitoite.Release.Refinement.Adequate
import Benitoite.Release.Refinement.RangeSourceProperties
import Benitoite.Release.Refinement.RangeScopeAlgebra

/-! # 範囲の具体化による実行時コードの閉性と保持値の由来の保存

実行時の保持値を許す `ClosedAt` と `Adequate` を直接移す。保持閉包、検査済みの要求と
snapshot は `mapRangesN` が固定するため、その入力条件をそのまま使う。
-/
namespace Benitoite.Release.Refinement
noncomputable section

private theorem runtime_types_closed {n m nt nv : Nat} {as : List Ty} {ρ : Nat → RangeIx}
    (h : ∀ a ∈ as, a.WF n nt nv) (hρ : RangeMapOk n m ρ) :
    ∀ a ∈ as.map (Ty.mapRanges ρ), a.WF m nt nv := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact Ty.rawMapRanges_norm_wf b (h b hb) (fun _ hi => hρ.wf_mapIx hi)

private theorem runtime_rows_closed {n m nt nv : Nat} {es : List Eff} {ρ : Nat → RangeIx}
    (h : ∀ e ∈ es, Eff.WF n nt nv e ∧ e.Canonical) (hρ : RangeMapOk n m ρ) :
    ∀ e ∈ es.map (Eff.mapRanges ρ), Eff.WF m nt nv e ∧ e.Canonical := by
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact ⟨Eff.rawMapRanges_norm_wf f (h f hf).1 (fun _ hi => hρ.wf_mapIx hi),Eff.norm_idem _⟩

private theorem runtime_arguments_closed {n m : Nat} {args : List RangeIx} {ρ : Nat → RangeIx}
    (h : ∀ ix ∈ args, ix.WF n ∧ ∀ r, ix = .fixed r → r.WF)
    (hρ : RangeMapOk n m ρ) :
    ∀ ix ∈ args.map (mapIx ρ), ix.WF m ∧ ∀ r, ix = .fixed r → r.WF := by
  intro ix hx
  obtain ⟨old,ho,rfl⟩ := List.mem_map.mp hx
  have hw := h old ho
  cases old with
  | fixed s => exact ⟨hw.1,fun r he => hw.2 r (by simpa only [Refinement.mapIx] using he)⟩
  | rvar i => exact ⟨(hρ i hw.1).1,fun r he => ((hρ i hw.1).2 r he).1⟩

private theorem runtime_builder_closed {n m nt nv : Nat} {k : BuilderKind} {ρ : Nat → RangeIx}
    (h : match k with | .list a => a.WF n nt nv | _ => True) (hρ : RangeMapOk n m ρ) :
    match k.mapRangesN ρ with | .list a => a.WF m nt nv | _ => True := by
  cases k with
  | string | bytes => trivial
  | list a => exact Ty.rawMapRanges_norm_wf a h (fun _ hi => hρ.wf_mapIx hi)

private theorem runtime_tel_binders (t : Tel) (ρ : Nat → RangeIx) :
    telBinders (Tel.mapRanges ρ t) = telBinders t := by
  cases t with
  | done a e => rfl
  | param name a t =>
    simp only [Tel.mapRanges,Tel.rawMapRanges,Tel.norm,telBinders]
    exact congrArg (· + 1) (runtime_tel_binders t ρ)

mutual
  theorem Val.ClosedAt.mapRangesN_of {n m nt nv : Nat} {v : Val} {ρ : Nat → RangeIx}
      (h : v.ClosedAt nt nv n) (hρ : RangeMapOk n m ρ) :
      (v.mapRangesN ρ).ClosedAt nt nv m := by
    cases v with
    | var i => exact h
    | const c | loc c | bytesV c | checked c | pathBases c | scopePattern c | atError c => trivial
    | closure t q => exact h
    | checkedAt r snapshot target req => cases req <;> exact h
    | checkedRequest t req => exact h
    | fnRef f ts es rs | prim f ts es rs =>
      exact ⟨runtime_types_closed h.1 hρ,runtime_rows_closed h.2.1 hρ,runtime_arguments_closed h.2.2 hρ⟩
    | externalRef f ts | externalHandle f ts => exact runtime_types_closed h hρ
    | lam ns ps body =>
      exact ⟨⟨by simpa only [List.length_map] using h.1.1,h.1.2⟩,
        runtime_types_closed h.2.1 hρ,by simpa only [List.length_map] using h.2.2.mapRangesN_of hρ⟩
    | dependentLam t body =>
      exact ⟨Tel.rawMapRanges_norm_wf t h.1 (fun _ hi => hρ.wf_mapIx hi),
        by simpa only [runtime_tel_binders] using h.2.mapRangesN_of hρ⟩
    | con c ts vs => exact ⟨runtime_types_closed h.1 hρ,h.2.mapRangesListN_of hρ⟩
    | dict c ts vs rs => exact ⟨runtime_types_closed h.1 hρ,h.2.1.mapRangesListN_of hρ,runtime_arguments_closed h.2.2 hρ⟩
    | list vs | setV vs => exact h.mapRangesListN_of hρ
    | op o ts rs => exact ⟨runtime_types_closed h.1 hρ,runtime_arguments_closed h.2 hρ⟩
    | raise a e => exact ⟨Ty.rawMapRanges_norm_wf a h.1 (fun _ hi => hρ.wf_mapIx hi),
        Ty.rawMapRanges_norm_wf e h.2 (fun _ hi => hρ.wf_mapIx hi)⟩
    | mapV ks vs => exact ⟨h.1.mapRangesListN_of hρ,h.2.mapRangesListN_of hρ⟩
    | super v s => exact Val.ClosedAt.mapRangesN_of (v := v) h hρ
  termination_by structural v

  theorem Val.ClosedList.mapRangesListN_of {n m nt nv : Nat} {vs : List Val} {ρ : Nat → RangeIx}
      (h : Val.ClosedList nt nv vs n) (hρ : RangeMapOk n m ρ) :
      Val.ClosedList nt nv (Val.mapRangesListN ρ vs) m := by
    cases vs with
    | nil => trivial
    | cons v vs => exact ⟨h.1.mapRangesN_of hρ,h.2.mapRangesListN_of hρ⟩
  termination_by structural vs

  theorem Comp.ClosedAt.mapRangesN_of {n m nt nv : Nat} {c : Comp} {ρ : Nat → RangeIx}
      (h : c.ClosedAt nt nv n) (hρ : RangeMapOk n m ρ) :
      (c.mapRangesN ρ).ClosedAt nt nv m := by
    cases c with
    | builderLet k body => exact ⟨runtime_builder_closed h.1 hρ,h.2.mapRangesN_of hρ⟩
    | builderOp k op ref args => exact ⟨runtime_builder_closed h.1 hρ,h.2.1,h.2.2.mapRangesListN_of hρ⟩
    | ret v | escape v => exact Val.ClosedAt.mapRangesN_of (v := v) h hρ
    | letIn a b => exact ⟨h.1.mapRangesN_of hρ,h.2.mapRangesN_of hρ⟩
    | app v vs => exact ⟨h.1.mapRangesN_of hρ,h.2.mapRangesListN_of hρ⟩
    | ite v a b => exact ⟨h.1.mapRangesN_of hρ,h.2.1.mapRangesN_of hρ,h.2.2.mapRangesN_of hρ⟩
    | «match» v arms => exact ⟨h.1.mapRangesN_of hρ,h.2.mapRangesListN_of hρ⟩
    | lazyC body => exact Comp.ClosedAt.mapRangesN_of (c := body) h hρ
    | use v a => exact ⟨h.1.mapRangesN_of hρ,h.2.mapRangesN_of hρ⟩
    | handle a cs => exact ⟨h.1.mapRangesN_of hρ,h.2.mapRangesListN_of hρ⟩
    | resume k v => exact ⟨h.1.mapRangesN_of hρ,h.2.mapRangesN_of hρ⟩
    | externalCall f ts vs => exact ⟨runtime_types_closed h.1 hρ,h.2.mapRangesListN_of hρ⟩
    | issuePathBases b => trivial
    | checkAt kind name sh bases pattern input index =>
      cases bases with
      | none => exact ⟨Ty.rawMapRanges_norm_wf _ h.1 (fun _ hi => hρ.wf_mapIx hi),hρ.wf_mapIx h.2.1,
          trivial,h.2.2.2.1.mapRangesN_of hρ,h.2.2.2.2.mapRangesN_of hρ⟩
      | some base => exact ⟨Ty.rawMapRanges_norm_wf _ h.1 (fun _ hi => hρ.wf_mapIx hi),hρ.wf_mapIx h.2.1,
          h.2.2.1.mapRangesN_of hρ,h.2.2.2.1.mapRangesN_of hρ,h.2.2.2.2.mapRangesN_of hρ⟩
    | meth d name ts es vs rs => exact ⟨h.1.mapRangesN_of hρ,runtime_types_closed h.2.1 hρ,
        runtime_rows_closed h.2.2.1 hρ,h.2.2.2.1.mapRangesListN_of hρ,runtime_arguments_closed h.2.2.2.2 hρ⟩
  termination_by structural c

  theorem Arm.ClosedList.mapRangesListN_of {n m nt nv : Nat} {arms : List Arm} {ρ : Nat → RangeIx}
      (h : Arm.ClosedList nt nv arms n) (hρ : RangeMapOk n m ρ) :
      Arm.ClosedList nt nv (Arm.mapRangesListN ρ arms) m := by
    cases arms with
    | nil => trivial
    | cons arm arms =>
      cases arm with
      | mk alts guard body =>
        cases guard with
        | none => exact ⟨trivial,h.2.1.mapRangesN_of hρ,h.2.2.mapRangesListN_of hρ⟩
        | some g => exact ⟨h.1.mapRangesN_of hρ,h.2.1.mapRangesN_of hρ,h.2.2.mapRangesListN_of hρ⟩
  termination_by structural arms

  theorem Clause.ClosedList.mapRangesListN_of {n m nt nv : Nat} {cs : List Clause} {ρ : Nat → RangeIx}
      (h : Clause.ClosedList nt nv cs n) (hρ : RangeMapOk n m ρ) :
      Clause.ClosedList nt nv (Clause.mapRangesListN ρ cs) m := by
    cases cs with
    | nil => trivial
    | cons c cs =>
      cases c with
      | mk op arity k body nrs => exact ⟨h.1.mapRangesN_of (hρ.lift nrs),h.2.mapRangesListN_of hρ⟩
      | fail error body => exact ⟨Ty.rawMapRanges_norm_wf _ h.1 (fun _ hi => hρ.wf_mapIx hi),
          h.2.1.mapRangesN_of hρ,h.2.2.mapRangesListN_of hρ⟩
  termination_by structural cs
end

theorem Val.ClosedAt.instR {nr nt nv : Nat} {v : Val} {rs : List RangeExpr}
    (h : v.ClosedAt nt nv nr) (hn : rs.length = nr)
    (hr : ∀ r ∈ rs, r.WF ∧ r.Canonical) : (v.instR rs).ClosedAt nt nv 0 := by
  subst nr
  cases rs with
  | nil => exact h
  | cons r rs => exact h.mapRangesN_of (RangeMapOk.of_rangeAt hr)

theorem Comp.ClosedAt.instR {nr nt nv : Nat} {c : Comp} {rs : List RangeExpr}
    (h : c.ClosedAt nt nv nr) (hn : rs.length = nr)
    (hr : ∀ r ∈ rs, r.WF ∧ r.Canonical) : (c.instR rs).ClosedAt nt nv 0 := by
  subst nr
  cases rs with
  | nil => exact h
  | cons r rs => exact h.mapRangesN_of (RangeMapOk.of_rangeAt hr)

mutual
  theorem Val.Adequate.mapRangesN {σ : PathEnv} {v : Val} (h : v.Adequate σ) (ρ : Nat → RangeIx) :
      (v.mapRangesN ρ).Adequate σ := by
    cases v with
    | lam ns ps body | dependentLam ns body => exact Comp.Adequate.mapRangesN (c := body) h ρ
    | con c ts vs | dict c ts vs _ => exact adequateVals_mapRangesListN (vs := vs) h ρ
    | list vs | setV vs => exact adequateVals_mapRangesListN (vs := vs) h ρ
    | mapV ks vs => exact ⟨adequateVals_mapRangesListN (vs := ks) h.1 ρ,adequateVals_mapRangesListN (vs := vs) h.2 ρ⟩
    | super v s => exact Val.Adequate.mapRangesN (v := v) h ρ
    | pathBases s | closure s q | checkedAt s snapshot t req | checkedRequest s req => exact h
    | var i | const i | loc i | bytesV i | checked i | scopePattern i | atError i | fnRef i ts es rs | prim i ts es rs | externalRef i ts | externalHandle i ts | op i ts rs | raise i e => trivial
  termination_by structural v

  theorem adequateVals_mapRangesListN {σ : PathEnv} {vs : List Val} (h : adequateVals σ vs)
      (ρ : Nat → RangeIx) : adequateVals σ (Val.mapRangesListN ρ vs) := by
    cases vs with
    | nil => trivial
    | cons v vs => exact ⟨h.1.mapRangesN ρ,adequateVals_mapRangesListN (vs := vs) h.2 ρ⟩
  termination_by structural vs

  theorem Comp.Adequate.mapRangesN {σ : PathEnv} {c : Comp} (h : c.Adequate σ) (ρ : Nat → RangeIx) :
      (c.mapRangesN ρ).Adequate σ := by
    cases c with
    | builderLet k body | lazyC body => exact Comp.Adequate.mapRangesN (c := body) h ρ
    | builderOp k op ref args | externalCall ref k args => exact adequateVals_mapRangesListN (vs := args) h ρ
    | ret v | escape v => exact Val.Adequate.mapRangesN (v := v) h ρ
    | letIn a b => exact ⟨h.1.mapRangesN ρ,h.2.mapRangesN ρ⟩
    | app v vs | meth v name ts es vs rs => exact ⟨h.1.mapRangesN ρ,adequateVals_mapRangesListN (vs := vs) h.2 ρ⟩
    | ite v a b => exact ⟨h.1.mapRangesN ρ,h.2.1.mapRangesN ρ,h.2.2.mapRangesN ρ⟩
    | «match» v arms => exact ⟨h.1.mapRangesN ρ,adequateArms_mapRangesListN h.2 ρ⟩
    | use v a => exact ⟨h.1.mapRangesN ρ,h.2.mapRangesN ρ⟩
    | handle a cs => exact ⟨h.1.mapRangesN ρ,adequateClauses_mapRangesListN h.2 ρ⟩
    | resume k v => exact ⟨h.1.mapRangesN ρ,h.2.mapRangesN ρ⟩
    | issuePathBases b => trivial
    | checkAt kind name sh bases pattern input index =>
      cases bases with
      | none => exact ⟨trivial,h.2.1.mapRangesN ρ,h.2.2.mapRangesN ρ⟩
      | some base => exact ⟨h.1.mapRangesN ρ,h.2.1.mapRangesN ρ,h.2.2.mapRangesN ρ⟩
  termination_by structural c

  theorem adequateArms_mapRangesListN {σ : PathEnv} {arms : List Arm} (h : adequateArms σ arms)
      (ρ : Nat → RangeIx) : adequateArms σ (Arm.mapRangesListN ρ arms) := by
    cases arms with
    | nil => trivial
    | cons arm arms =>
      cases arm with
      | mk alts guard body =>
        cases guard with
        | none => exact ⟨trivial,h.2.1.mapRangesN ρ,adequateArms_mapRangesListN h.2.2 ρ⟩
        | some g => exact ⟨h.1.mapRangesN ρ,h.2.1.mapRangesN ρ,adequateArms_mapRangesListN h.2.2 ρ⟩
  termination_by structural arms

  theorem adequateClauses_mapRangesListN {σ : PathEnv} {cs : List Clause} (h : adequateClauses σ cs)
      (ρ : Nat → RangeIx) : adequateClauses σ (Clause.mapRangesListN ρ cs) := by
    cases cs with
    | nil => trivial
    | cons c cs =>
      cases c with
      | mk op arity k body nrs => exact ⟨h.1.mapRangesN (liftRanges nrs ρ),adequateClauses_mapRangesListN h.2 ρ⟩
      | fail error body => exact ⟨h.1.mapRangesN ρ,adequateClauses_mapRangesListN h.2 ρ⟩
  termination_by structural cs
end

theorem Val.Adequate.instR {σ : PathEnv} {v : Val} (h : v.Adequate σ) (rs : List RangeExpr) :
    (v.instR rs).Adequate σ := by
  cases rs with
  | nil => exact h
  | cons r rs => exact h.mapRangesN _

theorem Comp.Adequate.instR {σ : PathEnv} {c : Comp} (h : c.Adequate σ) (rs : List RangeExpr) :
    (c.instR rs).Adequate σ := by
  cases rs with
  | nil => exact h
  | cons r rs => exact h.mapRangesN _

/-! ## 行の原子を含む範囲上限の保存 -/

private theorem runtime_range_ix {n m : Nat} {ρ : Nat → RangeIx}
    (hρ : ∀ i, i < n → (ρ i).Bound m) {ix : RangeIx} (h : ix.Bound n) :
    (mapIx ρ ix).Bound m := by
  cases ix with
  | fixed r => trivial
  | rvar i => exact hρ i h

private theorem runtime_range_lift {n m : Nat} {ρ : Nat → RangeIx}
    (hρ : ∀ i, i < n → (ρ i).Bound m) (k : Nat) :
    ∀ i, i < n + k → (liftRanges k ρ i).Bound (m + k) := by
  induction k with
  | zero => simpa only [Nat.add_zero,liftRanges_zero] using hρ
  | succ k ih =>
    intro i hi
    cases i with
    | zero => simp only [liftRanges,RangeIx.Bound]; omega
    | succ i =>
      have hw := ih i (by omega)
      simp only [liftRanges]
      cases he : liftRanges k ρ i with
      | fixed r => trivial
      | rvar j =>
        rw [he] at hw
        simp only [Refinement.mapIx,RangeIx.Bound] at hw ⊢
        omega

mutual
  private theorem runtime_raw_type_ranges {n m : Nat} {ρ : Nat → RangeIx} (a : Ty)
      (h : a.RangesScoped n) (hρ : ∀ i, i < n → (ρ i).Bound m) :
      (a.rawMapRanges ρ).RangesScoped m := by
    cases a <;> simp only [Ty.RangesScoped] at h <;> simp only [Ty.rawMapRanges,Ty.RangesScoped]
    all_goals first
      | trivial
      | exact runtime_range_ix hρ h
      | exact runtime_raw_type_ranges _ h hρ
      | exact runtime_raw_types_ranges _ h hρ
      | exact runtime_raw_tel_ranges _ h hρ
      | skip
    case fn ns ps r e => exact ⟨runtime_raw_types_ranges _ h.1 hρ,
      runtime_raw_type_ranges _ h.2.1 hρ,runtime_raw_row_ranges _ h.2.2 hρ⟩
    case cont a b e => exact ⟨runtime_raw_type_ranges _ h.1 hρ,
      runtime_raw_type_ranges _ h.2.1 hρ,runtime_raw_row_ranges _ h.2.2 hρ⟩
    case map a b => exact ⟨runtime_raw_type_ranges _ h.1 hρ,runtime_raw_type_ranges _ h.2 hρ⟩

  private theorem runtime_raw_types_ranges {n m : Nat} {ρ : Nat → RangeIx} (as : List Ty)
      (h : rangesScopedTypes n as) (hρ : ∀ i, i < n → (ρ i).Bound m) :
      rangesScopedTypes m (mapRangesTys ρ as) := by
    cases as with
    | nil => trivial
    | cons a as => exact ⟨runtime_raw_type_ranges _ h.1 hρ,runtime_raw_types_ranges _ h.2 hρ⟩

  private theorem runtime_raw_row_ranges {n m : Nat} {ρ : Nat → RangeIx} (e : Eff)
      (h : e.RangesScoped n) (hρ : ∀ i, i < n → (ρ i).Bound m) :
      (e.rawMapRanges ρ).RangesScoped m := by
    cases e with
    | mk atoms fs =>
      refine ⟨?_,runtime_raw_types_ranges _ h.2 hρ⟩
      intro name ix hx
      obtain ⟨atom,ha,he⟩ := (mapRangeAtoms_spec _ _ _).mp hx
      cases atom with
      | rho i => cases he
      | name l old =>
        simp only [mapAtomRanges,Atom.name.injEq] at he
        obtain ⟨rfl,rfl⟩ := he
        exact runtime_range_ix hρ (h.1 l old ha)

  private theorem runtime_raw_tel_ranges {n m : Nat} {ρ : Nat → RangeIx} (t : Tel)
      (h : t.RangesScoped n) (hρ : ∀ i, i < n → (ρ i).Bound m) :
      (t.rawMapRanges ρ).RangesScoped m := by
    cases t with
    | done a e => exact ⟨runtime_raw_type_ranges _ h.1 hρ,runtime_raw_row_ranges _ h.2 hρ⟩
    | param name a t => exact ⟨runtime_raw_type_ranges _ h.1 hρ,runtime_raw_tel_ranges _ h.2 hρ⟩
end

private theorem runtime_type_ranges {n m : Nat} {ρ : Nat → RangeIx} {a : Ty}
    (h : a.RangesScoped n) (hρ : ∀ i, i < n → (ρ i).Bound m) :
    (a.mapRanges ρ).RangesScoped m :=
  Ty.norm_rangesScoped _ (runtime_raw_type_ranges a h hρ)

private theorem runtime_types_ranges {n m : Nat} {ρ : Nat → RangeIx} {as : List Ty}
    (h : ∀ a ∈ as, a.RangesScoped n) (hρ : ∀ i, i < n → (ρ i).Bound m) :
    ∀ a ∈ as.map (Ty.mapRanges ρ), a.RangesScoped m := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact runtime_type_ranges (h b hb) hρ

private theorem runtime_rows_ranges {n m : Nat} {ρ : Nat → RangeIx} {es : List Eff}
    (h : ∀ e ∈ es, e.RangesScoped n) (hρ : ∀ i, i < n → (ρ i).Bound m) :
    ∀ e ∈ es.map (Eff.mapRanges ρ), e.RangesScoped m := by
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact Eff.norm_rangesScoped _ (runtime_raw_row_ranges f (h f hf) hρ)

private theorem runtime_arguments_ranges {n m : Nat} {ρ : Nat → RangeIx} {rs : List RangeIx}
    (h : ∀ ix ∈ rs, ix.Bound n) (hρ : ∀ i, i < n → (ρ i).Bound m) :
    ∀ ix ∈ rs.map (mapIx ρ), ix.Bound m := by
  intro ix hi
  obtain ⟨old,ho,rfl⟩ := List.mem_map.mp hi
  exact runtime_range_ix hρ (h old ho)

private theorem runtime_builder_ranges {n m : Nat} {ρ : Nat → RangeIx} {k : BuilderKind}
    (h : k.RangesScoped n) (hρ : ∀ i, i < n → (ρ i).Bound m) :
    (k.mapRangesN ρ).RangesScoped m := by
  cases k with
  | string | bytes => trivial
  | list a => exact runtime_type_ranges h hρ

mutual
  theorem Val.RangesScoped.mapRangesN_of {n m : Nat} {v : Val} {ρ : Nat → RangeIx}
      (h : v.RangesScoped n) (hρ : ∀ i, i < n → (ρ i).Bound m) :
      (v.mapRangesN ρ).RangesScoped m := by
    cases v with
    | var i | const i | loc i | bytesV i | checked i | pathBases i | scopePattern i | atError i => trivial
    | closure t q => exact h
    | checkedAt r snapshot target req => cases req <;> exact h
    | checkedRequest t req => exact h
    | fnRef f ts es rs | prim f ts es rs =>
      exact ⟨runtime_types_ranges h.1 hρ,runtime_rows_ranges h.2.1 hρ,runtime_arguments_ranges h.2.2 hρ⟩
    | externalRef f ts | externalHandle f ts => exact runtime_types_ranges h hρ
    | lam ns ps body => exact ⟨runtime_types_ranges h.1 hρ,h.2.mapRangesN_of hρ⟩
    | dependentLam t body => exact ⟨Tel.norm_rangesScoped _ (runtime_raw_tel_ranges _ h.1 hρ),h.2.mapRangesN_of hρ⟩
    | con c ts vs => exact ⟨runtime_types_ranges h.1 hρ,h.2.mapRangesListN_of hρ⟩
    | dict c ts vs rs => exact ⟨runtime_types_ranges h.1 hρ,h.2.1.mapRangesListN_of hρ,runtime_arguments_ranges h.2.2 hρ⟩
    | list vs | setV vs => exact h.mapRangesListN_of hρ
    | op o ts rs => exact ⟨runtime_types_ranges h.1 hρ,runtime_arguments_ranges h.2 hρ⟩
    | raise a e => exact ⟨runtime_type_ranges h.1 hρ,runtime_type_ranges h.2 hρ⟩
    | mapV ks vs => exact ⟨h.1.mapRangesListN_of hρ,h.2.mapRangesListN_of hρ⟩
    | super v s => exact Val.RangesScoped.mapRangesN_of (v := v) h hρ
  termination_by structural v

  theorem Val.RangesScopedList.mapRangesListN_of {n m : Nat} {vs : List Val} {ρ : Nat → RangeIx}
      (h : Val.RangesScopedList n vs) (hρ : ∀ i, i < n → (ρ i).Bound m) :
      Val.RangesScopedList m (Val.mapRangesListN ρ vs) := by
    cases vs with
    | nil => trivial
    | cons v vs => exact ⟨h.1.mapRangesN_of hρ,h.2.mapRangesListN_of hρ⟩
  termination_by structural vs

  theorem Comp.RangesScoped.mapRangesN_of {n m : Nat} {c : Comp} {ρ : Nat → RangeIx}
      (h : c.RangesScoped n) (hρ : ∀ i, i < n → (ρ i).Bound m) :
      (c.mapRangesN ρ).RangesScoped m := by
    cases c with
    | builderLet k body => exact ⟨runtime_builder_ranges h.1 hρ,h.2.mapRangesN_of hρ⟩
    | builderOp k op ref args => exact ⟨runtime_builder_ranges h.1 hρ,h.2.mapRangesListN_of hρ⟩
    | ret v | escape v => exact Val.RangesScoped.mapRangesN_of (v := v) h hρ
    | letIn a b => exact ⟨h.1.mapRangesN_of hρ,h.2.mapRangesN_of hρ⟩
    | app v vs => exact ⟨h.1.mapRangesN_of hρ,h.2.mapRangesListN_of hρ⟩
    | ite v a b => exact ⟨h.1.mapRangesN_of hρ,h.2.1.mapRangesN_of hρ,h.2.2.mapRangesN_of hρ⟩
    | «match» v arms => exact ⟨h.1.mapRangesN_of hρ,h.2.mapRangesListN_of hρ⟩
    | lazyC body => exact Comp.RangesScoped.mapRangesN_of (c := body) h hρ
    | use v a => exact ⟨h.1.mapRangesN_of hρ,h.2.mapRangesN_of hρ⟩
    | handle a cs => exact ⟨h.1.mapRangesN_of hρ,h.2.mapRangesListN_of hρ⟩
    | resume k v => exact ⟨h.1.mapRangesN_of hρ,h.2.mapRangesN_of hρ⟩
    | externalCall f ts vs => exact ⟨runtime_types_ranges h.1 hρ,h.2.mapRangesListN_of hρ⟩
    | issuePathBases b => trivial
    | checkAt kind name sh bases pattern input index =>
      cases bases with
      | none => exact ⟨runtime_type_ranges h.1 hρ,runtime_range_ix hρ h.2.1,
          trivial,h.2.2.2.1.mapRangesN_of hρ,h.2.2.2.2.mapRangesN_of hρ⟩
      | some base => exact ⟨runtime_type_ranges h.1 hρ,runtime_range_ix hρ h.2.1,
          h.2.2.1.mapRangesN_of hρ,h.2.2.2.1.mapRangesN_of hρ,h.2.2.2.2.mapRangesN_of hρ⟩
    | meth d name ts es vs rs => exact ⟨h.1.mapRangesN_of hρ,runtime_types_ranges h.2.1 hρ,
        runtime_rows_ranges h.2.2.1 hρ,h.2.2.2.1.mapRangesListN_of hρ,runtime_arguments_ranges h.2.2.2.2 hρ⟩
  termination_by structural c

  theorem Arm.RangesScopedList.mapRangesListN_of {n m : Nat} {arms : List Arm} {ρ : Nat → RangeIx}
      (h : Arm.RangesScopedList n arms) (hρ : ∀ i, i < n → (ρ i).Bound m) :
      Arm.RangesScopedList m (Arm.mapRangesListN ρ arms) := by
    cases arms with
    | nil => trivial
    | cons arm arms =>
      cases arm with
      | mk alts guard body =>
        cases guard with
        | none => exact ⟨trivial,h.2.1.mapRangesN_of hρ,h.2.2.mapRangesListN_of hρ⟩
        | some g => exact ⟨h.1.mapRangesN_of hρ,h.2.1.mapRangesN_of hρ,h.2.2.mapRangesListN_of hρ⟩
  termination_by structural arms

  theorem Clause.RangesScopedList.mapRangesListN_of {n m : Nat} {cs : List Clause} {ρ : Nat → RangeIx}
      (h : Clause.RangesScopedList n cs) (hρ : ∀ i, i < n → (ρ i).Bound m) :
      Clause.RangesScopedList m (Clause.mapRangesListN ρ cs) := by
    cases cs with
    | nil => trivial
    | cons c cs =>
      cases c with
      | mk op arity k body nrs => exact ⟨h.1.mapRangesN_of (runtime_range_lift hρ nrs),h.2.mapRangesListN_of hρ⟩
      | fail error body => exact ⟨runtime_type_ranges h.1 hρ,h.2.1.mapRangesN_of hρ,h.2.2.mapRangesListN_of hρ⟩
  termination_by structural cs
end

private theorem runtime_rangeAt_wf (rs : List RangeExpr) :
    ∀ i, i < rs.length → (rangeAt 0 rs i).Bound 0 := by
  intro i hi
  simp [rangeAt,List.getElem?_eq_getElem hi,RangeIx.Bound]

theorem Val.RangesScoped.instR {nr : Nat} {v : Val} {rs : List RangeExpr}
    (h : v.RangesScoped nr) (hn : rs.length = nr) : (v.instR rs).RangesScoped 0 := by
  subst nr
  cases rs with
  | nil => exact h
  | cons r rs => exact h.mapRangesN_of (runtime_rangeAt_wf _)

theorem Comp.RangesScoped.instR {nr : Nat} {c : Comp} {rs : List RangeExpr}
    (h : c.RangesScoped nr) (hn : rs.length = nr) : (c.instR rs).RangesScoped 0 := by
  subst nr
  cases rs with
  | nil => exact h
  | cons r rs => exact h.mapRangesN_of (runtime_rangeAt_wf _)

end
end Benitoite.Release.Refinement
