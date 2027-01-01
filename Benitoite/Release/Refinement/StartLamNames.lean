import Benitoite.Release.Refinement.RangeSourceProperties
import Benitoite.Release.Refinement.RangeCommuteBase
import Benitoite.Release.Refinement.MainStatements

/-! # ラムダ名の整形式を外した閉じ方

閉じ方 `Comp.ClosedAt`（設計書 07-04「Scope of the formalization with refinements」）は、表層のラムダ `.lam ns ps body` に契約名の整形式
`NamesWF ns ps` を要求する。ここでは、その条件を外した閉じ方 `Comp.ClosedNoLamNames` を定め、型が付いた計算では
二つの閉じ方が一致することを示す。名前の整形式は各ラムダの `V_Lam` の前提が供給する。

外した閉じ方は、元の閉じ方が中を読むところをすべて同じ形で辿る。At の呼出しの起点・パターン・入力の値、実行時の閉包
`.closure` の本体、保持した要求の中のラムダも対象である。型付けの証拠から閉性を得られるところは、その証拠を使い、
外した閉じ方には条件を置かない。実行時の閉包の捕捉値の閉性は `CaptureOk` の Ground の前提から、実行時の入力の
望遠鏡の整形式は `Tel.RuntimeShape` から、保持した要求の閉性は `groundVal` の前提から得る。

型付けは局所参照を解決する前の計算に付き、開始の閉包の本体は解決した後の計算である。そこで、型付けからの証明は
任意の解決 `resolveLocals ρ` の後の計算について示す。解決は局所参照だけを置き換え、名前と閉じ方の他の条件を変えない。
-/
namespace Benitoite.Release.Refinement

private def localBoundNoNames (n : Nat) : LocalRef → Prop
  | .bound i => i < n
  | .loc _ => True
private def builderBoundNoNames (nr nt n : Nat) : BuilderKind → Prop
  | .list a => a.WF nr nt n
  | _ => True

mutual
  /-- 値の閉じ方から、表層のラムダの契約名の整形式を外したもの。型付けが閉性を与える実行時の閉包の捕捉値と入力の
  望遠鏡、保持した要求には条件を置かない。 -/
  def Val.ClosedNoLamNames (nt nv : Nat) (v : Val) (nr : Nat := 0) : Prop :=
    match v with
    | .var i => i < nv
    | .const _ | .loc _ | .bytesV _ | .checked _ | .pathBases _ | .scopePattern _ | .atError _ => True
    | .checkedAt _ _ _ _ => True
    | .fnRef _ ts es rs => (∀ a ∈ ts, a.WF nr nt nv) ∧
        (∀ e ∈ es, Eff.WF nr nt nv e ∧ e.Canonical) ∧ (∀ ix ∈ rs, ix.WF nr ∧ ∀ r, ix = .fixed r → r.WF)
    | .prim _ ts es rs => (∀ a ∈ ts, a.WF nr nt nv) ∧
        (∀ e ∈ es, Eff.WF nr nt nv e ∧ e.Canonical) ∧ (∀ ix ∈ rs, ix.WF nr ∧ ∀ r, ix = .fixed r → r.WF)
    | .externalRef _ ts | .externalHandle _ ts => ∀ a ∈ ts, a.WF nr nt nv
    | .lam _ ps body => (∀ a ∈ ps, a.WF nr nt nv) ∧ Comp.ClosedNoLamNames nt (nv + ps.length) body nr
    | .dependentLam t body => Tel.WF nr nt nv t ∧ Comp.ClosedNoLamNames nt (nv + telBinders t) body nr
    | .closure t q => Closure.ClosedNoLamNames (telBinders t) q
    | .con _ ts vs => (∀ a ∈ ts, a.WF nr nt nv) ∧ Val.ClosedNoLamNamesList nt nv vs nr
    | .dict _ ts vs rs => (∀ a ∈ ts, a.WF nr nt nv) ∧ Val.ClosedNoLamNamesList nt nv vs nr ∧
        (∀ ix ∈ rs, ix.WF nr ∧ ∀ r, ix = .fixed r → r.WF)
    | .list vs | .setV vs => Val.ClosedNoLamNamesList nt nv vs nr
    | .op _ ts rs => (∀ a ∈ ts, a.WF nr nt nv) ∧ (∀ ix ∈ rs, ix.WF nr ∧ ∀ r, ix = .fixed r → r.WF)
    | .raise a e => a.WF nr nt nv ∧ e.WF nr nt nv
    | .mapV ks vs => Val.ClosedNoLamNamesList nt nv ks nr ∧ Val.ClosedNoLamNamesList nt nv vs nr
    | .super v _ => v.ClosedNoLamNames nt nv nr
    | .checkedRequest _ _ => True
  def Val.ClosedNoLamNamesList (nt nv : Nat) (vs : List Val) (nr : Nat := 0) : Prop :=
    match vs with
    | [] => True
    | v :: vs => v.ClosedNoLamNames nt nv nr ∧ Val.ClosedNoLamNamesList nt nv vs nr
  /-- 計算の閉じ方から、表層のラムダの契約名の整形式を外したもの。 -/
  def Comp.ClosedNoLamNames (nt nv : Nat) (m : Comp) (nr : Nat := 0) : Prop :=
    match m with
    | .builderLet b m => builderBoundNoNames nr nt nv b ∧ m.ClosedNoLamNames nt (nv+1) nr
    | .builderOp b _ r vs => builderBoundNoNames nr nt nv b ∧ localBoundNoNames nv r ∧
        Val.ClosedNoLamNamesList nt nv vs nr
    | .ret v | .escape v => v.ClosedNoLamNames nt nv nr
    | .letIn m n => m.ClosedNoLamNames nt nv nr ∧ n.ClosedNoLamNames nt (nv+1) nr
    | .app v vs => v.ClosedNoLamNames nt nv nr ∧ Val.ClosedNoLamNamesList nt nv vs nr
    | .ite v m n => v.ClosedNoLamNames nt nv nr ∧ m.ClosedNoLamNames nt nv nr ∧ n.ClosedNoLamNames nt nv nr
    | .match v arms => v.ClosedNoLamNames nt nv nr ∧ Arm.ClosedNoLamNamesList nt nv arms nr
    | .lazyC m => m.ClosedNoLamNames nt nv nr
    | .use v m => v.ClosedNoLamNames nt nv nr ∧ m.ClosedNoLamNames nt nv nr
    | .handle m cs => m.ClosedNoLamNames nt nv nr ∧ Clause.ClosedNoLamNamesList nt nv cs nr
    | .resume k v => k.ClosedNoLamNames nt nv nr ∧ v.ClosedNoLamNames nt nv nr
    | .meth v _ ts es vs rs => v.ClosedNoLamNames nt nv nr ∧ (∀ a ∈ ts, a.WF nr nt nv) ∧
        (∀ e ∈ es, Eff.WF nr nt nv e ∧ e.Canonical) ∧ Val.ClosedNoLamNamesList nt nv vs nr ∧
        (∀ ix ∈ rs, ix.WF nr ∧ ∀ r, ix = .fixed r → r.WF)
    | .issuePathBases _ => True
    | .checkAt _ _ shape bases p v ix => shape.errorType.WF nr nt nv ∧ ix.WF nr ∧
        (match bases with | none => True | some b => b.ClosedNoLamNames nt nv nr) ∧
        p.ClosedNoLamNames nt nv nr ∧ v.ClosedNoLamNames nt nv nr
    | .externalCall _ ts vs => (∀ a ∈ ts, a.WF nr nt nv) ∧ Val.ClosedNoLamNamesList nt nv vs nr
  def Arm.ClosedNoLamNamesList (nt nv : Nat) (arms : List Arm) (nr : Nat := 0) : Prop :=
    match arms with
    | [] => True
    | .mk alts guard body :: arms =>
        (match guard with
          | none => True
          | some g => g.ClosedNoLamNames nt (nv + Benitoite.Release.Arm.bindersOf alts) nr) ∧
        body.ClosedNoLamNames nt (nv + Benitoite.Release.Arm.bindersOf alts) nr ∧
        Arm.ClosedNoLamNamesList nt nv arms nr
  def Clause.ClosedNoLamNamesList (nt nv : Nat) (cs : List Clause) (nr : Nat := 0) : Prop :=
    match cs with
    | [] => True
    | .mk _ arity ntys body nranges :: cs => body.ClosedNoLamNames (nt+ntys) (nv+arity+1) (nr+nranges) ∧
        Clause.ClosedNoLamNamesList nt nv cs nr
    | .fail e body :: cs => e.WF nr nt nv ∧ body.ClosedNoLamNames (nt+1) (nv+2) nr ∧
        Clause.ClosedNoLamNamesList nt nv cs nr
  /-- 閉包の閉じ方から、表層のラムダの契約名の整形式を外したもの。捕捉値の閉性は条件にしない。 -/
  def Closure.ClosedNoLamNames (inputs : Nat) : Closure → Prop
    | .mk cap m => m.ClosedNoLamNames 0 (cap.values.length + inputs)
end

/-! ## 範囲写像と、ラムダ名を除いた閉性 -/

private theorem telBinders_ranges (t : Tel) (ξ : Nat → RangeIx) :
    telBinders (Tel.mapRanges ξ t) = telBinders t := by
  cases t with
  | done a e => rfl
  | param n a t =>
    simp only [Tel.mapRanges,Tel.rawMapRanges,Tel.norm,telBinders]
    exact congrArg (· + 1) (telBinders_ranges t ξ)

private theorem types_wf_ranges {n m nt nv : Nat} (as : List Ty) (ξ : Nat → RangeIx)
    (h : ∀ a ∈ as, a.WF n nt nv) (hξ : RangeMapOk n m ξ) :
    ∀ a ∈ as.map (Ty.mapRanges ξ), a.WF m nt nv := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact Ty.rawMapRanges_norm_wf b (h b hb) (fun _ hi => hξ.wf_mapIx hi)

private theorem rows_wf_ranges {n m nt nv : Nat} (es : List Eff) (ξ : Nat → RangeIx)
    (h : ∀ e ∈ es, e.WF n nt nv ∧ e.Canonical) (hξ : RangeMapOk n m ξ) :
    ∀ e ∈ es.map (Eff.mapRanges ξ), e.WF m nt nv ∧ e.Canonical := by
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact ⟨Eff.rawMapRanges_norm_wf f (h f hf).1 (fun _ hi => hξ.wf_mapIx hi),Eff.norm_idem _⟩

private theorem indices_wf_ranges {n m : Nat} (rs : List RangeIx) (ξ : Nat → RangeIx)
    (h : ∀ ix ∈ rs, ix.WF n ∧ ∀ r, ix = .fixed r → r.WF) (hξ : RangeMapOk n m ξ) :
    ∀ ix ∈ rs.map (mapIx ξ), ix.WF m ∧ ∀ r, ix = .fixed r → r.WF := by
  intro ix hi
  obtain ⟨jx,hj,rfl⟩ := List.mem_map.mp hi
  cases jx with
  | fixed r => exact ⟨(h _ hj).1,(h _ hj).2⟩
  | rvar i =>
    exact ⟨(hξ i (h _ hj).1).1,fun r hr => ((hξ i (h _ hj).1).2 r hr).1⟩

private theorem builderNoNames_ranges {n m nt nv : Nat} (k : BuilderKind) (ξ : Nat → RangeIx)
    (h : builderBoundNoNames n nt nv k) (hξ : RangeMapOk n m ξ) :
    builderBoundNoNames m nt nv (k.mapRangesN ξ) := by
  cases k with
  | string | bytes => trivial
  | list a => exact Ty.rawMapRanges_norm_wf a h (fun _ hi => hξ.wf_mapIx hi)

mutual
  theorem Val.ClosedNoLamNames.mapRangesN {n m nt nv : Nat} (v : Val) (ξ : Nat → RangeIx)
      (h : v.ClosedNoLamNames nt nv n) (hξ : RangeMapOk n m ξ) :
      (v.mapRangesN ξ).ClosedNoLamNames nt nv m := by
    cases v <;> simp only [Val.ClosedNoLamNames] at h <;>
      simp only [Val.mapRangesN,Val.ClosedNoLamNames]
    all_goals first
      | exact h
      | trivial
      | exact types_wf_ranges _ ξ h hξ
      | exact ⟨types_wf_ranges _ ξ h.1 hξ,rows_wf_ranges _ ξ h.2.1 hξ,indices_wf_ranges _ ξ h.2.2 hξ⟩
      | exact ⟨types_wf_ranges _ ξ h.1 hξ,by simpa only [List.length_map] using Comp.ClosedNoLamNames.mapRangesN _ ξ h.2 hξ⟩
      | exact ⟨Tel.rawMapRanges_norm_wf _ h.1 (fun _ hi => hξ.wf_mapIx hi),by
          simpa only [telBinders_ranges] using Comp.ClosedNoLamNames.mapRangesN _ ξ h.2 hξ⟩
      | exact ⟨types_wf_ranges _ ξ h.1 hξ,Val.closedNoLamNamesList_mapRangesN _ ξ h.2 hξ⟩
      | exact ⟨types_wf_ranges _ ξ h.1 hξ,Val.closedNoLamNamesList_mapRangesN _ ξ h.2.1 hξ,indices_wf_ranges _ ξ h.2.2 hξ⟩
      | exact Val.closedNoLamNamesList_mapRangesN _ ξ h hξ
      | exact ⟨types_wf_ranges _ ξ h.1 hξ,indices_wf_ranges _ ξ h.2 hξ⟩
      | exact ⟨Ty.rawMapRanges_norm_wf _ h.1 (fun _ hi => hξ.wf_mapIx hi),Ty.rawMapRanges_norm_wf _ h.2 (fun _ hi => hξ.wf_mapIx hi)⟩
      | exact ⟨Val.closedNoLamNamesList_mapRangesN _ ξ h.1 hξ,Val.closedNoLamNamesList_mapRangesN _ ξ h.2 hξ⟩
      | exact Val.ClosedNoLamNames.mapRangesN _ ξ h hξ
  termination_by structural v

  theorem Val.closedNoLamNamesList_mapRangesN {n m nt nv : Nat} (vs : List Val) (ξ : Nat → RangeIx)
      (h : Val.ClosedNoLamNamesList nt nv vs n) (hξ : RangeMapOk n m ξ) :
      Val.ClosedNoLamNamesList nt nv (Val.mapRangesListN ξ vs) m := by
    cases vs with
    | nil => trivial
    | cons v vs => exact ⟨Val.ClosedNoLamNames.mapRangesN v ξ h.1 hξ,Val.closedNoLamNamesList_mapRangesN vs ξ h.2 hξ⟩
  termination_by structural vs

  theorem Comp.ClosedNoLamNames.mapRangesN {n m nt nv : Nat} (c : Comp) (ξ : Nat → RangeIx)
      (h : c.ClosedNoLamNames nt nv n) (hξ : RangeMapOk n m ξ) :
      (c.mapRangesN ξ).ClosedNoLamNames nt nv m := by
    cases c
    case checkAt k o sh bs p v ix =>
      cases bs <;> simp only [Comp.ClosedNoLamNames,Comp.mapRangesN] at h ⊢
      all_goals exact ⟨Ty.rawMapRanges_norm_wf _ h.1 (fun _ hi => hξ.wf_mapIx hi),hξ.wf_mapIx h.2.1,
        by first | trivial | exact Val.ClosedNoLamNames.mapRangesN _ ξ h.2.2.1 hξ,
        Val.ClosedNoLamNames.mapRangesN _ ξ h.2.2.2.1 hξ,Val.ClosedNoLamNames.mapRangesN _ ξ h.2.2.2.2 hξ⟩
    all_goals simp only [Comp.ClosedNoLamNames] at h
    all_goals simp only [Comp.mapRangesN,Comp.ClosedNoLamNames]
    all_goals first
      | trivial
      | exact Val.ClosedNoLamNames.mapRangesN _ ξ h hξ
      | exact Comp.ClosedNoLamNames.mapRangesN _ ξ h hξ
      | exact ⟨builderNoNames_ranges _ ξ h.1 hξ,Comp.ClosedNoLamNames.mapRangesN _ ξ h.2 hξ⟩
      | exact ⟨builderNoNames_ranges _ ξ h.1 hξ,h.2.1,Val.closedNoLamNamesList_mapRangesN _ ξ h.2.2 hξ⟩
      | exact ⟨Comp.ClosedNoLamNames.mapRangesN _ ξ h.1 hξ,Comp.ClosedNoLamNames.mapRangesN _ ξ h.2 hξ⟩
      | exact ⟨Val.ClosedNoLamNames.mapRangesN _ ξ h.1 hξ,Val.closedNoLamNamesList_mapRangesN _ ξ h.2 hξ⟩
      | exact ⟨Val.ClosedNoLamNames.mapRangesN _ ξ h.1 hξ,Comp.ClosedNoLamNames.mapRangesN _ ξ h.2.1 hξ,Comp.ClosedNoLamNames.mapRangesN _ ξ h.2.2 hξ⟩
      | exact ⟨Val.ClosedNoLamNames.mapRangesN _ ξ h.1 hξ,Arm.closedNoLamNamesList_mapRangesN _ ξ h.2 hξ⟩
      | exact ⟨Val.ClosedNoLamNames.mapRangesN _ ξ h.1 hξ,Comp.ClosedNoLamNames.mapRangesN _ ξ h.2 hξ⟩
      | exact ⟨Comp.ClosedNoLamNames.mapRangesN _ ξ h.1 hξ,Clause.closedNoLamNamesList_mapRangesN _ ξ h.2 hξ⟩
      | exact ⟨Val.ClosedNoLamNames.mapRangesN _ ξ h.1 hξ,Val.ClosedNoLamNames.mapRangesN _ ξ h.2 hξ⟩
      | exact ⟨types_wf_ranges _ ξ h.1 hξ,Val.closedNoLamNamesList_mapRangesN _ ξ h.2 hξ⟩
      | exact ⟨types_wf_ranges _ ξ h.1 hξ,Val.closedNoLamNamesList_mapRangesN _ ξ h.2.1 hξ,indices_wf_ranges _ ξ h.2.2 hξ⟩
      | exact ⟨Val.ClosedNoLamNames.mapRangesN _ ξ h.1 hξ,types_wf_ranges _ ξ h.2.1 hξ,rows_wf_ranges _ ξ h.2.2.1 hξ,
          Val.closedNoLamNamesList_mapRangesN _ ξ h.2.2.2.1 hξ,indices_wf_ranges _ ξ h.2.2.2.2 hξ⟩
  termination_by structural c

  theorem Arm.closedNoLamNamesList_mapRangesN {n m nt nv : Nat} (arms : List Arm) (ξ : Nat → RangeIx)
      (h : Arm.ClosedNoLamNamesList nt nv arms n) (hξ : RangeMapOk n m ξ) :
      Arm.ClosedNoLamNamesList nt nv (Arm.mapRangesListN ξ arms) m := by
    cases arms with
    | nil => trivial
    | cons a arms => cases a with
      | mk alts guard body =>
        cases guard <;> simp only [Arm.ClosedNoLamNamesList,Arm.mapRangesListN] at h ⊢
        all_goals exact ⟨by first | trivial | exact Comp.ClosedNoLamNames.mapRangesN _ ξ h.1 hξ,
          Comp.ClosedNoLamNames.mapRangesN _ ξ h.2.1 hξ,Arm.closedNoLamNamesList_mapRangesN _ ξ h.2.2 hξ⟩
  termination_by structural arms

  theorem Clause.closedNoLamNamesList_mapRangesN {n m nt nv : Nat} (cs : List Clause) (ξ : Nat → RangeIx)
      (h : Clause.ClosedNoLamNamesList nt nv cs n) (hξ : RangeMapOk n m ξ) :
      Clause.ClosedNoLamNamesList nt nv (Clause.mapRangesListN ξ cs) m := by
    cases cs with
    | nil => trivial
    | cons cl cs => cases cl with
      | mk o arity ntys body nranges =>
        exact ⟨Comp.ClosedNoLamNames.mapRangesN body (liftRanges nranges ξ) h.1 (hξ.lift nranges),Clause.closedNoLamNamesList_mapRangesN cs ξ h.2 hξ⟩
      | fail e body =>
        exact ⟨Ty.rawMapRanges_norm_wf e h.1 (fun _ hi => hξ.wf_mapIx hi),
          Comp.ClosedNoLamNames.mapRangesN body ξ h.2.1 hξ,Clause.closedNoLamNamesList_mapRangesN cs ξ h.2.2 hξ⟩
  termination_by structural cs
end

/- 元の型・行の適格性は NoLamNames から取り、範囲写像の後の ClosedAt からラムダ名の整形式だけを戻す。 -/
mutual
  theorem Val.ClosedNoLamNames.upgrade_of_mapRangesN {n m nt nv : Nat} (v : Val) (ξ : Nat → RangeIx)
      (h : v.ClosedNoLamNames nt nv n) (hc : (v.mapRangesN ξ).ClosedAt nt nv m) : v.ClosedAt nt nv n := by
    cases v <;> simp only [Val.ClosedNoLamNames] at h <;> simp only [Val.mapRangesN,Val.ClosedAt] at hc ⊢
    all_goals first | exact h | exact hc | skip
    case lam ns ps body =>
      exact ⟨by simpa only [NamesWF,List.length_map] using hc.1,h.1,
        Comp.ClosedNoLamNames.upgrade_of_mapRangesN body ξ h.2 (by simpa only [List.length_map] using hc.2.2)⟩
    case dependentLam t body =>
      exact ⟨h.1,Comp.ClosedNoLamNames.upgrade_of_mapRangesN body ξ h.2 (by simpa only [telBinders_ranges] using hc.2)⟩
    case con c ts vs => exact ⟨h.1,Val.closedNoLamNamesList_upgrade_of_mapRangesN vs ξ h.2 hc.2⟩
    case dict i ts vs rs => exact ⟨h.1,Val.closedNoLamNamesList_upgrade_of_mapRangesN vs ξ h.2.1 hc.2.1,h.2.2⟩
    case list vs => exact Val.closedNoLamNamesList_upgrade_of_mapRangesN vs ξ h hc
    case setV vs => exact Val.closedNoLamNamesList_upgrade_of_mapRangesN vs ξ h hc
    case mapV ks vs => exact ⟨Val.closedNoLamNamesList_upgrade_of_mapRangesN ks ξ h.1 hc.1,Val.closedNoLamNamesList_upgrade_of_mapRangesN vs ξ h.2 hc.2⟩
    case super v cl => exact Val.ClosedNoLamNames.upgrade_of_mapRangesN v ξ h hc
    case checkedAt range snapshot target request =>
      cases request <;> exact hc
  termination_by structural v

  theorem Val.closedNoLamNamesList_upgrade_of_mapRangesN {n m nt nv : Nat} (vs : List Val) (ξ : Nat → RangeIx)
      (h : Val.ClosedNoLamNamesList nt nv vs n) (hc : Val.ClosedList nt nv (Val.mapRangesListN ξ vs) m) :
      Val.ClosedList nt nv vs n := by
    cases vs with
    | nil => trivial
    | cons v vs => exact ⟨Val.ClosedNoLamNames.upgrade_of_mapRangesN v ξ h.1 hc.1,Val.closedNoLamNamesList_upgrade_of_mapRangesN vs ξ h.2 hc.2⟩
  termination_by structural vs

  theorem Comp.ClosedNoLamNames.upgrade_of_mapRangesN {n m nt nv : Nat} (c : Comp) (ξ : Nat → RangeIx)
      (h : c.ClosedNoLamNames nt nv n) (hc : (c.mapRangesN ξ).ClosedAt nt nv m) : c.ClosedAt nt nv n := by
    cases c
    case builderLet k body =>
      exact ⟨by cases k <;> exact h.1,Comp.ClosedNoLamNames.upgrade_of_mapRangesN body ξ h.2 hc.2⟩
    case builderOp k op r vs =>
      exact ⟨by cases k <;> exact h.1,by cases r <;> exact h.2.1,Val.closedNoLamNamesList_upgrade_of_mapRangesN vs ξ h.2.2 hc.2.2⟩
    case checkAt k o sh bs p v ix =>
      cases bs <;> simp only [Comp.ClosedNoLamNames,Comp.mapRangesN,Comp.ClosedAt] at h hc ⊢
      all_goals exact ⟨h.1,h.2.1,by first | trivial | exact Val.ClosedNoLamNames.upgrade_of_mapRangesN _ ξ h.2.2.1 hc.2.2.1,
        Val.ClosedNoLamNames.upgrade_of_mapRangesN p ξ h.2.2.2.1 hc.2.2.2.1,Val.ClosedNoLamNames.upgrade_of_mapRangesN v ξ h.2.2.2.2 hc.2.2.2.2⟩
    all_goals simp only [Comp.ClosedNoLamNames] at h
    all_goals simp only [Comp.mapRangesN,Comp.ClosedAt] at hc ⊢
    all_goals first
      | trivial
      | exact Val.ClosedNoLamNames.upgrade_of_mapRangesN _ ξ h hc
      | exact Comp.ClosedNoLamNames.upgrade_of_mapRangesN _ ξ h hc
      | exact ⟨Comp.ClosedNoLamNames.upgrade_of_mapRangesN _ ξ h.1 hc.1,Comp.ClosedNoLamNames.upgrade_of_mapRangesN _ ξ h.2 hc.2⟩
      | exact ⟨Val.ClosedNoLamNames.upgrade_of_mapRangesN _ ξ h.1 hc.1,Val.closedNoLamNamesList_upgrade_of_mapRangesN _ ξ h.2 hc.2⟩
      | exact ⟨Val.ClosedNoLamNames.upgrade_of_mapRangesN _ ξ h.1 hc.1,Comp.ClosedNoLamNames.upgrade_of_mapRangesN _ ξ h.2.1 hc.2.1,Comp.ClosedNoLamNames.upgrade_of_mapRangesN _ ξ h.2.2 hc.2.2⟩
      | exact ⟨Val.ClosedNoLamNames.upgrade_of_mapRangesN _ ξ h.1 hc.1,Arm.closedNoLamNamesList_upgrade_of_mapRangesN _ ξ h.2 hc.2⟩
      | exact ⟨Val.ClosedNoLamNames.upgrade_of_mapRangesN _ ξ h.1 hc.1,Comp.ClosedNoLamNames.upgrade_of_mapRangesN _ ξ h.2 hc.2⟩
      | exact ⟨Comp.ClosedNoLamNames.upgrade_of_mapRangesN _ ξ h.1 hc.1,Clause.closedNoLamNamesList_upgrade_of_mapRangesN _ ξ h.2 hc.2⟩
      | exact ⟨Val.ClosedNoLamNames.upgrade_of_mapRangesN _ ξ h.1 hc.1,Val.ClosedNoLamNames.upgrade_of_mapRangesN _ ξ h.2 hc.2⟩
      | exact ⟨h.1,Val.closedNoLamNamesList_upgrade_of_mapRangesN _ ξ h.2 hc.2⟩
      | exact ⟨Val.ClosedNoLamNames.upgrade_of_mapRangesN _ ξ h.1 hc.1,h.2.1,h.2.2.1,
          Val.closedNoLamNamesList_upgrade_of_mapRangesN _ ξ h.2.2.2.1 hc.2.2.2.1,h.2.2.2.2⟩
  termination_by structural c

  theorem Arm.closedNoLamNamesList_upgrade_of_mapRangesN {n m nt nv : Nat} (arms : List Arm) (ξ : Nat → RangeIx)
      (h : Arm.ClosedNoLamNamesList nt nv arms n) (hc : Arm.ClosedList nt nv (Arm.mapRangesListN ξ arms) m) :
      Arm.ClosedList nt nv arms n := by
    cases arms with
    | nil => trivial
    | cons a arms => cases a with
      | mk alts guard body =>
        cases guard <;> simp only [Arm.ClosedNoLamNamesList,Arm.mapRangesListN,Arm.ClosedList] at h hc ⊢
        all_goals exact ⟨by first | trivial | exact Comp.ClosedNoLamNames.upgrade_of_mapRangesN _ ξ h.1 hc.1,
          Comp.ClosedNoLamNames.upgrade_of_mapRangesN _ ξ h.2.1 hc.2.1,Arm.closedNoLamNamesList_upgrade_of_mapRangesN _ ξ h.2.2 hc.2.2⟩
  termination_by structural arms

  theorem Clause.closedNoLamNamesList_upgrade_of_mapRangesN {n m nt nv : Nat} (cs : List Clause) (ξ : Nat → RangeIx)
      (h : Clause.ClosedNoLamNamesList nt nv cs n) (hc : Clause.ClosedList nt nv (Clause.mapRangesListN ξ cs) m) :
      Clause.ClosedList nt nv cs n := by
    cases cs with
    | nil => trivial
    | cons cl cs => cases cl with
      | mk o arity ntys body nranges =>
        exact ⟨Comp.ClosedNoLamNames.upgrade_of_mapRangesN body (liftRanges nranges ξ) h.1 hc.1,Clause.closedNoLamNamesList_upgrade_of_mapRangesN cs ξ h.2 hc.2⟩
      | fail e body =>
        exact ⟨h.1,Comp.ClosedNoLamNames.upgrade_of_mapRangesN body ξ h.2.1 hc.2.1,Clause.closedNoLamNamesList_upgrade_of_mapRangesN cs ξ h.2.2 hc.2.2⟩
  termination_by structural cs
end

/-- 保持した要求の証拠は、要求の `groundVal` を前提に持つので、保持した要求は閉じている。 -/
theorem CheckedWitness.request_closed {P B Ψ o k range snapshot target request}
    (h : CheckedWitness P B Ψ o k range snapshot target request) :
    ∀ v, request = some v → v.ClosedAt 0 0 := by
  cases h with
  | plain => intro v hv; cases hv
  | request _ _ _ hg _ _ => intro v hv; cases hv; exact groundVal_ground hg

private theorem builderOp_closed {nr nt nv : Nat} {b : BuilderKind} {op} {r : LocalRef} {vs : List Val}
    (hb : builderBoundNoNames nr nt nv b) (hr : localBoundNoNames nv r) (hvs : Val.ClosedList nt nv vs nr) :
    (Comp.builderOp b op r vs).ClosedAt nt nv nr := by
  refine ⟨?_,?_,hvs⟩
  · cases b <;> exact hb
  · cases r <;> exact hr

mutual
  /-- 型が付いた値では、局所参照を解決した後も、ラムダ名の整形式を外した閉じ方から元の閉じ方を得る。 -/
  theorem HasTypeVQ.closed_noLamNames_resolved {P B Ψ Q C Γ Φ v a}
      (h : HasTypeVQ P B Ψ Q C Γ Φ v a) : ∀ (ρ : Nat → LocalRef) (nt nv nr : Nat),
      (v.resolveLocals ρ).ClosedNoLamNames nt nv nr → (v.resolveLocals ρ).ClosedAt nt nv nr := by
    match h with
    | .V_Lam hn _ _ hb _ =>
      intro ρ nt nv nr hc
      exact ⟨hn,hc.1,hb.closed_noLamNames_resolved _ _ _ _ hc.2⟩
    | .V_DependentLam _ hb =>
      intro ρ nt nv nr hc
      exact ⟨hc.1,hb.closed_noLamNames_resolved _ _ _ _ hc.2⟩
    | .V_Closure _ hshape hd =>
      intro ρ nt nv nr hc
      exact ⟨hshape.runtime_wf,hd.closed_noLamNames _ hc⟩
    | .V_Map hk hv _ _ _ _ =>
      intro ρ nt nv nr hc
      exact ⟨hk.closed_noLamNames_resolved _ _ _ _ hc.1,hv.closed_noLamNames_resolved _ _ _ _ hc.2⟩
    | .V_Set hv _ _ =>
      intro ρ nt nv nr hc
      exact hv.closed_noLamNames_resolved _ _ _ _ hc
    | .V_Dict _ _ _ _ _ _ hv _ _ =>
      intro ρ nt nv nr hc
      exact ⟨hc.1,hv.closed_noLamNames_resolved _ _ _ _ hc.2.1,hc.2.2⟩
    | .V_Con _ _ _ _ hv _ =>
      intro ρ nt nv nr hc
      exact ⟨hc.1,hv.closed_noLamNames_resolved _ _ _ _ hc.2⟩
    | .V_Super hv _ _ _ =>
      intro ρ nt nv nr hc
      exact hv.closed_noLamNames_resolved _ _ _ _ hc
    | .V_List hv _ _ _ =>
      intro ρ nt nv nr hc
      exact hv.closed_noLamNames_resolved _ _ _ _ hc
    | .V_Sub hv _ _ _ _ _ _ _ =>
      intro ρ nt nv nr hc
      exact hv.closed_noLamNames_resolved _ _ _ _ hc
    | .V_Normal hv =>
      intro ρ nt nv nr hc
      exact hv.closed_noLamNames_resolved _ _ _ _ hc
    | .V_Refine hv _ _ _ _ _ _ _ _ _ _ =>
      intro ρ nt nv nr hc
      exact hv.closed_noLamNames_resolved _ _ _ _ hc
    | .V_CheckedAt (request := r) hw _ =>
      intro ρ nt nv nr _
      cases r with
      | none => trivial
      | some w => exact hw.request_closed w rfl
    | .V_CheckedRequest _ _ _ hg _ _ _ =>
      intro ρ nt nv nr _
      exact groundVal_ground hg
    | .V_Var .. | .V_Const .. | .V_Fun .. | .V_Prim .. |
      .V_Op .. | .V_OpR .. | .V_ExternalRef .. | .V_ExternalHandle .. | .V_PathBases .. |
      .V_ScopePattern .. | .V_Checked .. |
      .V_AtError .. | .V_Raise .. | .V_LocRef .. | .V_LocLazy .. | .V_Bytes .. =>
      intro ρ nt nv nr hc
      exact hc
  termination_by structural h

  theorem HasTypeVsQ.closed_noLamNames_resolved {P B Ψ Q C Γ Φ vs as}
      (h : HasTypeVsQ P B Ψ Q C Γ Φ vs as) : ∀ (ρ : Nat → LocalRef) (nt nv nr : Nat),
      Val.ClosedNoLamNamesList nt nv (Val.resolveLocalsList ρ vs) nr →
      Val.ClosedList nt nv (Val.resolveLocalsList ρ vs) nr := by
    match h with
    | .nil =>
      intro ρ nt nv nr hc
      trivial
    | .cons hv hvs =>
      intro ρ nt nv nr hc
      exact ⟨hv.closed_noLamNames_resolved _ _ _ _ hc.1,hvs.closed_noLamNames_resolved _ _ _ _ hc.2⟩
  termination_by structural h

  theorem HasTypeEachQ.closed_noLamNames_resolved {P B Ψ Q C Γ Φ vs a}
      (h : HasTypeEachQ P B Ψ Q C Γ Φ vs a) : ∀ (ρ : Nat → LocalRef) (nt nv nr : Nat),
      Val.ClosedNoLamNamesList nt nv (Val.resolveLocalsList ρ vs) nr →
      Val.ClosedList nt nv (Val.resolveLocalsList ρ vs) nr := by
    match h with
    | .nil =>
      intro ρ nt nv nr hc
      trivial
    | .cons hv hvs =>
      intro ρ nt nv nr hc
      exact ⟨hv.closed_noLamNames_resolved _ _ _ _ hc.1,hvs.closed_noLamNames_resolved _ _ _ _ hc.2⟩
  termination_by structural h

  theorem HasTypeTelArgsQ.closed_noLamNames_resolved {P B Ψ Q C Γ Φ vs t a e}
      (h : HasTypeTelArgsQ P B Ψ Q C Γ Φ vs t a e) : ∀ (ρ : Nat → LocalRef) (nt nv nr : Nat),
      Val.ClosedNoLamNamesList nt nv (Val.resolveLocalsList ρ vs) nr →
      Val.ClosedList nt nv (Val.resolveLocalsList ρ vs) nr := by
    match h with
    | .done _ =>
      intro ρ nt nv nr hc
      trivial
    | .param _ hv hvs =>
      intro ρ nt nv nr hc
      exact ⟨hv.closed_noLamNames_resolved _ _ _ _ hc.1,hvs.closed_noLamNames_resolved _ _ _ _ hc.2⟩
  termination_by structural h

  theorem TelBodyTy.closed_noLamNames_resolved {P B Ψ Q C Γ Φ t body}
      (h : TelBodyTy P B Ψ Q C Γ Φ t body) : ∀ (ρ : Nat → LocalRef) (nt nv nr : Nat),
      (body.resolveLocals ρ).ClosedNoLamNames nt nv nr → (body.resolveLocals ρ).ClosedAt nt nv nr := by
    match h with
    | .done hb =>
      intro ρ nt nv nr hc
      exact hb.closed_noLamNames_resolved _ _ _ _ hc
    | .param hb =>
      intro ρ nt nv nr hc
      exact hb.closed_noLamNames_resolved _ _ _ _ hc
  termination_by structural h

  /-- 実行時の閉包の型付けでは、捕捉は `CaptureOk` の Ground の前提で閉じ、本体は型付けから元の閉じ方を得る。 -/
  theorem DependentClosureTy.closed_noLamNames {P B Ψ q t}
      (h : DependentClosureTy P B Ψ q t) : ∀ (inputs : Nat), q.ClosedNoLamNames inputs → q.ClosedAt inputs := by
    match h with
    | .mk hcap hb _ _ =>
      intro inputs hc
      refine ⟨hcap.closed,?_⟩
      have hr := hb.closed_noLamNames_resolved LocalRef.bound 0 _ 0 (by rw [Comp.resolveLocals_id]; exact hc)
      rwa [Comp.resolveLocals_id] at hr
  termination_by structural h

  /-- At の呼出しの起点・パターン・入力の値は、許容の前提の型付けから元の閉じ方を得る。 -/
  theorem AtCallAdmissible.closed_noLamNames_resolved {P B Ψ Q C Γ Φ kind name shape bases pattern input index}
      (h : AtCallAdmissible P B Ψ Q C Γ Φ kind name shape bases pattern input index) :
      ∀ (ρ : Nat → LocalRef) (nt nv nr : Nat),
        (∀ b, bases = some b → (b.resolveLocals ρ).ClosedNoLamNames nt nv nr → (b.resolveLocals ρ).ClosedAt nt nv nr) ∧
        ((pattern.resolveLocals ρ).ClosedNoLamNames nt nv nr → (pattern.resolveLocals ρ).ClosedAt nt nv nr) ∧
        ((input.resolveLocals ρ).ClosedNoLamNames nt nv nr → (input.resolveLocals ρ).ClosedAt nt nv nr) := by
    match h with
    | .mk _ _ hb hp _ hi _ _ =>
      intro ρ nt nv nr
      exact ⟨fun b e => (hb b e).closed_noLamNames_resolved ρ nt nv nr,
        hp.closed_noLamNames_resolved ρ nt nv nr,hi.closed_noLamNames_resolved ρ nt nv nr⟩
    | .text _ _ hb hp _ hi _ _ =>
      intro ρ nt nv nr
      exact ⟨fun b e => (hb b e).closed_noLamNames_resolved ρ nt nv nr,
        hp.closed_noLamNames_resolved ρ nt nv nr,hi.closed_noLamNames_resolved ρ nt nv nr⟩
  termination_by structural h

  /-- 型が付いた計算では、局所参照を解決した後も、ラムダ名の整形式を外した閉じ方から元の閉じ方を得る。 -/
  theorem HasTypeCQ.closed_noLamNames_resolved {P B Ψ Q C Γ Φ R m a e L}
      (h : HasTypeCQ P B Ψ Q C Γ Φ R m a e L) : ∀ (ρ : Nat → LocalRef) (nt nv nr : Nat),
      (m.resolveLocals ρ).ClosedNoLamNames nt nv nr → (m.resolveLocals ρ).ClosedAt nt nv nr := by
    match h with
    | .C_BuilderLet (kind := kind) _ _ hb _ =>
      intro ρ nt nv nr hc
      refine ⟨?_,hb.closed_noLamNames_resolved _ _ _ _ hc.2⟩
      cases kind <;> exact hc.1
    | .C_BuilderOp _ _ _ hargs =>
      intro ρ nt nv nr hc
      exact builderOp_closed hc.1 hc.2.1 (hargs.closed_noLamNames_resolved _ _ _ _ hc.2.2)
    | .C_Return hv =>
      intro ρ nt nv nr hc
      exact hv.closed_noLamNames_resolved _ _ _ _ hc
    | .C_Let hm hn _ =>
      intro ρ nt nv nr hc
      exact ⟨hm.closed_noLamNames_resolved _ _ _ _ hc.1,hn.closed_noLamNames_resolved _ _ _ _ hc.2⟩
    | .C_App hf hargs =>
      intro ρ nt nv nr hc
      exact ⟨hf.closed_noLamNames_resolved _ _ _ _ hc.1,hargs.closed_noLamNames_resolved _ _ _ _ hc.2⟩
    | .C_DependentApp hf hargs =>
      intro ρ nt nv nr hc
      exact ⟨hf.closed_noLamNames_resolved _ _ _ _ hc.1,hargs.closed_noLamNames_resolved _ _ _ _ hc.2⟩
    | .C_If hv _ hm hn =>
      intro ρ nt nv nr hc
      exact ⟨hv.closed_noLamNames_resolved _ _ _ _ hc.1,hm.closed_noLamNames_resolved _ _ _ _ hc.2.1,
        hn.closed_noLamNames_resolved _ _ _ _ hc.2.2⟩
    | .C_Match hv _ harms hdecl _ =>
      intro ρ nt nv nr hc
      exact ⟨hv.closed_noLamNames_resolved _ _ _ _ hc.1,harms.closed_noLamNames_resolved _ _ _ _ hc.2⟩
    | .C_Lazy hm _ =>
      intro ρ nt nv nr hc
      exact hm.closed_noLamNames_resolved _ _ _ _ hc
    | .C_Escape hv _ =>
      intro ρ nt nv nr hc
      exact hv.closed_noLamNames_resolved _ _ _ _ hc
    | .C_Use hv _ hm _ =>
      intro ρ nt nv nr hc
      exact ⟨hv.closed_noLamNames_resolved _ _ _ _ hc.1,hm.closed_noLamNames_resolved _ _ _ _ hc.2⟩
    | .C_Handle hm _ hcs =>
      intro ρ nt nv nr hc
      exact ⟨hm.closed_noLamNames_resolved _ _ _ _ hc.1,hcs.closed_noLamNames_resolved _ _ _ _ hc.2⟩
    | .C_Handle_Fail hm _ _ hf =>
      intro ρ nt nv nr hc
      exact ⟨hm.closed_noLamNames_resolved _ _ _ _ hc.1,hf.closed_noLamNames_resolved _ _ _ _ hc.2⟩
    | .C_Resume _ hv _ =>
      intro ρ nt nv nr hc
      exact ⟨hc.1,hv.closed_noLamNames_resolved _ _ _ _ hc.2⟩
    | .C_ResumeL _ hv _ =>
      intro ρ nt nv nr hc
      exact ⟨hc.1,hv.closed_noLamNames_resolved _ _ _ _ hc.2⟩
    | .C_ResumeNorm _ hv _ =>
      intro ρ nt nv nr hc
      exact ⟨hc.1,hv.closed_noLamNames_resolved _ _ _ _ hc.2⟩
    | .C_ResumeLNorm _ _ hv _ =>
      intro ρ nt nv nr hc
      exact ⟨hc.1,hv.closed_noLamNames_resolved _ _ _ _ hc.2⟩
    | .C_Normal hm =>
      intro ρ nt nv nr hc
      exact hm.closed_noLamNames_resolved _ _ _ _ hc
    | .C_Sub hm _ _ _ _ _ _ _ _ =>
      intro ρ nt nv nr hc
      exact hm.closed_noLamNames_resolved _ _ _ _ hc
    | .C_Eff hm _ =>
      intro ρ nt nv nr hc
      exact hm.closed_noLamNames_resolved _ _ _ _ hc
    | .C_Meth hv _ _ _ _ _ _ _ hws _ _ | .C_MethR hv _ _ _ _ _ _ _ hws _ _ =>
      intro ρ nt nv nr hc
      exact ⟨hv.closed_noLamNames_resolved _ _ _ _ hc.1,hc.2.1,hc.2.2.1,
        hws.closed_noLamNames_resolved _ _ _ _ hc.2.2.2.1,hc.2.2.2.2⟩
    | .C_External _ _ _ hargs =>
      intro ρ nt nv nr hc
      exact ⟨hc.1,hargs.closed_noLamNames_resolved _ _ _ _ hc.2⟩
    | .C_IssuePathBases .. =>
      intro ρ nt nv nr hc
      trivial
    | .C_CheckAt (bases := bases) ha =>
      intro ρ nt nv nr hc
      have hA := ha.closed_noLamNames_resolved ρ nt nv nr
      cases bases with
      | none => exact ⟨hc.1,hc.2.1,trivial,hA.2.1 hc.2.2.2.1,hA.2.2 hc.2.2.2.2⟩
      | some b => exact ⟨hc.1,hc.2.1,hA.1 b rfl hc.2.2.1,hA.2.1 hc.2.2.2.1,hA.2.2 hc.2.2.2.2⟩
  termination_by structural h

  theorem HasTypeArmsQ.closed_noLamNames_resolved {P B Ψ Q C Γ Φ R obs arms a b ε L}
      (h : HasTypeArmsQ P B Ψ Q C Γ Φ R obs arms a b ε L) : ∀ (ρ : Nat → LocalRef) (nt nv nr : Nat),
      Arm.ClosedNoLamNamesList nt nv (Arm.resolveLocalsList ρ arms) nr →
      Arm.ClosedList nt nv (Arm.resolveLocalsList ρ arms) nr := by
    match h with
    | .nil _ =>
      intro ρ nt nv nr hc
      trivial
    | .plain _ _ _ _ hb hrest =>
      intro ρ nt nv nr hc
      exact ⟨trivial,hb.closed_noLamNames_resolved _ _ _ _ hc.2.1,hrest.closed_noLamNames_resolved _ _ _ _ hc.2.2⟩
    | .guarded _ _ _ _ _ hg hb hrest =>
      intro ρ nt nv nr hc
      exact ⟨hg.closed_noLamNames_resolved _ _ _ _ hc.1,hb.closed_noLamNames_resolved _ _ _ _ hc.2.1,
        hrest.closed_noLamNames_resolved _ _ _ _ hc.2.2⟩
  termination_by structural h

  theorem HasTypeClausesQ.closed_noLamNames_resolved {P B Ψ Q C Γ Φ R eb cs t ε L}
      (h : HasTypeClausesQ P B Ψ Q C Γ Φ R eb cs t ε L) : ∀ (ρ : Nat → LocalRef) (nt nv nr : Nat),
      Clause.ClosedNoLamNamesList nt nv (Clause.resolveLocalsList ρ cs) nr →
      Clause.ClosedList nt nv (Clause.resolveLocalsList ρ cs) nr := by
    match h with
    | .nil =>
      intro ρ nt nv nr hc
      trivial
    | .cons _ _ _ _ _ hb hcs =>
      intro ρ nt nv nr hc
      exact ⟨hb.closed_noLamNames_resolved _ _ _ _ hc.1,hcs.closed_noLamNames_resolved _ _ _ _ hc.2⟩
    | .consRanges (od := od) (n := n) (k := k) (body := body) (nr := nb) _ hlen _ _ _ _ hb hcs =>
      intro ρ nt nv nr hc
      cases hrs : od.rkinds.map (fun _ => RangeExpr.top) with
      | nil =>
        have hzero : od.rkinds.length = 0 := by simpa only [List.length_map,List.length_nil] using congrArg List.length hrs
        omega
      | cons r rs =>
        have hfit : RangesFit (r::rs) od.rkinds := by
          rw [←hrs]
          exact RangesFit.top od.rkinds
        have hm : (body.resolveLocals (upLocalSubst (n+1) ρ)).ClosedNoLamNames (nt+k) (nv+n+1) (nr+(nb+1)) := hc.1
        have hmapped := Comp.ClosedNoLamNames.mapRangesN _ (rangeAt 0 (r::rs)) hm
          (RangeMapOk.rangeAt_preserves (nr+(nb+1)) hfit.2.2)
        have hinst : ((body.instR (r::rs)).resolveLocals (upLocalSubst (n+1) ρ)).ClosedNoLamNames
            (nt+k) (nv+n+1) (nr+(nb+1)) := by
          rw [Comp.resolveLocals_instR]
          exact hmapped
        have hclosed := HasTypeCQ.closed_noLamNames_resolved (hb (r::rs) hfit) _ _ _ _ hinst
        rw [Comp.resolveLocals_instR] at hclosed
        exact ⟨Comp.ClosedNoLamNames.upgrade_of_mapRangesN _ (rangeAt 0 (r::rs)) hm hclosed,
          hcs.closed_noLamNames_resolved _ _ _ _ hc.2⟩
  termination_by structural h

  theorem HasFailureClause.closed_noLamNames_resolved {P B Ψ Q C Γ Φ E R cs t ec L}
      (h : HasFailureClause P B Ψ Q C Γ Φ E R cs t ec L) : ∀ (ρ : Nat → LocalRef) (nt nv nr : Nat),
      Clause.ClosedNoLamNamesList nt nv (Clause.resolveLocalsList ρ cs) nr →
      Clause.ClosedList nt nv (Clause.resolveLocalsList ρ cs) nr := by
    match h with
    | .one _ _ _ hb =>
      intro ρ nt nv nr hc
      exact ⟨hc.1,hb.closed_noLamNames_resolved _ _ _ _ hc.2.1,trivial⟩
  termination_by structural h
end

/-- 型が付いた値では、ラムダ名の整形式を外した閉じ方から元の閉じ方を得る。 -/
theorem HasTypeVQ.closed_noLamNames {P B Ψ Q C Γ Φ v a}
    (h : HasTypeVQ P B Ψ Q C Γ Φ v a) (nt nv : Nat) (hc : v.ClosedNoLamNames nt nv) : v.ClosedAt nt nv := by
  have hr := h.closed_noLamNames_resolved LocalRef.bound nt nv 0 (by rw [Val.resolveLocals_id]; exact hc)
  rwa [Val.resolveLocals_id] at hr

/-- 型が付いた計算では、ラムダ名の整形式を外した閉じ方から元の閉じ方を得る。 -/
theorem HasTypeCQ.closed_noLamNames {P B Ψ Q C Γ Φ R m a e L}
    (h : HasTypeCQ P B Ψ Q C Γ Φ R m a e L) (nt nv : Nat) (hc : m.ClosedNoLamNames nt nv) : m.ClosedAt nt nv := by
  have hr := h.closed_noLamNames_resolved LocalRef.bound nt nv 0 (by rw [Comp.resolveLocals_id]; exact hc)
  rwa [Comp.resolveLocals_id] at hr

/-- 閉包の型付けでは、ラムダ名の整形式を外した閉じ方から元の閉じ方を得る。捕捉は `CaptureOk` の Ground の前提で
閉じ、本体は解決する前の計算の型付けから得る。 -/
theorem ClosureTy.closed_noLamNames {P B Ψ S R q a e} (h : ClosureTy P B Ψ S R q a e)
    (hc : q.ClosedNoLamNames S.length) : q.ClosedAt S.length := by
  cases h with
  | mk hcap hcode _ hcode_eq _ _ _ _ _ _ _ =>
    subst hcode_eq
    exact ⟨hcap.closed,hcode.closed_noLamNames_resolved _ 0 _ 0 hc⟩

/-- 型が付いた開始の閉包について、ラムダ名の整形式を外した閉じ方・保持値の適格性・起点の束縛から、開始の条件を
得る。名前の整形式と、捕捉値・実行時の閉包・保持した要求の閉性は、型付けが供給する。範囲閉性は別に要求する。 -/
theorem StartCondition.of_typed_noLamNames {P B σ q a e}
    (hq : ClosureTy P B StoreTy.empty [] none q a e) (had : q.Adequate σ) (hc : q.ClosedNoLamNames 0)
    (hp : InitialPrepared P B σ (.run q [] Store.empty)) (hranges : q.RangesClosed) : StartCondition P B σ q :=
  ⟨had,hq.closed_noLamNames hc,hp,hranges⟩

/-- 空の捕捉の閉包を開始にするとき、ラムダ名の整形式を外した閉じ方・保持値の適格性・起点の束縛と、開始の計算の
型付けから、開始の条件を得る。名前の整形式は型付けが供給するが、計算の範囲閉性は別に要求する。 -/
theorem StartCondition.of_noLamNames {P B σ R m a e}
    (hm : HasTypeC P B StoreTy.empty [] [] [] R m a e) (had : m.Adequate σ)
    (hc : m.ClosedNoLamNames 0 0) (hp : InitialPrepared P B σ (.run (Closure.pure m) [] Store.empty))
    (hranges : m.RangesScoped 0) : StartCondition P B σ (Closure.pure m) :=
  ⟨⟨trivial,had⟩,⟨trivial,hm.closed_noLamNames 0 0 hc⟩,hp,⟨trivial,hranges⟩⟩

end Benitoite.Release.Refinement
