import Benitoite.Release.Refinement.MatchPathsGuards

/-! # 照合の経路条件

照合の腕の効果、照合の始めと飛ばし、評価した経路の条件と捕捉、照合の本体の状態の補題を置く。
-/

namespace Benitoite.Release.Refinement
variable {P : Program}
noncomputable section

theorem HasTypeArmsQ.eff_result {P B Ψ Q C Γ Φ R obs arms a b e e' L}
    (h : HasTypeArmsQ P B Ψ Q C Γ Φ R obs arms a b e L) (he : Eff.Covers Γ Φ e' e) :
    HasTypeArmsQ P B Ψ Q C Γ Φ R obs arms a b e' L := by
  match h with
  | .nil ha => exact .nil ha
  | .plain hp hvf hfw hw hb hs => exact .plain hp hvf hfw hw (.C_Eff hb (he.shiftV _ _)) (hs.eff_result he)
  | .guarded hp hvf hfw hw hgp hg hb hs => exact .guarded hp hvf hfw hw hgp hg (.C_Eff hb (he.shiftV _ _)) (hs.eff_result he)
termination_by structural h

/-- match の変換規則の連鎖を、全腕の期待型へ戻す。 -/
theorem HasTypeCQ.match_arms {P B Ψ Q C Γ Φ R code b e L v arms}
    (hA : Builtins.ValueAssumptions P B) (h : HasTypeCQ P B Ψ Q C Γ Φ R code b e L) (hm : code = .match v arms) :
    ∃ a obs, HasTypeVQ P B Ψ Q C Γ Φ v a ∧
      (∀ t, obs = some t → v.toTerm? = some t ∧ ∃ sort, t.HasSort Γ sort) ∧
      HasTypeArmsQ P B Ψ Q C Γ Φ R obs arms a b e L ∧ Exhaustive P a (unguardedPats arms) := by
  match h with
  | .C_Match hv ho ha hdecl hx => cases hm; exact ⟨_,_,hv,ho,ha,hx⟩
  | .C_Sub h hl he hw hs hd hvs hdc =>
    obtain ⟨a,obs,hv,ho,ha,hx⟩ := h.match_arms hA hm
    exact ⟨a,obs,hv,ho,ha.sub_result hA ⟨_, ⟨hvs, hdc⟩, hl⟩ he ⟨hw,hs,hd⟩,hx⟩
  | .C_Eff h he =>
    obtain ⟨a,obs,hv,ho,ha,hx⟩ := h.match_arms hA hm
    exact ⟨a,obs,hv,ho,ha.eff_result he,hx⟩
  | .C_Normal h =>
    obtain ⟨a,obs,hv,ho,ha,hx⟩ := h.match_arms hA hm
    exact ⟨a,obs,hv,ho,ha.normal_result,hx⟩
  | .C_BuilderLet .. | .C_BuilderOp .. | .C_Return .. | .C_Let .. | .C_App .. |
    .C_DependentApp .. | .C_If .. | .C_Lazy .. | .C_Escape .. | .C_Use .. |
    .C_Handle .. | .C_Handle_Fail .. | .C_Resume .. | .C_ResumeL .. | .C_ResumeNorm .. |
    .C_ResumeLNorm .. | .C_Meth .. | .C_MethR .. | .C_External .. | .C_IssuePathBases .. | .C_CheckAt .. => cases hm

/-- 未束縛入力のない閉包を、ソースの文脈・条件・局所参照の解決へ逆転する。 -/
theorem ClosureTy.open_zero {P B Ψ R q a e} (hq : ClosureTy P B Ψ [] R q a e) :
    ∃ cap Γ Φ Rs code0 as es L ρ,
      q = .mk cap (code0.resolveLocals ρ) ∧ CaptureOk P B Ψ R Γ Φ cap ∧
      HasTypeCQ P B Ψ Qempty [] Γ Φ Rs code0 as es L ∧ CaptureLocals Ψ cap.env L ρ ∧
      cap.closeR Rs = R ∧ cap.closeTy as = a ∧ cap.closeEff es = e ∧
      (∀ r, Rs = some r → r.Declared P [] Γ) := by
  generalize hps : ([] : List Ty) = ps at hq
  cases hq with
  | mk hc hb hl hcode hss hcs hR ha hae hrs hrd =>
    rename_i ss cap code0 code Γ Φ Rs as es L ρ
    have hs : ss = [] := List.map_eq_nil_iff.mp hps.symm
    subst ss
    simp only [List.length_nil,bindParams,List.reverse_nil,List.map_nil,List.nil_append,
      liftMany_eq,Capture.closeTyAt,Capture.closeEffAt,Capture.closeRAt,upSubst_zero,
      show Ty.shiftV 0 0 = id from funext (fun t => t.shiftV_zero 0),
      show Pred.shiftV 0 0 = id from funext (fun p => p.shiftV_zero 0),
      Option.map_id,List.map_id] at hb hl hR hrs ⊢
    exact ⟨cap,Γ,Φ,Rs,code0,as,es,L,ρ,by rw [hcode],hc,hb,hl,hR,rfl,rfl,hrs⟩

private def Comp.isMatch : Comp → Bool
  | .match .. => true
  | _ => false

private theorem Closure.isMatch_view (q : Closure) : q.view.isMatch = q.code.isMatch := by
  cases q with
  | mk cap code => cases code <;> rfl

private theorem Comp.isMatch_resolve (m : Comp) (ρ : Nat → LocalRef) :
    (m.resolveLocals ρ).isMatch = m.isMatch := by
  cases m <;> rfl

theorem ClosureTy.match_input_ground {P B Ψ R q a e v arms}
    (hA : Builtins.ValueAssumptions P B) (hq : ClosureTy P B Ψ [] R q a e) (hc : q.ClosedAt 0)
    (hv : q.view = .match v arms) : v.Ground := by
  obtain ⟨cap,Γ,Φ,Rs,code0,as,es,L,ρ,hqeq,hcap,hbody,hL,hR,ha,he,hr⟩ := hq.open_zero
  rw [hqeq] at hv hc
  have htag : code0.isMatch = true := by
    have hh := congrArg Comp.isMatch hv
    rw [Closure.isMatch_view,Closure.code,Comp.isMatch_resolve] at hh
    exact hh
  cases code0 <;> try cases htag
  rename_i vs as'
  obtain ⟨a0,obs,ht,ho,hars,hx⟩ := hbody.match_arms hA rfl
  simp only [Comp.resolveLocals,Closure.view,Closure.code,Closure.capture,HasTypeVQ.resolve_id ht] at hv hc
  have hv' := (Comp.match.inj hv).1
  rw [←hv']
  exact ht.close_ground hcap rfl hc.1 hc.2.1

theorem StateTyR.match_start {P B σ Eb A q k μ v arms}
    (hA : Builtins.ValueAssumptions P B) (h : StateTyR P B σ Eb A (.run q k μ)) (hv : q.view = .match v arms) :
    StateTyR P B σ Eb A (.matchRun v q.capture arms 0 k μ) := by
  obtain ⟨Ψ,R,a,b,e,e1,hs,hq,he,hk,had,hcl,hkc,hμc,hranges⟩ := h
  have hg := hq.match_input_ground hA hcl hv
  have hrcap := hranges.1.capture
  have hrview := hranges.1.view
  rw [hv] at hrview
  cases q with
  | mk cap code =>
    have htag : code.isMatch = true := (Closure.isMatch_view _).symm.trans (congrArg Comp.isMatch hv)
    cases code <;> try cases htag
    rename_i vs as'
    simp only [Closure.view,Closure.code,Closure.capture] at hv
    have hpair := Comp.match.inj hv
    have hvEq := hpair.1
    cases hpair.2
    refine ⟨Ψ,R,a,b,e,e1,hs,⟨vs,hvEq.symm,hq⟩,he,hk,?_,had.1,?_,hg,had.2.2,
      ⟨hcl.1,hcl.2.2⟩,hkc,hμc,
      ⟨hrview.1,hrcap,hrview.2,hranges.2.1,hranges.2.2⟩⟩
    · rw [←hvEq]; exact closeVal_adequate had.1 had.2.1
    · intro arm hm; cases hm

/-- 結果型を固定した `StateTyR.match_start` から、結果型を存在量化した形を得る。 -/
theorem StateTyE.match_start {P B σ Eb q k μ v arms}
    (hA : Builtins.ValueAssumptions P B) (h : StateTyE P B σ Eb (.run q k μ)) (hv : q.view = .match v arms) :
    StateTyE P B σ Eb (.matchRun v q.capture arms 0 k μ) := by
  obtain ⟨A, h⟩ := h.exists_result
  exact StateTyR.toE (StateTyR.match_start hA h hv)

theorem MatchPrefix.advance {v arms n alts guard body}
    (hp : MatchPrefix v arms n) (hi : arms[n]? = some (.mk alts guard body))
    (hf : firstAlt v alts = none) : MatchPrefix v arms (n+1) := by
  induction n generalizing arms with
  | zero =>
    cases arms with
    | nil => cases hi
    | cons arm arms =>
      cases Option.some.inj hi
      intro arm hm hg
      rcases List.mem_cons.mp hm with rfl | hm
      · exact hf
      · cases hm
  | succ n ih =>
    cases arms with
    | nil => cases hi
    | cons arm arms =>
      have htail : MatchPrefix v arms n := by
        intro a ha hg
        exact hp a (List.mem_cons_of_mem _ ha) hg
      have htail' := ih htail hi
      intro a ha hg
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hp a List.mem_cons_self hg
      · exact htail' a ha hg

theorem StateTyR.match_skip {P B σ Eb A v cap arms n alts guard body k μ}
    (h : StateTyR P B σ Eb A (.matchRun v cap arms n k μ))
    (hi : arms[n]? = some (.mk alts guard body)) (hf : firstAlt v alts = none) :
    StateTyR P B σ Eb A (.matchRun v cap arms (n+1) k μ) := by
  obtain ⟨Ψ,R,a,b,e,e1,hs,hq,he,hk,hva,hca,hp,hvg,har,hcl,hkc,hμc,hranges⟩ := h
  exact ⟨Ψ,R,a,b,e,e1,hs,hq,he,hk,hva,hca,hp.advance hi hf,hvg,har,hcl,hkc,hμc,hranges⟩

/-- 結果型を固定した `StateTyR.match_skip` から、結果型を存在量化した形を得る。 -/
theorem StateTyE.match_skip {P B σ Eb v cap arms n alts guard body k μ}
    (h : StateTyE P B σ Eb (.matchRun v cap arms n k μ))
    (hi : arms[n]? = some (.mk alts guard body)) (hf : firstAlt v alts = none) :
    StateTyE P B σ Eb (.matchRun v cap arms (n+1) k μ) := by
  obtain ⟨A, h⟩ := h.exists_result
  exact StateTyR.toE (StateTyR.match_skip h hi hf)

/-- 評価の成功だけを与える境界。本体の型付け・到達状態は入力に含めない。 -/
def PathsEvaluated (v : Val) (tests : List PathTest) : Prop :=
  ∀ p ∈ pathFacts v.toTerm? tests, p.evalClosed = some true

def MatchPathsEvaluated (v : Val) (arms : List Arm) (next : Nat) : Prop :=
  (∀ i alts guard body, arms[i]? = some (.mk alts guard body) → i < next → guard = none →
    PathsEvaluated v (excludedTests alts)) ∧
  (∀ alts guard body, arms[next]? = some (.mk alts guard body) →
    PathsEvaluated v (matchedTests alts))

theorem CaptureOk.addEvaluatedFacts {P B Ψ R Γ Φ cap added}
    (hc : CaptureOk P B Ψ R Γ Φ cap) (hw : FactsWF P [] Γ added)
    (he : ∀ p ∈ added, (predBind (valEnv cap.env).values p).evalClosed = some true) :
    CaptureOk P B Ψ R Γ (added ++ Φ) cap := by
  induction added with
  | nil => exact hc
  | cons p ps ih =>
    exact (ih (fun q hq => hw q (List.mem_cons_of_mem _ hq))
      (fun q hq => he q (List.mem_cons_of_mem _ hq))).addEvaluated
        (hw p List.mem_cons_self) (he p List.mem_cons_self)

theorem CaptureOk.paths_evaluate {P B Ψ R Γ Φ cap vs obs tests v}
    (hc : CaptureOk P B Ψ R Γ Φ cap)
    (ho : ∀ t, obs = some t → vs.toTerm? = some t ∧ ∃ sort, t.HasSort Γ sort)
    (hv : v = closeVal cap vs) (he : PathsEvaluated v tests) :
    ∀ p ∈ pathFacts obs tests, (predBind (valEnv cap.env).values p).evalClosed = some true := by
  cases obs with
  | none => intro p hp; cases hp
  | some t =>
    obtain ⟨ht,sort,hs⟩ := ho t rfl
    obtain ⟨u,hu,_⟩ := Term.hasSort_bind hs (valEnv cap.env).values
      hc.substOk.observations hc.substOk.references
    have hv' : v.toTerm? = some (termBind (valEnv cap.env).values t) := by
      rw [hv,closeVal_observation,Val.toTerm_subst_optional,ht,Option.bind_some,hu]
      simp only [termBind,hu,Option.getD_some]
    intro p hp
    change p ∈ tests.map (fun test => test.predicate t) at hp
    obtain ⟨test,htest,rfl⟩ := List.mem_map.mp hp
    rw [PathTest.bind]
    exact he _ (by simp only [pathFacts,hv']; exact List.mem_map.mpr ⟨test,htest,rfl⟩)

theorem HasTypeArmsQ.capture_plain {P B Ψ Γ Φ R Rs obs arms a b e L cap vs v n alts body}
    (h : HasTypeArmsQ P B Ψ Qempty [] Γ Φ Rs obs arms a b e L)
    (hc : CaptureOk P B Ψ R Γ Φ cap)
    (ho : ∀ t, obs = some t → vs.toTerm? = some t ∧ ∃ sort, t.HasSort Γ sort)
    (hv : v = closeVal cap vs)
    (hi : arms[n]? = some (.mk alts none body))
    (hz : Arm.bindersOf alts = 0)
    (he : MatchPathsEvaluated v arms n) :
    ∃ δ Ξ, AltsTy P alts a δ ∧ CaptureOk P B Ψ R Γ Ξ cap ∧
      HasTypeCQ P B Ψ Qempty [] (bindParams Γ δ) (liftMany δ.length Ξ)
        (Rs.map (Ty.shiftV δ.length 0)) body (b.shiftV δ.length 0) (e.shiftV δ.length 0)
        (localExtend δ.length L) := by
  match h with
  | .nil _ => simp at hi
  | .plain (δ := δ) (links := links) hp hvf hfw hw hb hs =>
    cases n with
    | zero =>
      cases Option.some.inj hi
      have hc' := hc.addEvaluatedFacts (FactsWF.left (by simpa only [pathFacts_append] using hw))
        (hc.paths_evaluate ho hv (he.2 _ _ _ rfl))
      have hlinks := hvf
      rw [hp.2.1,hz] at hlinks
      rw [hlinks.zero_eq_nil,fieldFacts_empty,List.nil_append] at hb
      exact ⟨δ,_,hp,hc',hb⟩
    | succ n =>
      have hc' := hc.addEvaluatedFacts (FactsWF.right (by simpa only [pathFacts_append] using hw))
        (hc.paths_evaluate ho hv (he.1 0 _ _ _ rfl (by omega) rfl))
      exact hs.capture_plain hc' ho hv hi hz ⟨
        (by intro i as g m hh hn hg; exact he.1 (i+1) as g m hh (by omega) hg),
        (by intro as g m hh; exact he.2 as g m hh)⟩
  | .guarded hp hvf hfw hw hgp hg hb hs =>
    cases n with
    | zero => cases Option.some.inj hi
    | succ n => exact hs.capture_plain hc ho hv hi hz ⟨
        (by intro i as g m hh hn hg; exact he.1 (i+1) as g m hh (by omega) hg),
        (by intro as g m hh; exact he.2 as g m hh)⟩
termination_by n

/-- 局所参照の解決はパターンと guard の有無を変えない。 -/
theorem Arm.resolveLocalsList_at {arms : List Arm} {n : Nat} {ρ : Nat → LocalRef} {arm : Arm}
    (h : (Arm.resolveLocalsList ρ arms)[n]? = some arm) :
    ∃ alts guard body, arms[n]? = some (.mk alts guard body) ∧
      arm = .mk alts (guard.map (Comp.resolveLocals (upLocalSubst (Arm.bindersOf alts) ρ)))
        (body.resolveLocals (upLocalSubst (Arm.bindersOf alts) ρ)) := by
  induction arms generalizing n with
  | nil => simp [Arm.resolveLocalsList] at h
  | cons a arms ih =>
    cases a with
    | mk alts guard body =>
      cases guard <;> cases n with
      | zero => cases Option.some.inj h; exact ⟨_,_,_,rfl,rfl⟩
      | succ n => exact ih h

theorem MatchPathsEvaluated.unresolve {v arms n ρ}
    (h : MatchPathsEvaluated v (Arm.resolveLocalsList ρ arms) n) :
    MatchPathsEvaluated v arms n := by
  have hat : ∀ (i : Nat) (as : List Alt) (g : Option Comp) (m : Comp), arms[i]? = some (.mk as g m) →
      (Arm.resolveLocalsList ρ arms)[i]? = some (.mk as
        (g.map (Comp.resolveLocals (upLocalSubst (Arm.bindersOf as) ρ)))
        (m.resolveLocals (upLocalSubst (Arm.bindersOf as) ρ))) := by
    clear h
    intro i as g m hi
    induction arms generalizing i with
    | nil => cases hi
    | cons a arms ih =>
      cases a with
      | mk as' g' m' =>
        cases i with
        | zero => cases Option.some.inj hi; cases g <;> rfl
        | succ i => cases g' <;> exact ih i hi
  exact ⟨(by intro i as g m hi hn hg; subst g; exact h.1 i as _ _ (hat _ _ _ _ hi) hn rfl),
    (by intro as g m hi; exact h.2 as _ _ (hat _ _ _ _ hi))⟩

/-- 閉包を逆転して得る照合のソース。外側の変換は既に腕へ反映する。 -/
theorem ClosureTy.match_source {P B Ψ R cap vs arms a e}
    (hA : Builtins.ValueAssumptions P B) (hq : ClosureTy P B Ψ [] R (.mk cap (.match vs arms)) a e) :
    ∃ Γ Φ Rs root obs arms0 input as es L ρ,
      CaptureOk P B Ψ R Γ Φ cap ∧ HasTypeV P B Ψ [] Γ Φ root input ∧
      (∀ t, obs = some t → root.toTerm? = some t ∧ ∃ sort, t.HasSort Γ sort) ∧
      HasTypeArmsQ P B Ψ Qempty [] Γ Φ Rs obs arms0 input as es L ∧
      CaptureLocals Ψ cap.env L ρ ∧ arms = Arm.resolveLocalsList ρ arms0 ∧
      vs = root ∧ cap.closeR Rs = R ∧ cap.closeTy as = a ∧ cap.closeEff es = e ∧
      (∀ r, Rs = some r → r.Declared P [] Γ) ∧ Exhaustive P input (unguardedPats arms0) := by
  obtain ⟨cap',Γ,Φ,Rs,code0,as,es,L,ρ,hqeq,hcap,hbody,hL,hR,ha,he,hr⟩ := hq.open_zero
  have hpair := Closure.mk.inj hqeq
  cases hpair.1
  have htag : code0.isMatch = true := by
    have hh := congrArg Comp.isMatch hpair.2
    rw [Comp.isMatch_resolve] at hh
    exact hh.symm
  cases code0 <;> try cases htag
  rename_i root arms0
  obtain ⟨input,obs,ht,ho,hars,hx⟩ := hbody.match_arms hA rfl
  simp only [Comp.resolveLocals,HasTypeVQ.resolve_id ht] at hpair
  have hcomp := Comp.match.inj hpair.2
  exact ⟨Γ,Φ,Rs,root,obs,arms0,input,as,es,L,ρ,hcap,ht,ho,hars,hL,
    hcomp.2,hcomp.1,hR,ha,he,hr,hx⟩

theorem adequateArms_body {σ : PathEnv} {arms : List Arm} {n : Nat} {alts : List Alt} {guard : Option Comp} {body : Comp} (h : adequateArms σ arms)
    (hi : arms[n]? = some (.mk alts guard body)) : body.Adequate σ := by
  induction arms generalizing n with
  | nil => cases hi
  | cons a arms ih =>
    cases a with
    | mk as g m =>
      cases n with
      | zero => cases Option.some.inj hi; cases guard <;> exact h.2.1
      | succ n => cases g <;> exact ih h.2.2 hi

theorem Arm.ClosedList_body {nt nv : Nat} {arms : List Arm} {n : Nat} {alts : List Alt} {guard : Option Comp} {body : Comp} (h : Arm.ClosedList nt nv arms)
    (hi : arms[n]? = some (.mk alts guard body)) : body.ClosedAt nt (nv + Arm.bindersOf alts) := by
  induction arms generalizing n with
  | nil => cases hi
  | cons a arms ih =>
    cases a with
    | mk as g m =>
      cases n with
      | zero => cases Option.some.inj hi; cases guard <;> exact h.2.1
      | succ n => cases g <;> exact ih h.2.2 hi

/-- 束縛数0の腕への E_MatchBody。評価の成功を境界入力とし、到達を逆転から導く。 -/
theorem StateTyE.match_body_zero {P B σ Eb v cap arms n alts body k μ}
    (hA : Builtins.ValueAssumptions P B) (h : StateTyE P B σ Eb (.matchRun v cap arms n k μ))
    (hi : arms[n]? = some (.mk alts none body)) (hz : Arm.bindersOf alts = 0)
    (_hmatch : firstAlt v alts = some []) (heval : MatchPathsEvaluated v arms n) :
    StateTyE P B σ Eb (.run (.mk cap body) k μ) := by
  obtain ⟨Ψ,R,a,b,e,e1,hs,⟨vs,hv,hq⟩,he,hk,hva,hca,hprefix,hvg,har,hcl,hkc,hμc,hranges⟩ := h
  obtain ⟨Γ,Φ,Rs,root,obs,arms0,input,as,es,L,ρ,hcap,ht,ho,hars,hL,hea,hroot,hR,ha,hee,hr,hx⟩ := hq.match_source hA
  rw [hroot] at hv
  have hi' := hi
  rw [hea] at hi'
  obtain ⟨alts0,g0,body0,hi0,harmeq⟩ := Arm.resolveLocalsList_at hi'
  obtain ⟨healts,heguard,hebody⟩ := Arm.mk.inj harmeq
  have hg0 : g0 = none := by
    cases g0 with
    | none => rfl
    | some g => cases heguard
  subst g0
  cases healts
  have hbodyeq : body = body0.resolveLocals ρ := by simpa only [hz,upLocalSubst_zero] using hebody
  obtain ⟨δ,Ξ,hpat,hcap',hb⟩ := hars.capture_plain hcap ho hv hi0 hz (hea ▸ heval).unresolve
  have hd : δ = [] := List.eq_nil_of_length_eq_zero (hpat.2.1.trans hz)
  subst δ
  simp only [List.length_nil,bindParams,List.reverse_nil,List.map_nil,List.nil_append,
    liftMany_eq,Ty.shiftV_zero,Eff.shiftV_zero,localExtend,id_eq,
    show Ty.shiftV 0 0 = id from funext (fun t => t.shiftV_zero 0),
    show Pred.shiftV 0 0 = id from funext (fun p => p.shiftV_zero 0),Option.map_id,List.map_id] at hb
  have hAnn := hq.annotation
  rw [←ha,←hee] at hAnn
  have hdst := ClosureTy.capture_resolved_closed hcap' hb hL hAnn hR hr
  rw [ha,hee,←hbodyeq] at hdst
  have had : body.Adequate σ := adequateArms_body har hi
  have hclosed : body.ClosedAt 0 cap.values.length := by
    simpa only [hz,Nat.add_zero] using Arm.ClosedList_body hcl.2 hi
  have hrarm := hranges.2.2.1.lookup hi
  exact ⟨Ψ,R,a,b,e,e1,hs,hdst,he,hk,⟨hca,had⟩,⟨hcl.1,hclosed⟩,hkc,hμc,
    ⟨⟨hranges.2.1,hrarm.2.1⟩,hranges.2.2.2.1,hranges.2.2.2.2⟩⟩

theorem StateTy.guard_true {P B σ q v cap arms next body k μ}
    (hA : Builtins.SubstitutionAssumptions P B)
    (h : StateTy P B σ (.run q (.guardF v cap arms next body :: k) μ))
    (hv : q.view = .ret (.const (.boolean true))) : StateTy P B σ (.run body k μ) := by
  obtain ⟨hσ,Eb,hEb,hs⟩ := h
  exact ⟨hσ,Eb,hEb,hs.guard_true hA hv⟩

theorem StateTy.guard_false {P B σ q v cap arms next body k μ}
    (h : StateTy P B σ (.run q (.guardF v cap arms next body :: k) μ))
    (hv : q.view = .ret (.const (.boolean false))) : StateTy P B σ (.matchRun v cap arms next k μ) := by
  obtain ⟨hσ,Eb,hEb,hs⟩ := h
  exact ⟨hσ,Eb,hEb,hs.guard_false hv⟩

theorem StateTy.match_start {P B σ q v arms k μ} (hA : Builtins.ValueAssumptions P B)
    (h : StateTy P B σ (.run q k μ)) (hv : q.view = .match v arms) :
    StateTy P B σ (.matchRun v q.capture arms 0 k μ) := by
  obtain ⟨hσ,Eb,hEb,hs⟩ := h
  exact ⟨hσ,Eb,hEb,hs.match_start hA hv⟩

theorem StateTy.match_skip {P B σ v cap arms n alts guard body k μ}
    (h : StateTy P B σ (.matchRun v cap arms n k μ))
    (hi : arms[n]? = some (.mk alts guard body)) (hf : firstAlt v alts = none) :
    StateTy P B σ (.matchRun v cap arms (n+1) k μ) := by
  obtain ⟨hσ,Eb,hEb,hs⟩ := h
  exact ⟨hσ,Eb,hEb,hs.match_skip hi hf⟩

theorem StateTy.match_body_zero {P B σ v cap arms n alts body k μ}
    (hA : Builtins.ValueAssumptions P B) (h : StateTy P B σ (.matchRun v cap arms n k μ))
    (hi : arms[n]? = some (.mk alts none body)) (hz : Arm.bindersOf alts = 0)
    (hm : firstAlt v alts = some []) (he : MatchPathsEvaluated v arms n) :
    StateTy P B σ (.run (.mk cap body) k μ) := by
  obtain ⟨hσ,Eb,hEb,hs⟩ := h
  exact ⟨hσ,Eb,hEb,hs.match_body_zero hA hi hz hm he⟩

end
end Benitoite.Release.Refinement
