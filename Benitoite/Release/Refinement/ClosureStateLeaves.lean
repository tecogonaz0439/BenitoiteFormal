import Benitoite.Release.Refinement.ClosureCallInputs
import Benitoite.Release.Refinement.HandlerOperation
import Benitoite.Release.Refinement.CallBodyScope
import Benitoite.Release.Refinement.MethodClosure
import Benitoite.Release.Refinement.SuperClosure
import Benitoite.Release.Refinement.RangeScopedRuntime
import Benitoite.Release.Refinement.RangeScopeCodeSubst
import Benitoite.Release.Refinement.RuntimeRangeClosure

/-! # 全引数の呼出しと状態の葉（設計書 01-12「State typing with refinements」） -/
namespace Benitoite.Release.Refinement
noncomputable section

private theorem ranges_markPush {k : Cont} (h : k.RangesClosed) : (markPush k).RangesClosed := by
  cases k with
  | nil => exact Cont.rangesClosed_nil.cons True.intro
  | cons f k =>
    cases f <;> first | exact h | exact h.cons True.intro

private theorem superStep_ranges (P : Program) (hP : P.WellFormed)
    (v : Val) (hv : v.RangesScoped 0) (w : Val) (hs : v.superStep P = some w) :
    w.RangesScoped 0 := by
  cases v <;> try (simp only [Val.superStep] at hs; cases hs)
  case super dv s =>
    cases dv
    case dict i us vs xs =>
      cases hx : RangeIx.closedList? xs with
      | none =>
        cases hi : P.impls i <;> simp only [Val.superStep, hi, hx] at hs <;> cases hs
      | some rsI =>
      have hxs := RangeIx.closedList?_eq_some hx
      subst hxs
      cases hi : P.impls i with
      | none => simp only [Val.superStep, hi, hx] at hs; cases hs
      | some id =>
        cases hu : id.supers s with
        | none => simp only [Val.superStep, hi, hx, hu, Option.map_none, ite_self] at hs; cases hs
        | some u =>
          by_cases hl : rsI.length = id.rparams.length
          · simp only [Val.superStep, hi, hx, hu, hl, ite_true, Option.map_some, Option.some.injEq] at hs
            subst w
            have hsrc := ((hP.impls i id hi).2.2.2.2.2.1 s u hu).rangesScoped
            have hinst : (u.instR rsI).RangesScoped 0 := by
              cases rsI with
              | nil =>
                have hk : id.rparams.length = 0 := by simpa using hl.symm
                simpa only [Val.instR, Val.substR, hk] using hsrc
              | cons r rs =>
                exact Val.RangesScoped.mapRangesN_of (hl ▸ hsrc) (fun j hj => by
                  simp [rangeAt, List.getElem?_eq_getElem hj, RangeIx.Bound])
            have hsub := Val.RangesScoped.substTyAt (u.instR rsI) hinst 0 us [] hv.1
              (by intro e he; cases he)
            exact Val.RangesScoped.closeVal hsub _
              (Capture.rangesClosed_empty_scope.extendMany_scope hv.2.1)
          · simp only [Val.superStep, hi, hx, hl, ite_false] at hs; cases hs
    case super dv s0 =>
      change ((Val.super dv s0).superStep P).map (fun x => Val.super x s) = some w at hs
      obtain ⟨w0, hs0, rfl⟩ := Option.map_eq_some_iff.mp hs
      exact superStep_ranges P hP (.super dv s0) hv w0 hs0
    all_goals (simp only [Val.superStep] at hs; cases hs)
termination_by structural v

theorem Closure.Adequate.apply {σ : PathEnv} {q : Closure} {vs : List Val}
    (hq : q.Adequate σ) (hv : adequateVals σ vs) : (q.apply vs).Adequate σ := by
  cases q with
  | mk cap body => exact ⟨hq.1.extendMany hv,hq.2⟩

theorem Closure.ClosedAt.apply {q : Closure} {vs : List Val}
    (hq : q.ClosedAt vs.length) (hv : ∀ v ∈ vs, v.Ground) : (q.apply vs).ClosedAt 0 := by
  cases q with
  | mk cap body =>
    refine ⟨hq.1.extendMany hv,?_⟩
    simpa only [Closure.apply,Closure.capture,Closure.code,Capture.extendMany_values,
      List.length_append,List.length_map,List.length_reverse,Nat.add_zero,Nat.zero_add,Nat.add_comm] using hq.2

/-- 閉じた型付き値を空捕捉で閉じても、同じ型で利用できる。 -/
theorem HasTypeVQ.close_empty_typed {P B Ψ v T}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (hw : Ψ.WF) (hs : Ψ.Sorted) (hd : StoreTy.Declared P Ψ)
    (hv : HasTypeVQ P B Ψ Qempty [] [] [] v T) :
    HasTypeVQ P B Ψ Qempty [] [] [] (closeVal Capture.empty v) T := by
  have ha := open_value_annotation hw hs hd (CaptureContextRegular.empty P []) hv
  have hc := close_value_typed (hranges := by trivial) hP hPB hB hw hs hd (CaptureOk.empty P B Ψ none) hv
  have he : Capture.empty.closeTy T = T.norm := Ty.subst_values_of_wf_zero ha.wf _
  rw [he] at hc
  exact hc.convert (Ty.norm_idem T) ha

/-- 空捕捉で閉じて得た実行時の閉包を、元状態の同じ契約で適用する。 -/
theorem StateTyR.lambda_beta_all {P B σ Eb A q k μ f runtime body vs}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyR P B σ Eb A (.run q k μ))
    (hv : q.view = .app f vs) (hc : closeVal Capture.empty f = .closure runtime body)
    (hlen : vs.length = runtime.arity) :
    Step P B σ (.run q k μ) none (.run (body.apply vs) (markPush k) μ) ∧
      StateTyR P B σ Eb A (.run (body.apply vs) (markPush k) μ) := by
  have hstateRanges := h.rangesClosed
  obtain ⟨Ψ,R,a,b,ε,e,hs,hq,he,hk,had,hclosed,hkc,hμc,hranges⟩ := h
  have hread : ∀ v ∈ q.view.readValues, v.Ground := fun v hv => hq.view_read_ground hclosed hv
  have hg : ∀ v ∈ vs, v.Ground := by
    intro v hm
    apply hread
    rw [hv]
    exact List.mem_cons_of_mem _ hm
  have hfg : f.Ground := by
    apply hread
    rw [hv]
    exact List.mem_cons_self
  have hcode := hq.app_view_typed (hranges := hstateRanges.1) hP hPB hB hs.wf hs.sorted hs.declared hv
  obtain ⟨t,r,g,⟨hr,hbody⟩,hargs,hle,hcov⟩ :=
    hcode.call_inputs hs.wf hs.sorted hs.declared rfl rfl rfl rfl rfl
      (fun t => Tel.RuntimeShape runtime t ∧ DependentClosureTy P B Ψ body t) (by
        intro T hf
        have hf' := hf.close_empty_typed hP hPB hB hs.wf hs.sorted hs.declared
        obtain ⟨t,u,ha,hr,hb,hu,rel⟩ := hf'.inv_closure hc
        exact ⟨t,u,ha,hu,rel,hr,hb⟩)
  have hdst := hbody.apply_all hP hPB hB hs hargs hg
  obtain ⟨hdst,hsub⟩ := hdst.widen_atoms (he.covers.trans hcov)
  have hcont := (ContTy.K_Sub hk hle).markPush hargs.resultAnnotation
  have had' := Closure.view_adequate had
  rw [hv] at had'
  have hfc := hcode.read_values f (by simp [Comp.readValues])
  obtain ⟨ft,hft⟩ := hfc
  have hclosedf := hft.close_ground (CaptureOk.empty P B Ψ none) rfl
    (by trivial) (by exact hfg)
  rw [hc] at hclosedf
  have hadeq := closeVal_adequate (cap := Capture.empty) (v := f) (by trivial) had'.1
  rw [hc] at hadeq
  have hcl : body.ClosedAt vs.length := by
    simpa only [telBinders_arity,←hlen] using hclosedf.2
  refine ⟨.E_Lam hv hc hlen,⟨Ψ,some r,r,b,ε,_,hs,hdst,hsub,hcont,?_,?_,hkc.markPush,hμc,?_⟩⟩
  · exact Closure.Adequate.apply hadeq had'.2
  · exact Closure.ClosedAt.apply hcl hg
  · have hvscope := hranges.1.view
    rw [hv] at hvscope
    have hfsc := Val.RangesScoped.closeVal hvscope.1 Capture.empty Capture.rangesClosed_empty_scope
    rw [hc] at hfsc
    exact ⟨hfsc.2.apply_scope hvscope.2, ranges_markPush hranges.2.1, hranges.2.2⟩

/-- 結果型を固定した `StateTyR.lambda_beta_all` から、結果型を存在量化した形を得る。 -/
theorem StateTyE.lambda_beta_all {P B σ Eb q k μ f runtime body vs}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyE P B σ Eb (.run q k μ))
    (hv : q.view = .app f vs) (hc : closeVal Capture.empty f = .closure runtime body)
    (hlen : vs.length = runtime.arity) :
    Step P B σ (.run q k μ) none (.run (body.apply vs) (markPush k) μ) ∧
      StateTyE P B σ Eb (.run (body.apply vs) (markPush k) μ) := by
  obtain ⟨A, h⟩ := h.exists_result
  exact And.imp (fun x => x) StateTyR.toE (StateTyR.lambda_beta_all hP hPB hB h hv hc hlen)

theorem StateTyE.dependent_beta_all {P B σ Eb q k μ runtime body vs}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyE P B σ Eb (.run q k μ))
    (hv : q.view = .app (.closure runtime body) vs)
    (hlen : vs.length = runtime.arity) :
    Step P B σ (.run q k μ) none (.run (body.apply vs) (markPush k) μ) ∧
      StateTyE P B σ Eb (.run (body.apply vs) (markPush k) μ) :=
  h.lambda_beta_all hP hPB hB hv rfl hlen

theorem StateTy.dependent_beta_all {P B σ q k μ runtime body vs}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTy P B σ (.run q k μ))
    (hv : q.view = .app (.closure runtime body) vs)
    (hlen : vs.length = runtime.arity) :
    Step P B σ (.run q k μ) none (.run (body.apply vs) (markPush k) μ) ∧
      StateTy P B σ (.run (body.apply vs) (markPush k) μ) := by
  obtain ⟨hσ,Eb,hEb,h⟩ := h
  obtain ⟨hstep,hdst⟩ := h.dependent_beta_all hP hPB hB hv hlen
  exact ⟨hstep,hσ,Eb,hEb,hdst⟩

theorem ContTy.let_inv {P B σ Ψ R ε frames a b Eb Re}
    (h : ContTy P B σ Ψ R ε frames a b Eb Re) :
    ∀ n k, frames = .letF n :: k →
      ∃ x c e1, ClosureTy P B Ψ [x] (R.map (Ty.shiftV 1 0)) n
        (c.shiftV 1 0) (Eff.shiftV 1 0 e1) ∧ n.Adequate σ ∧
        Ty.Annotation P [] [] x ∧ Ty.LeQ P [] [] a x ∧ Eff.Sub e1 ε ∧
        ContTy P B σ Ψ R ε k c b Eb Re := by
  match h with
  | .K_Let hq had ha he hk => intro n k hh; cases hh; exact ⟨_,_,_,hq,had,ha,.refl,he,hk⟩
  | .K_Sub hk hl =>
    intro n k hh
    obtain ⟨x,c,e1,hq,had,ha,hax,he,hk⟩ := hk.let_inv n k hh
    exact ⟨x,c,e1,hq,had,ha,.trans hl hax,he,hk⟩
  | .K_Empty .. | .K_Mark .. | .K_Update .. | .K_Release .. | .K_Handle .. |
    .K_Handle_Fail .. | .K_Drop .. | .K_Guard .. => intro n k hh; cases hh
termination_by structural h

theorem StateTyR.let_step {P B σ Eb A q k μ m n}
    (h : StateTyR P B σ Eb A (.run q k μ)) (hv : q.view = .letIn m n) :
    Step P B σ (.run q k μ) none
      (.run (.mk q.capture m) (.letF (.mk q.capture n) :: k) μ) ∧
    StateTyR P B σ Eb A (.run (.mk q.capture m) (.letF (.mk q.capture n) :: k) μ) := by
  obtain ⟨Ψ,R,a,b,ε,e,hs,hq,he,hk,had,hclosed,hkc,hμc,hranges⟩ := h
  cases q with
  | mk cap code =>
    cases code
    case letIn m0 n0 =>
      cases hv
      have hback : (Closure.mk cap n).Adequate σ := ⟨had.1,had.2.2⟩
      obtain ⟨a',e',hfront,he',hcont⟩ := e_let_post hs.wf hs.sorted hs.declared hq he hk rfl hback
      refine ⟨.E_Let rfl,⟨Ψ,R,a',b,ε,e',hs,hfront,he',hcont,?_,?_,?_,hμc,?_⟩⟩
      · exact ⟨had.1,had.2.1⟩
      · exact ⟨hclosed.1,hclosed.2.1⟩
      · intro f hf
        rcases List.mem_cons.mp hf with rfl | hf
        · exact ⟨hclosed.1,hclosed.2.2⟩
        · exact hkc f hf
      · exact ⟨⟨hranges.1.1,hranges.1.2.1⟩,
          hranges.2.1.cons ⟨hranges.1.1,hranges.1.2.2⟩,hranges.2.2⟩
    case checkAt k o sh bs p v ix =>
      cases bs <;> (simp only [Closure.view,Closure.code] at hv; injection hv)
    all_goals (simp only [Closure.view,Closure.code] at hv; injection hv)

/-- 結果型を固定した `StateTyR.let_step` から、結果型を存在量化した形を得る。 -/
theorem StateTyE.let_step {P B σ Eb q k μ m n}
    (h : StateTyE P B σ Eb (.run q k μ)) (hv : q.view = .letIn m n) :
    Step P B σ (.run q k μ) none
      (.run (.mk q.capture m) (.letF (.mk q.capture n) :: k) μ) ∧
    StateTyE P B σ Eb (.run (.mk q.capture m) (.letF (.mk q.capture n) :: k) μ) := by
  obtain ⟨A, h⟩ := h.exists_result
  exact And.imp (fun x => x) StateTyR.toE (StateTyR.let_step h hv)

theorem ContTy.apply_let {P B σ Ψ μ R ε k a b Eb q v}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (hs : StoreOk P B σ Ψ μ)
    (hk : ContTy P B σ Ψ R ε (.letF q :: k) a b Eb none)
    (hv : HasTypeVQ P B Ψ Qempty [] [] [] v a) (hg : v.Ground) :
    ∃ c e1, ClosureTy P B Ψ [] R (q.apply [v]) c e1 ∧ Eff.Sub e1 ε ∧
      ContTy P B σ Ψ R ε k c b Eb none ∧ q.Adequate σ := by
  obtain ⟨x,c,e1,hq,had,hx,hax,he,hkt⟩ := hk.let_inv q k rfl
  have hvx := HasTypeVQ.V_Sub hv hax hx.wf hx.sorted hx.declared
  have hdst := hq.apply_all hP hPB hB hs (.cons hvx .nil)
    (by intro w hw; cases List.mem_singleton.mp hw; exact hg)
  have hRwf := hk.return_wf rfl
  have hRshift : R.map (Ty.shiftV 1 0) = R := by
    cases hr : R with
    | none => rfl
    | some r => exact congrArg some (Ty.shiftV_of_wf_zero (hRwf r hr) 1 0)
  have hRn := hq.return_normal
  rw [hRshift] at hRn
  let ν := (Capture.empty.extendMany [v]).env
  have hRsubst : R.map (substTyValues ν) = R := by
    cases hr : R with
    | none => rfl
    | some r => exact congrArg some ((Ty.subst_values_of_wf_zero (hRwf r hr) ν).trans (hRn r hr))
  have hann := hq.annotation
  have hcwf : c.WF 0 0 0 := Ty.wf_shiftV_rev (nv := 0) (k := 1) (c := 0) (by omega)
    (by simpa only [Refinement.bindParams,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.map_cons,List.map_nil,List.length_cons,List.length_nil,Nat.reduceAdd,List.length_map,
      List.length_append,List.length_nil] using hann.wf.1)
  have hewf : e1.WF 0 0 0 := Eff.wf_shiftV_rev (nv := 0) (k := 1) (c := 0) (by omega)
    (by simpa only [Refinement.bindParams,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.map_cons,List.map_nil,List.length_cons,List.length_nil,Nat.reduceAdd,List.length_map,
      List.length_append,List.length_nil] using hann.wf.2.1)
  have hecan : e1.Canonical := Eff.canonical_shiftV_rev hann.wf.2.2
  change ClosureTy P B Ψ [] ((R.map (Ty.shiftV 1 0)).map (substTyValues ν)) (q.apply [v])
    (substTyValues ν (c.shiftV 1 0)) (substEffValues ν (Eff.shiftV 1 0 e1)) at hdst
  rw [hRshift,hRsubst,Ty.shiftV_of_wf_zero hcwf,Ty.subst_values_of_wf_zero hcwf,
    Eff.shiftV_of_wf_zero hewf,Eff.subst_values_of_wf_zero hewf hecan] at hdst
  exact ⟨c.norm,e1,hdst,he,.K_Sub hkt (.convert (Ty.norm_idem _)),had⟩

theorem StateTyR.return_step {P B σ Eb A q k μ n v}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyR P B σ Eb A (.run q (.letF n :: k) μ)) (hview : q.view = .ret v) :
    Step P B σ (.run q (.letF n :: k) μ) none (.run (n.apply [v]) k μ) ∧
      StateTyR P B σ Eb A (.run (n.apply [v]) k μ) := by
  have hstateRanges := h.rangesClosed
  obtain ⟨Ψ,R,a,b,ε,e,hs,hq,he,hk,had,hclosed,hkc,hμc,hranges⟩ := h
  have hv := hq.ret_view_typed (hranges := hstateRanges.1) hP hPB hB hs.wf hs.sorted hs.declared hview
  have hg : v.Ground := hq.view_read_ground hclosed (by rw [hview]; exact List.mem_cons_self)
  obtain ⟨c,e1,hdst,he1,hkt,hnad⟩ := hk.apply_let hP hPB hB hs hv hg
  have hva := Closure.view_adequate had
  rw [hview] at hva
  have hnc : n.ClosedAt 1 := hkc _ List.mem_cons_self
  refine ⟨.E_Return hview,⟨Ψ,R,c,b,ε,e1,hs,hdst,he1,hkt,?_,?_,?_,hμc,?_⟩⟩
  · exact Closure.Adequate.apply hnad ⟨hva,trivial⟩
  · exact Closure.ClosedAt.apply hnc (by intro w hw; cases List.mem_singleton.mp hw; exact hg)
  · exact fun f hf => hkc f (List.mem_cons_of_mem _ hf)
  · have hvscope := hranges.1.view
    rw [hview] at hvscope
    exact ⟨Closure.RangesClosed.apply_scope hranges.2.1.head ⟨hvscope,True.intro⟩,
      hranges.2.1.tail,hranges.2.2⟩

/-- 結果型を固定した `StateTyR.return_step` から、結果型を存在量化した形を得る。 -/
theorem StateTyE.return_step {P B σ Eb q k μ n v}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyE P B σ Eb (.run q (.letF n :: k) μ)) (hview : q.view = .ret v) :
    Step P B σ (.run q (.letF n :: k) μ) none (.run (n.apply [v]) k μ) ∧
      StateTyE P B σ Eb (.run (n.apply [v]) k μ) := by
  obtain ⟨A, h⟩ := h.exists_result
  exact And.imp (fun x => x) StateTyR.toE (StateTyR.return_step hP hPB hB h hview)

theorem StateTyR.mark_step {P B σ Eb A q k μ v}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyR P B σ Eb A (.run q (.mark :: k) μ)) (hview : q.view = .ret v) :
    Step P B σ (.run q (.mark :: k) μ) none (.run (Closure.pure (.ret v)) k μ) ∧
      StateTyR P B σ Eb A (.run (Closure.pure (.ret v)) k μ) := by
  have hstateRanges := h.rangesClosed
  obtain ⟨Ψ,R,a,b,ε,e,hs,hq,he,hk,had,hclosed,hkc,hμc,hranges⟩ := h
  have hv := hq.ret_view_typed (hranges := hstateRanges.1) hP hPB hB hs.wf hs.sorted hs.declared hview
  have ha := open_value_annotation hs.wf hs.sorted hs.declared (CaptureContextRegular.empty P []) hv
  obtain ⟨r,R',hR,hle,hkt⟩ := hk.mark_inv k rfl
  obtain ⟨R'',hn,hkt⟩ := hkt.normal_return_tail rfl a ha hq.result_normal hle
  have hr := hkt.return_annotation rfl
  have hempty : Ty.Annotation P [] [] (.dependentFn (.done a Eff.empty)) :=
    ⟨⟨ha.wf,trivial,rfl⟩,⟨ha.sorted,trivial⟩,⟨ha.declared,trivial⟩⟩
  have hdst := ClosureTy.pure (HasTypeCQ.C_Return (R := R'') hv) hempty
    (fun r hr' => ⟨(hr r hr').wf,(hr r hr').declared⟩) hq.result_normal hn
  have hva := Closure.view_adequate had
  rw [hview] at hva
  have hvg : v.Ground := hq.view_read_ground hclosed (by rw [hview]; exact List.mem_cons_self)
  refine ⟨.E_Mark hview,⟨Ψ,R'',a,b,ε,Eff.empty,hs,hdst,?_,hkt,⟨trivial,hva⟩,
    ⟨trivial,hvg⟩,fun f hf => hkc f (List.mem_cons_of_mem _ hf),hμc,?_⟩⟩
  · constructor
    · intro a ha; cases ha
    · intro t ht; obtain ⟨u,hu,_⟩ := ht; cases hu
  · have hvscope := hranges.1.view
    rw [hview] at hvscope
    exact ⟨Closure.pure_rangesClosed hvscope,hranges.2.1.tail,hranges.2.2⟩

/-- 結果型を固定した `StateTyR.mark_step` から、結果型を存在量化した形を得る。 -/
theorem StateTyE.mark_step {P B σ Eb q k μ v}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyE P B σ Eb (.run q (.mark :: k) μ)) (hview : q.view = .ret v) :
    Step P B σ (.run q (.mark :: k) μ) none (.run (Closure.pure (.ret v)) k μ) ∧
      StateTyE P B σ Eb (.run (Closure.pure (.ret v)) k μ) := by
  obtain ⟨A, h⟩ := h.exists_result
  exact And.imp (fun x => x) StateTyR.toE (StateTyR.mark_step hP hPB hB h hview)

theorem StateTyR.fun_step_ranges {P B σ Eb A q k μ f d ts es rs ws}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyR P B σ Eb A (.run q k μ))
    (hv : q.view = .app (.fnRef f ts es (rs.map RangeIx.fixed)) ws) (hd : P.defs f = some d)
    (hws : ws.length = d.params.length) (hts : ts.length = d.ntys) (hes : es.length = d.neffs) :
    Step P B σ (.run q k μ) none
      (.run (.mk (Capture.empty.extendMany ws) ((d.body.instR rs).substTy ts es)) (markPush k) μ) ∧
    StateTyR P B σ Eb A
      (.run (.mk (Capture.empty.extendMany ws) ((d.body.instR rs).substTy ts es)) (markPush k) μ)
 := by
  have hstateRanges := h.rangesClosed
  obtain ⟨Ψ,R,a,b,ε,e,hs,hq,he,hk,had,hclosed,hkc,hμc,hranges⟩ := h
  have hread : (Val.fnRef f ts es (rs.map RangeIx.fixed)) ∈ q.view.readValues := by rw [hv]; exact List.mem_cons_self
  obtain ⟨T,hfn⟩ := hq.view_read_typed (hranges := hstateRanges.1) hP hPB hB hs.wf hs.sorted hs.declared hread
  obtain ⟨hrange,hi,_⟩ := hfn.fun_body_input_ranges rfl rfl rfl hd
  have hcode := hq.app_view_typed (hranges := hstateRanges.1) hP hPB hB hs.wf hs.sorted hs.declared hv
  have hg : ∀ v ∈ ws, v.Ground := by
    intro v hm; apply hq.view_read_ground hclosed; rw [hv]; exact List.mem_cons_of_mem _ hm
  obtain ⟨r,g,hdst,hle,hcov⟩ := hcode.fun_apply_all_ranges hP hPB hB hs rfl hd hg
  have hann := hdst.annotation
  have hr : Ty.Annotation P [] [] r := ⟨hann.wf.1,hann.sorted.1,hann.declared.1⟩
  obtain ⟨hdst,hsub⟩ := hdst.widen_atoms (he.covers.trans hcov)
  have hbody := (hP.defs f d hd).2.2.instR hrange.1 hrange.2.2
  rw [←hts] at hbody
  have hbody' := Comp.SourceScoped.runtime_inst (ts := ts) (es := es) (c := 0)
    (by simpa only [Nat.zero_add] using hbody) (fun t ht => (hi.types t ht).wf)
    (fun e he => (hi.rows e he).wf.2.2.2.1) hi.ordinary σ
  have hva := Closure.view_adequate had
  rw [hv] at hva
  refine ⟨.E_Fun hv hd hws hts hes,
    ⟨Ψ,some r,r,b,ε,_,hs,hdst,hsub,(ContTy.K_Sub hk hle).markPush hr,?_,?_,hkc.markPush,hμc,?_⟩⟩
  · exact ⟨(show Capture.Adequate σ Capture.empty from trivial).extendMany hva.2,hbody'.2⟩
  · refine ⟨(show Capture.Closed Capture.empty from trivial).extendMany hg,?_⟩
    change ((d.body.instR rs).substTy ts es).ClosedAt 0 ((Capture.empty.extendMany ws).values.length+0)
    rw [Capture.extendMany_values]
    simpa only [Comp.substTy,Capture.empty,Capture.values,List.length_append,List.length_map,
      List.length_reverse,List.length_nil,Nat.add_zero,←hws] using hbody'.1
  · have hvscope := hranges.1.view
    rw [hv] at hvscope
    exact ⟨⟨Capture.rangesClosed_empty_scope.extendMany_scope hvscope.2,
      Comp.RangesScoped.substTyAt _ hbody.rangesScoped 0 ts es hvscope.1.1 hvscope.1.2.1⟩,
      ranges_markPush hranges.2.1,hranges.2.2⟩

/-- 結果型を固定した `StateTyR.fun_step_ranges` から、結果型を存在量化した形を得る。 -/
theorem StateTyE.fun_step_ranges {P B σ Eb q k μ f d ts es rs ws}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyE P B σ Eb (.run q k μ))
    (hv : q.view = .app (.fnRef f ts es (rs.map RangeIx.fixed)) ws) (hd : P.defs f = some d)
    (hws : ws.length = d.params.length) (hts : ts.length = d.ntys) (hes : es.length = d.neffs) :
    Step P B σ (.run q k μ) none
      (.run (.mk (Capture.empty.extendMany ws) ((d.body.instR rs).substTy ts es)) (markPush k) μ) ∧
    StateTyE P B σ Eb
      (.run (.mk (Capture.empty.extendMany ws) ((d.body.instR rs).substTy ts es)) (markPush k) μ)
 := by
  obtain ⟨A, h⟩ := h.exists_result
  exact And.imp (fun x => x) StateTyR.toE (StateTyR.fun_step_ranges hP hPB hB h hv hd hws hts hes)

theorem StateTyE.fun_step {P B σ Eb q k μ f d ts es ws}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyE P B σ Eb (.run q k μ))
    (hv : q.view = .app (.fnRef f ts es) ws) (hd : P.defs f = some d)
    (hws : ws.length = d.params.length) (hts : ts.length = d.ntys) (hes : es.length = d.neffs) :
    Step P B σ (.run q k μ) none
      (.run (.mk (Capture.empty.extendMany ws) (d.body.substTy ts es)) (markPush k) μ) ∧
    StateTyE P B σ Eb
      (.run (.mk (Capture.empty.extendMany ws) (d.body.substTy ts es)) (markPush k) μ)
 := by
  simpa only [Comp.instR_nil] using h.fun_step_ranges (rs := []) hP hPB hB hv hd hws hts hes

/-- 範囲を具体化し、型・行を代入したメソッド本体への遷移と保存。 -/
theorem StateTyR.method_step_ranges {P B σ Eb A q k μ i us vs rsI name ss es ws rs id cd ms body}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyR P B σ Eb A (.run q k μ))
    (hv : q.view = .meth (.dict i us vs (List.map RangeIx.fixed rsI)) name ss es ws (List.map RangeIx.fixed rs))
    (hid : P.impls i = some id) (hbody : id.methods name = some body)
    (hcl : P.classes id.cls = some cd) (hm : cd.methods name = some ms)
    (hws : ws.length = ms.params.length) (hvs : vs.length = id.dictTys.length)
    (hus : us.length = id.tparams.length) (hss : ss.length = ms.tparams.length)
    (hes : es.length = ms.neffs) :
    Step P B σ (.run q k μ) none
      (.run (.mk (Capture.empty.extendMany (vs++ws)) (((body.substR ms.rkinds.length rsI).instR rs).substTy (ss++us) es)) (markPush k) μ) ∧
    StateTyR P B σ Eb A
      (.run (.mk (Capture.empty.extendMany (vs++ws)) (((body.substR ms.rkinds.length rsI).instR rs).substTy (ss++us) es)) (markPush k) μ) := by
  have hstateRanges := h.rangesClosed
  obtain ⟨Ψ,R,a,b,ε,e,hs,hq,he,hk,had,hclosed,hkc,hμc,hranges⟩ := h
  have hvscope := hranges.1.view
  rw [hv] at hvscope
  have huranges := Comp.RangesScoped.method_dict_types hvscope
  have hcode := hq.method_view_typed_ranges (hranges := hstateRanges.1) hP hPB hB hs.wf hs.sorted hs.declared hv
  have hvg : (Val.dict i us vs (List.map RangeIx.fixed rsI)).Ground := hq.view_read_ground hclosed (by rw [hv]; exact List.mem_cons_self)
  have hgv : ∀ v ∈ vs, v.Ground := fun v hv => hvg.2.1.member hv
  have hgw : ∀ v ∈ ws, v.Ground := by
    intro v hm; apply hq.view_read_ground hclosed; rw [hv]; exact List.mem_cons_of_mem _ hm
  obtain ⟨id',cd',ms',body',r,g,hi',hc',hm',hb',hdst,hle,hcov⟩ :=
    hcode.method_apply_all_ranges hP hPB hB hs rfl rfl rfl rfl rfl hgv hgw huranges
  cases Option.some.inj (hi'.symm.trans hid)
  cases Option.some.inj (hc'.symm.trans hcl)
  cases Option.some.inj (hm'.symm.trans hm)
  cases Option.some.inj (hb'.symm.trans hbody)
  obtain ⟨id0,cl0,cd0,ms0,τ,hi0,hc0,hm0,hcls0,_,_,inp,_,_,hfit,hI⟩ := hcode.method_body_input_ranges rfl huranges
  cases Option.some.inj (hi0.symm.trans hid)
  subst cl0
  cases Option.some.inj (hc0.symm.trans hcl)
  cases Option.some.inj (hm0.symm.trans hm)
  have hsrc := (hP.impls i id hid).2.2.2.2.2.2 cd name ms body hcl hm hbody
  have hsrcR := (hsrc.substR hI.1 hI.2.2).instR hfit.1 hfit.2.2
  have hsrc' : ((body.substR ms.rkinds.length rsI).instR rs).SourceScoped 0 (0+(ss++us).length) ms.neffs (id.dictTys.length+ms.params.length) := by
    simpa only [List.length_append,hss,hus,Nat.zero_add] using hsrcR
  have hscope := hsrc'.runtime_inst inp.typeWF inp.rowWF inp.typeKinds.ordinary σ
  have hann := hdst.annotation
  have hr : Ty.Annotation P [] [] r := ⟨hann.wf.1,hann.sorted.1,hann.declared.1⟩
  obtain ⟨hdst,hsub⟩ := hdst.widen_atoms (he.covers.trans hcov)
  have hva := Closure.view_adequate had
  rw [hv] at hva
  have hg : ∀ v ∈ vs++ws, v.Ground := by
    intro v hv; rcases List.mem_append.mp hv with hv | hv
    · exact hgv v hv
    · exact hgw v hv
  refine ⟨.E_Meth (rs := rs) (rsI := rsI) hv hid hbody hcl hm hws hvs hus hss hes,
    ⟨Ψ,some r,r,b,ε,_,hs,hdst,hsub,(ContTy.K_Sub hk hle).markPush hr,?_,?_,hkc.markPush,hμc,?_⟩⟩
  · have hvaw : adequateVals σ (vs++ws) := by
      have hav : adequateVals σ vs := hva.1
      have haw : adequateVals σ ws := hva.2
      have happ : ∀ (xs : List Val), adequateVals σ xs → adequateVals σ (xs++ws) := by
        intro xs
        induction xs with
        | nil => intro _; exact haw
        | cons v xs ih => intro hx; exact ⟨hx.1,ih hx.2⟩
      exact happ vs hav
    exact ⟨(show Capture.Adequate σ Capture.empty from trivial).extendMany hvaw,hscope.2⟩
  · refine ⟨(show Capture.Closed Capture.empty from trivial).extendMany hg,?_⟩
    change (((body.substR ms.rkinds.length rsI).instR rs).substTy (ss++us) es).ClosedAt 0 ((Capture.empty.extendMany (vs++ws)).values.length+0)
    rw [Capture.extendMany_values]
    simpa only [Comp.substTy,Capture.empty,Capture.values,List.length_append,List.length_map,
      List.length_reverse,List.length_nil,Nat.add_zero,hvs,hws] using hscope.1
  · exact ⟨⟨Capture.rangesClosed_empty_scope.extendMany_scope
        (hvscope.1.2.1.append hvscope.2.2.2.1),
      Comp.RangesScoped.substTyAt ((body.substR ms.rkinds.length rsI).instR rs) hsrcR.rangesScoped 0 (ss++us) es inp.typeRanges inp.rowRanges⟩,
      ranges_markPush hranges.2.1,hranges.2.2⟩

/-- 結果型を固定した `StateTyR.method_step_ranges` から、結果型を存在量化した形を得る。 -/
theorem StateTyE.method_step_ranges {P B σ Eb q k μ i us vs rsI name ss es ws rs id cd ms body}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyE P B σ Eb (.run q k μ))
    (hv : q.view = .meth (.dict i us vs (List.map RangeIx.fixed rsI)) name ss es ws (List.map RangeIx.fixed rs))
    (hid : P.impls i = some id) (hbody : id.methods name = some body)
    (hcl : P.classes id.cls = some cd) (hm : cd.methods name = some ms)
    (hws : ws.length = ms.params.length) (hvs : vs.length = id.dictTys.length)
    (hus : us.length = id.tparams.length) (hss : ss.length = ms.tparams.length)
    (hes : es.length = ms.neffs) :
    Step P B σ (.run q k μ) none
      (.run (.mk (Capture.empty.extendMany (vs++ws)) (((body.substR ms.rkinds.length rsI).instR rs).substTy (ss++us) es)) (markPush k) μ) ∧
    StateTyE P B σ Eb
      (.run (.mk (Capture.empty.extendMany (vs++ws)) (((body.substR ms.rkinds.length rsI).instR rs).substTy (ss++us) es)) (markPush k) μ) := by
  obtain ⟨A, h⟩ := h.exists_result
  exact And.imp (fun x => x) StateTyR.toE (StateTyR.method_step_ranges hP hPB hB h hv hid hbody hcl hm hws hvs hus hss hes)


/-- 上位辞書への遷移はメソッドの範囲列を保つ。 -/
theorem StateTyR.super_step_ranges {P B σ Eb A q k μ v w name ss es ws rs}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyR P B σ Eb A (.run q k μ))
    (hv : q.view = .meth v name ss es ws rs) (hstep : v.superStep P = some w) :
    Step P B σ (.run q k μ) none (.run (Closure.pure (.meth w name ss es ws rs)) k μ) ∧
      StateTyR P B σ Eb A (.run (Closure.pure (.meth w name ss es ws rs)) k μ) := by
  have hstateRanges := h.rangesClosed
  obtain ⟨Ψ,R,a,b,ε,e,hs,hq,he,hk,had,hclosed,hkc,hμc,hranges⟩ := h
  have hcode := hq.method_view_typed_ranges (hranges := hstateRanges.1) hP hPB hB hs.wf hs.sorted hs.declared hv
  have hg : v.Ground := hq.view_read_ground hclosed (by rw [hv]; exact List.mem_cons_self)
  have hva := Closure.view_adequate had
  rw [hv] at hva
  have hvscope := hranges.1.view
  rw [hv] at hvscope
  obtain ⟨hdst,hwg,hwa,hts,hes⟩ :=
    hcode.method_super_aux_ranges hP hPB hB hs rfl rfl rfl rfl rfl hstep hg hva.1 hvscope.1
  have hixwf : ∀ ix ∈ rs, ix.WF 0 ∧ ∀ r, ix = .fixed r → r.WF := by
    obtain ⟨rs0,cl0,τ0,cd0,ms0,as0,a0,e0,hix,_,_,_,_,_,_,_,_,_,_,hfit,_,_⟩ :=
      hcode.inv_meth_ranges rfl
    rw [hix]
    intro ix hix
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hix
    exact ⟨hfit.2.2 r hr,fun t ht => by cases ht; exact (hfit.2.2 r hr).1⟩
  have hR := hk.return_annotation rfl
  have hdst' := ClosureTy.pure hdst hq.annotation
    (fun r hr => ⟨(hR r hr).wf,(hR r hr).declared⟩) hq.result_normal hq.return_normal
  have hwsc : Val.ClosedList 0 0 ws := by
    have hall : ∀ v ∈ ws, v.Ground := by
      intro v hv'; apply hq.view_read_ground hclosed; rw [hv]; exact List.mem_cons_of_mem _ hv'
    have hf : ∀ xs : List Val, (∀ v ∈ xs, v.Ground) → Val.ClosedList 0 0 xs := by
      intro xs; induction xs with
      | nil => intro _; trivial
      | cons v xs ih => intro hh; exact ⟨hh v List.mem_cons_self,ih (fun v hv => hh v (List.mem_cons_of_mem _ hv))⟩
    exact hf ws hall
  refine ⟨.E_Super hv hstep,⟨Ψ,R,a,b,ε,e,hs,hdst',he,hk,?_,?_,hkc,hμc,?_⟩⟩
  · exact ⟨trivial,hwa,hva.2⟩
  · exact ⟨trivial,hwg,hts,hes,hwsc,hixwf⟩
  · exact ⟨Closure.pure_rangesClosed ⟨superStep_ranges P hP v hvscope.1 w hstep,hvscope.2⟩,
      hranges.2.1,hranges.2.2⟩

/-- 結果型を固定した `StateTyR.super_step_ranges` から、結果型を存在量化した形を得る。 -/
theorem StateTyE.super_step_ranges {P B σ Eb q k μ v w name ss es ws rs}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyE P B σ Eb (.run q k μ))
    (hv : q.view = .meth v name ss es ws rs) (hstep : v.superStep P = some w) :
    Step P B σ (.run q k μ) none (.run (Closure.pure (.meth w name ss es ws rs)) k μ) ∧
      StateTyE P B σ Eb (.run (Closure.pure (.meth w name ss es ws rs)) k μ) := by
  obtain ⟨A, h⟩ := h.exists_result
  exact And.imp (fun x => x) StateTyR.toE (StateTyR.super_step_ranges hP hPB hB h hv hstep)


theorem StateTyE.method_step {P B σ Eb q k μ i us vs rsI name ss es ws id cd ms body}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyE P B σ Eb (.run q k μ))
    (hv : q.view = .meth (.dict i us vs (List.map RangeIx.fixed rsI)) name ss es ws)
    (hid : P.impls i = some id) (hbody : id.methods name = some body)
    (hcl : P.classes id.cls = some cd) (hm : cd.methods name = some ms)
    (hws : ws.length = ms.params.length) (hvs : vs.length = id.dictTys.length)
    (hus : us.length = id.tparams.length) (hss : ss.length = ms.tparams.length)
    (hes : es.length = ms.neffs) :
    Step P B σ (.run q k μ) none
      (.run (.mk (Capture.empty.extendMany (vs++ws)) ((body.substR ms.rkinds.length rsI).substTy (ss++us) es)) (markPush k) μ) ∧
    StateTyE P B σ Eb
      (.run (.mk (Capture.empty.extendMany (vs++ws)) ((body.substR ms.rkinds.length rsI).substTy (ss++us) es)) (markPush k) μ)
 := by
  simpa only [Comp.instR_nil] using h.method_step_ranges (rs := []) hP hPB hB hv hid hbody hcl hm hws hvs hus hss hes

theorem StateTyE.super_step {P B σ Eb q k μ v w name ss es ws}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyE P B σ Eb (.run q k μ))
    (hv : q.view = .meth v name ss es ws) (hstep : v.superStep P = some w) :
    Step P B σ (.run q k μ) none (.run (Closure.pure (.meth w name ss es ws)) k μ) ∧
      StateTyE P B σ Eb (.run (Closure.pure (.meth w name ss es ws)) k μ)
 := by
  exact h.super_step_ranges hP hPB hB hv hstep


theorem StateTy.let_step {P B σ q k μ m n}
    (h : StateTy P B σ (.run q k μ)) (hv : q.view = .letIn m n) :
    Step P B σ (.run q k μ) none
      (.run (.mk q.capture m) (.letF (.mk q.capture n) :: k) μ) ∧
    StateTy P B σ (.run (.mk q.capture m) (.letF (.mk q.capture n) :: k) μ) := by
  obtain ⟨hσ,Eb,hEb,hs⟩ := h
  obtain ⟨hst,hdst⟩ := StateTyE.let_step hs hv
  exact ⟨hst,hσ,Eb,hEb,hdst⟩

theorem StateTy.return_step {P B σ q k μ n v}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTy P B σ (.run q (.letF n :: k) μ)) (hview : q.view = .ret v) :
    Step P B σ (.run q (.letF n :: k) μ) none (.run (n.apply [v]) k μ) ∧
      StateTy P B σ (.run (n.apply [v]) k μ) := by
  obtain ⟨hσ,Eb,hEb,hs⟩ := h
  obtain ⟨hst,hdst⟩ := StateTyE.return_step hP hPB hB hs hview
  exact ⟨hst,hσ,Eb,hEb,hdst⟩

theorem StateTy.mark_step {P B σ q k μ v}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTy P B σ (.run q (.mark :: k) μ)) (hview : q.view = .ret v) :
    Step P B σ (.run q (.mark :: k) μ) none (.run (Closure.pure (.ret v)) k μ) ∧
      StateTy P B σ (.run (Closure.pure (.ret v)) k μ) := by
  obtain ⟨hσ,Eb,hEb,hs⟩ := h
  obtain ⟨hst,hdst⟩ := StateTyE.mark_step hP hPB hB hs hview
  exact ⟨hst,hσ,Eb,hEb,hdst⟩

theorem StateTy.fun_step_ranges {P B σ q k μ f d ts es rs ws}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTy P B σ (.run q k μ))
    (hv : q.view = .app (.fnRef f ts es (rs.map RangeIx.fixed)) ws) (hd : P.defs f = some d)
    (hws : ws.length = d.params.length) (hts : ts.length = d.ntys) (hes : es.length = d.neffs) :
    Step P B σ (.run q k μ) none
      (.run (.mk (Capture.empty.extendMany ws) ((d.body.instR rs).substTy ts es)) (markPush k) μ) ∧
    StateTy P B σ
      (.run (.mk (Capture.empty.extendMany ws) ((d.body.instR rs).substTy ts es)) (markPush k) μ)
 := by
  obtain ⟨hσ,Eb,hEb,hs⟩ := h
  obtain ⟨hst,hdst⟩ := StateTyE.fun_step_ranges hP hPB hB hs hv hd hws hts hes
  exact ⟨hst,hσ,Eb,hEb,hdst⟩

theorem StateTy.fun_step {P B σ q k μ f d ts es ws}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTy P B σ (.run q k μ))
    (hv : q.view = .app (.fnRef f ts es) ws) (hd : P.defs f = some d)
    (hws : ws.length = d.params.length) (hts : ts.length = d.ntys) (hes : es.length = d.neffs) :
    Step P B σ (.run q k μ) none
      (.run (.mk (Capture.empty.extendMany ws) (d.body.substTy ts es)) (markPush k) μ) ∧
    StateTy P B σ
      (.run (.mk (Capture.empty.extendMany ws) (d.body.substTy ts es)) (markPush k) μ)
 := by
  simpa only [Comp.instR_nil] using h.fun_step_ranges (rs := []) hP hPB hB hv hd hws hts hes

theorem StateTy.method_step {P B σ q k μ i us vs rsI name ss es ws id cd ms body}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTy P B σ (.run q k μ))
    (hv : q.view = .meth (.dict i us vs (List.map RangeIx.fixed rsI)) name ss es ws)
    (hid : P.impls i = some id) (hbody : id.methods name = some body)
    (hcl : P.classes id.cls = some cd) (hm : cd.methods name = some ms)
    (hws : ws.length = ms.params.length) (hvs : vs.length = id.dictTys.length)
    (hus : us.length = id.tparams.length) (hss : ss.length = ms.tparams.length)
    (hes : es.length = ms.neffs) :
    Step P B σ (.run q k μ) none
      (.run (.mk (Capture.empty.extendMany (vs++ws)) ((body.substR ms.rkinds.length rsI).substTy (ss++us) es)) (markPush k) μ) ∧
    StateTy P B σ
      (.run (.mk (Capture.empty.extendMany (vs++ws)) ((body.substR ms.rkinds.length rsI).substTy (ss++us) es)) (markPush k) μ)
 := by
  obtain ⟨hσ,Eb,hEb,hs⟩ := h
  obtain ⟨hst,hdst⟩ := StateTyE.method_step hP hPB hB hs hv hid hbody hcl hm hws hvs hus hss hes
  exact ⟨hst,hσ,Eb,hEb,hdst⟩

theorem StateTy.super_step {P B σ q k μ v w name ss es ws}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTy P B σ (.run q k μ))
    (hv : q.view = .meth v name ss es ws) (hstep : v.superStep P = some w) :
    Step P B σ (.run q k μ) none (.run (Closure.pure (.meth w name ss es ws)) k μ) ∧
      StateTy P B σ (.run (Closure.pure (.meth w name ss es ws)) k μ)
 := by
  obtain ⟨hσ,Eb,hEb,hs⟩ := h
  obtain ⟨hst,hdst⟩ := StateTyE.super_step hP hPB hB hs hv hstep
  exact ⟨hst,hσ,Eb,hEb,hdst⟩

end
end Benitoite.Release.Refinement
