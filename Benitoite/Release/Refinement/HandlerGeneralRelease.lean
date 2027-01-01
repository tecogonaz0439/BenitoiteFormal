import Benitoite.Release.Refinement.HandlerGeneralPrimitives

/-! # handler の状態の葉: 誤り・終了と解放

escape と解放の捨て、誤りと終了の捨てと handler、解放の型付けの補題と、handler の末尾の注釈を置く。
-/

namespace Benitoite.Release.Refinement
noncomputable section

theorem StateTyR.escape_drop_release {P B σ Eb A q v l k μ saved}
    (hdecl : P.EffectsOk B)
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyR P B σ Eb A (.run q (.drop l :: k) μ))
    (hv : q.view = .escape v) (hl : μ l = some (.cont saved)) :
    Step P B σ (.run q (.drop l :: k) μ) none
      (.run (Closure.pure (.escape v)) (releases saved ++ k) (μ.set l .used)) ∧
    StateTyR P B σ Eb A (.run (Closure.pure (.escape v)) (releases saved ++ k) (μ.set l .used)) := by
  have hstateRanges := h.rangesClosed
  obtain ⟨Ψ,R,a,b,e,e1,hs,hq,he,hk,had,hcl,hkc,hμ,hranges⟩ := h
  obtain ⟨x,t,ec,r,hp,hcond,ht⟩ := HandlerGeneral.drop_tail_all hk
  obtain ⟨x',t',ec',r',hp',_,R0,e0,hsv⟩ := hs.cell l _ hl
  cases Option.some.inj (hp'.symm.trans hp)
  have ht2 := ContTy.prepend_releases (hdecl.noStateHandled hB) hsv ht hcond
  have hq' := HandlerGeneral.escape_destination (hranges := hstateRanges.1) hP hPB hB hs.wf hs.sorted hs.declared hq hv (hk.return_annotation rfl)
  have hva := Closure.view_adequate had
  rw [hv] at hva
  have hvg := hq.view_read_ground hcl (by rw [hv]; exact List.mem_cons_self)
  refine ⟨.E_EscDropRel hv hl,Ψ,R,a,b,e,e1,hs.use_continuation hp,hq',he,ht2,
    ⟨trivial,hva⟩,⟨trivial,hvg⟩,?_,HandlerGeneral.closed_set hμ trivial,
    ⟨Closure.pure_rangesClosed (by simpa only [hv, Comp.RangesScoped] using hranges.1.view),
      (show (releases saved).RangesClosed from fun f hf =>
        hranges.2.2 l _ hl f (releases_mem f saved hf)).append hranges.2.1.tail,
      hranges.2.2.set l trivial⟩⟩
  intro f hf
  rcases List.mem_append.mp hf with hf | hf
  · exact hμ l _ hl f (releases_mem f saved hf)
  · exact hkc f (List.mem_cons_of_mem _ hf)

/-- 結果型を固定した `StateTyR.escape_drop_release` から、結果型を存在量化した形を得る。 -/
theorem StateTyE.escape_drop_release {P B σ Eb q v l k μ saved}
    (hdecl : P.EffectsOk B)
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyE P B σ Eb (.run q (.drop l :: k) μ))
    (hv : q.view = .escape v) (hl : μ l = some (.cont saved)) :
    Step P B σ (.run q (.drop l :: k) μ) none
      (.run (Closure.pure (.escape v)) (releases saved ++ k) (μ.set l .used)) ∧
    StateTyE P B σ Eb (.run (Closure.pure (.escape v)) (releases saved ++ k) (μ.set l .used)) := by
  obtain ⟨A, h⟩ := h.exists_result
  exact And.imp (fun x => x) StateTyR.toE (StateTyR.escape_drop_release hdecl hP hPB hB h hv hl)

private theorem release_tail_all {P B σ Ψ R e k a b Eb Re v}
    (h : ContTy P B σ Ψ R e (.release v :: k) a b Eb Re) :
    (∃ o, HasTypeV P B Ψ [] [] [] v (.opaque o (.fixed .top)) ∧
      B.isResource o = true) ∧ ContTy P B σ Ψ R e k a b Eb Re := by
  generalize hh : (.release v :: k) = frames at h
  induction h with
  | K_Release hv _ hr _ ht => cases hh; exact ⟨⟨_,hv,hr⟩,ht⟩
  | K_Sub _ hl hvs hsub ih => obtain ⟨hv,ht⟩ := ih hh; exact ⟨hv,.K_Sub ht hl hvs hsub⟩
  | _ => cases hh

theorem StateTyR.error_drop {P B σ Eb A rs l k μ}
    (h : StateTyR P B σ Eb A (.error rs ((.drop l) :: k) μ))
    (hl : μ l = some .used) :
    Step P B σ (.error rs ((.drop l) :: k) μ) none (.error rs k μ) ∧
      StateTyR P B σ Eb A (.error rs k μ) := by
  obtain ⟨Ψ,R,a,b,e,hs,hk,hkc,hμ,hranges⟩ := h
  obtain ⟨_,_,_,_,_,_,ht⟩ := HandlerGeneral.drop_tail_all hk
  exact ⟨.E_ErrDrop hl,Ψ,R,a,b,e,hs,ht,(fun f hf => hkc f (List.mem_cons_of_mem _ hf)),hμ,⟨hranges.1.tail,hranges.2⟩⟩

/-- 結果型を固定した `StateTyR.error_drop` から、結果型を存在量化した形を得る。 -/
theorem StateTyE.error_drop {P B σ Eb rs l k μ}
    (h : StateTyE P B σ Eb (.error rs ((.drop l) :: k) μ))
    (hl : μ l = some .used) :
    Step P B σ (.error rs ((.drop l) :: k) μ) none (.error rs k μ) ∧
      StateTyE P B σ Eb (.error rs k μ) := by
  obtain ⟨A, h⟩ := h.exists_result
  exact And.imp (fun x => x) StateTyR.toE (StateTyR.error_drop h hl)

theorem StateTyR.exit_drop {P B σ Eb A n rs l k μ}
    (h : StateTyR P B σ Eb A (.exit n rs ((.drop l) :: k) μ))
    (hl : μ l = some .used) :
    Step P B σ (.exit n rs ((.drop l) :: k) μ) none (.exit n rs k μ) ∧
      StateTyR P B σ Eb A (.exit n rs k μ) := by
  obtain ⟨Ψ,R,a,b,e,hs,hk,hkc,hμ,hranges⟩ := h
  obtain ⟨_,_,_,_,_,_,ht⟩ := HandlerGeneral.drop_tail_all hk
  exact ⟨.E_ExitDrop hl,Ψ,R,a,b,e,hs,ht,(fun f hf => hkc f (List.mem_cons_of_mem _ hf)),hμ,⟨hranges.1.tail,hranges.2⟩⟩

/-- 結果型を固定した `StateTyR.exit_drop` から、結果型を存在量化した形を得る。 -/
theorem StateTyE.exit_drop {P B σ Eb n rs l k μ}
    (h : StateTyE P B σ Eb (.exit n rs ((.drop l) :: k) μ))
    (hl : μ l = some .used) :
    Step P B σ (.exit n rs ((.drop l) :: k) μ) none (.exit n rs k μ) ∧
      StateTyE P B σ Eb (.exit n rs k μ) := by
  obtain ⟨A, h⟩ := h.exists_result
  exact And.imp (fun x => x) StateTyR.toE (StateTyR.exit_drop h hl)

theorem StateTyR.error_handler {P B σ Eb A rs cap cs k μ}
    (h : StateTyR P B σ Eb A (.error rs ((.handleF cap cs) :: k) μ)) :
    Step P B σ (.error rs ((.handleF cap cs) :: k) μ) none (.error rs k μ) ∧
      StateTyR P B σ Eb A (.error rs k μ) := by
  obtain ⟨Ψ,R,a,b,e,hs,hk,hkc,hμ,hranges⟩ := h
  obtain ⟨t,et,hle,ht⟩ := HandlerGeneral.handler_tail hk
  exact ⟨.E_ErrPopHandle,Ψ,R,t,b,et,hs,ht,(fun f hf => hkc f (List.mem_cons_of_mem _ hf)),hμ,⟨hranges.1.tail,hranges.2⟩⟩

/-- 結果型を固定した `StateTyR.error_handler` から、結果型を存在量化した形を得る。 -/
theorem StateTyE.error_handler {P B σ Eb rs cap cs k μ}
    (h : StateTyE P B σ Eb (.error rs ((.handleF cap cs) :: k) μ)) :
    Step P B σ (.error rs ((.handleF cap cs) :: k) μ) none (.error rs k μ) ∧
      StateTyE P B σ Eb (.error rs k μ) := by
  obtain ⟨A, h⟩ := h.exists_result
  exact And.imp (fun x => x) StateTyR.toE (StateTyR.error_handler h)

theorem StateTyE.exit_handler {P B σ Eb n rs cap cs k μ}
    (h : StateTyE P B σ Eb (.exit n rs ((.handleF cap cs) :: k) μ)) :
    Step P B σ (.exit n rs ((.handleF cap cs) :: k) μ) none (.exit n rs k μ) ∧
      StateTyE P B σ Eb (.exit n rs k μ) := by
  obtain ⟨Ψ,R,a,b,e,hs,hk,hkc,hμ,hranges⟩ := h
  obtain ⟨t,et,hle,ht⟩ := HandlerGeneral.handler_tail hk
  exact ⟨.E_ExitPopHandle,Ψ,R,t,b,et,hs,ht,(fun f hf => hkc f (List.mem_cons_of_mem _ hf)),hμ,⟨hranges.1.tail,hranges.2⟩⟩

/-- 解放枠を外したエラー状態の型付けは、残るエラーの列によらない。 -/
theorem StateTyR.error_release_typed {P B σ Eb A rs v k μ}
    (h : StateTyR P B σ Eb A (.error rs (.release v :: k) μ)) (errors : List ErrKind) :
    StateTyR P B σ Eb A (.error errors k μ) := by
  obtain ⟨Ψ,R,a,b,e,hs,hk,hkc,hμ,hranges⟩ := h
  obtain ⟨_,ht⟩ := release_tail_all hk
  exact ⟨Ψ,R,a,b,e,hs,ht,(fun f hf => hkc f (List.mem_cons_of_mem _ hf)),hμ,⟨hranges.1.tail,hranges.2⟩⟩

/-- 結果型を固定した `StateTyR.error_release_typed` から、結果型を存在量化した形を得る。 -/
theorem StateTyE.error_release_typed {P B σ Eb rs v k μ}
    (h : StateTyE P B σ Eb (.error rs (.release v :: k) μ)) (errors : List ErrKind) :
    StateTyE P B σ Eb (.error errors k μ) := by
  obtain ⟨A, h⟩ := h.exists_result
  exact StateTyR.toE (StateTyR.error_release_typed h errors)

/-- 解放枠を外した終了状態の型付けは、残るエラーの列によらない。 -/
theorem StateTyR.exit_release_typed {P B σ Eb A n rs v k μ}
    (h : StateTyR P B σ Eb A (.exit n rs (.release v :: k) μ)) (errors : List ErrKind) :
    StateTyR P B σ Eb A (.exit n errors k μ) := by
  obtain ⟨Ψ,R,a,b,e,hs,hk,hkc,hμ,hranges⟩ := h
  obtain ⟨_,ht⟩ := release_tail_all hk
  exact ⟨Ψ,R,a,b,e,hs,ht,(fun f hf => hkc f (List.mem_cons_of_mem _ hf)),hμ,⟨hranges.1.tail,hranges.2⟩⟩

/-- 結果型を固定した `StateTyR.exit_release_typed` から、結果型を存在量化した形を得る。 -/
theorem StateTyE.exit_release_typed {P B σ Eb n rs v k μ}
    (h : StateTyE P B σ Eb (.exit n rs (.release v :: k) μ)) (errors : List ErrKind) :
    StateTyE P B σ Eb (.exit n errors k μ) := by
  obtain ⟨A, h⟩ := h.exists_result
  exact StateTyR.toE (StateTyR.exit_release_typed h errors)

/-- 実行中に解放が失敗したときは、解放枠の後続でエラーを処理する。 -/
theorem StateTyR.run_release_error_typed {P B σ Eb A q v k μ r}
    (h : StateTyR P B σ Eb A (.run q (.release v :: k) μ)) :
    StateTyR P B σ Eb A (.error [r] k μ) := by
  obtain ⟨Ψ,R,a,b,e,_,hs,_,_,hk,_,_,hkc,hμ,hranges⟩ := h
  exact StateTyR.error_release_typed (rs := [])
    ⟨Ψ,R,a,b,e,hs,hk,hkc,hμ,hranges.2⟩ [r]

/-- 結果型を固定した `StateTyR.run_release_error_typed` から、結果型を存在量化した形を得る。 -/
theorem StateTyE.run_release_error_typed {P B σ Eb q v k μ r}
    (h : StateTyE P B σ Eb (.run q (.release v :: k) μ)) :
    StateTyE P B σ Eb (.error [r] k μ) := by
  obtain ⟨A, h⟩ := h.exists_result
  exact StateTyR.toE (StateTyR.run_release_error_typed h)

theorem StateTyR.return_release_typed {P B σ Eb A q w v k μ}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyR P B σ Eb A (.run q (.release v :: k) μ))
    (hv : q.view = .ret w) :
    StateTyR P B σ Eb A (.run (Closure.pure (.ret w)) k μ) := by
  have hstateRanges := h.rangesClosed
  obtain ⟨Ψ,R,a,b,e,e1,hs,hq,he,hk,had,hcl,hkc,hμ,hranges⟩ := h
  obtain ⟨_,ht⟩ := release_tail_all hk
  obtain ⟨R',hq',ht⟩ := HandlerGeneral.return_destination (hranges := hstateRanges.1) hP hPB hB hs.wf hs.sorted hs.declared hq hv ht
  have hva := Closure.view_adequate had
  rw [hv] at hva
  have hvg := hq.view_read_ground hcl (by rw [hv]; exact List.mem_cons_self)
  exact ⟨Ψ,R',a,b,e,Eff.empty,hs,hq',HandlerGeneral.empty_sub e,ht,
    ⟨trivial,hva⟩,⟨trivial,hvg⟩,(fun f hf => hkc f (List.mem_cons_of_mem _ hf)),hμ,
    ⟨Closure.pure_rangesClosed (by simpa only [hv, Comp.RangesScoped] using hranges.1.view),
      hranges.2.1.tail,hranges.2.2⟩⟩

/-- 結果型を固定した `StateTyR.return_release_typed` から、結果型を存在量化した形を得る。 -/
theorem StateTyE.return_release_typed {P B σ Eb q w v k μ}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyE P B σ Eb (.run q (.release v :: k) μ))
    (hv : q.view = .ret w) :
    StateTyE P B σ Eb (.run (Closure.pure (.ret w)) k μ) := by
  obtain ⟨A, h⟩ := h.exists_result
  exact StateTyR.toE (StateTyR.return_release_typed hP hPB hB h hv)

theorem StateTyR.escape_release_typed {P B σ Eb A q w v k μ}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyR P B σ Eb A (.run q (.release v :: k) μ))
    (hv : q.view = .escape w) :
    StateTyR P B σ Eb A (.run (Closure.pure (.escape w)) k μ) := by
  have hstateRanges := h.rangesClosed
  obtain ⟨Ψ,R,a,b,e,e1,hs,hq,he,hk,had,hcl,hkc,hμ,hranges⟩ := h
  obtain ⟨_,ht⟩ := release_tail_all hk
  have hq' := HandlerGeneral.escape_destination (hranges := hstateRanges.1) hP hPB hB hs.wf hs.sorted hs.declared hq hv (hk.return_annotation rfl)
  have hva := Closure.view_adequate had
  rw [hv] at hva
  have hvg := hq.view_read_ground hcl (by rw [hv]; exact List.mem_cons_self)
  exact ⟨Ψ,R,a,b,e,e1,hs,hq',he,ht,
    ⟨trivial,hva⟩,⟨trivial,hvg⟩,(fun f hf => hkc f (List.mem_cons_of_mem _ hf)),hμ,
    ⟨Closure.pure_rangesClosed (by simpa only [hv, Comp.RangesScoped] using hranges.1.view),
      hranges.2.1.tail,hranges.2.2⟩⟩

/-- 結果型を固定した `StateTyR.escape_release_typed` から、結果型を存在量化した形を得る。 -/
theorem StateTyE.escape_release_typed {P B σ Eb q w v k μ}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyE P B σ Eb (.run q (.release v :: k) μ))
    (hv : q.view = .escape w) :
    StateTyE P B σ Eb (.run (Closure.pure (.escape w)) k μ) := by
  obtain ⟨A, h⟩ := h.exists_result
  exact StateTyR.toE (StateTyR.escape_release_typed hP hPB hB h hv)

theorem StateTyR.error_release {P B σ Eb A rs v k μ}
    (h : StateTyR P B σ Eb A (.error rs ((.release v) :: k) μ))
    (hr : B.releaseResponse v none) :
    Step P B σ (.error rs ((.release v) :: k) μ) (some (.release v none)) (.error rs k μ) ∧
      StateTyR P B σ Eb A (.error rs k μ) :=
  ⟨.E_ErrRel hr, h.error_release_typed rs⟩

/-- 結果型を固定した `StateTyR.error_release` から、結果型を存在量化した形を得る。 -/
theorem StateTyE.error_release {P B σ Eb rs v k μ}
    (h : StateTyE P B σ Eb (.error rs ((.release v) :: k) μ))
    (hr : B.releaseResponse v none) :
    Step P B σ (.error rs ((.release v) :: k) μ) (some (.release v none)) (.error rs k μ) ∧
      StateTyE P B σ Eb (.error rs k μ) := by
  obtain ⟨A, h⟩ := h.exists_result
  exact And.imp (fun x => x) StateTyR.toE (StateTyR.error_release h hr)

theorem StateTyR.error_release_failure {P B σ Eb A rs v r k μ}
    (h : StateTyR P B σ Eb A (.error rs ((.release v) :: k) μ))
    (hr : B.releaseResponse v (some r)) :
    Step P B σ (.error rs ((.release v) :: k) μ) (some (.release v (some r))) (.error (rs ++ [r]) k μ) ∧
      StateTyR P B σ Eb A (.error (rs ++ [r]) k μ) :=
  ⟨.E_ErrRelErr hr, h.error_release_typed (rs ++ [r])⟩

/-- 結果型を固定した `StateTyR.error_release_failure` から、結果型を存在量化した形を得る。 -/
theorem StateTyE.error_release_failure {P B σ Eb rs v r k μ}
    (h : StateTyE P B σ Eb (.error rs ((.release v) :: k) μ))
    (hr : B.releaseResponse v (some r)) :
    Step P B σ (.error rs ((.release v) :: k) μ) (some (.release v (some r))) (.error (rs ++ [r]) k μ) ∧
      StateTyE P B σ Eb (.error (rs ++ [r]) k μ) := by
  obtain ⟨A, h⟩ := h.exists_result
  exact And.imp (fun x => x) StateTyR.toE (StateTyR.error_release_failure h hr)

theorem StateTyE.exit_release {P B σ Eb n rs v k μ}
    (h : StateTyE P B σ Eb (.exit n rs ((.release v) :: k) μ))
    (hr : B.releaseResponse v none) :
    Step P B σ (.exit n rs ((.release v) :: k) μ) (some (.release v none)) (.exit n rs k μ) ∧
      StateTyE P B σ Eb (.exit n rs k μ) :=
  ⟨.E_ExitRel hr, h.exit_release_typed rs⟩

theorem StateTyE.exit_release_failure {P B σ Eb n rs v r k μ}
    (h : StateTyE P B σ Eb (.exit n rs ((.release v) :: k) μ))
    (hr : B.releaseResponse v (some r)) :
    Step P B σ (.exit n rs ((.release v) :: k) μ) (some (.release v (some r))) (.exit n (rs ++ [r]) k μ) ∧
      StateTyE P B σ Eb (.exit n (rs ++ [r]) k μ) :=
  ⟨.E_ExitRelErr hr, h.exit_release_typed (rs ++ [r])⟩

theorem StateTyR.return_release {P B σ Eb A q w v k μ}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyR P B σ Eb A (.run q (.release v :: k) μ))
    (hv : q.view = .ret w) (hr : B.releaseResponse v none) :
    Step P B σ (.run q (.release v :: k) μ) (some (.release v none))
      (.run (Closure.pure (.ret w)) k μ) ∧ StateTyR P B σ Eb A (.run (Closure.pure (.ret w)) k μ) :=
  ⟨.E_Release hv hr, h.return_release_typed hP hPB hB hv⟩

/-- 結果型を固定した `StateTyR.return_release` から、結果型を存在量化した形を得る。 -/
theorem StateTyE.return_release {P B σ Eb q w v k μ}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyE P B σ Eb (.run q (.release v :: k) μ))
    (hv : q.view = .ret w) (hr : B.releaseResponse v none) :
    Step P B σ (.run q (.release v :: k) μ) (some (.release v none))
      (.run (Closure.pure (.ret w)) k μ) ∧ StateTyE P B σ Eb (.run (Closure.pure (.ret w)) k μ) := by
  obtain ⟨A, h⟩ := h.exists_result
  exact And.imp (fun x => x) StateTyR.toE (StateTyR.return_release hP hPB hB h hv hr)

theorem StateTyR.return_release_failure {P B σ Eb A q w v k μ r}
    (h : StateTyR P B σ Eb A (.run q (.release v :: k) μ))
    (hv : q.view = .ret w) (hr : B.releaseResponse v (some r)) :
    Step P B σ (.run q (.release v :: k) μ) (some (.release v (some r)))
      (.error [r] k μ) ∧ StateTyR P B σ Eb A (.error [r] k μ) :=
  ⟨.E_RelErr hv hr, h.run_release_error_typed⟩

/-- 結果型を固定した `StateTyR.return_release_failure` から、結果型を存在量化した形を得る。 -/
theorem StateTyE.return_release_failure {P B σ Eb q w v k μ r}
    (h : StateTyE P B σ Eb (.run q (.release v :: k) μ))
    (hv : q.view = .ret w) (hr : B.releaseResponse v (some r)) :
    Step P B σ (.run q (.release v :: k) μ) (some (.release v (some r)))
      (.error [r] k μ) ∧ StateTyE P B σ Eb (.error [r] k μ) := by
  obtain ⟨A, h⟩ := h.exists_result
  exact And.imp (fun x => x) StateTyR.toE (StateTyR.return_release_failure h hv hr)

theorem StateTyR.escape_release {P B σ Eb A q w v k μ}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyR P B σ Eb A (.run q (.release v :: k) μ))
    (hv : q.view = .escape w) (hr : B.releaseResponse v none) :
    Step P B σ (.run q (.release v :: k) μ) (some (.release v none))
      (.run (Closure.pure (.escape w)) k μ) ∧ StateTyR P B σ Eb A (.run (Closure.pure (.escape w)) k μ) :=
  ⟨.E_EscRel hv hr, h.escape_release_typed hP hPB hB hv⟩

/-- 結果型を固定した `StateTyR.escape_release` から、結果型を存在量化した形を得る。 -/
theorem StateTyE.escape_release {P B σ Eb q w v k μ}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyE P B σ Eb (.run q (.release v :: k) μ))
    (hv : q.view = .escape w) (hr : B.releaseResponse v none) :
    Step P B σ (.run q (.release v :: k) μ) (some (.release v none))
      (.run (Closure.pure (.escape w)) k μ) ∧ StateTyE P B σ Eb (.run (Closure.pure (.escape w)) k μ) := by
  obtain ⟨A, h⟩ := h.exists_result
  exact And.imp (fun x => x) StateTyR.toE (StateTyR.escape_release hP hPB hB h hv hr)

theorem StateTyR.escape_release_failure {P B σ Eb A q w v k μ r}
    (h : StateTyR P B σ Eb A (.run q (.release v :: k) μ))
    (hv : q.view = .escape w) (hr : B.releaseResponse v (some r)) :
    Step P B σ (.run q (.release v :: k) μ) (some (.release v (some r)))
      (.error [r] k μ) ∧ StateTyR P B σ Eb A (.error [r] k μ) :=
  ⟨.E_EscRelErr hv hr, h.run_release_error_typed⟩

/-- 結果型を固定した `StateTyR.escape_release_failure` から、結果型を存在量化した形を得る。 -/
theorem StateTyE.escape_release_failure {P B σ Eb q w v k μ r}
    (h : StateTyE P B σ Eb (.run q (.release v :: k) μ))
    (hv : q.view = .escape w) (hr : B.releaseResponse v (some r)) :
    Step P B σ (.run q (.release v :: k) μ) (some (.release v (some r)))
      (.error [r] k μ) ∧ StateTyE P B σ Eb (.error [r] k μ) := by
  obtain ⟨A, h⟩ := h.exists_result
  exact And.imp (fun x => x) StateTyR.toE (StateTyR.escape_release_failure h hv hr)

/-- 解放の存在は型付きの全資源値について従来の条件から得る。 -/
theorem ContTy.release_response_exists {P B σ Ψ R e k a b Eb Re v}
    (hB : B.CoreAssumptions P)
    (h : ContTy P B σ Ψ R e (.release v :: k) a b Eb Re) :
    ∃ r, B.releaseResponse v r := by
  obtain ⟨⟨o,hv,hr⟩,_⟩ := release_tail_all h
  exact hB.release_exists Ψ v o hv hr

/-- 解放の枠の型付けから、現在の資源表に対する自動解放の応答を得る。 -/
theorem ContTy.stateful_release_response_exists {P B σ Ψ R e k a b Eb Re v resources reply}
    (h : ContTy P B σ Ψ R e (.release v :: k) a b Eb Re)
    (hB : B.StatefulCoreAssumptions P reply) (wf : ResourceWF P B resources) :
    ∃ out resources', reply.releaseResponse v resources out resources' := by
  obtain ⟨⟨o, typed, resource⟩, _⟩ := release_tail_all h
  exact hB.statefulResponses.release_exists Ψ v o resources trivial typed resource wf

/-- 実際に選んだ自動解放の応答は、終点の資源表の整形式を保つ。 -/
theorem ContTy.stateful_release_response_wf {P B σ Ψ R e k a b Eb Re v resources reply out resources'}
    (h : ContTy P B σ Ψ R e (.release v :: k) a b Eb Re)
    (hB : B.StatefulCoreAssumptions P reply) (wf : ResourceWF P B resources)
    (response : reply.releaseResponse v resources out resources') :
    ResourceWF P B resources' := by
  obtain ⟨⟨o, typed, resource⟩, _⟩ := release_tail_all h
  exact (hB.statefulResponses.release_valid Ψ v o resources out resources'
    trivial typed resource wf response).2

private theorem use_inputs_all {P B Ψ Q C Γ Φ R code a e L v m}
    (h : HasTypeCQ P B Ψ Q C Γ Φ R code a e L) (hh : code = .use v m) :
    (∃ o, HasTypeVQ P B Ψ Q C Γ Φ v (.opaque o (.fixed .top)) ∧ B.isResource o = true) ∧
      HasTypeCQ P B Ψ Q C Γ Φ R m a e L ∧ e.mem (.name stateEff (.fixed .top)) := by
  match h with
  | .C_Use hv hr hb he => cases hh; exact ⟨⟨_,hv,hr⟩,hb,he⟩
  | .C_Sub hb hl he hw hs hd hvs hsub =>
    obtain ⟨hv,hb,hm⟩ := use_inputs_all hb hh
    exact ⟨hv,.C_Sub hb hl he hw hs hd hvs hsub,HandlerGeneral.covers_state he hm⟩
  | .C_Normal hb =>
    obtain ⟨hv,hb,hm⟩ := use_inputs_all hb hh
    exact ⟨hv,.C_Normal hb,hm⟩
  | .C_Eff hb he =>
    obtain ⟨hv,hb,hm⟩ := use_inputs_all hb hh
    exact ⟨hv,.C_Eff hb he,HandlerGeneral.covers_state he hm⟩
  | .C_BuilderLet .. | .C_BuilderOp .. | .C_Return .. | .C_Let .. | .C_App .. |
    .C_DependentApp .. | .C_If .. | .C_Match .. | .C_Lazy .. | .C_Escape .. |
    .C_Handle .. | .C_Handle_Fail .. | .C_Resume .. | .C_ResumeNorm .. |
    .C_ResumeL .. | .C_ResumeLNorm .. | .C_Meth .. | .C_MethR .. | .C_External .. |
    .C_IssuePathBases .. | .C_CheckAt .. => cases hh
termination_by structural h

/-- 資源の型と本体を元の導出から取り出し、実行が使う捕捉環境を残す。 -/
theorem StateTyR.use_all {P B σ Eb A q v m k μ}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyR P B σ Eb A (.run q k μ)) (hv : q.view = .use v m) :
    Step P B σ (.run q k μ) none (.run (.mk q.capture m) (.release v :: k) μ) ∧
      StateTyR P B σ Eb A (.run (.mk q.capture m) (.release v :: k) μ) := by
  have hstateRanges := h.rangesClosed
  refine ⟨.E_Use hv,?_⟩
  obtain ⟨Ψ,R,a,b,e,e1,hs,hq,he,hk,had,hcl,hkc,hμ,hranges⟩ := h
  have hviewScope := hranges.1.view
  rw [hv] at hviewScope
  have hva := Closure.view_adequate had
  rw [hv] at hva
  have hann := hq.annotation
  have hvg := hq.view_read_ground hcl (by rw [hv]; exact List.mem_cons_self)
  obtain ⟨cap,Γ,Φ,Rs,code,as,es,L,ρ,rfl,hc,hb,hL,hR,ha,hee,hr⟩ := hq.open_zero
  cases code
  case use v0 m0 =>
    obtain ⟨⟨o,hv0,hresource⟩,hbody,hm⟩ := use_inputs_all hb rfl
    simp only [Comp.resolveLocals,hv0.resolve_id ρ,Closure.view,Closure.code] at hv
    obtain ⟨rfl,rfl⟩ := Comp.use.inj hv
    rw [←ha,←hee] at hann
    have hbody' := ClosureTy.capture_resolved_closed hc hbody hL hann hR hr
    have hvc := close_value_typed (hranges := hstateRanges.1.capture) hP hPB hB hs.wf hs.sorted hs.declared hc hv0
    have hvc' : HasTypeV P B Ψ [] [] [] (closeVal cap v0) (.opaque o (.fixed .top)) := by
      simpa only [Capture.closeTy,substTyValues,Eff.bind,Ty.bind,Ty.rawBind,Ty.norm,RangeIx.inst] using hvc
    have hm' : (cap.closeEff es).mem (.name stateEff (.fixed .top)) := by
      change (substEffValues cap.env es).atoms _ = true
      rw [substEffValues_atoms]
      exact hm
    have hcont := ContTy.K_Release hvc' hva.1 hresource
      (HandlerGeneral.covers_state (by rw [hee]; exact he.covers) hm') hk
    rw [ha,hee] at hbody'
    exact ⟨Ψ,R,a,b,e,e1,hs,hbody',he,hcont,
      ⟨had.1,had.2.2⟩,⟨hcl.1,hcl.2.2⟩,
      (by intro f hf; rcases List.mem_cons.mp hf with rfl | hf
          · exact hvg
          · exact hkc f hf),hμ,
      ⟨⟨hranges.1.capture,hviewScope.2⟩,
        hranges.2.1.cons hviewScope.1,hranges.2.2⟩⟩
  case checkAt _ _ _ bs _ _ _ =>
    cases bs <;> (simp only [Comp.resolveLocals,Closure.view,Closure.code] at hv; injection hv)
  all_goals (simp only [Comp.resolveLocals,Closure.view,Closure.code] at hv; injection hv)

/-- 結果型を固定した `StateTyR.use_all` から、結果型を存在量化した形を得る。 -/
theorem StateTyE.use_all {P B σ Eb q v m k μ}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyE P B σ Eb (.run q k μ)) (hv : q.view = .use v m) :
    Step P B σ (.run q k μ) none (.run (.mk q.capture m) (.release v :: k) μ) ∧
      StateTyE P B σ Eb (.run (.mk q.capture m) (.release v :: k) μ) := by
  obtain ⟨A, h⟩ := h.exists_result
  exact And.imp (fun x => x) StateTyR.toE (StateTyR.use_all hP hPB hB h hv)

private theorem escape_value {P B Ψ Q C Γ Φ R m a e L v}
    (h : HasTypeCQ P B Ψ Q C Γ Φ R m a e L) (hm : m = .escape v) :
    ∃ r, R = some r ∧ HasTypeVQ P B Ψ Q C Γ Φ v r := by
  match h with
  | .C_Escape hv _ => cases hm; exact ⟨_,rfl,hv⟩
  | .C_Sub hb .. | .C_Normal hb | .C_Eff hb _ => exact escape_value hb hm
  | .C_BuilderLet .. | .C_BuilderOp .. | .C_Return .. | .C_Let .. | .C_App .. |
    .C_DependentApp .. | .C_If .. | .C_Match .. | .C_Lazy .. | .C_Use .. |
    .C_Handle .. | .C_Handle_Fail .. | .C_Resume .. | .C_ResumeNorm .. |
    .C_ResumeL .. | .C_ResumeLNorm .. | .C_Meth .. | .C_MethR .. | .C_External .. |
    .C_IssuePathBases .. | .C_CheckAt .. => cases hm
termination_by structural h

/-- escape の値は戻り先の型を持ち、通常の結果型から独立である。 -/
theorem ClosureTy.escape_view_value {P B Ψ R q a e v}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (hw : Ψ.WF) (hs : Ψ.Sorted) (hd : StoreTy.Declared P Ψ)
    (h : ClosureTy P B Ψ [] R q a e) (hranges : q.RangesClosed) (hv : q.view = .escape v)
    : ∃ r, R = some r ∧ HasTypeV P B Ψ [] [] [] v r := by
  obtain ⟨cap,Γ,Φ,Rs,m,as,es,L,ρ,rfl,hc,hb,_,hr,ha,he,_⟩ := h.open_zero
  have ht : HasTypeCQ P B Ψ Qempty [] [] [] R (.escape v) a e [] := by
    cases m
    case escape v0 =>
      have hh := HandlerGeneral.close_escape_all (hranges := hranges.capture) hb hP hPB hB hw hs hd hc hr rfl rfl rfl
      have hv0 : v0.resolveLocals ρ = v0 := by
        obtain ⟨t,ht⟩ := hb.read_values v0 (by exact List.mem_cons_self)
        exact ht.resolve_id ρ
      simp only [Comp.resolveLocals,hv0,Closure.view,Closure.code] at hv
      cases Comp.escape.inj hv
      rwa [ha,he] at hh
    case checkAt _ _ _ bs _ _ _ =>
      cases bs <;> (simp only [Comp.resolveLocals,Closure.view,Closure.code] at hv; injection hv)
    all_goals (simp only [Comp.resolveLocals,Closure.view,Closure.code] at hv; injection hv)
  exact escape_value ht rfl

theorem ContTy.handler_tail_annotated {P B σ Ψ R e k a b Eb Re cap cs}
    (h : ContTy P B σ Ψ R e (.handleF cap cs :: k) a b Eb Re) :
    ∃ t et, Ty.ScopedLe P B [] [] [] a t ∧ Ty.Annotation P [] [] t ∧
      ContTy P B σ Ψ R et k t b Eb Re := by
  generalize he : (.handleF cap cs :: k) = frames at h
  induction h with
  | K_Handle ht _ _ _ _ _ _ _ _ ha _ _ _ =>
    cases he; exact ⟨_,_,.ofLe .refl,⟨ha.wf.1,ha.sorted.1,ha.declared.1⟩,ht⟩
  | K_Handle_Fail ht _ _ _ _ _ _ _ _ _ _ ha _ _ => cases he; exact ⟨_,_,.ofLe .refl,ha,ht⟩
  | K_Sub _ hl hvs hsub ih =>
    obtain ⟨t,et,hle,ha,ht⟩ := ih he
    exact ⟨t,et,(Ty.ScopedLe.intro hl hvs hsub).trans hle,ha,ht⟩
  | _ => cases he

end
end Benitoite.Release.Refinement
