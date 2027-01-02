import Benitoite.Release.Refinement.MainStatements
import Benitoite.Release.Refinement.FiniteStepPreservation
import Benitoite.Release.Refinement.ControlLeafSelection
import Benitoite.Release.Refinement.AtTargets
import Benitoite.Release.Refinement.ExternalLeafSelection
import Benitoite.Release.Refinement.TypedCoverage
import Benitoite.Release.Refinement.CanonicalValues
import Benitoite.Release.Refinement.LazyInversion
import Benitoite.Release.Refinement.HandlerTyping
import Benitoite.Release.Refinement.MatchFacts

/-! # 進行: 継続の枠と組み込みの呼出し

継続の枠の逆転、値・escape・失敗・終了の状態、照合の途中の状態、依存列の長さ、ハンドラの探索、組み込みの関数の呼出しの進行を置く。
-/

namespace Benitoite.Release.Refinement
noncomputable section

/-! ## 継続の枠の逆転 -/

/-- drop の枠が指す場所は継続の場所の型を持つ。 -/
theorem ContTy.drop_cell {P B σ Ψ R ε l k a b Eb Re}
    (h : ContTy P B σ Ψ R ε (.drop l :: k) a b Eb Re) :
    ∃ b' t' e' r', Ψ l = some (.cont b' t' e' r') := by
  generalize hk : Frame.drop l :: k = ks at h
  induction h with
  | K_Drop hl _ _ _ => cases hk; exact ⟨_,_,_,_,hl⟩
  | K_Sub _ _ _ _ ih => exact ih hk
  | _ => cases hk

/-- guard の枠へ返す閉じた値は真偽の定数である。 -/
theorem ContTy.guard_boolean {P B σ Ψ R ε v cap arms next body k a b Eb Re w x}
    (h : ContTy P B σ Ψ R ε (.guardF v cap arms next body :: k) a b Eb Re)
    (hw : HasTypeVQ P B Ψ Qempty [] [] [] w x) (hle : Ty.ScopedLe P B [] [] [] x a) :
    ∃ c, w = .const (.boolean c) := by
  generalize hk : Frame.guardF v cap arms next body :: k = ks at h
  induction h generalizing x with
  | K_Guard _ _ _ _ _ _ _ _ _ _ _ _ hb _ _ _ _ _ =>
    cases hk
    have hi := hb.input_annotation
    have hv := HasTypeVQ.V_SubS hw hle hi.wf hi.sorted hi.declared
    cases hb
    exact hv.canonical_boolean (by
      simp [Capture.closeTy,substTyValues,Ty.bind,Ty.rawBind,Ty.core,Ty.norm])
  | K_Sub _ hsub hvs hs ih => exact ih hw (hle.trans (.intro hsub hvs hs)) hk
  | _ => cases hk

/-! ## 値・escape・失敗・終了の状態 -/

/-- 値を返す計算は、継続が空なら終端であり、そうでなければ先頭の枠に応じて遷移する。 -/
theorem StateTyE.return_progress {P B σ Eb q k μ v}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyE P B σ Eb (.run q k μ)) (hv : q.view = .ret v) :
    (State.run q k μ).Final ∨ ∃ l s', Step P B σ (.run q k μ) l s' := by
  have hstateRanges := h.rangesClosed
  obtain ⟨Ψ,R,a,b,e,e1,hs,hq,_,hk,_⟩ := h
  have hvt := hq.ret_view_typed (hranges := hstateRanges.1) hP hPB hB hs.wf hs.sorted hs.declared hv
  cases k with
  | nil => exact .inl ⟨v,hv⟩
  | cons f k =>
    right
    cases f with
    | letF n => exact ⟨_,_,.E_Return hv⟩
    | mark => exact ⟨_,_,.E_Mark hv⟩
    | update l => exact ⟨_,_,.E_Update hv⟩
    | release w =>
      obtain ⟨r,hr⟩ := hk.release_response_exists hB
      cases r with
      | none => exact ⟨_,_,.E_Release hv hr⟩
      | some r => exact ⟨_,_,.E_RelErr hv hr⟩
    | handleF cap cs => exact ⟨_,_,.E_HRet hv⟩
    | drop κ =>
      obtain ⟨_,_,_,_,hκ⟩ := hk.drop_cell
      rcases hs.cont_cell hκ with ⟨k',hc,_⟩ | hc
      · exact ⟨_,_,.E_DropRel hv hc⟩
      · exact ⟨_,_,.E_Drop hv hc⟩
    | guardF w cap arms next body =>
      obtain ⟨c,rfl⟩ := hk.guard_boolean hvt .refl
      cases c
      · exact ⟨_,_,.E_GuardF hv⟩
      · exact ⟨_,_,.E_GuardT hv⟩

/-- escape は関数の本体の中でだけ型が付き、継続の先頭の枠に応じて遷移する。 -/
theorem StateTyE.escape_progress {P B σ Eb q k μ v}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyE P B σ Eb (.run q k μ)) (hv : q.view = .escape v) :
    ∃ l s', Step P B σ (.run q k μ) l s' := by
  have hstateRanges := h.rangesClosed
  obtain ⟨Ψ,R,a,b,e,e1,hs,hq,_,hk,_⟩ := h
  obtain ⟨r,hR,_⟩ := hq.escape_view_value (hranges := hstateRanges.1) hP hPB hB hs.wf hs.sorted hs.declared hv
  cases k with
  | nil =>
    obtain ⟨_,_,hRe,_⟩ := hk.nil_inv rfl
    rw [hR] at hRe; cases hRe
  | cons f k =>
    cases f with
    | letF n => exact ⟨_,_,.E_EscLet hv⟩
    | mark => exact ⟨_,_,.E_EscMark hv⟩
    | update l =>
      obtain ⟨hn,_⟩ := hk.update_inv
      rw [hR] at hn; cases hn
    | release w =>
      obtain ⟨r,hr⟩ := hk.release_response_exists hB
      cases r with
      | none => exact ⟨_,_,.E_EscRel hv hr⟩
      | some r => exact ⟨_,_,.E_EscRelErr hv hr⟩
    | handleF cap cs => exact ⟨_,_,.E_EscHandle hv⟩
    | drop κ =>
      obtain ⟨_,_,_,_,hκ⟩ := hk.drop_cell
      rcases hs.cont_cell hκ with ⟨k',hc,_⟩ | hc
      · exact ⟨_,_,.E_EscDropRel hv hc⟩
      · exact ⟨_,_,.E_EscDrop hv hc⟩
    | guardF w cap arms next body =>
      obtain ⟨hn,_⟩ := hk.guard_effect rfl
      rw [hR] at hn; cases hn

/-- 失敗の状態は、継続が空なら終端であり、そうでなければ先頭の枠を外す。 -/
theorem StateTyE.error_progress {P B σ Eb rs k μ} (hB : B.CoreAssumptions P)
    (h : StateTyE P B σ Eb (.error rs k μ)) :
    (State.error rs k μ).Final ∨ ∃ l s', Step P B σ (.error rs k μ) l s' := by
  obtain ⟨Ψ,R,a,b,e,hs,hk,_⟩ := h
  cases k with
  | nil => exact .inl trivial
  | cons f k =>
    right
    cases f with
    | letF n => exact ⟨_,_,.E_ErrPopLet⟩
    | mark => exact ⟨_,_,.E_ErrPopMark⟩
    | update l => exact ⟨_,_,.E_ErrPopUpdate⟩
    | release w =>
      obtain ⟨r,hr⟩ := hk.release_response_exists hB
      cases r with
      | none => exact ⟨_,_,.E_ErrRel hr⟩
      | some r => exact ⟨_,_,.E_ErrRelErr hr⟩
    | handleF cap cs => exact ⟨_,_,.E_ErrPopHandle⟩
    | drop κ =>
      obtain ⟨_,_,_,_,hκ⟩ := hk.drop_cell
      rcases hs.cont_cell hκ with ⟨k',hc,_⟩ | hc
      · exact ⟨_,_,.E_ErrDropRel hc⟩
      · exact ⟨_,_,.E_ErrDrop hc⟩
    | guardF w cap arms next body => exact ⟨_,_,.E_ErrPopGuard⟩

/-- 終了の状態は、継続が空なら終端であり、そうでなければ先頭の枠を外す。 -/
theorem StateTyE.exit_progress {P B σ Eb n rs k μ} (hB : B.CoreAssumptions P)
    (h : StateTyE P B σ Eb (.exit n rs k μ)) :
    (State.exit n rs k μ).Final ∨ ∃ l s', Step P B σ (.exit n rs k μ) l s' := by
  obtain ⟨Ψ,R,a,b,e,hs,hk,_⟩ := h
  cases k with
  | nil => exact .inl trivial
  | cons f k =>
    right
    cases f with
    | letF m => exact ⟨_,_,.E_ExitPopLet⟩
    | mark => exact ⟨_,_,.E_ExitPopMark⟩
    | update l => exact ⟨_,_,.E_ExitPopUpdate⟩
    | release w =>
      obtain ⟨r,hr⟩ := hk.release_response_exists hB
      cases r with
      | none => exact ⟨_,_,.E_ExitRel hr⟩
      | some r => exact ⟨_,_,.E_ExitRelErr hr⟩
    | handleF cap cs => exact ⟨_,_,.E_ExitPopHandle⟩
    | drop κ =>
      obtain ⟨_,_,_,_,hκ⟩ := hk.drop_cell
      rcases hs.cont_cell hκ with ⟨k',hc,_⟩ | hc
      · exact ⟨_,_,.E_ExitDropRel hc⟩
      · exact ⟨_,_,.E_ExitDrop hc⟩
    | guardF w cap arms next body => exact ⟨_,_,.E_ExitPopGuard⟩

/-! ## 照合の途中の状態 -/

private theorem arms_alts {P B Ψ Q C Γ Φ R obs arms a b ε L}
    (h : HasTypeArmsQ P B Ψ Q C Γ Φ R obs arms a b ε L) :
    ∀ arm ∈ arms, ∃ δ, AltsTy P arm.alts a δ := by
  match h with
  | .nil _ => intro arm hm; cases hm
  | .plain ha _ _ _ _ hrest =>
    intro arm hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨_,ha⟩
    · exact arms_alts hrest arm hm
  | .guarded ha _ _ _ _ _ _ hrest =>
    intro arm hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨_,ha⟩
    · exact arms_alts hrest arm hm
termination_by structural h

/-- guard のない腕の選択肢の pattern が値に合えば、その腕に最初の一致がある。 -/
private theorem unguarded_select {P a v p} :
    ∀ {arms : List Arm}, (∀ arm ∈ arms, ∃ δ, AltsTy P arm.alts a δ) →
      p ∈ unguardedPats arms → (matchVal p v).isSome →
      ∃ (j : Nat) (alts : List Alt) (body : Comp) (ws : List Val),
        arms[j]? = some (Arm.mk alts none body) ∧ firstAlt v alts = some ws
  | [], _, hp, _ => by simp [unguardedPats] at hp
  | Arm.mk alts guard body :: arms, halts, hp, hm => by
    have hrest : ∀ arm ∈ arms, ∃ δ, AltsTy P arm.alts a δ :=
      fun arm h => halts arm (List.mem_cons_of_mem _ h)
    have later : (∃ (j : Nat) (as : List Alt) (bd : Comp) (ws : List Val),
          arms[j]? = some (Arm.mk as none bd) ∧ firstAlt v as = some ws) →
        ∃ (j : Nat) (as : List Alt) (bd : Comp) (ws : List Val), (Arm.mk alts guard body :: arms)[j]? = some (Arm.mk as none bd) ∧
          firstAlt v as = some ws := by
      rintro ⟨j,as,bd,ws,hj,hf⟩
      exact ⟨j+1,as,bd,ws,by simpa using hj,hf⟩
    cases guard with
    | some g => exact later (unguarded_select hrest (by simpa [unguardedPats] using hp) hm)
    | none =>
      simp only [unguardedPats,List.mem_append,List.mem_map] at hp
      rcases hp with ⟨alt,halt,rfl⟩ | hp
      · cases hf : firstAlt v alts with
        | none =>
          obtain ⟨δ,ha⟩ := halts _ List.mem_cons_self
          have hn := MatchFacts.firstAlt_none_all ha hf alt halt
          simp [hn] at hm
        | some ws => exact ⟨0,alts,body,ws,by simp,hf⟩
      · exact later (unguarded_select hrest hp hm)

private theorem resolve_unguarded {ρ : Nat → LocalRef} {alts : List Alt} {body : Comp} :
    ∀ {arms : List Arm} {j : Nat}, arms[j]? = some (Arm.mk alts none body) →
      ∃ body', (Arm.resolveLocalsList ρ arms)[j]? = some (Arm.mk alts none body')
  | [], _, h => by simp at h
  | Arm.mk as g m :: arms, j, h => by
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq,Arm.mk.injEq] at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      exact ⟨Comp.resolveLocals (upLocalSubst (Benitoite.Release.Arm.bindersOf as) ρ) m,
        by simp [Arm.resolveLocalsList]⟩
    | succ j =>
      simp only [List.getElem?_cons_succ] at h
      obtain ⟨b',hb⟩ := resolve_unguarded (ρ := ρ) h
      cases g <;> exact ⟨b',by simpa [Arm.resolveLocalsList] using hb⟩

/-- 照合の途中の状態は、網羅性と未確認の腕の範囲から、次の腕へ進むか本体か guard へ遷移する。 -/
theorem StateTyE.match_progress {P B σ Eb v cap arms next k μ}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyE P B σ Eb (.matchRun v cap arms next k μ)) :
    ∃ l s', Step P B σ (.matchRun v cap arms next k μ) l s' := by
  have hstateRanges := h.rangesClosed
  have hpref : MatchPrefix v arms next := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hp,_⟩ := h; exact hp
  obtain ⟨Ψ,R,Γ,Φ,Rs,root,obs,arms0,input,result,effects,L,ρ,hs,hc,hroot,_,harms,hex,_,
    harmsEq,hv,_⟩ := h.match_inputs hB.values
  have hvt := close_value_typed (hranges := hstateRanges.2.1) hP hPB hB hs.wf hs.sorted hs.declared hc hroot
  obtain ⟨p,hp,hpm⟩ := Capture.typed_coverage hPB.variance hP.logic hvt hex
  rw [←hv] at hpm
  obtain ⟨j,alts,body0,ws,hj,hf⟩ := unguarded_select (arms_alts harms) hp hpm
  obtain ⟨body1,hj'⟩ := resolve_unguarded (ρ := ρ) hj
  rw [←harmsEq] at hj'
  have hlt : next < arms.length := by
    rcases Nat.lt_or_ge next arms.length with hlt | hge
    · exact hlt
    · exfalso
      have hmem : Arm.mk alts none body1 ∈ arms.take next := by
        rw [List.take_of_length_le hge]; exact List.mem_of_getElem? hj'
      have hn := hpref _ hmem rfl
      change firstAlt v alts = none at hn
      rw [hf] at hn; cases hn
  have har : arms[next]? = some arms[next] := List.getElem?_eq_getElem hlt
  generalize arms[next] = ar at har
  obtain ⟨alts',guard',body'⟩ := ar
  cases hs' : firstAlt v alts' with
  | none => exact ⟨_,_,.E_MatchSkip har hs'⟩
  | some ws' =>
    cases guard' with
    | none => exact ⟨_,_,.E_MatchBody har hs'⟩
    | some g => exact ⟨_,_,.E_MatchGuard har hs'⟩

/-! ## 依存列の長さ -/

theorem signatureTel_names :
    ∀ (ns : List String) (ps : List Ty) (r : Ty) (e : Eff), ns.length = ps.length →
      (signatureTel ns ps r e).names = ns
  | [], [], _, _, _ => rfl
  | n :: ns, p :: ps, r, e, h => by
    simp only [signatureTel,Tel.names,signatureTel_names ns ps r e (by simpa using h)]
  | [], _ :: _, _, _, h => by cases h
  | _ :: _, [], _, _, h => by cases h

private theorem instantiated_arity (t : Tel) (rs : List RangeExpr) (ts : List Ty) (es : List Eff) :
    (instantiatedTel (Tel.instR rs t) ts es).arity = t.arity := by
  simp only [Tel.arity,instantiatedTel,Tel.names_bind,Tel.instR_eq_bind]

theorem arguments_length : ∀ {t : Tel} {vs : List Val} {x},
    Tel.arguments t vs = some x → vs.length = t.arity
  | .done _ _, [], _, _ => rfl
  | .param _ _ t, v :: vs, x, h => by
    simp only [Tel.arguments,Option.map_eq_some_iff] at h
    obtain ⟨y,hy,_⟩ := h
    have := arguments_length hy
    simp only [Tel.arity,Tel.names,Tel.names_bind] at this ⊢
    simp [this]
  | .done _ _, _ :: _, _, h => by simp [Tel.arguments] at h
  | .param _ _ _, [], _, h => by simp [Tel.arguments] at h

/-! ## ハンドラの探索 -/

/-- どの枠も処理しないのでなければ、最も内側の処理する枠で継続を分けられる。 -/
theorem SplitAt.of_not_noHandler {o : OpRef} : ∀ {k : Cont}, ¬ NoHandler k o →
    ∃ k1 cap h k2, SplitAt o k k1 cap h k2
  | [], hno => absurd (fun _ _ hin => by simp at hin) hno
  | f :: k, hno => by
    by_cases hf : ∃ cap h, f = .handleF cap h ∧ handles h o = true
    · obtain ⟨cap,h,rfl,hh⟩ := hf
      exact ⟨[],cap,h,k,rfl,hh,fun _ _ hin => by simp at hin⟩
    · have hno' : ¬ NoHandler k o := by
        intro hk; apply hno; intro cap h hin
        rcases List.mem_cons.mp hin with e | hin
        · cases hh : handles h o
          · rfl
          · exact absurd ⟨cap,h,e.symm,hh⟩ hf
        · exact hk cap h hin
      obtain ⟨k1,cap,h,k2,e,hh,hn⟩ := SplitAt.of_not_noHandler hno'
      refine ⟨f :: k1,cap,h,k2,by rw [e]; rfl,hh,fun cap' h' hin => ?_⟩
      rcases List.mem_cons.mp hin with e' | hin
      · cases hh' : handles h' o
        · rfl
        · exact absurd ⟨cap',h',e'.symm,hh'⟩ hf
      · exact hn cap' h' hin

/-- 操作を処理する節の一覧には、その操作の節がある。 -/
theorem findClause_of_handles {h : List Clause} {o : OpRef} (hh : handles h o = true) :
    ∃ c, findClause h o = some c := by
  unfold handles at hh
  unfold findClause
  obtain ⟨c,hc,hco⟩ := List.any_eq_true.mp hh
  cases e : h.find? (fun c => c.op == o) with
  | none => rw [List.find?_eq_none] at e; exact (e c hc hco).elim
  | some c' => exact ⟨c',rfl⟩

/-! ## 組み込みの関数の呼出し -/

private theorem store_arguments {P B Ψ b s ts es rs ws r e}
    (h : BuiltinArgs P B Ψ b s ts es rs ws r e)
    (hn : s.tparams.length = 1) (he : s.neffs = 0) (hr : s.rkinds = []) :
    ∃ a, ts = [a] ∧ es = [] ∧ rs = [] ∧ Ty.Annotation P [] [] a ∧ a.Normal := by
  have ht := h.admissible.typeCount
  rw [hn] at ht
  cases ts with
  | nil => cases ht
  | cons a ts =>
    have hts : ts = [] := List.length_eq_zero_iff.mp (by simpa using ht)
    subst ts
    have hes : es = [] := List.length_eq_zero_iff.mp (h.admissible.rowCount.trans he)
    have hrs : rs = [] := List.length_eq_zero_iff.mp (by simpa [hr] using h.ranges.1)
    exact ⟨a,rfl,hes,hrs,h.signature.types a List.mem_cons_self,(h.types a List.mem_cons_self).2⟩

private def refTel (kind : PrimKind) (a : Ty) : Tel :=
  match kind with
  | .refNew => .param "value" a (.done (.reference a) (Eff.single stateEff))
  | .refGet => .param "reference" (.reference a) (.done a (Eff.single stateEff))
  | .refSet => .param "reference" (.reference a)
      (.param "value" a (.done (.base .unit) (Eff.single stateEff)))
  | .refUpdate => .param "reference" (.reference a)
      (.param "f" (.fn ["value"] [a] a Eff.empty) (.done (.base .unit) (Eff.single stateEff)))
  | _ => .done (.base .unit) Eff.empty

private theorem store_tel {s : PrimSig} {a : Ty}
    (hk : s.kind = .refNew ∨ s.kind = .refGet ∨ s.kind = .refSet ∨ s.kind = .refUpdate)
    (hs : s.StoreShape) (hn : a.Normal) (hw : a.WF 0 0 0) :
    instantiatedTel (Tel.instR [] s.tel) [a] [] = refTel s.kind a := by
  change a.norm = a at hn
  rcases hk with hk | hk | hk | hk
  all_goals
    simp only [PrimSig.StoreShape,hk] at hs
    rcases hs with ⟨hns,_,_,hps,hr,he,_,_⟩
    simp only [instantiatedTel,Tel.bind,typeEnvAt,Nat.not_lt_zero,↓reduceIte,Nat.sub_zero,
      List.length_cons,List.length_nil,List.map_nil,Tel.instR,Tel.substRAt,Tel.mapRanges,
      PrimSig.tel,hns,hps,hr,he,Eff.single,signatureTel,Tel.rawMapRanges,Ty.rawMapRanges,
      Eff.rawMapRanges,Tel.norm,Ty.norm,Eff.norm,Tel.rawBind,Ty.rawBind,Nat.zero_lt_succ,
      List.getElem?_cons_zero,Option.getD_some,SubstEnv.up,Eff.rawBind,instAtoms_nil,
      substAtoms_nil,rowFails,List.range_zero,List.filter_nil,List.flatMap_nil,List.append_nil,refTel,hk]
    first
    | solve | simp only [shiftTypes_zero,hn,Ty.shiftV_of_wf_zero hw,mapRangeAtoms_rangeAt,
        instAtoms_nil,Nat.zero_add,Nat.lt_one_iff,upValues_id,mapRangesTys,Ty.normTys_eq_map,
        List.map_nil,Order.sortUnique_nil,rawBindTys_eq_map]
    | simp [shiftTypes_zero,Ty.shiftV_of_wf_zero hw,hn,rawBindTys,mapRangesTys,Ty.normTys,
        mapRangeAtoms_rangeAt,instAtoms_nil,Ty.rawBind,Ty.rawMapRanges,Ty.norm,Eff.empty,
        Eff.rawMapRanges,Eff.rawBind,Eff.norm,substAtoms_nil,instAtoms_nil,rowFails]

private theorem force_tel {s : PrimSig} {a : Ty}
    (hk : s.kind = .force) (hs : s.StoreShape) (hn : a.Normal) (hw : a.WF 0 0 0) :
    instantiatedTel (Tel.instR [] s.tel) [a] [] = .param "value" (.lazy a) (.done a Eff.empty) := by
  change a.norm = a at hn
  simp only [PrimSig.StoreShape,hk] at hs
  rcases hs with ⟨hns,_,_,hps,hr,he,_⟩
  simp only [instantiatedTel,Tel.bind,typeEnvAt,Nat.not_lt_zero,↓reduceIte,Nat.sub_zero,
    List.length_cons,List.length_nil,List.map_nil,Tel.instR,Tel.substRAt,Tel.mapRanges,
    PrimSig.tel,hns,hps,hr,he,Eff.empty,signatureTel,Tel.rawMapRanges,Ty.rawMapRanges,
    Eff.rawMapRanges,Tel.norm,Ty.norm,Eff.norm,Tel.rawBind,Ty.rawBind,Nat.zero_lt_succ,
    List.getElem?_cons_zero,Option.getD_some,SubstEnv.up,Eff.rawBind,instAtoms_nil,
    substAtoms_nil,rowFails,List.range_zero,List.filter_nil,List.flatMap_nil,List.append_nil]
  simp only [shiftTypes_zero,hn,Ty.shiftV_of_wf_zero hw,mapRangeAtoms_rangeAt,
    instAtoms_nil,Nat.zero_add,Nat.lt_one_iff,upValues_id,mapRangesTys,Ty.normTys_eq_map,
    List.map_nil,Order.sortUnique_nil,rawBindTys_eq_map]

/-- 参照の四つの組み込みの実引数は、具体化した署名の依存列で型が付く。 -/
private theorem reference_arguments {P B Ψ b s ts es rs ws r e}
    (hB : B.CoreAssumptions P) (hs : B.sig b = some s)
    (hk : s.kind = .refNew ∨ s.kind = .refGet ∨ s.kind = .refSet ∨ s.kind = .refUpdate)
    (h : BuiltinArgs P B Ψ b s ts es rs ws r e) :
    ∃ a, HasTypeTelArgsQ P B Ψ Qempty [] [] [] ws (refTel s.kind a) r e := by
  have sh := hB.store_shape b s hs (by rcases hk with hk | hk | hk | hk <;> simp [hk])
  have sh' := sh
  rcases hk with hk | hk | hk | hk
  all_goals
    simp only [PrimSig.StoreShape,hk] at sh'
    obtain ⟨a,rfl,rfl,rfl,ha,hn⟩ := store_arguments h sh'.2.1 sh'.2.2.1 sh'.2.2.2.2.2.2.1
    have ht := h.arguments
    rw [store_tel (by simp [hk]) sh hn ha.wf] at ht
    exact ⟨a,ht⟩

/-- 遅延の組み込みの実引数は、遅延の型を持つ一つの値である。 -/
private theorem force_arguments {P B Ψ b s ts es rs ws r e}
    (hB : B.CoreAssumptions P) (hs : B.sig b = some s) (hk : s.kind = .force)
    (h : BuiltinArgs P B Ψ b s ts es rs ws r e) :
    ∃ a, HasTypeTelArgsQ P B Ψ Qempty [] [] [] ws (.param "value" (.lazy a) (.done a Eff.empty)) r e := by
  have sh := hB.store_shape b s hs (by simp [hk])
  have sh' := sh
  simp only [PrimSig.StoreShape,hk] at sh'
  obtain ⟨a,rfl,rfl,rfl,ha,hn⟩ := store_arguments h sh'.2.1 sh'.2.2.1 sh'.2.2.2.2.2.2
  have ht := h.arguments
  rw [force_tel hk sh hn ha.wf] at ht
  exact ⟨a,ht⟩

private theorem rest_length {P B Ψ Q C Γ Φ ws t a e w}
    (h : HasTypeTelArgsQ P B Ψ Q C Γ Φ ws (Tel.bind (Tel.argumentsEnv w) t) a e) :
    ws.length = t.arity := by
  rw [h.length]; simp only [Tel.arity,Tel.names_bind]

/-- 引数のない列には空の実引数だけが型付く。 -/
private theorem no_arguments {P B Ψ b s ts es rs ws r e}
    (hp : s.params = []) (h : BuiltinArgs P B Ψ b s ts es rs ws r e) : ws = [] := by
  have hl := h.arguments.length
  rw [instantiated_arity] at hl
  simp only [PrimSig.tel,hp] at hl
  cases hn : s.names <;> simp_all [signatureTel,Tel.arity,Tel.names]

theorem StateTyE.primitive_progress_with {P B σ Eb q k μ b ts es rs ws} {Next : Prop}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyE P B σ Eb (.run q k μ)) (hv : q.view = .app (.prim b ts es (List.map RangeIx.fixed rs)) ws)
    (lift : ∀ {sg l s'}, B.sig b = some sg → sg.kind.Internal →
      Step P B σ (.run q k μ) l s' → Next)
    (respond : ∀ {Ψ sg r ef}, StoreOk P B σ Ψ μ → B.sig b = some sg →
      BuiltinArgs P B Ψ b sg (Ty.normTys ts) (es.map Eff.norm) rs ws r ef →
      ¬ sg.kind.Internal → Next) : Next := by
  have hstateRanges := h.rangesClosed
  obtain ⟨_,_,_,_,sg,_,_,_,_,hsig,hra,hpa,_⟩ := h.primitive_contract_inputs hP hPB hB hv
  have hparts := h
  obtain ⟨Ψ,R,a,c,e,e1,hs,hq,_,_,_,hcl,_⟩ := hparts
  obtain ⟨r,ef,hargs,_,_⟩ := hq.primitive_view_inputs (hranges := hstateRanges.1) hP hPB hB hs.wf hs.sorted hs.declared hcl hv hsig
  cases hkind : sg.kind with
  | pure | io | exit | resourceClose | resourceRequest =>
    exact respond hs hsig hargs (by rw [hkind]; exact id)
  | pathBases =>
    have hw : ws = [] := no_arguments (hB.pathBases_shape b sg hsig hkind).arguments hargs
    obtain ⟨rfl,rfl,rfl⟩ := hB.pathBases_empty_arguments hsig hkind hpa hra
    subst hw
    exact lift hsig (by rw [hkind]; trivial) (h.path_bases_apply_all hP hPB hB hv hsig hkind).1
  | refNew =>
    obtain ⟨x,ht⟩ := reference_arguments hB hsig (.inl hkind) hargs
    simp only [hkind,refTel] at ht
    cases ht with
    | param _ _ hrest =>
      have hl := rest_length hrest
      simp only [Tel.arity,Tel.names,List.length_nil] at hl
      obtain rfl := List.length_eq_zero_iff.mp hl
      obtain ⟨κ,hκ,_⟩ := hs.fresh
      exact lift hsig (by rw [hkind]; trivial) (.E_RefNew hv hsig hkind hκ)
  | refGet =>
    obtain ⟨x,ht⟩ := reference_arguments hB hsig (.inr (.inl hkind)) hargs
    simp only [hkind,refTel] at ht
    cases ht with
    | param _ hw hrest =>
      have hl := rest_length hrest
      simp only [Tel.arity,Tel.names,List.length_nil] at hl
      obtain rfl := List.length_eq_zero_iff.mp hl
      obtain ⟨l,y,rfl,hΨ,_⟩ := hw.canonical_ref rfl
      obtain ⟨v,hc,_⟩ := hs.ref_cell hΨ
      exact lift hsig (by rw [hkind]; trivial) (.E_RefGet hv hsig hkind hc)
  | refSet =>
    obtain ⟨x,ht⟩ := reference_arguments hB hsig (.inr (.inr (.inl hkind))) hargs
    simp only [hkind,refTel] at ht
    cases ht with
    | param _ hw hrest =>
      have hl := rest_length hrest
      simp only [Tel.arity,Tel.names,List.length_cons,List.length_nil] at hl
      obtain ⟨v,rfl⟩ : ∃ v, _ = [v] := List.length_eq_one_iff.mp hl
      obtain ⟨l,y,rfl,_,_⟩ := hw.canonical_ref rfl
      exact lift hsig (by rw [hkind]; trivial) (.E_RefSet hv hsig hkind)
  | refUpdate =>
    obtain ⟨x,ht⟩ := reference_arguments hB hsig (.inr (.inr (.inr hkind))) hargs
    simp only [hkind,refTel] at ht
    cases ht with
    | param _ hw hrest =>
      have hl := rest_length hrest
      simp only [Tel.arity,Tel.names,List.length_cons,List.length_nil] at hl
      obtain ⟨f,rfl⟩ : ∃ f, _ = [f] := List.length_eq_one_iff.mp hl
      obtain ⟨l,y,rfl,_,_⟩ := hw.canonical_ref rfl
      exact lift hsig (by rw [hkind]; trivial) (.E_RefUpdate hv hsig hkind)
  | force =>
    obtain ⟨x,ht⟩ := force_arguments hB hsig hkind hargs
    cases ht with
    | param _ hw hrest =>
      have hl := rest_length hrest
      simp only [Tel.arity,Tel.names,List.length_nil] at hl
      obtain rfl := List.length_eq_zero_iff.mp hl
      obtain ⟨l,y,rfl,hΨ,_⟩ := hw.canonical_lazy rfl
      rcases hs.lazy_cell hΨ with ⟨m,hc,_⟩ | ⟨v,hc,_⟩
      · exact lift hsig (by rw [hkind]; trivial) (.E_Force hv hsig hkind hc)
      · exact lift hsig (by rw [hkind]; trivial) (.E_ForceDone hv hsig hkind hc)

end
end Benitoite.Release.Refinement
