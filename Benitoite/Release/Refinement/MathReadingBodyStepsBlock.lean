import Benitoite.Release.Refinement.MathReadingBodyStepsCtx

/-! # 本体の帰納法の段: record の更新・照合・ブロックの段

record の更新の構成子の一意、`match` の照合、ブロックの文の段を置く。 -/

namespace Benitoite.Release.Refinement.Surface

section
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}
  {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv} {rows : List Bool} {C : TypeCtx}
  {Rf : ReflectEnv} {Ok : Check.Input → ReflectTermEnv → Prop}

/-- record の更新の検査（`E_RecordUpdate`）が通れば、更新する構成子の data の宣言の構成子はその構成子だけである（網羅の判定）。 -/
theorem Check.checkExprAt_recordUpdate_singleCon {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {c : ConName} {us : List Ty} {n : Nat}
    {positions : List Nat} {base : Expr} {args : Exprs} {a : Ty} {ε : Eff} {hh : Check.Hints} {gb ga : Check.Guide}
    {cd : ConDecl} (hsound : CheckFormation.Input.Sound q.formation q.D.core)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.recordUpdate c us n positions base args) a ε
      (.node .E_RecordUpdate hh [gb, ga]) = true) (hcd : q.D.cons c = some cd) :
    ∀ c' cd', q.D.cons c' = some cd' → cd'.data = cd.data → c' = c := by
  rw [Check.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · rename_i cd0 hcd0
    rw [hcd] at hcd0
    cases hcd0
    split at hc
    · rename_i δ hδ
      simp only [Check.allChecks, Bool.and_eq_true, Bool.and_true, decide_eq_true_eq] at hc
      obtain ⟨-, -, -, -, -, -, -, -, hex, -⟩ := hc
      exact CheckPatterns.exhaustiveWithView_singleCon hsound.ctors hex
    · cases hc
  · cases hc

/-- record の更新の検査（`E_RecordUpdateRefined`）が通れば、更新する構成子の data の宣言の構成子はその構成子だけである。 -/
theorem Check.checkExprAt_recordUpdateRefined_singleCon {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx}
    {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {c : ConName}
    {us : List Ty} {n : Nat} {positions : List Nat} {base : Expr} {args : Exprs} {a : Ty} {ε : Eff} {hh : Check.Hints}
    {gb ga : Check.Guide} {cd : ConDecl} (hsound : CheckFormation.Input.Sound q.formation q.D.core)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.recordUpdate c us n positions base args) a ε
      (.node .E_RecordUpdateRefined hh [gb, ga]) = true) (hcd : q.D.cons c = some cd) :
    ∀ c' cd', q.D.cons c' = some cd' → cd'.data = cd.data → c' = c := by
  rw [Check.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · rename_i _ rd cd0 hrd hcd0
    rw [hcd] at hcd0
    cases hcd0
    split at hc
    · rename_i δ hδ
      simp only [Check.allChecks, Bool.and_eq_true, Bool.and_true, decide_eq_true_eq] at hc
      obtain ⟨-, -, -, -, -, -, -, -, hex, -, -⟩ := hc
      exact CheckPatterns.exhaustiveWithView_singleCon hsound.ctors hex
    · cases hc
  · cases hc

section
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}

set_option maxHeartbeats 4000000 in
/-- record の更新の言明（構成子の一意を写しの環境に求めない形）: 元の値の data の型の構成子が一つであることは、検査の網羅の判定
（`Check.checkExprAt_recordUpdate_singleCon`）から得る。元の値と書いた欄の式の言明から、record の更新の式（`E_RecordUpdate`・
`E_RecordUpdateRefined`）の言明を得る。写しの値は、書いた位置を書いた欄の値の項に、書かない位置を元の値の欄の読みにした構成子の
値の項であり（`ReflectTermEnv.recordUpdate?_meaning`）、その解釈は検査の型の意味を満たす
（`Check.checkExprAt_recordUpdate_math`・`Check.checkExprAt_recordUpdateRefined_math`）。 -/
theorem Expr.MathMeaningAtIn.recordUpdateCon {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {c : ConName} {us : List Ty} {n : Nat} {positions : List Nat}
    {base : Expr} {args : Exprs} {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx}
    {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : cons = q.D.core.cons)
    (hsound : CheckFormation.Input.Sound q.formation q.D.core)
    (hag : E.RecordUpdateConAgree cons)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ)
    (hes : Check.ExprSupport q (.recordUpdate c us n positions base args))
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ihb : Expr.MathMeaningAtIn Obs cons ι ts η Q B base q rows Δ C Γ Φ R .other E path ηΓ)
    (ih : ∀ e ∈ args.reflectList, Expr.MathMeaningAtIn Obs cons ι ts η Q B e q rows Δ C Γ Φ R .other E path ηΓ) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.recordUpdate c us n positions base args) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_recordUpdate B _ _ _ _ _ _)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  have hus : Ty.SupportList (· ∈ q.formation.atoms) us := hes.1
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨ob, hob, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨os, hos, hout⟩ := Option.bind_eq_some_iff.mp ho
  simp only [reflectOuts] at hout
  obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hout
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
  · rw [hgp] at hu
    subst hu
    rw [Check.checkExprAt.eq_def] at hc
    simp at hc
  · rw [hgp] at hn
    subst hn
    obtain ⟨gb, ga, rfl⟩ : ∃ gb ga, gs = [gb, ga] := by
      match gs, hl with
      | [gb, ga], _ => exact ⟨gb, ga, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    have hcov : Expr.reflectCoveredWith q base gb = true ∧ Exprs.reflectCoveredWith q args ga = true := by
      rcases hr' with rfl | rfl <;>
        simpa only [Expr.reflectCoveredWith, Bool.and_eq_true] using hcvr
    have hhs : hh.Support q.formation.atoms := by
      simp only [Check.Guide.Support] at hg
      exact hg.1
    have hgb : gb.Support q.formation.atoms := by
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      exact hg.2.1
    have hga : ga.Support q.formation.atoms := by
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      exact hg.2.2.1
    obtain ⟨cd, hcd, hcb, hty, hmean, huniq⟩ : ∃ cd, q.D.cons c = some cd ∧
        Check.checkExprAt q rows Δ C Γ Φ R .other (Check.child path' 0) base (Ty.data cd.data us) ε gb = true ∧
        Check.checkTypesAt q rows Δ C Γ Φ R (Check.child path' 1) args (hh.tys 0) ε ga = true ∧
        (∀ (fs os : List (Option Observation)) (ι' : SymbolModel) (η' : ObservationEnvModel) (xs : List (Option Term)),
          MathMeaning cons ι ηΓ ((Ty.data cd.data us).subst ts []) (some (.dataValue c fs)) →
          MathMeanings cons ι ηΓ ((hh.tys 0).map (·.subst ts [])) os →
          interpretSlots ι' η' xs = recordUpdateFields n positions os fs →
          MathMeaning cons ι ηΓ (a.subst ts []) ((Term.dataValue c xs).interpret ι' η')) ∧
        ∀ c' cd', q.D.cons c' = some cd' → cd'.data = cd.data → c' = c := by
      rcases hr' with rfl | rfl
      · obtain ⟨cd, h1, h2, h3, h4⟩ := Check.checkExprAt_recordUpdate_math hr hD hcons hsound hctx hhs hus ha hc hη hΦ
        exact ⟨cd, h1, h2, h3, h4, Check.checkExprAt_recordUpdate_singleCon hsound hc h1⟩
      · obtain ⟨cd, h1, h2, h3, h4⟩ := Check.checkExprAt_recordUpdateRefined_math hr hD hcons hsound hctx hhs hus ha hc
          hη hΦ
        exact ⟨cd, h1, h2, h3, h4, Check.checkExprAt_recordUpdateRefined_singleCon hsound hc h1⟩
    have hcd' : cons c = some cd := by rw [hcons]; exact hcd
    have hdts : (Ty.data cd.data us).Support (· ∈ q.formation.atoms) := by
      simp only [Ty.Support]
      exact hus
    simp only [reflectChild, List.getElem?_cons_zero, Option.getD_some, List.getElem?_cons_succ] at hob hos
    have hmb := ihb (Check.child path' 0) gb (Ty.data cd.data us) ε ob hdts hgb hcb hob
      (hObs.of_sub fun _ hm => List.mem_append_left _ hm) hcov.1
    have hall := Exprs.reflectCasesList?_types_mathMeaning args ih (Check.child path' 1) (hh.tys 0) ε ga os
      (Ty.SupportList.iff.mp (hhs.tys 0)) hga hty hos
      (fun o' ho' => hObs.of_sub fun _ hm => List.mem_append_right _ (List.mem_flatMap.mpr ⟨o', ho', hm⟩))
      hcov.2
    refine reflectCombine_meaning
      (Ms := MathMeaning cons ι ηΓ ((Ty.data cd.data us).subst ts []) ::
        (hh.tys 0).map fun a => MathMeaning cons ι ηΓ (a.subst ts []))
      (.cons hmb (ListForall₂.casesMeaning_map hall)) ?_ ?_ hcs
    · intro xs w hx hb
      rcases xs with _ | ⟨b, xs⟩
      · cases hb
      · exact ReflectTermEnv.recordUpdate?_callsAll (hx b (by simp)) (fun x hx' => hx x (by simp [hx'])) hb
    · intro xs w hx hb
      rcases xs with _ | ⟨b, xs⟩
      · cases hb
      cases hx with
      | cons hb0 hxs =>
      obtain ⟨hnb, fs, hfs, slots, hw, hsl⟩ := ReflectTermEnv.recordUpdate?_meaning_at (ReflectTermEnv.RecordUpdateConAgree.at hag hcons huniq hcd') hcd' hb
        (by exact hb0)
      have hms := MathMeanings.of_forall₂ hxs
      rw [hfs] at hb0
      refine ⟨?_, fun hbool => absurd (by simpa using hbool) hnb⟩
      rw [hw, Option.bind_some]
      exact hmean fs _ ι η slots hb0 hms hsl

end

/-- 写しの宣言の環境は、プログラムの構成子の表で record の更新の条件（構成子の一意を求めない形）を満たす: 変性の妥当性から、
構成子の欄の型は最上位の適用を持たない。 -/
theorem Program.reflectTermDecls_recordUpdateConAgree {p : Program} (hv : p.declarations.core.VarianceValid)
    (locals : List (Option Term × Ty)) : (p.reflectTermDecls locals).RecordUpdateConAgree p.cons := by
  intro c d m fields hcon _
  simp only [Program.reflectTermDecls] at hcon
  obtain ⟨cd, hcd, he⟩ := Option.map_eq_some_iff.mp hcon
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, -, rfl⟩ := he
  exact ⟨cd, hcd, rfl, rfl, varianceValid_cons_noTopApp hv hcd⟩

/-- 定義の写しの環境は、プログラムの構成子の表で record の更新の条件（構成子の一意を求めない形）を満たす。 -/
theorem Program.reflectTermEnv_recordUpdateConAgree {p : Program} (hv : p.declarations.core.VarianceValid) (d : Def) :
    (p.reflectTermEnv d).RecordUpdateConAgree p.cons :=
  Program.reflectTermDecls_recordUpdateConAgree hv (ReflectTermEnv.paramLocals d.params)

/-- record の更新（構成子の一意を写しの環境に求めない形）。写しの環境の record の更新の一致
（`ReflectTermEnv.RecordUpdateConAgree`）は `Ok` から読む。 -/
theorem Expr.MathInv.recordUpdateCon
    (hcons : ∀ q E, Ok q E → cons = q.D.core.cons ∧ CheckFormation.Input.Sound q.formation q.D.core)
    (hru : ∀ q E, Ok q E → E.RecordUpdateConAgree cons) {c : ConName} {us : List Ty} {n : Nat} {positions : List Nat}
    {base : Expr} {args : Exprs} (ihb : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok base) (ih : ∀ e ∈ args.reflectList, Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.recordUpdate c us n positions base args) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  simp only [Expr.reflectOk, Bool.and_eq_true] at ho
  exact Expr.MathMeaningAtIn.recordUpdateCon k.reading k.transport (hcons q E k.ok).1 (hcons q E k.ok).2 (hru q E k.ok) k.ctx
    hs k.subst k.facts (ihb q Δ Γ Φ R .other E path ηΓ hs.2.1 ho.1 k) (Expr.MathInv.mem_other ih hs.2.2 ho.2 k)

/-! ## 照合の段

構成子の表の条件と、写しの入力のパターンの宣言の一致（`ReflectPatternDeclsAgree`）は `Ok` から読む。 -/

/-- 局所を積んでも `Ok` が保たれれば、局所の列を積んでも保たれる。 -/
theorem MathBodyCtx.okPushAll (hpush : ∀ q E te t, Ok q E → Ok q (E.push te t)) {q : Check.Input} :
    ∀ {E : ReflectTermEnv} (bs : List (Option Term × Ty)), Ok q E → Ok q (E.pushAll bs)
  | _, [], h => h
  | _, (te, t) :: bs, h => MathBodyCtx.okPushAll hpush bs (hpush q _ te t h)

/-- 束縛の型の列を足した文脈の前提: 腕が束縛の文脈で与える条件と、束縛の型の列を足した文脈の有限支持から組む。 -/
theorem MathBodyCtx.pushAll {q : Check.Input} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {E : ReflectTermEnv}
    {path : List Pred} {ηΓ : ObservationEnvModel} (k : MathBodyCtx Ok cons ι ts η Q q Γ Φ R E path ηΓ)
    (hpush : ∀ q E te t, Ok q E → Ok q (E.push te t)) {δ : List Ty} {bs : List (Option Term × Ty)} {Φ' path₁ : List Pred}
    {ηΓ' : ObservationEnvModel} (hctx : CheckFormation.CtxSupport q.formation.atoms (bindParams Γ δ))
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ' (bindParams Γ δ)) (hΦ : ∀ x ∈ Φ', x.interpret ι ηΓ' = true)
    (hL : (E.pushAll bs).MathLocals ι η ηΓ' (bindParams Γ δ)) (hQ : (E.pushAll bs).LocalsCallsAll ι η Q path₁)
    (hp : ∀ x ∈ path₁, x.interpret ι η = true) :
    MathBodyCtx Ok cons ι ts η Q q (bindParams Γ δ) Φ' (R.map (Ty.shiftV δ.length 0)) (E.pushAll bs) path₁ ηΓ' where
  ok := MathBodyCtx.okPushAll hpush bs k.ok
  reading := k.reading
  transport := k.transport
  ctx := hctx
  ret := by
    intro r hr
    obtain ⟨r0, hr0, rfl⟩ := Option.map_eq_some_iff.mp hr
    exact (Ty.support_shiftV_iff _ r0 _ 0).mpr (k.ret r0 hr0)
  subst := hη
  facts := hΦ
  locals := hL
  calls := hQ
  path := hp

/-- `match` の式。型パラメータが値の kind であること（`hCv`）と、構成子の欄の型が読めること（`hread`）を置く。 -/
theorem Expr.MathInv.matchE
    (hcons : ∀ q E, Ok q E → cons = q.D.core.cons ∧ CheckFormation.Input.Sound q.formation q.D.core)
    (hDp : ∀ q E, Ok q E → ReflectPatternDeclsAgree q B) (hread : ConsFieldsReadable cons) (hCv : ∀ x ∈ C, x.kind = .value)
    (hpush : ∀ q E te t, Ok q E → Ok q (E.push te t)) {b : Ty} {s : Expr} {arms : Arms} (ihs : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok s)
    (iha : Arms.MathInv Obs cons ι ts η Q B rows C Rf Ok arms) : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.matchE b s arms) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  simp only [Expr.reflectOk, Bool.and_eq_true] at ho
  exact Expr.MathMeaningAtIn.matchE_ofCtx k.reading k.transport (hcons q E k.ok).1 hread (hcons q E k.ok).2
    (hDp q E k.ok) hs.1 hCv k.subst k.facts k.locals k.calls k.path (ihs q Δ Γ Φ R .other E path ηΓ hs.2.1 ho.1 k)
    (fun T path₁ st ηΓ' hT hη hL hQ hp hroot hsC =>
      iha q _ _ _ _ p _ _ _ _ hs.2.2 ho.2
        { ok := hpush q E st T k.ok, reading := k.reading, transport := k.transport,
          ctx := CheckFormation.CtxSupport.extend k.ctx hT,
          ret := MathBodyCtx.retShiftV k.ret 1,
          subst := hη, facts := fun _ h => by simp at h, locals := hL, calls := hQ, path := hp } hroot hsC)

/-- 空の腕の列。 -/
theorem Arms.MathInv.nil : Arms.MathInv Obs cons ι ts η Q B rows C Rf Ok .nil :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Arms.MathMeaningAtIn.nil

/-- guard の無い腕。 -/
theorem Arms.MathInv.consPlain
    (hcons : ∀ q E, Ok q E → cons = q.D.core.cons ∧ CheckFormation.Input.Sound q.formation q.D.core)
    (hDp : ∀ q E, Ok q E → ReflectPatternDeclsAgree q B) (hpush : ∀ q E te t, Ok q E → Ok q (E.push te t))
    {alts : List Alternative} {body : Block} {rest : Arms} (ihb : Block.MathInv Obs cons ι ts η Q B rows C Rf Ok body) (ihr : Arms.MathInv Obs cons ι ts η Q B rows C Rf Ok rest) :
    Arms.MathInv Obs cons ι ts η Q B rows C Rf Ok (.cons alts none body rest) := by
  intro q Δ Γ Φ R p E path s ηΓ hs ho k hroot hsC
  simp only [Arms.reflectOk, Bool.and_eq_true] at ho
  exact Arms.MathMeaningAtIn.consPlain (hcons q E k.ok).1 (hDp q E k.ok) (hcons q E k.ok).2 k.ctx k.subst k.locals
    k.calls k.path hroot hsC
    (fun _ _ _ _ hctx hη hΦ hL hQ hp => ihb q _ _ _ _ p _ _ _ hs.2.1 ho.1 (k.pushAll hpush hctx hη hΦ hL hQ hp))
    (fun _ => ihr q Δ Γ _ R p E path s ηΓ hs.2.2 ho.2 k hroot hsC)

/-- guard を持つ腕。guard は、継続を隠した文脈で、戻りの型を持たない末尾でない位置で検査する。 -/
theorem Arms.MathInv.consGuarded
    (hcons : ∀ q E, Ok q E → cons = q.D.core.cons ∧ CheckFormation.Input.Sound q.formation q.D.core)
    (hDp : ∀ q E, Ok q E → ReflectPatternDeclsAgree q B) (hpush : ∀ q E te t, Ok q E → Ok q (E.push te t))
    {alts : List Alternative} {guard : Expr} {body : Block} {rest : Arms} (ihg : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok guard) (ihb : Block.MathInv Obs cons ι ts η Q B rows C Rf Ok body)
    (ihr : Arms.MathInv Obs cons ι ts η Q B rows C Rf Ok rest) : Arms.MathInv Obs cons ι ts η Q B rows C Rf Ok (.cons alts (some guard) body rest) := by
  intro q Δ Γ Φ R p E path s ηΓ hs ho k hroot hsC
  simp only [Arms.reflectOk, Bool.and_eq_true] at ho
  exact Arms.MathMeaningAtIn.consGuarded (hcons q E k.ok).1 (hDp q E k.ok) (hcons q E k.ok).2 k.ctx k.subst k.locals
    k.calls k.path hroot hsC
    (fun _ _ _ _ hctx hη hΦ hL hQ hp =>
      ihg q _ _ _ none .other _ _ _ hs.1 ho.1.1
        { ok := MathBodyCtx.okPushAll hpush _ k.ok, reading := k.reading, transport := k.transport,
          ctx := CheckFormation.CtxSupport.hideConts hctx, ret := MathBodyCtx.retNone,
          subst := ObservationEnvModel.MathCtxSubst.hideConts hη, facts := hΦ,
          locals := ReflectTermEnv.MathLocals.hideConts hL, calls := hQ, path := hp })
    (fun _ _ _ _ hctx hη hΦ hL hQ hp => ihb q _ _ _ _ p _ _ _ hs.2.1 ho.1.2 (k.pushAll hpush hctx hη hΦ hL hQ hp))
    (fun _ => ihr q Δ Γ _ R p E path s ηΓ hs.2.2 ho.2 k hroot hsC)

/-! ## ブロックの段 -/

/-- 空のブロック。 -/
theorem Block.MathInv.empty : Block.MathInv Obs cons ι ts η Q B rows C Rf Ok .empty :=
  fun _ _ _ _ _ _ _ _ _ _ _ k => Block.MathMeaningAtIn.empty k.reading k.transport k.subst k.facts

/-- 最後の式。 -/
theorem Block.MathInv.last {e : Expr} (ih : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) : Block.MathInv Obs cons ι ts η Q B rows C Rf Ok (.last e) :=
  fun q Δ Γ Φ R p E path ηΓ hs ho k =>
    Block.MathMeaningAtIn.last k.reading k.transport k.subst k.facts (ih q Δ Γ Φ R p E path ηΓ hs ho k)

/-- 値を捨てる最後の式。 -/
theorem Block.MathInv.lastDiscard {e : Expr} (ih : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) : Block.MathInv Obs cons ι ts η Q B rows C Rf Ok (.lastDiscard e) :=
  fun q Δ Γ Φ R _ E path ηΓ hs ho k =>
    Block.MathMeaningAtIn.lastDiscard k.reading k.transport k.subst k.facts (ih q Δ Γ Φ R .other E path ηΓ hs ho k)

/-- 束縛で終わるブロック。 -/
theorem Block.MathInv.lastBind {bk : BindKind} {t : Ty} {e : Expr} (ih : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) : Block.MathInv Obs cons ι ts η Q B rows C Rf Ok (.lastBind bk t e) :=
  fun q Δ Γ Φ R _ E path ηΓ hs ho k =>
    Block.MathMeaningAtIn.lastBind k.reading k.transport k.subst k.facts hs.1 (ih q Δ Γ Φ R .other E path ηΓ hs.2 ho k)

/-- 値を捨てる式に続くブロック。 -/
theorem Block.MathInv.discard {e : Expr} {rest : Block} (ihr : Block.MathInv Obs cons ι ts η Q B rows C Rf Ok rest) : Block.MathInv Obs cons ι ts η Q B rows C Rf Ok (.discard e rest) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  simp only [Block.reflectOk, Bool.and_eq_true] at ho
  exact Block.MathMeaningAtIn.discard k.reading k.transport k.subst k.facts (ihr q Δ Γ Φ R p E path ηΓ hs.2 ho.2 k)

/-- 式の文に続くブロック。 -/
theorem Block.MathInv.seq {e : Expr} {rest : Block} (ihe : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) (ihr : Block.MathInv Obs cons ι ts η Q B rows C Rf Ok rest) : Block.MathInv Obs cons ι ts η Q B rows C Rf Ok (.seq e rest) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  simp only [Block.reflectOk, Bool.and_eq_true] at ho
  exact Block.MathMeaningAtIn.seq k.reading k.transport k.subst k.facts (ihe q Δ Γ Φ R .other E path ηΓ hs.1 ho.1 k)
    (fun _ hΦ' => ihr q Δ Γ _ R p E path ηΓ hs.2 ho.2 (k.withFacts hΦ' k.path))

/-- 束縛に続くブロック: 続きのブロックの不変条件を、局所を一つ積んだ文脈で当てる。 -/
theorem Block.MathInv.bind (hpush : ∀ q E te t, Ok q E → Ok q (E.push te t)) {bk : BindKind} {t : Ty} {e : Expr}
    {rest : Block} (ihe : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) (ihr : Block.MathInv Obs cons ι ts η Q B rows C Rf Ok rest) : Block.MathInv Obs cons ι ts η Q B rows C Rf Ok (.bind bk t e rest) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  simp only [Block.reflectOk, Bool.and_eq_true] at ho
  exact Block.MathMeaningAtIn.bind k.reading k.transport k.subst k.facts k.locals k.calls k.path hs.1
    (ihe q Δ Γ Φ R .other E path ηΓ hs.2.1 ho.1 k)
    (fun _ _ hη hΦ hL hQ hp => ihr q _ _ _ _ p _ _ _ hs.2.2 ho.2 (k.push hpush hs.1 hη hΦ hL hQ hp))


/-- パターンの束縛に続くブロック: 束縛の型の列の有限支持は、パターンの型付け（`CheckPatterns.surfacePatTy_support`）から得る。 -/
theorem Block.MathInv.bindPat
    (hcons : ∀ q E, Ok q E → cons = q.D.core.cons ∧ CheckFormation.Input.Sound q.formation q.D.core)
    (hDp : ∀ q E, Ok q E → ReflectPatternDeclsAgree q B) (hread : ConsFieldsReadable cons) (hCv : ∀ x ∈ C, x.kind = .value)
    (hpush : ∀ q E te t, Ok q E → Ok q (E.push te t)) {x : BindKind} {pat : Pattern} {t : Ty} {e : Expr}
    {rest : Block} (ihe : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) (ihr : Block.MathInv Obs cons ι ts η Q B rows C Rf Ok rest) : Block.MathInv Obs cons ι ts η Q B rows C Rf Ok (.bindPat x pat t e rest) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  simp only [Block.reflectOk, Bool.and_eq_true] at ho
  exact Block.MathMeaningAtIn.bindPat_ofCtx k.reading k.transport (hcons q E k.ok).1 hread (hcons q E k.ok).2
    (hDp q E k.ok) hs.1 hCv k.subst k.facts k.locals k.calls k.path (ihe q Δ Γ Φ R .other E path ηΓ hs.2.1 ho.1 k)
    (fun δ hδ _ _ hη hΦ hL hQ hp => ihr q _ _ _ _ p _ _ _ hs.2.2 ho.2
      (k.pushAll hpush (CheckFormation.CtxSupport.bindParams k.ctx (Ty.SupportList.iff.mp
        (CheckPatterns.surfacePatTy_support (hcons q E k.ok).2 hs.1 hδ))) hη hΦ hL hQ hp))

/-- パターンで終わるブロック。 -/
theorem Block.MathInv.lastPat
    (hcons : ∀ q E, Ok q E → cons = q.D.core.cons ∧ CheckFormation.Input.Sound q.formation q.D.core)
    (hDp : ∀ q E, Ok q E → ReflectPatternDeclsAgree q B) (hread : ConsFieldsReadable cons) (hCv : ∀ x ∈ C, x.kind = .value)
    {x : BindKind} {pat : Pattern} {t : Ty} {e : Expr} (ihe : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) : Block.MathInv Obs cons ι ts η Q B rows C Rf Ok (.lastPat x pat t e) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  simp only [Block.reflectOk] at ho
  exact Block.MathMeaningAtIn.lastPat_ofCtx k.reading k.transport (hcons q E k.ok).1 hread (hcons q E k.ok).2
    (hDp q E k.ok) hs.1 hCv k.subst k.facts (ihe q Δ Γ Φ R .other E path ηΓ hs.2 ho k)

end

end Benitoite.Release.Refinement.Surface
