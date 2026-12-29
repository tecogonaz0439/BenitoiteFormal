import Benitoite.Release.Refinement.MathReadingCloseSigs
import Benitoite.Release.Refinement.MathReadingBodyMeaning

/-!
# `@reflect` の関数の呼出しの結果の型の意味（呼出しの形によらない段）

依存列に引数を当てる呼出しの検査（`Surface.Check.callTel_result_math` の前提）と、表の行の結果の篩の成り立ち
（`LogicDefs.ResultHoldsAt`）を、署名を閉じた証人の列で結ぶ。

- 証人の列は、呼出しの型引数に呼ぶ側の閉じた型引数を代入し、局所の値を閉じた列
  `W = ((as.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)` である。`ResultHoldsAt` は、その篩の署名を呼ぶ側の
  記号の意味で閉じた列 `W.map (Ty.closeSigs ι)` で使う。
- 呼ばれる側の引数の観測 `us` は、依存列に当てた値の項の解釈の列である。
- 宣言の対応（`hdecl`）は、表の行の結果の型の意味から検査の依存列の結果の型の意味への移しで置く（範囲の変数を持たない宣言では
  同じ型である。`Surface.Program.reflectCall_declResult_eq`）。
- 結論は、適用の値 `ι.apply (.defined g) (Ty.typeArgSorts W) us` が、呼ぶ側の検査の型の意味を満たすことである。

引数の側（呼出しの条件 `LogicDefs.CallArgsPre`）は `LogicDefs.callArgsPre_closeSigs` に置く。
-/
namespace Benitoite.Release.Refinement

/-- 呼ばれる側の前提を、署名を閉じた証人の列で満たせば、呼出しの条件 `CallArgsPre` が成り立つ。署名の型引数の位置の
sort の列は、閉じる前の証人の列の sort の列とする。 -/
theorem LogicDefs.callArgsPre_closeSigs {cons : ConName → Option ConDecl} {L : LogicDefs}
    (hcons : ConsFieldsNoTVar cons) (hread : ConsFieldsReadable cons)
    (hwf : Surface.LogicDefs.reflectWellFormedOk L = true) {g : FunName} {d : LogicDef} (hd : L.lookup g = some d)
    {ι : SymbolModel} (hap : ι.apply = L.standardModel.apply) {η : ObservationEnvModel} {sig : SymbolSig}
    {args : List (Option Term)} {W : List Ty} (hsorts : Ty.typeArgSorts W = sig.resolvedTypeArgs ι)
    (hl : W.length = d.tparams) (hw : ∀ t ∈ W.map (Ty.closeSigs ι), t.WF 0 0 0) (ho : ∀ t ∈ W, t.Ordinary)
    (hps : ∀ a ∈ d.params, a.ReadPredsAt (fun _ _ => True))
    (hargs : MathArgs cons ι (d.params.map (·.subst W [])) (symArgs ι η sig.arguments args))
    (hrefs : ∀ p ∈ d.argumentRefinements,
      p.interpret ι (ObservationEnvModel.ofArgs (symArgs ι η sig.arguments args)) = true) :
    L.CallArgsPre cons ι η g sig args :=
  ⟨W.map (Ty.closeSigs ι), by rw [Ty.typeArgSorts_closeSigs, hsorts],
    LogicDefs.argsPre_closeSigs hcons hread hwf hd hap hl hw ho hps hargs hrefs⟩

/-- 依存列に引数を当てる `@reflect` の関数の呼出しの結果: 依存列の検査と部分型の検査が通り、表の行の結果の型の意味が検査の
依存列の結果の型の意味に移り、署名を閉じた証人の列で結果の篩の行が成り立てば、呼ばれる側の引数の観測（依存列に当てた値の
項の解釈）での適用の値は、呼ぶ側の検査の型の意味を満たす。 -/
theorem Surface.Check.reflectCall_result_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Surface.Check.Input} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {path : List Nat} {vs : List Val} {T : Tel}
    {as : List Ty} {a : Ty} {hh : Surface.Check.Hints} {tys : List Ty} {nt nr' nt' nv' : Nat}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : ConsFieldsNoTVar cons)
    (hread : ConsFieldsReadable cons) (hpar : ∀ τs os, ι.apply (.param 0) τs os = none)
    (ha : a.Support (· ∈ q.formation.atoms)) (hhs : hh.Support q.formation.atoms)
    (hT : T.Support (· ∈ q.formation.atoms)) (has : Ty.SupportList (· ∈ q.formation.atoms) as)
    (hw : (Ty.dependentFn T).WF 0 nt 0) (hn : nt ≤ as.length) (hrw : T.RowsIn (· < 0))
    (hasw : ∀ a ∈ as, ((a.subst ts []).eraseRanges).WF nr' nt' nv')
    (hv : Surface.Check.valsTel q C Γ tys.length (bindParams Γ tys) (liftMany tys.length Φ) path
      vs (Tel.shiftV tys.length 0 (Surface.CheckFormation.instTel q.formation T as [])) (hh.ty 0) (hh.eff 0)
      hh 0 = true)
    (hsub : Surface.Check.subtype q (bindParams Γ tys) (liftMany tys.length Φ) hh 0 (hh.ty 0)
      (a.shiftV tys.length 0) = true)
    (hvs : ∀ v ∈ vs, (v.toTerm?).isSome = true)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) (os : List (Option Observation))
    (hos : MathMeanings cons ι ηΓ (tys.map (·.subst ts [])) os)
    {L : LogicDefs} (hwf : Surface.LogicDefs.reflectWellFormedOk L = true) {g : FunName} {d : LogicDef}
    (hd : L.lookup g = some d) (hap : ι.apply = L.standardModel.apply) (hf : T.result.ReadPredsAt (fun _ _ => True))
    {nr nt₂ : Nat} (hretw : d.ret.WF nr nt₂ vs.length)
    (hl : (((as.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)).length = d.tparams)
    (hW : ∀ t ∈ ((as.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv), t.WF 0 0 0)
    (hWs : ∀ t ∈ (((as.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)).map (Ty.closeSigs ι), t.WF 0 0 0)
    (hps : ∀ a ∈ d.params, a.ReadPredsAt (fun _ _ => True)) (hrr : d.ret.ReadPredsAt (fun _ _ => True))
    (hargs : MathArgs cons ι (d.params.map (·.subst (((as.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)) []))
      (vs.map fun v => (v.toTerm?).bind (Term.interpret ι (ηΓ.bindArgs os))))
    (hrefs : ∀ p ∈ d.argumentRefinements, p.interpret ι
      (ObservationEnvModel.ofArgs (vs.map fun v => (v.toTerm?).bind (Term.interpret ι (ηΓ.bindArgs os)))) = true)
    (hres : L.ResultHoldsAt cons L.standardModel g
      ((((as.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)).map (Ty.closeSigs ι))
      (vs.map fun v => (v.toTerm?).bind (Term.interpret ι (ηΓ.bindArgs os))))
    (hdecl : ∀ w, MathMeaning cons ι
        (ηΓ.bindArgs (vs.map fun v => (v.toTerm?).bind (Term.interpret ι (ηΓ.bindArgs os))))
        (d.ret.subst (((as.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)) []) w →
      MathMeaning cons ι (ηΓ.bindArgs (vs.map fun v => (v.toTerm?).bind (Term.interpret ι (ηΓ.bindArgs os))))
        (T.result.subst (((as.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)) []) w) :
    MathMeaning cons ι ηΓ (a.subst ts [])
      (ι.apply (.defined g) (Ty.typeArgSorts (((as.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)))
        (vs.map fun v => (v.toTerm?).bind (Term.interpret ι (ηΓ.bindArgs os)))) := by
  have ho : ∀ t ∈ ((as.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv), t.Ordinary := by
    intro t ht
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp ht
    exact Ty.closeValues_ordinary _ u
  have h1 := LogicDefs.ResultHoldsAt.closeSigs_math hcons hread hwf hd hap hres hl hWs ho hps hrr hargs hrefs
  have hlen : (vs.map fun v => (v.toTerm?).bind (Term.interpret ι (ηΓ.bindArgs os))).length = vs.length :=
    List.length_map _
  have h2 := (MathMeaning.subst_env_agree hpar hW hretw (fun i hi =>
    ObservationEnvModel.ofArgs_agree_bindArgs ηΓ _ i (by rw [hlen]; exact hi)) _).mp h1
  exact Surface.Check.callTel_result_math hr hD hread hpar ha hhs hT has hw hn hrw hasw hf hv hsub hvs hη hΦ os hos
    _ (hdecl _ h2)

/-- 表の行の引数の篩は、宣言の仮引数の型の最上位の篩を全ての引数の範囲へ写した述語の列である。 -/
theorem Surface.Program.reflectDefRow?_argumentRefinements {formation : Surface.CheckFormation.Input}
    {guideOf : FunName → Option Surface.Check.Guide} {p : Surface.Program} {U : ReflectUniverse}
    {R : Surface.ReflectEnv} {choice : FunName → Option Surface.DefaultMeasureChoice} {f : FunName} {r : LogicDef}
    (h : p.reflectDefRow? formation guideOf U R choice f = some r) :
    ∃ d, p.defs f = some d ∧ r.argumentRefinements = ((List.range d.params.length).zip d.params).map
      (fun x : Nat × Ty => Pred.ofConjuncts
        (x.2.refinementPredicates.map (predBind (Surface.argumentRefinementEnv d.params.length x.1)))) := by
  unfold Surface.Program.reflectDefRow? at h
  split at h
  · cases h
  · obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨g, hg, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨o, ho, h⟩ := Option.map_eq_some_iff.mp h
    subst h
    exact ⟨d, hd, rfl⟩

/-- 宣言の対応: 写しの環境の署名が `@reflect` の関数の署名（`Program.reflectCallSig`）で、型付けの入力の宣言と対応する
（`ReflectDeclsAgree`）とき、表の行の型パラメータの数・仮引数の型・結果の型は、型付けの宣言の型の範囲の変数を消した型
（`Ty.eraseRanges`）である。 -/
theorem Surface.Program.reflectDefsWith_declAgree {formation : Surface.CheckFormation.Input}
    {guideOf : FunName → Option Surface.Check.Guide} {p : Surface.Program} {U : ReflectUniverse}
    {R : Surface.ReflectEnv} {choice : FunName → Option Surface.DefaultMeasureChoice} {q : Surface.Check.Input}
    {B : Surface.ReflectBodyEnv} {E : Surface.ReflectTermEnv} (hagree : Surface.ReflectDeclsAgree q B E)
    (hE : E.sigOf = p.reflectCallSig) {f : FunName} {sig : Surface.ReflectCallSig} (hsig : E.sigOf f = some sig)
    {r : LogicDef} (hl : (p.reflectDefsWith formation guideOf U R choice).lookup f = some r) :
    ∃ fd : Surface.FunDecl, q.D.funs f = some fd ∧ r.tparams = fd.tparams.length ∧
      r.params = fd.params.map Ty.eraseRanges ∧ r.ret = fd.ret.eraseRanges ∧
      r.argumentRefinements = ((List.range fd.params.length).zip fd.params).map
        (fun x : Nat × Ty => Pred.ofConjuncts
          (x.2.refinementPredicates.map (predBind (Surface.argumentRefinementEnv fd.params.length x.1)))) := by
  obtain ⟨-, hrow⟩ := Surface.Program.reflectDefsWith_lookup_component hl
  obtain ⟨d, -, -, hd, -, -, ht, hp, hr, -⟩ := Surface.Program.reflectDefRow?_types hrow
  obtain ⟨d', hd', harg⟩ := Surface.Program.reflectDefRow?_argumentRefinements hrow
  rw [hd] at hd'
  cases hd'
  obtain ⟨fd, hfd, hn, hpp, hrr⟩ := hagree.sigs f sig hsig
  rw [hE] at hsig
  unfold Surface.Program.reflectCallSig at hsig
  rw [hd] at hsig
  by_cases hrf : p.isReflectFun f = true
  · simp only [hrf, ↓reduceIte, Option.some.injEq] at hsig
    subst hsig
    refine ⟨fd, hfd, ?_, ?_, ?_, ?_⟩
    · rw [ht]; exact hn.symm
    · rw [hp, hpp]
    · rw [hr, hrr]
    · rw [harg, hpp]
  · simp [hrf] at hsig

/-- 呼出しの証人の列（型引数に呼ぶ側の閉じた型引数を代入し、範囲の変数を消し、局所の値を閉じた列）と、その署名を閉じた列は閉じていて、
継続の型を持たない。長さと sort の列は、型引数に呼ぶ側の型引数を代入した列と同じである。 -/
theorem reflectCallWitness_facts (ι : SymbolModel) (η : ObservationEnvModel) {ts as : List Ty} {nv : Nat}
    (hasw : ∀ a ∈ as, ((a.subst ts []).eraseRanges).WF 0 0 nv) :
    (∀ t ∈ ((as.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues η.closeEnv), t.WF 0 0 0) ∧
      (∀ t ∈ (((as.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues η.closeEnv)).map (Ty.closeSigs ι), t.WF 0 0 0) ∧
      (∀ t ∈ ((as.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues η.closeEnv), t.Ordinary) ∧
      (((as.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues η.closeEnv)).length = as.length ∧
      Ty.typeArgSorts (((as.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues η.closeEnv)) =
        Ty.typeArgSorts (as.map (·.subst ts [])) := by
  have hw : ∀ t ∈ ((as.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues η.closeEnv), t.WF 0 0 0 := by
    intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hu
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    exact Ty.closeValues_wf η.closeEnv_closed _ (hasw a ha)
  refine ⟨hw, fun t ht => ?_, fun t ht => ?_, by simp,
    by rw [Ty.typeArgSorts_closeValues, Ty.typeArgSorts_eraseRanges]⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hu
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
    exact Ty.closeSigs_closeValues_wf ι (Ty.closeValues_wf η.closeEnv_closed _ (hasw a ha))
  · obtain ⟨u, -, rfl⟩ := List.mem_map.mp ht
    exact Ty.closeValues_ordinary _ u

/-- 引数の名前と型の列から作る依存列の結果の型は、宣言の結果の型である。 -/
theorem Tel.result_signatureTel : (ns : List String) → (ps : List Ty) → (r : Ty) → (e : Eff) →
    (signatureTel ns ps r e).result = r
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | _ :: ns, _ :: ps, r, e => Tel.result_signatureTel ns ps r e

/-- 宣言の対応（範囲の変数を持たない結果の型）: 範囲の実引数の無い呼出しの検査の依存列の結果の型は、表の行の結果の型で
ある。表の行の結果の型は宣言の結果の型の範囲の変数を消した型で（`Surface.Program.reflectDefsWith_declAgree`）、範囲の
変数を持たない型では消しても変わらない。 -/
theorem Surface.Program.reflectCall_declResult_eq {q : Surface.CheckFormation.Input} {fd : Surface.FunDecl}
    {r : LogicDef} (hret : r.ret = fd.ret.eraseRanges) (hsc : fd.ret.RangesScoped 0) :
    (Surface.CheckArguments.functionRangeTel q [] fd.tel).result = r.ret := by
  simp only [Surface.CheckArguments.functionRangeTel, Surface.FunDecl.tel, Tel.result_signatureTel, hret,
    Ty.eraseRanges_of_rangesScoped _ hsc]

end Benitoite.Release.Refinement
