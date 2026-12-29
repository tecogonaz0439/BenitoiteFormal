import Benitoite.Release.Refinement.MathReadingCheckerStepsOperators

/-! # 検査器について抽象した数学の読みの段: 二項演算の段（検査器の版）

検査器の組 `ReflectChecker` について抽象した数学の読みの段のうち、二項演算の段を置く。 -/

namespace Benitoite.Release.Refinement.Surface

section
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}

/-- 加算と減算（`E_Binary`）: 二つの子の言明から、式の言明を得る。写しの値は二つの被演算子の値の項の和（減算は右の符号を
反転した和）であり、その解釈は、演算子の表が選んだ組込みの署名の結果の型の意味を満たす（`ReflectOpMathAgree`）（検査器の版）。 -/
theorem Expr.MathMeaningAtInK.binary_addSub {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    (hO : K.MathOpSpec) {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {op : BinOp} {t : Ty} {l r : Expr} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hop : op = .add ∨ op = .sub) (hq : q.Sound) (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (hops : ReflectOpMathAgree q) (hes : Check.ExprSupport q (.binary op t l r)) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ihl : Expr.MathMeaningAtInK K Obs cons ι ts η Q B l q rows Δ C Γ Φ R .other E path ηΓ)
    (ihr : Expr.MathMeaningAtInK K Obs cons ι ts η Q B r q rows Δ C Γ Φ R .other E path ηΓ) :
    Expr.MathMeaningAtInK K Obs cons ι ts η Q B (.binary op t l r) q rows Δ C Γ Φ R p E path ηΓ := by
  have ht : t.Support (· ∈ q.formation.atoms) := hes.1
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeledK hK hS hr hD hη hΦ (Expr.reflectReadsPeeled_binary B op t l r)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hp ha hg hc ho hObs hcvr
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  have hcmp : reflectComparison? op = none := by rcases hop with rfl | rfl <;> rfl
  have ho' : (if !t.reflectInteger then none
      else (l.reflectCases? B E path (reflectChild gs 0)).bind fun ol =>
        (r.reflectCases? B E path (reflectChild gs 1)).bind fun or =>
        (reflectCombine [ol.cases, or.cases] fun
          | [(some a, sa), (some b, sb)] => if sa == .sort .integer && sb == .sort .integer then
              some (some (if op == .add then .add a b else .add a (.neg b)), .sort .integer) else none
          | _ => none).map fun cs => { cases := cs, obligations := ol.obligations ++ or.obligations }) = some o := by
    rcases hop with rfl | rfl <;> exact ho
  clear ho
  split at ho'
  · cases ho'
  rename_i hint
  have hint : t.reflectInteger = true := by simpa using hint
  obtain ⟨ol, hol, ho'⟩ := Option.bind_eq_some_iff.mp ho'
  obtain ⟨or, hor, ho'⟩ := Option.bind_eq_some_iff.mp ho'
  obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp ho'
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨rr, hh, hrr, hn, hl⟩
  · rw [hp] at hu
    subst hu
    rw [hS.unknown.1] at hc
    cases hc
  · rw [hp] at hn
    subst hn
    simp only [List.mem_singleton] at hrr
    subst hrr
    match gs, hl with
    | [gl, gr], _ =>
      have hs : hh.Support q.formation.atoms ∧ gl.Support q.formation.atoms ∧ gr.Support q.formation.atoms := by
        simp only [Check.Guide.Support, Check.GuidesSupport] at hg
        exact ⟨hg.1, hg.2.1, hg.2.2.1⟩
      obtain ⟨b, ts', sg, lt, ut, hopr, hsg, hlu, hcl, hcr, rt, hrt, hfin⟩ :=
        hO.binary hq ht hr hD ha hs.1 hc hη hΦ
      have hlus : lt.Support (· ∈ q.formation.atoms) ∧ ut.Support (· ∈ q.formation.atoms) := by
        have h1 := hs.1.operatorTypes (show Ty.SupportList (· ∈ q.formation.atoms) [t, t] from ⟨ht, ht, trivial⟩)
        rw [hlu] at h1
        exact ⟨h1.1, h1.2.1⟩
      have hml := ihl (Check.child path' 0) gl lt ε ol hlus.1 hs.2.1 hcl hol (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
      have hmr := ihr (Check.child path' 1) gr ut ε or hlus.2 hs.2.2 hcr hor (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
      have hslot : reflectOpResultSlot (.binary op) t = some (.fixed .integer) := by
        rcases hop with rfl | rfl <;> simp [reflectOpResultSlot, hint]
      have hmean := hops (.binary op) t _ b ts' sg hslot hopr hsg
      refine reflectCombine_meaning
        (Ms := [MathMeaning cons ι ηΓ (lt.subst ts []), MathMeaning cons ι ηΓ (ut.subst ts [])])
        (.cons hml (.cons hmr .nil)) ?_ ?_ hcs
      · intro xs v hx hb t' ht'
        rcases xs with _ | ⟨⟨oa, sa⟩, _ | ⟨⟨ob, sb⟩, _ | ⟨_, _⟩⟩⟩ <;> (try simp at hb)
        rcases oa with _ | a1 <;> rcases ob with _ | b1 <;> simp at hb
        obtain ⟨-, rfl⟩ := hb
        have h1 := hx (some a1, sa) (by simp) a1 rfl
        have h2 := hx (some b1, sb) (by simp) b1 rfl
        simp only [Option.some.injEq] at ht'
        subst ht'
        split <;> simp [Term.CallsAll, h1, h2]
      · intro xs v hx hb
        rcases xs with _ | ⟨⟨oa, sa⟩, _ | ⟨⟨ob, sb⟩, _ | ⟨_, _⟩⟩⟩ <;> (try simp at hb)
        rcases oa with _ | a1 <;> rcases ob with _ | b1 <;> simp at hb
        obtain ⟨-, rfl⟩ := hb
        obtain ⟨h1, h2⟩ : MathMeaning cons ι ηΓ (lt.subst ts []) (a1.interpret ι η) ∧
            MathMeaning cons ι ηΓ (ut.subst ts []) (b1.interpret ι η) := by
          cases hx with
          | cons h1 hx => cases hx with
            | cons h2 _ => exact ⟨by simpa using h1, by simpa using h2⟩
        refine ⟨?_, by simp⟩
        rcases hop with rfl | rfl
        · obtain ⟨hsa, hmm⟩ := hmean rt hrt
          have hv := hmm cons ι ηΓ ts (a1.interpret ι η) (b1.interpret ι η)
          refine hfin hsa _ _ _ h1 h2 ?_
          simpa [Term.interpret, ObservationEnvModel.withSelf] using hv
        · obtain ⟨hsa, hmm⟩ := hmean rt hrt
          have hv := hmm cons ι ηΓ ts (a1.interpret ι η) (b1.interpret ι η)
          refine hfin hsa _ _ _ h1 h2 ?_
          simpa [Term.interpret, ObservationEnvModel.withSelf] using hv
    | [], h => cases h
    | [_], h => cases h
    | _ :: _ :: _ :: _, h => cases h

/-- 商と余り（`E_Binary`）: 左の子の言明と、右の 0 でない整数の定数の式の意味から、式の言明を得る。写しは、左の
値の項と定数への組込みの `intDiv`・`intMod` の適用である。左の観測が整数であることは、署名の仮引数の型の sort が整数である
こと（`ReflectOpMathAgree`）と、被演算子の観測の sort（`Check.checkExprAt_binary_operands`）から得る（検査器の版）。 -/
theorem Expr.MathMeaningAtInK.binary_divMod {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec) (hC : K.ControlSpec)
    (hLf : K.MathLeafSpec) (hO : K.MathOpSpec) {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {op : BinOp} {t : Ty} {l r : Expr} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {η : ObservationEnvModel}
    (hop : op = .intDiv ∨ op = .mod) (hq : q.Sound) (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (hops : ReflectOpMathAgree q)
    (hes : Check.ExprSupport q (.binary op t l r))
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ihl : Expr.MathMeaningAtInK K Obs cons ι ts η Q B l q rows Δ C Γ Φ R .other E path ηΓ) :
    Expr.MathMeaningAtInK K Obs cons ι ts η Q B (.binary op t l r) q rows Δ C Γ Φ R p E path ηΓ := by
  have ht : t.Support (· ∈ q.formation.atoms) := hes.1
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeledK hK hS hr hD hη hΦ (Expr.reflectReadsPeeled_binary B op t l r)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hp ha hg hc ho hObs hcvr
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  have ho' : (if !t.reflectInteger then none
      else match r.reflectIntegerConstant? with
        | some k => if k == 0 then none else (l.reflectCases? B E path (reflectChild gs 0)).bind fun ol =>
            let b : LogicBuiltin := if op == .intDiv then .intDiv else .intMod
            (reflectCombine [ol.cases] fun
              | [(some a, sa)] => if sa == .sort .integer then
                  some (some (.app (.builtin b) b.signature [some a, some (.integer k)]), .sort .integer) else none
              | _ => none).map fun cs => { cases := cs, obligations := ol.obligations }
        | none => none) = some o := by
    rcases hop with rfl | rfl <;> exact ho
  clear ho
  split at ho'
  · cases ho'
  rename_i hint
  have hint : t.reflectInteger = true := by simpa using hint
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨rr, hh, hrr, hn, hl⟩
  · rw [hp] at hu
    subst hu
    rw [hS.unknown.1] at hc
    cases hc
  rw [hp] at hn
  subst hn
  simp only [List.mem_singleton] at hrr
  subst hrr
  match gs, hl with
  | [gl, gr], _ =>
    have hs : hh.Support q.formation.atoms ∧ gl.Support q.formation.atoms ∧ gr.Support q.formation.atoms := by
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      exact ⟨hg.1, hg.2.1, hg.2.2.1⟩
    obtain ⟨b, ts', sg, lt, ut, hopr, hsg, hlu, hcl, hcr, rt, hrt, hfin⟩ :=
      hO.binary hq ht hr hD ha hs.1 hc hη hΦ
    obtain ⟨b2, ts2, sg2, lt2, ut2, hopr2, hsg2, hlu2, hint2⟩ :=
      hO.operands hq ht hr hD hctx hs.1 hc hη hΦ
    rw [hopr] at hopr2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hopr2)
    rw [hsg] at hsg2
    obtain rfl := Option.some.inj hsg2
    rw [hlu] at hlu2
    simp only [List.cons.injEq, and_true] at hlu2
    obtain ⟨rfl, rfl⟩ := hlu2
    have hlus : lt.Support (· ∈ q.formation.atoms) ∧ ut.Support (· ∈ q.formation.atoms) := by
      have h1 := hs.1.operatorTypes (show Ty.SupportList (· ∈ q.formation.atoms) [t, t] from ⟨ht, ht, trivial⟩)
      rw [hlu] at h1
      exact ⟨h1.1, h1.2.1⟩
    have hslot : reflectOpResultSlot (.binary op) t = some (.fixed .integer) := by
      rcases hop with rfl | rfl <;> simp [reflectOpResultSlot, hint]
    have hmean := hops (.binary op) t _ b ts' sg hslot hopr hsg
    cases hk : r.reflectIntegerConstant? with
    | none => rw [hk] at ho'; cases ho'
    | some k =>
    rw [hk] at ho'
    dsimp only at ho'
    have hk0 : k ≠ 0 := by rintro rfl; simp at ho'
    rw [ite_eq_right_iff.mpr (fun h => absurd (by simpa using h) hk0)] at ho'
    obtain ⟨ol, hol, ho'⟩ := Option.bind_eq_some_iff.mp ho'
    obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp ho'
    have hmr := ReflectChecker.intConst_math hK hS hC hLf hO r hq hr hD hops hη hΦ hk hes.2.2 hlus.2 hs.2.2 hcr
    have hml := ihl (Check.child path' 0) gl lt ε ol hlus.1 hs.2.1 hcl hol (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
    refine reflectCombine_meaning (Ms := [MathMeaning cons ι ηΓ (lt.subst ts [])]) (.cons hml .nil) ?_ ?_ hcs
    · intro xs v hx hb t' ht'
      rcases xs with _ | ⟨⟨oa, sa⟩, _ | ⟨_, _⟩⟩ <;> (try simp at hb)
      rcases oa with _ | a1 <;> simp at hb
      obtain ⟨-, rfl⟩ := hb
      have h1 := hx (some a1, sa) (by simp) a1 rfl
      simp only [Option.some.injEq] at ht'
      subst ht'
      split <;> simp [Term.CallsAll, Term.SlotsCallsAll, h1]
    · intro xs v hx hb
      rcases xs with _ | ⟨⟨oa, sa⟩, _ | ⟨_, _⟩⟩ <;> (try simp at hb)
      rcases oa with _ | a1 <;> simp at hb
      obtain ⟨-, rfl⟩ := hb
      have h1 : MathMeaning cons ι ηΓ (lt.subst ts []) (a1.interpret ι η) := by
        cases hx with
        | cons h1 _ => simpa using h1
      refine ⟨?_, by simp⟩
      have hall : ∀ p ∈ sg.params, p.sort? = some .integer := by
        rcases hop with rfl | rfl
        · exact hmean.1
        · exact hmean.1
      obtain ⟨⟨n, hn⟩, -⟩ := hint2 hlus.1 hlus.2 _ _ h1 hmr hall
      refine hfin (by rcases hop with rfl | rfl <;> exact (hmean.2 rt hrt).1) _ _ _ h1 hmr ?_
      rw [hn]
      rcases hop with rfl | rfl
      · simp only [ite_true, Option.bind_some]
        rw [Term.interpret_intDiv hn rfl hk0]
        exact (hmean.2 rt hrt).2 cons ι ηΓ ts n k hk0
      · simp only [reduceCtorEq, ite_false, Option.bind_some]
        rw [Term.interpret_intMod hn rfl hk0]
        exact (hmean.2 rt hrt).2 cons ι ηΓ ts n k hk0

/-- 比較（`E_Binary`）: 二つの子の言明から、式の言明を得る。写しの値は、二つの被演算子の値の項に被演算子の型の sort で作った
比較の述語の真偽である。署名の結果の型の篩の述語は仮引数の型の sort で作り、篩を持つ署名の仮引数の型の sort は被演算子の型の
sort である（`ReflectOpMathAgree`）。被演算子の型は等号と順序を書けるスカラーの sort を持つので、写しの扱う比較である（検査器の版）。 -/
theorem Expr.MathMeaningAtInK.binary_cmp {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    (hO : K.MathOpSpec) {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {op : BinOp} {t : Ty} {l r : Expr} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {η : ObservationEnvModel}
    (hcmp : (reflectComparison? op).isSome = true) (hq : q.Sound) (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (hops : ReflectOpMathAgree q)
    (hes : Check.ExprSupport q (.binary op t l r)) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ihl : Expr.MathMeaningAtInK K Obs cons ι ts η Q B l q rows Δ C Γ Φ R .other E path ηΓ)
    (ihr : Expr.MathMeaningAtInK K Obs cons ι ts η Q B r q rows Δ C Γ Φ R .other E path ηΓ) :
    Expr.MathMeaningAtInK K Obs cons ι ts η Q B (.binary op t l r) q rows Δ C Γ Φ R p E path ηΓ := by
  have ht : t.Support (· ∈ q.formation.atoms) := hes.1
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeledK hK hS hr hD hη hΦ (Expr.reflectReadsPeeled_binary B op t l r)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hp ha hg hc ho hObs hcvr
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  have ho' : ((l.reflectCases? B E path (reflectChild gs 0)).bind fun ol =>
      (r.reflectCases? B E path (reflectChild gs 1)).bind fun or =>
      (reflectCombinePred [ol.cases, or.cases] fun
        | [(some a, sa), (some b, sb)] =>
          if sa == t.erase && sb == t.erase then reflectCompare op t.erase a b else none
        | _ => none).map fun cs => { cases := cs, obligations := ol.obligations ++ or.obligations }) = some o := by
    cases op <;> simp [reflectComparison?] at hcmp <;> exact ho
  clear ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨rr, hh, hrr, hn, hl⟩
  · rw [hp] at hu
    subst hu
    rw [hS.unknown.1] at hc
    cases hc
  rw [hp] at hn
  subst hn
  simp only [List.mem_singleton] at hrr
  subst hrr
  match gs, hl with
  | [gl, gr], _ =>
    have hs : hh.Support q.formation.atoms ∧ gl.Support q.formation.atoms ∧ gr.Support q.formation.atoms := by
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      exact ⟨hg.1, hg.2.1, hg.2.2.1⟩
    obtain ⟨b, ts', sg, lt, ut, hopr, hsg, hlu, hcl, hcr, rt, hrt, hfin⟩ :=
      hO.binary hq ht hr hD ha hs.1 hc hη hΦ
    obtain ⟨ol, hol, ho'⟩ := Option.bind_eq_some_iff.mp ho'
    obtain ⟨or, hor, ho'⟩ := Option.bind_eq_some_iff.mp ho'
    obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp ho'
    have hlus : lt.Support (· ∈ q.formation.atoms) ∧ ut.Support (· ∈ q.formation.atoms) := by
      have h1 := hs.1.operatorTypes (show Ty.SupportList (· ∈ q.formation.atoms) [t, t] from ⟨ht, ht, trivial⟩)
      rw [hlu] at h1
      exact ⟨h1.1, h1.2.1⟩
    have hml := ihl (Check.child path' 0) gl lt ε ol hlus.1 hs.2.1 hcl hol (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
    have hmr := ihr (Check.child path' 1) gr ut ε or hlus.2 hs.2.2 hcr hor (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
    refine reflectCombinePred_meaning
      (Ms := [MathMeaning cons ι ηΓ (lt.subst ts []), MathMeaning cons ι ηΓ (ut.subst ts [])])
      (.cons hml (.cons hmr .nil)) ?_ ?_ hcs
    · intro xs P hx hb
      rcases xs with _ | ⟨⟨oa, sa⟩, _ | ⟨⟨ob, sb⟩, _ | ⟨_, _⟩⟩⟩ <;> (try simp at hb)
      rcases oa with _ | a1 <;> rcases ob with _ | b1 <;> simp at hb
      have h1 := hx (some a1, sa) (by simp) a1 rfl
      have h2 := hx (some b1, sb) (by simp) b1 rfl
      exact reflectCompare_callsAll h1 h2 hb.2
    · intro xs P hx hb
      rcases xs with _ | ⟨⟨oa, sa⟩, _ | ⟨⟨ob, sb⟩, _ | ⟨_, _⟩⟩⟩ <;> (try simp at hb)
      rcases oa with _ | a1 <;> rcases ob with _ | b1 <;> simp at hb
      have hP := hb.2
      obtain ⟨h1, h2⟩ : MathMeaning cons ι ηΓ (lt.subst ts []) (a1.interpret ι η) ∧
          MathMeaning cons ι ηΓ (ut.subst ts []) (b1.interpret ι η) := by
        cases hx with
        | cons h1 hx => cases hx with
          | cons h2 _ => exact ⟨by simpa using h1, by simpa using h2⟩
      obtain ⟨s, hse, hsc⟩ := reflectCompare_sort hP
      have hts : t.sort? = some s := Ty.sort?_of_erase hse
      have hslot : reflectOpResultSlot (.binary op) t = some (.fixed .boolean) := by
        have hsc' : t.reflectScalar = true := by simp [Ty.reflectScalar, Ty.reflectSlot_of_sort hts, hsc]
        cases op <;> simp [reflectComparison?] at hcmp <;> simp [reflectOpResultSlot, hsc']
      have hmean := hops (.binary op) t _ b ts' sg hslot hopr hsg
      have hsome := reflectCompare_isSome op t.erase a1 b1 (.var 1) (.var 0)
      rw [hP, hse] at hsome
      obtain ⟨P', hP'⟩ := Option.isSome_iff_exists.mp hsome.symm
      obtain ⟨hsa, hmm⟩ := ReflectOpRetMeaning.cmp hmean hcmp rt hrt
      have hv := hmm s P' cons ι ηΓ ts (a1.interpret ι η) (b1.interpret ι η) hse hP'
      rw [hse] at hP
      have hi := reflectCompare_interpret (ι := ι) (η := η)
        (η' := (ηΓ.withSelf (a1.interpret ι η)).withSelf (b1.interpret ι η)) hP hP'
        (by simp [Term.interpret, ObservationEnvModel.withSelf]) (by simp [Term.interpret, ObservationEnvModel.withSelf])
      rw [← hi] at hv
      exact hfin hsa _ _ _ h1 h2 hv

end


/-! ### 構成子の呼出しの数学の読みの事実

構成子の呼出し（`E_ConCall`）の数学の読みの事実と、式の列の検査の空の列の分解を、検査器の組についての命題として置く。
開いた経路の検査器では、束縛した変数の列を欄の型の列に照らす検査（`valsTys`）の開いた経路の版から得る。 -/

/-- 依存列に束縛した変数の列を型の列に照らす検査（`valsTys`。構成子の呼出し・リストの式）が通れば、各変数の観測は、照らす
型の数学の意味を満たす（`CheckOpenArguments.arg_var_math_open` と部分型の証明書の転送を列に重ねる）（開いた経路の実引数の検査の版）。 -/
theorem CheckOpenArguments.valsTys_vars_math_open {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : CheckFormation.Input} {D : Declarations} {builtinSource : Check.BuiltinSource} {sat : CheckArguments.SatDec}
    {C : TypeCtx} {Γ0 : Ctx} {k : Nat} {Γ : Ctx} {Φ : List Pred} {limit : Nat} {η : ObservationEnvModel}
    (hr : q.reading = .math) (hD : DataTransport cons ι D.core) (hctx : CheckFormation.CtxSupport q.atoms Γ)
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts η Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι η = true) :
    (js : List Nat) → (as : List Ty) → (gs : List CheckArguments.ElemGuide) → (path : List Nat) →
    (∀ j ∈ js, j < k) → (∀ a ∈ as, a.Support (· ∈ q.atoms)) → CheckArguments.ElemGuidesSupport q.atoms gs →
    CheckOpenArguments.valsTys q D builtinSource sat C Γ0 k Γ Φ limit path (js.map Val.var) as gs = true →
    MathMeanings cons ι η (as.map (·.subst ts [])) (js.map η)
  | [], [], [], _, _, _, _, _ => .nil
  | j :: js, a :: as, .mk b g c :: gs, path, hjs, has, hgs, h => by
    simp only [List.map_cons, CheckOpenArguments.valsTys, Bool.and_eq_true] at h
    obtain ⟨-, harg, hle, hrest⟩ := h
    obtain ⟨⟨hb, hg, hc⟩, hgs⟩ := hgs
    have hm := CheckOpenArguments.arg_var_math_open (cons := cons) (ts := ts) hr (hjs j (by simp)) hctx hη hΦ g _ b hb hg harg
    rw [hr] at hle
    have hm' := LeCertificate.checkAs_math_transfer_subst hD hb (has a (by simp)) hc hle hη hΦ _ hm
    exact .cons hm' (CheckOpenArguments.valsTys_vars_math_open hr hD hctx hη hΦ js as gs _
      (fun j' hj' => hjs j' (by simp [hj'])) (fun a' ha' => has a' (by simp [ha'])) hgs hrest)
  | [], [], _ :: _, _, _, _, _, h => by simp [CheckOpenArguments.valsTys] at h
  | [], _ :: _, _, _, _, _, _, h => by simp [CheckOpenArguments.valsTys] at h
  | _ :: _, [], _, _, _, _, _, h => by simp [CheckOpenArguments.valsTys] at h
  | _ :: _, _ :: _, [], _, _, _, _, h => by simp [CheckOpenArguments.valsTys] at h

/-- 構成子の値の検査の読み: 引数の型の列 `tys` を依存列に束縛した文脈で、束縛した変数の列（`boundVars`）が欄の型に型引数を
代入した型の列を満たせば（`valsTys`）、型の列の意味を満たす観測の列を欄に並べた構成子の値は、検査の型の意味を満たす。
構成子の呼出しと、右辺が構成子のパイプの検査に共通の部分である（開いた経路の検査器の版）。 -/
theorem CheckOpen.conValsTys_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {path : List Nat} {c : ConName} {us : List Ty}
    {a : Ty} {hh : Check.Hints} {cd : ConDecl} {tys : List Ty}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : cons = q.D.core.cons)
    (hsound : CheckFormation.Input.Sound q.formation q.D.core) (hcd : q.D.cons c = some cd)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) (hhs : hh.Support q.formation.atoms)
    (htys : Ty.SupportList (· ∈ q.formation.atoms) tys)
    (hus : Ty.SupportList (· ∈ q.formation.atoms) us) (ha : a.Support (· ∈ q.formation.atoms))
    (heqa : CheckCompare.rawTyEq q.formation.atoms (.data cd.data us) a = true) (hn : us.length = cd.ntys)
    (hwf : cd.args.all (CheckFormation.wfTy q.formation 0 cd.ntys 0) = true)
    (hvt : CheckOpen.valsTys q C Γ tys.length (bindParams Γ tys) (liftMany tys.length Φ) path (boundVars tys.length)
      (cd.args.map (CheckFormation.substTy q.formation (shiftTs tys.length us) [])) hh 0 = true)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    ∀ (ι' : SymbolModel) (η' : ObservationEnvModel) (xs : List (Option Term)),
      MathMeanings cons ι ηΓ (tys.map (·.subst ts [])) (interpretSlots ι' η' xs) →
      MathMeaning cons ι ηΓ (a.subst ts []) ((Term.dataValue c xs).interpret ι' η') := by
  intro ι' η' xs hms
  have hdat : a = .data cd.data us :=
    ((CheckCompare.rawTyEq_spec (by simpa [Ty.Support] using hus) ha).mp heqa).symm
  have hfsup := hsound.fields c cd hcd
  have hw : ∀ f ∈ cd.args, f.WF 0 cd.ntys 0 := by
    intro f hf
    have h1 := List.all_eq_true.mp hwf f hf
    exact CheckFormation.wfTy_sound (Ty.SupportList.iff.mp hfsup f hf) h1
  have htys' : ∀ b ∈ tys, b.Support (· ∈ q.formation.atoms) := Ty.SupportList.iff.mp htys
  have hl : (interpretSlots ι' η' xs).length = tys.length := by simpa using hms.length_eq
  have hη' := ObservationEnvModel.MathCtxSubst.bindParams hη hms
  have hΦ' := liftMany_interpret_bindArgs hΦ (interpretSlots ι' η' xs)
  rw [hl] at hΦ'
  have hctx' := CheckFormation.CtxSupport.bindParams hctx htys'
  have hsh : Ty.SupportList (· ∈ q.formation.atoms) (shiftTs tys.length us) := Check.types_support_shift hus _
  have hfs : ∀ f ∈ cd.args.map (CheckFormation.substTy q.formation (shiftTs tys.length us) []),
      f.Support (· ∈ q.formation.atoms) := by
    intro f hf
    obtain ⟨f0, hf0, rfl⟩ := List.mem_map.mp hf
    exact CheckFormation.substTy_support (Ty.SupportList.iff.mp hfsup f0 hf0) hsh (by simp)
  have hga : CheckArguments.ElemGuidesSupport q.formation.atoms (hh.args 0) := by
    unfold Check.Hints.args
    cases h0 : hh.arguments[0]? with
    | none => simp [CheckArguments.ElemGuidesSupport]
    | some gs0 => exact hhs.arguments gs0 (List.mem_of_getElem? h0)
  unfold CheckOpen.valsTys boundVars at hvt
  have hm := CheckOpenArguments.valsTys_vars_math_open (cons := cons) (ts := ts) hr hD hctx' hη' hΦ'
    ((List.range tys.length).reverse) _ _ _ (fun j hj => by simpa using hj) hfs hga (by simpa using hvt)
  have hbv : (List.range tys.length).reverse.map (ηΓ.bindArgs (interpretSlots ι' η' xs)) =
      interpretSlots ι' η' xs := by
    rw [← hl]
    exact boundVars_bindArgs _ _
  rw [hbv, List.map_map] at hm
  have hm2 : MathMeanings cons ι ηΓ (cd.args.map (·.subst (us.map (·.subst ts [])) []))
      (interpretSlots ι' η' xs) := by
    refine MathMeanings.map_imp cd.args hm (fun f hf o hmo => ?_)
    have hfS := Ty.SupportList.iff.mp hfsup f hf
    simp only [Function.comp] at hmo
    rw [CheckFormation.substTy_eq hfS hsh (by simp), subst_shiftTs_eq_shiftV (hw f hf),
      Ty.subst_shiftV_closed hη.1, ← hl] at hmo
    have hmo' := hmo.unshiftV (ObservationEnvModel.bindArgs_shift ηΓ _) rfl
    rwa [Ty.subst_subst_typeArgs_of_support (hw f hf) (by omega) hfS ts] at hmo'
  rw [hdat, Ty.subst_data_map]
  exact MathMeaning.dataValue_interpret ι' η' (by rw [hcons]; exact hcd) rfl (by simp; omega) hw hm2

end Benitoite.Release.Refinement.Surface
