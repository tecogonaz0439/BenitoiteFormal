import Benitoite.Release.Refinement.MathReadingCheckerStepsPatterns

/-! # 検査器について抽象した数学の読みの段: 依存列の具体化と演算の検査の事実（開いた経路）

検査器の組 `ReflectChecker` について抽象した数学の読みの段のうち、依存列の具体化と演算の検査の事実を置く。 -/

namespace Benitoite.Release.Refinement.Surface

/-- 二つの値で依存列を具体化する検査が通れば、依存列は仮引数を二つ持ち、値を順に当てた続きは結果の型で終わり、その型は照らす
型と構造等号で等しい（開いた経路の依存列の具体化の検査の版）。 -/
theorem CheckOpenArguments.valsTel_two_open {q : CheckFormation.Input} {D : Declarations} {builtinSource : Check.BuiltinSource} {sat : CheckArguments.SatDec}
    {C : TypeCtx} {Γ0 : Ctx} {k : Nat} {Γ : Ctx} {Φ : List Pred} {limit : Nat} {path : List Nat} {v w : Val}
    {T : Tel} {r : Ty} {e : Eff} {gs : List CheckArguments.ElemGuide}
    (h : CheckOpenArguments.valsTel q D builtinSource sat C Γ0 k Γ Φ limit path [v, w] T r e gs = true) :
    ∃ n a rest n' a'' rest' a' e', T = .param n a rest ∧ CheckFormation.bindValueTel q v rest = .param n' a'' rest' ∧
      CheckFormation.bindValueTel q w rest' = .done a' e' ∧ CheckCompare.rawTyEq q.atoms a' r = true := by
  match T, gs, h with
  | .param n a rest, .mk b g c :: gs, h =>
    simp only [CheckOpenArguments.valsTel, Bool.and_eq_true] at h
    obtain ⟨-, -, -, h⟩ := h
    match hb : CheckFormation.bindValueTel q v rest, gs, h with
    | .param n' a'' rest', .mk b' g' c' :: gs', h =>
      simp only [CheckOpenArguments.valsTel, Bool.and_eq_true] at h
      obtain ⟨-, -, -, h⟩ := h
      match hb' : CheckFormation.bindValueTel q w rest', gs', h with
      | .done a' e', [], h =>
        simp only [CheckOpenArguments.valsTel, Bool.and_eq_true] at h
        exact ⟨n, a, rest, n', a'', rest', a', e', rfl, hb, hb', h.1⟩
      | .done _ _, _ :: _, h => simp [CheckOpenArguments.valsTel] at h
      | .param .., _, h => simp [CheckOpenArguments.valsTel] at h
    | .param .., [], h => simp [CheckOpenArguments.valsTel] at h
    | .done .., _, h => simp [CheckOpenArguments.valsTel] at h
  | .done .., _, h => simp [CheckOpenArguments.valsTel] at h
  | .param .., [], h => simp [CheckOpenArguments.valsTel] at h

/-- 符号の反転の規則（`E_Neg`）の数学の読みの検査の成功: 子は被演算子の型 `lt`（案内の演算子の型）で検査され、被演算子の観測 `o` が `lt` の
意味を満たせば、写しの値（`o` の整数の符号を反転した観測）は検査の型の意味を満たす（開いた経路の検査器の版。頭の探索の依存列は、範囲の実引数が無いので閉じた経路の依存列と同じ具体化になる）。 -/
theorem CheckOpen.checkExprAt_neg_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {t : Ty} {x : Expr} {a : Ty} {ε : Eff} {hh : Check.Hints} {gx : Check.Guide}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hops : ReflectOpMathAgree q)
    (hint : t.reflectInteger = true) (ha : a.Support (· ∈ q.formation.atoms)) (hhs : hh.Support q.formation.atoms)
    (hq : q.Sound) (ht : t.Support (· ∈ q.formation.atoms))
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.neg t x) a ε (.node .E_Neg hh [gx]) = true)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    ∃ lt, hh.operatorTypes [t] = [lt] ∧ CheckOpen.checkExprAt q rows Δ C Γ Φ R .other (Check.child path 0) x lt ε gx = true ∧
      ∀ o, MathMeaning cons ι ηΓ (lt.subst ts []) o →
        MathMeaning cons ι ηΓ (a.subst ts []) (some (.integer (-Observation.integerD o))) := by
  obtain ⟨b, ts', sg, ds, lt, hop, hhd, hlt, hx, hv, hsub⟩ := CheckOpen.checkExprAt_neg (p := p) hc
  refine ⟨lt, hlt, hx, fun o hm => ?_⟩
  unfold CheckOpen.head at hhd
  obtain ⟨psig, hpsig, rfl⟩ := CheckOpenArguments.head_primName_nil_tel_closed hhd
    (fun s hs => (hq.tables.prims _ s hs).2.2.2) (hq.operators _ _ _ _ hop ht) (fun _ h => by simp at h)
  unfold CheckOpen.valsTel at hv
  obtain ⟨n, a0, rest, a', e', hT, hbind, heq⟩ := CheckOpenArguments.valsTel_one_open hv
  have hret : opRetTy1 q.formation psig ts' = some a' := by
    simp only [opRetTy1, hT, hbind]
  have hslot : reflectOpResultSlot .neg t = some (.fixed .integer) := by simp [reflectOpResultSlot, hint]
  have hmean := hops .neg t _ b ts' psig hslot hop hpsig
  obtain ⟨hsa, hmm⟩ := hmean a' hret
  have hty : a' = hh.ty 0 := (CheckCompare.rawTyEq_spec hsa (hhs.ty 0)).mp heq
  subst hty
  have hη' : ObservationEnvModel.MathCtxSubst cons ι ts (ηΓ.withSelf o) (bindParams Γ [lt]) :=
    hη.extend hm
  have hΦ' : ∀ x ∈ liftMany 1 Φ, x.interpret ι (ηΓ.withSelf o) = true := by
    intro x hx'
    have hx2 : x ∈ Φ.map Pred.lift := hx'
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx2
    rw [Pred.interpret_lift_withSelf]
    exact hΦ y hy
  have hval := hmm cons ι ηΓ ts o
  have hv' : (Term.neg (.var 0)).interpret ι (ηΓ.withSelf o) = some (.integer (-Observation.integerD o)) := by
    simp [Term.interpret, ObservationEnvModel.withSelf]
  rw [hv'] at hval
  simp only [Check.subtype, hr] at hsub
  have ha' : (a.shiftV 1 0).Support (· ∈ q.formation.atoms) := (Ty.support_shiftV_iff _ _ _ _).mpr ha
  have hm' := LeCertificate.checkAs_math_transfer_subst hD (hhs.ty 0) ha' (hhs.le 0) hsub hη' hΦ' _ hval
  exact MathMeaning.unshift_withSelf_subst hη.1 hm'

/-- 二項演算の規則（`E_Binary`）の数学の読みの検査の成功: 子は被演算子の型 `lt`・`ut` で検査され、被演算子の観測
`ol`・`or` がその意味を満たせば、検査の型の意味は、二つの観測を置いた環境で結果の型の意味を満たす値から得られる（開いた経路の検査器の版。頭の探索の依存列は、範囲の実引数が無いので閉じた経路の依存列と同じ具体化になる）。 -/
theorem CheckOpen.checkExprAt_binary_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {op : BinOp} {t : Ty} {l r : Expr} {a : Ty} {ε : Eff} {hh : Check.Hints}
    {gl gr : Check.Guide}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (ha : a.Support (· ∈ q.formation.atoms)) (hhs : hh.Support q.formation.atoms)
    (hq : q.Sound) (ht : t.Support (· ∈ q.formation.atoms))
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.binary op t l r) a ε (.node .E_Binary hh [gl, gr]) = true)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    ∃ b ts' sg lt ut, q.opPrim (.binary op) t = some (b, ts') ∧ q.B.sig b = some sg ∧ hh.operatorTypes [t, t] = [lt, ut] ∧
      CheckOpen.checkExprAt q rows Δ C Γ Φ R .other (Check.child path 0) l lt ε gl = true ∧
      CheckOpen.checkExprAt q rows Δ C Γ Φ R .other (Check.child path 1) r ut ε gr = true ∧
      ∃ rt, opRetTy2 q.formation sg ts' = some rt ∧
        ((rt.Support (· ∈ q.formation.atoms)) →
        ∀ ol or v, MathMeaning cons ι ηΓ (lt.subst ts []) ol → MathMeaning cons ι ηΓ (ut.subst ts []) or →
          MathMeaning cons ι ((ηΓ.withSelf ol).withSelf or) (rt.subst ts []) v →
          MathMeaning cons ι ηΓ (a.subst ts []) v) := by
  obtain ⟨b, ts', sg, ds, lt, ut, hop, hhd, hlu, hl, hr', hv, hsub⟩ := CheckOpen.checkExprAt_binary (p := p) hc
  unfold CheckOpen.head at hhd
  obtain ⟨psig, hpsig, rfl⟩ := CheckOpenArguments.head_primName_nil_tel_closed hhd
    (fun s hs => (hq.tables.prims _ s hs).2.2.2) (hq.operators _ _ _ _ hop ht) (fun _ h => by simp at h)
  unfold CheckOpen.valsTel at hv
  obtain ⟨n, a0, rest, n', a1, rest', a', e', hT, hb1, hb2, heq⟩ := CheckOpenArguments.valsTel_two_open hv
  have hret : opRetTy2 q.formation psig ts' = some a' := by
    simp only [opRetTy2, hT, hb1, hb2]
  refine ⟨b, ts', psig, lt, ut, hop, hpsig, hlu, hl, hr', a', hret, fun hsa ol or v hml hmu hval => ?_⟩
  have hty : a' = hh.ty 0 := (CheckCompare.rawTyEq_spec hsa (hhs.ty 0)).mp heq
  subst hty
  have hmu' : MathMeaning cons ι (ηΓ.withSelf ol) ((ut.shiftV 1 0).subst ts []) or := by
    rw [Ty.subst_shiftV_one_closed hη.1]
    exact hmu.shift_withSelf ol
  have hη' : ObservationEnvModel.MathCtxSubst cons ι ts ((ηΓ.withSelf ol).withSelf or) (bindParams Γ [lt, ut]) := by
    rw [bindParams_two]
    exact (hη.extend hml).extend hmu'
  have hΦ' : ∀ x ∈ liftMany 2 Φ, x.interpret ι ((ηΓ.withSelf ol).withSelf or) = true := by
    intro x hx'
    have hx2 : x ∈ (Φ.map Pred.lift).map Pred.lift := hx'
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx2
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    rw [Pred.interpret_lift_withSelf, Pred.interpret_lift_withSelf]
    exact hΦ z hz
  simp only [Check.subtype, hr] at hsub
  have ha' : (a.shiftV 2 0).Support (· ∈ q.formation.atoms) := (Ty.support_shiftV_iff _ _ _ _).mpr ha
  have hm' := LeCertificate.checkAs_math_transfer_subst hD (hhs.ty 0) ha' (hhs.le 0) hsub hη' hΦ' _ hval
  rw [← Ty.shiftV_add a 1 1] at hm'
  exact MathMeaning.unshift_withSelf_subst hη.1 (MathMeaning.unshift_withSelf_subst
    (fun t ht => hη.1 t ht) hm')

/-- 束ねた値の変数（番号が `k` より小さい）の実引数の検査が数学の読みで通れば、変数の観測は案内の型の意味を満たす。案内は
変数（文脈の型と構造等号）か篩の証明（中の案内の型の意味と篩の証明）で、辞書の案内は、辞書の値が `k` だけずれた変数か変数で
ない値なので当たらない（開いた経路の実引数の検査の版）。 -/
theorem CheckOpenArguments.arg_var_math_open {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : CheckFormation.Input} {D : Declarations} {builtinSource : Check.BuiltinSource} {sat : CheckArguments.SatDec}
    {C : TypeCtx} {Γ0 : Ctx} {k : Nat} {Γ : Ctx} {Φ : List Pred} {limit : Nat} {j : Nat} {η : ObservationEnvModel}
    (hr : q.reading = .math) (hj : j < k) (hctx : CheckFormation.CtxSupport q.atoms Γ)
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts η Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι η = true) :
    (g : CheckArguments.ArgGuide) → (path : List Nat) → (b : Ty) → b.Support (· ∈ q.atoms) → g.Support q.atoms →
    CheckOpenArguments.arg q D builtinSource sat C Γ0 k Γ Φ limit path (.var j) b g = true →
    MathMeaning cons ι η (b.subst ts []) (η j)
  | .var, path, b, hb, _, h => by
    simp only [CheckOpenArguments.arg] at h
    split at h
    · rename_i b' hb'
      simp only [Bool.and_eq_true] at h
      have heq := (CheckCompare.rawTyEq_spec (hctx j b' hb') hb).mp h.1
      subst heq
      exact hη.2 j b' hb'
    · cases h
  | .dictionary d b0 g0, path, b, _, _, h => by
    simp only [CheckOpenArguments.arg, Bool.and_eq_true] at h
    have h1 := h.1
    cases d <;> simp [DictEv.toVal, Val.rename, CheckArguments.valueEq] at h1 <;> omega
  | .refine base pred s proof g, path, b, hb, hg, h => by
    simp only [CheckOpenArguments.arg, Val.toTerm?, Bool.and_eq_true] at h
    obtain ⟨heq, hin, -, -, -, hpf, -⟩ := h
    have hbase : (Ty.refined base pred).Support (· ∈ q.atoms) := hg.1
    have heq := (CheckCompare.rawTyEq_spec hbase hb).mp heq
    subst heq
    have ih := CheckOpenArguments.arg_var_math_open hr hj hctx hη hΦ g (path ++ [0]) base hg.1 hg.2 hin
    rw [hr] at hpf
    have hgoal := LogicCertificate.checkAt_math_holds_subst hpf hη hΦ
    rw [Pred.interpret_open] at hgoal
    have hv : (Term.var j).interpret ι η = η j := by simp [Term.interpret]
    rw [← hv] at ih ⊢
    exact MathMeaning.subst_refined_iff.mpr ⟨ih, (Pred.interpret_conjuncts _ _).mp hgoal⟩
  | .const, _, _, _, _, h => by simp [CheckOpenArguments.arg] at h
  | .con, _, _, _, _, h => by simp [CheckOpenArguments.arg] at h
  | .list _, _, _, _, _, h => by simp [CheckOpenArguments.arg] at h
  | .conFields _ _, _, _, _, _, h => by simp [CheckOpenArguments.arg] at h

/-- 二つの値で依存列を具体化する検査の、値ごとの実引数の検査と、案内の型から仮引数の型への証明書（開いた経路の依存列の具体化の検査の版）。 -/
theorem CheckOpenArguments.valsTel_two_args_open {q : CheckFormation.Input} {D : Declarations} {builtinSource : Check.BuiltinSource} {sat : CheckArguments.SatDec}
    {C : TypeCtx} {Γ0 : Ctx} {k : Nat} {Γ : Ctx} {Φ : List Pred} {limit : Nat} {path : List Nat} {v w : Val}
    {T : Tel} {r : Ty} {e : Eff} {gs : List CheckArguments.ElemGuide}
    (h : CheckOpenArguments.valsTel q D builtinSource sat C Γ0 k Γ Φ limit path [v, w] T r e gs = true) :
    ∃ n a rest n' a'' rest' b g c b' g' c', T = .param n a rest ∧ gs = [.mk b g c, .mk b' g' c'] ∧
      CheckOpenArguments.arg q D builtinSource sat C Γ0 k Γ Φ limit (path ++ [1]) v b g = true ∧
      CheckSubtyping.LeCertificate.checkAs (r := q.reading) q.atoms D.core Γ Φ limit b a c = true ∧
      CheckFormation.bindValueTel q v rest = .param n' a'' rest' ∧
      CheckOpenArguments.arg q D builtinSource sat C Γ0 k Γ Φ limit (path ++ [2] ++ [1]) w b' g' = true ∧
      CheckSubtyping.LeCertificate.checkAs (r := q.reading) q.atoms D.core Γ Φ limit b' a'' c' = true := by
  match T, gs, h with
  | .param n a rest, .mk b g c :: gs, h =>
    simp only [CheckOpenArguments.valsTel, Bool.and_eq_true] at h
    obtain ⟨-, ha1, hc1, h⟩ := h
    match hb : CheckFormation.bindValueTel q v rest, gs, h with
    | .param n' a'' rest', .mk b' g' c' :: gs', h =>
      simp only [CheckOpenArguments.valsTel, Bool.and_eq_true] at h
      obtain ⟨-, ha2, hc2, h⟩ := h
      match hb' : CheckFormation.bindValueTel q w rest', gs', h with
      | .done a' e', [], h =>
        exact ⟨n, a, rest, n', a'', rest', b, g, c, b', g', c', rfl, rfl, ha1, hc1, hb, ha2, hc2⟩
      | .done _ _, _ :: _, h => simp [CheckOpenArguments.valsTel] at h
      | .param .., _, h => simp [CheckOpenArguments.valsTel] at h
    | .param .., [], h => simp [CheckOpenArguments.valsTel] at h
    | .done .., _, h => simp [CheckOpenArguments.valsTel] at h
  | .done .., _, h => simp [CheckOpenArguments.valsTel] at h
  | .param .., [], h => simp [CheckOpenArguments.valsTel] at h

/-- 二項演算の規則（`E_Binary`）の数学の読みの検査の成功: 被演算子の観測が被演算子の型の意味を満たせば、署名の仮引数の型が
全て整数の sort なら、二つの観測は整数である（依存列の具体化の検査が、仮引数に当てた変数を案内の型で検査し、仮引数の型への証明書を
照らす）（開いた経路の検査器の版）。 -/
theorem CheckOpen.checkExprAt_binary_operands {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {op : BinOp} {t : Ty} {l r : Expr} {a : Ty} {ε : Eff} {hh : Check.Hints}
    {gl gr : Check.Guide}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) (hhs : hh.Support q.formation.atoms)
    (hq : q.Sound) (ht : t.Support (· ∈ q.formation.atoms))
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.binary op t l r) a ε (.node .E_Binary hh [gl, gr]) = true)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    ∃ b ts' sg lt ut, q.opPrim (.binary op) t = some (b, ts') ∧ q.B.sig b = some sg ∧
      hh.operatorTypes [t, t] = [lt, ut] ∧
      (lt.Support (· ∈ q.formation.atoms) → ut.Support (· ∈ q.formation.atoms) →
        ∀ ol or, MathMeaning cons ι ηΓ (lt.subst ts []) ol → MathMeaning cons ι ηΓ (ut.subst ts []) or →
          (∀ p ∈ sg.params, p.sort? = some .integer) → (∃ n, ol = some (.integer n)) ∧ ∃ n, or = some (.integer n)) := by
  obtain ⟨b, ts', sg, ds, lt, ut, hop, hhd, hlu, -, -, hv, -⟩ := CheckOpen.checkExprAt_binary (p := p) hc
  unfold CheckOpen.head at hhd
  obtain ⟨psig, hpsig, rfl⟩ := CheckOpenArguments.head_primName_nil_tel_closed hhd
    (fun s hs => (hq.tables.prims _ s hs).2.2.2) (hq.operators _ _ _ _ hop ht) (fun _ h => by simp at h)
  unfold CheckOpen.valsTel at hv
  obtain ⟨n, a0, rest, n', a1, rest', bb, g, c, bb', g', c', hT, hgs, harg1, hcs1, hb1, harg2, hcs2⟩ :=
    CheckOpenArguments.valsTel_two_args_open hv
  refine ⟨b, ts', psig, lt, ut, hop, hpsig, hlu, fun hls hus ol or hml hmu => ?_⟩
  have hmu' : MathMeaning cons ι (ηΓ.withSelf ol) ((ut.shiftV 1 0).subst ts []) or := by
    rw [Ty.subst_shiftV_one_closed hη.1]
    exact hmu.shift_withSelf ol
  have hη' : ObservationEnvModel.MathCtxSubst cons ι ts ((ηΓ.withSelf ol).withSelf or) (bindParams Γ [lt, ut]) := by
    rw [bindParams_two]
    exact (hη.extend hml).extend hmu'
  have hΦ' : ∀ x ∈ liftMany 2 Φ, x.interpret ι ((ηΓ.withSelf ol).withSelf or) = true := by
    intro x hx'
    have hx2 : x ∈ (Φ.map Pred.lift).map Pred.lift := hx'
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx2
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    rw [Pred.interpret_lift_withSelf, Pred.interpret_lift_withSelf]
    exact hΦ z hz
  have hctx' : CheckFormation.CtxSupport q.formation.atoms (bindParams Γ [lt, ut]) := by
    rw [bindParams_two]
    exact (hctx.extend hls).extend ((Ty.support_shiftV_iff _ _ _ _).mpr hus)
  have hga : CheckArguments.ElemGuidesSupport q.formation.atoms (hh.args 0) := by
    unfold Check.Hints.args
    cases h0 : hh.arguments[0]? with
    | none => simp [CheckArguments.ElemGuidesSupport]
    | some gs0 => exact hhs.arguments gs0 (List.mem_of_getElem? h0)
  rw [hgs] at hga
  simp only [CheckArguments.ElemGuidesSupport, CheckArguments.ElemGuide.Support] at hga
  obtain ⟨⟨hbb, hg, hc1⟩, ⟨hbb', hg', hc2⟩, -⟩ := hga
  simp only [hr] at hcs1 hcs2
  have hm1 := CheckOpenArguments.arg_var_math_open (cons := cons) (ts := ts) hr (by decide : 1 < 2) hctx' hη' hΦ' g _ bb hbb hg
    harg1
  have hm2 := CheckOpenArguments.arg_var_math_open (cons := cons) (ts := ts) hr (by decide : 0 < 2) hctx' hη' hΦ' g' _ bb' hbb' hg'
    harg2
  simp only [PrimSig.tel] at hT hb1
  cases hns : psig.names with
  | nil => simp [hns, signatureTel, CheckFormation.instTel, CheckFormation.instRangeTel, Tel.rawBind, Tel.normWith,
      Tel.shiftV] at hT
  | cons n0 ns =>
  cases hps : psig.params with
  | nil => simp [hns, hps, signatureTel, CheckFormation.instTel, CheckFormation.instRangeTel, Tel.rawBind,
      Tel.normWith, Tel.shiftV] at hT
  | cons p0 ps =>
  simp only [hns, hps, signatureTel, CheckFormation.instTel, CheckFormation.instRangeTel, Tel.rawBind, Tel.normWith,
    Tel.shiftV, Tel.param.injEq] at hT
  obtain ⟨-, rfl, rfl⟩ := hT
  intro hall
  refine ⟨?_, ?_⟩
  · have hs0 : p0.sort? = some .integer := hall p0 (by simp)
    have hsa := Ty.sort?_inst_chain q.formation.atoms (SubstEnv.rangesOnly []) (typeEnvAt 0 ts' []) 2 0 p0
      (by rw [hs0]; rfl)
    rw [hs0] at hsa
    have hm := LeCertificate.checkAs_math_transfer_subst hD hbb (Ty.support_of_sort_integer _ _ hsa) hc1 hcs1 hη' hΦ'
      _ hm1
    exact MathMeaning.integer_of_sort hm hsa
  · cases ns with
    | nil => simp [signatureTel, Tel.rawBind, Tel.normWith, Tel.shiftV, CheckFormation.bindValueTel] at hb1
    | cons n1 ns' =>
    cases ps with
    | nil => simp [signatureTel, Tel.rawBind, Tel.normWith, Tel.shiftV, CheckFormation.bindValueTel] at hb1
    | cons p1 ps' =>
    have hs1 : p1.sort? = some .integer := hall p1 (by simp)
    simp only [signatureTel, Tel.rawBind, Tel.normWith, Tel.shiftV, CheckFormation.bindValueTel,
      Tel.param.injEq] at hb1
    obtain ⟨-, ha1, -⟩ := hb1
    have hsb : a1.sort? = some .integer := by
      first | rw [← ha1] | rw [ha1]
      apply Ty.sort?_normWith_rawBind
      rw [Ty.sort?_shiftV]
      apply Ty.sort?_normWith_rawBind
      apply Ty.sort?_normWith_rawBind
      exact hs1
    have hm := LeCertificate.checkAs_math_transfer_subst hD hbb' (Ty.support_of_sort_integer _ _ hsb) hc2 hcs2 hη' hΦ'
      _ hm2
    exact MathMeaning.integer_of_sort hm hsb

end Benitoite.Release.Refinement.Surface
