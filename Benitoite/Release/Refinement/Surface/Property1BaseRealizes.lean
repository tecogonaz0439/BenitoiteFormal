import Benitoite.Release.Refinement.Surface.LetChain
import Benitoite.Release.Refinement.SubstTyping

/-! # 性質1の共通の補題: 宣言の表の対応と実引数の値

宣言の表と核のプログラムの対応 `Declarations.Realizes`、辞書と値の脱糖、実引数の値と依存列に沿う値の列を核の判断へ写す補題を置く。
-/

namespace Benitoite.Release.Refinement.Surface

variable {P : Refinement.Program} {B : Builtins} {Q : NoFailCtx} {C : TypeCtx}

/-- 宣言の表 D と核のプログラム P の対応。型の宣言が同じで、関数と実装の署名が一致する。
対応する関数の範囲パラメータの種類列も一致する。本体は比べない。 -/
structure Declarations.Realizes (D : Declarations) (P : Refinement.Program) : Prop where
  types : D.core.SameTypes P
  funs : ∀ f fd, D.funs f = some fd → ∃ d, P.defs f = some d ∧ d.tparams = fd.tparams ∧
    d.neffs = fd.neffs ∧ d.names = fd.coreNames ∧ d.params = fd.coreParams ∧ d.ret = fd.ret ∧ d.eff = fd.eff
  impls : ∀ i is, D.impls i = some is → ∃ id, P.impls i = some id ∧ id.tparams = is.tparams ∧
    id.dictParams = is.dictParams ∧ id.cls = is.cls ∧ id.target = is.target
  /-- 外部宣言の表の構造検証。`Program.WellTyped` の欄と同じ条件である。 -/
  externalWF : P.ExternalWF
  /-- 宣言の表にある関数と対応する核の関数は、範囲パラメータの種類列が一致する。 -/
  ranges : ∀ f fd, D.funs f = some fd → ∀ d, P.defs f = some d → d.rkinds = fd.rangeParams
  /-- 宣言の表にある実装と対応する核の実装は、範囲パラメータの種類列が一致する。 -/
  implRanges : ∀ i is, D.impls i = some is → ∀ id, P.impls i = some id → id.rparams = is.rparams

/-- 範囲パラメータを持たない核では、宣言の対応は型・関数・実装・外部宣言の四条件と同値である。 -/
theorem Declarations.realizes_no_ranges {D : Declarations}
    (hr : ∀ f d, P.defs f = some d → d.rkinds = [])
    (hs : ∀ f fd, D.funs f = some fd → fd.rangeParams = [])
    (hir : ∀ i id, P.impls i = some id → id.rparams = [])
    (his : ∀ i is, D.impls i = some is → is.rparams = []) :
    D.Realizes P ↔ D.core.SameTypes P ∧
      (∀ f fd, D.funs f = some fd → ∃ d, P.defs f = some d ∧ d.tparams = fd.tparams ∧
        d.neffs = fd.neffs ∧ d.names = fd.coreNames ∧ d.params = fd.coreParams ∧ d.ret = fd.ret ∧ d.eff = fd.eff) ∧
      (∀ i is, D.impls i = some is → ∃ id, P.impls i = some id ∧ id.tparams = is.tparams ∧
        id.dictParams = is.dictParams ∧ id.cls = is.cls ∧ id.target = is.target) ∧ P.ExternalWF := by
  constructor
  · intro h; exact ⟨h.types, h.funs, h.impls, h.externalWF⟩
  · rintro ⟨ht, hf, hi, he⟩
    exact ⟨ht, hf, hi, he, fun f fd hf d hd => (hr f d hd).trans (hs f fd hf).symm,
      fun i is hi id hid => (hir i id hid).trans (his i is hi).symm⟩

theorem Declarations.Realizes.cons {D : Declarations} (h : D.Realizes P) : D.cons = P.cons := h.types.cons
theorem Declarations.Realizes.ops {D : Declarations} (h : D.Realizes P) : D.ops = P.ops := h.types.ops
theorem Declarations.Realizes.classes {D : Declarations} (h : D.Realizes P) : D.classes = P.classes :=
  h.types.classes

theorem storeEmpty_wf : StoreTy.WF StoreTy.empty := fun _ _ h => by cases h

theorem Declarations.Realizes.externalFunction {D : Declarations} (h : D.Realizes P) (f : ExternalFunctionId) :
    D.core.externalFunction f = P.externalFunction f := by
  simp only [Refinement.Program.externalFunction, h.types.externals]

theorem hideBuilders_empty : hideBuilders StoreTy.empty = StoreTy.empty := by
  funext l; rfl

theorem Eff.covers_empty (Γ : Ctx) (Φ : List Pred) (e : Eff) : Eff.Covers Γ Φ e Eff.empty :=
  ⟨fun _ h => by simp [Eff.empty, Eff.mem, Eff.test, Eff.atoms] at h, fun _ h => by simp [Eff.empty, Eff.memFail, Eff.fails] at h⟩

theorem Val.renameList_map (ξ : Nat → Nat) (vs : List Val) : Val.renameList ξ vs = vs.map (Val.rename ξ) := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [Val.renameList, ih]

theorem DictEv.toValList_map (ds : List DictEv) : DictEv.toValList ds = ds.map DictEv.toVal := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp [DictEv.toValList, ih]

theorem desugarExprs_length (op : OpPrim) : (es : Exprs) → (desugarExprs op es).length = es.length
  | .nil => rfl
  | .cons _ es => by simp [desugarExprs, Exprs.length, desugarExprs_length op es]

/-! ## 辞書 -/

mutual
  theorem DictEv.HasType.core {D Ψ Γ Φ d a} (h : DictEv.HasType D B C Γ d a) (hR : D.Realizes P) :
      HasTypeVQ P B Ψ Q C Γ Φ d.toVal a := by
    match h with
    | .impl (is := is) (rs := rs) hi hs ht hk hw ht' hds ha hfit =>
      obtain ⟨id, hid, htp, hdp, hcl, htg⟩ := hR.impls _ is hi
      have hrp : id.rparams = is.rparams := hR.implRanges _ is hi id hid
      have hdt : id.dictTys = is.dictTys := by simp only [ImplDecl.dictTys, ImplSig.dictTys, hdp]
      have hta : id.targetAt rs = is.targetAt rs := by
        cases rs <;> simp only [ImplDecl.targetAt, ImplSig.targetAt, htg]
      simp only [DictEv.toVal]
      rw [← hcl, ← hta]
      refine .V_Dict hid (htp ▸ hs) (ht.sameTypes hR.types) (htp ▸ hk.sameTypes hR.types)
        (by rw [hdt, htp]; exact hw) (by rw [htp, hta]; exact ht') ?_ (by rw [hcl, hta]; exact ha.sameTypes hR.types)
        (hrp ▸ hfit)
      rw [hdt]; exact DictEv.HasTypes.core hds hR
    | .local hj => exact .V_Var hj (by intro b t e; simp [Ty.core])
    | .clause hj => exact .V_Var hj (by intro b t e; simp [Ty.core])
    | .super hd hc hs hτ =>
      exact .V_Super (DictEv.HasType.core hd hR) (hR.types.classes ▸ hc) hs (hτ.sameTypes hR.types)
  theorem DictEv.HasTypes.core {D Ψ Γ Φ ds as} (h : DictEv.HasTypes D B C Γ ds as) (hR : D.Realizes P) :
      HasTypeVsQ P B Ψ Q C Γ Φ (DictEv.toValList ds) as := by
    match h with
    | .nil => exact .nil
    | .cons hd hds => exact .cons (DictEv.HasType.core hd hR) (DictEv.HasTypes.core hds hR)
end

/-- 値の式の脱糖は、その値をそのまま返す。括弧の脱糖は中の式の脱糖と同じなので（01-12「Desugaring from the surface language」）、
括弧の式も中の式と同じ値を返す。 -/
theorem desugar_valueOf {op : OpPrim} {p : Position} {e : Expr} {v : Val} (h : e.valueOf? = some v) :
    desugarExpr op p e = .ret v := by
  cases e
  case paren e =>
    simp only [Expr.valueOf?] at h
    simp only [desugarExpr]
    exact desugar_valueOf h
  case conCall c ts args =>
    simp only [Expr.valueOf?, Option.map_eq_some_iff] at h
    obtain ⟨vs, hvs, rfl⟩ := h
    simp [desugarExpr, hvs]
  case record c ts positions args =>
    simp only [Expr.valueOf?, Option.map_eq_some_iff] at h
    obtain ⟨vs, hvs, rfl⟩ := h
    simp [desugarExpr, hvs]
  all_goals simp only [Expr.valueOf?, reduceCtorEq, Option.some.injEq] at h <;> subst h <;> simp [desugarExpr]
termination_by structural e

/-- `valueOf?` の値はリストの値でない。リストの値は引数の位置のリテラルからだけ作る。 -/
theorem valueOf_not_list {e : Expr} {vs : List Val} : e.valueOf? ≠ some (.list vs) := by
  cases e
  case paren e => simpa only [Expr.valueOf?] using valueOf_not_list (e := e)
  all_goals simp [Expr.valueOf?]
termination_by structural e

/-- 全ての要素が値であるリストのリテラルの要素は、ソース順の return の列に脱糖する。要素は効果を持たないので、
リテラルの束縛の連鎖は値を順に束縛するだけである。 -/
theorem Exprs.elementValues_desugar {es : Exprs} {vs : List Val} (h : es.elementValues? = some vs) (op : OpPrim) :
    desugarExprs op es = vs.map Comp.ret := by
  cases es with
  | nil => cases h; rfl
  | cons e es =>
    cases he : e.valueOf? with
    | none => simp [Exprs.elementValues?, he] at h
    | some v =>
      cases hr : es.elementValues? with
      | none => simp [Exprs.elementValues?, he, hr] at h
      | some rest =>
        simp only [Exprs.elementValues?, he, hr, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          Option.some.injEq] at h
        subst vs
        simp only [desugarExprs, List.map_cons, Exprs.elementValues_desugar hr op, desugar_valueOf he]
termination_by structural es

/-- 引数の位置の値に対応する元の式の脱糖。値は return、リストの値（リテラルからだけ作る）は要素の return を
束縛してからリストを返す。 -/
def argValueComp : Val → Comp
  | .list ws => sequence (ws.map Comp.ret) (fun xs => .ret (.list xs))
  | v => .ret v

/-- 引数の位置の値の元の式は、`argValueComp` の形に脱糖する。 -/
theorem desugar_argValueOf {op : OpPrim} {p : Position} {e : Expr} {v : Val} (h : e.argValueOf? = some v) :
    desugarExpr op p e = argValueComp v := by
  cases hv : e.valueOf? with
  | some w =>
    have hw : w = v := (Expr.argValueOf_of_valueOf h hv).symm
    subst hw
    rw [desugar_valueOf hv]
    cases w <;> first | rfl | exact False.elim (valueOf_not_list hv)
  | none =>
    cases e
    case paren e =>
      simp only [Expr.argValueOf?] at h
      simp only [desugarExpr]
      exact desugar_argValueOf h
    case list a es =>
      simp only [Expr.argValueOf?, Option.map_eq_some_iff] at h
      obtain ⟨vs, hs, rfl⟩ := h
      simp only [desugarExpr, argValueComp, Exprs.elementValues_desugar hs op]
    all_goals simp_all [Expr.argValueOf?, Expr.valueOf?]
termination_by structural e

/-- `argValueComp` が return になるのは、同じ値のときだけである。空のリストの値は、要素のない束縛の連鎖が
同じ値を返す。 -/
theorem argValueComp_eq_ret {v w : Val} (h : argValueComp v = .ret w) : v = w := by
  cases v
  case list ws =>
    cases ws with
    | nil => simp [argValueComp, sequence, letChain, boundVars] at h; simpa using h
    | cons x xs => simp [argValueComp, sequence, letChain] at h
  all_goals simpa [argValueComp] using h

theorem argValueComps_eq_rets {vs ws : List Val} (h : vs.map argValueComp = ws.map Comp.ret) : vs = ws := by
  induction vs generalizing ws with
  | nil => cases ws <;> simp_all
  | cons v vs ih =>
    cases ws with
    | nil => simp at h
    | cons w ws =>
      simp only [List.map_cons, List.cons.injEq] at h
      rw [argValueComp_eq_ret h.1, ih h.2]

/-- 全値の引数列は、ソース順に `argValueComp` の列へ脱糖する。 -/
theorem Exprs.values_desugar {args vs} (hv : args.values? = some vs) (op : OpPrim) :
    desugarExprs op args = vs.map argValueComp := by
  cases args with
  | nil => cases hv; rfl
  | cons e es =>
    cases he : e.argValueOf? with
    | none => simp [Exprs.values_nil, Exprs.values_cons, he] at hv
    | some v =>
      cases hr : es.values? with
      | none => simp [Exprs.values_nil, Exprs.values_cons, he, hr] at hv
      | some rest =>
        simp [Exprs.values_nil, Exprs.values_cons, he, hr] at hv
        subst vs
        simp only [desugarExprs, List.map_cons, Exprs.values_desugar hr op, desugar_argValueOf he]
termination_by structural args

/-! ## 実引数の値 -/

mutual
  theorem ArgVal.core {D Γ0 k Γ Φ v a} (h : ArgVal D B C Γ0 k Γ Φ v a) (hR : D.Realizes P)
      (hA : Builtins.ValueAssumptions P B) (hm : ShiftMap k 0 Γ0 Γ) :
      HasTypeVQ P B StoreTy.empty Q C Γ Φ v a := by
    match h with
    | .var hj ho => exact .V_Var hj ho
    | .dict hd =>
      have hv : HasTypeVQ P B StoreTy.empty Q C Γ0 [] _ _ := hd.core hR
      have hh := hv.shift_values hA (fun _ _ h => by cases h) (StoreTy.PreservesNormals.refl _) hm
        (Ξ := Φ) (fun p hp => by cases hp)
      simpa only [shiftIndex_add] using hh
    | .const hc => exact .V_Const hc
    | .con hc hn hk hw ha hf _ =>
      refine .V_Con (hR.cons ▸ hc) hn (hk.sameTypes hR.types) hw ?_ (ha.sameTypes hR.types)
      exact ArgFields.core hf hR hA hm
    | .list ha hes =>
      have ha' := ha.sameTypes hR.types
      exact .V_List (ArgElems.core hes ha' hR hA hm) ha'.wf ha'.sorted ha'.declared
    | .refine hv ht hs hp hw he hd hpd =>
      exact .V_Refine₀ (ArgVal.core hv hR hA hm) hs ht hp hw he (hd.sameTypes hR.types) (hpd.sameTypes hR.types)
  theorem ArgElems.core {D Γ0 k Γ Φ vs a} (h : ArgElems D B C Γ0 k Γ Φ vs a) (ha : Ty.Annotation P C Γ a)
      (hR : D.Realizes P) (hA : Builtins.ValueAssumptions P B) (hm : ShiftMap k 0 Γ0 Γ) :
      HasTypeEachQ P B StoreTy.empty Q C Γ Φ vs a := by
    match h with
    | .nil => exact .nil
    | .cons hv hle hvs =>
      exact .cons (.V_Sub₀ (ArgVal.core hv hR hA hm) (hle.sameTypes hR.types) ha.wf ha.sorted ha.declared)
        (ArgElems.core hvs ha hR hA hm)
  theorem ArgFields.core {D Γ0 k Γ Φ vs as} (h : ArgFields D B C Γ0 k Γ Φ vs as)
      (hR : D.Realizes P) (hA : Builtins.ValueAssumptions P B) (hm : ShiftMap k 0 Γ0 Γ) :
      HasTypeVsQ P B StoreTy.empty Q C Γ Φ vs as := by
    match h with
    | .nil => exact .nil
    | .cons ha hv hle hvs =>
      have ha' := ha.sameTypes hR.types
      exact .cons (.V_Sub₀ (ArgVal.core hv hR hA hm) (hle.sameTypes hR.types) ha'.wf ha'.sorted ha'.declared)
        (ArgFields.core hvs hR hA hm)
end

theorem ValsTel.core {D Γ0 k Γ Φ vs t r e} (h : ValsTel D B C Γ0 k Γ Φ vs t r e) (hR : D.Realizes P)
    (hA : Builtins.ValueAssumptions P B) (hm : ShiftMap k 0 Γ0 Γ) :
    HasTypeTelArgsQ P B StoreTy.empty Q C Γ Φ vs t r e := by
  induction h with
  | done ha => exact .done (ha.sameTypes hR.types)
  | param ha hv hle _ ih =>
    have ha' := ha.sameTypes hR.types
    exact .param ha' (.V_Sub₀ (hv.core hR hA hm) (hle.sameTypes hR.types) ha'.wf ha'.sorted ha'.declared) ih

theorem ValsTys.core {D Γ0 k Γ Φ vs as} (h : ValsTys D B C Γ0 k Γ Φ vs as) (hR : D.Realizes P)
    (hA : Builtins.ValueAssumptions P B) (hm : ShiftMap k 0 Γ0 Γ) :
    HasTypeVsQ P B StoreTy.empty Q C Γ Φ vs as := by
  induction h with
  | nil => exact .nil
  | cons ha hv hle _ ih =>
    have ha' := ha.sameTypes hR.types
    exact .cons (.V_Sub₀ (hv.core hR hA hm) (hle.sameTypes hR.types) ha'.wf ha'.sorted ha'.declared) ih

theorem ValsTys.each {D Γ0 k Γ Φ vs a n} (h : ValsTys D B C Γ0 k Γ Φ vs (List.replicate n a)) (hR : D.Realizes P)
    (hA : Builtins.ValueAssumptions P B) (hm : ShiftMap k 0 Γ0 Γ) :
    HasTypeEachQ P B StoreTy.empty Q C Γ Φ vs a := by
  induction vs generalizing n with
  | nil => exact .nil
  | cons v vs ih =>
    cases n with
    | zero => cases h
    | succ n =>
      cases h with
      | cons ha hv hle hvs =>
        have ha' := ha.sameTypes hR.types
        exact .cons (.V_Sub₀ (hv.core hR hA hm) (hle.sameTypes hR.types) ha'.wf ha'.sorted ha'.declared) (ih hvs)

end Benitoite.Release.Refinement.Surface
