import Benitoite.Release.Refinement.Surface.LetChain
import Benitoite.Release.Refinement.SubstTyping

/-!
# 性質1の共通の補題

宣言の表と脱糖したプログラムの対応、辞書と実引数の値の型付け、依存列に沿う実引数の列を核の判断へ写す
（設計書 01-12「Properties to verify」の性質 1）。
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
      exact .V_Refine (ArgVal.core hv hR hA hm) hs ht hp hw he (hd.sameTypes hR.types) (hpd.sameTypes hR.types)
  theorem ArgElems.core {D Γ0 k Γ Φ vs a} (h : ArgElems D B C Γ0 k Γ Φ vs a) (ha : Ty.Annotation P C Γ a)
      (hR : D.Realizes P) (hA : Builtins.ValueAssumptions P B) (hm : ShiftMap k 0 Γ0 Γ) :
      HasTypeEachQ P B StoreTy.empty Q C Γ Φ vs a := by
    match h with
    | .nil => exact .nil
    | .cons hv hle hvs =>
      exact .cons (.V_Sub (ArgVal.core hv hR hA hm) (hle.sameTypes hR.types) ha.wf ha.sorted ha.declared)
        (ArgElems.core hvs ha hR hA hm)
  theorem ArgFields.core {D Γ0 k Γ Φ vs as} (h : ArgFields D B C Γ0 k Γ Φ vs as)
      (hR : D.Realizes P) (hA : Builtins.ValueAssumptions P B) (hm : ShiftMap k 0 Γ0 Γ) :
      HasTypeVsQ P B StoreTy.empty Q C Γ Φ vs as := by
    match h with
    | .nil => exact .nil
    | .cons ha hv hle hvs =>
      have ha' := ha.sameTypes hR.types
      exact .cons (.V_Sub (ArgVal.core hv hR hA hm) (hle.sameTypes hR.types) ha'.wf ha'.sorted ha'.declared)
        (ArgFields.core hvs hR hA hm)
end

theorem ValsTel.core {D Γ0 k Γ Φ vs t r e} (h : ValsTel D B C Γ0 k Γ Φ vs t r e) (hR : D.Realizes P)
    (hA : Builtins.ValueAssumptions P B) (hm : ShiftMap k 0 Γ0 Γ) :
    HasTypeTelArgsQ P B StoreTy.empty Q C Γ Φ vs t r e := by
  induction h with
  | done ha => exact .done (ha.sameTypes hR.types)
  | param ha hv hle _ ih =>
    have ha' := ha.sameTypes hR.types
    exact .param ha' (.V_Sub (hv.core hR hA hm) (hle.sameTypes hR.types) ha'.wf ha'.sorted ha'.declared) ih

theorem ValsTys.core {D Γ0 k Γ Φ vs as} (h : ValsTys D B C Γ0 k Γ Φ vs as) (hR : D.Realizes P)
    (hA : Builtins.ValueAssumptions P B) (hm : ShiftMap k 0 Γ0 Γ) :
    HasTypeVsQ P B StoreTy.empty Q C Γ Φ vs as := by
  induction h with
  | nil => exact .nil
  | cons ha hv hle _ ih =>
    have ha' := ha.sameTypes hR.types
    exact .cons (.V_Sub (hv.core hR hA hm) (hle.sameTypes hR.types) ha'.wf ha'.sorted ha'.declared) ih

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
        exact .cons (.V_Sub (hv.core hR hA hm) (hle.sameTypes hR.types) ha'.wf ha'.sorted ha'.declared) (ih hvs)

/-- 型付きの値の型は継続でない（核の値の型は全て通常型である）。 -/
theorem HasTypeVQ.ordinary {P B Ψ Q C Γ Φ v a} (h : HasTypeVQ P B Ψ Q C Γ Φ v a) : Ordinary a := by
  match h with
  | .V_Var _ ho => exact ho
  | .V_Const _ => cases ‹Const› <;> simp [Const.type, Ordinary, Ty.core]
  | .V_Sub hv hle _ _ _ =>
    have hord := HasTypeVQ.ordinary hv
    exact (Ty.LeQ.notContCore hle).mp hord
  | .V_Normal hv =>
    have hord := HasTypeVQ.ordinary hv
    exact (Ty.notContCore_norm _).mpr hord
  | .V_Refine hv _ _ _ _ _ _ _ =>
    have hord := HasTypeVQ.ordinary hv
    intro b t e hcore
    exact hord b t e (by simpa [Ty.core] using hcore)
  | .V_AtError hd => rw [hd.errorType_eq]; show Ordinary (.data "Scope.ScopeError" []); simp [Ordinary, Ty.core]
  | .V_Lam .. | .V_DependentLam .. | .V_Closure .. | .V_Fun .. | .V_Prim .. | .V_Op ..
    | .V_OpR .. | .V_ExternalRef .. | .V_ExternalHandle .. | .V_PathBases ..
    | .V_ScopePattern .. | .V_Checked .. | .V_CheckedRequest .. | .V_CheckedAt ..
    | .V_Map .. | .V_Set .. | .V_Dict .. | .V_Raise .. | .V_LocRef .. | .V_LocLazy ..
    | .V_Bytes .. | .V_Con .. | .V_Super .. | .V_List .. => simp [Ordinary, Ty.core]

/-- 値の置換が上位の変数をそのまま移すとき、ずらした型の置換は元の型の正規形である。 -/
theorem substTyValues_shiftV_of_ge {a : Ty} {k : Nat} {σ : Nat → Val}
    (hσ : ∀ i, σ (i + k) = .var i) : substTyValues σ (a.shiftV k 0) = a.norm := by
  unfold substTyValues Ty.bind
  simp only [valEnv]
  change ((a.shiftV k 0).rawBind ⟨Ty.tvar, [], [], _⟩).norm = a.norm
  rw [← Ty.rawSubstV_eq_rawBind, Ty.shiftV_eq_renameTy, renameTy_eq_rawSubstV,
    Ty.rawSubstV_comp]
  have henv : (fun i => (some (Term.var (shiftIndex k 0 i))).bind
        (termBind? fun i => (σ i).toTerm?)) = (fun i => some (Term.var i)) := by
    funext i
    simp [termBind?, shiftIndex, hσ i, Val.toTerm?]
  rw [henv, Ty.rawSubstV_id]

/-- 型引数をずらして具体化した型は、具体化した型をずらしたものと一致する
（欄の型は値変数を持たない）。 -/
theorem subst_shiftTs_eq_shiftV {a : Ty} {nt : Nat} (hw : a.WF 0 nt 0) (ts : List Ty) (k : Nat) :
    a.subst (shiftTs k ts) [] = (a.subst ts []).shiftV k 0 := by
  induction k with
  | zero =>
    have h0 : shiftTs 0 ts = ts := by
      induction ts with
      | nil => rfl
      | cons t ts ih =>
        show (t.shiftV 0 0) :: ts.map (Ty.shiftV 0 0) = t :: ts
        rw [Ty.shiftV_zero]
        congr 1
    rw [h0, Ty.shiftV_zero]
  | succ k ih =>
    have hmap : shiftTs (k + 1) ts = (shiftTs k ts).map (Ty.shiftV 1 0) := by
      simp only [shiftTs, List.map_map, Function.comp_def]
      refine List.map_congr_left fun t _ => ?_
      rw [← Ty.shiftV_add t k 1]
    have hup := Ty.substAt_up a 0 (shiftTs k ts) []
    rw [Ty.shiftV_of_wf_zero hw 1 0] at hup
    simp only [List.map_nil] at hup
    change a.substAt 0 _ _ = _
    change a.substAt 0 _ _ = _ at ih
    rw [hmap, hup, ih]
    exact Ty.shiftV_add _ _ _

/-- 型引数をずらして具体化した欄の型を、束縛した値を元の値へ戻す置換で読むと、
具体化した欄の型そのものである。 -/
theorem substTyValues_fieldType {a : Ty} {nt k : Nat} {σ : Nat → Val} (hw : a.WF 0 nt 0)
    (ts : List Ty) (hσ : ∀ i, σ (i + k) = .var i) :
    substTyValues σ (a.subst (shiftTs k ts) []) = a.subst ts [] := by
  rw [subst_shiftTs_eq_shiftV hw ts k, substTyValues_shiftV_of_ge hσ]
  exact Ty.norm_idem _

/-- 型付きの値の列の第 i 要素の型付け。 -/
theorem HasTypeVsQ.getElem? {P B Ψ Q C Γ Φ vs as} {i : Nat} {v a} (h : HasTypeVsQ P B Ψ Q C Γ Φ vs as)
    (hv : vs[i]? = some v) (ha : as[i]? = some a) : HasTypeVQ P B Ψ Q C Γ Φ v a := by
  induction vs generalizing as i with
  | nil => cases hv
  | cons w vs ih =>
    cases as with
    | nil => cases ha
    | cons b as =>
      cases h with
      | cons hhead htail =>
        cases i with
        | zero =>
          simp at hv ha
          subst hv
          subst ha
          exact hhead
        | succ i => exact ih htail (by simpa using hv) (by simpa using ha)

/-- 値の列の第 i 要素の引数の型付けと包含。 -/
theorem ValsTys.getElem {D B C Γ0 k Γ Φ vs as} {i : Nat} {v a} (h : ValsTys D B C Γ0 k Γ Φ vs as)
    (hv : vs[i]? = some v) (ha : as[i]? = some a) :
    ∃ (av : Ty), ArgVal D B C Γ0 k Γ Φ v av ∧ Ty.LeQ D.core Γ Φ av a ∧ Ty.Annotation D.core C Γ a := by
  induction vs generalizing as i with
  | nil => cases hv
  | cons w vs ih =>
    cases as with
    | nil => cases ha
    | cons b as =>
      cases h with
      | cons hann harg hle htail =>
        cases i with
        | zero =>
          simp at hv ha
          subst hv
          subst ha
          exact ⟨_, harg, hle, hann⟩
        | succ i => exact ih htail (by simpa using hv) (by simpa using ha)

/-- 束縛した文脈の第 i 要素（束縛の範囲内）。 -/
theorem bindParams_getElem?_lt {Γ : Ctx} {as : List Ty} {i : Nat} (hi : i < as.length) :
    (bindParams Γ as)[i]? =
      (as[as.length - 1 - i]?).map (fun a => some (a.shiftV as.length 0)) := by
  have hlt : as.length - 1 - i < as.length := by omega
  cases hidx : as[as.length - 1 - i]? with
  | none =>
    rw [List.getElem?_eq_some_iff.mpr ⟨hlt, rfl⟩] at hidx
    cases hidx
  | some a0 =>
    have hlt2 : i < (as.reverse.map (fun a => some (a.shiftV as.length 0))).length := by
      simp only [List.length_map, List.length_reverse]
      exact hi
    rw [show bindParams Γ as =
        (as.reverse.map (fun a => some (a.shiftV as.length 0))) ++
          Γ.map (Option.map (Ty.shiftV as.length 0)) from rfl,
      List.getElem?_append, if_pos hlt2, List.getElem?_map, List.getElem?_reverse hi, hidx]

/-- 束縛した文脈の第 i 要素（束縛の範囲外）。 -/
theorem bindParams_getElem?_ge {Γ : Ctx} {as : List Ty} {i : Nat} (hi : as.length ≤ i) :
    (bindParams Γ as)[i]? = (Γ[i - as.length]?).map (Option.map (Ty.shiftV as.length 0)) := by
  rw [show bindParams Γ as =
      (as.reverse.map (fun a => some (a.shiftV as.length 0))) ++
        Γ.map (Option.map (Ty.shiftV as.length 0)) from rfl,
    List.getElem?_append]
  have hlt : ¬ i < (as.reverse.map (fun a => some (a.shiftV as.length 0))).length := by
    simp only [List.length_map, List.length_reverse]
    omega
  rw [if_neg hlt]
  simp

/-- 束縛した文脈の値の列を元の値へ戻す置換は、型付きの像である。 -/
theorem typedImages_bindValues {Γ : Ctx} {Φ : List Pred} {as : List Ty} {vs : List Val} {σ : Nat → Val}
    (hvs : HasTypeVsQ P B StoreTy.empty Q C Γ Φ vs as) (hk : vs.length = as.length)
    (hσbound : ∀ (i : Nat) (a : Ty) (v : Val), i < as.length →
      as[as.length - 1 - i]? = some a → vs[as.length - 1 - i]? = some v → σ i = v)
    (hσge : ∀ i, σ (i + as.length) = .var i) :
    ∀ (i : Nat) (a : Ty), (bindParams Γ as)[i]? = some (some a) → Ordinary a →
      HasTypeVQ P B StoreTy.empty Q C Γ Φ (σ i) (substTyValues σ a) := by
  intro i a hi ho
  by_cases hik : i < as.length
  · rw [bindParams_getElem?_lt hik] at hi
    simp only [Option.map_eq_some_iff, Option.some.injEq] at hi
    obtain ⟨a0, ha0, rfl⟩ := hi
    have hlt : as.length - 1 - i < vs.length := by omega
    obtain ⟨v0, hv0⟩ : ∃ v, vs[as.length - 1 - i]? = some v :=
      ⟨vs[as.length - 1 - i]'hlt, List.getElem?_eq_some_iff.mpr ⟨hlt, rfl⟩⟩
    have hσi : σ i = v0 := hσbound i a0 v0 hik ha0 hv0
    rw [substTyValues_shiftV_of_ge hσge, hσi]
    exact (HasTypeVsQ.getElem? hvs hv0 ha0).V_Normal
  · rw [bindParams_getElem?_ge (by omega)] at hi
    simp only [Option.map_eq_some_iff] at hi
    obtain ⟨o, ha0, h2⟩ := hi
    cases o with
    | none => simp at h2
    | some a0 =>
      obtain ⟨a1, ha1, h2⟩ := h2
      simp only [Option.some.injEq] at ha1
      subst ha1
      rw [← h2]
      have ho0 : Ordinary a0 := by
        rw [← h2] at ho
        exact (Ty.ordinary_shiftV a0 as.length 0).mp ho
      have hσi : σ i = .var (i - as.length) := by
        have h := hσge (i - as.length)
        rwa [Nat.sub_add_cancel (by omega)] at h
      rw [substTyValues_shiftV_of_ge hσge, hσi]
      exact (HasTypeVQ.V_Var ha0 ho0).V_Normal

/-- 型付きの像を持つ置換は輸送である（`SubstTyping` の `TypedImages.transport` と同じ形）。 -/
theorem transport_of_typedImages {Γ Δ : Ctx} {Ξ Φ : List Pred} {σ : Nat → Val}
    (h : ∀ (i : Nat) (a : Ty), Γ[i]? = some (some a) → Ordinary a →
      HasTypeVQ P B StoreTy.empty Q C Δ Ξ (σ i) (substTyValues σ a))
    (hf : ∀ p ∈ Φ, Entails [] .empty Δ.sortTable (Δ.facts ++ Ξ) (predBind (valEnv σ).values p)) :
    Transport (valEnv σ) Γ Φ Δ Ξ := by
  have hvalues : Term.ImagesSorted Γ Δ (valEnv σ).values := by
    intro i a sort hi ha
    exact (h i a hi ha.ordinary).observation (Ty.hasSort_bind ha (valEnv σ))
  have hreferences : Term.ImageReferences Γ Δ (valEnv σ).values := by
    intro i a hi ho t ht
    exact (h i a hi ho).observation_references ht
  refine ⟨hvalues, hreferences, (by intro i; simp [valEnv]), ?_⟩
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨i, a, q, hi, hq, rfl⟩ := Ctx.mem_facts.mp hp
    have ht := h i a hi (Ty.assume_ordinary hq)
    have he := ht.assume_optional (predBind (upValues (valEnv σ).values) q)
      (Ty.assume_bind a (valEnv σ) (by intro i; simp [valEnv, Ordinary, Ty.core]) q hq)
    change Entails [] .empty _ _ (predBind (valEnv σ).values (q.openOptional (some (.var i))))
    rw [predBind_open_optional]
    exact he
  · exact hf p hp

/-- 型付きの像を持つ置換は宣言の像でもある。 -/
theorem declarationImages_of_typedImages {Γ Δ : Ctx} {Ξ : List Pred} {σ : Nat → Val}
    (h : ∀ (i : Nat) (a : Ty), Γ[i]? = some (some a) → Ordinary a →
      HasTypeVQ P B StoreTy.empty Q C Δ Ξ (σ i) (substTyValues σ a)) :
    DeclarationImages P C Γ Δ (valEnv σ).values := by
  constructor
  · intro i a hi ho t ht
    exact (h i a hi ho).observation_declared ht
  · intro i a d ts hi hd
    have hv := h i a hi (Ty.ordinary_of_dataCore hd)
    have hs := Ty.hasSort_bind (Ty.hasSort_of_dataCore hd) (valEnv σ)
    obtain ⟨t, ht, _⟩ := hv.observation hs
    have hh : (substTyValues σ a).norm.core = .data d (bindDataArgs (valEnv σ).values ts) := by
      simpa only [substTyValues, Ty.bind, valEnv, Ty.rawSubstV_eq_rawBind, Ty.norm_idem] using
        Ty.dataCore_substV hd (valEnv σ).values
    simpa only [termBind_var, valEnv, ht, Option.getD_some] using hv.data_observation hh ht

/-- 値の項の置換の観測は、項の置換と一致する。 -/
theorem typedImages_observation {Γ Δ : Ctx} {Ξ : List Pred} {σ : Nat → Val} {v : Val} {t : Term} {sort : «Sort»}
    (h : ∀ (i : Nat) (a : Ty), Γ[i]? = some (some a) → Ordinary a →
      HasTypeVQ P B StoreTy.empty Q C Δ Ξ (σ i) (substTyValues σ a)) (ht : v.toTerm? = some t)
    (hs : t.HasSort Γ sort) (ρ : Nat → LocalRef) :
    (v.subst σ ρ).toTerm? = some (termBind (valEnv σ).values t) := by
  have hvalues : Term.ImagesSorted Γ Δ (valEnv σ).values := by
    intro i a sort hi ha
    exact (h i a hi ha.ordinary).observation (Ty.hasSort_bind ha (valEnv σ))
  have hreferences : Term.ImageReferences Γ Δ (valEnv σ).values := by
    intro i a hi ho t ht
    exact (h i a hi ho).observation_references ht
  rw [Val.toTerm_subst_optional, ht, Option.bind_some]
  obtain ⟨u, hu, _⟩ := Term.hasSort_bind hs _ hvalues hreferences
  simp only [hu, termBind, Option.getD_some]

/-- 束縛した文脈の値の列を元の値へ戻す置換は輸送である。 -/
theorem transport_bindValues {Γ : Ctx} {Φ : List Pred} {as : List Ty} {vs : List Val} {σ : Nat → Val}
    (hvs : HasTypeVsQ P B StoreTy.empty Q C Γ Φ vs as) (hk : vs.length = as.length)
    (hσbound : ∀ (i : Nat) (a : Ty) (v : Val), i < as.length →
      as[as.length - 1 - i]? = some a → vs[as.length - 1 - i]? = some v → σ i = v)
    (hσge : ∀ i, σ (i + as.length) = .var i) :
    Transport (valEnv σ) (bindParams Γ as) (liftMany as.length Φ) Γ Φ :=
  transport_of_typedImages (typedImages_bindValues hvs hk hσbound hσge) (by
    intro p hp
    rw [liftMany_eq] at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    have hbind : predBind (valEnv σ).values (q.shiftV as.length 0) = q := by
      simp [Pred.shiftV, predBind_comp, shiftIndex, termBind?, valEnv, hσge, Val.toTerm?]
    rw [hbind]
    exact .hyp (List.mem_append_right _ hq))

/-- 束縛した文脈で型付く局所と定数の引数の値は、元の値へ戻す置換の下でも型付く。 -/
theorem argVal_bind_core {D B C Γ Φ as vs} {σ : Nat → Val} {W av}
    (hR : D.Realizes P) (hA : Builtins.ValueAssumptions P B)
    (hvs : HasTypeVsQ P B StoreTy.empty Q C Γ Φ vs as) (hk : vs.length = as.length)
    (hσbound : ∀ (i : Nat) (a : Ty) (v : Val), i < as.length →
      as[as.length - 1 - i]? = some a → vs[as.length - 1 - i]? = some v → σ i = v)
    (hσge : ∀ i, σ (i + as.length) = .var i)
    (ht : Transport (valEnv σ) (bindParams Γ as) (liftMany as.length Φ) Γ Φ)
    (hti : ∀ (i : Nat) (a : Ty), (bindParams Γ as)[i]? = some (some a) → Ordinary a →
      HasTypeVQ P B StoreTy.empty Q C Γ Φ (σ i) (substTyValues σ a))
    (harg : ArgVal D B C Γ as.length (bindParams Γ as) (liftMany as.length Φ) W av)
    (hW : (∃ i, i < as.length ∧ W = .var i) ∨ (∃ c, W = .const c)) :
    HasTypeVQ P B StoreTy.empty Q C Γ Φ (W.subst σ LocalRef.bound) (substTyValues σ av) := by
  match harg with
  | .var hi ho =>
    rename_i i
    by_cases hik : i < as.length
    · rw [bindParams_getElem?_lt hik] at hi
      simp only [Option.map_eq_some_iff, Option.some.injEq] at hi
      obtain ⟨a0, ha0, rfl⟩ := hi
      have hlt : as.length - 1 - i < vs.length := by omega
      obtain ⟨v0, hv0⟩ : ∃ v, vs[as.length - 1 - i]? = some v :=
        ⟨vs[as.length - 1 - i]'hlt, List.getElem?_eq_some_iff.mpr ⟨hlt, rfl⟩⟩
      have hσi : σ i = v0 := hσbound i a0 v0 hik ha0 hv0
      show HasTypeVQ P B StoreTy.empty Q C Γ Φ (σ i) _
      rw [hσi, substTyValues_shiftV_of_ge hσge]
      exact (HasTypeVsQ.getElem? hvs hv0 ha0).V_Normal
    · rw [bindParams_getElem?_ge (by omega)] at hi
      simp only [Option.map_eq_some_iff] at hi
      obtain ⟨o, ha0, h2⟩ := hi
      cases o with
      | none => simp at h2
      | some a0 =>
        obtain ⟨a1, ha1, h2⟩ := h2
        simp only [Option.some.injEq] at ha1
        subst ha1
        rw [← h2]
        have ho0 : Ordinary a0 := by
          rw [← h2] at ho
          exact (Ty.ordinary_shiftV a0 as.length 0).mp ho
        have hσi : σ i = .var (i - as.length) := by
          have h := hσge (i - as.length)
          rwa [Nat.sub_add_cancel (by omega)] at h
        show HasTypeVQ P B StoreTy.empty Q C Γ Φ (σ i) _
        rw [hσi, substTyValues_shiftV_of_ge hσge]
        exact (HasTypeVQ.V_Var ha0 ho0).V_Normal
  | .const hc =>
    rw [substTyValues, Const.type_bind_values]
    exact .V_Const hc
  | .dict _ =>
    rename_i a0 d
    cases d <;> simp_all [DictEv.toVal, Val.rename] <;> omega
  | .con _ _ _ _ _ _ _ =>
    rcases hW with ⟨i, _, h⟩ | ⟨c, h⟩ <;> simp at h
  | .list _ _ =>
    rcases hW with ⟨i, _, h⟩ | ⟨c, h⟩ <;> simp at h
  | .refine hv htterm hs hp hw hent hd hpd =>
    rename_i a q t s
    have ih := argVal_bind_core hR hA hvs hk hσbound hσge ht hti hv hW
    have hdecl := declarationImages_of_typedImages hti
    obtain ⟨u, hu, hus⟩ := (hv.core (Q := Q) hR hA (ShiftMap.outer Γ as)).observation hs
    have hut : u = t := Option.some.inj (hu.symm.trans htterm)
    rw [hut] at hus
    have hs' := Pred.sorted_bind hp (valEnv σ).values (fun _ h => Ty.hasSort_bind h (valEnv σ))
      (fun h => Ty.ordinary_bind h (valEnv σ) ht.typeImages) ht.values ht.references
    rw [show substTyValues σ (.refined a q) =
      (Ty.refined (substTyValues σ a) (predBind (upValues (valEnv σ).values) q)).norm from by
        simp only [substTyValues, Ty.bind, Ty.rawBind, Ty.norm, Ty.norm_idem]]
    apply HasTypeVQ.V_Normal
    refine .V_Refine ih (Ty.hasSort_bind hs (valEnv σ))
      (typedImages_observation hti htterm hus LocalRef.bound) hs' (Pred.wf_of_sorted hs') ?_
      ((Ty.Declared.sameTypes hd hR.types).bind_values hdecl) ((Pred.Declared.sameTypes hpd hR.types).bind_values hdecl)
    have hsuccess : termBind? (valEnv σ).values t = some (termBind (valEnv σ).values t) := by
      obtain ⟨u, hu, _⟩ := Term.hasSort_bind hus _ ht.values ht.references
      simp only [hu, termBind, Option.getD_some]
    rw [← predBind_open_of_some _ q t _ hsuccess]
    exact ht.entails hent
termination_by structural harg

/-- 束縛した文脈の値の列の引数の型付けは、元の値へ戻す置換の下でも核の型付けを持つ。 -/
theorem valsTys_core_of_bind {D B C Γ Φ as vs} {σ : Nat → Val} {W fields vs'}
    (hR : D.Realizes P) (hA : Builtins.ValueAssumptions P B)
    (ht : Transport (valEnv σ) (bindParams Γ as) (liftMany as.length Φ) Γ Φ)
    (hti : ∀ (i : Nat) (a : Ty), (bindParams Γ as)[i]? = some (some a) → Ordinary a →
      HasTypeVQ P B StoreTy.empty Q C Γ Φ (σ i) (substTyValues σ a))
    (hσbound : ∀ (i : Nat) (a : Ty) (v : Val), i < as.length →
      as[as.length - 1 - i]? = some a → vs[as.length - 1 - i]? = some v → σ i = v)
    (hσge : ∀ i, σ (i + as.length) = .var i) (hk : vs.length = as.length)
    (hvs : HasTypeVsQ P B StoreTy.empty Q C Γ Φ vs as)
    (hvals : ValsTys D B C Γ as.length (bindParams Γ as) (liftMany as.length Φ) W fields)
    (hW : ∀ w ∈ W, (∃ i, i < as.length ∧ w = .var i) ∨ (∃ c, w = .const c))
    (hW' : W.map (fun w => w.subst σ LocalRef.bound) = vs') :
    HasTypeVsQ P B StoreTy.empty Q C Γ Φ vs' (fields.map (fun f => f.bind (valEnv σ))) := by
  match hvals, hW' with
  | .nil, hW' =>
    simp at hW'
    subst hW'
    exact .nil
  | .cons hann harg hle htail, hW' =>
    simp only [List.map_cons] at hW'
    subst hW'
    have hhead := argVal_bind_core hR hA hvs hk hσbound hσge ht hti harg (hW _ List.mem_cons_self)
    have hdecl := declarationImages_of_typedImages hti
    have htail' := valsTys_core_of_bind hR hA ht hti hσbound hσge hk hvs htail
      (fun w hw => hW w (List.mem_cons_of_mem _ hw)) rfl
    refine .cons (.V_Sub hhead ((hle.sameTypes hR.types).bind (valEnv σ) ht)
      (by simpa only [substTyValues, valEnv_valuesOnly] using
        Ty.wf_bind_values hann.wf hann.sorted.references (valEnv σ).values ht.imageWF)
      (by simpa only [substTyValues, valEnv_valuesOnly] using
        Ty.sorted_bind_values hann.sorted (valEnv σ).values ht.values ht.references)
      (by simpa only [substTyValues, valEnv_valuesOnly] using
        (hann.declared.sameTypes hR.types).bind_values hdecl)) htail'
termination_by structural hvals

theorem mem_boundVars {k : Nat} {w : Val} (hw : w ∈ boundVars k) :
    ∃ i, i < k ∧ w = .var i := by
  simp [boundVars] at hw
  obtain ⟨i, hi, rfl⟩ := hw
  exact ⟨i, hi, rfl⟩

theorem fieldAt_map {α β : Type} (f : α → β) {i : Nat} {pos : List Nat} {W : List α} :
    (fieldAt i pos W).map f = fieldAt i pos (W.map f) := by
  induction pos generalizing W with
  | nil => cases W <;> rfl
  | cons j pos ih =>
    cases W with
    | nil => rfl
    | cons w W =>
      by_cases h : i = j <;> simp [fieldAt, h, ih]

theorem fieldAt_mem {α : Type} {i : Nat} {pos : List Nat} {W : List α} {v : α}
    (h : fieldAt i pos W = some v) : v ∈ W := by
  induction pos generalizing W with
  | nil => cases W <;> simp [fieldAt] at h
  | cons j pos ih =>
    cases W with
    | nil => simp [fieldAt] at h
    | cons w W =>
      by_cases hij : i = j
      · simp [fieldAt, hij] at h
        subst h
        simp
      · simp [fieldAt, hij] at h
        exact List.mem_cons_of_mem _ (ih h)

theorem mem_recordFields {n : Nat} {pos : List Nat} {ws : List Val} {w : Val}
    (hw : w ∈ recordFields n pos ws (.const .unit)) : w ∈ ws ∨ w = .const .unit := by
  simp only [recordFields, List.mem_range, List.mem_map] at hw
  obtain ⟨i, _, rfl⟩ := hw
  cases hfa : fieldAt i pos ws with
  | none => simp [hfa]
  | some v =>
    simp only [hfa, Option.getD_some]
    exact Or.inl (fieldAt_mem hfa)

theorem recordFields_map_subst {n : Nat} {pos : List Nat} {W : List Val} {σ : Nat → Val} :
    (recordFields n pos W (.const .unit)).map (fun w => w.subst σ LocalRef.bound) =
      recordFields n pos (W.map (fun w => w.subst σ LocalRef.bound)) (.const .unit) := by
  simp only [recordFields, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  cases hfa : fieldAt i pos W <;> simp [hfa, ← fieldAt_map, Val.subst]

theorem boundVars_map_subst {σ : Nat → Val} :
    ∀ {as : List Ty} {vs : List Val}, vs.length = as.length →
      (∀ (i : Nat) (a : Ty) (v : Val), i < as.length →
        as[as.length - 1 - i]? = some a → vs[as.length - 1 - i]? = some v → σ i = v) →
      (boundVars as.length).map (fun w => w.subst σ LocalRef.bound) = vs := by
  intro as
  induction as with
  | nil =>
    intro vs hk _
    cases vs with
    | nil => rfl
    | cons v vs => simp at hk
  | cons a as ih =>
    intro vs hk hσbound
    cases vs with
    | nil => simp at hk
    | cons v vs =>
      have hk' : vs.length = as.length := by simpa using hk
      have hσb : ∀ (i : Nat) (a0 : Ty) (v0 : Val), i < as.length →
          as[as.length - 1 - i]? = some a0 → vs[as.length - 1 - i]? = some v0 → σ i = v0 := by
        intro i a0 v0 hi ha hv
        have e1 : (a :: as).length - 1 - i = (as.length - 1 - i) + 1 := by
          simp only [List.length_cons]
          omega
        refine hσbound i a0 v0 (by simp; omega) ?_ ?_
        · rw [e1, List.getElem?_cons_succ]
          exact ha
        · rw [e1, List.getElem?_cons_succ]
          exact hv
      have hhead : σ as.length = v := by
        refine hσbound as.length a v (by simp) ?_ ?_ <;> simp
      have hsucc : boundVars (as.length + 1) = .var as.length :: boundVars as.length := by
        simp [boundVars, List.range_succ, List.reverse_append]
      calc (boundVars (a :: as).length).map (fun w => w.subst σ LocalRef.bound)
          = (σ as.length) :: (boundVars as.length).map (fun w => w.subst σ LocalRef.bound) := by
            simp only [List.length_cons, hsucc, List.map_cons]
            rfl
        _ = v :: vs := by rw [hhead, ih hk' hσb]

theorem HasTypeVsQ.each_of_replicate_norm {P B Ψ Q C Γ Φ vs a n}
    (h : HasTypeVsQ P B Ψ Q C Γ Φ vs (List.replicate n a.norm))
    (hw : Ty.WF 0 C.length Γ.length a) (hs : Ty.Sorted Γ a) (hd : Ty.Declared P C Γ a) :
    HasTypeEachQ P B Ψ Q C Γ Φ vs a := by
  induction vs generalizing n with
  | nil => exact .nil
  | cons v vs ih =>
    cases n with
    | zero => cases h
    | succ n =>
      cases h with
      | cons hv htail =>
        exact .cons (.V_Sub hv (.convert (Ty.norm_idem a)) hw hs hd) (ih htail)

theorem substList_eq_map {σ : Nat → Val} (W : List Val) :
    Val.substList σ W LocalRef.bound = W.map (fun w => w.subst σ LocalRef.bound) := by
  induction W with
  | nil => rfl
  | cons w W ih => simp [Val.substList, ih]

theorem Exprs.fieldValues_of_elementValues {es : Exprs} {vs : List Val}
    (h : es.elementValues? = some vs) : es.fieldValues? = some vs := by
  cases es with
  | nil =>
    simp only [Exprs.elementValues?, Exprs.fieldValues?, Option.some.injEq] at h ⊢
    exact h
  | cons e es =>
    cases he : e.valueOf? with
    | none => simp [Exprs.elementValues?, he] at h
    | some v =>
      cases hr : es.elementValues? with
      | none => simp [Exprs.elementValues?, he, hr] at h
      | some rest =>
        simp only [Exprs.elementValues?, he, hr, Option.bind_eq_bind, Option.bind_some,
          Option.pure_def, Option.some.injEq] at h
        subst h
        simp [Exprs.fieldValues?, Expr.fieldValueOf_of_valueOf he,
          Exprs.fieldValues_of_elementValues hr]
termination_by structural es

set_option maxHeartbeats 1600000 in
mutual
  /-- 欄の位置の値の式は、核でその値の型を持つ。 -/
  theorem HasTypeQ.coreValue {D B op Q Δ C Γ Φ R p e a ε}
      (h : HasTypeQ D B op Q Δ C Γ Φ R p e a ε) (hR : D.Realizes P)
      (hA : Builtins.ValueAssumptions P B) {v : Val} (hv : e.fieldValueOf? = some v) :
      HasTypeVQ P B StoreTy.empty Q C Γ Φ v a := by
    match h with
    | .E_Local hi ho =>
      simp only [Expr.fieldValueOf?, Option.some.injEq] at hv
      subst hv
      exact .V_Var hi ho
    | .E_Literal hc =>
      simp only [Expr.fieldValueOf?, Option.some.injEq] at hv
      subst hv
      exact .V_Const hc
    | .E_NegInt =>
      simp only [Expr.fieldValueOf?, Option.some.injEq] at hv
      subst hv
      exact .V_Const trivial
    | .E_NegFloat =>
      simp only [Expr.fieldValueOf?, Option.some.injEq] at hv
      subst hv
      exact .V_Const trivial
    | .E_NegDecimal hc =>
      simp only [Expr.fieldValueOf?, Option.some.injEq] at hv
      subst hv
      exact .V_Const hc
    | .E_NegInteger8 hc =>
      simp only [Expr.fieldValueOf?, Option.some.injEq] at hv
      subst hv
      exact .V_Const hc
    | .E_NegInteger16 hc =>
      simp only [Expr.fieldValueOf?, Option.some.injEq] at hv
      subst hv
      exact .V_Const hc
    | .E_NegInteger32 hc =>
      simp only [Expr.fieldValueOf?, Option.some.injEq] at hv
      subst hv
      exact .V_Const hc
    | .E_NegFloat32 =>
      simp only [Expr.fieldValueOf?, Option.some.injEq] at hv
      subst hv
      exact .V_Const trivial
    | .E_Unit =>
      simp only [Expr.fieldValueOf?, Option.some.injEq] at hv
      subst hv
      exact .V_Const trivial
    | .E_NullCon hc hn he hk ha =>
      simp only [Expr.fieldValueOf?, Option.some.injEq] at hv
      subst hv
      refine .V_Con (hR.cons ▸ hc) hn (hk.sameTypes hR.types) (by simp [he]) ?_
        (ha.sameTypes hR.types)
      simpa only [he, List.map_nil] using
        (HasTypeVsQ.nil : HasTypeVsQ P B StoreTy.empty Q C Γ Φ [] [])
    | .E_Paren he =>
      exact HasTypeQ.coreValue he hR hA (by simpa only [Expr.fieldValueOf?] using hv)
    | .E_Refine (a := a) (p := p) (v := v0) he hvE ht hs hp hw hent ha hpd =>
      have hveq : v = v0 := Option.some.inj (hv.symm.trans (Expr.fieldValueOf_of_valueOf hvE))
      subst hveq
      exact .V_Refine (HasTypeQ.coreValue he hR hA hv) hs ht hp hw hent
        ((ha.sameTypes hR.types).declared) (hpd.sameTypes hR.types)
    | .E_Sub he hle _ hb =>
      exact .V_Sub (HasTypeQ.coreValue he hR hA hv) (hle.sameTypes hR.types)
        (hb.sameTypes hR.types).wf (hb.sameTypes hR.types).sorted
        (hb.sameTypes hR.types).declared
    | .E_ConCall (cd := cd) (ts := ts) (as := as) (args := args) hc hn hk hw ha hargs hvals =>
      simp only [Expr.fieldValueOf?, Option.map_eq_some_iff] at hv
      obtain ⟨vs, hvs, rfl⟩ := hv
      have hcore := HasTypesQ.coreValues hargs hR hA hvs
      have hklen : vs.length = as.length := hcore.length
      let σ : Nat → Val := fun i => vs.reverse[i]?.getD (.var (i - as.length))
      have hσbound : ∀ (i : Nat) (a : Ty) (v : Val), i < as.length →
          as[as.length - 1 - i]? = some a → vs[as.length - 1 - i]? = some v → σ i = v := by
        intro i a v hi ha hv'
        have h1 : vs.reverse[i]? = some v := by
          rw [List.getElem?_reverse (by omega : i < vs.length), hklen]
          exact hv'
        show vs.reverse[i]?.getD (.var (i - as.length)) = v
        simp [h1]
      have hσge : ∀ i, σ (i + as.length) = .var i := by
        intro i
        have h1 : vs.reverse[i + as.length]? = none :=
          List.getElem?_eq_none_iff.mpr (by simp only [List.length_reverse, hklen]; omega)
        show vs.reverse[i + as.length]?.getD (.var (i + as.length - as.length)) = .var i
        simp [h1]
      have ht := transport_bindValues hcore hklen hσbound hσge
      have hti := typedImages_bindValues hcore hklen hσbound hσge
      have hmap : (boundVars as.length).map (fun w => w.subst σ LocalRef.bound) = vs :=
        boundVars_map_subst hklen hσbound
      have hvs' := valsTys_core_of_bind hR hA ht hti hσbound hσge hklen hcore hvals
        (fun w hw => by
          obtain ⟨i, hi, rfl⟩ := mem_boundVars hw
          exact Or.inl ⟨i, hi, rfl⟩) hmap
      have hfields : (cd.args.map (Ty.subst (shiftTs as.length ts) [])).map
            (fun f => f.bind (valEnv σ)) = cd.args.map (Ty.subst ts []) := by
        simp only [List.map_map]
        refine List.map_congr_left fun a ha => ?_
        exact substTyValues_fieldType (hw a ha) ts hσge
      rw [hfields] at hvs'
      exact .V_Con (hR.cons ▸ hc) hn (hk.sameTypes hR.types) hw hvs' (ha.sameTypes hR.types)
    | .E_Record (cd := cd) (ts := ts) (as := as) (args := args) (positions := positions) hc hn hk hw ha hargs hvals =>
      simp only [Expr.fieldValueOf?, Option.map_eq_some_iff] at hv
      obtain ⟨vs, hvs, rfl⟩ := hv
      have hcore := HasTypesQ.coreValues hargs hR hA hvs
      have hklen : vs.length = as.length := hcore.length
      let σ : Nat → Val := fun i => vs.reverse[i]?.getD (.var (i - as.length))
      have hσbound : ∀ (i : Nat) (a : Ty) (v : Val), i < as.length →
          as[as.length - 1 - i]? = some a → vs[as.length - 1 - i]? = some v → σ i = v := by
        intro i a v hi ha hv'
        have h1 : vs.reverse[i]? = some v := by
          rw [List.getElem?_reverse (by omega : i < vs.length), hklen]
          exact hv'
        show vs.reverse[i]?.getD (.var (i - as.length)) = v
        simp [h1]
      have hσge : ∀ i, σ (i + as.length) = .var i := by
        intro i
        have h1 : vs.reverse[i + as.length]? = none :=
          List.getElem?_eq_none_iff.mpr (by simp only [List.length_reverse, hklen]; omega)
        show vs.reverse[i + as.length]?.getD (.var (i + as.length - as.length)) = .var i
        simp [h1]
      have ht := transport_bindValues hcore hklen hσbound hσge
      have hti := typedImages_bindValues hcore hklen hσbound hσge
      have hmap : (boundVars as.length).map (fun w => w.subst σ LocalRef.bound) = vs :=
        boundVars_map_subst hklen hσbound
      have hmapR : (recordFields positions.length positions (boundVars as.length)
            (.const .unit)).map (fun w => w.subst σ LocalRef.bound) =
          recordFields positions.length positions vs (.const .unit) := by
        rw [recordFields_map_subst, hmap]
      have hvs' := valsTys_core_of_bind hR hA ht hti hσbound hσge hklen hcore hvals
        (fun w hw => by
          rcases mem_recordFields hw with hw | rfl
          · obtain ⟨i, hi, rfl⟩ := mem_boundVars hw
            exact Or.inl ⟨i, hi, rfl⟩
          · exact Or.inr ⟨.unit, rfl⟩) hmapR
      have hfields : (cd.args.map (Ty.subst (shiftTs as.length ts) [])).map
            (fun f => f.bind (valEnv σ)) = cd.args.map (Ty.subst ts []) := by
        simp only [List.map_map]
        refine List.map_congr_left fun a ha => ?_
        exact substTyValues_fieldType (hw a ha) ts hσge
      rw [hfields] at hvs'
      exact .V_Con (hR.cons ▸ hc) hn (hk.sameTypes hR.types) hw hvs' (ha.sameTypes hR.types)
    | .E_RecordRefined (c := c) (cd := cd) (rd := rd) (ts := ts) (as := as) (args := args)
        (positions := positions) _ hc hn hk hw ha hargs hvals hent =>
      simp only [Expr.fieldValueOf?, Option.map_eq_some_iff] at hv
      obtain ⟨vs, hvs, rfl⟩ := hv
      have hcore := HasTypesQ.coreValues hargs hR hA hvs
      have hklen : vs.length = as.length := hcore.length
      let σ : Nat → Val := fun i => vs.reverse[i]?.getD (.var (i - as.length))
      have hσbound : ∀ (i : Nat) (a : Ty) (v : Val), i < as.length →
          as[as.length - 1 - i]? = some a → vs[as.length - 1 - i]? = some v → σ i = v := by
        intro i a v hi ha hv'
        have h1 : vs.reverse[i]? = some v := by
          rw [List.getElem?_reverse (by omega : i < vs.length), hklen]
          exact hv'
        show vs.reverse[i]?.getD (.var (i - as.length)) = v
        simp [h1]
      have hσge : ∀ i, σ (i + as.length) = .var i := by
        intro i
        have h1 : vs.reverse[i + as.length]? = none :=
          List.getElem?_eq_none_iff.mpr (by simp only [List.length_reverse, hklen]; omega)
        show vs.reverse[i + as.length]?.getD (.var (i + as.length - as.length)) = .var i
        simp [h1]
      have ht := transport_bindValues hcore hklen hσbound hσge
      have hti := typedImages_bindValues hcore hklen hσbound hσge
      have hmap : (boundVars as.length).map (fun w => w.subst σ LocalRef.bound) = vs :=
        boundVars_map_subst hklen hσbound
      have hmapR : (recordFields positions.length positions (boundVars as.length)
            (.const .unit)).map (fun w => w.subst σ LocalRef.bound) =
          recordFields positions.length positions vs (.const .unit) := by
        rw [recordFields_map_subst, hmap]
      have hvs' := valsTys_core_of_bind hR hA ht hti hσbound hσge hklen hcore hvals
        (fun w hw => by
          rcases mem_recordFields hw with hw | rfl
          · obtain ⟨i, hi, rfl⟩ := mem_boundVars hw
            exact Or.inl ⟨i, hi, rfl⟩
          · exact Or.inr ⟨.unit, rfl⟩) hmapR
      have hfields : (cd.args.map (Ty.subst (shiftTs as.length ts) [])).map
            (fun f => f.bind (valEnv σ)) = cd.args.map (Ty.subst ts []) := by
        simp only [List.map_map]
        refine List.map_congr_left fun a ha => ?_
        exact substTyValues_fieldType (hw a ha) ts hσge
      rw [hfields] at hvs'
      have ha' := ha.sameTypes hR.types
      have hcon : HasTypeVQ P B StoreTy.empty Q C Γ Φ
          (.con c ts (recordFields positions.length positions vs (.const .unit)))
          (.data cd.data ts) :=
        .V_Con (hR.cons ▸ hc) hn (hk.sameTypes hR.types) hw hvs' ⟨ha'.wf.1, ha'.sorted.1, ha'.declared.1⟩
      have ha'' := (FullShiftMap.outer Γ as).values.annotation ha'
      rw [shiftV_refined] at ha''
      have hcon' : HasTypeVQ P B StoreTy.empty Q C (bindParams Γ as) (liftMany as.length Φ)
          (.con c (shiftTs as.length ts)
            (recordFields positions.length positions (boundVars as.length) (.const .unit)))
          (Ty.data cd.data (shiftTs as.length ts)) :=
        .V_Con (hR.cons ▸ hc) (by simp [shiftTs, hn]) (hk.sameTypes hR.types |>.shift _ _) hw
          (hvals.core hR hA (ShiftMap.outer Γ as))
          ⟨by simpa [Ty.shiftV, shiftVTys_eq_map, shiftTs] using ha''.wf.1,
            by simpa [Ty.shiftV, shiftVTys_eq_map, shiftTs] using ha''.sorted.1,
            by simpa [Ty.shiftV, shiftVTys_eq_map, shiftTs] using ha''.declared.1⟩
      have hcon'v := hcon'.observation (a := Ty.data cd.data (shiftTs as.length ts)) (sort := .data)
        (by simp [Ty.HasSort, Ty.sort?])
      obtain ⟨u, hu, hus⟩ := hcon'v
      have hboundTerm : u = .dataValue c (Val.toTermSlots
          (recordFields positions.length positions (boundVars as.length) (.const .unit))) := by
        have h1 : (Val.con c (shiftTs as.length ts)
            (recordFields positions.length positions (boundVars as.length)
              (.const .unit))).toTerm? = some u := hu
        simpa [Val.toTerm?] using h1.symm
      subst hboundTerm
      have hsucc : termBind? (valEnv σ).values
          (.dataValue c (Val.toTermSlots
            (recordFields positions.length positions (boundVars as.length) (.const .unit)))) =
          some (termBind (valEnv σ).values
            (.dataValue c (Val.toTermSlots
              (recordFields positions.length positions (boundVars as.length) (.const .unit))))) := by
        obtain ⟨u2, hu2, _⟩ := Term.hasSort_bind hus _ ht.values ht.references
        simp only [hu2, termBind, Option.getD_some]
      have hterm : termBind (valEnv σ).values
          (.dataValue c (Val.toTermSlots
            (recordFields positions.length positions (boundVars as.length) (.const .unit)))) =
          .dataValue c (Val.toTermSlots
            (recordFields positions.length positions vs (.const .unit))) := by
        rw [termBind_dataValue, ← Val.toTermSlots_subst, substList_eq_map, hmapR]
      have hent' := ht.entails hent
      rw [predBind_open_of_some _ _ _ _ hsucc, hterm] at hent'
      have hpred : Pred.open (predBind (upValues (valEnv σ).values)
            (liftRef as.length (rd.refinement c)))
            (.dataValue c (Val.toTermSlots
              (recordFields positions.length positions vs (.const .unit)))) =
          Pred.open (rd.refinement c)
            (.dataValue c (Val.toTermSlots
              (recordFields positions.length positions vs (.const .unit)))) := by
        simp only [Pred.open, liftRef, predBind_comp]
        congr 1
        funext i
        cases i with
        | zero => rfl
        | succ i =>
          rw [show i + 1 + as.length = (i + as.length) + 1 by omega]
          simp [hσge, Val.toTerm?, termBind?, upValues, termBind, valEnv]
      rw [hpred] at hent'
      exact .V_Refine (sort := .data) hcon (by simp [Ty.HasSort, Ty.sort?]) (by simp [Val.toTerm?])
        ha'.sorted.2 ha'.wf.2.1 hent' ha'.declared.1 ha'.declared.2
    | .E_List (a := aelem) (as := as) ha hargs hvals =>
      simp only [Expr.fieldValueOf?, Option.map_eq_some_iff] at hv
      obtain ⟨vs, hvs, rfl⟩ := hv
      have hcore := HasTypesQ.coreValues hargs hR hA (Exprs.fieldValues_of_elementValues hvs)
      have hklen : vs.length = as.length := hcore.length
      let σ : Nat → Val := fun i => vs.reverse[i]?.getD (.var (i - as.length))
      have hσbound : ∀ (i : Nat) (a : Ty) (v : Val), i < as.length →
          as[as.length - 1 - i]? = some a → vs[as.length - 1 - i]? = some v → σ i = v := by
        intro i a v hi ha hv'
        have h1 : vs.reverse[i]? = some v := by
          rw [List.getElem?_reverse (by omega : i < vs.length), hklen]
          exact hv'
        show vs.reverse[i]?.getD (.var (i - as.length)) = v
        simp [h1]
      have hσge : ∀ i, σ (i + as.length) = .var i := by
        intro i
        have h1 : vs.reverse[i + as.length]? = none :=
          List.getElem?_eq_none_iff.mpr (by simp only [List.length_reverse, hklen]; omega)
        show vs.reverse[i + as.length]?.getD (.var (i + as.length - as.length)) = .var i
        simp [h1]
      have ht := transport_bindValues hcore hklen hσbound hσge
      have hti := typedImages_bindValues hcore hklen hσbound hσge
      have hmap : (boundVars as.length).map (fun w => w.subst σ LocalRef.bound) = vs :=
        boundVars_map_subst hklen hσbound
      have hvs' := valsTys_core_of_bind hR hA ht hti hσbound hσge hklen hcore hvals
        (fun w hw => by
          obtain ⟨i, hi, rfl⟩ := mem_boundVars hw
          exact Or.inl ⟨i, hi, rfl⟩) hmap
      have hfields : (List.replicate as.length (aelem.shiftV as.length 0)).map
            (fun f => f.bind (valEnv σ)) = List.replicate as.length aelem.norm := by
        simp only [List.map_replicate]
        exact congrArg (List.replicate _) (substTyValues_shiftV_of_ge hσge)
      rw [hfields] at hvs'
      have ha' := ha.sameTypes hR.types
      have heach : HasTypeEachQ P B StoreTy.empty Q C Γ Φ vs aelem :=
        HasTypeVsQ.each_of_replicate_norm hvs' ha'.wf ha'.sorted ha'.declared
      exact .V_List heach ha'.wf ha'.sorted ha'.declared
    | .E_ListRefined (a := aelem) (as := as) (q := q) ha hargs hvals hent =>
      simp only [Expr.fieldValueOf?, Option.map_eq_some_iff] at hv
      obtain ⟨vs, hvs, rfl⟩ := hv
      have hcore := HasTypesQ.coreValues hargs hR hA (Exprs.fieldValues_of_elementValues hvs)
      have hklen : vs.length = as.length := hcore.length
      let σ : Nat → Val := fun i => vs.reverse[i]?.getD (.var (i - as.length))
      have hσbound : ∀ (i : Nat) (a : Ty) (v : Val), i < as.length →
          as[as.length - 1 - i]? = some a → vs[as.length - 1 - i]? = some v → σ i = v := by
        intro i a v hi ha hv'
        have h1 : vs.reverse[i]? = some v := by
          rw [List.getElem?_reverse (by omega : i < vs.length), hklen]
          exact hv'
        show vs.reverse[i]?.getD (.var (i - as.length)) = v
        simp [h1]
      have hσge : ∀ i, σ (i + as.length) = .var i := by
        intro i
        have h1 : vs.reverse[i + as.length]? = none :=
          List.getElem?_eq_none_iff.mpr (by simp only [List.length_reverse, hklen]; omega)
        show vs.reverse[i + as.length]?.getD (.var (i + as.length - as.length)) = .var i
        simp [h1]
      have ht := transport_bindValues hcore hklen hσbound hσge
      have hti := typedImages_bindValues hcore hklen hσbound hσge
      have hmap : (boundVars as.length).map (fun w => w.subst σ LocalRef.bound) = vs :=
        boundVars_map_subst hklen hσbound
      have hvs' := valsTys_core_of_bind hR hA ht hti hσbound hσge hklen hcore hvals
        (fun w hw => by
          obtain ⟨i, hi, rfl⟩ := mem_boundVars hw
          exact Or.inl ⟨i, hi, rfl⟩) hmap
      have hfields : (List.replicate as.length (aelem.shiftV as.length 0)).map
            (fun f => f.bind (valEnv σ)) = List.replicate as.length aelem.norm := by
        simp only [List.map_replicate]
        exact congrArg (List.replicate _) (substTyValues_shiftV_of_ge hσge)
      rw [hfields] at hvs'
      have ha' := ha.sameTypes hR.types
      have heach : HasTypeEachQ P B StoreTy.empty Q C Γ Φ vs aelem :=
        HasTypeVsQ.each_of_replicate_norm hvs' ha'.wf.1 ha'.sorted.1 ha'.declared.1
      have hlist : HasTypeVQ P B StoreTy.empty Q C Γ Φ (.list vs) (.list aelem) :=
        .V_List heach ha'.wf.1 ha'.sorted.1 ha'.declared.1
      have hlist' : HasTypeVQ P B StoreTy.empty Q C (bindParams Γ as) (liftMany as.length Φ)
          (.list (boundVars as.length)) ((Ty.list aelem).shiftV as.length 0) := by
        have heach' : HasTypeEachQ P B StoreTy.empty Q C (bindParams Γ as) (liftMany as.length Φ)
            (boundVars as.length) (aelem.shiftV as.length 0) :=
          (hvals.each hR hA (ShiftMap.outer Γ as))
        have ha'' := (FullShiftMap.outer Γ as).values.annotation ha'
        rw [shiftV_refined] at ha''
        exact .V_List heach' ha''.wf.1 ha''.sorted.1 ha''.declared.1
      have hsucc : termBind? (valEnv σ).values
          (.listValue (Val.toTermSlots (boundVars as.length))) =
          some (termBind (valEnv σ).values (.listValue (Val.toTermSlots (boundVars as.length)))) := by
        obtain ⟨u2, hu2, hus2⟩ := hlist'.observation (sort := .list) (a := (Ty.list aelem).shiftV as.length 0)
          (by simp [Ty.HasSort, Ty.sort?, Ty.shiftV])
        have hboundTerm : u2 = .listValue (Val.toTermSlots (boundVars as.length)) := by
          simpa [Val.toTerm?] using hu2.symm
        subst hboundTerm
        obtain ⟨u3, hu3, _⟩ := Term.hasSort_bind hus2 _ ht.values ht.references
        simp only [hu3, termBind, Option.getD_some]
      have hterm : termBind (valEnv σ).values
          (.listValue (Val.toTermSlots (boundVars as.length))) =
          .listValue (Val.toTermSlots vs) := by
        rw [termBind_listValue, ← Val.toTermSlots_subst, substList_eq_map, hmap]
      have hent' := ht.entails hent
      rw [predBind_open_of_some _ _ _ _ hsucc, hterm] at hent'
      have hpred : Pred.open (predBind (upValues (valEnv σ).values) (liftRef as.length q))
            (.listValue (Val.toTermSlots vs)) =
          Pred.open q (.listValue (Val.toTermSlots vs)) := by
        simp only [Pred.open, liftRef, predBind_comp]
        congr 1
        funext i
        cases i with
        | zero => rfl
        | succ i =>
          rw [show i + 1 + as.length = (i + as.length) + 1 by omega]
          simp [hσge, Val.toTerm?, termBind?, upValues, termBind, valEnv]
      rw [hpred] at hent'
      exact .V_Refine (sort := .list) hlist (by simp [Ty.HasSort, Ty.sort?]) (by simp [Val.toTerm?])
        ha'.sorted.2 ha'.wf.2.1 hent' ha'.declared.1 ha'.declared.2
    | .E_BuilderOp .. => cases hv
    | .E_Const .. => cases hv
    | .E_Fun .. => cases hv
    | .E_FunDicts .. => cases hv
    | .E_MethName .. => cases hv
    | .E_Prim .. => cases hv
    | .E_Raise .. => cases hv
    | .E_HandleFail .. => cases hv
    | .E_Op .. => cases hv
    | .E_OpDicts .. => cases hv
    | .E_DictValueDep (e := e0) hsig .. =>
      cases e0 <;> simp [dictValueSig, Expr.fieldValueOf?] at hsig hv
    | .E_ExternalName .. => exact absurd hv (by simp [Expr.fieldValueOf?])
    | .E_ConValue .. => cases hv
    | .E_Block .. => cases hv
    | .E_RecordUpdate .. => cases hv
    | .E_RecordUpdateRefined .. => cases hv
    | .E_CallDirect .. => cases hv
    | .E_CallDirectValues .. => cases hv
    | .E_PredicateCall .. => cases hv
    | .E_PredicateProject .. => cases hv
    | .E_CallExternal .. => cases hv
    | .E_CallExternalValues .. => cases hv
    | .E_Call .. => cases hv
    | .E_PipeConCall .. => cases hv
    | .E_PipeConValue .. => cases hv
    | .E_PipeCallDirect .. => cases hv
    | .E_PipeCall .. => cases hv
    | .E_PipeApplyDirect .. => cases hv
    | .E_PipeApply .. => cases hv
    | .E_PartialCallDirect .. => cases hv
    | .E_PartialCall .. => cases hv
    | .E_PartialCallDirectDep .. => cases hv
    | .E_PartialCallDep .. => cases hv
    | .E_PartialCon .. => cases hv
    | .E_Binary .. => cases hv
    | .E_Neg .. => cases hv
    | .E_Not .. => cases hv
    | .E_And .. => cases hv
    | .E_Or .. => cases hv
    | .E_ListSpread .. => cases hv
    | .E_Interpolation .. => cases hv
    | .E_Lam .. => cases hv
    | .E_If .. => cases hv
    | .E_ElseIf .. => cases hv
    | .E_IfOnly .. => cases hv
    | .E_IfOnlyFacts .. => cases hv
    | .E_Match .. => cases hv
    | .E_ReturnTail .. => cases hv
    | .E_ReturnOther .. => cases hv
    | .E_TryResult .. => cases hv
    | .E_TryOption .. => cases hv
    | .E_TryResultDie .. => cases hv
    | .E_TryResultDieMessage .. => cases hv
    | .E_TryOptionDie .. => cases hv
    | .E_TryOptionDieMessage .. => cases hv
    | .E_With .. => cases hv
    | .E_Lazy .. => cases hv
    | .E_Handle .. => cases hv
    | .E_Resume .. => cases hv
  termination_by structural h

  theorem HasTypesQ.coreValues {D B op Q Δ C Γ Φ R es as ε}
      (h : HasTypesQ D B op Q Δ C Γ Φ R es as ε) (hR : D.Realizes P)
      (hA : Builtins.ValueAssumptions P B) {vs : List Val} (hv : es.fieldValues? = some vs) :
      HasTypeVsQ P B StoreTy.empty Q C Γ Φ vs as := by
    match h, hv with
    | .nil, hv =>
      simp only [Exprs.fieldValues?, Option.some.injEq] at hv
      subst hv
      exact .nil
    | .cons (e := e) (es := es) he hes, hv =>
      cases hev : e.fieldValueOf? with
      | none => simp [Exprs.fieldValues?, hev] at hv
      | some v =>
        cases hr : es.fieldValues? with
        | none => simp [Exprs.fieldValues?, hev, hr] at hv
        | some rest =>
          simp only [Exprs.fieldValues?, hev, hr, Option.bind_eq_bind, Option.bind_some,
            Option.pure_def, Option.some.injEq] at hv
          subst hv
          exact .cons (HasTypeQ.coreValue he hR hA hev) (HasTypesQ.coreValues hes hR hA hr)
  termination_by structural h
end

/-- 計算の列を全て束縛し、束縛した変数の文脈で本体を型付ける。 -/
theorem sequence_typed {Ψ Γ Φ R L ms as body b ε} (hA : Builtins.ValueAssumptions P B) (hw : Ψ.WF)
    (h : CompsTy P B Ψ Q C Γ Φ R L ms as ε)
    (hb : HasTypeCQ P B Ψ Q C (bindParams Γ as) (liftMany as.length Φ) (R.map (Ty.shiftV as.length 0)) body
      (b.shiftV as.length 0) (Eff.shiftV as.length 0 ε) (localExtend as.length L))
    (hd : Ty.Declared P C Γ b) :
    HasTypeCQ P B Ψ Q C Γ Φ R (letChain 0 ms body) b ε L := by
  have hh := letChain_typed hA hw ms [] as body b ε h (by simpa only [List.nil_append, List.length_nil,
    Nat.zero_add] using hb) hd
  have hR : R.map (Ty.shiftV 0 0) = R := by cases R <;> simp [Ty.shiftV_zero]
  have hl : liftMany 0 Φ = Φ := rfl
  simpa only [bindParams_nil, List.length_nil, hl, Ty.shiftV_zero, Eff.shiftV_zero, hR,
    Refinement.localExtend] using hh

theorem _root_.Benitoite.Release.Refinement.Ty.Annotation.fn_result {Γ ns ps r e}
    (h : Ty.Annotation P C Γ (.fn ns ps r e)) : Ty.Annotation P C Γ r :=
  ⟨h.wf.2.2.1, h.sorted.2.1, h.declared.2.1⟩

theorem ShiftMap.self (Γ : Ctx) : ShiftMap 0 0 Γ Γ :=
  ⟨by simp, fun i a hi _ => by simpa [shiftIndex, Ty.shiftV_zero] using hi⟩

/-- 束縛した変数の文脈で外側の文脈の型の注釈を読む。 -/
theorem _root_.Benitoite.Release.Refinement.Ty.Annotation.under {Γ a} (h : Ty.Annotation P C Γ a) (as : List Ty) :
    Ty.Annotation P C (bindParams Γ as) (a.shiftV as.length 0) :=
  (FullShiftMap.outer Γ as).values.annotation h


end Benitoite.Release.Refinement.Surface
