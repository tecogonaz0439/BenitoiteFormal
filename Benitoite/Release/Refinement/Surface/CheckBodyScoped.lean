import Benitoite.Release.Refinement.Surface.CheckDeclarationBase
import Benitoite.Release.Refinement.Surface.CheckSource
import Benitoite.Release.Refinement.Surface.Scoped

/-!
# 本体の有効範囲の有限検査

表層の本体の有効範囲（`Block.Scoped`。範囲パラメータ nr・型パラメータ nt・エフェクト変数 ne・値の変数 nv の上限）を
構文に沿って有限に検査し、本体の原子の支持（`CheckSource.BlockSupport`）の下で健全であることを示す
（設計書 01-12「Elaborated surface syntax and surface typing」、07-04「Correspondence with 01-12」）。正規名の準備が、関数と実装の
メソッドの本体に使う。辞書付きの名前の仮引数の列は依存列として読む（`scopedParamTypes`）。
-/
noncomputable section

namespace Benitoite.Release.Refinement.Surface.CheckBodyScoped
open CheckSource CheckArguments CheckAdmissible

/-- 型注釈の四名前空間の上限。 -/
def ty (q : CheckFormation.Input) (nr nt ne nv : Nat) (a : Ty) : Bool :=
  CheckDeclarations.typeScopedCheck q nr nt ne nv a

/-- エフェクトの行の四名前空間の上限。 -/
def eff (q : CheckFormation.Input) (nr nt ne nv : Nat) (e : Eff) : Bool :=
  CheckFormation.wfEff q nr nt nv e && rowsEffCheck q.atoms ne e && OpenRangeFormationCheck.eff q.atoms nr e

def tys (q : CheckFormation.Input) (nr nt ne nv : Nat) (ts : List Ty) : Bool := ts.all (ty q nr nt ne nv)

def effs (q : CheckFormation.Input) (nr nt ne nv : Nat) (es : List Eff) : Bool := es.all (eff q nr nt ne nv)

/-- 依存列として読む仮引数の型の列。i 番目の型を、先行する i 個の仮引数を加えた上限で読む。 -/
def params (q : CheckFormation.Input) (nr nt ne : Nat) : Nat → List Ty → Bool
  | _, [] => true
  | nv, a :: as => ty q nr nt ne nv a && params q nr nt ne (nv + 1) as

/-- 頭の範囲の実引数。 -/
def ix (nr : Nat) : RangeIx → Bool
  | .fixed r => decide (r.WF ∧ r.Canonical)
  | .rvar i => decide (i < nr)

def ixs (nr : Nat) (rs : List RangeIx) : Bool := rs.all (ix nr)

/-- 辞書付きの名前の値化の結果の型と潜在効果。先行する引数を参照する列だけを検査する（`dictValueScoped`）。 -/
def dictValue (q : CheckFormation.Input) (nr nt ne nv : Nat) (names : List String) (ps : List Ty) (r : Ty) (e : Eff) :
    Bool :=
  paramsIndependent ps 0 || ty q nr nt ne nv (Ty.dependentFn (signatureTel names ps r e))

def builder (q : CheckFormation.Input) (nr nt ne nv : Nat) : BuilderKind → Bool
  | .list a => ty q nr nt ne nv a
  | .string | .bytes => true

mutual
  def dict (q : CheckFormation.Input) (nr nt ne nv : Nat) : DictEv → Bool
    | .impl _ ts ds xs => tys q nr nt ne nv ts && (dicts q nr nt ne nv ds && ixs nr xs)
    | .local j => decide (j < nv)
    | .clause s i depth => decide (depth + s.slot i < nv)
    | .super d _ => dict q nr nt ne nv d
  def dicts (q : CheckFormation.Input) (nr nt ne nv : Nat) : List DictEv → Bool
    | [] => true
    | d :: ds => dict q nr nt ne nv d && dicts q nr nt ne nv ds
end

mutual
  def expr (q : CheckFormation.Input) (nr nt ne nv : Nat) : Expr → Bool
    | .local i => decide (i < nv)
    | .builderOp _ i args k => decide (i < nv) && builder q nr nt ne nv k && exprs q nr nt ne nv args
    | .constE _ body => expr q nr nt ne nv body
    | .funName _ ts es rs => tys q nr nt ne nv ts && effs q nr nt ne nv es && ixs nr rs
    | .primName _ ts es rs => tys q nr nt ne nv ts && effs q nr nt ne nv es && ixs nr rs
    | .funDicts _ ts es ds names ps rt et rs => tys q nr nt ne nv ts && effs q nr nt ne nv es &&
        dicts q nr nt ne nv ds && decide (NamesWF names ps) && params q nr nt ne nv ps && ixs nr rs &&
        dictValue q nr nt ne nv names ps rt et
    | .methName d _ ss es us names ps rt et rs => dict q nr nt ne nv d && tys q nr nt ne nv ss &&
        effs q nr nt ne nv es && dicts q nr nt ne nv us && decide (NamesWF names ps) &&
        params q nr nt ne nv ps && ixs nr rs && dictValue q nr nt ne nv names ps rt et
    | .nullCon _ ts => tys q nr nt ne nv ts
    | .externalName _ ts => tys q nr nt ne nv ts
    | .opName _ ts rs => tys q nr nt ne nv ts && ixs nr rs
    | .opDicts _ ts ds names ps rt et rs => tys q nr nt ne nv ts && dicts q nr nt ne nv ds &&
        decide (NamesWF names ps) && params q nr nt ne nv ps && ixs nr rs && dictValue q nr nt ne nv names ps rt et
    | .raise t e => ty q nr nt ne nv t && ty q nr nt ne nv e
    | .handleFail e _ body clause => ty q nr nt ne nv e && block q nr nt ne nv body &&
        block q nr (nt + 1) ne (nv + 2) clause
    | .conValue _ ts names ps => tys q nr nt ne nv ts && decide (NamesWF names ps) && tys q nr nt ne nv ps
    | .literal _ | .negInt _ | .negFloat _ | .negDecimal _ _ | .negInteger8 _ | .negInteger16 _
    | .negInteger32 _ | .negFloat32 _ | .unit => true
    | .paren e => expr q nr nt ne nv e
    | .block body => block q nr nt ne nv body
    | .record _ ts _ es => tys q nr nt ne nv ts && exprs q nr nt ne nv es
    | .conCall _ ts es => tys q nr nt ne nv ts && exprs q nr nt ne nv es
    | .recordUpdate _ ts _ _ base es => tys q nr nt ne nv ts && expr q nr nt ne nv base && exprs q nr nt ne nv es
    | .call f _ _ es => expr q nr nt ne nv f && exprs q nr nt ne nv es
    | .pipe lhs rhs => expr q nr nt ne nv lhs && expr q nr nt ne nv rhs
    | .partialCall f names args ret eff' => expr q nr nt ne nv f && holes q nr nt ne nv (some 0) args &&
        ty q nr nt ne nv (Ty.dependentFn (signatureTel (args.holeNames names) args.holeTypes ret eff'))
    | .partialCon _ ts args => tys q nr nt ne nv ts && holes q nr nt ne nv (some 0) args
    | .binary _ t lhs rhs => ty q nr nt ne nv t && expr q nr nt ne nv lhs && expr q nr nt ne nv rhs
    | .and lhs rhs => expr q nr nt ne nv lhs && expr q nr nt ne nv rhs
    | .or lhs rhs => expr q nr nt ne nv lhs && expr q nr nt ne nv rhs
    | .neg _ e => expr q nr nt ne nv e
    | .not e => expr q nr nt ne nv e
    | .list _ es => exprs q nr nt ne nv es
    | .listSpread _ f before s after => expr q nr nt ne nv f && exprs q nr nt ne nv before &&
        expr q nr nt ne nv s && exprs q nr nt ne nv after
    | .interpolation _ es fs => exprs q nr nt ne nv es && exprs q nr nt ne nv fs
    | .lam names ps r e body => decide (NamesWF names ps) &&
        (if lambdaIndependent ps r e then tys q nr nt ne nv (outerParams ps 0)
         else ty q nr nt ne nv (Ty.dependentFn (signatureTel names ps r e))) &&
        block q nr nt ne (nv + ps.length) body
    | .ite c yes no => expr q nr nt ne nv c && block q nr nt ne nv yes && block q nr nt ne nv no
    | .elseIf c yes no => expr q nr nt ne nv c && block q nr nt ne nv yes && expr q nr nt ne nv no
    | .ifOnly c yes => expr q nr nt ne nv c && block q nr nt ne nv yes
    | .matchE _ e xs => expr q nr nt ne nv e && arms q nr nt ne (nv + 1) xs
    | .returnE _ e => expr q nr nt ne nv e
    | .tryResult ts _ _ e => tys q nr nt ne nv ts && expr q nr nt ne nv e
    | .tryOption ts _ _ e => tys q nr nt ne nv ts && expr q nr nt ne nv e
    | .tryResultDie t _ _ d _ _ e message => ty q nr nt ne nv t && dict q nr nt ne nv d &&
        expr q nr nt ne nv e && (match message with | none => true | some m => expr q nr nt ne nv m)
    | .tryOptionDie t _ _ _ e message => ty q nr nt ne nv t && expr q nr nt ne nv e &&
        (match message with | none => true | some m => expr q nr nt ne nv m)
    | .withE _ e body => expr q nr nt ne nv e && block q nr nt ne (nv + 1) body
    | .lazyE body => block q nr nt ne nv body
    | .handleE body cs => block q nr nt ne nv body && clauses q nr nt ne nv cs
    | .resume k e => decide (k < nv) && expr q nr nt ne nv e
  def exprs (q : CheckFormation.Input) (nr nt ne nv : Nat) : Exprs → Bool
    | .nil => true
    | .cons e es => expr q nr nt ne nv e && exprs q nr nt ne nv es
  def holes (q : CheckFormation.Input) (nr nt ne nv : Nat) (hs : Option Nat) : HoleArgs → Bool
    | .nil => true
    | .expr _ _ e rest => expr q nr nt ne nv e && holes q nr nt ne nv hs rest
    | .hole _ _ t rest => ty q nr nt ne (hs.elim nv (nv + ·)) t && holes q nr nt ne nv (hs.map (· + 1)) rest
  def arms (q : CheckFormation.Input) (nr nt ne nv : Nat) : Arms → Bool
    | .nil => true
    | .cons alts none body rest =>
        block q nr nt ne (nv + Arm.bindersOf (Alternative.toCoreList alts)) body && arms q nr nt ne nv rest
    | .cons alts (some guard) body rest =>
        expr q nr nt ne (nv + Arm.bindersOf (Alternative.toCoreList alts)) guard &&
          block q nr nt ne (nv + Arm.bindersOf (Alternative.toCoreList alts)) body && arms q nr nt ne nv rest
  def clauses (q : CheckFormation.Input) (nr nt ne nv : Nat) : Clauses → Bool
    | .nil => true
    | .cons _ n ntys body rest ndicts nranges =>
        block q (nr + nranges) (nt + ntys) ne (nv + (ndicts + n) + 1) body && clauses q nr nt ne nv rest
  def block (q : CheckFormation.Input) (nr nt ne nv : Nat) : Block → Bool
    | .builderBind k rest => builder q nr nt ne nv k && block q nr nt ne (nv + 1) rest
    | .empty => true
    | .last e | .lastDiscard e | .lastBind _ _ e | .lastPat _ _ _ e => expr q nr nt ne nv e
    | .bind _ _ e rest => expr q nr nt ne nv e && block q nr nt ne (nv + 1) rest
    | .discard e rest | .seq e rest => expr q nr nt ne nv e && block q nr nt ne nv rest
    | .bindPat _ pat _ e rest => expr q nr nt ne nv e && block q nr nt ne (nv + pat.toCore.binders) rest
end

/-! ## 健全性 -/

theorem ty_sound {q nr nt ne nv a} (ha : a.Support (· ∈ q.atoms)) (h : ty q nr nt ne nv a = true) :
    a.SourceScoped nr nt ne nv :=
  CheckDeclarations.typeScopedCheck_sound ha h

theorem eff_sound {q nr nt ne nv e} (he : e.Support (· ∈ q.atoms)) (h : eff q nr nt ne nv e = true) :
    e.SourceScoped nr nt ne nv := by
  simp only [eff, Bool.and_eq_true] at h
  exact ⟨CheckFormation.wfEff_sound he h.1.1, (rowsEffCheck_spec ne e he).mp h.1.2,
    OpenRangeFormationCheck.eff_sound he h.2⟩

theorem tys_sound {q nr nt ne nv} : ∀ {ts : List Ty}, Ty.SupportList (· ∈ q.atoms) ts →
    tys q nr nt ne nv ts = true → scopedTypes nr nt ne nv ts
  | [], _, _ => trivial
  | _ :: _, hs, h => by
    simp only [tys, List.all_cons, Bool.and_eq_true] at h
    exact ⟨ty_sound hs.1 h.1, tys_sound hs.2 h.2⟩

theorem effs_sound {q nr nt ne nv} : ∀ {es : List Eff}, (∀ e ∈ es, e.Support (· ∈ q.atoms)) →
    effs q nr nt ne nv es = true → scopedRows nr nt ne nv es
  | [], _, _ => trivial
  | e :: _, hs, h => by
    simp only [effs, List.all_cons, Bool.and_eq_true] at h
    exact ⟨eff_sound (hs e (List.mem_cons_self ..)) h.1,
      effs_sound (fun x hx => hs x (List.mem_cons_of_mem _ hx)) h.2⟩

theorem params_sound {q nr nt ne} : ∀ {nv : Nat} {ps : List Ty}, Ty.SupportList (· ∈ q.atoms) ps →
    params q nr nt ne nv ps = true → scopedParamTypes nr nt ne nv ps
  | _, [], _, _ => trivial
  | _, _ :: _, hs, h => by
    simp only [params, Bool.and_eq_true] at h
    exact ⟨ty_sound hs.1 h.1, params_sound hs.2 h.2⟩

theorem ixs_sound {nr} {rs : List RangeIx} (h : ixs nr rs = true) :
    ∀ x ∈ rs, x.WF nr ∧ ∀ r, x = .fixed r → r.WF ∧ r.Canonical := by
  intro x hx
  have hx' := List.all_eq_true.mp h x hx
  cases x with
  | fixed r =>
    simp only [ix, decide_eq_true_eq] at hx'
    exact ⟨hx', fun r' he => by cases he; exact hx'⟩
  | rvar i =>
    simp only [ix, decide_eq_true_eq] at hx'
    exact ⟨hx', fun _ he => by cases he⟩

theorem builder_sound {q nr nt ne nv} {k : BuilderKind} (hs : k.contents.Support (· ∈ q.atoms))
    (h : builder q nr nt ne nv k = true) : k.SourceScoped nr nt ne nv := by
  cases k with
  | list a => exact ty_sound hs h
  | string | bytes => trivial

/-- 外側へ戻した仮引数の列も、元の列と同じ原子の支持を持つ。 -/
theorem outerParams_support {s : Atom → Prop} : ∀ {ps : List Ty} {k : Nat},
    Ty.SupportList s ps → Ty.SupportList s (outerParams ps k)
  | [], _, _ => trivial
  | _ :: _, _, h => ⟨(Ty.support_renameValues_iff _ _ _).mpr h.1, outerParams_support h.2⟩

/-- 依存列の署名は、引数の型・結果の型・潜在効果の支持を持つ。 -/
theorem signatureTel_support {s : Atom → Prop} : ∀ {names : List String} {ps : List Ty} {r : Ty} {e : Eff},
    Ty.SupportList s ps → r.Support s → e.Support s → Tel.Support s (signatureTel names ps r e)
  | [], _, _, _, _, hr, he => ⟨hr, he⟩
  | _ :: _, [], _, _, _, hr, he => ⟨hr, he⟩
  | _ :: _, _ :: _, _, _, hp, hr, he => ⟨hp.1, signatureTel_support hp.2 hr he⟩

theorem dictValue_sound {q : CheckFormation.Input} {nr nt ne nv names ps r e}
    (hp : Ty.SupportList (· ∈ q.atoms) ps) (hr : r.Support (· ∈ q.atoms)) (he : e.Support (· ∈ q.atoms))
    (h : dictValue q nr nt ne nv names ps r e = true) : dictValueScoped nr nt ne nv names ps r e := by
  intro hd
  simp only [dictValue, hd, Bool.false_or] at h
  exact ty_sound (signatureTel_support hp hr he) h

theorem holeTypes_support {q : CheckFormation.Input} {B : Builtins} :
    ∀ {args : HoleArgs}, HolesSupport q B args → Ty.SupportList (· ∈ q.atoms) args.holeTypes
  | .nil, _ => trivial
  | .expr _ _ _ rest, h => holeTypes_support (args := rest) h.2
  | .hole _ _ _ rest, h => ⟨h.1, holeTypes_support (args := rest) h.2⟩

mutual
  theorem dict_sound {q : CheckFormation.Input} : ∀ {nr nt ne nv : Nat} {d : DictEv},
      DictSupport q.atoms d → dict q nr nt ne nv d = true → d.Scoped nt ne nv (nr := nr)
    | _, _, _, _, .impl _ _ ds _, hs, h => by
      simp only [dict, Bool.and_eq_true] at h
      exact ⟨tys_sound hs.1 h.1, dicts_sound (ds := ds) hs.2 h.2.1, ixs_sound h.2.2⟩
    | _, _, _, _, .local _, _, h => by
      simpa only [dict, decide_eq_true_eq, DictEv.Scoped] using h
    | _, _, _, _, .clause _ _ _, _, h => by
      simpa only [dict, decide_eq_true_eq, DictEv.Scoped] using h
    | _, _, _, _, .super d _, hs, h => dict_sound (d := d) hs h
  theorem dicts_sound {q : CheckFormation.Input} : ∀ {nr nt ne nv : Nat} {ds : List DictEv},
      DictsSupport q.atoms ds → dicts q nr nt ne nv ds = true → DictEv.ScopedList nt ne nv (nr := nr) ds
    | _, _, _, _, [], _, _ => trivial
    | _, _, _, _, d :: ds, hs, h => by
      simp only [dicts, Bool.and_eq_true] at h
      exact ⟨dict_sound (d := d) hs.1 h.1, dicts_sound (ds := ds) hs.2 h.2⟩
end

mutual
  theorem expr_sound {q : CheckFormation.Input} {B : Builtins} : ∀ {nr nt ne nv : Nat} {e : Expr},
      ExprSupport q B e → expr q nr nt ne nv e = true → e.Scoped nt ne nv (nr := nr)
    | _, _, _, _, .local _, _, h => by simpa only [expr, decide_eq_true_eq, Expr.Scoped] using h
    | _, _, _, _, .builderOp _ _ args _, hs, h => by
      simp only [expr, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨h.1.1, builder_sound hs.1 h.1.2, exprs_sound (es := args) hs.2 h.2⟩
    | _, _, _, _, .constE _ body, hs, h => by
      simp only [expr] at h
      exact expr_sound (e := body) hs.2 h
    | _, _, _, _, .funName _ _ _ _, hs, h => by
      simp only [expr, Bool.and_eq_true] at h
      exact ⟨tys_sound hs.1 h.1.1, effs_sound hs.2.1 h.1.2, ixs_sound h.2⟩
    | _, _, _, _, .primName _ _ _ _, hs, h => by
      simp only [expr, Bool.and_eq_true] at h
      exact ⟨tys_sound hs.1 h.1.1, effs_sound hs.2.1 h.1.2, ixs_sound h.2⟩
    | _, _, _, _, .funDicts _ _ _ ds _ _ _ _ _, hs, h => by
      simp only [expr, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨tys_sound hs.1.1 h.1.1.1.1.1.1, effs_sound hs.1.2.1 h.1.1.1.1.1.2,
        dicts_sound (ds := ds) hs.2.1 h.1.1.1.1.2, h.1.1.1.2, params_sound hs.2.2.1 h.1.1.2, ixs_sound h.1.2,
        dictValue_sound hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2 h.2⟩
    | _, _, _, _, .methName d _ _ _ us _ _ _ _ _, hs, h => by
      simp only [expr, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨dict_sound (d := d) hs.1.1 h.1.1.1.1.1.1.1, tys_sound hs.1.2.1 h.1.1.1.1.1.1.2,
        effs_sound hs.1.2.2 h.1.1.1.1.1.2, dicts_sound (ds := us) hs.2.1 h.1.1.1.1.2, h.1.1.1.2,
        params_sound hs.2.2.1 h.1.1.2, ixs_sound h.1.2, dictValue_sound hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2 h.2⟩
    | _, _, _, _, .nullCon _ _, hs, h => by
      simp only [expr] at h
      exact tys_sound hs h
    | _, _, _, _, .externalName _ _, hs, h => by
      simp only [expr] at h
      exact tys_sound hs h
    | _, _, _, _, .opName _ _ _, hs, h => by
      simp only [expr, Bool.and_eq_true] at h
      exact ⟨tys_sound hs h.1, ixs_sound h.2⟩
    | _, _, _, _, .opDicts _ _ ds _ _ _ _ _, hs, h => by
      simp only [expr, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨tys_sound hs.1 h.1.1.1.1.1, dicts_sound (ds := ds) hs.2.1 h.1.1.1.1.2, h.1.1.1.2,
        params_sound hs.2.2.1 h.1.1.2, ixs_sound h.1.2, dictValue_sound hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2 h.2⟩
    | _, _, _, _, .raise _ _, hs, h => by
      simp only [expr, Bool.and_eq_true] at h
      exact ⟨ty_sound hs.1 h.1, ty_sound hs.2 h.2⟩
    | _, _, _, _, .handleFail _ _ body clause, hs, h => by
      simp only [expr, Bool.and_eq_true] at h
      exact ⟨ty_sound hs.1 h.1.1, block_sound (b := body) hs.2.2.1 h.1.2,
        block_sound (b := clause) hs.2.2.2 h.2⟩
    | _, _, _, _, .conValue _ _ _ _, hs, h => by
      simp only [expr, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨tys_sound hs.1 h.1.1, h.1.2, tys_sound hs.2 h.2⟩
    | _, _, _, _, .literal _, _, _ | _, _, _, _, .negInt _, _, _ | _, _, _, _, .negFloat _, _, _
    | _, _, _, _, .negDecimal _ _, _, _ | _, _, _, _, .negInteger8 _, _, _
    | _, _, _, _, .negInteger16 _, _, _ | _, _, _, _, .negInteger32 _, _, _
    | _, _, _, _, .negFloat32 _, _, _ | _, _, _, _, .unit, _, _ => trivial
    | _, _, _, _, .paren e, hs, h => by
      simp only [expr] at h
      exact expr_sound (e := e) hs h
    | _, _, _, _, .block body, hs, h => by
      simp only [expr] at h
      exact block_sound (b := body) hs h
    | _, _, _, _, .record _ _ _ es, hs, h => by
      simp only [expr, Bool.and_eq_true] at h
      exact ⟨tys_sound hs.1 h.1, exprs_sound (es := es) hs.2 h.2⟩
    | _, _, _, _, .conCall _ _ es, hs, h => by
      simp only [expr, Bool.and_eq_true] at h
      exact ⟨tys_sound hs.1 h.1, exprs_sound (es := es) hs.2 h.2⟩
    | _, _, _, _, .recordUpdate _ _ _ _ base es, hs, h => by
      simp only [expr, Bool.and_eq_true] at h
      exact ⟨tys_sound hs.1 h.1.1, expr_sound (e := base) hs.2.1 h.1.2, exprs_sound (es := es) hs.2.2 h.2⟩
    | _, _, _, _, .call f _ _ es, hs, h => by
      simp only [expr, Bool.and_eq_true] at h
      exact ⟨expr_sound (e := f) hs.1 h.1, exprs_sound (es := es) hs.2 h.2⟩
    | _, _, _, _, .pipe lhs rhs, hs, h => by
      simp only [expr, Bool.and_eq_true] at h
      exact ⟨expr_sound (e := lhs) hs.1 h.1, expr_sound (e := rhs) hs.2 h.2⟩
    | _, _, _, _, .partialCall f _ args _ _, hs, h => by
      simp only [expr, Bool.and_eq_true] at h
      exact ⟨expr_sound (e := f) hs.1 h.1.1, holes_sound (args := args) hs.2.1 h.1.2,
        ty_sound (signatureTel_support (holeTypes_support hs.2.1) hs.2.2.1 hs.2.2.2) h.2⟩
    | _, _, _, _, .partialCon _ _ args, hs, h => by
      simp only [expr, Bool.and_eq_true] at h
      exact ⟨tys_sound hs.1 h.1, holes_sound (args := args) hs.2 h.2⟩
    | _, _, _, _, .binary _ _ lhs rhs, hs, h => by
      simp only [expr, Bool.and_eq_true] at h
      exact ⟨ty_sound hs.1 h.1.1, expr_sound (e := lhs) hs.2.1 h.1.2, expr_sound (e := rhs) hs.2.2 h.2⟩
    | _, _, _, _, .and lhs rhs, hs, h => by
      simp only [expr, Bool.and_eq_true] at h
      exact ⟨expr_sound (e := lhs) hs.1 h.1, expr_sound (e := rhs) hs.2 h.2⟩
    | _, _, _, _, .or lhs rhs, hs, h => by
      simp only [expr, Bool.and_eq_true] at h
      exact ⟨expr_sound (e := lhs) hs.1 h.1, expr_sound (e := rhs) hs.2 h.2⟩
    | _, _, _, _, .neg _ e, hs, h => by
      simp only [expr] at h
      exact expr_sound (e := e) hs.2 h
    | _, _, _, _, .not e, hs, h => by
      simp only [expr] at h
      exact expr_sound (e := e) hs h
    | _, _, _, _, .list _ es, hs, h => by
      simp only [expr] at h
      exact exprs_sound (es := es) hs.2 h
    | _, _, _, _, .listSpread _ f before s after, hs, h => by
      simp only [expr, Bool.and_eq_true] at h
      exact ⟨expr_sound (e := f) hs.2.1 h.1.1.1, exprs_sound (es := before) hs.2.2.1 h.1.1.2,
        expr_sound (e := s) hs.2.2.2.1 h.1.2, exprs_sound (es := after) hs.2.2.2.2 h.2⟩
    | _, _, _, _, .interpolation _ es fs, hs, h => by
      simp only [expr, Bool.and_eq_true] at h
      exact ⟨exprs_sound (es := es) hs.2.1 h.1, exprs_sound (es := fs) hs.2.2 h.2⟩
    | _, _, _, _, .lam names ps r e body, hs, h => by
      simp only [expr, Bool.and_eq_true, decide_eq_true_eq] at h
      refine ⟨h.1.1, ?_, block_sound (b := body) hs.2.2.2 h.2⟩
      have hp := h.1.2
      cases hi : lambdaIndependent ps r e with
      | true =>
        simp only [hi, ite_true] at hp ⊢
        exact tys_sound (outerParams_support hs.1) hp
      | false =>
        simp only [hi, Bool.false_eq_true, ite_false] at hp ⊢
        exact ty_sound (signatureTel_support hs.1 hs.2.1 hs.2.2.1) hp
    | _, _, _, _, .ite c yes no, hs, h => by
      simp only [expr, Bool.and_eq_true] at h
      exact ⟨expr_sound (e := c) hs.1 h.1.1, block_sound (b := yes) hs.2.1 h.1.2, block_sound (b := no) hs.2.2 h.2⟩
    | _, _, _, _, .elseIf c yes no, hs, h => by
      simp only [expr, Bool.and_eq_true] at h
      exact ⟨expr_sound (e := c) hs.1 h.1.1, block_sound (b := yes) hs.2.1 h.1.2, expr_sound (e := no) hs.2.2 h.2⟩
    | _, _, _, _, .ifOnly c yes, hs, h => by
      simp only [expr, Bool.and_eq_true] at h
      exact ⟨expr_sound (e := c) hs.1 h.1, block_sound (b := yes) hs.2 h.2⟩
    | _, _, _, _, .matchE _ e xs, hs, h => by
      simp only [expr, Bool.and_eq_true] at h
      exact ⟨expr_sound (e := e) hs.2.1 h.1, arms_sound (xs := xs) hs.2.2 h.2⟩
    | _, _, _, _, .returnE _ e, hs, h => by
      simp only [expr] at h
      exact expr_sound (e := e) hs.2 h
    | _, _, _, _, .tryResult _ _ _ e, hs, h => by
      simp only [expr, Bool.and_eq_true] at h
      exact ⟨tys_sound hs.1 h.1, expr_sound (e := e) hs.2 h.2⟩
    | _, _, _, _, .tryOption _ _ _ e, hs, h => by
      simp only [expr, Bool.and_eq_true] at h
      exact ⟨tys_sound hs.1 h.1, expr_sound (e := e) hs.2 h.2⟩
    | _, _, _, _, .tryResultDie _ _ _ d _ _ e none, hs, h => by
      simp only [expr, Bool.and_eq_true] at h
      exact ⟨ty_sound hs.1 h.1.1.1, dict_sound (d := d) hs.2.1 h.1.1.2, expr_sound (e := e) hs.2.2.1 h.1.2, trivial⟩
    | _, _, _, _, .tryResultDie _ _ _ d _ _ e (some m), hs, h => by
      simp only [expr, Bool.and_eq_true] at h
      exact ⟨ty_sound hs.1 h.1.1.1, dict_sound (d := d) hs.2.1 h.1.1.2, expr_sound (e := e) hs.2.2.1 h.1.2,
        expr_sound (e := m) hs.2.2.2 h.2⟩
    | _, _, _, _, .tryOptionDie _ _ _ _ e none, hs, h => by
      simp only [expr, Bool.and_eq_true] at h
      exact ⟨ty_sound hs.1 h.1.1, expr_sound (e := e) hs.2.1 h.1.2, trivial⟩
    | _, _, _, _, .tryOptionDie _ _ _ _ e (some m), hs, h => by
      simp only [expr, Bool.and_eq_true] at h
      exact ⟨ty_sound hs.1 h.1.1, expr_sound (e := e) hs.2.1 h.1.2, expr_sound (e := m) hs.2.2 h.2⟩
    | _, _, _, _, .withE _ e body, hs, h => by
      simp only [expr, Bool.and_eq_true] at h
      exact ⟨expr_sound (e := e) hs.1 h.1, block_sound (b := body) hs.2 h.2⟩
    | _, _, _, _, .lazyE body, hs, h => by
      simp only [expr] at h
      exact block_sound (b := body) hs h
    | _, _, _, _, .handleE body cs, hs, h => by
      simp only [expr, Bool.and_eq_true] at h
      exact ⟨block_sound (b := body) hs.1 h.1, clauses_sound (cs := cs) hs.2 h.2⟩
    | _, _, _, _, .resume _ e, hs, h => by
      simp only [expr, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨h.1, expr_sound (e := e) hs h.2⟩
  theorem exprs_sound {q : CheckFormation.Input} {B : Builtins} : ∀ {nr nt ne nv : Nat} {es : Exprs},
      ExprsSupport q B es → exprs q nr nt ne nv es = true → es.Scoped nt ne nv (nr := nr)
    | _, _, _, _, .nil, _, _ => trivial
    | _, _, _, _, .cons e es, hs, h => by
      simp only [exprs, Bool.and_eq_true] at h
      exact ⟨expr_sound (e := e) hs.1 h.1, exprs_sound (es := es) hs.2 h.2⟩
  theorem holes_sound {q : CheckFormation.Input} {B : Builtins} : ∀ {nr nt ne nv : Nat} {hs' : Option Nat}
      {args : HoleArgs}, HolesSupport q B args → holes q nr nt ne nv hs' args = true →
      args.Scoped nt ne nv (nr := nr) (holes := hs')
    | _, _, _, _, _, .nil, _, _ => trivial
    | _, _, _, _, _, .expr _ _ e rest, hs, h => by
      simp only [holes, Bool.and_eq_true] at h
      exact ⟨expr_sound (e := e) hs.1 h.1, holes_sound (args := rest) hs.2 h.2⟩
    | _, _, _, _, _, .hole _ _ _ rest, hs, h => by
      simp only [holes, Bool.and_eq_true] at h
      exact ⟨ty_sound hs.1 h.1, holes_sound (args := rest) hs.2 h.2⟩
  theorem arms_sound {q : CheckFormation.Input} {B : Builtins} : ∀ {nr nt ne nv : Nat} {xs : Arms},
      ArmsSupport q B xs → arms q nr nt ne nv xs = true → xs.Scoped nt ne nv (nr := nr)
    | _, _, _, _, .nil, _, _ => trivial
    | _, _, _, _, .cons _ none body rest, hs, h => by
      simp only [arms, Bool.and_eq_true] at h
      exact ⟨block_sound (b := body) hs.2.1 h.1, arms_sound (xs := rest) hs.2.2 h.2⟩
    | _, _, _, _, .cons _ (some guard) body rest, hs, h => by
      simp only [arms, Bool.and_eq_true] at h
      exact ⟨expr_sound (e := guard) hs.1 h.1.1, block_sound (b := body) hs.2.1 h.1.2,
        arms_sound (xs := rest) hs.2.2 h.2⟩
  theorem clauses_sound {q : CheckFormation.Input} {B : Builtins} : ∀ {nr nt ne nv : Nat} {cs : Clauses},
      ClausesSupport q B cs → clauses q nr nt ne nv cs = true → cs.Scoped nt ne nv (nr := nr)
    | _, _, _, _, .nil, _, _ => trivial
    | _, _, _, _, .cons _ _ _ body rest _ _, hs, h => by
      simp only [clauses, Bool.and_eq_true] at h
      exact ⟨block_sound (b := body) hs.1 h.1, clauses_sound (cs := rest) hs.2 h.2⟩
  theorem block_sound {q : CheckFormation.Input} {B : Builtins} : ∀ {nr nt ne nv : Nat} {b : Block},
      BlockSupport q B b → block q nr nt ne nv b = true → b.Scoped nt ne nv (nr := nr)
    | _, _, _, _, .builderBind _ rest, hs, h => by
      simp only [block, Bool.and_eq_true] at h
      exact ⟨builder_sound hs.1 h.1, block_sound (b := rest) hs.2 h.2⟩
    | _, _, _, _, .empty, _, _ => trivial
    | _, _, _, _, .last e, hs, h => by
      simp only [block] at h
      exact expr_sound (e := e) hs h
    | _, _, _, _, .lastDiscard e, hs, h => by
      simp only [block] at h
      exact expr_sound (e := e) hs h
    | _, _, _, _, .lastBind _ _ e, hs, h => by
      simp only [block] at h
      exact expr_sound (e := e) hs.2 h
    | _, _, _, _, .lastPat _ _ _ e, hs, h => by
      simp only [block] at h
      exact expr_sound (e := e) hs.2 h
    | _, _, _, _, .bind _ _ e rest, hs, h => by
      simp only [block, Bool.and_eq_true] at h
      exact ⟨expr_sound (e := e) hs.2.1 h.1, block_sound (b := rest) hs.2.2 h.2⟩
    | _, _, _, _, .discard e rest, hs, h => by
      simp only [block, Bool.and_eq_true] at h
      exact ⟨expr_sound (e := e) hs.1 h.1, block_sound (b := rest) hs.2 h.2⟩
    | _, _, _, _, .seq e rest, hs, h => by
      simp only [block, Bool.and_eq_true] at h
      exact ⟨expr_sound (e := e) hs.1 h.1, block_sound (b := rest) hs.2 h.2⟩
    | _, _, _, _, .bindPat _ _ _ e rest, hs, h => by
      simp only [block, Bool.and_eq_true] at h
      exact ⟨expr_sound (e := e) hs.2.1 h.1, block_sound (b := rest) hs.2.2 h.2⟩
end

end Benitoite.Release.Refinement.Surface.CheckBodyScoped
