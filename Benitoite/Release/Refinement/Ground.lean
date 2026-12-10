import Benitoite.Release.Refinement.Admissible

/-!
# 実引数と応答の閉性

型・行・範囲・値の自由変数を構文で検査する。場所番号と名目IDは束縛変数ではない。
-/
namespace Benitoite.Release.Refinement

private def localBound (n : Nat) : LocalRef → Prop
  | .bound i => i < n
  | .loc _ => True
private def builderBound (nr nt n : Nat) : BuilderKind → Prop
  | .list a => a.WF nr nt n
  | _ => True

mutual
  def Val.ClosedAt (nt nv : Nat) (v : Val) (nr : Nat := 0) : Prop :=
    match v with
    | .var i => i < nv
    | .const _ | .loc _ | .bytesV _ | .checked _ | .pathBases _ | .scopePattern _ | .atError _ => True
    | .checkedAt _ _ _ req => match req with | none => True | some v => v.ClosedAt 0 0
    | .fnRef _ ts es rs => (∀ a ∈ ts, a.WF nr nt nv) ∧
        (∀ e ∈ es, Eff.WF nr nt nv e ∧ e.Canonical) ∧ (∀ ix ∈ rs, ix.WF nr ∧ ∀ r, ix = .fixed r → r.WF)
    | .prim _ ts es rs => (∀ a ∈ ts, a.WF nr nt nv) ∧
        (∀ e ∈ es, Eff.WF nr nt nv e ∧ e.Canonical) ∧ (∀ ix ∈ rs, ix.WF nr ∧ ∀ r, ix = .fixed r → r.WF)
    | .externalRef _ ts | .externalHandle _ ts => ∀ a ∈ ts, a.WF nr nt nv
    | .lam ns ps body => NamesWF ns ps ∧ (∀ a ∈ ps, a.WF nr nt nv) ∧
        Comp.ClosedAt nt (nv + ps.length) body nr
    | .dependentLam t body => Tel.WF nr nt nv t ∧ Comp.ClosedAt nt (nv + telBinders t) body nr
    | .closure t q => Tel.WF 0 0 0 t ∧ Closure.ClosedAt (telBinders t) q
    | .con _ ts vs => (∀ a ∈ ts, a.WF nr nt nv) ∧ Val.ClosedList nt nv vs nr
    | .dict _ ts vs rs => (∀ a ∈ ts, a.WF nr nt nv) ∧ Val.ClosedList nt nv vs nr ∧
        (∀ ix ∈ rs, ix.WF nr ∧ ∀ r, ix = .fixed r → r.WF)
    | .list vs | .setV vs => Val.ClosedList nt nv vs nr
    | .op _ ts rs => (∀ a ∈ ts, a.WF nr nt nv) ∧ (∀ ix ∈ rs, ix.WF nr ∧ ∀ r, ix = .fixed r → r.WF)
    | .raise a e => a.WF nr nt nv ∧ e.WF nr nt nv
    | .mapV ks vs => Val.ClosedList nt nv ks nr ∧ Val.ClosedList nt nv vs nr
    | .super v _ => v.ClosedAt nt nv nr
    | .checkedRequest _ req => req.ClosedAt 0 0
  def Val.ClosedList (nt nv : Nat) (vs : List Val) (nr : Nat := 0) : Prop :=
    match vs with
    | [] => True
    | v :: vs => v.ClosedAt nt nv nr ∧ Val.ClosedList nt nv vs nr
  def Comp.ClosedAt (nt nv : Nat) (m : Comp) (nr : Nat := 0) : Prop :=
    match m with
    | .builderLet b m => builderBound nr nt nv b ∧ m.ClosedAt nt (nv+1) nr
    | .builderOp b _ r vs => builderBound nr nt nv b ∧ localBound nv r ∧ Val.ClosedList nt nv vs nr
    | .ret v | .escape v => v.ClosedAt nt nv nr
    | .letIn m n => m.ClosedAt nt nv nr ∧ n.ClosedAt nt (nv+1) nr
    | .app v vs => v.ClosedAt nt nv nr ∧ Val.ClosedList nt nv vs nr
    | .ite v m n => v.ClosedAt nt nv nr ∧ m.ClosedAt nt nv nr ∧ n.ClosedAt nt nv nr
    | .match v arms => v.ClosedAt nt nv nr ∧ Arm.ClosedList nt nv arms nr
    | .lazyC m => m.ClosedAt nt nv nr
    | .use v m => v.ClosedAt nt nv nr ∧ m.ClosedAt nt nv nr
    | .handle m cs => m.ClosedAt nt nv nr ∧ Clause.ClosedList nt nv cs nr
    | .resume k v => k.ClosedAt nt nv nr ∧ v.ClosedAt nt nv nr
    | .meth v _ ts es vs rs => v.ClosedAt nt nv nr ∧ (∀ a ∈ ts, a.WF nr nt nv) ∧
        (∀ e ∈ es, Eff.WF nr nt nv e ∧ e.Canonical) ∧ Val.ClosedList nt nv vs nr ∧
        (∀ ix ∈ rs, ix.WF nr ∧ ∀ r, ix = .fixed r → r.WF)
    | .issuePathBases _ => True
    | .checkAt _ _ shape bases p v ix => shape.errorType.WF nr nt nv ∧ ix.WF nr ∧
        (match bases with | none => True | some b => b.ClosedAt nt nv nr) ∧
        p.ClosedAt nt nv nr ∧ v.ClosedAt nt nv nr
    | .externalCall _ ts vs => (∀ a ∈ ts, a.WF nr nt nv) ∧ Val.ClosedList nt nv vs nr
  def Arm.ClosedList (nt nv : Nat) (arms : List Arm) (nr : Nat := 0) : Prop :=
    match arms with
    | [] => True
    | .mk alts guard body :: arms =>
        (match guard with | none => True | some g => g.ClosedAt nt (nv + Benitoite.Release.Arm.bindersOf alts) nr) ∧
        body.ClosedAt nt (nv + Benitoite.Release.Arm.bindersOf alts) nr ∧ Arm.ClosedList nt nv arms nr
  def Clause.ClosedList (nt nv : Nat) (cs : List Clause) (nr : Nat := 0) : Prop :=
    match cs with
    | [] => True
    | .mk _ arity ntys body nranges :: cs => body.ClosedAt (nt+ntys) (nv+arity+1) (nr+nranges) ∧ Clause.ClosedList nt nv cs nr
    | .fail e body :: cs => e.WF nr nt nv ∧ body.ClosedAt (nt+1) (nv+2) nr ∧ Clause.ClosedList nt nv cs nr
  def Capture.Closed : Capture → Prop
    | .mk vs => captureSlotsClosed vs
  def captureSlotsClosed : List (Option Val) → Prop
    | [] => True
    | none :: vs => captureSlotsClosed vs
    | some v :: vs => v.ClosedAt 0 0 ∧ captureSlotsClosed vs
  def Closure.ClosedAt (inputs : Nat) : Closure → Prop
    | .mk cap m => cap.Closed ∧ m.ClosedAt 0 (cap.values.length + inputs)
end

def Val.Ground (v : Val) : Prop := v.ClosedAt 0 0

end Benitoite.Release.Refinement
