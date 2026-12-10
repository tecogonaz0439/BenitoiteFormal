import Benitoite.Release.Refinement.KindValues

/-! # 型と項の範囲の上限

許容の条件と代入の補題から参照できるよう、構文の述語だけを下層に置く。
-/
namespace Benitoite.Release.Refinement
noncomputable section

/- Eff.WF は Fail の型だけを読むため、効果原子の範囲添字を別に検査する。範囲の添字の上限は `RangeIx.Bound`
（範囲の変数の番号だけを見る）で読み、閉じた範囲の整形式性と正規形は求めない。型の整形式性 `Ty.WF` は
`RangeIx.WF`（閉じた範囲の整形式性と正規形を含む）を読む。 -/
mutual
  def Ty.RangesScoped (nr : Nat) : Ty → Prop
    | .opaque _ ix | .scoped _ _ ix => ix.Bound nr
    | .data _ as | .tapp _ as | .external _ as => rangesScopedTypes nr as
    | .list a | .reference a | .lazy a | .set a | .dict _ a | .refined a _ => a.RangesScoped nr
    | .map a b => a.RangesScoped nr ∧ b.RangesScoped nr
    | .fn _ ps r e => rangesScopedTypes nr ps ∧ r.RangesScoped nr ∧ Eff.RangesScoped nr e
    | .cont a b e => a.RangesScoped nr ∧ b.RangesScoped nr ∧ Eff.RangesScoped nr e
    | .dependentFn t => t.RangesScoped nr
    | _ => True
  def Tel.RangesScoped (nr : Nat) : Tel → Prop
    | .done a e => a.RangesScoped nr ∧ Eff.RangesScoped nr e
    | .param _ a t => a.RangesScoped nr ∧ t.RangesScoped nr
  def Eff.RangesScoped (nr : Nat) : Eff → Prop
    | .mk atoms fs => (∀ name ix, atoms (.name name ix) = true → ix.Bound nr) ∧ rangesScopedTypes nr fs
  def rangesScopedTypes (nr : Nat) : List Ty → Prop
    | [] => True
    | a :: as => a.RangesScoped nr ∧ rangesScopedTypes nr as
end

/-- ビルダの型注釈の範囲の上限。 -/
def BuilderKind.RangesScoped (nr : Nat) : BuilderKind → Prop
  | .list a => a.RangesScoped nr
  | _ => True

mutual
  /-- 行の原子を含めた、値の範囲の添字の上限。正規形は求めない。 -/
  def Val.RangesScoped (nr : Nat) : Val → Prop
    | .fnRef _ ts es rs | .prim _ ts es rs =>
        (∀ a ∈ ts, a.RangesScoped nr) ∧ (∀ e ∈ es, e.RangesScoped nr) ∧ (∀ ix ∈ rs, ix.Bound nr)
    | .lam _ ps body => (∀ a ∈ ps, a.RangesScoped nr) ∧ body.RangesScoped nr
    | .dependentLam t body => t.RangesScoped nr ∧ body.RangesScoped nr
    | .closure t q => t.RangesScoped 0 ∧ q.RangesClosed
    | .con _ ts vs => (∀ a ∈ ts, a.RangesScoped nr) ∧ Val.RangesScopedList nr vs
    | .dict _ ts vs rs => (∀ a ∈ ts, a.RangesScoped nr) ∧ Val.RangesScopedList nr vs ∧ (∀ ix ∈ rs, ix.Bound nr)
    | .list vs | .setV vs => Val.RangesScopedList nr vs
    | .op _ ts rs => (∀ a ∈ ts, a.RangesScoped nr) ∧ (∀ ix ∈ rs, ix.Bound nr)
    | .raise a e => a.RangesScoped nr ∧ e.RangesScoped nr
    | .mapV ks vs => Val.RangesScopedList nr ks ∧ Val.RangesScopedList nr vs
    | .super v _ => v.RangesScoped nr
    | .externalRef _ ts | .externalHandle _ ts => ∀ a ∈ ts, a.RangesScoped nr
    | .checkedAt _ _ _ req => match req with | none => True | some v => v.RangesScoped 0
    | .checkedRequest _ req => req.RangesScoped 0
    /- atError の診断の保存領域は、ClosedAt と範囲写像のどちらも辿らない。 -/
    | .var _ | .const _ | .loc _ | .bytesV _ | .pathBases _ | .scopePattern _ | .atError _ | .checked _ => True
  def Val.RangesScopedList (nr : Nat) : List Val → Prop
    | [] => True
    | v :: vs => v.RangesScoped nr ∧ Val.RangesScopedList nr vs
  /-- 計算の注釈と部分項の範囲の上限。節の下では範囲の束縛を数える。 -/
  def Comp.RangesScoped (nr : Nat) : Comp → Prop
    | .builderLet k m => k.RangesScoped nr ∧ m.RangesScoped nr
    | .builderOp k _ _ vs => k.RangesScoped nr ∧ Val.RangesScopedList nr vs
    | .ret v | .escape v => v.RangesScoped nr
    | .letIn m n => m.RangesScoped nr ∧ n.RangesScoped nr
    | .app v vs => v.RangesScoped nr ∧ Val.RangesScopedList nr vs
    | .ite v m n => v.RangesScoped nr ∧ m.RangesScoped nr ∧ n.RangesScoped nr
    | .match v arms => v.RangesScoped nr ∧ Arm.RangesScopedList nr arms
    | .lazyC m => m.RangesScoped nr
    | .use v m => v.RangesScoped nr ∧ m.RangesScoped nr
    | .handle m cs => m.RangesScoped nr ∧ Clause.RangesScopedList nr cs
    | .resume k v => k.RangesScoped nr ∧ v.RangesScoped nr
    | .externalCall _ ts vs => (∀ a ∈ ts, a.RangesScoped nr) ∧ Val.RangesScopedList nr vs
    | .issuePathBases _ => True
    | .checkAt _ _ sh bs p v ix => sh.errorType.RangesScoped nr ∧ ix.Bound nr ∧
        (match bs with | none => True | some b => b.RangesScoped nr) ∧ p.RangesScoped nr ∧ v.RangesScoped nr
    | .meth d _ ts es vs rs => d.RangesScoped nr ∧ (∀ a ∈ ts, a.RangesScoped nr) ∧
        (∀ e ∈ es, e.RangesScoped nr) ∧ Val.RangesScopedList nr vs ∧ (∀ ix ∈ rs, ix.Bound nr)
  def Arm.RangesScopedList (nr : Nat) : List Arm → Prop
    | [] => True
    | .mk _ guard body :: arms =>
        (match guard with | none => True | some g => g.RangesScoped nr) ∧
        body.RangesScoped nr ∧ Arm.RangesScopedList nr arms
  def Clause.RangesScopedList (nr : Nat) : List Clause → Prop
    | [] => True
    | .mk _ _ _ body n :: cs => body.RangesScoped (nr+n) ∧ Clause.RangesScopedList nr cs
    | .fail e body :: cs => e.RangesScoped nr ∧ body.RangesScoped nr ∧ Clause.RangesScopedList nr cs
  def Capture.RangesClosed : Capture → Prop
    | .mk vs => rangesClosedSlots vs
  def rangesClosedSlots : List (Option Val) → Prop
    | [] => True
    | none :: vs => rangesClosedSlots vs
    | some v :: vs => v.RangesScoped 0 ∧ rangesClosedSlots vs
  def Closure.RangesClosed : Closure → Prop
    | .mk cap m => cap.RangesClosed ∧ m.RangesScoped 0
end

end
end Benitoite.Release.Refinement
