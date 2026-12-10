import Benitoite.Release.Refinement.RangeScopedCode
import Benitoite.Release.Refinement.RangeSourceProperties
import Benitoite.Release.Refinement.ProgramWellFormed

/-! # 宣言本体の具体化と捕捉値の範囲の閉性

開始条件や型付けの判断は変更せず、実行状態の不変条件に使える構築補題だけを示す。
型・行代入後の本体や任意の組込み応答については、ここでは閉性を主張しない。
-/
namespace Benitoite.Release.Refinement
noncomputable section

private theorem source_types_ranges {nr nt ne nv : Nat} {ts : List Ty}
    (h : scopedTypes nr nt ne nv ts) : ∀ a ∈ ts, a.RangesScoped nr := by
  induction ts with
  | nil => simp
  | cons a ts ih =>
    intro b hb
    cases hb with
    | head => exact h.1.2.2
    | tail _ hm => exact ih h.2 b hm

private theorem source_rows_ranges {nr nt ne nv : Nat} {es : List Eff}
    (h : scopedRows nr nt ne nv es) : ∀ e ∈ es, e.RangesScoped nr := by
  induction es with
  | nil => simp
  | cons e es ih =>
    intro f hf
    cases hf with
    | head => exact h.1.2.2
    | tail _ hm => exact ih h.2 f hm

private theorem source_kind_ranges {nr nt ne nv : Nat} {k : BuilderKind}
    (h : k.SourceScoped nr nt ne nv) : k.RangesScoped nr := by
  cases k with
  | string | bytes => trivial
  | list a => exact h.2.2

mutual
  /-- ソースの有効範囲の条件は、行の原子を含む範囲の上限を含意する。 -/
  theorem Val.SourceScoped.rangesScoped {nr nt ne nv : Nat} {v : Val}
      (h : v.SourceScoped nr nt ne nv) : v.RangesScoped nr := by
    cases v <;> try (exact False.elim h)
    case var | const | bytesV | scopePattern => trivial
    case fnRef | prim => exact ⟨source_types_ranges h.1, source_rows_ranges h.2.1, fun ix hi => (h.2.2 ix hi).1.bound⟩
    case lam => exact ⟨source_types_ranges h.2.1, Comp.SourceScoped.rangesScoped h.2.2⟩
    case dependentLam => exact ⟨h.1.2.2, Comp.SourceScoped.rangesScoped h.2⟩
    case con => exact ⟨source_types_ranges h.1, source_values_ranges h.2⟩
    case dict => exact ⟨source_types_ranges h.1, source_values_ranges h.2.1, fun ix hi => (h.2.2 ix hi).1.bound⟩
    case list | setV => exact source_values_ranges h
    case op => exact ⟨source_types_ranges h.1, fun ix hi => (h.2 ix hi).1.bound⟩
    case externalRef => exact source_types_ranges h
    case raise => exact ⟨h.1.2.2, h.2.2.2⟩
    case mapV => exact ⟨source_values_ranges h.1, source_values_ranges h.2⟩
    case super v s => exact Val.SourceScoped.rangesScoped (v := v) h
  termination_by structural v
  theorem source_values_ranges {nr nt ne nv : Nat} {vs : List Val}
      (h : scopedValues nr nt ne nv vs) : Val.RangesScopedList nr vs := by
    cases vs with
    | nil => trivial
    | cons v vs => exact ⟨Val.SourceScoped.rangesScoped h.1, source_values_ranges h.2⟩
  termination_by structural vs
  /-- 節の本体の範囲の深さも保って、ソースの条件から範囲の上限を得る。 -/
  theorem Comp.SourceScoped.rangesScoped {nr nt ne nv : Nat} {m : Comp}
      (h : m.SourceScoped nr nt ne nv) : m.RangesScoped nr := by
    cases m with
    | builderLet k m => exact ⟨source_kind_ranges h.1, Comp.SourceScoped.rangesScoped h.2⟩
    | builderOp k op r vs => exact ⟨source_kind_ranges h.1, source_values_ranges h.2.2⟩
    | ret v | escape v => exact Val.SourceScoped.rangesScoped h
    | letIn m n => exact ⟨Comp.SourceScoped.rangesScoped h.1, Comp.SourceScoped.rangesScoped h.2⟩
    | app v vs => exact ⟨Val.SourceScoped.rangesScoped h.1, source_values_ranges h.2⟩
    | ite v m n => exact ⟨Val.SourceScoped.rangesScoped h.1, Comp.SourceScoped.rangesScoped h.2.1, Comp.SourceScoped.rangesScoped h.2.2⟩
    | «match» v arms => exact ⟨Val.SourceScoped.rangesScoped h.1, source_arms_ranges h.2⟩
    | lazyC m => exact Comp.SourceScoped.rangesScoped (m := m) h
    | use v m => exact ⟨Val.SourceScoped.rangesScoped h.1, Comp.SourceScoped.rangesScoped h.2⟩
    | handle m cs => exact ⟨Comp.SourceScoped.rangesScoped h.1, source_clauses_ranges h.2⟩
    | resume k v => exact ⟨Val.SourceScoped.rangesScoped h.1, Val.SourceScoped.rangesScoped h.2⟩
    | externalCall f ts vs => exact ⟨source_types_ranges h.1, source_values_ranges h.2⟩
    | issuePathBases b => exact False.elim h
    | checkAt k o sh bs p v ix =>
      cases bs with
      | none => exact ⟨h.1.2.2, h.2.1.bound, trivial, Val.SourceScoped.rangesScoped h.2.2.2.1, Val.SourceScoped.rangesScoped h.2.2.2.2⟩
      | some b => exact ⟨h.1.2.2, h.2.1.bound, Val.SourceScoped.rangesScoped h.2.2.1,
          Val.SourceScoped.rangesScoped h.2.2.2.1, Val.SourceScoped.rangesScoped h.2.2.2.2⟩
    | meth d m ts es vs rs => exact ⟨Val.SourceScoped.rangesScoped h.1, source_types_ranges h.2.1,
        source_rows_ranges h.2.2.1, source_values_ranges h.2.2.2.1, fun ix hi => (h.2.2.2.2 ix hi).1.bound⟩
  termination_by structural m
  theorem source_arms_ranges {nr nt ne nv : Nat} {arms : List Arm}
      (h : scopedArms nr nt ne nv arms) : Arm.RangesScopedList nr arms := by
    cases arms with
    | nil => trivial
    | cons arm arms =>
      cases arm with
      | mk alts guard body =>
        cases guard with
        | none => exact ⟨trivial, Comp.SourceScoped.rangesScoped h.2.1, source_arms_ranges h.2.2⟩
        | some g => exact ⟨Comp.SourceScoped.rangesScoped h.1, Comp.SourceScoped.rangesScoped h.2.1, source_arms_ranges h.2.2⟩
  termination_by structural arms
  theorem source_clauses_ranges {nr nt ne nv : Nat} {cs : List Clause}
      (h : scopedClauses nr nt ne nv cs) : Clause.RangesScopedList nr cs := by
    cases cs with
    | nil => trivial
    | cons cl cs =>
      cases cl with
      | mk o n k body nb => exact ⟨Comp.SourceScoped.rangesScoped h.1, source_clauses_ranges h.2⟩
      | fail e body => exact ⟨h.1.2.2, Comp.SourceScoped.rangesScoped h.2.1, source_clauses_ranges h.2.2⟩
  termination_by structural cs
end

/-- 宣言の範囲変数を全て具体化した直後の値の範囲閉性。 -/
theorem Val.SourceScoped.instR_rangesScoped {nr nt ne nv : Nat} {v : Val} {rs : List RangeExpr}
    (h : v.SourceScoped nr nt ne nv) (hn : rs.length = nr) (hr : ∀ r ∈ rs, r.WF ∧ r.Canonical) :
    (v.instR rs).RangesScoped 0 := (h.instR hn hr).rangesScoped

/-- 型・行引数を代入する前の宣言本体の範囲閉性。空の具体化にも当たる。 -/
theorem Comp.SourceScoped.instR_rangesScoped {nr nt ne nv : Nat} {m : Comp} {rs : List RangeExpr}
    (h : m.SourceScoped nr nt ne nv) (hn : rs.length = nr) (hr : ∀ r ∈ rs, r.WF ∧ r.Canonical) :
    (m.instR rs).RangesScoped 0 := (h.instR hn hr).rangesScoped

/-- 整形式なプログラムの関数本体は、適格な範囲の具体化の直後に範囲について閉じる。 -/
theorem Program.WellFormed.def_body_instR_rangesScoped {P : Program} (hP : P.WellFormed)
    {f : FunName} {d : Def} (hd : P.defs f = some d) {rs : List RangeExpr} (hr : RangesFit rs d.rkinds) :
    (d.body.instR rs).RangesScoped 0 :=
  ((hP.defs f d hd).2.2).instR_rangesScoped hr.1 hr.2.2

/-- 空の捕捉環境に自由な範囲変数はない。 -/
theorem Capture.rangesClosed_empty : Capture.empty.RangesClosed := True.intro

theorem Capture.RangesClosed.extend {cap : Capture} (h : cap.RangesClosed) {v : Val}
    (hv : v.RangesScoped 0) : (cap.extend v).RangesClosed := by
  cases cap with
  | mk vs => exact ⟨hv, h⟩

theorem Capture.RangesClosed.extendNone {cap : Capture} (h : cap.RangesClosed) : cap.extendNone.RangesClosed := by
  cases cap with
  | mk vs => exact h

theorem Capture.RangesClosed.extendMany {cap : Capture} (h : cap.RangesClosed) {vs : List Val}
    (hv : Val.RangesScopedList 0 vs) : (cap.extendMany vs).RangesClosed := by
  induction vs generalizing cap with
  | nil => exact h
  | cons v vs ih => exact ih (h.extend hv.1) hv.2

private theorem rangesClosedSlots_lookup {vs : List (Option Val)} (h : rangesClosedSlots vs)
    (i : Nat) : (vs[i]?.join.getD (.const .unit)).RangesScoped 0 := by
  induction vs generalizing i with
  | nil => trivial
  | cons v vs ih =>
    cases i with
    | zero =>
      cases v with
      | none => trivial
      | some v => exact h.1
    | succ i =>
      simp only [List.getElem?_cons_succ]
      cases v with
      | none => exact ih h i
      | some v => exact ih h.2 i

/-- 範囲について閉じた捕捉環境は、範囲について閉じた値だけを返す。 -/
theorem Capture.RangesClosed.env {cap : Capture} (h : cap.RangesClosed) (i : Nat) :
    (cap.env i).RangesScoped 0 := by
  cases cap with
  | mk vs => exact rangesClosedSlots_lookup h i

theorem Capture.RangesClosed.rangeIndep {cap : Capture} (h : cap.RangesClosed) : RangeIndepVals cap.env :=
  Val.RangesScoped.rangeIndep h.env

/-- コードの範囲閉性を前提とする、純粋な開始閉包の構築補題。開始条件は変更しない。 -/
theorem Closure.rangesClosed_pure {m : Comp} (h : m.RangesScoped 0) : (Closure.pure m).RangesClosed :=
  ⟨Capture.rangesClosed_empty, h⟩

theorem Closure.RangesClosed.apply {q : Closure} (h : q.RangesClosed) {vs : List Val}
    (hv : Val.RangesScopedList 0 vs) : (q.apply vs).RangesClosed := by
  cases q with
  | mk cap m => exact ⟨h.1.extendMany hv, h.2⟩

/-- 現在の形成が保証する、型・行代入前の実装メソッド本体の範囲閉性。 -/
theorem Program.WellFormed.impl_body_rangesScoped {P : Program} (hP : P.WellFormed)
    {i : ImplName} {id : ImplDecl} (hi : P.impls i = some id) {cd : ClassDecl}
    {m : MethName} {ms : MethSig} {body : Comp} (hc : P.classes id.cls = some cd)
    (hm : cd.methods m = some ms) (hb : id.methods m = some body)
    (hk : ms.rkinds = []) (hik : id.rparams = []) : body.RangesScoped 0 := by
  have h := Comp.SourceScoped.rangesScoped ((hP.impls i id hi).2.2.2.2.2.2 cd m ms body hc hm hb)
  simpa only [hk, hik, List.length_nil] using h

/-- 適格な範囲列で具体化した実装メソッドの本体は範囲について閉じる。 -/
theorem Program.WellFormed.impl_body_instR_rangesScoped {P : Program} (hP : P.WellFormed)
    {i : ImplName} {id : ImplDecl} (hi : P.impls i = some id) {cd : ClassDecl}
    {m : MethName} {ms : MethSig} {body : Comp} (hc : P.classes id.cls = some cd)
    (hm : cd.methods m = some ms) (hb : id.methods m = some body)
    {rsI : List RangeExpr} (hI : RangesFit rsI id.rparams)
    {rs : List RangeExpr} (hr : RangesFit rs ms.rkinds) : ((body.substR ms.rkinds.length rsI).instR rs).RangesScoped 0 :=
  (((hP.impls i id hi).2.2.2.2.2.2 cd m ms body hc hm hb).substR hI.1 hI.2.2).instR_rangesScoped hr.1 hr.2.2

/-- 関数の実行のうち、範囲具体化と実引数の捕捉までの構築。
実際の遷移にはこの後の型・行代入の保存が別に要る。 -/
theorem Program.WellFormed.def_rangeClosure {P : Program} (hP : P.WellFormed)
    {f : FunName} {d : Def} (hd : P.defs f = some d) {rs : List RangeExpr}
    (hr : RangesFit rs d.rkinds) {ws : List Val} (hw : Val.RangesScopedList 0 ws) :
    (Closure.mk (Capture.empty.extendMany ws) (d.body.instR rs)).RangesClosed :=
  ⟨Capture.rangesClosed_empty.extendMany hw, hP.def_body_instR_rangesScoped hd hr⟩

end
end Benitoite.Release.Refinement
