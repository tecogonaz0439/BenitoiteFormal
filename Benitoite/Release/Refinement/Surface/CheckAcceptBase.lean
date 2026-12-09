import Benitoite.Release.Refinement.Surface.CheckInput
import Benitoite.Release.Refinement.Surface.ScopeAccept
import Benitoite.Release.Refinement.Surface.OpenScopeAccept
import Benitoite.Release.Refinement.Surface.AtScopeAccept
import Benitoite.Release.Refinement.Surface.AcceptIndex

/-! 全定義・全実装メソッドの必須の判定の受理。 -/
namespace Benitoite.Release.Refinement.Surface.CheckAccept
open Benitoite.Scope.Inference ScopeState ScopeLower ScopeAccept

structure AcceptInput where
  ok : ConName
  rules : String → Option (ScopeRule Refinement.Val)
  limits : Limits
  methodKey : ImplName → MethName → String
  /-- 型が保持する開いた範囲を選ぶ規則。閉じた由来の規則とは別の構成データである。 -/
  openRules : List OpenScopeAccept.Rule :=
    [.pathWiden, .requestWiden, .pathValue, .requestValue, .readText, .readBytes, .send,
      .writeText, .appendText, .writeBytes, .appendBytes]

def bodyKey (name : String) : Key := ⟨name, 0⟩

def entryScope (n : Nat) : Benitoite.Interval.BindingScope := ⟨List.range n, n⟩

def primResolve (key : Key) (body : Block) : Key → Option Resolved := fun k =>
  match (occurrences key body).find? (fun p => decide (p.1 = k)) with
  | some (_, .call (.primName b _ _ _) _ _ _) => some ⟨.standard, b⟩
  | _ => none

/-- 出現の解決は、本体ごとに一度作る番号の表で引いても同じ値を返す（`AcceptIndex.resolveMap`）。 -/
theorem primResolve_eq_ix (key : Key) (body : Block) :
    primResolve key body = AcceptIndex.resolveLookup (AcceptIndex.resolveMap key body) := by
  funext k
  rw [AcceptIndex.resolveLookup_eq]
  rfl

def tableFor (A : AcceptInput) (key : Key) (body : Block) : ScopeTable Refinement.Val :=
  AtScopeAccept.legacyTable (standardTable (primResolve key body) A.rules) (primResolve key body)
    (AtScopeAccept.bodyRecords A.ok (primResolve key body) A.limits key body)

/-- At の成功値の局所解析の最後の Run が予算を超えたか。旧の受理は、旧の解析とこの印のどちらかが超過なら、
Top を要求する位置の理由を `budgetExceeded` とする（設計書 01-12「Acceptance and rejection reasons of mandatory Scope checking」）。 -/
def atExceeded (A : AcceptInput) (key : Key) (body : Block) : Bool :=
  AtScopeAccept.bodyExceeded A.ok (primResolve key body) A.limits key body

/-- At の全記録と旧の規則・選択の双方が成功したときだけ受理する。 -/
def acceptAt (A : AcceptInput) (name : String) (body : Block) :=
  AtScopeAccept.acceptBody A.ok (primResolve (bodyKey name) body) A.limits (bodyKey name) body

private theorem both_ok {ε : Type} {r s : Except ε Unit} (h : (r >>= fun _ => s) = .ok ()) :
    r = .ok () ∧ s = .ok () := by
  cases r with
  | error => cases h
  | ok u => cases u; exact ⟨rfl,h⟩

def acceptFn (A : AcceptInput) (name : String) (nlocals : Nat) (body : Block) : Except (Key × CoverFailure) Unit := do
  acceptAt A name body
  acceptBody A.ok (tableFor A (bodyKey name) body) A.limits (bodyKey name) (entryScope nlocals) body
    (atExceeded A (bodyKey name) body)

def acceptDef (A : AcceptInput) (name : FunName) (d : Def) : Except (Key × CoverFailure) Unit := do
  acceptAt A name d.body
  OpenScopeAccept.acceptBody A.openRules d.rangeParams d.coreParams A.ok
    (tableFor A (bodyKey name) d.body) A.limits (bodyKey name) (entryScope d.coreParams.length) d.body
    (atExceeded A (bodyKey name) d.body)

/-- 入口の受理は At の超過の印によらない。At の検査と、印を `false` とした旧の受理の双方の成功と同値である。 -/
theorem acceptFn_ok_iff (A : AcceptInput) (name : String) (nlocals : Nat) (body : Block) :
    acceptFn A name nlocals body = .ok () ↔
      acceptAt A name body = .ok () ∧
        acceptBody A.ok (tableFor A (bodyKey name) body) A.limits (bodyKey name) (entryScope nlocals) body false =
          .ok () := by
  constructor
  · intro h
    obtain ⟨hat, hold⟩ := both_ok h
    exact ⟨hat, (ScopeAccept.acceptBody_ok_iff _ _ _ _ _ _ _ _).mp hold⟩
  · rintro ⟨hat, hold⟩
    unfold acceptFn
    rw [hat]
    exact (ScopeAccept.acceptBody_ok_iff _ _ _ _ _ _ _ _).mp hold

/-- 定義の受理も At の超過の印によらない。 -/
theorem acceptDef_ok_iff (A : AcceptInput) (name : FunName) (d : Def) :
    acceptDef A name d = .ok () ↔
      acceptAt A name d.body = .ok () ∧
        OpenScopeAccept.acceptBody A.openRules d.rangeParams d.coreParams A.ok
          (tableFor A (bodyKey name) d.body) A.limits (bodyKey name) (entryScope d.coreParams.length) d.body false =
          .ok () := by
  constructor
  · intro h
    obtain ⟨hat, hold⟩ := both_ok h
    exact ⟨hat, (OpenScopeAccept.acceptBody_ok_iff _ _ _ _ _ _ _ _ _ _ _).mp hold⟩
  · rintro ⟨hat, hold⟩
    unfold acceptDef
    rw [hat]
    exact (OpenScopeAccept.acceptBody_ok_iff _ _ _ _ _ _ _ _ _ _ _).mp hold

/-! ## 実行に使う索引の版

`acceptFn`・`acceptDef` は、出現の解決・At の記録・振り分け・旧の解析を同じ本体で何度も作り、番号を引くたびに
本体の全体を辿る。次の版は、本体ごとに表を一度だけ作って共有する。`@[csimp]` の等号により、以降に定義する関数の
実行（`acceptMethod`・`acceptProgram` と交換の入口）はこの版を使う。定義と定理はリストの版のまま変えない。 -/

/-- `acceptFn` の索引の版。解決の表・At の解析・振り分けの表を一度だけ作る。 -/
def acceptFnIx (A : AcceptInput) (name : String) (nlocals : Nat) (body : Block) :
    Except (Key × CoverFailure) Unit :=
  let key := bodyKey name
  let m := AcceptIndex.resolveMap key body
  let resolve : AtScopeLower.Resolve := AcceptIndex.resolveLookup m
  let atRun := AtScopeLower.analyzeBody A.ok resolve A.limits key ⟨[],0⟩ body
  let records := atRun.2
  let disp := AcceptIndex.dispatchIndex resolve records
  let T := AcceptIndex.legacyTableIx (standardTable resolve A.rules) disp
  let result := ScopeLower.analyzeBody A.ok T A.limits key (entryScope nlocals) body
  do
    AcceptIndex.acceptRecordsIx resolve records disp
    AcceptIndex.closedAcceptIx T result (AcceptIndex.statesIndex result.2) (occurrences key body)
      atRun.1.exceeded.isSome

/-- `acceptDef` の索引の版。 -/
def acceptDefIx (A : AcceptInput) (name : FunName) (d : Def) : Except (Key × CoverFailure) Unit :=
  let key := bodyKey name
  let m := AcceptIndex.resolveMap key d.body
  let resolve : AtScopeLower.Resolve := AcceptIndex.resolveLookup m
  let atRun := AtScopeLower.analyzeBody A.ok resolve A.limits key ⟨[],0⟩ d.body
  let records := atRun.2
  let disp := AcceptIndex.dispatchIndex resolve records
  do
    AcceptIndex.acceptRecordsIx resolve records disp
    AcceptIndex.openAcceptBodyIx A.openRules d.rangeParams d.coreParams A.ok
      (AcceptIndex.legacyTableIx (standardTable resolve A.rules) disp) A.limits key
      (entryScope d.coreParams.length) d.body atRun.1.exceeded.isSome

@[csimp] theorem acceptFn_eq_ix : @acceptFn = @acceptFnIx := by
  funext A name nlocals body
  simp only [acceptFn, acceptFnIx, acceptAt, tableFor, atExceeded, AtScopeAccept.acceptBody,
    AtScopeAccept.bodyRecords, AtScopeAccept.bodyExceeded, primResolve_eq_ix,
    AcceptIndex.acceptRecords_eq_ix, AcceptIndex.legacyTable_eq_ix, AcceptIndex.acceptBody_eq_ix]

@[csimp] theorem acceptDef_eq_ix : @acceptDef = @acceptDefIx := by
  funext A name d
  simp only [acceptDef, acceptDefIx, acceptAt, tableFor, atExceeded, AtScopeAccept.acceptBody,
    AtScopeAccept.bodyRecords, AtScopeAccept.bodyExceeded, primResolve_eq_ix,
    AcceptIndex.acceptRecords_eq_ix, AcceptIndex.legacyTable_eq_ix, AcceptIndex.openAcceptBody_eq_ix]

/-! ## 交換の報告に書く二つの局所解析の最後の Run

`surfaceCheck` の報告 `scopeRuns` に、本体ごとの旧の由来の解析と At の成功値の解析の最後の Run を書く。
処理系との比較で二つの予算の費用の一致を確かめるための出力であり、受理の定義と定理は使わない。 -/

/-- 本体ごとの二つの局所解析の最後の Run。 -/
structure BodyRuns where
  key : Key
  legacy : ScopeState.Run
  atRun : AtScopeLower.Run

/-- 本体の二つの Run。受理（`acceptFnIx`）と同じ表で解析する。 -/
def bodyRuns (A : AcceptInput) (name : String) (nlocals : Nat) (body : Block) : BodyRuns :=
  let key := bodyKey name
  let resolve : AtScopeLower.Resolve := AcceptIndex.resolveLookup (AcceptIndex.resolveMap key body)
  let atRun := AtScopeLower.analyzeBody A.ok resolve A.limits key ⟨[],0⟩ body
  let T := AcceptIndex.legacyTableIx (standardTable resolve A.rules) (AcceptIndex.dispatchIndex resolve atRun.2)
  ⟨key, (ScopeLower.analyzeBody A.ok T A.limits key (entryScope nlocals) body).1, atRun.1⟩

/-- 報告の Run は、受理が使う旧の解析と At の解析の最後の Run であり、At の Run の超過は受理へ渡す印と一致する。 -/
theorem bodyRuns_eq (A : AcceptInput) (name : String) (nlocals : Nat) (body : Block) :
    (bodyRuns A name nlocals body).legacy =
        (ScopeLower.analyzeBody A.ok (tableFor A (bodyKey name) body) A.limits (bodyKey name)
          (entryScope nlocals) body).1 ∧
      (bodyRuns A name nlocals body).atRun =
        (AtScopeLower.analyzeBody A.ok (primResolve (bodyKey name) body) A.limits (bodyKey name) ⟨[],0⟩ body).1 ∧
      (bodyRuns A name nlocals body).atRun.exceeded.isSome = atExceeded A (bodyKey name) body := by
  simp only [bodyRuns, tableFor, atExceeded, AtScopeAccept.bodyRecords, AtScopeAccept.bodyExceeded,
    primResolve_eq_ix, AcceptIndex.legacyTable_eq_ix, and_self]

/-- 受理の対象（`acceptProgram`）と同じ順の全本体の Run。 -/
def programRuns (A : AcceptInput) (q : Check.Input) (p : Program) : List BodyRuns :=
  q.defs.filterMap (fun n => (p.defs n).map fun d => bodyRuns A n d.coreParams.length d.body) ++
  q.impls.flatMap fun i => match p.impls i with
    | none => []
    | some id => q.methods.filterMap fun m => (id.methods m).map fun body =>
      bodyRuns A (A.methodKey i m) (id.dictTys.length + (q.methodParamNames i m).length) body

/-- 範囲パラメータがなく記号側の選択もない定義は、閉じた由来の判定と同じ結果となる。 -/
theorem acceptDef_no_ranges (A : AcceptInput) (name : FunName) (d : Def) (h : d.rangeParams = [])
    (noneSelected : OpenScopeAccept.selections A.openRules d.coreParams (bodyKey name) d.body = []) :
    acceptDef A name d = acceptFn A name d.coreParams.length d.body := by
  unfold acceptDef acceptFn
  rw [h, OpenScopeAccept.acceptBody_no_ranges _ _ _ _ _ _ _ _ noneSelected (atExceeded A (bodyKey name) d.body)]

/-- 範囲パラメータのない定義の閉じた由来の判定が成功すれば、記号側の選択の有無によらず受理する。 -/
theorem acceptDef_no_ranges_of_closed {A : AcceptInput} {name : FunName} {d : Def}
    (hr : d.rangeParams = [])
    (h : acceptFn A name d.coreParams.length d.body = .ok ()) : acceptDef A name d = .ok () := by
  obtain ⟨hat,hold⟩ := both_ok h
  unfold acceptDef
  rw [hat]
  change OpenScopeAccept.acceptBody A.openRules d.rangeParams d.coreParams A.ok
    (tableFor A (bodyKey name) d.body) A.limits (bodyKey name) (entryScope d.coreParams.length) d.body
    (atExceeded A (bodyKey name) d.body) = .ok ()
  rw [hr]
  exact OpenScopeAccept.acceptBody_no_ranges_of_closed hold

/-- 閉じた本体の成功から旧の成功だけを取り出す。 -/
theorem acceptFn_legacy {A name nlocals body} (h : acceptFn A name nlocals body = .ok ()) :
    ScopeAccept.acceptBody A.ok (tableFor A (bodyKey name) body) A.limits (bodyKey name) (entryScope nlocals) body
      (atExceeded A (bodyKey name) body) = .ok () :=
  (both_ok h).2

def acceptMethod (A : AcceptInput) (q : Check.Input) (i : ImplName) (m : MethName)
    (id : ImplDecl) (body : Block) : Except (Key × CoverFailure) Unit :=
  acceptFn A (A.methodKey i m) (id.dictTys.length + (q.methodParamNames i m).length) body

/-- 名前の一覧に現れる全本体を検査する。健全性では、一覧が実際の全 lookup を含むことを別に照合する。 -/
def acceptProgram (A : AcceptInput) (q : Check.Input) (p : Program) : Except (Key × CoverFailure) Unit := do
  allOk q.defs fun n => match p.defs n with
    | none => .ok ()
    | some d => acceptDef A n d
  allOk q.impls fun i => match p.impls i with
    | none => .ok ()
    | some id => allOk q.methods fun m => match id.methods m with
      | none => .ok ()
      | some body => acceptMethod A q i m id body

/-- 本体を持つ全ての定義と全ての実装メソッドで必須の判定が成功する。 -/
def Accepted (A : AcceptInput) (q : Check.Input) (p : Program) : Prop :=
  (∀ n d, p.defs n = some d → acceptDef A n d = .ok ()) ∧
  ∀ i id, p.impls i = some id → ∀ m body, id.methods m = some body → acceptMethod A q i m id body = .ok ()

/-- 全定義の範囲パラメータが空で全本体の閉じた由来の判定が成功するプログラムは、記号側を含む受理も成功する。 -/
theorem Accepted.of_no_ranges {A : AcceptInput} {q : Check.Input} {p : Program}
    (hr : ∀ n d, p.defs n = some d → d.rangeParams = [])
    (hd : ∀ n d, p.defs n = some d → acceptFn A n d.coreParams.length d.body = .ok ())
    (hm : ∀ i id, p.impls i = some id → ∀ m body, id.methods m = some body →
      acceptMethod A q i m id body = .ok ()) : Accepted A q p :=
  ⟨fun n d found => acceptDef_no_ranges_of_closed (hr n d found) (hd n d found), hm⟩

def NamesComplete (q : Check.Input) (p : Program) : Prop :=
  (∀ n d, p.defs n = some d → n ∈ q.defs) ∧
  (∀ i id, p.impls i = some id → i ∈ q.impls) ∧
  (∀ i id, p.impls i = some id → ∀ m body, id.methods m = some body → m ∈ q.methods)

private theorem bind_unit_ok {ε : Type} {r s : Except ε Unit} (h : (r >>= fun _ => s) = .ok ()) :
    r = .ok () ∧ s = .ok () := by
  cases r with
  | error e => cases h
  | ok u => cases u; exact ⟨rfl, h⟩

theorem acceptProgram_sound {A q p} (hn : NamesComplete q p)
    (h : acceptProgram A q p = .ok ()) : Accepted A q p := by
  obtain ⟨hd, hi⟩ := bind_unit_ok h
  refine ⟨fun n d hget => ?_, fun i id hget m body hb => ?_⟩
  · have hh := allOk_ok hd n (hn.1 n d hget)
    simpa only [hget] using hh
  · have hh := allOk_ok hi i (hn.2.1 i id hget)
    simp only [hget] at hh
    have hm := allOk_ok hh m (hn.2.2 i id hget m body hb)
    simpa only [hb] using hm

theorem Accepted.def_body {A q p} (h : Accepted A q p) {n d} (hd : p.defs n = some d) :
    OpenScopeAccept.acceptBody A.openRules d.rangeParams d.coreParams A.ok
      (tableFor A (bodyKey n) d.body) A.limits (bodyKey n)
      (entryScope d.coreParams.length) d.body (atExceeded A (bodyKey n) d.body) = .ok () := (both_ok (h.1 n d hd)).2

/-- 空の範囲文脈で記号側の選択がないとき、受理から閉じた由来の判定の成功を得る。 -/
theorem Accepted.def_body_no_ranges {A q p} (h : Accepted A q p) {n d}
    (hd : p.defs n = some d) (hr : d.rangeParams = [])
    (noneSelected : OpenScopeAccept.selections A.openRules d.coreParams (bodyKey n) d.body = []) :
    ScopeAccept.acceptBody A.ok (tableFor A (bodyKey n) d.body) A.limits (bodyKey n)
      (entryScope d.coreParams.length) d.body (atExceeded A (bodyKey n) d.body) = .ok () := by
  have hb := h.1 n d hd
  rw [acceptDef_no_ranges A n d hr noneSelected] at hb
  exact acceptFn_legacy hb

theorem Accepted.method_body {A q p} (h : Accepted A q p) {i id m body}
    (hi : p.impls i = some id) (hm : id.methods m = some body) :
    acceptBody A.ok (tableFor A (bodyKey (A.methodKey i m)) body) A.limits (bodyKey (A.methodKey i m))
      (entryScope (id.dictTys.length + (q.methodParamNames i m).length)) body
      (atExceeded A (bodyKey (A.methodKey i m)) body) = .ok () := acceptFn_legacy (h.2 i id hi m body hm)

/-- 全定義の At の検査。旧の本体の定理は振り分け後の表のまま保つ。 -/
theorem Accepted.at_body {A q p} (h : Accepted A q p) {n d} (hd : p.defs n = some d) :
    acceptAt A n d.body = .ok () := (both_ok (h.1 n d hd)).1

theorem Accepted.at_method {A q p} (h : Accepted A q p) {i id m body}
    (hi : p.impls i = some id) (hm : id.methods m = some body) :
    acceptAt A (A.methodKey i m) body = .ok () := (both_ok (h.2 i id hi m body hm)).1

/-- 受理した定義で旧表から外れた出現は、At の全記録で検査済みである。 -/
theorem Accepted.at_dispatch {A q p} (h : Accepted A q p) {n d k}
    (hd : p.defs n = some d)
    (hk : AtScopeAccept.dispatched (primResolve (bodyKey n) d.body)
      (AtScopeAccept.bodyRecords A.ok (primResolve (bodyKey n) d.body) A.limits (bodyKey n) d.body) k = true) :
    (tableFor A (bodyKey n) d.body).ruleAt k = none ∧
      ∀ rec ∈ AtScopeAccept.bodyRecords A.ok (primResolve (bodyKey n) d.body) A.limits (bodyKey n) d.body,
        rec.site.key = k → AtScopeAccept.acceptRecord (primResolve (bodyKey n) d.body) rec = .ok () :=
  AtScopeAccept.at_dispatch_total (h.at_body hd) hk

/-- 受理した定義の At の使用地点で、全ての具体化の契約の被覆を取り出す。 -/
theorem Accepted.at_ranges {A q p} (h : Accepted A q p) {n d rec c o θ r}
    (hd : p.defs n = some d)
    (hr : rec ∈ AtScopeAccept.bodyRecords A.ok (primResolve (bodyKey n) d.body) A.limits (bodyKey n) d.body)
    (hk : AtScopeAccept.dispatched (primResolve (bodyKey n) d.body)
      (AtScopeAccept.bodyRecords A.ok (primResolve (bodyKey n) d.body) A.limits (bodyKey n) d.body) rec.site.key = true)
    (hs : AtScopeAccept.source? (primResolve (bodyKey n) d.body) rec = some (c,o))
    (hi : AtScopeState.close θ o.index = some r) :
    ∃ contract target, c.ranges[0]? = some contract ∧ AtScopeState.close θ contract = some target ∧ target.Covers r :=
  AtScopeAccept.record_ranges (h.at_body hd) hr hk hs hi

/-- 実装メソッドの At の使用地点にも同じ全具体化の被覆がある。 -/
theorem Accepted.at_method_ranges {A q p} (h : Accepted A q p) {i id m body rec c o θ r}
    (hi : p.impls i = some id) (hm : id.methods m = some body)
    (hr : rec ∈ AtScopeAccept.bodyRecords A.ok (primResolve (bodyKey (A.methodKey i m)) body)
      A.limits (bodyKey (A.methodKey i m)) body)
    (hk : AtScopeAccept.dispatched (primResolve (bodyKey (A.methodKey i m)) body)
      (AtScopeAccept.bodyRecords A.ok (primResolve (bodyKey (A.methodKey i m)) body)
        A.limits (bodyKey (A.methodKey i m)) body) rec.site.key = true)
    (hs : AtScopeAccept.source? (primResolve (bodyKey (A.methodKey i m)) body) rec = some (c,o))
    (hc : AtScopeState.close θ o.index = some r) :
    ∃ contract target, c.ranges[0]? = some contract ∧ AtScopeState.close θ contract = some target ∧ target.Covers r :=
  AtScopeAccept.record_ranges (h.at_method hi hm) hr hk hs hc

end Benitoite.Release.Refinement.Surface.CheckAccept
