import Benitoite.Release.Refinement.Surface.AtScopeNumbering

/-! # At の受理と旧六規則への振り分け

全記録で同じ局所の成功値を認定できる出現だけを振り分け、契約の被覆は全記録で別に検査する。
未知の出現は旧の由来と元の引数の選択に残し、未知と予算の超過の理由は旧の受理が決める
（設計書 01-12「Local analysis and acceptance of At success values」）。
-/
namespace Benitoite.Release.Refinement.Surface.AtScopeAccept
open Benitoite.Scope.Inference (Key ScopeTable)
open AtScopeState AtScopeLower
open ScopeAccept (CoverFailure allOk allOk_ok)

/-- 標準の二宣言の唯一の局所引数と、成功値番号を再照合する。 -/
def source? (resolve : Resolve) (rec : Record) : Option (Call × AtOrigin) := do
  let c ← call? resolve rec.site
  if c.name = "Scope.pathInValue" ∨ c.name = "Scope.widenPathIn" then do
    let [.loc i] := c.args | none
    let o ← rec.state.checked? i
    some (c,o)
  else none

/-- 同じ番号の記録を全て使う。存在しない記録を全称の空虚な成功にしない。 -/
def recordsAt (records : Records) (key : Key) : Records :=
  records.filter (fun rec => rec.site.key == key)

def dispatched (resolve : Resolve) (records : Records) (key : Key) : Bool :=
  !(recordsAt records key).isEmpty &&
    (recordsAt records key).all (fun rec => (source? resolve rec).isSome)

theorem dispatched_sources {resolve records key} (hd : dispatched resolve records key = true) :
    (recordsAt records key).isEmpty = false ∧
      ∀ rec ∈ records, rec.site.key = key → (source? resolve rec).isSome = true := by
  obtain ⟨hne,hall⟩ := Bool.and_eq_true_iff.mp hd
  refine ⟨by cases he : (recordsAt records key).isEmpty <;> simp_all,?_⟩
  intro rec hr hk
  exact List.all_eq_true.mp hall rec (List.mem_filter.mpr ⟨hr,by simp [hk]⟩)

/-- 認定した事実は、呼び出しの唯一の局所の同じ番号から得る。 -/
theorem source_local {resolve rec c o} (h : source? resolve rec = some (c,o)) :
    ∃ i, c.args = [.loc i] ∧ rec.state.checked? i = some o := by
  unfold source? at h
  cases hc : call? resolve rec.site with
  | none => simp [hc] at h
  | some c' =>
    simp only [hc,Option.bind_eq_bind,Option.bind_some] at h
    split at h
    · cases hs : c'.args with
      | nil => simp [hs] at h
      | cons a rest =>
        cases rest with
        | cons => simp [hs] at h
        | nil =>
          cases a <;> simp only [hs] at h
          all_goals try contradiction
          case loc i =>
            cases hf : rec.state.checked? i with
            | none => simp [hf] at h
            | some origin =>
              simp only [hf,Option.bind_some,Option.some.injEq,Prod.mk.injEq] at h
              obtain ⟨rfl,rfl⟩ := h
              exact ⟨i,hs,hf⟩
    · cases h

/-- 振り分けた出現の要求は、認定した添字である。契約がその添字を覆わなければ `notCovered` とする。
未知と予算の超過の理由は、振り分けない出現について旧の受理が決める（設計書 01-12「Local analysis and acceptance of At success values」）。 -/
def acceptIndex (source : RangeIx) (contract : RangeIx) : Except CoverFailure Unit :=
  if AtCovers contract source then .ok () else .error .notCovered

theorem acceptIndex_sound {source contract}
    (h : acceptIndex source contract = .ok ()) : AtCovers contract source = true := by
  simp only [acceptIndex] at h
  split at h
  · assumption
  · cases h

/-- 射影は位置0、拡大は位置0と位置1の双方を検査する。 -/
def acceptCall (c : Call) (source : RangeIx) : Except CoverFailure Unit := do
  match c.ranges with
  | [] => .error .notCovered
  | contract :: rest =>
    acceptIndex source contract
    if c.name = "Scope.widenPathIn" then
      match rest with
      | [destination] => acceptIndex source destination
      | _ => .error .notCovered
    else if rest = [] then .ok () else .error .notCovered

private theorem bind_ok {ε : Type} {r s : Except ε Unit}
    (h : (r >>= fun _ => s) = .ok ()) : r = .ok () ∧ s = .ok () := by
  cases r with
  | error => cases h
  | ok u => cases u; exact ⟨rfl,h⟩

theorem acceptCall_sound {c source}
    (h : acceptCall c source = .ok ()) {θ r}
    (hi : close θ source = some r) :
    ∃ contract target, c.ranges[0]? = some contract ∧ close θ contract = some target ∧ target.Covers r := by
  unfold acceptCall at h
  cases hr : c.ranges with
  | nil => simp [hr] at h
  | cons contract rest =>
    simp only [hr] at h
    have hc := acceptIndex_sound (bind_ok h).1
    obtain ⟨target,ht,hcover⟩ := covers_close hc hi
    exact ⟨contract,target,rfl,ht,hcover⟩

theorem acceptCall_widen {c source}
    (h : acceptCall c source = .ok ()) (hn : c.name = "Scope.widenPathIn") :
    ∃ contract destination, c.ranges = [contract,destination] ∧ AtCovers destination source = true := by
  unfold acceptCall at h
  cases hr : c.ranges with
  | nil => simp [hr] at h
  | cons contract rest =>
    simp only [hr] at h
    have hd := (bind_ok h).2
    simp only [hn,ite_true] at hd
    cases rest with
    | nil => cases hd
    | cons destination tail =>
      cases tail with
      | nil => exact ⟨contract,destination,rfl,acceptIndex_sound hd⟩
      | cons => cases hd

/-- 一つの記録の検査。`acceptRecords` は振り分けた番号の記録だけを渡し、その全記録で由来を認定できる
（`dispatched_sources`・`acceptRecord_dispatched`）。由来を認定できない記録の未知と超過の理由は旧の受理が決めるので、
ここでは返さない。振り分けの判定が変わってこの腕に届いたときは、受理せず `notCovered` で拒否する。 -/
def acceptRecord (resolve : Resolve) (rec : Record) : Except CoverFailure Unit :=
  match source? resolve rec with
  | some (c,o) => acceptCall c o.index
  | none => .error .notCovered

/-- 受理した記録は、由来を認定した記録である。 -/
theorem acceptRecord_source {resolve rec} (h : acceptRecord resolve rec = .ok ()) :
    ∃ c o, source? resolve rec = some (c,o) ∧ acceptCall c o.index = .ok () := by
  unfold acceptRecord at h
  split at h
  · next c o hs => exact ⟨c,o,hs,h⟩
  · cases h

/-- 振り分けた番号の記録は、全て由来を認定した記録として検査する。 -/
theorem acceptRecord_dispatched {resolve records rec}
    (hr : rec ∈ records) (hd : dispatched resolve records rec.site.key = true) :
    ∃ c o, source? resolve rec = some (c,o) ∧ acceptRecord resolve rec = acceptCall c o.index := by
  have hs := (dispatched_sources hd).2 rec hr rfl
  cases h : source? resolve rec with
  | none => rw [h] at hs; simp at hs
  | some p => exact ⟨p.1,p.2,rfl,by simp [acceptRecord,h]⟩

/-- 振り分けた全記録を検査する。失敗した既知の由来を旧側へ戻さない。 -/
def acceptRecords (resolve : Resolve) (records : Records) : Except (Key × CoverFailure) Unit :=
  allOk records fun rec =>
    if dispatched resolve records rec.site.key then
      match acceptRecord resolve rec with
      | .ok () => .ok ()
      | .error reason => .error (rec.site.key,reason)
    else .ok ()

/-- 最初の局所は全て未知なので、At 専用の番号は空から始める。
新しい bind の位置だけを保持し、外側のパラメータから事実を作らない。 -/
def bodyRecords (ok : ConName) (resolve : Resolve) (L : ScopeState.Limits) (key : Key) (body : Block) : Records :=
  (analyzeBody ok resolve L key ⟨[],0⟩ body).2

/-- 同じ解析の最後の Run が予算を超えたか。旧の受理が、Top を要求する位置の理由に使う
（設計書 01-12「Acceptance and rejection reasons of mandatory Scope checking」）。 -/
def bodyExceeded (ok : ConName) (resolve : Resolve) (L : ScopeState.Limits) (key : Key) (body : Block) : Bool :=
  (analyzeBody ok resolve L key ⟨[],0⟩ body).1.exceeded.isSome

def acceptBody (ok : ConName) (resolve : Resolve) (L : ScopeState.Limits) (key : Key) (body : Block) :=
  acceptRecords resolve (bodyRecords ok resolve L key body)

/-- 旧の宣言の規則自体は保存し、認定した出現だけを旧の適用先から外す。 -/
def legacyTable (T : ScopeTable Refinement.Val) (resolve : Resolve) (records : Records) : ScopeTable Refinement.Val :=
  { T with apiAt := fun k => if dispatched resolve records k then none else T.apiAt k }

theorem legacy_rule {T resolve records key} (h : dispatched resolve records key = false) :
    (legacyTable T resolve records).ruleAt key = T.ruleAt key := by
  simp [legacyTable,ScopeTable.ruleAt,h]

theorem at_dispatch_total {T resolve records key}
    (ha : acceptRecords resolve records = .ok ())
    (hd : dispatched resolve records key = true) :
    (legacyTable T resolve records).ruleAt key = none ∧
      ∀ rec ∈ records, rec.site.key = key → acceptRecord resolve rec = .ok () := by
  refine ⟨by simp [legacyTable,ScopeTable.ruleAt,hd],?_⟩
  intro rec hr hk
  have h := allOk_ok ha rec hr
  simp only [hk,hd,ite_true] at h
  split at h
  · assumption
  · cases h

/-- 各出現は At の全記録検査、又は従来の規則・選択に残る。同じ判定で二者を選ぶ。 -/
theorem dispatch_cases {T resolve records key} (ha : acceptRecords resolve records = .ok ()) :
    ((legacyTable T resolve records).ruleAt key = T.ruleAt key) ∨
    ((legacyTable T resolve records).ruleAt key = none ∧
      ∀ rec ∈ records, rec.site.key = key → acceptRecord resolve rec = .ok ()) := by
  cases hd : dispatched resolve records key with
  | false => exact Or.inl (legacy_rule hd)
  | true => exact Or.inr (at_dispatch_total ha hd)

/-- At の成功の使用を持たない本体では旧表・旧費用・受理を変えない。 -/
theorem no_at_legacy {T resolve records}
    (h : ∀ key, dispatched resolve records key = false) :
    legacyTable T resolve records = T ∧ acceptRecords resolve records = .ok () := by
  constructor
  · cases T
    simp [legacyTable,h]
  · unfold acceptRecords
    simp only [h,Bool.false_eq_true,ite_false]
    clear h T resolve
    induction records with
    | nil => rfl
    | cons rec rest ih => exact ih

/-- 振り分けた使用地点で、全具体化に対する位置0の被覆がある。 -/
theorem record_ranges {resolve records rec c o}
    (ha : acceptRecords resolve records = .ok ()) (hr : rec ∈ records)
    (hd : dispatched resolve records rec.site.key = true) (hs : source? resolve rec = some (c,o))
    {θ r} (hi : close θ o.index = some r) :
    ∃ contract target, c.ranges[0]? = some contract ∧ close θ contract = some target ∧ target.Covers r := by
  have h := (at_dispatch_total (T := ⟨fun _ => none,fun _ => none⟩) ha hd).2 rec hr rfl
  simp only [acceptRecord,hs] at h
  exact acceptCall_sound h hi

/-- 追加の具体の到達で、認定した同じ値の保持対象は契約に属する。 -/
theorem record_target {resolve records rec c o ok θ env i v}
    (ha : acceptRecords resolve records = .ok ()) (hr : rec ∈ records)
    (hd : dispatched resolve records rec.site.key = true) (hs : source? resolve rec = some (c,o))
    (hm : rec.state.Models ok θ env) (hf : rec.state.checked? i = some o)
    (hv : env[i]? = some (some v)) :
    ∃ contract target ρ stored t, c.ranges[0]? = some contract ∧ close θ contract = some target ∧
      v = .checkedAt stored (some ρ) t none ∧ target.Mem ρ .path t ∧ ρ.Valid := by
  obtain ⟨r,ρ,stored,t,hi,he,hmem,hvalid⟩ := State.checked_models hm hf hv
  obtain ⟨contract,target,hc,ht,hcover⟩ := record_ranges ha hr hd hs hi
  exact ⟨contract,target,ρ,stored,t,hc,ht,he,hcover.mem ρ hmem,hvalid⟩

/-- 実行葉に接続した追加の到達と受理から、使用地点の保持対象への契約を得る。 -/
theorem acceptBody_target {ok resolve L key body θ env θ' env' site}
    (hne : ok ≠ "Result.Error") (ha : acceptBody ok resolve L key body = .ok ())
    (reach : AtScopeReach ok resolve key θ env body θ' env' site)
    (hd : dispatched resolve (bodyRecords ok resolve L key body) site.key = true) :
    ∃ rec, rec ∈ bodyRecords ok resolve L key body ∧ rec.site = site ∧
      ∀ c o, source? resolve rec = some (c,o) →
        ∃ i, c.args = [.loc i] ∧ ∀ v, env'[i]? = some (some v) →
          ∃ contract target ρ stored t, c.ranges[0]? = some contract ∧ close θ' contract = some target ∧
            v = .checkedAt stored (some ρ) t none ∧ target.Mem ρ .path t ∧ ρ.Valid := by
  obtain ⟨rec,hr,hs,hm⟩ := analyzeBody_sound (scope := ⟨[],0⟩) hne L reach
  refine ⟨rec,hr,hs,?_⟩
  intro c o hc
  obtain ⟨i,hi,hf⟩ := source_local hc
  refine ⟨i,hi,?_⟩
  intro v hv
  exact record_target ha hr (by simpa only [hs] using hd) hc hm hf hv

end Benitoite.Release.Refinement.Surface.AtScopeAccept
