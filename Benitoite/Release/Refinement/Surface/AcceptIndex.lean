import Std.Data.HashMap
import Benitoite.Release.Refinement.Surface.ScopeAccept
import Benitoite.Release.Refinement.Surface.OpenScopeAccept
import Benitoite.Release.Refinement.Surface.AtScopeAccept

/-! # 受理の段の索引

受理の段は、同じ本体の出現・記録を番号で何度も引く。リストの版（`find?`・`filter`・`lookup`）は引くたびに
全体を辿るので、本体ごとに一度だけ番号から値への表を作って引く版を置き、リストの版と同じ値を返すことを示す。
入口の `CheckAccept.acceptDef`・`acceptFn` は、この版を `@[csimp]` の等号で実行に使う。
受理の定義と健全性の定理はリストの版のまま変えない（設計書 07-04「Tools and locations」）。
-/
namespace Benitoite.Release.Refinement.Surface.AcceptIndex
open Benitoite.Scope.Inference (Key ScopeTable ScopeState)
open Benitoite.Scope.Domain (Kind)
open ScopeState ScopeLower ScopeAccept

/-- 出現の番号のハッシュ値。定義名と前順の番号の両方を混ぜる。等号は導出した `DecidableEq` なので、
`LawfulBEq` から `LawfulHashable` が従う。 -/
instance : Hashable Interval.OperationKey where
  hash k := mixHash (hash k.definition) (hash k.surfacePreorder)

/-! ## 最初の一致の表 -/

/-- 同じ番号が複数あれば、リストで先に現れる値を残す（右から挿入する）。 -/
def firstIndex {β : Type} (l : List (Key × β)) : Std.HashMap Key β :=
  l.foldr (fun p m => m.insert p.1 p.2) ∅

theorem firstIndex_get? {β : Type} (l : List (Key × β)) (k : Key) :
    (firstIndex l)[k]? = (l.find? (fun p => decide (p.1 = k))).map (·.2) := by
  induction l with
  | nil => simp [firstIndex]
  | cons p rest ih =>
    simp only [firstIndex, List.foldr_cons] at ih ⊢
    rw [Std.HashMap.getElem?_insert]
    by_cases h : p.1 = k
    · simp [h]
    · simp [h, ih]

/-- `List.lookup` と同じ値を返す。 -/
theorem firstIndex_lookup {β : Type} (l : List (Key × β)) (k : Key) :
    (firstIndex l)[k]? = l.lookup k := by
  induction l with
  | nil => simp [firstIndex]
  | cons p rest ih =>
    obtain ⟨k', v⟩ := p
    simp only [firstIndex, List.foldr_cons] at ih ⊢
    rw [Std.HashMap.getElem?_insert]
    by_cases h : k' = k
    · subst h; simp [List.lookup]
    · have h' : (k == k') = false := by simp [Ne.symm h]
      simp [h, List.lookup, h', ih]

/-! ## 出現の解決 -/

/-- `CheckAccept.primResolve` が見つけた出現から解決先を作る照合と同じ形。 -/
def primAt : Option (Key × Expr) → Option ScopeState.Resolved
  | some (_, .call (.primName b _ _ _) _ _ _) => some ⟨.standard, b⟩
  | _ => none

/-- 本体の出現の番号から、その出現の解決先への表。 -/
def resolveMap (key : Key) (body : Block) : Std.HashMap Key (Option ScopeState.Resolved) :=
  firstIndex ((occurrences key body).map fun p => (p.1, primAt (some p)))

def resolveLookup (m : Std.HashMap Key (Option ScopeState.Resolved)) (k : Key) : Option ScopeState.Resolved :=
  match m[k]? with
  | some r => r
  | none => none

theorem resolveLookup_eq (key : Key) (body : Block) (k : Key) :
    resolveLookup (resolveMap key body) k =
      primAt ((occurrences key body).find? (fun p => decide (p.1 = k))) := by
  unfold resolveLookup resolveMap
  rw [firstIndex_get?, List.find?_map]
  simp only [Function.comp_def]
  cases (occurrences key body).find? (fun p => decide (p.1 = k)) with
  | none => rfl
  | some p => rfl

/-! ## At の振り分け -/

open AtScopeLower AtScopeAccept in
/-- 番号ごとに、記録が一つ以上あり全記録で由来を認定できるかを持つ。記録のない番号は表にない。 -/
def dispatchIndex (resolve : Resolve) (records : AtScopeLower.Records) : Std.HashMap Key Bool :=
  records.foldr (fun rec m =>
    m.insert rec.site.key ((source? resolve rec).isSome && m.getD rec.site.key true)) ∅

def dispatchedIx (m : Std.HashMap Key Bool) (k : Key) : Bool :=
  match m[k]? with
  | some b => b
  | none => false

open AtScopeLower AtScopeAccept in
private theorem dispatchIndex_get? (resolve : Resolve) (records : AtScopeLower.Records) (k : Key) :
    (dispatchIndex resolve records)[k]? =
      if (recordsAt records k).isEmpty then none
      else some ((recordsAt records k).all (fun rec => (source? resolve rec).isSome)) := by
  induction records with
  | nil => simp [dispatchIndex, recordsAt]
  | cons rec rest ih =>
    simp only [dispatchIndex, List.foldr_cons] at ih ⊢
    rw [Std.HashMap.getElem?_insert]
    by_cases h : rec.site.key = k
    · subst h
      have hcons : recordsAt (rec :: rest) rec.site.key = rec :: recordsAt rest rec.site.key := by
        simp [recordsAt]
      rw [hcons, Std.HashMap.getD_eq_getD_getElem?, ih]
      cases recordsAt rest rec.site.key <;> simp
    · have hskip : recordsAt (rec :: rest) k = recordsAt rest k := by simp [recordsAt, h]
      rw [hskip]
      simp [h, ih]

open AtScopeLower AtScopeAccept in
theorem dispatchedIx_eq (resolve : Resolve) (records : AtScopeLower.Records) (k : Key) :
    dispatchedIx (dispatchIndex resolve records) k = dispatched resolve records k := by
  unfold dispatchedIx dispatched
  rw [dispatchIndex_get?]
  by_cases he : (recordsAt records k).isEmpty <;> simp [he]

open AtScopeLower AtScopeAccept in
/-- `AtScopeAccept.acceptRecords` の、振り分けを表で引く版。 -/
def acceptRecordsIx (resolve : Resolve) (records : AtScopeLower.Records) (m : Std.HashMap Key Bool) :
    Except (Key × CoverFailure) Unit :=
  allOk records fun rec =>
    if dispatchedIx m rec.site.key then
      match acceptRecord resolve rec with
      | .ok () => .ok ()
      | .error reason => .error (rec.site.key, reason)
    else .ok ()

open AtScopeLower AtScopeAccept in
theorem acceptRecords_eq_ix (resolve : Resolve) (records : AtScopeLower.Records) :
    acceptRecords resolve records = acceptRecordsIx resolve records (dispatchIndex resolve records) := by
  simp only [acceptRecords, acceptRecordsIx, dispatchedIx_eq]
  rfl

/-- `AtScopeAccept.legacyTable` の、振り分けを表で引く版。 -/
def legacyTableIx (T : ScopeTable Refinement.Val) (m : Std.HashMap Key Bool) : ScopeTable Refinement.Val :=
  { T with apiAt := fun k => if dispatchedIx m k then none else T.apiAt k }

open AtScopeLower AtScopeAccept in
theorem legacyTable_eq_ix (T : ScopeTable Refinement.Val) (resolve : Resolve) (records : AtScopeLower.Records) :
    legacyTable T resolve records = legacyTableIx T (dispatchIndex resolve records) := by
  simp only [legacyTable, legacyTableIx, dispatchedIx_eq]

/-! ## 旧の記録の状態 -/

/-- 番号ごとの記録の状態の列。リストの順を保つ（右から前置する）。 -/
def statesIndex (records : ScopeLower.Records) : Std.HashMap Key (List ScopeState) :=
  records.foldr (fun p m => m.insert p.1 (p.2 :: m.getD p.1 [])) ∅

theorem statesIndex_getD (records : ScopeLower.Records) (k : Key) :
    (statesIndex records).getD k [] = statesAt records k := by
  induction records with
  | nil => simp [statesIndex, statesAt]
  | cons p rest ih =>
    simp only [statesIndex, List.foldr_cons] at ih ⊢
    rw [Std.HashMap.getD_insert]
    by_cases h : p.1 = k
    · subst h; simp [statesAt, ih]
    · simp [h, statesAt, ih]

/-- 番号 k の状態だけを持つ短い記録の列。 -/
def localRecords (m : Std.HashMap Key (List ScopeState)) (k : Key) : ScopeLower.Records :=
  (m.getD k []).map fun st => (k, st)

theorem statesAt_localRecords (m : Std.HashMap Key (List ScopeState)) (k : Key) :
    statesAt (localRecords m k) k = m.getD k [] := by
  unfold statesAt localRecords
  induction m.getD k [] with
  | nil => rfl
  | cons st rest ih => simp_all

/-- 一つの出現の受理は、記録のうち同じ番号の状態の列だけで決まる。 -/
theorem acceptOccurrence_congr {T : ScopeTable Refinement.Val} {r₁ r₂ : ScopeLower.Records} {exceeded : Bool}
    {k : Key} (h : statesAt r₁ k = statesAt r₂ k) (e : Expr) :
    acceptOccurrence T r₁ exceeded k e = acceptOccurrence T r₂ exceeded k e := by
  have hc : ∀ xs rs, acceptCall T r₁ exceeded k xs rs = acceptCall T r₂ exceeded k xs rs := by
    intro xs rs
    unfold acceptCall
    rw [h]
  have hn : ∀ rule xs ix, nonAbsoluteReason T r₁ exceeded rule k xs ix =
      nonAbsoluteReason T r₂ exceeded rule k xs ix := by
    intro rule xs ix
    unfold nonAbsoluteReason
    rw [h]
  cases e <;> try rfl
  rename_i callee _ _ _
  cases callee <;> try rfl
  simp only [acceptOccurrence, hc, hn]

theorem acceptOccurrence_local (T : ScopeTable Refinement.Val) (records : ScopeLower.Records) (exceeded : Bool)
    (k : Key) (e : Expr) :
    acceptOccurrence T records exceeded k e =
      acceptOccurrence T (localRecords (statesIndex records) k) exceeded k e :=
  acceptOccurrence_congr (by rw [statesAt_localRecords, statesIndex_getD]) e

/-- `ScopeAccept.acceptBody` の出現の照合を、解析の結果と状態の表から行う。`atExceeded` は同じ本体の At の解析の
最後の Run の超過である。 -/
def closedAcceptIx (T : ScopeTable Refinement.Val) (result : Run × ScopeLower.Records)
    (states : Std.HashMap Key (List ScopeState)) (occ : List (Key × Expr)) (atExceeded : Bool := false) :
    Except (Key × CoverFailure) Unit :=
  let exceeded := result.1.exceeded.isSome || atExceeded
  allOk occ fun p =>
    match acceptOccurrence T (localRecords states p.1) exceeded p.1 p.2 with
    | .ok () => .ok ()
    | .error f => .error (p.1, f)

theorem acceptBody_eq_ix (ok : ConName) (T : ScopeTable Refinement.Val) (L : Limits) (key : Key)
    (scope : Interval.BindingScope) (body : Block) (atExceeded : Bool) :
    ScopeAccept.acceptBody ok T L key scope body atExceeded =
      closedAcceptIx T (analyzeBody ok T L key scope body)
        (statesIndex (analyzeBody ok T L key scope body).2) (occurrences key body) atExceeded := by
  simp only [ScopeAccept.acceptBody, closedAcceptIx, ← acceptOccurrence_local]
  rfl

/-! ## 開いた範囲の受理 -/

open OpenScopeAccept in
/-- `OpenScopeAccept.acceptBody` の、解析・状態・選択を本体ごとに一度だけ作る版。 -/
def openAcceptBodyIx (rules : List Rule) (ks : List Kind) (params : List Ty)
    (ok : ConName) (T : ScopeTable Refinement.Val) (L : Limits)
    (key : Key) (scope : Interval.BindingScope) (body : Block) (atExceeded : Bool := false) :
    Except (Key × CoverFailure) Unit :=
  let result := analyzeBody ok T L key scope body
  let occ := occurrences key body
  let states := statesIndex result.2
  if ks.isEmpty && (closedAcceptIx T result states occ atExceeded).toBool then .ok () else
  let sel := firstIndex (selections rules params key body)
  allOk occ fun pair =>
    let selected := if (T.ruleAt pair.1).isSome then sel[pair.1]? else none
    let checked := match selected with
      | some s => acceptSelection ks s
      | none => acceptOccurrence T (localRecords states pair.1) (result.1.exceeded.isSome || atExceeded)
          pair.1 pair.2
    match checked with
    | .ok () => .ok ()
    | .error f => .error (pair.1, f)

open OpenScopeAccept in
theorem openAcceptBody_eq_ix (rules : List Rule) (ks : List Kind) (params : List Ty)
    (ok : ConName) (T : ScopeTable Refinement.Val) (L : Limits)
    (key : Key) (scope : Interval.BindingScope) (body : Block) (atExceeded : Bool) :
    OpenScopeAccept.acceptBody rules ks params ok T L key scope body atExceeded =
      openAcceptBodyIx rules ks params ok T L key scope body atExceeded := by
  simp only [OpenScopeAccept.acceptBody, openAcceptBodyIx, acceptBody_eq_ix, firstIndex_lookup,
    ← acceptOccurrence_local]
  rfl

end Benitoite.Release.Refinement.Surface.AcceptIndex
