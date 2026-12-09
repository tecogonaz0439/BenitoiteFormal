import Benitoite.Release.Refinement.Semantics
import Lean.Data.Json

/-! # 単一タスクの資源記録の検査 -/
namespace Benitoite.Release.Refinement.ResourceTraceCheck

open Lean

structure Request where
  method : String
  path : String
  deriving DecidableEq

inductive Entry where
  | reader (closed : Bool)
  | writer (path : String) (closed : Bool) (failure : Option String)
  | exchange (request : Request) (closed responded : Bool)
  deriving DecidableEq

inductive Result where
  | ok
  | issued (id : Nat)
  | ioError (reason : String)
  | networkError (reason : String)
  | stop (reason : String)
  deriving DecidableEq

structure Row where
  seq : Nat
  key : String
  kind : String
  id : Nat
  argument : String
  before : Option Entry
  after : Option Entry
  result : Result
  event : String
  targets : List String
  releaseStarted : Bool
  deriving DecidableEq

structure Input where
  name : String
  initial : List Entry
  rows : List Row

def Entry.kind : Entry → ResourceKind
  | .reader _ => .reader
  | .writer .. => .writer
  | .exchange .. => .exchange

def Entry.closed : Entry → Bool
  | .reader closed | .writer _ closed _ | .exchange _ closed _ => closed

/-- 解放済みの Writer に残る先行失敗は、解放後のどの観測にも現れない。
資源の規則は内容を保つが、処理系は解放とともにハンドルと先行失敗を手放す。 -/
def Entry.observed : Entry → Entry
  | .writer path true _ => .writer path true none
  | entry => entry

private def Row.observed (row : Row) : Row :=
  { row with before := row.before.map Entry.observed, after := row.after.map Entry.observed }

def Request.value (request : Request) : Val :=
  .con "Benitoite.Network.Http.Request" []
    [.const (.string request.method), .const (.string request.path), .list [], .list [], .bytesV []]

def Entry.model (id : Nat) (entry : Entry) : ResourceEntry :=
  ⟨.opaque entry.kind.opaqueName id, if entry.closed then .closed else .open,
   match entry with
   | .reader _ => .reader
   | .writer _ _ failure => .writer (failure.map fun reason => ⟨id, reason⟩)
   | .exchange request _ responded =>
       .exchange request.value (if responded then .responded else .awaitingResponse)⟩

def resource (kind : ResourceKind) (id : Nat) : Val := .const (.opaque kind.opaqueName id)

def Result.outcome (kind : ResourceKind) (id : Nat) (errorType : OpaqueName) : Result → Outcome
  | .ok => .val (.con "Result.Ok" [.base .unit, .opaque errorType (.fixed .top)] [.const .unit])
  | .issued n => .val (.con "Result.Ok"
      [.opaque kind.opaqueName (.fixed .top), .opaque errorType (.fixed .top)] [resource kind n])
  | .ioError _ | .networkError _ => .val (.con "Result.Error"
      [.base .unit, .opaque errorType (.fixed .top)] [.const (.opaque errorType id)])
  | .stop reason => .err reason

structure Table where
  next : Nat
  entries : Nat → Option Entry

def Table.model (table : Table) : ResourceState :=
  fun id => (table.entries id).map (Entry.model id)

def Table.set (table : Table) (id : Nat) (entry : Entry) : Table :=
  {table with entries := fun key => if key = id then some entry else table.entries key}

def Table.initial (entries : List Entry) : Table :=
  ⟨entries.length, (fun id => entries[id]?)⟩

private theorem Table.set_model (table : Table) (id : Nat) (entry : Entry) :
    (table.set id entry).model = table.model.set id (entry.model id) := by
  funext key
  by_cases h : key = id
  · subst key
    simp [Table.model, Table.set, ResourceState.set]
  · simp [Table.model, Table.set, ResourceState.set, h]

private theorem Table.entryFor (table : Table) {id : Nat} {entry : Entry}
    (found : table.entries id = some entry) :
    table.model.EntryFor entry.kind (resource entry.kind id) id (entry.model id) :=
  ⟨rfl, by simp [Table.model, found], by cases entry <;> rfl⟩

/-- 記録の再検査に使う応答表。任意の応答表は、資源の関係が許す応答の一部だけを持てる。 -/
def responses : Builtins.StatefulResponses where
  ioResponse := fun key _ _ args R out targets R' =>
    ∃ op, ResourceOperation.lookup key = some (.io op) ∧ op.Response args R out R' ∧
      (match op with
       | .openReader | .writeWriter => ∃ path, targets = [.path [path]]
       | .respond => targets = []
       | _ => False)
  resourceResponse := fun key _ _ _ args R out err R' =>
    ∃ fn, ResourceOperation.lookup key = some (.call fn) ∧ fn.Response args R out err R'
  releaseResponse := fun value R out R' =>
    ∃ kind : ResourceKind, (∃ id, value = resource kind id) ∧
      ∀ B : Builtins, B.AutomaticRelease kind.opaqueName value R out R'

inductive IOCall where
  | openReader | writeWriter | respond

def IOCall.key : IOCall → String
  | .openReader => "File.openReader"
  | .writeWriter => "File.write"
  | .respond => "Http.respond"

def IOCall.args (call : IOCall) (id : Nat) (argument : String) : List Val :=
  match call with
  | .openReader => [.const (.string argument)]
  | .writeWriter => [resource .writer id, .const (.string argument)]
  | .respond => [resource .exchange id, .con "Http.Response" []
      [.const (.integer ⟨200, by decide⟩), .list [],
        .bytesV (argument.toUTF8.data.toList.map UInt8.toNat)]]

def IOCall.outcome (call : IOCall) (id : Nat) (result : Result) : Outcome :=
  match call with
  | .openReader => result.outcome .reader id "IOError"
  | .writeWriter => result.outcome .writer id "IOError"
  | .respond => result.outcome .exchange id "NetworkError"

/-- 記録の引数、結果、観測から、構成の規則が読む応答を得る。 -/
inductive RowResponse (reply : Builtins.StatefulResponses) (row : Row)
    (before after : ResourceState) : Prop
  | io (call : IOCall) (key : row.key = call.key)
      (belongs : reply.ioResponse row.key [] [] (call.args row.id row.argument)
        before (call.outcome row.id row.result) (row.targets.map fun path => .path [path]) after)
      (kind : row.kind = "io") (event : row.event = "io") (noRelease : row.releaseStarted = false)
  | close (resourceKind : ResourceKind) (err : Option ErrKind)
      (key : ResourceOperation.lookup row.key = some (.call (.close resourceKind)))
      (belongs : reply.resourceResponse row.key [] [] [] [resource resourceKind row.id]
        before (row.result.outcome resourceKind row.id "IOError") err after)
      (closed : before.Close resourceKind (resource resourceKind row.id)
        (if row.releaseStarted then .released err else .alreadyClosed) after)
      (kind : row.kind = "close") (event : row.event = "release") (targets : row.targets = [])
  | automatic (resourceKind : ResourceKind) (out : ReleaseOutcome)
      (belongs : reply.releaseResponse (resource resourceKind row.id) before out after)
      (key : row.key = "with.release") (kind : row.kind = "automatic")
      (result : row.result = .ok) (success : out = .alreadyClosed ∨ out = .released none)
      (event : row.event = match out.event (resource resourceKind row.id) with
        | none => "none" | some _ => "release")
      (started : row.releaseStarted = (out.event (resource resourceKind row.id)).isSome)
      (targets : row.targets = [])

private theorem RowResponse.observed {reply row before after}
    (h : RowResponse reply row before after) : RowResponse reply row.observed before after := by
  cases h with
  | io call key belongs kind event noRelease => exact .io call key belongs kind event noRelease
  | close resourceKind err key belongs closed kind event targets =>
    exact .close resourceKind err key belongs closed kind event targets
  | automatic resourceKind out belongs key kind result success event started targets =>
    exact .automatic resourceKind out belongs key kind result success event started targets

private theorem RowResponse.of_observed {reply row before after}
    (h : RowResponse reply row.observed before after) : RowResponse reply row before after := by
  cases h with
  | io call key belongs kind event noRelease => exact .io call key belongs kind event noRelease
  | close resourceKind err key belongs closed kind event targets =>
    exact .close resourceKind err key belongs closed kind event targets
  | automatic resourceKind out belongs key kind result success event started targets =>
    exact .automatic resourceKind out belongs key kind result success event started targets

private structure Candidate (before : Table) where
  after : Table
  row : Row
  delta : row.before = before.entries row.id ∧ row.after = after.entries row.id
  sound : RowResponse responses row before.model after.model

private def makeIO (before after : Table) (seq id : Nat)
    (call : IOCall) (argument : String) (result : Result) (targets : List String)
    (valid : responses.ioResponse call.key [] [] (call.args id argument)
      before.model (call.outcome id result) (targets.map fun path => .path [path]) after.model) :
    Candidate before :=
  ⟨after, ⟨seq, call.key, "io", id, argument, before.entries id, after.entries id, result,
    "io", targets, false⟩, ⟨rfl, rfl⟩, .io call rfl valid rfl rfl rfl⟩

private def makeClose (before after : Table) (seq id : Nat)
    (key : String) (kind : ResourceKind) (result : Result) (err : Option ErrKind) (started : Bool)
    (classified : ResourceOperation.lookup key = some (.call (.close kind)))
    (closed : before.model.Close kind (resource kind id)
      (if started then .released err else .alreadyClosed) after.model)
    (valid : (ResourceFunction.close kind).Response [resource kind id]
      before.model (result.outcome kind id "IOError") err after.model) : Candidate before :=
  ⟨after, ⟨seq, key, "close", id, "", before.entries id, after.entries id, result,
    "release", [], started⟩, ⟨rfl, rfl⟩, .close kind err classified ⟨.close kind, classified, valid⟩
      closed rfl rfl rfl⟩

private def makeAutomatic (before after : Table) (seq id : Nat)
    (kind : ResourceKind) (out : ReleaseOutcome)
    (success : out = .alreadyClosed ∨ out = .released none)
    (valid : responses.releaseResponse (resource kind id) before.model out after.model) :
    Candidate before :=
  let event := out.event (resource kind id)
  ⟨after, ⟨seq, "with.release", "automatic", id, "", before.entries id, after.entries id, .ok,
    (match event with | none => "none" | some _ => "release"), [], event.isSome⟩, ⟨rfl, rfl⟩,
    .automatic kind out valid rfl rfl rfl success rfl rfl rfl⟩

private def pathValid (path : String) : Bool :=
  !path.isEmpty && path != "." && path != ".." && !path.contains '/' && !path.contains '\\'

private def openReader (before : Table) (seq : Nat) (path : String) :
    Except String (Candidate before) := do
  unless pathValid path do throw "invalid observed file name"
  let id := before.next
  if fresh : before.entries id = none then
    let entry : Entry := .reader false
    let after := {before.set id entry with next := id + 1}
    let result := Result.issued id
    return makeIO before after seq id .openReader path result [path] ⟨.openReader, rfl, by
        apply Or.inl
        refine ⟨id, .reader, _, ?_, rfl, rfl, rfl, ?_⟩
        · simp [Table.model, fresh]
        · exact Table.set_model before id entry
      , ⟨path, rfl⟩⟩
  else throw "issued ID is already present"

private def closeReader (before : Table) (seq id : Nat) (closed : Bool)
    (found : before.entries id = some (.reader closed)) : Candidate before := by
  cases closed
  · let after := before.set id (.reader true)
    have hr : before.model.Close .reader (resource .reader id) (.released none) after.model := by
      rw [Table.set_model]
      exact .opened (before.entryFor found) rfl rfl
    exact makeClose before after seq id "File.closeReader" .reader .ok none true rfl hr
      ⟨_, _, rfl, hr, rfl, Or.inl ⟨_, rfl⟩⟩
  · have hr : before.model.Close .reader (resource .reader id) .alreadyClosed before.model :=
      .closed (before.entryFor found) rfl
    exact makeClose before before seq id "File.closeReader" .reader .ok none false rfl hr
      ⟨_, _, rfl, hr, rfl, Or.inl ⟨_, rfl⟩⟩

private def closeWriter (before : Table) (seq id : Nat) (path : String)
    (failure : Option String) (found : before.entries id = some (.writer path false failure))
    (result : Result) : Except String (Candidate before) := by
  let after := before.set id (.writer path true failure)
  cases failure with
  | none =>
    cases result with
    | ok =>
      have hr : before.model.Close .writer (resource .writer id) (.released none) after.model := by
        rw [Table.set_model]
        exact .opened (before.entryFor found) rfl (Or.inl rfl)
      exact .ok (makeClose before after seq id "File.closeWriter" .writer .ok none true rfl hr
        ⟨_, _, rfl, hr, rfl, Or.inl ⟨_, rfl⟩⟩)
    | ioError reason =>
      have hr : before.model.Close .writer (resource .writer id) (.released (some reason))
          after.model := by
        rw [Table.set_model]
        exact .opened (before.entryFor found) rfl (Or.inr ⟨reason, rfl⟩)
      exact .ok (makeClose before after seq id "File.closeWriter" .writer (.ioError reason)
        (some reason) true rfl hr ⟨_, _, rfl, hr, rfl, Or.inl ⟨_, _, rfl⟩⟩)
    | _ => exact .error "invalid result of File.closeWriter"
  | some reason =>
    have hr : before.model.Close .writer (resource .writer id) (.released (some reason)) after.model := by
      rw [Table.set_model]
      exact .opened (before.entryFor found) rfl rfl
    exact .ok (makeClose before after seq id "File.closeWriter" .writer (.ioError reason) (some reason)
      true rfl hr ⟨_, _, rfl, hr, rfl, Or.inl ⟨_, _, rfl⟩⟩)

private def writeWriter (before : Table) (seq id : Nat) (path text : String)
    (previous : Option String) (found : before.entries id = some (.writer path false previous))
    (result : Result) : Except String (Candidate before) := by
  have inTable := before.entryFor found
  cases previous with
  | none =>
    cases result with
    | ok =>
      exact .ok (makeIO before before seq id .writeWriter text .ok [path]
        ⟨.writeWriter, rfl, Or.inr ⟨id, (Entry.writer path false none).model id, none,
          ⟨_, rfl, inTable, rfl⟩, rfl, Or.inl ⟨rfl, Or.inl ⟨_, rfl⟩⟩⟩, ⟨path, rfl⟩⟩)
    | ioError reason =>
      let after := before.set id (.writer path false (some reason))
      refine .ok (makeIO before after seq id .writeWriter text (.ioError reason) [path] ⟨.writeWriter, rfl,
          Or.inr ⟨id, (Entry.writer path false none).model id, none, ⟨_, rfl, inTable, rfl⟩,
            rfl, Or.inr ⟨⟨id, reason⟩, Table.set_model _ _ _, Or.inl ⟨_, rfl⟩⟩⟩, ⟨path, rfl⟩⟩)
    | _ => exact .error "invalid result of File.write"
  | some reason =>
    exact .ok (makeIO before before seq id .writeWriter text (.ioError reason) [path]
      ⟨.writeWriter, rfl, Or.inr ⟨id, (Entry.writer path false (some reason)).model id, some ⟨id, reason⟩,
         ⟨_, rfl, inTable, rfl⟩, rfl, rfl, Or.inl ⟨_, rfl⟩⟩, ⟨path, rfl⟩⟩)

private def automaticReader (before : Table) (seq id : Nat) (closed : Bool)
    (found : before.entries id = some (.reader closed)) : Candidate before := by
  cases closed
  · let after := before.set id (.reader true)
    apply makeAutomatic before after seq id .reader (.released none) (Or.inr rfl)
    refine ⟨.reader, ⟨id, rfl⟩, fun _ => Or.inl ⟨.reader, .released none, rfl, ?_, rfl⟩⟩
    rw [Table.set_model]
    exact .opened (before.entryFor found) rfl rfl
  · exact makeAutomatic before before seq id .reader .alreadyClosed (Or.inl rfl)
      ⟨.reader, ⟨id, rfl⟩, fun _ => Or.inl ⟨.reader, .alreadyClosed, rfl,
        .closed (before.entryFor found) rfl, rfl⟩⟩

private def automaticExchange (before : Table) (seq id : Nat)
    (request : Request) (closed responded : Bool)
    (found : before.entries id = some (.exchange request closed responded)) : Candidate before := by
  cases closed
  · let after := before.set id (.exchange request true responded)
    apply makeAutomatic before after seq id .exchange (.released none) (Or.inr rfl)
    refine ⟨.exchange, ⟨id, rfl⟩, fun _ => Or.inl ⟨.exchange, .released none, rfl, ?_, rfl⟩⟩
    rw [Table.set_model]
    exact .opened (before.entryFor found) rfl (Or.inl rfl)
  · exact makeAutomatic before before seq id .exchange .alreadyClosed (Or.inl rfl)
      ⟨.exchange, ⟨id, rfl⟩, fun _ => Or.inl ⟨.exchange, .alreadyClosed, rfl,
        .closed (before.entryFor found) rfl, rfl⟩⟩

private def respond (before : Table) (seq id : Nat) (body : String)
    (request : Request) (closed responded : Bool)
    (found : before.entries id = some (.exchange request closed responded))
    (result : Result) : Except String (Candidate before) := by
  cases closed
  · cases responded
    · let after := before.set id (.exchange request false true)
      cases result with
      | ok =>
        exact .ok (makeIO before after seq id .respond body .ok []
          ⟨.respond, rfl, Or.inr ⟨id, (Entry.exchange request false false).model id, request.value,
            ⟨_, rfl, before.entryFor found, rfl⟩, rfl, Table.set_model _ _ _,
            Or.inl ⟨_, rfl⟩⟩, rfl⟩)
      | networkError reason =>
        exact .ok (makeIO before after seq id .respond body (.networkError reason) []
          ⟨.respond, rfl, Or.inr ⟨id, (Entry.exchange request false false).model id, request.value,
            ⟨_, rfl, before.entryFor found, rfl⟩, rfl, Table.set_model _ _ _,
            Or.inr (Or.inl ⟨_, _, rfl⟩)⟩, rfl⟩)
      | _ => exact .error "invalid result of first Http.respond"
    · exact .ok (makeIO before before seq id .respond body (.stop "responseSentTwice") [] ⟨.respond, rfl, Or.inl ⟨⟨_, rfl⟩, rfl⟩, rfl⟩)
  · exact .ok (makeIO before before seq id .respond body (.stop "releasedExchangeUsed") [] ⟨.respond, rfl, Or.inl ⟨⟨_, rfl⟩, rfl⟩, rfl⟩)

private def infer (before : Table) (seq : Nat) (row : Row) :
    Except String (Candidate before) :=
  if row.key = "File.openReader" then openReader before seq row.argument else
  match found : before.entries row.id with
  | none => .error "unknown resource ID"
  | some (.reader closed) =>
    if row.key = "File.closeReader" then .ok (closeReader before seq row.id closed found)
    else if row.key = "with.release" then .ok (automaticReader before seq row.id closed found)
    else .error "unexpected Reader call"
  | some (.writer path false failure) =>
    if row.key = "File.write" then writeWriter before seq row.id path row.argument failure found row.result
    else if row.key = "File.closeWriter" then closeWriter before seq row.id path failure found row.result
    else .error "unexpected Writer call"
  | some (.writer _ true _) => .error "unsupported call on closed Writer"
  | some (.exchange request closed responded) =>
    if row.key = "Http.respond" then respond before seq row.id row.argument request closed responded found row.result
    else if row.key = "with.release" then
      .ok (automaticExchange before seq row.id request closed responded found)
    else .error "unexpected Exchange call"

inductive Chain (reply : Builtins.StatefulResponses) : Table → List Row → Table → Prop
  | nil : Chain reply table [] table
  | cons : row.before.map Entry.observed = (before.entries row.id).map Entry.observed →
      row.after.map Entry.observed = (middle.entries row.id).map Entry.observed →
      RowResponse reply row before.model middle.model → Chain reply middle rows after →
      Chain reply before (row :: rows) after

structure Checked (before : Table) (rows : List Row) where
  last : Table
  sound : Chain responses before rows last

private def checkRows (before : Table) (seq : Nat) :
    (rows : List Row) → Except String (Checked before rows)
  | [] => .ok ⟨before, .nil⟩
  | row :: rows => do
    let candidate ← (infer before seq row).mapError fun e => s!"row {seq}: {e}"
    if equal : candidate.row.observed = row.observed then
      let tail ← checkRows candidate.after (seq + 1) rows
      have id : candidate.row.observed.id = row.observed.id := congrArg Row.id equal
      have head : RowResponse responses row.observed before.model candidate.after.model :=
        equal ▸ candidate.sound.observed
      have start : row.observed.before = (before.entries row.observed.id).map Entry.observed := by
        rw [← id]
        exact (congrArg Row.before equal).symm.trans
          (show candidate.row.observed.before = (before.entries candidate.row.observed.id).map Entry.observed from
            congrArg (Option.map Entry.observed) candidate.delta.1)
      have finish : row.observed.after = (candidate.after.entries row.observed.id).map Entry.observed := by
        rw [← id]
        exact (congrArg Row.after equal).symm.trans
          (show candidate.row.observed.after = (candidate.after.entries candidate.row.observed.id).map Entry.observed from
            congrArg (Option.map Entry.observed) candidate.delta.2)
      return ⟨tail.last, .cons start finish head.of_observed tail.sound⟩
    else
      throw s!"row {seq}: call, result, observation or resource delta differs"

private def validInitial : Entry → Bool
  | .reader closed => !closed
  | .writer path closed failure => pathValid path && !closed && failure.isNone
  | .exchange request closed responded =>
      !closed && !responded && !request.method.isEmpty && request.path.startsWith "/"

/-- 空でない記録を検査し、各行の終点を次の行の始点に使う応答の列を得る。 -/
private def checkWitness (input : Input) :
    Except String (Checked (.initial input.initial) input.rows) := do
  unless !input.name.isEmpty && !input.rows.isEmpty do throw "empty trace"
  unless input.initial.all validInitial do throw "invalid initial resource"
  checkRows (.initial input.initial) 0 input.rows

def checkResourceTrace (input : Input) : Except String Table :=
  (checkWitness input).map (·.last)

theorem checkResourceTrace_sound {P : Program} {B : Builtins} {input : Input} {last : Table}
    (initial : ResourceWF P B (Table.initial input.initial).model)
    (success : checkResourceTrace input = .ok last) :
    ResourceWF P B (Table.initial input.initial).model ∧
      Chain responses (Table.initial input.initial) input.rows last := by
  refine ⟨initial, ?_⟩
  unfold checkResourceTrace at success
  cases found : checkWitness input with
  | error err => simp [found, Except.map] at success
  | ok checked =>
    have same : checked.last = last := by simpa [found, Except.map] using success
    exact same ▸ checked.sound

/-- 明示 close が成功値を返す一段の事象は、既解放の呼出しでも一件である。 -/
theorem RowResponse.closeConfigStep {P : Program} {B : Builtins} {σ : PathEnv}
    {reply row R R' sg} (h : RowResponse reply row R R') (call : row.kind = "close")
    (ok : row.result = .ok) (sig : B.sig row.key = some sg) (kind : sg.kind = .resourceClose) :
    ∃ k err, ConfigStep P B σ reply
      (.run (Closure.pure (.app (.prim row.key [] [] []) [resource k row.id])) [] Store.empty, R)
      (some (.release (resource k row.id) err))
      (.run (Closure.pure (.ret (Val.con "Result.Ok"
        [.base .unit, .opaque "IOError" (.fixed .top)] [.const .unit]))) [] Store.empty, R') := by
  cases h with
  | io _ _ _ hkind _ _ => simp [call] at hkind
  | automatic _ _ _ _ hkind _ _ _ _ _ => simp [call] at hkind
  | close k err classified belongs _ _ _ _ =>
    refine ⟨k, err, ?_⟩
    rw [ok] at belongs
    exact .E_ResourceClose (ts := []) (es := []) (rs := []) rfl sig kind classified belongs

/-- 解放の枠を通る復帰の一段に、記録から検査した応答を使う。 -/
theorem RowResponse.automaticConfigStep {P : Program} {B : Builtins} {σ : PathEnv}
    {reply row R R'} (h : RowResponse reply row R R') (call : row.kind = "automatic") :
    ∃ k, ConfigStep P B σ reply
      (.run (Closure.pure (.ret (.const .unit))) [.release (resource k row.id)] Store.empty, R)
      (if row.releaseStarted then some (.release (resource k row.id) none) else none)
      (.run (Closure.pure (.ret (.const .unit))) [] Store.empty, R') := by
  cases h with
  | io _ _ _ hkind _ _ => simp [call] at hkind
  | close _ _ _ _ _ hkind _ _ => simp [call] at hkind
  | automatic k out belongs _ _ _ success _ started _ =>
    refine ⟨k, ?_⟩
    rcases success with h | h
    · subst out
      change row.releaseStarted = false at started
      rw [started]
      exact ConfigStep.E_Release (out := .alreadyClosed) rfl belongs
    · subst out
      change row.releaseStarted = true at started
      rw [started]
      exact ConfigStep.E_Release (out := .released none) rfl belongs

/-- 停止を返す IO の記録から、同じ停止と対象の観測を持つ一段を得る。 -/
theorem RowResponse.ioStopConfigStep {P : Program} {B : Builtins} {σ : PathEnv}
    {reply row R R' sg reason} (h : RowResponse reply row R R') (kind : row.kind = "io")
    (result : row.result = .stop reason) (sig : B.sig row.key = some sg) (io : sg.kind = .io) :
    ∃ call : IOCall, row.key = call.key ∧
      ConfigStep P B σ reply
        (.run (Closure.pure (.app (.prim row.key [] [] []) (call.args row.id row.argument)))
          [] Store.empty, R)
        (some (.io row.key (call.args row.id row.argument) (.err reason)
          (row.targets.map fun path => .path [path])))
        (.error [reason] [] Store.empty, R') := by
  cases h with
  | close _ _ _ _ _ hkind _ _ => simp [kind] at hkind
  | automatic _ _ _ _ hkind _ _ _ _ _ => simp [kind] at hkind
  | io call key belongs _ _ _ =>
    refine ⟨call, key, ?_⟩
    have stop : call.outcome row.id row.result = .err reason := by
      rw [result]
      cases call <;> rfl
    rw [stop] at belongs
    have view : (Closure.pure (.app (.prim row.key [] [] []) (call.args row.id row.argument))).view =
        .app (.prim row.key [] [] []) (call.args row.id row.argument) := by
      cases call <;> rfl
    exact .E_IOErr (ts := []) (es := []) (rs := []) view sig (.inl io) (by simp [NoHandler]) belongs

private def object (j : Json) (fields : List String) : Except String Unit := do
  let kvs ← j.getObj?
  unless kvs.size = fields.length do throw s!"expected precisely these fields: {fields}"
  for name in fields do
    let _ ← j.getObjVal? name
    pure ()

private def optional (decode : Json → Except String α) : Json → Except String (Option α)
  | .null => .ok none
  | j => some <$> decode j

private def array (decode : Json → Except String α) (j : Json) : Except String (List α) := do
  (← j.getArr?).toList.mapM decode

private def decodeRequest (j : Json) : Except String Request := do
  object j ["method", "path"]
  return ⟨← (← j.getObjVal? "method").getStr?, ← (← j.getObjVal? "path").getStr?⟩

private def decodeEntry (j : Json) : Except String Entry := do
  object j ["kind", "closed", "failure", "request", "responded", "path"]
  let closed ← (← j.getObjVal? "closed").getBool?
  let responded ← (← j.getObjVal? "responded").getBool?
  let failure ← optional Json.getStr? (← j.getObjVal? "failure")
  let request ← optional decodeRequest (← j.getObjVal? "request")
  let path ← optional Json.getStr? (← j.getObjVal? "path")
  match ← (← j.getObjVal? "kind").getStr?, failure, request, responded, path with
  | "reader", none, none, false, none => return .reader closed
  | "writer", failure, none, false, some path =>
    unless pathValid path do throw "invalid Writer path"
    return .writer path closed failure
  | "exchange", none, some request, responded, none => return .exchange request closed responded
  | _, _, _, _, _ => throw "inconsistent resource kind and contents"

private def decodeResult (j : Json) : Except String Result := do
  object j ["tag", "detail"]
  let detail ← j.getObjVal? "detail"
  match ← (← j.getObjVal? "tag").getStr?, detail with
  | "ok", .null => pure .ok
  | "issued", detail => Result.issued <$> detail.getNat?
  | "ioError", detail => Result.ioError <$> detail.getStr?
  | "networkError", detail => Result.networkError <$> detail.getStr?
  | "stop", detail => Result.stop <$> detail.getStr?
  | _, _ => throw "invalid result tag or detail"

private def decodeRow (j : Json) : Except String Row := do
  object j ["seq", "key", "kind", "id", "argument", "before", "after", "result", "event",
    "targets", "releaseStarted"]
  return ⟨← (← j.getObjVal? "seq").getNat?, ← (← j.getObjVal? "key").getStr?,
    ← (← j.getObjVal? "kind").getStr?, ← (← j.getObjVal? "id").getNat?,
    ← (← j.getObjVal? "argument").getStr?, ← optional decodeEntry (← j.getObjVal? "before"),
    ← optional decodeEntry (← j.getObjVal? "after"), ← decodeResult (← j.getObjVal? "result"),
    ← (← j.getObjVal? "event").getStr?, ← array Json.getStr? (← j.getObjVal? "targets"),
    ← (← j.getObjVal? "releaseStarted").getBool?⟩

def decodeInput (j : Json) : Except String Input := do
  object j ["version", "case", "initial", "rows"]
  let version ← (← j.getObjVal? "version").getStr?
  unless version = "resource-trace-v1" do throw s!"unsupported resource trace version: {version}"
  return ⟨← (← j.getObjVal? "case").getStr?, ← array decodeEntry (← j.getObjVal? "initial"),
    ← array decodeRow (← j.getObjVal? "rows")⟩

end Benitoite.Release.Refinement.ResourceTraceCheck
