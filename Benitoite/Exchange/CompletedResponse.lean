import Benitoite.Exchange.StandardCatalog
import Benitoite.Release.Refinement.Surface.PredicateSimulationResourceCalls
import Benitoite.Release.Refinement.Surface.PredicateSimulationConfigReplies

namespace Benitoite.Release.Refinement.CompletedResponseExamples

open Scope.Signature
open Surface.PredicateSimulation

/-! # カタログの仮定側の応答契約

仮定側の純粋な組込みと、外部へ操作を委ねる IO には失敗を返す。資源の状態に結果が定められている場合は
規則に従う。開いた Listener はポート番号、開いた Exchange は保持している要求を返す。解放は資源表を更新する。
-/

private def failure : ErrKind := "example external failure"

private theorem close_total (R : ResourceState) (kind : ResourceKind) (v : Val) :
    ∃ result R', R.Close kind v result R' := by
  classical
  by_cases h : ∃ id e, R.EntryFor kind v id e
  · obtain ⟨id, entry, found⟩ := h
    cases status : entry.status with
    | «open» =>
      have possible : ∃ err, (match entry.contents with
        | .reader => err = none
        | .writer (some f) => err = some f.reason
        | .writer none | .listener _ | .exchange _ _ => err = none ∨ ∃ r, err = some r) := by
        cases contents : entry.contents with
        | reader => exact ⟨none, rfl⟩
        | writer err =>
          cases err with
          | none => exact ⟨none, Or.inl rfl⟩
          | some f => exact ⟨some f.reason, rfl⟩
        | listener _ | exchange _ _ => exact ⟨none, Or.inl rfl⟩
      obtain ⟨err, closeError⟩ := possible
      exact ⟨_, _, .opened found status closeError⟩
    | closed => exact ⟨_, _, .closed found status⟩
  · exact ⟨.invalid failure, R, .invalid fun id e h' => h ⟨id, e, h'⟩⟩

private theorem close_preserves {P B R R' kind v result} (wf : ResourceWF P B R)
    (h : ResourceState.Close R kind v result R') : ResourceWF P B R' := by
  cases h with
  | closed _ _ | invalid _ => exact wf
  | @opened id entry err found status error =>
    obtain ⟨bound, finite⟩ := wf.1
    refine ⟨⟨max bound (id + 1), ?_⟩, ?_⟩
    · intro key above
      have ne : key ≠ id := by omega
      simp only [ResourceState.set, ite_eq_right ne]
      exact finite key (by omega)
    · intro key e atKey
      by_cases same : key = id
      · subst key
        simp only [ResourceState.set, ite_true, Option.some.injEq] at atKey
        subst e
        exact wf.2 id entry found.2.1
      · exact wf.2 key e (by simpa only [ResourceState.set, ite_eq_right same] using atKey)

private theorem failure_typed {P B Ψ ws a} :
    Outcome.Typed P B Ψ (.err failure) a ∧
      AdequateResult ws (.err failure) ∧ (.err failure : Outcome).RangesPreserved ws := by
  refine ⟨trivial, fun _ _ _ => trivial, ?_⟩
  intro _ _ h
  cases h

private theorem one_value {P B Ψ b sg ts es rs ws a e n o ix}
    (names : sg.names = [n]) (params : sg.params = [.opaque o ix])
    (args : BuiltinArgs P B Ψ b sg ts es rs ws a e) : ∃ v, ws = [v] := by
  obtain ⟨v, _, eq, _, _⟩ := resource_args names params args
  exact ⟨v, eq⟩

open Scope.Domain (Target) in
private def observations (shape : IOShape) (ws : List Val) : List Target :=
  match shape with
  | .single _ p => ((ws[p]?).bind Val.target?).toList
  | .untargeted | .topTargeted _ => []

private theorem observations_valid (sg : PrimSig) (ws : List Val) :
    ShapeTargets Val.target? (sg.shapeAt ws) ws (observations sg.shape ws) := by
  cases shape : sg.shape with
  | untargeted => simp [PrimSig.shapeAt, shape, observations, ShapeTargets]
  | topTargeted k => simp [PrimSig.shapeAt, shape, observations, ShapeTargets]
  | single k p =>
    cases target : (ws[p]?).bind Val.target? with
    | none => simp [PrimSig.shapeAt, shape, observations, target, ShapeTargets]
    | some t => simp [PrimSig.shapeAt, shape, observations, target, ShapeTargets]

private theorem targetsAt {source rows xs ys} (related : Values source rows xs ys) (p : Nat) :
    (xs[p]?).bind Val.target? = (ys[p]?).bind Val.target? := by
  induction p generalizing xs ys with
  | zero => exact related.firstTarget
  | succ p ih =>
    cases related with
    | nil => rfl
    | cons _ tail => exact ih tail

private theorem observations_related {source rows xs ys} (related : Values source rows xs ys)
    (shape : IOShape) : observations shape xs = observations shape ys := by
  cases shape with
  | untargeted | topTargeted _ => rfl
  | single k p =>
    have targets := targetsAt related p
    simp [observations, targets]

private def OpenAt (R : ResourceState) (kind : ResourceKind) (ws : List Val)
    (id : Nat) (entry : ResourceEntry) : Prop :=
  ∃ v, ws[0]? = some v ∧ R.EntryFor kind v id entry ∧ entry.status = .open

private theorem io_failure_total (op : ResourceIO) (ws : List Val) (R : ResourceState)
    (notPort : op ≠ .listenerPort) : op.Response ws R (.err failure) R := by
  classical
  cases op with
  | openReader | openWriter | listen => exact .inr ⟨.inr ⟨failure, rfl⟩, rfl⟩
  | readReader => exact ⟨rfl, .inr ⟨failure, rfl⟩⟩
  | respond => exact .inl ⟨⟨failure, rfl⟩, rfl⟩
  | listenerPort => exact (notPort rfl).elim
  | writeWriter =>
    by_cases opened : ∃ id entry, OpenAt R .writer ws id entry
    · obtain ⟨id, entry, h⟩ := opened
      have k : entry.contents.kind = .writer := by
        obtain ⟨_, _, found, _⟩ := h
        exact found.2.2
      cases ct : entry.contents with
      | writer prior =>
        apply Or.inr
        refine ⟨id, entry, prior, h, ct, ?_⟩
        cases prior with
        | none => exact .inl ⟨rfl, .inr ⟨failure, rfl⟩⟩
        | some err => exact ⟨rfl, .inr ⟨failure, rfl⟩⟩
      | reader | listener _ | exchange _ _ => simp [ct, ResourceContents.kind] at k
    · exact .inl ⟨fun id entry h => opened ⟨id, entry, h⟩, ⟨failure, rfl⟩, rfl⟩
  | accept =>
    by_cases opened : ∃ id entry, OpenAt R .listener ws id entry
    · exact .inr ⟨opened, .inr ⟨.inr ⟨failure, rfl⟩, rfl⟩⟩
    · exact .inl ⟨fun id entry h => opened ⟨id, entry, h⟩, ⟨failure, rfl⟩, rfl⟩

private theorem request_total (ws : List Val) (R : ResourceState) :
    ∃ out, ResourceFunction.request.Response ws R out none R := by
  classical
  by_cases opened : ∃ id entry, OpenAt R .exchange ws id entry
  · obtain ⟨id, entry, h⟩ := opened
    have k : entry.contents.kind = .exchange := by
      obtain ⟨_, _, found, _⟩ := h
      exact found.2.2
    cases ct : entry.contents with
    | exchange req phase =>
      exact ⟨.val req, rfl, rfl, .inl ⟨id, entry, req, phase, h, ct, rfl⟩⟩
    | reader | writer _ | listener _ => simp [ct, ResourceContents.kind] at k
  · exact ⟨.err failure, rfl, rfl,
      .inr ⟨fun id entry h => opened ⟨id, entry, h⟩, ⟨failure, rfl⟩, rfl⟩⟩

private theorem close_response_total (kind : ResourceKind) (v : Val) (R : ResourceState) :
    ∃ err R', (ResourceFunction.close kind).Response [v] R (.err failure) err R' := by
  obtain ⟨r, R', h⟩ := close_total R kind v
  cases h with
  | opened found status reason =>
    exact ⟨_, _, v, _, rfl, .opened found status reason, rfl, .inr ⟨failure, rfl⟩⟩
  | closed found status =>
    exact ⟨none, R, v, _, rfl, .closed found status, rfl, .inr ⟨failure, rfl⟩⟩
  | invalid missing =>
    exact ⟨some failure, R, v, _, rfl, .invalid missing, rfl, rfl⟩

private def portValue (port : UInt16) : Val :=
  .const (.integer ⟨port.toNat, by
    have h := port.toNat_lt
    simp only [Benitoite.Release.min64, Benitoite.Release.max64]
    omega⟩)

private theorem port_total (ws : List Val) (R : ResourceState) :
    ∃ out, ResourceIO.listenerPort.Response ws R out R := by
  classical
  by_cases opened : ∃ id entry, OpenAt R .listener ws id entry
  · obtain ⟨id, entry, h⟩ := opened
    have k : entry.contents.kind = .listener := by
      obtain ⟨_, _, found, _⟩ := h
      exact found.2.2
    cases ct : entry.contents with
    | listener port =>
      exact ⟨.val (portValue port), rfl, .inr ⟨id, entry, port, _, h, ct, rfl, rfl⟩⟩
    | reader | writer _ | exchange _ _ => simp [ct, ResourceContents.kind] at k
  · exact ⟨.err failure, rfl, .inl ⟨fun id entry h => opened ⟨id, entry, h⟩, ⟨failure, rfl⟩, rfl⟩⟩

private def ioResult (b : PrimName) (ws : List Val) (R : ResourceState) (out : Outcome) : Prop :=
  if b = "Http.listenerPort" then ResourceIO.listenerPort.Response ws R out R
  else out = .err failure

private def released (kind : ResourceKind) (out : ReleaseOutcome) : ReleaseOutcome :=
  match kind, out with
  | .exchange, .released _ => .released none
  | _, out => out

private def reply (sig : PrimName → Option PrimSig) : Builtins.StatefulResponses where
  ioResponse b _ _ ws R out obs R' :=
    (∃ sg, sig b = some sg ∧ (sg.kind = .io ∨ sg.kind = .exit) ∧ obs = observations sg.shape ws) ∧
    R' = R ∧ ioResult b ws R out
  resourceResponse b _ _ _ ws R out err R' :=
    ∃ fn, ResourceOperation.lookup b = some (.call fn) ∧ fn.Response ws R out err R' ∧
      (∀ kind, fn = .close kind → out = .err failure)
  releaseResponse v R out R' :=
    ∃ (kind : ResourceKind) (result : ReleaseOutcome), R.Close kind v result R' ∧ out = released kind result ∧
      ∃ id, v = .const (.opaque kind.opaqueName id)

private theorem selected_kind {b op} (key : ResourceOperation.lookup b = some (.io op)) :
    b ∈ StandardModel.stateNames := by
  obtain ⟨_, _, eq, _⟩ := List.lookup_eq_some_iff.mp key
  change b ∈ ResourceOperation.entries.map Prod.fst
  exact List.mem_map.mpr ⟨(b, .io op), by rw [eq]; simp, rfl⟩

private theorem close_response_preserves {P B ws R out err R' kind}
    (wf : ResourceWF P B R) (h : (ResourceFunction.close kind).Response ws R out err R') :
    ResourceWF P B R' := by
  obtain ⟨v, result, _, closed, _⟩ := h
  exact close_preserves wf closed

private theorem resourceName {o : OpaqueName} (h : o ∈ StandardModel.resourceNames) :
    ∃ k : ResourceKind, o = k.opaqueName := by
  simp only [StandardModel.resourceNames, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨.reader, rfl⟩
  · exact ⟨.writer, rfl⟩
  · exact ⟨.listener, rfl⟩
  · exact ⟨.exchange, rfl⟩

private theorem resourceKind_injective {k j : ResourceKind} (h : k.opaqueName = j.opaqueName) : k = j := by
  cases k <;> cases j <;> first | rfl | simp [ResourceKind.opaqueName] at h

private theorem getResource {P B Ψ v} {k : ResourceKind}
    (plain : B.valKind k.opaqueName = none)
    (typed : HasTypeV P B Ψ [] [] [] v (.opaque k.opaqueName (.fixed .top))) :
    ∃ id, v = .const (.opaque k.opaqueName id) := by
  rcases typed.canonical_opaque with ⟨id, eq, _⟩ | ⟨_, eq, _⟩
  · exact ⟨id, eq⟩
  · rw [plain] at eq
    cases eq

private theorem releaseWitness {P B} (plain : ∀ k : ResourceKind, B.valKind k.opaqueName = none) :
    (∀ Ψ v o R, o ∈ StandardModel.resourceNames →
      HasTypeV P B Ψ [] [] [] v (.opaque o (.fixed .top)) → B.isResource o = true →
      ResourceWF P B R → ∃ out R', (reply B.sig).releaseResponse v R out R') ∧
    (∀ Ψ v o R out R', o ∈ StandardModel.resourceNames →
      HasTypeV P B Ψ [] [] [] v (.opaque o (.fixed .top)) → B.isResource o = true →
      ResourceWF P B R → (reply B.sig).releaseResponse v R out R' →
      B.AutomaticRelease o v R out R' ∧ ResourceWF P B R') := by
  constructor
  · intro Ψ v o R name typed _ _
    obtain ⟨k, rfl⟩ := resourceName name
    obtain ⟨id, eq⟩ := getResource (plain k) typed
    obtain ⟨r, R', relation⟩ := close_total R k v
    exact ⟨_, R', k, r, relation, rfl, id, eq⟩
  · intro Ψ v o R out R' name typed _ wf answer
    obtain ⟨k, rfl⟩ := resourceName name
    obtain ⟨id, eq⟩ := getResource (plain k) typed
    obtain ⟨k', r, relation, rfl, id', eq'⟩ := answer
    have hh := (Const.opaque.inj (Val.const.inj (eq.symm.trans eq'))).1
    have kk := resourceKind_injective hh
    subst k'
    exact ⟨.inl ⟨k, r, rfl, relation, rfl⟩, close_preserves wf relation⟩

private theorem request_typed {P B Ψ ws R out err R'}
    (h : ResourceFunction.request.Response ws R out err R') (wf : ResourceWF P B R)
    (values : Builtins.ValueAssumptions P B) :
    Outcome.Typed P B Ψ out (.data "Benitoite.Network.Http.Request" []) ∧
      AdequateResult ws out ∧ out.RangesPreserved ws ∧ ResourceWF P B R' := by
  have eq := h.request_result.2.1
  subst R'
  rcases h.request_outcome with ⟨id, entry, req, phase, atId, contents, rfl⟩ | ⟨reason, rfl⟩
  · have shape := (wf.2 id entry atId).2.2.2
    change (match entry.contents with
      | .reader | .writer none => True
      | .writer (some f) => ConstOK B (.opaque "IOError" f.errorId)
      | .listener p => 0 < p.toNat
      | .exchange v _ => HasTypeV P B StoreTy.empty [] [] [] v (.data "Benitoite.Network.Http.Request" []) ∧
        v.Ground ∧ v.RangesScoped 0 ∧ (∀ σ, σ.Valid → v.Adequate σ)) at shape
    rw [contents] at shape
    refine ⟨⟨shape.1.weaken_empty values, shape.2.1⟩, fun σ s _ => shape.2.2.2 σ s, ?_, wf⟩
    intro v _ he
    cases he
    exact shape.2.2.1
  · refine ⟨trivial, fun _ _ _ => trivial, ?_, wf⟩
    intro v _ he
    cases he

private theorem port_typed {P B Ψ ws R out}
    (h : ResourceIO.listenerPort.Response ws R out R) :
    Outcome.Typed P B Ψ out (.base .integer) ∧ AdequateResult ws out ∧ out.RangesPreserved ws ∧
      (∀ n, out ≠ .exit n) := by
  rcases h.2 with ⟨_, ⟨reason, rfl⟩, _⟩ | ⟨_, _, _, n, _, _, rfl, _⟩
  · refine ⟨trivial, fun _ _ _ => trivial, ?_, by intro _ eq; cases eq⟩
    intro _ _ eq
    cases eq
  · refine ⟨⟨.V_Const trivial, trivial⟩, fun _ _ _ => trivial, ?_, by intro _ eq; cases eq⟩
    intro v _ eq
    cases eq
    trivial

private theorem openAt_related {source rows xs ys R kind id entry}
    (related : Values source rows xs ys) :
    OpenAt R kind xs id entry ↔ OpenAt R kind ys id entry := by
  cases related with
  | nil => rfl
  | cons pair _ =>
    constructor
    · intro h
      obtain ⟨v, he, ⟨eq, found, k⟩, status⟩ := h
      simp only [List.getElem?_cons_zero, Option.some.injEq] at he
      rw [he, eq] at pair
      cases pair
      exact ⟨_, rfl, ⟨rfl, found, k⟩, status⟩
    · intro h
      obtain ⟨v, he, ⟨eq, found, k⟩, status⟩ := h
      simp only [List.getElem?_cons_zero, Option.some.injEq] at he
      rw [he, eq] at pair
      cases pair
      exact ⟨_, rfl, ⟨rfl, found, k⟩, status⟩

private theorem port_related {source rows xs ys R out}
    (related : Values source rows xs ys) :
    ResourceIO.listenerPort.Response xs R out R ↔ ResourceIO.listenerPort.Response ys R out R := by
  have transport : ∀ {xs ys : List Val},
      (∀ id entry, OpenAt R .listener xs id entry ↔ OpenAt R .listener ys id entry) →
      ResourceIO.listenerPort.Response xs R out R → ResourceIO.listenerPort.Response ys R out R := by
    intro xs ys observations result
    refine ⟨rfl, ?_⟩
    rcases result.2 with ⟨invalid, stop, stay⟩ | ⟨id, entry, port, n, opened, contents, value, eq⟩
    · exact .inl ⟨fun id entry opened => invalid id entry ((observations id entry).mpr opened), stop, stay⟩
    · exact .inr ⟨id, entry, port, n, (observations id entry).mp opened, contents, value, eq⟩
  exact ⟨transport (fun _ _ => openAt_related related),
    transport (fun _ _ => (openAt_related related).symm)⟩

private theorem io_related {sig source rows b ts es xs ys R out obs R'}
    (related : Values source rows xs ys) :
    (reply sig).ioResponse b ts es xs R out obs R' ↔ (reply sig).ioResponse b ts es ys R out obs R' := by
  have result_iff : ioResult b xs R out ↔ ioResult b ys R out := by
    by_cases port : b = "Http.listenerPort"
    · simpa only [ioResult, ite_eq_left port] using (port_related (R := R) (out := out) related)
    · simp only [ioResult, ite_eq_right port]
  constructor
  · intro response
    obtain ⟨⟨sg, found, kind, obsEq⟩, stay, result⟩ := response
    exact ⟨⟨sg, found, kind, obsEq.trans (observations_related related _)⟩, stay, result_iff.mp result⟩
  · intro response
    obtain ⟨⟨sg, found, kind, obsEq⟩, stay, result⟩ := response
    exact ⟨⟨sg, found, kind, obsEq.trans (observations_related related _).symm⟩, stay, result_iff.mpr result⟩

/-! ## 応答契約 -/

/-- 応答の存在と妥当性を証明するために読む署名・値・δ の条件。 -/
structure CatalogShape (P : Program) (B : Builtins) : Prop where
  values : Builtins.ValueAssumptions P B
  resourceCall : ∀ b sg fn, B.sig b = some sg → ResourceOperation.lookup b = some (.call fn) →
    sg.kind = fn.kind ∧ ∃ n o ix, sg.names = [n] ∧ sg.params = [.opaque o ix]
  resourceIO : ∀ b sg op, B.sig b = some sg → ResourceOperation.lookup b = some (.io op) → sg.kind = .io
  plainResource : ∀ k : ResourceKind, B.valKind k.opaqueName = none
  requestResult : ∀ {Ψ b sg ts es rs ws a e}, B.sig b = some sg →
    ResourceOperation.lookup b = some (.call .request) → BuiltinArgs P B Ψ b sg ts es rs ws a e →
    a = .data "Benitoite.Network.Http.Request" []
  portResult : ∀ {Ψ sg ts es rs ws a e}, B.sig "Http.listenerPort" = some sg →
    BuiltinArgs P B Ψ "Http.listenerPort" sg ts es rs ws a e → a = .base .integer
  delta : ∀ b ∈ StandardModel.deltaNames, ∀ ts es rs ws,
    B.delta b ts es rs ws = some (.err failure)

/-- 署名・値・δ の条件を満たす表について、状態付きの応答が三つの契約を満たす。 -/
theorem contract {P B} (h : CatalogShape P B) :
    CompletedSimulationResponseContract P B (reply B.sig) where
  resource_exists := by
    intro Ψ b sg ts es rs ws a e R fn _ sig key args _
    cases fn with
    | close kind =>
      obtain ⟨_, n, o, ix, names, params⟩ := h.resourceCall b sg (.close kind) sig key
      obtain ⟨v, rfl⟩ := one_value names params args
      obtain ⟨err, R', response⟩ := close_response_total kind v R
      exact ⟨.err failure, err, R', .close kind, key, response, fun _ _ => rfl⟩
    | request =>
      obtain ⟨out, response⟩ := request_total ws R
      exact ⟨out, none, R, .request, key, response, fun _ equal => nomatch equal⟩
  resource_valid := by
    intro Ψ b sg ts es rs ws a e R out err R' _ sig args wf answer
    obtain ⟨fn, key, response, result⟩ := answer
    refine ⟨⟨fn, key, response⟩, ?_⟩
    cases fn with
    | close kind =>
      have outcome := result kind rfl
      subst out
      obtain ⟨typed, adequate, ranges⟩ := failure_typed (P := P) (B := B) (Ψ := Ψ) (ws := ws) (a := a)
      exact ⟨typed, adequate, ranges, close_response_preserves wf response⟩
    | request =>
      rw [h.requestResult sig key args]
      exact request_typed response wf h.values
  io_exists := by
    intro Ψ b sg ts es rs ws a e R _ sig kind args _
    by_cases port : b = "Http.listenerPort"
    · subst b
      obtain ⟨out, response⟩ := port_total ws R
      exact ⟨out, _, R, ⟨sg, sig, kind, rfl⟩, rfl, by simpa [ioResult] using response⟩
    · exact ⟨.err failure, _, R, ⟨sg, sig, kind, rfl⟩, rfl, by simp [ioResult, port]⟩
  io_valid := by
    intro Ψ b sg ts es rs ws a e R out obs R' _ sig args wf answer
    obtain ⟨⟨sg', sig', kind, rfl⟩, stay, result⟩ := answer
    subst R'
    have eq := Option.some.inj (sig.symm.trans sig')
    subst sg'
    have shape := observations_valid sg ws
    by_cases port : b = "Http.listenerPort"
    · subst b
      have key : ResourceOperation.lookup "Http.listenerPort" = some (.io .listenerPort) := rfl
      have response : ResourceIO.listenerPort.Response ws R out R := by simpa [ioResult] using result
      rw [key, h.portResult sig args]
      obtain ⟨typed, adequate, ranges, noExit⟩ := port_typed (P := P) (B := B) (Ψ := Ψ) response
      have ioKind := h.resourceIO _ _ _ sig key
      exact ⟨.inl ⟨ioKind, noExit⟩, typed, adequate, ranges, shape, wf, ioKind, response⟩
    · have outEq : out = .err failure := by simpa [ioResult, port] using result
      subst out
      obtain ⟨typed, adequate, ranges⟩ := failure_typed (P := P) (B := B) (Ψ := Ψ) (ws := ws) (a := a)
      refine ⟨kind.elim (fun io => .inl ⟨io, by intro _ eq; cases eq⟩)
        (fun quit => .inr ⟨quit, by intro _ eq; cases eq⟩), typed, adequate, ranges, shape, wf, ?_⟩
      cases key : ResourceOperation.lookup b with
      | none => rfl
      | some op =>
        cases op with
        | call fn =>
          have invalid := (h.resourceCall b sg fn sig key).1
          rcases kind with io | quit
          · rw [invalid] at io; cases fn <;> cases io
          · rw [invalid] at quit; cases fn <;> cases quit
        | io op =>
          refine ⟨h.resourceIO b sg op sig key, io_failure_total op ws R ?_⟩
          intro same
          subst op
          have onlyPort : ∀ n, ResourceOperation.lookup n = some (.io .listenerPort) →
              n = "Http.listenerPort" := by
            intro n atKey
            have mem : (n, .io .listenerPort) ∈ ResourceOperation.entries := by
              obtain ⟨_, _, eq, _⟩ := List.lookup_eq_some_iff.mp atKey
              rw [eq]; simp
            simpa [ResourceOperation.entries] using mem
          exact port (onlyPort b key)
  release_exists := (releaseWitness (P := P) h.plainResource).1
  release_valid := (releaseWitness (P := P) h.plainResource).2
  delta_typed := by
    intro Ψ b sg ts es rs ws a e name _ _ _
    obtain ⟨typed, adequate, _⟩ := failure_typed (P := P) (B := B) (Ψ := Ψ) (ws := ws) (a := a)
    have noExit : ∀ code, (.err failure : Outcome) ≠ .exit code := by
      intro _ eq
      cases eq
    exact ⟨.err failure, h.delta b name ts es rs ws, noExit, typed, adequate⟩
  delta_ranges := by
    intro Ψ b sg ts es rs ws a e out name _ _ _ result
    rw [h.delta b name ts es rs ws] at result
    cases result
    exact (failure_typed (P := P) (B := B) (Ψ := Ψ) (ws := ws) (a := a)).2.2
  io_names := by
    intro keys b ts es ws R v obs R' _ _ answer
    obtain ⟨_, stay, result⟩ := answer
    subst R'
    by_cases port : b = "Http.listenerPort"
    · have hp : ResourceIO.listenerPort.Response ws R (.val v) R := by simpa [ioResult, port] using result
      rcases hp.2 with ⟨_, ⟨r, bad⟩, _⟩ | ⟨_, _, _, n, _, _, same, _⟩
      · cases bad
      · cases same
        exact ValueAvoid.constant _ _
    · simp [ioResult, port] at result
  io_resolution := by
    intro source rows b ts es xs ys R _ related
    constructor
    · intro out obs R' response
      exact ⟨out, .refl _, (io_related related).mp response⟩
    · intro out obs R' response
      exact ⟨out, .refl _, (io_related related).mpr response⟩
  delta_resolution := by
    intro source rows b sg ts es rs xs ys name _ _ _
    rw [h.delta b name ts es rs xs, h.delta b name ts es rs ys]
    exact .some (.error failure)
  delta_names := by
    intro keys b ts es rs ws v name _ answer
    rw [h.delta b name ts es rs ws] at answer
    cases answer

/-! ## カタログの署名と完成表 -/

private def singleOpaque (sg : PrimSig) :
    Except String (PLift (∃ n o ix, sg.names = [n] ∧ sg.params = [.opaque o ix])) :=
  match sg.names, sg.params with
  | [n], [.opaque o ix] => .ok ⟨⟨n, o, ix, rfl, rfl⟩⟩
  | _, _ => .error "expected one opaque resource argument"

private theorem monoResult {P B Ψ b sg ts es rs ws a e n o ix}
    (names : sg.names = [n]) (params : sg.params = [.opaque o ix])
    (args : BuiltinArgs P B Ψ b sg ts es rs ws a e) :
    (sg.ret = .base .integer → a = .base .integer) ∧
      (sg.ret = .data "Benitoite.Network.Http.Request" [] → a = .data "Benitoite.Network.Http.Request" []) := by
  have tel : sg.tel = signatureTel [n] [.opaque o ix] sg.ret sg.eff := by
    simp only [PrimSig.tel, names, params]
  constructor <;> intro fixed <;>
    have h := args.arguments <;>
    rw [tel, fixed] at h <;>
    simp only [signatureTel, instantiatedTel, Tel.instR, Tel.substRAt, Tel.mapRanges, Tel.rawMapRanges,
      Tel.norm, Tel.bind, Tel.rawBind, Ty.rawMapRanges, Ty.norm, Ty.rawBind,
      mapRangesTys, Ty.normTys, rawBindTys] at h <;>
    cases h with
    | param _ head tail =>
      rw [Tel.bind_done] at tail
      cases tail
      rfl

private def checkEach {α : Type} {p : α → Prop} (f : ∀ a, Except String (PLift (p a))) :
    (xs : List α) → Except String (PLift (∀ a ∈ xs, p a))
  | [] => .ok ⟨fun _ h => nomatch h⟩
  | x :: xs => do
    let first ← f x
    let rest ← checkEach f xs
    return ⟨fun a h => (List.mem_cons.mp h).elim (fun eq => eq ▸ first.down) (rest.down a)⟩

private def checkResourceKinds (lookup : PrimName → Option PrimSig) (key : String) :
    Except String (PLift (∀ sg, lookup key = some sg →
      match ResourceOperation.lookup key with
      | none => False
      | some (.io _) => sg.kind = .io
      | some (.call fn) => sg.kind = fn.kind ∧
          ∃ n o ix, sg.names = [n] ∧ sg.params = [.opaque o ix])) := do
  match selected : lookup key with
  | none => throw s!"missing resource signature: {key}"
  | some sig =>
    match h : ResourceOperation.lookup key with
    | none => throw s!"missing resource classification: {key}"
    | some (.io _) =>
      if eq : sig.kind = .io then
        return ⟨fun sg found => by
          rw [h, ← Option.some.inj (selected.symm.trans found)]
          exact eq⟩
      else throw s!"resource IO has wrong kind: {key}"
    | some (.call fn) =>
      if eq : sig.kind = fn.kind then
        let arg ← singleOpaque sig
        return ⟨fun sg found => by
          rw [h, ← Option.some.inj (selected.symm.trans found)]
          exact ⟨eq, arg.down⟩⟩
      else throw s!"resource function has wrong kind: {key}"

open Benitoite.Exchange Lean

private theorem lookup_mem_resource {b op} (h : ResourceOperation.lookup b = some op) :
    b ∈ ResourceOperation.entries.map Prod.fst := by
  obtain ⟨_, _, eq, _⟩ := List.lookup_eq_some_iff.mp h
  exact List.mem_map.mpr ⟨(b, op), by rw [eq]; simp, rfl⟩

private theorem requestKey {b} (h : ResourceOperation.lookup b = some (.call .request)) :
    b = "Network.Http.requestOf" := by
  have mem : (b, .call .request) ∈ ResourceOperation.entries := by
    obtain ⟨_, _, eq, _⟩ := List.lookup_eq_some_iff.mp h
    rw [eq]; simp
  simpa [ResourceOperation.entries] using mem

private structure SignatureShape (lookup : PrimName → Option PrimSig) : Prop
    extends CompletionAgreement.ResourceQueryShapes lookup where
  resource : ∀ b ∈ ResourceOperation.entries.map Prod.fst, ∀ sg, lookup b = some sg →
    match ResourceOperation.lookup b with
    | none => False
    | some (.io _) => sg.kind = .io
    | some (.call fn) => sg.kind = fn.kind ∧
        ∃ n o ix, sg.names = [n] ∧ sg.params = [.opaque o ix]

private def checkShape (lookup : PrimName → Option PrimSig) : Except String (PLift (SignatureShape lookup)) := do
  let resource ← checkEach (checkResourceKinds lookup) (ResourceOperation.entries.map Prod.fst)
  let queries ← CompletionAgreement.checkResourceQueryShapes lookup
  return ⟨⟨queries.down, resource.down⟩⟩

private theorem makeShape {P B lookup} (shape : SignatureShape lookup)
    (agree : ∀ b ∈ ResourceOperation.entries.map Prod.fst, lookup b = B.sig b)
    (values : Builtins.ValueAssumptions P B)
    (plain : ∀ k : ResourceKind, B.valKind k.opaqueName = none)
    (delta : ∀ b ∈ StandardModel.deltaNames, ∀ ts es rs ws, B.delta b ts es rs ws = some (.err failure)) :
    CatalogShape P B where
  resourceCall b sg fn found key := by
    have mem := lookup_mem_resource key
    have h := shape.resource b mem sg ((agree b mem).trans found)
    rwa [key] at h
  resourceIO b sg op found key := by
    have mem := lookup_mem_resource key
    have h := shape.resource b mem sg ((agree b mem).trans found)
    rwa [key] at h
  values := values
  plainResource := plain
  requestResult := by
    intro Ψ b sg ts es rs ws a e found key args
    have name := requestKey key
    subst b
    have atRequest := (agree "Network.Http.requestOf" (by decide)).trans found
    obtain ⟨ret, _, _, _, names, params⟩ := shape.request sg atRequest
    exact (monoResult names params args).2 ret
  portResult := by
    intro Ψ sg ts es rs ws a e found args
    have atPort := (agree "Http.listenerPort" (by decide)).trans found
    obtain ⟨ret, _, _, _, names, params⟩ := shape.port sg atPort
    exact (monoResult names params args).1 ret
  delta := delta

private abbrev summary : Benitoite.Release.SummaryTable :=
  Benitoite.Release.dataSummaries
    ((StandardModel.dataTable []).declarations.map StandardKeyTyping.DataDecl.summaryInput)

private structure Raw where
  table : Builtins
  forms : ∀ b ∈ StandardModel.nameLists.assumed, ∀ sg, table.sig b = some sg →
    StandardModel.AdmitsSatWith summary sg

private def catalogTable (doc : V19.StandardDocument) : Except String Raw := do
  let source : Exchange.BuiltinInput := {
    group := "example", name := "responses", prims := doc.prims, effects := doc.effects,
    resources := (doc.opaques.filter (·.resource)).map (·.id), dataDecls := doc.data,
    summaries := [], statePure := doc.statePure, supplementalData := [], supplementalPrims := [],
    effKinds := doc.effKinds, valKinds := doc.valKinds, admitsR := doc.admitsR, valContents := doc.valContents }
  let canonical : Exchange.BuiltinInput ← fromJson? (CanonicalNames.json {} (toJson source))
  let materials ← canonical.primMaterials
  let forms ← checkEach (fun b =>
    match selected : primLookup materials b with
    | none => .error s!"missing assumed signature {b}"
    | some (row, m) =>
      if arity : m.constraints.length = m.tparamKinds.length then
        if ordered : ∀ c ∈ m.constraints, c.ordered = false then
          .ok ⟨show ∀ sg, (builtinsOf canonical summary materials).sig b = some sg →
            StandardModel.AdmitsSatWith summary sg from by
              intro sg found
              change (primLookup materials b).map (fun (p, m) => primSignature summary p m) = some sg at found
              rw [selected] at found
              exact Option.some.inj found ▸ CompletionAgreement.catalogAdmits_form summary row m arity ordered⟩
        else .error s!"assumed signature has an ordered constraint {b}"
      else .error s!"wrong assumed signature arity {b}") StandardModel.nameLists.assumed
  return ⟨builtinsOf canonical summary materials, forms.down⟩

private def delta (_ : PrimName) (_ : List Ty) (_ : List Eff) (_ : List RangeExpr) (_ : List Val) :
    Option Outcome := some (.err failure)

private noncomputable def completed (S : CompletionAgreement.StaticAssumed) : Builtins :=
  let T := StandardModel.dataTable []
  let static := CompletionAgreement.staticBuiltins S [] T
  StandardModel.complete (CompletionAgreement.completeStatic S []).1 T
    (CompletionAgreement.assumeFromCatalog S [] delta (reply static.sig))

private theorem completed_delta (S : CompletionAgreement.StaticAssumed) :
    ∀ b ∈ StandardModel.deltaNames, ∀ ts es rs ws, (completed S).delta b ts es rs ws = some (.err failure) := by
  intro b mem ts es rs ws
  have asg : b ∈ StandardModel.nameLists.assumed := List.mem_append_left _ (List.mem_append_left _ mem)
  have separated := fun h => StandardModel.nameLists_wf.disjoint b h asg
  change (if b ∈ StandardModel.nameLists.composed then (StandardModel.dataTable []).base.delta b else delta b) ts es rs ws = _
  rw [ite_eq_right separated]
  rfl

private theorem completed_plain (S : CompletionAgreement.StaticAssumed) :
    ∀ k : ResourceKind, (completed S).valKind k.opaqueName = none := by
  intro k
  cases k <;> rfl

/-- 要求の値を空のストアでの型付けから任意のストアへ移すため、合成側と仮定側の署名について
値の条件を供給する。 -/
private theorem completed_values (raw : Raw) :
    Builtins.ValueAssumptions (StandardModel.program []) (completed (CompletionAgreement.catalogAssumed raw.table)) := by
  let S := CompletionAgreement.catalogAssumed raw.table
  let T := StandardModel.dataTable []
  let L := StandardModel.nameLists
  let A := S.withResponses delta (fun _ _ _ _ _ _ => False) (fun _ _ => False)
  let B := StandardModel.complete L T A
  have assumed {b sg} (notComposed : b ∉ L.composed) (found : B.sig b = some sg) :
      StandardModel.AdmitsSatWith summary sg := by
    have member := (StandardModel.complete_sig_cover L T A found).resolve_left notComposed
    have signature : raw.table.sig b = some sg := by
      change (if b ∈ L.composed then T.base.sig b else
        if b ∈ L.assumed then A.sig b else none) = some sg at found
      rw [ite_eq_right notComposed, ite_eq_left member] at found
      change (if b ∈ L.assumed then raw.table.sig b else none) = some sg at found
      rwa [ite_eq_left member] at found
    exact raw.forms b member sg signature
  refine {
    sat_rename := fun _ _ _ a p ξ _ _ _ h => (ModelConstraints.sat_rename summary _ a p ξ).mpr h
    sat_values := fun _ _ _ _ _ _ ν a p _ _ h => (ModelConstraints.sat_values summary _ a p ν).mpr h
    admits_rename := ?_
    admits_values := ?_ }
  · intro b sg C Γ Δ ts ξ found _ _ _ h
    by_cases mem : b ∈ L.composed
    · obtain ⟨row, _, rfl⟩ := StandardModel.composed_lookup T (StandardModel.complete_agree L T A) mem found
      exact StandardModel.admits_rename_with summary row ξ h
    · have spec := assumed mem found
      exact (spec _ _).mpr (ModelConstraints.admits_rename summary _ _ _ ξ ((spec _ _).mp h))
  · intro b sg Ψ Q C Γ Δ Ξ ν ts found _ _ h
    by_cases mem : b ∈ L.composed
    · obtain ⟨row, _, rfl⟩ := StandardModel.composed_lookup T (StandardModel.complete_agree L T A) mem found
      exact StandardModel.admits_values_with summary row ν h
    · have spec := assumed mem found
      exact (spec _ _).mpr (ModelConstraints.admits_values summary _ _ _ ν ((spec _ _).mp h))

private theorem completed_signature (raw : Raw) {b : PrimName}
    (mem : b ∈ StandardModel.nameLists.assumed) :
    (completed (CompletionAgreement.catalogAssumed raw.table)).sig b = raw.table.sig b := by
  have separated := fun h => StandardModel.nameLists_wf.disjoint b h mem
  change (if b ∈ StandardModel.nameLists.composed then (StandardModel.dataTable []).base.sig b
    else if b ∈ StandardModel.nameLists.assumed then
      if b ∈ StandardModel.nameLists.assumed then raw.table.sig b else none
    else none) = _
  rw [ite_eq_right separated, ite_eq_left mem, ite_eq_left mem]

private theorem resource_member {b : PrimName}
    (mem : b ∈ ResourceOperation.entries.map Prod.fst) : b ∈ StandardModel.nameLists.assumed := by
  have state : b ∈ StandardModel.stateNames := mem
  show b ∈ StandardModel.deltaNames ++ StandardModel.ioNames ++ StandardModel.stateNames
  exact List.mem_append_right _ state

open Benitoite.Release.Refinement.Surface in
/-- 準備した同じ核と完成表に対する応答の証人を、資源照会の署名と値の条件から構成する。 -/
theorem forPrepared {p : CheckInput.Prepared} (basis : CheckInput.CanonicalBasis p)
    (queries : CompletionAgreement.ResourceQueryShapes p.input.B.sig)
    (values : Builtins.ValueAssumptions
      (linkProgram (StandardModel.program p.materials.program.externals) p.input.opPrim p.materials.program)
      p.input.B) :
    let P := linkProgram (StandardModel.program p.materials.program.externals) p.input.opPrim p.materials.program
    let L := (CompletionAgreement.completeStatic basis.assumed basis.rows).1
    ∃ δ respond, CompletedSimulationResponseContract P
      (StandardModel.complete L basis.data (CompletionAgreement.assumeFromCatalog basis.assumed basis.rows δ respond))
      respond := by
  intro P L
  let static := CompletionAgreement.staticBuiltins basis.assumed basis.rows basis.data
  let respond := reply static.sig
  let A := CompletionAgreement.assumeFromCatalog basis.assumed basis.rows delta respond
  let B := StandardModel.complete L basis.data A
  have completedFields : static.TypingFieldsEq B :=
    CompletionAgreement.completeStatic_fields basis.assumed basis.rows basis.data (A := A) rfl
  have fields : p.input.B.TypingFieldsEq B :=
    CompletionAgreement.complete_fields_of_static basis.assumed basis.rows basis.data (A := A) rfl basis.fields
  have resourceShape (b : PrimName) (mem : b ∈ ResourceOperation.entries.map Prod.fst)
      (sg : PrimSig) (found : p.input.B.sig b = some sg) :
      match ResourceOperation.lookup b with
      | none => False
      | some (.io _) => sg.kind = .io
      | some (.call fn) => sg.kind = fn.kind ∧
          ∃ n o ix, sg.names = [n] ∧ sg.params = [.opaque o ix] := by
    have state : b ∈ StandardModel.stateNames := mem
    have shape := (basis.assumedRows b (resource_member mem) sg found).1
    have kind := shape.ioKind (Or.inr state)
    cases key : ResourceOperation.lookup b with
    | none =>
      obtain ⟨⟨name, op⟩, member, rfl⟩ := List.mem_map.mp mem
      have present : (ResourceOperation.entries.lookup name).isSome :=
        List.lookup_isSome_iff.mpr ⟨(name, op), member, by simp⟩
      change ResourceOperation.entries.lookup name = none at key
      rw [key] at present
      cases present
    | some op =>
      rw [key] at kind
      cases op with
      | io op => cases op <;> exact kind.1
      | call fn =>
        have taken : sg.kind = fn.kind := by cases fn <;> exact kind.1
        have resource : sg.kind = .resourceClose ∨ sg.kind = .resourceRequest := by
          rw [taken]; cases fn <;> simp [ResourceFunction.kind]
        exact ⟨taken, (shape.resourceSignature resource).argument⟩
  have shape := makeShape (P := P) (B := B) ⟨queries, resourceShape⟩
    (fun name _ => congrFun fields.sig name)
    (CompletionAgreement.values_of_fields fields values)
    (CompletionAgreement.complete_plain_resource L basis.data A)
    (fun _ member _ _ _ _ => by
      rw [CompletionAgreement.catalog_delta basis.assumed basis.data basis.valid.2 delta respond member]
      rfl)
  refine ⟨delta, respond, ?_⟩
  have same : respond = reply B.sig := congrArg reply completedFields.sig
  exact same.symm ▸ contract shape

open Benitoite.Release.Refinement.Surface in
/-- 正規名の準備が成功した入力の核と完成表には、状態付きの応答契約を満たす応答が存在する。 -/
theorem response_exists {input b s operators p}
    (prepared : CheckInput.prepareCanonical input b s operators = .ok p) :
    let basis := Classical.choice (CheckInput.prepareCanonical_basis_exists prepared)
    let P := linkProgram (StandardModel.program p.materials.program.externals) p.input.opPrim p.materials.program
    let L := (CompletionAgreement.completeStatic basis.assumed basis.rows).1
    ∃ δ respond, CompletedSimulationResponseContract P
      (StandardModel.complete L basis.data (CompletionAgreement.assumeFromCatalog basis.assumed basis.rows δ respond))
      respond := by
  intro basis P L
  exact forPrepared basis (CheckInput.prepareCanonical_resource_queries prepared)
    (CheckInput.prepareCanonical_values prepared P)

private structure Verified extends Raw where
  shape : SignatureShape toRaw.table.sig
  domain : ∀ b ∈ StandardModel.nameLists.assumed, (toRaw.table.sig b).isSome

private def verify (doc : V19.StandardDocument) : Except String Verified := do
  let raw ← catalogTable doc
  let domain ← checkEach (fun b =>
    if h : (raw.table.sig b).isSome = true then .ok ⟨h⟩
    else .error s!"missing assumed catalog row: {b}") StandardModel.nameLists.assumed
  let shape ← checkShape raw.table.sig
  return ⟨raw, shape.down, domain.down⟩

structure Witness where
  B : Builtins
  respond : Builtins.StatefulResponses
  total : CompletedSimulationResponseContract (StandardModel.program []) B respond
  signatureDomain : ∀ b ∈ StandardModel.nameLists.assumed, (B.sig b).isSome

/-- カタログの仮定側の署名を使い、空の利用者プログラムと内部行のない完成表に
状態付きの応答と契約の証拠を与える。 -/
noncomputable def fromCatalog (doc : V19.StandardDocument) : Except String Witness := do
  let raw ← verify doc
  let S := CompletionAgreement.catalogAssumed raw.table
  let B := completed S
  let shape := makeShape (P := StandardModel.program []) (B := B) raw.shape
    (fun _ mem => (completed_signature raw.toRaw (resource_member mem)).symm)
    (completed_values raw.toRaw) (completed_plain S) (completed_delta S)
  return ⟨B, reply B.sig, contract shape, fun b mem => by
    rw [completed_signature raw.toRaw mem]
    exact raw.domain b mem⟩

/-- 署名の照合に成功したカタログについて、契約の証人を構成できる。 -/
theorem fromCatalog_exists {doc : V19.StandardDocument} {v : Verified}
    (checked : verify doc = .ok v) : ∃ w : Witness, fromCatalog doc = .ok w := by
  rw [fromCatalog, checked]
  exact ⟨_, rfl⟩

/-- 既定のカタログの仮定側の各行に署名があり、応答契約の形成に使う資源の署名が揃っていることを確認する。 -/
private def checkCatalog : IO Unit := do
  let doc ← V19.loadStandardDocument
  let _ ← IO.ofExcept (verify doc)
  let names := StandardModel.nameLists
  IO.println s!"catalog response witness: delta={names.delta.length} IO={names.io.length} resource={names.state.length}"

#eval checkCatalog

end Benitoite.Release.Refinement.CompletedResponseExamples
