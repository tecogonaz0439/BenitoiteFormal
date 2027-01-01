import Benitoite.Release.Refinement.Surface.PredicateSimulationBackward
import Benitoite.Release.Refinement.Surface.PredicateSimulationConfig
import Benitoite.Release.Refinement.StandardModelComposedRows

/-! # 篩の模倣の、状態付きの応答を読む段の構成版

実際の篩の設定 `Setting` について、状態付きの応答を読む段（ハンドラのない IO と終了、先頭の解放の枠）の
両向きの対応を、資源表を伴う構成の段として供給する。両側は同じ状態付きの応答を読むので、IO の実引数と
解放する資源値が一致すれば、同じ事象と同じ終点の資源表へ進む。

* IO の実引数の一致は、対応先の型付けから得る（`active_io_inputs_equal`）。仮定側の IO では、篩の解決で対応する
  引数の応答が同じ対象列と同じ終点の資源表を持つことを、応答の契約の `io_resolution` で仮定する。
* IO の引数が生成名を避ける場合、正常な応答もそれらの名前を避ける（`ReplyNamesPreserved`）。完成表では
  合成側の行の応答と、仮定側の契約の欄から供給する。
* 解放する資源値の一致は、対応先の解放の枠の型付けから得る（`stateful_release_inputs_equal`）。
* 応答の後の対応先の型付けは、対応先の資源表の整形式 `ResourceWF` を不変条件に置き、構成の型付けの保存
  （`ConfigTyE.step_preserved`）で保つ。

有効な表は普通の資源関数の区分を持たないので、明示 close と要求取得の段は両側で起きない
（設計書 01-12「Release frames and runtime-error continuations: `with`」）。 -/
namespace Benitoite.Release.Refinement.Surface.PredicateSimulation
open PredicateGeneratedNames
noncomputable section

/-! ## IO の正常値の生成名の不在 -/

/-- IO の引数に含まれない組込み名は、正常な応答にも含まれない。 -/
def ReplyNamesPreserved (reply : Builtins.StatefulResponses) : Prop :=
  ∀ keys b ts es ws R v obs R', ValuesAvoid keys ws →
    reply.ioResponse b ts es ws R (.val v) obs R' → ValueAvoid keys v

theorem ReplyNamesPreserved.avoid {reply : Builtins.StatefulResponses} {keys b ts es ws R v obs R'}
    (names : ReplyNamesPreserved reply) (argsAvoid : ValuesAvoid keys ws)
    (response : reply.ioResponse b ts es ws R (.val v) obs R') : ValueAvoid keys v :=
  names keys b ts es ws R v obs R' argsAvoid response

/-- 仮定側の IO 応答は、引数が避ける名前を正常な応答でも避ける。閉包の引数に含まれる名前は応答にも残り得る。 -/
structure NamedCompletedResponseContract (P : Refinement.Program) (B : Builtins)
    (reply : Builtins.StatefulResponses) : Prop extends CompletedResponseContract P B reply where
  io_names : ∀ keys b ts es ws R v obs R', (b ∈ StandardModel.ioNames ∨ b ∈ StandardModel.stateNames) →
    ValuesAvoid keys ws → reply.ioResponse b ts es ws R (.val v) obs R' → ValueAvoid keys v

/-- 正常な応答が組込み名を含まないという従前の欄から、引数の名前の不在を保つ欄を得る。 -/
theorem NamedCompletedResponseContract.of_namesFree {P B reply}
    (responses : CompletedResponseContract P B reply)
    (names : ∀ b ts es ws R v obs R', (b ∈ StandardModel.ioNames ∨ b ∈ StandardModel.stateNames) →
      reply.ioResponse b ts es ws R (.val v) obs R' → valueNames v = []) :
    NamedCompletedResponseContract P B reply := by
  refine ⟨responses, ?_⟩
  intro keys b ts es ws R v obs R' member _ response name present
  rw [names b ts es ws R v obs R' member response] at present
  cases present

private theorem resource_state_name {b op} (key : ResourceOperation.lookup b = some op) :
    b ∈ StandardModel.stateNames := by
  obtain ⟨_, _, eq, _⟩ := List.lookup_eq_some_iff.mp key
  have mem : (b, op) ∈ ResourceOperation.entries := by rw [eq]; simp
  change b ∈ ResourceOperation.entries.map Prod.fst
  exact List.mem_map.mpr ⟨(b, op), mem, rfl⟩

/-- 完成表の IO 応答で名前の不在を保つ。非資源の合成行には合成表の証明を使い、資源の行と仮定側には契約の欄を使う。 -/
theorem completeResponses_namesPreserved {L : StandardModel.NameLists} {P : Refinement.Program}
    (T : StandardModel.DataTable P) (A : StandardModel.AssumedTable)
    (ioNames_eq : L.io = StandardModel.ioNames) (stateNames_eq : L.state = StandardModel.stateNames)
    {reply : Builtins.StatefulResponses}
    (responses : NamedCompletedResponseContract P (StandardModel.complete L T A) reply) :
    ReplyNamesPreserved (StandardModel.completeResponses L T A reply) := by
  intro keys b ts es ws R v obs R' argsAvoid response
  have unfolded : if b ∈ L.composed then
      (reply.withNonResourceIO (StandardModel.complete L T A)).ioResponse b ts es ws R (.val v) obs R'
      else (b ∈ L.io ∨ b ∈ L.state) ∧ reply.ioResponse b ts es ws R (.val v) obs R' := response
  by_cases composed : b ∈ L.composed
  · rw [ite_eq_left_of_eq_true _ _ (eq_true composed)] at unfolded
    cases key : ResourceOperation.lookup b with
    | none =>
      have lifted := (Builtins.StatefulResponses.withNonResourceIO_iff key).mp unfolded
      have selected : (if b ∈ L.composed then T.base.ioResponse b else A.ioResponse b) ts es ws (.val v) obs :=
        lifted.1
      rw [ite_eq_left_of_eq_true _ _ (eq_true composed)] at selected
      obtain ⟨row, _, rowResponse⟩ : StandardModel.ioResponse b ts es ws (.val v) obs := selected
      exact fixed_io_noMint (keys := keys) rowResponse
    | some op =>
      exact responses.io_names keys b ts es ws R v obs R' (.inr (resource_state_name key)) argsAvoid
        ((Builtins.StatefulResponses.withNonResourceIO_classified key).mp unfolded)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false composed)] at unfolded
    obtain ⟨name, raw⟩ := unfolded
    rw [ioNames_eq, stateNames_eq] at name
    exact responses.io_names keys b ts es ws R v obs R' name argsAvoid raw

/-! ## 篩の解決前後の応答 -/

/-- 同じ対象を観測し同じ終点の資源表へ進む応答が、両側の引数に対して対応する結果を持つ。
正常値は値の対応、失敗理由と終了コードは等号で比べる（設計書 07-04「Assumptions of the formalization」）。 -/
def IOResponsesCorrespond (source : Program) (rows : PredicateProjection.Table.Rows)
    (left right : Outcome → List Scope.Domain.Target → ResourceState → Prop) : Prop :=
  (∀ {out obs R'}, left out obs R' → ∃ out', OutcomeRel source rows out out' ∧ right out' obs R') ∧
  (∀ {out obs R'}, right out obs R' → ∃ out', OutcomeRel source rows out' out ∧ left out' obs R')

/-- 同じ呼出し名・型引数・効果引数・始点の資源表で、篩の解決で対応する引数の IO 応答を対応させる。 -/
def ReplyRespectsResolution (names : PrimName → Prop) (reply : Builtins.StatefulResponses) : Prop :=
  ∀ {source rows b ts es xs ys R}, names b → Values source rows xs ys →
    IOResponsesCorrespond source rows (reply.ioResponse b ts es xs R) (reply.ioResponse b ts es ys R)

/-- IO の規則が応答を読む署名の区分。 -/
def IOName (B : Builtins) (b : PrimName) : Prop :=
  ∃ s, B.sig b = some s ∧ (s.kind = .io ∨ s.kind = .exit)

/-- 同じ名前・型引数・効果引数・範囲引数で、純粋な組込みの結果を篩の解決前後で対応させる。 -/
def DeltaRespectsResolution (names : PrimName → Prop) (B : Builtins) : Prop :=
  ∀ {source rows b s ts es rs xs ys}, names b → B.sig b = some s → s.kind = .pure →
    Values source rows xs ys →
    OptionalOutcomeRel source rows (B.delta b ts es rs xs) (B.delta b ts es rs ys)

/-- 純粋な組込みの正常値にも、引数にない組込み名は現れない。 -/
def DeltaNamesPreserved (names : PrimName → Prop) (B : Builtins) : Prop :=
  ∀ keys b ts es rs ws v, names b →
    ValuesAvoid keys ws → B.delta b ts es rs ws = some (.val v) → ValueAvoid keys v

theorem DeltaNamesPreserved.avoid {names B} (preserved : DeltaNamesPreserved names B)
    {keys b ts es rs ws} (name : names b) (args : ValuesAvoid keys ws) :
    OptionalOutcomeAvoid keys (B.delta b ts es rs ws) := by
  cases h : B.delta b ts es rs ws with
  | none => trivial
  | some out =>
    cases out with
    | val v => exact preserved keys b ts es rs ws v name args h
    | err _ | exit _ => trivial

/-- 篩の模倣で使う完成表の応答契約。通常の型・資源の健全性には親の契約を使う。 -/
structure CompletedSimulationResponseContract (P : Refinement.Program) (B : Builtins)
    (reply : Builtins.StatefulResponses) : Prop extends NamedCompletedResponseContract P B reply where
  io_resolution : ReplyRespectsResolution
    (fun b => (b ∈ StandardModel.ioNames ∨ b ∈ StandardModel.stateNames) ∧ IOName B b) reply
  delta_resolution : DeltaRespectsResolution (· ∈ StandardModel.deltaNames) B
  delta_names : DeltaNamesPreserved (· ∈ StandardModel.deltaNames) B

theorem legacyModel_deltaNamesPreserved : DeltaNamesPreserved (fun _ => True) Model.builtins := by
  intro keys b ts es rs ws v _ _ answer
  change (none : Option Outcome) = some (.val v) at answer
  cases answer

theorem legacyTargets_deltaNamesPreserved : DeltaNamesPreserved (fun _ => True) ModelTargets.builtins := by
  intro keys b ts es rs ws v _ args answer
  have avoid := scope_response_noMint (name := b) (ts := ts) (es := es) (rs := rs) args
  change ScopeResponse.delta b ts es rs ws = some (.val v) at answer
  rw [answer] at avoid
  exact avoid

private theorem IOResponsesCorrespond.of_same {source rows left right}
    (same : ∀ out obs R', left out obs R' ↔ right out obs R') :
    IOResponsesCorrespond source rows left right :=
  ⟨fun {out obs R'} h => ⟨out, OutcomeRel.refl out, (same out obs R').mp h⟩,
    fun {out obs R'} h => ⟨out, OutcomeRel.refl out, (same out obs R').mpr h⟩⟩

/-- 旧模型 `Model.builtins` には IO の応答がない。 -/
theorem legacyModel_ioRespectsResolution :
    ReplyRespectsResolution (fun _ => True) Model.builtins.legacyResponses := by
  intro source rows b ts es xs ys R _ _
  apply IOResponsesCorrespond.of_same
  intro out obs R'
  change (False ∧ R' = R) ↔ (False ∧ R' = R)
  exact Iff.rfl

/-- 従来の具体表の IO は、篩の解決によって応答も対象も変わらない。 -/
theorem legacyTargets_ioRespectsResolution :
    ReplyRespectsResolution (fun _ => True) ModelTargets.builtins.legacyResponses := by
  intro source rows b ts es xs ys R _ related
  apply IOResponsesCorrespond.of_same
  intro out obs R'
  change (ModelTargets.ioResponse b ts es xs out obs ∧ R' = R) ↔
    (ModelTargets.ioResponse b ts es ys out obs ∧ R' = R)
  rw [model_targets_io_response related]

/-- 旧模型 `ModelHttp.builtins` の IO も、篩の解決によって応答・対象・資源表が変わらない。 -/
theorem legacyHttp_ioRespectsResolution :
    ReplyRespectsResolution (fun _ => True) ModelHttp.builtins.legacyResponses := by
  intro source rows b ts es xs ys R _ related
  apply IOResponsesCorrespond.of_same
  intro out obs R'
  change (ModelHttp.ioResponse b ts es xs out obs ∧ R' = R) ↔
    (ModelHttp.ioResponse b ts es ys out obs ∧ R' = R)
  rw [model_http_io_response related]

/-- 合成側の IO には合成済みの応答の対応を使い、仮定側の IO には信頼条件を使う。 -/
theorem completeResponses_ioRespectsResolution {L : StandardModel.NameLists} {P : Refinement.Program}
    (T : StandardModel.DataTable P) (A : StandardModel.AssumedTable)
    (ioNames_eq : L.io = StandardModel.ioNames) (stateNames_eq : L.state = StandardModel.stateNames)
    {reply : Builtins.StatefulResponses}
    (responses : CompletedSimulationResponseContract P (StandardModel.complete L T A) reply) :
    ReplyRespectsResolution (IOName (StandardModel.complete L T A)) (StandardModel.completeResponses L T A reply) := by
  intro source rows b ts es xs ys R readsIO related
  change IOResponsesCorrespond source rows
    (fun out obs R' => if b ∈ L.composed then
      (reply.withNonResourceIO (StandardModel.complete L T A)).ioResponse b ts es xs R out obs R'
      else (b ∈ L.io ∨ b ∈ L.state) ∧ reply.ioResponse b ts es xs R out obs R')
    (fun out obs R' => if b ∈ L.composed then
      (reply.withNonResourceIO (StandardModel.complete L T A)).ioResponse b ts es ys R out obs R'
      else (b ∈ L.io ∨ b ∈ L.state) ∧ reply.ioResponse b ts es ys R out obs R')
  by_cases composed : b ∈ L.composed
  · simp only [ite_eq_left composed]
    cases key : ResourceOperation.lookup b with
    | none =>
      apply IOResponsesCorrespond.of_same
      intro out obs R'
      simp only [Builtins.StatefulResponses.withNonResourceIO_iff key]
      change ((if b ∈ L.composed then T.base.ioResponse b else A.ioResponse b) ts es xs out obs ∧ R' = R) ↔
        ((if b ∈ L.composed then T.base.ioResponse b else A.ioResponse b) ts es ys out obs ∧ R' = R)
      simp only [ite_eq_left composed]
      change (StandardModel.ioResponse b ts es xs out obs ∧ R' = R) ↔
        (StandardModel.ioResponse b ts es ys out obs ∧ R' = R)
      have fixed : StandardModel.ioResponse b ts es xs out obs ↔ StandardModel.ioResponse b ts es ys out obs := by
        constructor <;> rintro ⟨row, selected, answer⟩
        · exact ⟨row, selected, (fixed_io_response related row _ _ _ _ _).mp answer⟩
        · exact ⟨row, selected, (fixed_io_response related row _ _ _ _ _).mpr answer⟩
      rw [fixed]
    | some op =>
      simpa only [Builtins.StatefulResponses.withNonResourceIO_classified key] using
        (responses.io_resolution (R := R) (ts := ts) (es := es) ⟨.inr (resource_state_name key), readsIO⟩ related)
  · by_cases name : b ∈ L.io ∨ b ∈ L.state
    · simp only [ite_eq_right composed, name, true_and]
      rw [ioNames_eq, stateNames_eq] at name
      exact responses.io_resolution ⟨name, readsIO⟩ related
    · apply IOResponsesCorrespond.of_same
      intro out obs R'
      simp only [ite_eq_right composed, name, false_and]

/-- 合成行と内部行は実装で応答を対応させ、仮定側の行は応答の契約で対応させる。 -/
theorem complete_pure_response {L : StandardModel.NameLists} {P : Refinement.Program}
    (T : StandardModel.DataTable P) {A : StandardModel.AssumedTable} (completion : StandardModel.Completion L T A)
    (generated : ∀ name ∈ L.delta, name ∉ StandardModel.deltaNames →
      ∃ row : PredicateProjection.Row, (StandardModel.complete L T A).delta name = row.delta)
    {reply : Builtins.StatefulResponses}
    (responses : CompletedSimulationResponseContract P (StandardModel.complete L T A) reply)
    [StandardModel.RowEnv P (StandardModel.complete L T A)]
    (core : (StandardModel.complete L T A).CoreAssumptions P)
    {Ψ source rows keys b s ts es rs xs ys a e}
    (found : (StandardModel.complete L T A).sig b = some s) (pure : s.kind = .pure)
    (typed : BuiltinArgs P (StandardModel.complete L T A) Ψ b s ts es rs ys a e)
    (related : Values source rows xs ys) (avoid : ValuesAvoid keys xs) :
    OptionalOutcomeRel source rows ((StandardModel.complete L T A).delta b ts es rs xs)
      ((StandardModel.complete L T A).delta b ts es rs ys) ∧
    OptionalOutcomeAvoid keys ((StandardModel.complete L T A).delta b ts es rs xs) := by
  let B := StandardModel.complete L T A
  have selected : (if b ∈ L.composed then T.base.sig b else if b ∈ L.assumed then A.sig b else none) = some s :=
    found
  by_cases composed : b ∈ L.composed
  · rw [ite_eq_left composed] at selected
    change (StandardModel.primitive b).map (StandardModel.Primitive.signatureWith T.sat) = some s at selected
    obtain ⟨row, lookup, rfl⟩ := Option.map_eq_some_iff.mp selected
    have key := StandardModel.primitive_name lookup
    subst b
    rw [StandardModel.RowEnv.keyDelta (P := P) (B := B) row]
    exact fixed_pure_response core row pure typed related avoid
  · rw [ite_eq_right composed] at selected
    split at selected
    next member =>
      have name : b ∈ L.delta := by
        have classes : b ∈ L.delta ∨ b ∈ L.io ∨ b ∈ L.state := by
          simpa only [StandardModel.NameLists.assumed, List.mem_append, or_assoc] using member
        rcases classes with delta | io
        · exact delta
        · have classified := completion.ioKind b s selected io
          cases key : ResourceOperation.lookup b with
          | none =>
            rw [key] at classified
            rcases classified with h | h <;> rw [pure] at h <;> cases h
          | some op =>
            rw [key] at classified
            have kind := classified.1
            cases op with
            | io op => cases op <;> rw [pure] at kind <;> cases kind
            | call op => cases op <;> rw [pure] at kind <;> cases kind
      by_cases assumed : b ∈ StandardModel.deltaNames
      · exact ⟨responses.delta_resolution assumed found pure related, responses.delta_names.avoid assumed avoid⟩
      · obtain ⟨row, delta⟩ := generated b name assumed
        simpa only [delta] using And.intro (row_delta related row ts es rs) (row_noMint (keys := keys) row ts es rs xs)
    next => contradiction

/-- 標準の一覧だけを使う完成表では、内部行の δ は現れない。 -/
theorem complete_deltaRespectsResolution {L : StandardModel.NameLists} {P : Refinement.Program}
    (T : StandardModel.DataTable P) {A : StandardModel.AssumedTable} (completion : StandardModel.Completion L T A)
    (deltaNames_eq : L.delta = StandardModel.deltaNames)
    {reply : Builtins.StatefulResponses}
    (responses : CompletedSimulationResponseContract P (StandardModel.complete L T A) reply)
    [StandardModel.RowEnv P (StandardModel.complete L T A)]
    (core : (StandardModel.complete L T A).CoreAssumptions P)
    {Ψ source rows b s ts es rs xs ys a e}
    (found : (StandardModel.complete L T A).sig b = some s) (pure : s.kind = .pure)
    (typed : BuiltinArgs P (StandardModel.complete L T A) Ψ b s ts es rs ys a e)
    (related : Values source rows xs ys) :
    OptionalOutcomeRel source rows ((StandardModel.complete L T A).delta b ts es rs xs)
      ((StandardModel.complete L T A).delta b ts es rs ys) :=
  (complete_pure_response T completion (fun _ name absent => (absent (deltaNames_eq ▸ name)).elim)
    responses core (keys := []) found pure typed related (fun _ _ _ _ => List.not_mem_nil)).1

/-! ## 応答を読む位置の分類 -/

/-- 応答を読む位置は、資源に依らない状態ではない。 -/
theorem reads_not_independent {B : Builtins} {s : State} (reads : s.ReadsReply B) :
    ¬ s.ResourceIndependent := by
  intro independent
  cases s with
  | run q k μ =>
    simp only [State.ReadsReply] at reads
    simp only [State.ResourceIndependent] at independent
    cases hv : q.view with
    | app f vs =>
      rw [hv] at reads independent
      cases f <;> simp_all
    | ret v =>
      rw [hv] at reads independent
      exact reads independent
    | escape v =>
      rw [hv] at reads independent
      exact reads independent
    | _ =>
      rw [hv] at reads
      exact reads
  | matchRun => exact reads
  | error _ k _ => exact reads independent
  | exit _ _ k _ => exact reads independent

/-- 組込みの呼出しが応答を読むなら、その区分は資源関数か、ハンドラのない IO 又は終了である。 -/
theorem reads_app_kind {B : Builtins} {q k μ b ts es rs ws sg}
    (reads : (State.run q k μ).ReadsReply B) (view : q.view = .app (.prim b ts es rs) ws)
    (sig : B.sig b = some sg) :
    sg.kind = .resourceClose ∨ sg.kind = .resourceRequest ∨
      ((sg.kind = .io ∨ sg.kind = .exit) ∧ NoHandler k (.prim b)) := by
  simp only [State.ReadsReply, view] at reads
  obtain ⟨sg', sig', kinds⟩ := reads
  rw [sig] at sig'
  cases sig'
  exact kinds

/-- 純粋な区分の組込みの呼出しは、応答を読む位置ではない。 -/
theorem reads_pure_app {B : Builtins} {q k μ b ts es rs ws sg}
    (view : q.view = .app (.prim b ts es rs) ws) (sig : B.sig b = some sg) (pure : sg.kind = .pure) :
    ¬ (State.run q k μ).ReadsReply B := by
  intro reads
  rcases reads_app_kind reads view sig with h | h | ⟨h | h, _⟩ <;> rw [pure] at h <;> cases h

/-- ストアと起点を扱う組込みの呼出しは、応答を読む位置ではない。 -/
theorem reads_not_internal {B : Builtins} {q k μ b ts es rs ws sg}
    (reads : (State.run q k μ).ReadsReply B) (view : q.view = .app (.prim b ts es rs) ws)
    (sig : B.sig b = some sg) (internal : sg.kind.Internal) : False := by
  rcases reads_app_kind reads view sig with h | h | ⟨h | h, _⟩ <;> rw [h] at internal <;> exact internal

/-- 分割できる継続は、同じ操作のハンドラを持つ。 -/
theorem SplitAt.not_noHandler {o k k1 cap h k2} (split : SplitAt o k k1 cap h k2) (absent : NoHandler k o) :
    False := by
  obtain ⟨rfl, handled, _⟩ := split
  have missing := absent cap h (by simp)
  rw [handled] at missing
  cases missing

/-- ハンドラのある IO の呼出しは、応答を読む位置ではない。 -/
theorem reads_not_handled {B : Builtins} {q k μ b ts es rs ws sg k1 cap h k2}
    (reads : (State.run q k μ).ReadsReply B) (view : q.view = .app (.prim b ts es rs) ws)
    (sig : B.sig b = some sg) (kind : sg.kind = .io ∨ sg.kind = .exit)
    (split : SplitAt (.prim b) k k1 cap h k2) : False := by
  rcases reads_app_kind reads view sig with resource | resource | ⟨_, absent⟩
  · rcases kind with kind | kind <;> rw [kind] at resource <;> cases resource
  · rcases kind with kind | kind <;> rw [kind] at resource <;> cases resource
  · exact SplitAt.not_noHandler split absent

/-- 有効な表の署名は、普通の資源関数の区分を持たない。 -/
theorem active_resource_free {config : Check.BuiltinSource} {name signature}
    (active : CheckPreparation.enabled config = true) (found : config.builtins.sig name = some signature) :
    signature.kind ≠ .resourceClose ∧ signature.kind ≠ .resourceRequest := by
  rcases active_signature_cases active found with ⟨row, _, rfl⟩ | ⟨row, rfl, _⟩
  · rw [StandardModel.Primitive.signatureWith_eq]
    exact StandardModel.Primitive.legacyKind row
  · have pure : row.signature.kind = .pure := by cases row <;> rfl
    rw [pure]
    constructor <;> intro h <;> cases h

/-- 重ねた表で生成行の名前を引くと、その行の署名を得る。 -/
theorem overlay_row_signature {B : Builtins} {rows : PredicateProjection.Table.Rows} {key row}
    (lookup : rows.lookup key = some row) : (Check.predicateOverlay B rows).sig key = some row.signature := by
  simp only [Check.predicateOverlay, lookup]

theorem overlay_row_pure (row : PredicateProjection.Row) : row.signature.kind = .pure := by
  cases row <;> rfl

private theorem letChain_not_reads {B : Builtins} {cap depth ms name args k μ sg}
    (sig : B.sig name = some sg) (pure : sg.kind = .pure) :
    ¬ (State.run (.mk cap (letChain depth ms (.app (.prim name [] [] []) args))) k μ).ReadsReply B := by
  cases ms with
  | nil => exact reads_pure_app (ts := []) (es := []) (rs := []) (ws := closeVals cap args) (by rfl) sig pure
  | cons m rest =>
    intro reads
    exact reads

private theorem ScalarPhase.not_reads {B : Builtins} [StandardModel.RowLookup B]
    {api positions values cap k μ state rank} (phase : ScalarPhase api positions values cap k μ state rank) :
    ¬ state.ReadsReply B := by
  cases phase with
  | chain before remaining split => exact letChain_not_reads (PredicateSimulation.public_signature api) rfl
  | argument before value remaining split =>
    intro reads
    exact reads trivial

private theorem AdministrativeStep.not_reads {source : Program} {B : Builtins} {first next}
    (step : AdministrativeStep source first next) : ¬ first.ReadsReply B := by
  intro reads
  cases step with
  | letIn => exact reads
  | returnValue view => simp [State.ReadsReply, view, Cont.NoReleaseHead] at reads
  | getter _ _ _ _ _ _ _ _ _ _ view => simp only [State.ReadsReply, view] at reads
  | getterDirect => exact reads
  | matchStart view => simp only [State.ReadsReply, view] at reads
  | matchBody => exact reads
  | mark view => simp [State.ReadsReply, view, Cont.NoReleaseHead] at reads

/-! ## 応答を読む位置の状態の対応の形 -/

variable {source : Program} {rows : PredicateProjection.Table.Rows} {config : Check.BuiltinSource}
variable {P Q : Refinement.Program} {σ : PathEnv} {effect : Eff}

/-- 元の状態が応答を読む位置なら、状態の対応は構造の対応の三つの形に限る。 -/
private theorem StateRel.reads_plain {B : Builtins} [StandardModel.RowLookup B] {s t}
    (related : StateRel source rows s t) (reads : s.ReadsReply B) :
    (∃ q r k l μ ν, s = .run q k μ ∧ t = .run r l ν ∧ ClosedCode source rows q r ∧
        ContRel source rows k l ∧ StoreRel source rows μ ν) ∨
      (∃ rs k l μ ν, s = .error rs k μ ∧ t = .error rs l ν ∧ ContRel source rows k l ∧
        StoreRel source rows μ ν) ∨
      (∃ n rs k l μ ν, s = .exit n rs k μ ∧ t = .exit n rs l ν ∧ ContRel source rows k l ∧
        StoreRel source rows μ ν) := by
  induction related with
  | run closure stack store => exact .inl ⟨_, _, _, _, _, _, rfl, rfl, closure, stack, store⟩
  | matchRun => exact False.elim reads
  | error stack store => exact .inr (.inl ⟨_, _, _, _, _, rfl, rfl, stack, store⟩)
  | exit stack store => exact .inr (.inr ⟨_, _, _, _, _, _, rfl, rfl, stack, store⟩)
  | scalarPhase _ _ _ _ _ _ _ _ phase => exact (ScalarPhase.not_reads phase reads).elim
  | scalarApplication _ view => exact absurd reads (reads_pure_app view (public_signature _) rfl)
  | projectedApplication _ view => exact absurd reads (reads_pure_app view (public_signature _) rfl)
  | administrative path related ih =>
    cases path with
    | nil => exact ih reads
    | cons first rest => exact (AdministrativeStep.not_reads first reads).elim

private theorem StateRel.reads_run {B : Builtins} [StandardModel.RowLookup B] {q k μ t}
    (related : StateRel source rows (.run q k μ) t) (reads : (State.run q k μ).ReadsReply B) :
    ∃ r l ν, t = .run r l ν ∧ ClosedCode source rows q r ∧ ContRel source rows k l ∧
      StoreRel source rows μ ν := by
  rcases StateRel.reads_plain related reads with
    ⟨q', r, k', l, μ', ν, same, rfl, closure, stack, store⟩ | ⟨_, _, _, _, _, same, _⟩ |
      ⟨_, _, _, _, _, _, same, _⟩
  · injection same with hq hk hμ
    subst hq hk hμ
    exact ⟨r, l, ν, rfl, closure, stack, store⟩
  · cases same
  · cases same

private theorem StateRel.reads_error {B : Builtins} [StandardModel.RowLookup B] {errors k μ t}
    (related : StateRel source rows (.error errors k μ) t) (reads : (State.error errors k μ).ReadsReply B) :
    ∃ l ν, t = .error errors l ν ∧ ContRel source rows k l ∧ StoreRel source rows μ ν := by
  rcases StateRel.reads_plain related reads with
    ⟨_, _, _, _, _, _, same, _⟩ | ⟨errors', k', l, μ', ν, same, rfl, stack, store⟩ |
      ⟨_, _, _, _, _, _, same, _⟩
  · cases same
  · injection same with he hk hμ
    subst he hk hμ
    exact ⟨l, ν, rfl, stack, store⟩
  · cases same

private theorem StateRel.reads_exit {B : Builtins} [StandardModel.RowLookup B] {code errors k μ t}
    (related : StateRel source rows (.exit code errors k μ) t)
    (reads : (State.exit code errors k μ).ReadsReply B) :
    ∃ l ν, t = .exit code errors l ν ∧ ContRel source rows k l ∧ StoreRel source rows μ ν := by
  rcases StateRel.reads_plain related reads with
    ⟨_, _, _, _, _, _, same, _⟩ | ⟨_, _, _, _, _, same, _⟩ |
      ⟨code', errors', k', l, μ', ν, same, rfl, stack, store⟩
  · cases same
  · cases same
  · injection same with hc he hk hμ
    subst hc he hk hμ
    exact ⟨l, ν, rfl, stack, store⟩

/-- 対応先の状態が応答を読む位置なら、元の状態は管理用の経路の後に、構造の対応の三つの形に至る。 -/
private theorem StateRel.reads_plain_back {s t} (related : StateRel source rows s t)
    (reads : t.ReadsReply (responseTable config rows)) :
    ∃ ready, AdministrativePath source s ready ∧
      ((∃ q r k l μ ν, ready = .run q k μ ∧ t = .run r l ν ∧ ClosedCode source rows q r ∧
          ContRel source rows k l ∧ StoreRel source rows μ ν) ∨
        (∃ rs k l μ ν, ready = .error rs k μ ∧ t = .error rs l ν ∧ ContRel source rows k l ∧
          StoreRel source rows μ ν) ∨
        (∃ n rs k l μ ν, ready = .exit n rs k μ ∧ t = .exit n rs l ν ∧ ContRel source rows k l ∧
          StoreRel source rows μ ν)) := by
  induction related with
  | run closure stack store => exact ⟨_, .nil _, .inl ⟨_, _, _, _, _, _, rfl, rfl, closure, stack, store⟩⟩
  | matchRun => exact False.elim reads
  | error stack store => exact ⟨_, .nil _, .inr (.inl ⟨_, _, _, _, _, rfl, rfl, stack, store⟩)⟩
  | exit stack store => exact ⟨_, .nil _, .inr (.inr ⟨_, _, _, _, _, _, rfl, rfl, stack, store⟩)⟩
  | scalarPhase lookup =>
    exact absurd reads (reads_pure_app (by rfl) (overlay_row_signature lookup) (overlay_row_pure _))
  | scalarApplication lookup =>
    exact absurd reads (reads_pure_app (by rfl) (overlay_row_signature lookup) (overlay_row_pure _))
  | projectedApplication lookup =>
    exact absurd reads (reads_pure_app (by rfl) (overlay_row_signature lookup) (overlay_row_pure _))
  | administrative path related ih =>
    obtain ⟨ready, rest, shape⟩ := ih reads
    exact ⟨ready, path.append rest, shape⟩

private theorem StateRel.reads_run_back {s r l ν} (related : StateRel source rows s (.run r l ν))
    (reads : (State.run r l ν).ReadsReply (responseTable config rows)) :
    ∃ ready, AdministrativePath source s ready ∧ ∃ q k μ, ready = .run q k μ ∧ ClosedCode source rows q r ∧
      ContRel source rows k l ∧ StoreRel source rows μ ν := by
  obtain ⟨ready, path, shape⟩ := StateRel.reads_plain_back (config := config) related reads
  rcases shape with ⟨q, r', k, l', μ, ν', rfl, same, closure, stack, store⟩ | ⟨_, _, _, _, _, _, same, _⟩ |
      ⟨_, _, _, _, _, _, _, same, _⟩
  · injection same with hr hl hν
    subst hr hl hν
    exact ⟨_, path, q, k, μ, rfl, closure, stack, store⟩
  · cases same
  · cases same

private theorem StateRel.reads_error_back {s errors l ν} (related : StateRel source rows s (.error errors l ν))
    (reads : (State.error errors l ν).ReadsReply (responseTable config rows)) :
    ∃ ready, AdministrativePath source s ready ∧ ∃ k μ, ready = .error errors k μ ∧
      ContRel source rows k l ∧ StoreRel source rows μ ν := by
  obtain ⟨ready, path, shape⟩ := StateRel.reads_plain_back (config := config) related reads
  rcases shape with ⟨_, _, _, _, _, _, _, same, _⟩ | ⟨errors', k, l', μ, ν', rfl, same, stack, store⟩ |
      ⟨_, _, _, _, _, _, _, same, _⟩
  · cases same
  · injection same with he hl hν
    subst he hl hν
    exact ⟨_, path, k, μ, rfl, stack, store⟩
  · cases same

private theorem StateRel.reads_exit_back {s code errors l ν}
    (related : StateRel source rows s (.exit code errors l ν))
    (reads : (State.exit code errors l ν).ReadsReply (responseTable config rows)) :
    ∃ ready, AdministrativePath source s ready ∧ ∃ k μ, ready = .exit code errors k μ ∧
      ContRel source rows k l ∧ StoreRel source rows μ ν := by
  obtain ⟨ready, path, shape⟩ := StateRel.reads_plain_back (config := config) related reads
  rcases shape with ⟨_, _, _, _, _, _, _, same, _⟩ | ⟨_, _, _, _, _, _, same, _⟩ |
      ⟨code', errors', k, l', μ, ν', rfl, same, stack, store⟩
  · cases same
  · cases same
  · injection same with hc he hl hν
    subst hc he hl hν
    exact ⟨_, path, k, μ, rfl, stack, store⟩

/-- 元の継続の先頭の解放の枠は、対応先の継続でも対応する値の解放の枠である。 -/
private theorem ContRel.release_left {k l v} (h : ContRel source rows (.release v :: k) l) :
    ∃ w l', l = .release w :: l' ∧ Value source rows v w ∧ ContRel source rows k l' := by
  cases h with
  | cons frame rest =>
    cases frame with
    | release related => exact ⟨_, _, rfl, related, rest⟩

/-- 対応先の継続の先頭の解放の枠は、元の継続でも対応する値の解放の枠である。 -/
private theorem ContRel.release_right {k l w} (h : ContRel source rows k (.release w :: l)) :
    ∃ v k', k = .release v :: k' ∧ Value source rows v w ∧ ContRel source rows k' l := by
  cases h with
  | cons frame rest =>
    cases frame with
    | release related => exact ⟨_, _, rfl, related, rest⟩

/-! ## 閉包の対応と view -/

private theorem letChain_prim_view {cap depth ms name args b ts es rs xs}
    (view : (Closure.mk cap (letChain depth ms (.app (.prim name [] [] []) args))).view =
      .app (.prim b ts es rs) xs) : b = name := by
  cases ms with
  | nil =>
    change Comp.app (Val.prim name [] [] []) (closeVals cap args) = _ at view
    injection view with head
    injection head with same
    exact same.symm
  | cons m rest => simp [letChain, Closure.view, Closure.code] at view

private theorem letChain_not_value {cap depth ms head args w}
    (view : (Closure.mk cap (letChain depth ms (.app head args))).view = .ret w ∨
      (Closure.mk cap (letChain depth ms (.app head args))).view = .escape w) : False := by
  cases ms with
  | nil => rcases view with view | view <;> simp [letChain, Closure.view, Closure.code] at view
  | cons m rest => rcases view with view | view <;> simp [letChain, Closure.view, Closure.code] at view

private theorem prim_view_name {cap name ts0 es0 rs0 args b ts es rs xs}
    (view : (Closure.mk cap (.app (.prim name ts0 es0 rs0) args)).view = .app (.prim b ts es rs) xs) :
    b = name := by
  change Comp.app (closeVal cap (.prim name ts0 es0 rs0)) (closeVals cap args) = _ at view
  injection view with head
  simp only [closeVal] at head
  injection head with same
  exact same.symm

/-- 元の閉包が非純粋な組込みの呼出しを見せるなら、対応先の閉包も同じ組込みを呼ぶ。 -/
private theorem ClosedCode.prim_view {B : Builtins} [StandardModel.RowLookup B] {q r b ts es rs xs sg}
    (related : ClosedCode source rows q r) (view : q.view = .app (.prim b ts es rs) xs)
    (sig : B.sig b = some sg) (notPure : sg.kind ≠ .pure) :
    ∃ ys, r.view = .app (.prim b ts es rs) ys ∧ Values source rows xs ys := by
  have isPublic : ∀ {api : PredicateResponse.API}, b = api.name → False := by
    intro api same
    subst same
    rw [public_signature api] at sig
    cases sig
    exact notPure rfl
  cases related with
  | mk hc code =>
    cases code with
    | app hf ha =>
      change Comp.app _ _ = _ at view
      injection view with sameF sameA
      subst sameA
      simp only [Closure.capture] at sameF
      have closedF := hf.close hc
      rw [sameF] at closedF
      refine ⟨_, ?_, ha.close hc⟩
      change Comp.app (closeVal _ _) (closeVals _ _) = _
      simp only [Closure.capture, Value.primitive_left closedF]
    | scalar => exact (isPublic (letChain_prim_view view)).elim
    | scalarValues => exact (isPublic (letChain_prim_view (depth := 0) (ms := []) view)).elim
    | scalarPlanned => exact (isPublic (letChain_prim_view view)).elim
    | projectedPlanned => exact (isPublic (letChain_prim_view view)).elim
    | projected => exact (isPublic (letChain_prim_view view)).elim
    | _ => simp [Closure.view, Closure.code] at view

/-- 元の閉包が値を返すなら、対応先の閉包も対応する値を返す。 -/
private theorem ClosedCode.ret_view {q r w} (related : ClosedCode source rows q r) (view : q.view = .ret w) :
    ∃ w', r.view = .ret w' ∧ Value source rows w w' := by
  cases related with
  | mk hc code =>
    cases code with
    | ret hv =>
      change Comp.ret _ = _ at view
      injection view with same
      subst same
      exact ⟨_, rfl, hv.close hc⟩
    | scalar => exact (letChain_not_value (.inl view)).elim
    | scalarPlanned => exact (letChain_not_value (.inl view)).elim
    | projectedPlanned => exact (letChain_not_value (.inl view)).elim
    | projected => exact (letChain_not_value (.inl view)).elim
    | _ => simp [Closure.view, Closure.code] at view

/-- 元の閉包が脱出の値を見せるなら、対応先の閉包も対応する値で脱出する。 -/
private theorem ClosedCode.escape_view {q r w} (related : ClosedCode source rows q r)
    (view : q.view = .escape w) : ∃ w', r.view = .escape w' ∧ Value source rows w w' := by
  cases related with
  | mk hc code =>
    cases code with
    | escape hv =>
      change Comp.escape _ = _ at view
      injection view with same
      subst same
      exact ⟨_, rfl, hv.close hc⟩
    | scalar => exact (letChain_not_value (.inr view)).elim
    | scalarPlanned => exact (letChain_not_value (.inr view)).elim
    | projectedPlanned => exact (letChain_not_value (.inr view)).elim
    | projected => exact (letChain_not_value (.inr view)).elim
    | _ => simp [Closure.view, Closure.code] at view

/-- 対応先の閉包が非純粋な組込みの呼出しを見せるなら、元の閉包も同じ組込みを呼ぶ。 -/
private theorem ClosedCode.prim_view_back {q r b ts es rs ys sg}
    (related : ClosedCode source rows q r) (view : r.view = .app (.prim b ts es rs) ys)
    (sig : (responseTable config rows).sig b = some sg) (notPure : sg.kind ≠ .pure) :
    ∃ xs, q.view = .app (.prim b ts es rs) xs ∧ Values source rows xs ys := by
  have generated : ∀ {key row}, rows.lookup key = some row → b = key → False := by
    intro key row lookup same
    subst same
    have found := sig.symm.trans (overlay_row_signature (B := config.builtins) lookup)
    cases found
    exact notPure (overlay_row_pure row)
  cases related with
  | mk hc code =>
    cases code with
    | app hf ha =>
      change Comp.app _ _ = _ at view
      injection view with sameG sameA
      subst sameA
      simp only [Closure.capture] at sameG
      have closedF := hf.close hc
      rw [sameG] at closedF
      refine ⟨_, ?_, ha.close hc⟩
      change Comp.app (closeVal _ _) (closeVals _ _) = _
      simp only [Closure.capture, Value.primitive_right closedF]
    | scalar lookup => exact (generated lookup (prim_view_name view)).elim
    | scalarValues lookup => exact (generated lookup (prim_view_name view)).elim
    | scalarPlanned lookup => exact (generated lookup (prim_view_name view)).elim
    | projectedPlanned lookup => exact (generated lookup (prim_view_name view)).elim
    | projected lookup => exact (generated lookup (prim_view_name view)).elim
    | _ => simp [Closure.view, Closure.code] at view

/-- 対応先の閉包が値を返すなら、元の閉包も対応する値を返す。 -/
private theorem ClosedCode.ret_view_back {q r w} (related : ClosedCode source rows q r)
    (view : r.view = .ret w) : ∃ w', q.view = .ret w' ∧ Value source rows w' w := by
  cases related with
  | mk hc code =>
    cases code with
    | ret hv =>
      change Comp.ret _ = _ at view
      injection view with same
      subst same
      exact ⟨_, rfl, hv.close hc⟩
    | _ => simp [Closure.view, Closure.code] at view

/-- 対応先の閉包が脱出の値を見せるなら、元の閉包も対応する値で脱出する。 -/
private theorem ClosedCode.escape_view_back {q r w} (related : ClosedCode source rows q r)
    (view : r.view = .escape w) : ∃ w', q.view = .escape w' ∧ Value source rows w' w := by
  cases related with
  | mk hc code =>
    cases code with
    | escape hv =>
      change Comp.escape _ = _ at view
      injection view with same
      subst same
      exact ⟨_, rfl, hv.close hc⟩
    | _ => simp [Closure.view, Closure.code] at view

/-! ## 状態付きの解放の値の一致 -/

private theorem ContTy.release_value {P B σ Ψ R e k a b Eb Re v}
    (h : ContTy P B σ Ψ R e (.release v :: k) a b Eb Re) :
    ∃ o, HasTypeV P B Ψ [] [] [] v (.opaque o (.fixed .top)) := by
  generalize same : (Frame.release v :: k) = frames at h
  induction h with
  | K_Release typed _ _ _ _ => cases same; exact ⟨_, typed⟩
  | K_Sub _ _ _ _ ih => exact ih same
  | _ => cases same

/-- 解放の枠の資源値の型付けを、計算の実行の状態の型付けから取り出す。 -/
theorem run_release_value {P B σ Eb q w l μ} (typed : StateTyE P B σ Eb (.run q (.release w :: l) μ)) :
    ∃ Ψ o, HasTypeV P B Ψ [] [] [] w (.opaque o (.fixed .top)) := by
  obtain ⟨Ψ, _, _, _, _, _, _, _, _, cont, _⟩ := typed
  obtain ⟨o, held⟩ := ContTy.release_value cont
  exact ⟨Ψ, o, held⟩

/-- 解放の枠の資源値の型付けを、失敗と終了の状態の型付けから取り出す。 -/
theorem stopped_release_value {P B σ Eb w l μ} {s : State}
    (shape : (∃ errors, s = .error errors (.release w :: l) μ) ∨
      ∃ code errors, s = .exit code errors (.release w :: l) μ)
    (typed : StateTyE P B σ Eb s) : ∃ Ψ o, HasTypeV P B Ψ [] [] [] w (.opaque o (.fixed .top)) := by
  rcases shape with ⟨errors, rfl⟩ | ⟨code, errors, rfl⟩
  · obtain ⟨Ψ, _, _, _, _, _, cont, _⟩ := typed
    obtain ⟨o, held⟩ := ContTy.release_value cont
    exact ⟨Ψ, o, held⟩
  · obtain ⟨Ψ, _, _, _, _, _, cont, _⟩ := typed
    obtain ⟨o, held⟩ := ContTy.release_value cont
    exact ⟨Ψ, o, held⟩

/-- 状態付きの解放で、対応先の解放の枠の資源値が資源の型に型付けられていれば、元の値も同じ値である。
旧の有効な表の解放の応答から得た一致（`active_release_inputs_equal`）に当たる。 -/
theorem stateful_release_inputs_equal {P B Ψ o v w}
    (typed : HasTypeV P B Ψ [] [] [] w (.opaque o (.fixed .top))) (related : Value source rows v w) : v = w :=
  held_input_equal typed (show (Ty.opaque o (.fixed .top)).Holds o .path (.fixed .top) from Or.inr rfl) related

/-! ## 応答を読む段の両向きの対応 -/

private theorem descends_before {P B σ reply a events b label c}
    (steps : ConfigSteps P B σ reply a events b) (step : ConfigStep P B σ reply b label c) :
    ConfigDescends P B σ reply c a := by
  induction steps with
  | nil => exact .one step
  | cons first _ ih => exact .more first (ih step)

/-- 元の状態の応答を読む段は、対応先の同じ応答を読む一段に対応する。対応先の型付けは構成の型付けの保存で、
元の生成名の不在は IO の正常値の条件と元の継続・ストアから保つ。 -/
theorem Setting.replyForward [StandardModel.RowLookup config.builtins]
    (setting : Setting source rows config P Q σ) {reply : Builtins.StatefulResponses}
    (stateful : (responseTable config rows).StatefulCoreAssumptions Q reply) (names : ReplyNamesPreserved reply) :
    ConfigTrace.ReplyProgress P config.builtins Q (responseTable config rows) σ reply reply
      (InvariantRel source rows Q (responseTable config rows) σ effect)
      (ResourceWF Q (responseTable config rows)) := by
  intro s t R label c' related inv reads step
  obtain ⟨rel, avoid, typed⟩ := related
  have sourceActive := CheckPreparation.enabled_resolved_base setting.active
  have finish : ∀ {label d'}, ConfigStep Q (responseTable config rows) σ reply (t, R) label d' →
      ConfigTyE Q (responseTable config rows) σ effect d' := fun targetStep =>
    ConfigTyE.step_preserved setting.wellFormed setting.wellTyped setting.effects stateful
      setting.pathEnvironment (show ConfigTyE Q (responseTable config rows) σ effect (t, R) from ⟨typed, inv⟩)
      targetStep
  cases step with
  | E_Ordinary independent _ => exact (reads_not_independent reads independent).elim
  | E_InternalPrim view sig internal _ => exact (reads_not_internal reads view sig internal).elim
  | E_Prim view sig kind _ _ => exact absurd reads (reads_pure_app view sig kind)
  | E_Err view sig kind _ _ => exact absurd reads (reads_pure_app view sig kind)
  | E_ResourceClose _ sig kind => exact ((active_resource_free sourceActive sig).1 kind).elim
  | E_ResourceCloseErr _ sig kind => exact ((active_resource_free sourceActive sig).1 kind).elim
  | E_ResourceRequest _ sig kind => exact ((active_resource_free sourceActive sig).2 kind).elim
  | E_ResourceRequestErr _ sig kind => exact ((active_resource_free sourceActive sig).2 kind).elim
  | E_IO view sig kind unhandled response =>
    obtain ⟨r, l, ν, rfl, closure, stack, store⟩ := StateRel.reads_run rel reads
    obtain ⟨absent, argsAvoid⟩ := primitive_inputs_avoid avoid view
    have targetSig := overlay_signature absent sig
    obtain ⟨ys, second, arguments⟩ := closure.prim_view view sig (by simp [kind])
    obtain ⟨Ψ, a, e, args⟩ :=
      StateTyE.builtin_args setting.wellFormed setting.wellTyped setting.core typed second targetSig
    have same := active_io_inputs_equal setting.active targetSig (Or.inl kind) args arguments
    subst same
    have targetStep := ConfigStep.E_IO (P := Q) (σ := σ) (μ := ν) second targetSig kind
      ((stack.noHandler _).mp unhandled) response
    have destination := finish targetStep
    exact ⟨_, ConfigSteps.single targetStep, .one targetStep,
      ⟨.run (.pure (.ret (.refl _))) stack store, ret_avoid (names.avoid argsAvoid response) avoid.2.1 avoid.2.2,
        destination.1⟩, rfl, destination.2⟩
  | E_IOErr view sig kind unhandled response =>
    obtain ⟨r, l, ν, rfl, closure, stack, store⟩ := StateRel.reads_run rel reads
    obtain ⟨absent, _⟩ := primitive_inputs_avoid avoid view
    have targetSig := overlay_signature absent sig
    obtain ⟨ys, second, arguments⟩ := closure.prim_view view sig (by rcases kind with h | h <;> simp [h])
    obtain ⟨Ψ, a, e, args⟩ :=
      StateTyE.builtin_args setting.wellFormed setting.wellTyped setting.core typed second targetSig
    have same := active_io_inputs_equal setting.active targetSig kind args arguments
    subst same
    have targetStep := ConfigStep.E_IOErr (P := Q) (σ := σ) (μ := ν) second targetSig kind
      ((stack.noHandler _).mp unhandled) response
    have destination := finish targetStep
    exact ⟨_, ConfigSteps.single targetStep, .one targetStep,
      ⟨.error stack store, avoid.2, destination.1⟩, rfl, destination.2⟩
  | E_Exit view sig kind unhandled response =>
    obtain ⟨r, l, ν, rfl, closure, stack, store⟩ := StateRel.reads_run rel reads
    obtain ⟨absent, _⟩ := primitive_inputs_avoid avoid view
    have targetSig := overlay_signature absent sig
    obtain ⟨ys, second, arguments⟩ := closure.prim_view view sig (by simp [kind])
    obtain ⟨Ψ, a, e, args⟩ :=
      StateTyE.builtin_args setting.wellFormed setting.wellTyped setting.core typed second targetSig
    have same := active_io_inputs_equal setting.active targetSig (Or.inr kind) args arguments
    subst same
    have targetStep := ConfigStep.E_Exit (P := Q) (σ := σ) (μ := ν) second targetSig kind
      ((stack.noHandler _).mp unhandled) response
    have destination := finish targetStep
    exact ⟨_, ConfigSteps.single targetStep, .one targetStep,
      ⟨.exit stack store, avoid.2, destination.1⟩, rfl, destination.2⟩
  | E_OpPrim view sig kind split _ _ => exact (reads_not_handled reads view sig kind split).elim
  | E_Use view => simp [State.ReadsReply, view] at reads
  | @E_Release q w v k μ _ out R' view response =>
    obtain ⟨r, l', ν, rfl, closure, stack, store⟩ := StateRel.reads_run rel reads
    obtain ⟨w', second, returned⟩ := closure.ret_view view
    obtain ⟨w0, l, rfl, released, rest⟩ := ContRel.release_left stack
    obtain ⟨Ψ, o, held⟩ := run_release_value typed
    have same := stateful_release_inputs_equal held released
    subst same
    have targetStep := ConfigStep.E_Release (P := Q) (B := responseTable config rows) (σ := σ)
      (k := l) (μ := ν) second response
    have destination := finish targetStep
    have restAvoid := (ContAvoid.cons.mp avoid.2.1).2
    have valueAvoid := avoid.1.view
    rw [view] at valueAvoid
    refine ⟨_, ConfigSteps.single targetStep, .one targetStep, ⟨?_, ?_, destination.1⟩, rfl, destination.2⟩
    · rcases out with (_ | _) | _ | _
      · exact .run (.pure (.ret returned)) rest store
      · exact .error rest store
      · exact .run (.pure (.ret returned)) rest store
      · exact .error rest store
    · rcases out with (_ | _) | _ | _
      · exact ret_avoid valueAvoid restAvoid avoid.2.2
      · exact ⟨restAvoid, avoid.2.2⟩
      · exact ret_avoid valueAvoid restAvoid avoid.2.2
      · exact ⟨restAvoid, avoid.2.2⟩
  | @E_EscRel q w v k μ _ out R' view response =>
    obtain ⟨r, l', ν, rfl, closure, stack, store⟩ := StateRel.reads_run rel reads
    obtain ⟨w', second, returned⟩ := closure.escape_view view
    obtain ⟨w0, l, rfl, released, rest⟩ := ContRel.release_left stack
    obtain ⟨Ψ, o, held⟩ := run_release_value typed
    have same := stateful_release_inputs_equal held released
    subst same
    have targetStep := ConfigStep.E_EscRel (P := Q) (B := responseTable config rows) (σ := σ)
      (k := l) (μ := ν) second response
    have destination := finish targetStep
    have restAvoid := (ContAvoid.cons.mp avoid.2.1).2
    have valueAvoid := avoid.1.view
    rw [view] at valueAvoid
    refine ⟨_, ConfigSteps.single targetStep, .one targetStep, ⟨?_, ?_, destination.1⟩, rfl, destination.2⟩
    · rcases out with (_ | _) | _ | _
      · exact .run (.pure (.escape returned)) rest store
      · exact .error rest store
      · exact .run (.pure (.escape returned)) rest store
      · exact .error rest store
    · rcases out with (_ | _) | _ | _
      · exact ret_avoid valueAvoid restAvoid avoid.2.2
      · exact ⟨restAvoid, avoid.2.2⟩
      · exact ret_avoid valueAvoid restAvoid avoid.2.2
      · exact ⟨restAvoid, avoid.2.2⟩
  | @E_ErrRel errors v k μ _ out R' response =>
    obtain ⟨l', ν, rfl, stack, store⟩ := StateRel.reads_error rel reads
    obtain ⟨w0, l, rfl, released, rest⟩ := ContRel.release_left stack
    obtain ⟨Ψ, o, held⟩ := stopped_release_value (.inl ⟨_, rfl⟩) typed
    have same := stateful_release_inputs_equal held released
    subst same
    have targetStep := ConfigStep.E_ErrRel (P := Q) (B := responseTable config rows) (σ := σ)
      (rs := errors) (k := l) (μ := ν) response
    have destination := finish targetStep
    have restAvoid := (ContAvoid.cons.mp avoid.1).2
    refine ⟨_, ConfigSteps.single targetStep, .one targetStep, ⟨?_, ?_, destination.1⟩, rfl, destination.2⟩
    · rcases out with (_ | _) | _ | _ <;> exact .error rest store
    · rcases out with (_ | _) | _ | _ <;> exact ⟨restAvoid, avoid.2⟩
  | @E_ExitRel code errors v k μ _ out R' response =>
    obtain ⟨l', ν, rfl, stack, store⟩ := StateRel.reads_exit rel reads
    obtain ⟨w0, l, rfl, released, rest⟩ := ContRel.release_left stack
    obtain ⟨Ψ, o, held⟩ := stopped_release_value (.inr ⟨_, _, rfl⟩) typed
    have same := stateful_release_inputs_equal held released
    subst same
    have targetStep := ConfigStep.E_ExitRel (P := Q) (B := responseTable config rows) (σ := σ)
      (n := code) (rs := errors) (k := l) (μ := ν) response
    have destination := finish targetStep
    have restAvoid := (ContAvoid.cons.mp avoid.1).2
    refine ⟨_, ConfigSteps.single targetStep, .one targetStep, ⟨?_, ?_, destination.1⟩, rfl, destination.2⟩
    · rcases out with (_ | _) | _ | _ <;> exact .exit rest store
    · rcases out with (_ | _) | _ | _ <;> exact ⟨restAvoid, avoid.2⟩
  | E_Resume view _ => simp [State.ReadsReply, view] at reads
  | E_ResumeErr view _ => simp [State.ReadsReply, view] at reads
  | E_Drop view _ => simp [State.ReadsReply, view, Cont.NoReleaseHead] at reads
  | E_DropRel view _ => simp [State.ReadsReply, view, Cont.NoReleaseHead] at reads
  | E_EscDrop view _ => simp [State.ReadsReply, view, Cont.NoReleaseHead] at reads
  | E_EscDropRel view _ => simp [State.ReadsReply, view, Cont.NoReleaseHead] at reads
  | E_ErrDrop _ => simp [State.ReadsReply, Cont.NoReleaseHead] at reads
  | E_ErrDropRel _ => simp [State.ReadsReply, Cont.NoReleaseHead] at reads
  | E_ExitDrop _ => simp [State.ReadsReply, Cont.NoReleaseHead] at reads
  | E_ExitDropRel _ => simp [State.ReadsReply, Cont.NoReleaseHead] at reads

/-- 対応先の状態の応答を読む段は、元の状態の管理用の段の後の、同じ応答を読む一段に対応する。
元の管理用の段は事象を出さないので、元の表の純粋な区分が資源の正規鍵を持たなければ同じ資源表で進む。 -/
theorem Setting.replyBackward (setting : Setting source rows config P Q σ) {reply : Builtins.StatefulResponses}
    (stateful : (responseTable config rows).StatefulCoreAssumptions Q reply) (names : ReplyNamesPreserved reply)
    (sourcePure : config.builtins.PureResourceFree) :
    ConfigTrace.ReplyProgress Q (responseTable config rows) P config.builtins σ reply reply
      (fun t s => InvariantRel source rows Q (responseTable config rows) σ effect s t)
      (ResourceWF Q (responseTable config rows)) := by
  intro t s R label d' related inv reads step
  obtain ⟨rel, avoid, typed⟩ := related
  have targetActive := setting.active
  have destination := ConfigTyE.step_preserved setting.wellFormed setting.wellTyped setting.effects stateful
    setting.pathEnvironment (show ConfigTyE Q (responseTable config rows) σ effect (t, R) from ⟨typed, inv⟩) step
  have assemble : ∀ {ready c'}, AdministrativePath source s ready →
      ConfigStep P config.builtins σ reply (ready, R) label c' →
      StateRel source rows c'.state d'.state → NoGeneratedKeys rows c'.state → c'.resources = d'.resources →
      ∃ c'', ConfigSteps P config.builtins σ reply (s, R) label.toList c'' ∧
        ConfigDescends P config.builtins σ reply c'' (s, R) ∧
        ConfigTrace.Lift (fun t s => InvariantRel source rows Q (responseTable config rows) σ effect s t)
          (ResourceWF Q (responseTable config rows)) d' c'' := by
    intro ready c' path sourceStep rel' avoid' sameR
    have beginning := ConfigSteps.of_steps (reply := reply) (R := R) sourcePure
      (fun _ member => by cases member) (path.realize (B := config.builtins) (σ := σ) setting.program.getters)
    exact ⟨c', ConfigSteps.append beginning (ConfigSteps.single sourceStep), descends_before beginning sourceStep,
      ⟨rel', avoid', destination.1⟩, sameR.symm, destination.2⟩
  cases step with
  | E_Ordinary independent _ => exact (reads_not_independent reads independent).elim
  | E_InternalPrim view sig internal _ => exact (reads_not_internal reads view sig internal).elim
  | E_Prim view sig kind _ _ => exact absurd reads (reads_pure_app view sig kind)
  | E_Err view sig kind _ _ => exact absurd reads (reads_pure_app view sig kind)
  | E_ResourceClose _ sig kind => exact ((active_resource_free targetActive sig).1 kind).elim
  | E_ResourceCloseErr _ sig kind => exact ((active_resource_free targetActive sig).1 kind).elim
  | E_ResourceRequest _ sig kind => exact ((active_resource_free targetActive sig).2 kind).elim
  | E_ResourceRequestErr _ sig kind => exact ((active_resource_free targetActive sig).2 kind).elim
  | E_IO view sig kind unhandled response =>
    obtain ⟨ready, path, q, k, μ, rfl, closure, stack, store⟩ := StateRel.reads_run_back rel reads
    have readyAvoid := path.noMint avoid
    obtain ⟨xs, sourceView, arguments⟩ := closure.prim_view_back view sig (by simp [kind])
    obtain ⟨absent, argsAvoid⟩ := primitive_inputs_avoid readyAvoid sourceView
    have sourceSig := (overlay_signature_eq absent).symm.trans sig
    obtain ⟨Ψ, a, e, args⟩ :=
      StateTyE.builtin_args setting.wellFormed setting.wellTyped setting.core typed view sig
    have same := active_io_inputs_equal setting.active sig (Or.inl kind) args arguments
    subst same
    have sourceStep := ConfigStep.E_IO (P := P) (σ := σ) (μ := μ) sourceView sourceSig kind
      ((stack.noHandler _).mpr unhandled) response
    exact assemble path sourceStep (.run (.pure (.ret (.refl _))) stack store)
      (ret_avoid (names.avoid argsAvoid response) readyAvoid.2.1 readyAvoid.2.2) rfl
  | E_IOErr view sig kind unhandled response =>
    obtain ⟨ready, path, q, k, μ, rfl, closure, stack, store⟩ := StateRel.reads_run_back rel reads
    have readyAvoid := path.noMint avoid
    obtain ⟨xs, sourceView, arguments⟩ :=
      closure.prim_view_back view sig (by rcases kind with h | h <;> simp [h])
    obtain ⟨absent, _⟩ := primitive_inputs_avoid readyAvoid sourceView
    have sourceSig := (overlay_signature_eq absent).symm.trans sig
    obtain ⟨Ψ, a, e, args⟩ :=
      StateTyE.builtin_args setting.wellFormed setting.wellTyped setting.core typed view sig
    have same := active_io_inputs_equal setting.active sig kind args arguments
    subst same
    have sourceStep := ConfigStep.E_IOErr (P := P) (σ := σ) (μ := μ) sourceView sourceSig kind
      ((stack.noHandler _).mpr unhandled) response
    exact assemble path sourceStep (.error stack store) readyAvoid.2 rfl
  | E_Exit view sig kind unhandled response =>
    obtain ⟨ready, path, q, k, μ, rfl, closure, stack, store⟩ := StateRel.reads_run_back rel reads
    have readyAvoid := path.noMint avoid
    obtain ⟨xs, sourceView, arguments⟩ := closure.prim_view_back view sig (by simp [kind])
    obtain ⟨absent, _⟩ := primitive_inputs_avoid readyAvoid sourceView
    have sourceSig := (overlay_signature_eq absent).symm.trans sig
    obtain ⟨Ψ, a, e, args⟩ :=
      StateTyE.builtin_args setting.wellFormed setting.wellTyped setting.core typed view sig
    have same := active_io_inputs_equal setting.active sig (Or.inr kind) args arguments
    subst same
    have sourceStep := ConfigStep.E_Exit (P := P) (σ := σ) (μ := μ) sourceView sourceSig kind
      ((stack.noHandler _).mpr unhandled) response
    exact assemble path sourceStep (.exit stack store) readyAvoid.2 rfl
  | E_OpPrim view sig kind split _ _ => exact (reads_not_handled reads view sig kind split).elim
  | E_Use view => simp [State.ReadsReply, view] at reads
  | @E_Release r w v l ν _ out R' view response =>
    obtain ⟨ready, path, q, k, μ, rfl, closure, stack, store⟩ := StateRel.reads_run_back rel reads
    have readyAvoid := path.noMint avoid
    obtain ⟨w', sourceView, returned⟩ := closure.ret_view_back view
    obtain ⟨v0, k', rfl, released, rest⟩ := ContRel.release_right stack
    obtain ⟨Ψ, o, held⟩ := run_release_value typed
    have same := stateful_release_inputs_equal held released
    subst same
    have sourceStep := ConfigStep.E_Release (P := P) (B := config.builtins) (σ := σ) (k := k') (μ := μ)
      sourceView response
    have restAvoid := (ContAvoid.cons.mp readyAvoid.2.1).2
    have valueAvoid := readyAvoid.1.view
    rw [sourceView] at valueAvoid
    refine assemble path sourceStep ?_ ?_ rfl
    · rcases out with (_ | _) | _ | _
      · exact .run (.pure (.ret returned)) rest store
      · exact .error rest store
      · exact .run (.pure (.ret returned)) rest store
      · exact .error rest store
    · rcases out with (_ | _) | _ | _
      · exact ret_avoid valueAvoid restAvoid readyAvoid.2.2
      · exact ⟨restAvoid, readyAvoid.2.2⟩
      · exact ret_avoid valueAvoid restAvoid readyAvoid.2.2
      · exact ⟨restAvoid, readyAvoid.2.2⟩
  | @E_EscRel r w v l ν _ out R' view response =>
    obtain ⟨ready, path, q, k, μ, rfl, closure, stack, store⟩ := StateRel.reads_run_back rel reads
    have readyAvoid := path.noMint avoid
    obtain ⟨w', sourceView, returned⟩ := closure.escape_view_back view
    obtain ⟨v0, k', rfl, released, rest⟩ := ContRel.release_right stack
    obtain ⟨Ψ, o, held⟩ := run_release_value typed
    have same := stateful_release_inputs_equal held released
    subst same
    have sourceStep := ConfigStep.E_EscRel (P := P) (B := config.builtins) (σ := σ) (k := k') (μ := μ)
      sourceView response
    have restAvoid := (ContAvoid.cons.mp readyAvoid.2.1).2
    have valueAvoid := readyAvoid.1.view
    rw [sourceView] at valueAvoid
    refine assemble path sourceStep ?_ ?_ rfl
    · rcases out with (_ | _) | _ | _
      · exact .run (.pure (.escape returned)) rest store
      · exact .error rest store
      · exact .run (.pure (.escape returned)) rest store
      · exact .error rest store
    · rcases out with (_ | _) | _ | _
      · exact ret_avoid valueAvoid restAvoid readyAvoid.2.2
      · exact ⟨restAvoid, readyAvoid.2.2⟩
      · exact ret_avoid valueAvoid restAvoid readyAvoid.2.2
      · exact ⟨restAvoid, readyAvoid.2.2⟩
  | @E_ErrRel errors v l ν _ out R' response =>
    obtain ⟨ready, path, k, μ, rfl, stack, store⟩ := StateRel.reads_error_back rel reads
    have readyAvoid := path.noMint avoid
    obtain ⟨v0, k', rfl, released, rest⟩ := ContRel.release_right stack
    obtain ⟨Ψ, o, held⟩ := stopped_release_value (.inl ⟨_, rfl⟩) typed
    have same := stateful_release_inputs_equal held released
    subst same
    have sourceStep := ConfigStep.E_ErrRel (P := P) (B := config.builtins) (σ := σ)
      (rs := errors) (k := k') (μ := μ) response
    have restAvoid := (ContAvoid.cons.mp readyAvoid.1).2
    refine assemble path sourceStep ?_ ?_ rfl
    · rcases out with (_ | _) | _ | _ <;> exact .error rest store
    · rcases out with (_ | _) | _ | _ <;> exact ⟨restAvoid, readyAvoid.2⟩
  | @E_ExitRel code errors v l ν _ out R' response =>
    obtain ⟨ready, path, k, μ, rfl, stack, store⟩ := StateRel.reads_exit_back rel reads
    have readyAvoid := path.noMint avoid
    obtain ⟨v0, k', rfl, released, rest⟩ := ContRel.release_right stack
    obtain ⟨Ψ, o, held⟩ := stopped_release_value (.inr ⟨_, _, rfl⟩) typed
    have same := stateful_release_inputs_equal held released
    subst same
    have sourceStep := ConfigStep.E_ExitRel (P := P) (B := config.builtins) (σ := σ)
      (n := code) (rs := errors) (k := k') (μ := μ) response
    have restAvoid := (ContAvoid.cons.mp readyAvoid.1).2
    refine assemble path sourceStep ?_ ?_ rfl
    · rcases out with (_ | _) | _ | _ <;> exact .exit rest store
    · rcases out with (_ | _) | _ | _ <;> exact ⟨restAvoid, readyAvoid.2⟩
  | E_Resume view _ => simp [State.ReadsReply, view] at reads
  | E_ResumeErr view _ => simp [State.ReadsReply, view] at reads
  | E_Drop view _ => simp [State.ReadsReply, view, Cont.NoReleaseHead] at reads
  | E_DropRel view _ => simp [State.ReadsReply, view, Cont.NoReleaseHead] at reads
  | E_EscDrop view _ => simp [State.ReadsReply, view, Cont.NoReleaseHead] at reads
  | E_EscDropRel view _ => simp [State.ReadsReply, view, Cont.NoReleaseHead] at reads
  | E_ErrDrop _ => simp [State.ReadsReply, Cont.NoReleaseHead] at reads
  | E_ErrDropRel _ => simp [State.ReadsReply, Cont.NoReleaseHead] at reads
  | E_ExitDrop _ => simp [State.ReadsReply, Cont.NoReleaseHead] at reads
  | E_ExitDropRel _ => simp [State.ReadsReply, Cont.NoReleaseHead] at reads

/-! ## 解決を有効にしない表での応答段 -/

/-- 明示 close と要求取得の応答は、篩の解決で対応する引数について同じ引数を読み、引数が避ける組込み名を結果でも
避ける。対応先の引数の型付けと始点の資源表の整形式を前提に取る。 -/
def ResourceCallsAgree (source : Program) (rows : PredicateProjection.Table.Rows) (Q : Refinement.Program)
    (D : Builtins) (reply : Builtins.StatefulResponses) : Prop :=
  ∀ {keys b sg ts es rs xs ys R out err R' Ψ a e}, D.sig b = some sg →
    (sg.kind = .resourceClose ∨ sg.kind = .resourceRequest) →
    BuiltinArgs Q D Ψ b sg ts es rs ys a e → ResourceWF Q D R → Values source rows xs ys → ValuesAvoid keys xs →
    (reply.resourceResponse b ts es rs xs R out err R' ∨ reply.resourceResponse b ts es rs ys R out err R') →
    xs = ys ∧ OutcomeAvoid keys out

/-- 元の状態の応答を読む段は、対応先の応答を読む一段に対応する。IO の引数と結果は値の対応で比べ、資源表は等しい。 -/
theorem CoreSetting.relatedReplyProgress [StandardModel.RowLookup config.builtins]
    (setting : CoreSetting source rows config P Q σ) {reply : Builtins.StatefulResponses}
    (stateful : (responseTable config rows).StatefulCoreAssumptions Q reply) (names : ReplyNamesPreserved reply)
    (resolution : ReplyRespectsResolution (IOName (responseTable config rows)) reply)
    (resources : ResourceCallsAgree source rows Q (responseTable config rows) reply) :
    ConfigTrace.RelatedReplyProgress (EventsRel source rows) P config.builtins Q (responseTable config rows) σ
      reply reply (InvariantRel source rows Q (responseTable config rows) σ effect)
      (ResourceWF Q (responseTable config rows)) := by
  intro s t R label c' related inv reads step
  obtain ⟨rel, avoid, typed⟩ := related
  have finish : ∀ {label d'}, ConfigStep Q (responseTable config rows) σ reply (t, R) label d' →
      ConfigTyE Q (responseTable config rows) σ effect d' := fun targetStep =>
    ConfigTyE.step_preserved setting.wellFormed setting.wellTyped setting.effects stateful
      setting.pathEnvironment (show ConfigTyE Q (responseTable config rows) σ effect (t, R) from ⟨typed, inv⟩)
      targetStep
  cases step with
  | E_Ordinary independent _ => exact (reads_not_independent reads independent).elim
  | E_InternalPrim view sig internal _ => exact (reads_not_internal reads view sig internal).elim
  | E_Prim view sig kind _ _ => exact absurd reads (reads_pure_app view sig kind)
  | E_Err view sig kind _ _ => exact absurd reads (reads_pure_app view sig kind)
  | E_ResourceClose view sig kind key response =>
    obtain ⟨r, l, ν, rfl, closure, stack, store⟩ := StateRel.reads_run rel reads
    obtain ⟨absent, argsAvoid⟩ := primitive_inputs_avoid avoid view
    have targetSig := overlay_signature absent sig
    obtain ⟨ys, second, arguments⟩ := closure.prim_view view sig (by simp [kind])
    obtain ⟨Ψ, a, e, args⟩ :=
      StateTyE.builtin_args setting.wellFormed setting.wellTyped setting.core typed second targetSig
    obtain ⟨same, outAvoid⟩ := resources targetSig (.inl kind) args inv arguments argsAvoid (.inl response)
    subst same
    have targetStep := ConfigStep.E_ResourceClose (P := Q) (σ := σ) (k := l) (μ := ν) second targetSig kind key response
    have destination := finish targetStep
    exact ⟨_, _, EventsRel.refl source rows _, ConfigSteps.single targetStep, .one targetStep,
      ⟨.run (.pure (.ret (.refl _))) stack store, ret_avoid outAvoid avoid.2.1 avoid.2.2, destination.1⟩,
      rfl, destination.2⟩
  | E_ResourceCloseErr view sig kind key response =>
    obtain ⟨r, l, ν, rfl, closure, stack, store⟩ := StateRel.reads_run rel reads
    obtain ⟨absent, argsAvoid⟩ := primitive_inputs_avoid avoid view
    have targetSig := overlay_signature absent sig
    obtain ⟨ys, second, arguments⟩ := closure.prim_view view sig (by simp [kind])
    obtain ⟨Ψ, a, e, args⟩ :=
      StateTyE.builtin_args setting.wellFormed setting.wellTyped setting.core typed second targetSig
    obtain ⟨same, _⟩ := resources targetSig (.inl kind) args inv arguments argsAvoid (.inl response)
    subst same
    have targetStep := ConfigStep.E_ResourceCloseErr (P := Q) (σ := σ) (k := l) (μ := ν) second targetSig kind key response
    have destination := finish targetStep
    exact ⟨_, _, EventsRel.refl source rows _, ConfigSteps.single targetStep, .one targetStep,
      ⟨.error stack store, avoid.2, destination.1⟩, rfl, destination.2⟩
  | E_ResourceRequest view sig kind key response =>
    obtain ⟨r, l, ν, rfl, closure, stack, store⟩ := StateRel.reads_run rel reads
    obtain ⟨absent, argsAvoid⟩ := primitive_inputs_avoid avoid view
    have targetSig := overlay_signature absent sig
    obtain ⟨ys, second, arguments⟩ := closure.prim_view view sig (by simp [kind])
    obtain ⟨Ψ, a, e, args⟩ :=
      StateTyE.builtin_args setting.wellFormed setting.wellTyped setting.core typed second targetSig
    obtain ⟨same, outAvoid⟩ := resources targetSig (.inr kind) args inv arguments argsAvoid (.inl response)
    subst same
    have targetStep := ConfigStep.E_ResourceRequest (P := Q) (σ := σ) (k := l) (μ := ν) second targetSig kind key response
    have destination := finish targetStep
    exact ⟨_, _, EventsRel.refl source rows _, ConfigSteps.single targetStep, .one targetStep,
      ⟨.run (.pure (.ret (.refl _))) stack store, ret_avoid outAvoid avoid.2.1 avoid.2.2, destination.1⟩,
      rfl, destination.2⟩
  | E_ResourceRequestErr view sig kind key response =>
    obtain ⟨r, l, ν, rfl, closure, stack, store⟩ := StateRel.reads_run rel reads
    obtain ⟨absent, argsAvoid⟩ := primitive_inputs_avoid avoid view
    have targetSig := overlay_signature absent sig
    obtain ⟨ys, second, arguments⟩ := closure.prim_view view sig (by simp [kind])
    obtain ⟨Ψ, a, e, args⟩ :=
      StateTyE.builtin_args setting.wellFormed setting.wellTyped setting.core typed second targetSig
    obtain ⟨same, _⟩ := resources targetSig (.inr kind) args inv arguments argsAvoid (.inl response)
    subst same
    have targetStep := ConfigStep.E_ResourceRequestErr (P := Q) (σ := σ) (k := l) (μ := ν) second targetSig kind key response
    have destination := finish targetStep
    exact ⟨_, _, EventsRel.refl source rows _, ConfigSteps.single targetStep, .one targetStep,
      ⟨.error stack store, avoid.2, destination.1⟩, rfl, destination.2⟩
  | E_IO view sig kind unhandled response =>
    obtain ⟨r, l, ν, rfl, closure, stack, store⟩ := StateRel.reads_run rel reads
    obtain ⟨absent, argsAvoid⟩ := primitive_inputs_avoid avoid view
    have targetSig := overlay_signature absent sig
    obtain ⟨ys, second, arguments⟩ := closure.prim_view view sig (by simp [kind])
    obtain ⟨out', outcome, response'⟩ := (resolution ⟨_, targetSig, .inl kind⟩ arguments).1 response
    cases outcome with
    | value values =>
      have targetStep := ConfigStep.E_IO (P := Q) (σ := σ) (μ := ν) second targetSig kind
        ((stack.noHandler _).mp unhandled) response'
      have destination := finish targetStep
      exact ⟨_, _, .cons (.io arguments (.value values)) .nil, ConfigSteps.single targetStep, .one targetStep,
        ⟨.run (.pure (.ret values)) stack store, ret_avoid (names.avoid argsAvoid response) avoid.2.1 avoid.2.2,
          destination.1⟩, rfl, destination.2⟩
  | E_IOErr view sig kind unhandled response =>
    obtain ⟨r, l, ν, rfl, closure, stack, store⟩ := StateRel.reads_run rel reads
    obtain ⟨absent, _⟩ := primitive_inputs_avoid avoid view
    have targetSig := overlay_signature absent sig
    obtain ⟨ys, second, arguments⟩ := closure.prim_view view sig (by rcases kind with h | h <;> simp [h])
    obtain ⟨out', outcome, response'⟩ := (resolution ⟨_, targetSig, kind⟩ arguments).1 response
    cases outcome with
    | error _ =>
      have targetStep := ConfigStep.E_IOErr (P := Q) (σ := σ) (μ := ν) second targetSig kind
        ((stack.noHandler _).mp unhandled) response'
      have destination := finish targetStep
      exact ⟨_, _, .cons (.io arguments (.error _)) .nil, ConfigSteps.single targetStep, .one targetStep,
        ⟨.error stack store, avoid.2, destination.1⟩, rfl, destination.2⟩
  | E_Exit view sig kind unhandled response =>
    obtain ⟨r, l, ν, rfl, closure, stack, store⟩ := StateRel.reads_run rel reads
    obtain ⟨absent, _⟩ := primitive_inputs_avoid avoid view
    have targetSig := overlay_signature absent sig
    obtain ⟨ys, second, arguments⟩ := closure.prim_view view sig (by simp [kind])
    obtain ⟨out', outcome, response'⟩ := (resolution ⟨_, targetSig, .inr kind⟩ arguments).1 response
    cases outcome with
    | exit _ =>
      have targetStep := ConfigStep.E_Exit (P := Q) (σ := σ) (μ := ν) second targetSig kind
        ((stack.noHandler _).mp unhandled) response'
      have destination := finish targetStep
      exact ⟨_, _, .cons (.io arguments (.exit _)) .nil, ConfigSteps.single targetStep, .one targetStep,
        ⟨.exit stack store, avoid.2, destination.1⟩, rfl, destination.2⟩
  | E_OpPrim view sig kind split _ _ => exact (reads_not_handled reads view sig kind split).elim
  | E_Use view => simp [State.ReadsReply, view] at reads
  | @E_Release q w v k μ _ out R' view response =>
    obtain ⟨r, l', ν, rfl, closure, stack, store⟩ := StateRel.reads_run rel reads
    obtain ⟨w', second, returned⟩ := closure.ret_view view
    obtain ⟨w0, l, rfl, released, rest⟩ := ContRel.release_left stack
    obtain ⟨Ψ, o, held⟩ := run_release_value typed
    have same := stateful_release_inputs_equal held released
    subst same
    have targetStep := ConfigStep.E_Release (P := Q) (B := responseTable config rows) (σ := σ)
      (k := l) (μ := ν) second response
    have destination := finish targetStep
    have restAvoid := (ContAvoid.cons.mp avoid.2.1).2
    have valueAvoid := avoid.1.view
    rw [view] at valueAvoid
    refine ⟨_, _, EventsRel.refl source rows _, ConfigSteps.single targetStep, .one targetStep, ⟨?_, ?_, destination.1⟩, rfl, destination.2⟩
    · rcases out with (_ | _) | _ | _
      · exact .run (.pure (.ret returned)) rest store
      · exact .error rest store
      · exact .run (.pure (.ret returned)) rest store
      · exact .error rest store
    · rcases out with (_ | _) | _ | _
      · exact ret_avoid valueAvoid restAvoid avoid.2.2
      · exact ⟨restAvoid, avoid.2.2⟩
      · exact ret_avoid valueAvoid restAvoid avoid.2.2
      · exact ⟨restAvoid, avoid.2.2⟩
  | @E_EscRel q w v k μ _ out R' view response =>
    obtain ⟨r, l', ν, rfl, closure, stack, store⟩ := StateRel.reads_run rel reads
    obtain ⟨w', second, returned⟩ := closure.escape_view view
    obtain ⟨w0, l, rfl, released, rest⟩ := ContRel.release_left stack
    obtain ⟨Ψ, o, held⟩ := run_release_value typed
    have same := stateful_release_inputs_equal held released
    subst same
    have targetStep := ConfigStep.E_EscRel (P := Q) (B := responseTable config rows) (σ := σ)
      (k := l) (μ := ν) second response
    have destination := finish targetStep
    have restAvoid := (ContAvoid.cons.mp avoid.2.1).2
    have valueAvoid := avoid.1.view
    rw [view] at valueAvoid
    refine ⟨_, _, EventsRel.refl source rows _, ConfigSteps.single targetStep, .one targetStep, ⟨?_, ?_, destination.1⟩, rfl, destination.2⟩
    · rcases out with (_ | _) | _ | _
      · exact .run (.pure (.escape returned)) rest store
      · exact .error rest store
      · exact .run (.pure (.escape returned)) rest store
      · exact .error rest store
    · rcases out with (_ | _) | _ | _
      · exact ret_avoid valueAvoid restAvoid avoid.2.2
      · exact ⟨restAvoid, avoid.2.2⟩
      · exact ret_avoid valueAvoid restAvoid avoid.2.2
      · exact ⟨restAvoid, avoid.2.2⟩
  | @E_ErrRel errors v k μ _ out R' response =>
    obtain ⟨l', ν, rfl, stack, store⟩ := StateRel.reads_error rel reads
    obtain ⟨w0, l, rfl, released, rest⟩ := ContRel.release_left stack
    obtain ⟨Ψ, o, held⟩ := stopped_release_value (.inl ⟨_, rfl⟩) typed
    have same := stateful_release_inputs_equal held released
    subst same
    have targetStep := ConfigStep.E_ErrRel (P := Q) (B := responseTable config rows) (σ := σ)
      (rs := errors) (k := l) (μ := ν) response
    have destination := finish targetStep
    have restAvoid := (ContAvoid.cons.mp avoid.1).2
    refine ⟨_, _, EventsRel.refl source rows _, ConfigSteps.single targetStep, .one targetStep, ⟨?_, ?_, destination.1⟩, rfl, destination.2⟩
    · rcases out with (_ | _) | _ | _ <;> exact .error rest store
    · rcases out with (_ | _) | _ | _ <;> exact ⟨restAvoid, avoid.2⟩
  | @E_ExitRel code errors v k μ _ out R' response =>
    obtain ⟨l', ν, rfl, stack, store⟩ := StateRel.reads_exit rel reads
    obtain ⟨w0, l, rfl, released, rest⟩ := ContRel.release_left stack
    obtain ⟨Ψ, o, held⟩ := stopped_release_value (.inr ⟨_, _, rfl⟩) typed
    have same := stateful_release_inputs_equal held released
    subst same
    have targetStep := ConfigStep.E_ExitRel (P := Q) (B := responseTable config rows) (σ := σ)
      (n := code) (rs := errors) (k := l) (μ := ν) response
    have destination := finish targetStep
    have restAvoid := (ContAvoid.cons.mp avoid.1).2
    refine ⟨_, _, EventsRel.refl source rows _, ConfigSteps.single targetStep, .one targetStep, ⟨?_, ?_, destination.1⟩, rfl, destination.2⟩
    · rcases out with (_ | _) | _ | _ <;> exact .exit rest store
    · rcases out with (_ | _) | _ | _ <;> exact ⟨restAvoid, avoid.2⟩
  | E_Resume view _ => simp [State.ReadsReply, view] at reads
  | E_ResumeErr view _ => simp [State.ReadsReply, view] at reads
  | E_Drop view _ => simp [State.ReadsReply, view, Cont.NoReleaseHead] at reads
  | E_DropRel view _ => simp [State.ReadsReply, view, Cont.NoReleaseHead] at reads
  | E_EscDrop view _ => simp [State.ReadsReply, view, Cont.NoReleaseHead] at reads
  | E_EscDropRel view _ => simp [State.ReadsReply, view, Cont.NoReleaseHead] at reads
  | E_ErrDrop _ => simp [State.ReadsReply, Cont.NoReleaseHead] at reads
  | E_ErrDropRel _ => simp [State.ReadsReply, Cont.NoReleaseHead] at reads
  | E_ExitDrop _ => simp [State.ReadsReply, Cont.NoReleaseHead] at reads
  | E_ExitDropRel _ => simp [State.ReadsReply, Cont.NoReleaseHead] at reads

/-- 対応先の状態の応答を読む段は、元の状態の管理用の段の後の、応答を読む一段に対応する。 -/
theorem CoreSetting.relatedReplyBackward (setting : CoreSetting source rows config P Q σ)
    {reply : Builtins.StatefulResponses}
    (stateful : (responseTable config rows).StatefulCoreAssumptions Q reply) (names : ReplyNamesPreserved reply)
    (resolution : ReplyRespectsResolution (IOName (responseTable config rows)) reply)
    (resources : ResourceCallsAgree source rows Q (responseTable config rows) reply)
    (sourcePure : config.builtins.PureResourceFree) :
    ConfigTrace.RelatedReplyProgress (fun es fs => EventsRel source rows fs es)
      Q (responseTable config rows) P config.builtins σ reply reply
      (fun t s => InvariantRel source rows Q (responseTable config rows) σ effect s t)
      (ResourceWF Q (responseTable config rows)) := by
  intro t s R label d' related inv reads step
  obtain ⟨rel, avoid, typed⟩ := related
  have destination := ConfigTyE.step_preserved setting.wellFormed setting.wellTyped setting.effects stateful
    setting.pathEnvironment (show ConfigTyE Q (responseTable config rows) σ effect (t, R) from ⟨typed, inv⟩) step
  have assembleWith : ∀ {ready c' sourceLabel}, AdministrativePath source s ready →
      ConfigStep P config.builtins σ reply (ready, R) sourceLabel c' →
      EventsRel source rows sourceLabel.toList label.toList →
      StateRel source rows c'.state d'.state → NoGeneratedKeys rows c'.state → c'.resources = d'.resources →
      ∃ events c'', EventsRel source rows events label.toList ∧
        ConfigSteps P config.builtins σ reply (s, R) events c'' ∧
        ConfigDescends P config.builtins σ reply c'' (s, R) ∧
        ConfigTrace.Lift (fun t s => InvariantRel source rows Q (responseTable config rows) σ effect s t)
          (ResourceWF Q (responseTable config rows)) d' c'' := by
    intro ready c' sourceLabel path sourceStep trace rel' avoid' sameR
    have beginning := ConfigSteps.of_steps (reply := reply) (R := R) sourcePure
      (fun _ member => by cases member) (path.realize (B := config.builtins) (σ := σ) setting.program.getters)
    exact ⟨_, c', trace, ConfigSteps.append beginning (ConfigSteps.single sourceStep),
      descends_before beginning sourceStep, ⟨rel', avoid', destination.1⟩, sameR.symm, destination.2⟩
  have assemble : ∀ {ready c'}, AdministrativePath source s ready →
      ConfigStep P config.builtins σ reply (ready, R) label c' →
      StateRel source rows c'.state d'.state → NoGeneratedKeys rows c'.state → c'.resources = d'.resources →
      ∃ events c'', EventsRel source rows events label.toList ∧
        ConfigSteps P config.builtins σ reply (s, R) events c'' ∧
        ConfigDescends P config.builtins σ reply c'' (s, R) ∧
        ConfigTrace.Lift (fun t s => InvariantRel source rows Q (responseTable config rows) σ effect s t)
          (ResourceWF Q (responseTable config rows)) d' c'' :=
    fun path sourceStep rel' avoid' sameR =>
      assembleWith path sourceStep (EventsRel.refl source rows _) rel' avoid' sameR
  cases step with
  | E_Ordinary independent _ => exact (reads_not_independent reads independent).elim
  | E_InternalPrim view sig internal _ => exact (reads_not_internal reads view sig internal).elim
  | E_Prim view sig kind _ _ => exact absurd reads (reads_pure_app view sig kind)
  | E_Err view sig kind _ _ => exact absurd reads (reads_pure_app view sig kind)
  | E_ResourceClose view sig kind key response =>
    obtain ⟨ready, path, q, k, μ, rfl, closure, stack, store⟩ := StateRel.reads_run_back rel reads
    have readyAvoid := path.noMint avoid
    obtain ⟨xs, sourceView, arguments⟩ := closure.prim_view_back view sig (by simp [kind])
    obtain ⟨absent, argsAvoid⟩ := primitive_inputs_avoid readyAvoid sourceView
    have sourceSig := (overlay_signature_eq absent).symm.trans sig
    obtain ⟨Ψ, a, e, args⟩ :=
      StateTyE.builtin_args setting.wellFormed setting.wellTyped setting.core typed view sig
    obtain ⟨same, outAvoid⟩ := resources sig (.inl kind) args inv arguments argsAvoid (.inr response)
    subst same
    have sourceStep := ConfigStep.E_ResourceClose (P := P) (σ := σ) (k := k) (μ := μ) sourceView sourceSig kind key response
    exact assemble path sourceStep (.run (.pure (.ret (.refl _))) stack store)
      (ret_avoid outAvoid readyAvoid.2.1 readyAvoid.2.2) rfl
  | E_ResourceCloseErr view sig kind key response =>
    obtain ⟨ready, path, q, k, μ, rfl, closure, stack, store⟩ := StateRel.reads_run_back rel reads
    have readyAvoid := path.noMint avoid
    obtain ⟨xs, sourceView, arguments⟩ := closure.prim_view_back view sig (by simp [kind])
    obtain ⟨absent, argsAvoid⟩ := primitive_inputs_avoid readyAvoid sourceView
    have sourceSig := (overlay_signature_eq absent).symm.trans sig
    obtain ⟨Ψ, a, e, args⟩ :=
      StateTyE.builtin_args setting.wellFormed setting.wellTyped setting.core typed view sig
    obtain ⟨same, _⟩ := resources sig (.inl kind) args inv arguments argsAvoid (.inr response)
    subst same
    have sourceStep := ConfigStep.E_ResourceCloseErr (P := P) (σ := σ) (k := k) (μ := μ) sourceView sourceSig kind key response
    exact assemble path sourceStep (.error stack store) readyAvoid.2 rfl
  | E_ResourceRequest view sig kind key response =>
    obtain ⟨ready, path, q, k, μ, rfl, closure, stack, store⟩ := StateRel.reads_run_back rel reads
    have readyAvoid := path.noMint avoid
    obtain ⟨xs, sourceView, arguments⟩ := closure.prim_view_back view sig (by simp [kind])
    obtain ⟨absent, argsAvoid⟩ := primitive_inputs_avoid readyAvoid sourceView
    have sourceSig := (overlay_signature_eq absent).symm.trans sig
    obtain ⟨Ψ, a, e, args⟩ :=
      StateTyE.builtin_args setting.wellFormed setting.wellTyped setting.core typed view sig
    obtain ⟨same, outAvoid⟩ := resources sig (.inr kind) args inv arguments argsAvoid (.inr response)
    subst same
    have sourceStep := ConfigStep.E_ResourceRequest (P := P) (σ := σ) (k := k) (μ := μ) sourceView sourceSig kind key response
    exact assemble path sourceStep (.run (.pure (.ret (.refl _))) stack store)
      (ret_avoid outAvoid readyAvoid.2.1 readyAvoid.2.2) rfl
  | E_ResourceRequestErr view sig kind key response =>
    obtain ⟨ready, path, q, k, μ, rfl, closure, stack, store⟩ := StateRel.reads_run_back rel reads
    have readyAvoid := path.noMint avoid
    obtain ⟨xs, sourceView, arguments⟩ := closure.prim_view_back view sig (by simp [kind])
    obtain ⟨absent, argsAvoid⟩ := primitive_inputs_avoid readyAvoid sourceView
    have sourceSig := (overlay_signature_eq absent).symm.trans sig
    obtain ⟨Ψ, a, e, args⟩ :=
      StateTyE.builtin_args setting.wellFormed setting.wellTyped setting.core typed view sig
    obtain ⟨same, _⟩ := resources sig (.inr kind) args inv arguments argsAvoid (.inr response)
    subst same
    have sourceStep := ConfigStep.E_ResourceRequestErr (P := P) (σ := σ) (k := k) (μ := μ) sourceView sourceSig kind key response
    exact assemble path sourceStep (.error stack store) readyAvoid.2 rfl
  | E_IO view sig kind unhandled response =>
    obtain ⟨ready, path, q, k, μ, rfl, closure, stack, store⟩ := StateRel.reads_run_back rel reads
    have readyAvoid := path.noMint avoid
    obtain ⟨xs, sourceView, arguments⟩ := closure.prim_view_back view sig (by simp [kind])
    obtain ⟨absent, argsAvoid⟩ := primitive_inputs_avoid readyAvoid sourceView
    have sourceSig := (overlay_signature_eq absent).symm.trans sig
    obtain ⟨out', outcome, response'⟩ := (resolution ⟨_, sig, .inl kind⟩ arguments).2 response
    cases outcome with
    | value values =>
      have sourceStep := ConfigStep.E_IO (P := P) (σ := σ) (μ := μ) sourceView sourceSig kind
        ((stack.noHandler _).mpr unhandled) response'
      exact assembleWith path sourceStep (.cons (.io arguments (.value values)) .nil) (.run (.pure (.ret values)) stack store) (ret_avoid (names.avoid argsAvoid response') readyAvoid.2.1 readyAvoid.2.2) rfl
  | E_IOErr view sig kind unhandled response =>
    obtain ⟨ready, path, q, k, μ, rfl, closure, stack, store⟩ := StateRel.reads_run_back rel reads
    have readyAvoid := path.noMint avoid
    obtain ⟨xs, sourceView, arguments⟩ := closure.prim_view_back view sig (by rcases kind with h | h <;> simp [h])
    obtain ⟨absent, argsAvoid⟩ := primitive_inputs_avoid readyAvoid sourceView
    have sourceSig := (overlay_signature_eq absent).symm.trans sig
    obtain ⟨out', outcome, response'⟩ := (resolution ⟨_, sig, kind⟩ arguments).2 response
    cases outcome with
    | error _ =>
      have sourceStep := ConfigStep.E_IOErr (P := P) (σ := σ) (μ := μ) sourceView sourceSig kind
        ((stack.noHandler _).mpr unhandled) response'
      exact assembleWith path sourceStep (.cons (.io arguments (.error _)) .nil) (.error stack store) readyAvoid.2 rfl
  | E_Exit view sig kind unhandled response =>
    obtain ⟨ready, path, q, k, μ, rfl, closure, stack, store⟩ := StateRel.reads_run_back rel reads
    have readyAvoid := path.noMint avoid
    obtain ⟨xs, sourceView, arguments⟩ := closure.prim_view_back view sig (by simp [kind])
    obtain ⟨absent, argsAvoid⟩ := primitive_inputs_avoid readyAvoid sourceView
    have sourceSig := (overlay_signature_eq absent).symm.trans sig
    obtain ⟨out', outcome, response'⟩ := (resolution ⟨_, sig, .inr kind⟩ arguments).2 response
    cases outcome with
    | exit _ =>
      have sourceStep := ConfigStep.E_Exit (P := P) (σ := σ) (μ := μ) sourceView sourceSig kind
        ((stack.noHandler _).mpr unhandled) response'
      exact assembleWith path sourceStep (.cons (.io arguments (.exit _)) .nil) (.exit stack store) readyAvoid.2 rfl
  | E_OpPrim view sig kind split _ _ => exact (reads_not_handled reads view sig kind split).elim
  | E_Use view => simp [State.ReadsReply, view] at reads
  | @E_Release r w v l ν _ out R' view response =>
    obtain ⟨ready, path, q, k, μ, rfl, closure, stack, store⟩ := StateRel.reads_run_back rel reads
    have readyAvoid := path.noMint avoid
    obtain ⟨w', sourceView, returned⟩ := closure.ret_view_back view
    obtain ⟨v0, k', rfl, released, rest⟩ := ContRel.release_right stack
    obtain ⟨Ψ, o, held⟩ := run_release_value typed
    have same := stateful_release_inputs_equal held released
    subst same
    have sourceStep := ConfigStep.E_Release (P := P) (B := config.builtins) (σ := σ) (k := k') (μ := μ)
      sourceView response
    have restAvoid := (ContAvoid.cons.mp readyAvoid.2.1).2
    have valueAvoid := readyAvoid.1.view
    rw [sourceView] at valueAvoid
    refine assemble path sourceStep ?_ ?_ rfl
    · rcases out with (_ | _) | _ | _
      · exact .run (.pure (.ret returned)) rest store
      · exact .error rest store
      · exact .run (.pure (.ret returned)) rest store
      · exact .error rest store
    · rcases out with (_ | _) | _ | _
      · exact ret_avoid valueAvoid restAvoid readyAvoid.2.2
      · exact ⟨restAvoid, readyAvoid.2.2⟩
      · exact ret_avoid valueAvoid restAvoid readyAvoid.2.2
      · exact ⟨restAvoid, readyAvoid.2.2⟩
  | @E_EscRel r w v l ν _ out R' view response =>
    obtain ⟨ready, path, q, k, μ, rfl, closure, stack, store⟩ := StateRel.reads_run_back rel reads
    have readyAvoid := path.noMint avoid
    obtain ⟨w', sourceView, returned⟩ := closure.escape_view_back view
    obtain ⟨v0, k', rfl, released, rest⟩ := ContRel.release_right stack
    obtain ⟨Ψ, o, held⟩ := run_release_value typed
    have same := stateful_release_inputs_equal held released
    subst same
    have sourceStep := ConfigStep.E_EscRel (P := P) (B := config.builtins) (σ := σ) (k := k') (μ := μ)
      sourceView response
    have restAvoid := (ContAvoid.cons.mp readyAvoid.2.1).2
    have valueAvoid := readyAvoid.1.view
    rw [sourceView] at valueAvoid
    refine assemble path sourceStep ?_ ?_ rfl
    · rcases out with (_ | _) | _ | _
      · exact .run (.pure (.escape returned)) rest store
      · exact .error rest store
      · exact .run (.pure (.escape returned)) rest store
      · exact .error rest store
    · rcases out with (_ | _) | _ | _
      · exact ret_avoid valueAvoid restAvoid readyAvoid.2.2
      · exact ⟨restAvoid, readyAvoid.2.2⟩
      · exact ret_avoid valueAvoid restAvoid readyAvoid.2.2
      · exact ⟨restAvoid, readyAvoid.2.2⟩
  | @E_ErrRel errors v l ν _ out R' response =>
    obtain ⟨ready, path, k, μ, rfl, stack, store⟩ := StateRel.reads_error_back rel reads
    have readyAvoid := path.noMint avoid
    obtain ⟨v0, k', rfl, released, rest⟩ := ContRel.release_right stack
    obtain ⟨Ψ, o, held⟩ := stopped_release_value (.inl ⟨_, rfl⟩) typed
    have same := stateful_release_inputs_equal held released
    subst same
    have sourceStep := ConfigStep.E_ErrRel (P := P) (B := config.builtins) (σ := σ)
      (rs := errors) (k := k') (μ := μ) response
    have restAvoid := (ContAvoid.cons.mp readyAvoid.1).2
    refine assemble path sourceStep ?_ ?_ rfl
    · rcases out with (_ | _) | _ | _ <;> exact .error rest store
    · rcases out with (_ | _) | _ | _ <;> exact ⟨restAvoid, readyAvoid.2⟩
  | @E_ExitRel code errors v l ν _ out R' response =>
    obtain ⟨ready, path, k, μ, rfl, stack, store⟩ := StateRel.reads_exit_back rel reads
    have readyAvoid := path.noMint avoid
    obtain ⟨v0, k', rfl, released, rest⟩ := ContRel.release_right stack
    obtain ⟨Ψ, o, held⟩ := stopped_release_value (.inr ⟨_, _, rfl⟩) typed
    have same := stateful_release_inputs_equal held released
    subst same
    have sourceStep := ConfigStep.E_ExitRel (P := P) (B := config.builtins) (σ := σ)
      (n := code) (rs := errors) (k := k') (μ := μ) response
    have restAvoid := (ContAvoid.cons.mp readyAvoid.1).2
    refine assemble path sourceStep ?_ ?_ rfl
    · rcases out with (_ | _) | _ | _ <;> exact .exit rest store
    · rcases out with (_ | _) | _ | _ <;> exact ⟨restAvoid, readyAvoid.2⟩
  | E_Resume view _ => simp [State.ReadsReply, view] at reads
  | E_ResumeErr view _ => simp [State.ReadsReply, view] at reads
  | E_Drop view _ => simp [State.ReadsReply, view, Cont.NoReleaseHead] at reads
  | E_DropRel view _ => simp [State.ReadsReply, view, Cont.NoReleaseHead] at reads
  | E_EscDrop view _ => simp [State.ReadsReply, view, Cont.NoReleaseHead] at reads
  | E_EscDropRel view _ => simp [State.ReadsReply, view, Cont.NoReleaseHead] at reads
  | E_ErrDrop _ => simp [State.ReadsReply, Cont.NoReleaseHead] at reads
  | E_ErrDropRel _ => simp [State.ReadsReply, Cont.NoReleaseHead] at reads
  | E_ExitDrop _ => simp [State.ReadsReply, Cont.NoReleaseHead] at reads
  | E_ExitDropRel _ => simp [State.ReadsReply, Cont.NoReleaseHead] at reads

/-! ## 篩の模倣の構成版の結果 -/

/-- 篩の設定の構成版の有限観測。全事象列、正常値・失敗・終了の同じ観測、終端の資源表が一致する。 -/
theorem Setting.config_observations [StandardModel.RowLookup config.builtins]
    [StandardModel.RowEnv Q (responseTable config rows)]
    (setting : Setting source rows config P Q σ) {reply : Builtins.StatefulResponses}
    (stateful : (responseTable config rows).StatefulCoreAssumptions Q reply) (names : ReplyNamesPreserved reply)
    (sourcePure : config.builtins.PureResourceFree) {first second}
    (related : InvariantRel source rows Q (responseTable config rows) σ effect first second)
    (R : ResourceState) (wf : ResourceWF Q (responseTable config rows) R)
    (events : List Event) (observation : TerminalObservation source rows) (final : ResourceState) :
    (∃ last, ConfigSteps P config.builtins σ reply (first, R) events last ∧
        terminal source rows last.state = some observation ∧ last.resources = final) ↔
      (∃ last, ConfigSteps Q (responseTable config rows) σ reply (second, R) events last ∧
        terminal source rows last.state = some observation ∧ last.resources = final) :=
  InvariantRel.config_observations setting.forward setting.backward
    (ConfigTrace.ReplyProgress.replyForward (setting.replyForward stateful names))
    (ConfigTrace.ReplyProgress.replyForward (setting.replyBackward stateful names sourcePure)) sourcePure stateful.pureResourceFree
    setting.program.getters related R wf events observation final

/-- 篩の設定の構成版の効果。同じ有限観測と終端の資源表に必要な事象の被覆も、両表の被覆が同じなら一致する。 -/
theorem Setting.config_effects [StandardModel.RowLookup config.builtins]
    [StandardModel.RowEnv Q (responseTable config rows)]
    (setting : Setting source rows config P Q σ) {reply : Builtins.StatefulResponses}
    (stateful : (responseTable config rows).StatefulCoreAssumptions Q reply) (names : ReplyNamesPreserved reply)
    (sourcePure : config.builtins.PureResourceFree) {first second}
    (related : InvariantRel source rows Q (responseTable config rows) σ effect first second)
    (R : ResourceState) (wf : ResourceWF Q (responseTable config rows) R) (Γ : Ctx) (Φ : List Pred) (ε : Eff)
    (coverage : ∀ event, Event.Covered config.builtins Γ Φ ε event ↔
      Event.Covered (responseTable config rows) Γ Φ ε event)
    (events : List Event) (observation : TerminalObservation source rows) (final : ResourceState) :
    (∃ last, ConfigSteps P config.builtins σ reply (first, R) events last ∧
        terminal source rows last.state = some observation ∧ last.resources = final ∧
        ∀ event ∈ events, Event.Covered config.builtins Γ Φ ε event) ↔
      (∃ last, ConfigSteps Q (responseTable config rows) σ reply (second, R) events last ∧
        terminal source rows last.state = some observation ∧ last.resources = final ∧
        ∀ event ∈ events, Event.Covered (responseTable config rows) Γ Φ ε event) :=
  InvariantRel.config_effects setting.forward setting.backward
    (ConfigTrace.ReplyProgress.replyForward (setting.replyForward stateful names))
    (ConfigTrace.ReplyProgress.replyForward (setting.replyBackward stateful names sourcePure)) sourcePure stateful.pureResourceFree
    setting.program.getters related R wf Γ Φ ε coverage events observation final

/-- 篩の設定の構成版の停止・非停止・無限列。同じ始点の資源表から、非停止の選択、各段のラベルを持つ
無限の実行、同じ有限の事象列の後の非停止の選択が一致する。 -/
theorem Setting.config_divergence [StandardModel.RowLookup config.builtins]
    [StandardModel.RowEnv Q (responseTable config rows)]
    (setting : Setting source rows config P Q σ) {reply : Builtins.StatefulResponses}
    (stateful : (responseTable config rows).StatefulCoreAssumptions Q reply) (names : ReplyNamesPreserved reply)
    (sourcePure : config.builtins.PureResourceFree) {first second}
    (related : InvariantRel source rows Q (responseTable config rows) σ effect first second)
    (R : ResourceState) (wf : ResourceWF Q (responseTable config rows) R) :
    (ConfigDiverges P config.builtins σ reply (first, R) ↔
        ConfigDiverges Q (responseTable config rows) σ reply (second, R)) ∧
      ((∃ labels, InfiniteConfigExecution P config.builtins σ reply (first, R) labels) ↔
        (∃ labels, InfiniteConfigExecution Q (responseTable config rows) σ reply (second, R) labels)) ∧
      (∀ events, (∃ last, ConfigSteps P config.builtins σ reply (first, R) events last ∧
          ConfigDiverges P config.builtins σ reply last) ↔
        (∃ last, ConfigSteps Q (responseTable config rows) σ reply (second, R) events last ∧
          ConfigDiverges Q (responseTable config rows) σ reply last)) :=
  InvariantRel.config_divergence setting.strictForward setting.strictBackward
    (setting.replyForward stateful names) (setting.replyBackward stateful names sourcePure)
    sourcePure stateful.pureResourceFree related R wf


/-- 解決を有効にしない表の設定の構成版の有限観測。対応する事象列を持つ有限実行を両方向に得て、終端の観測と
資源表は等しい。IO の応答の対応（資源表を含む）、名前の不在、明示 close と要求取得の対応を前提に取る。 -/
theorem CoreSetting.config_related_observations [StandardModel.RowLookup config.builtins]
    [StandardModel.RowEnv Q (responseTable config rows)]
    (setting : CoreSetting source rows config P Q σ) {reply : Builtins.StatefulResponses}
    (stateful : (responseTable config rows).StatefulCoreAssumptions Q reply) (names : ReplyNamesPreserved reply)
    (resolution : ReplyRespectsResolution (IOName (responseTable config rows)) reply)
    (resources : ResourceCallsAgree source rows Q (responseTable config rows) reply)
    (sourcePure : config.builtins.PureResourceFree) {first second}
    (related : InvariantRel source rows Q (responseTable config rows) σ effect first second)
    (R : ResourceState) (wf : ResourceWF Q (responseTable config rows) R)
    (observation : TerminalObservation source rows) (final : ResourceState) :
    (∀ events, (∃ last, ConfigSteps P config.builtins σ reply (first, R) events last ∧
        terminal source rows last.state = some observation ∧ last.resources = final) →
      ∃ events' last, EventsRel source rows events events' ∧
        ConfigSteps Q (responseTable config rows) σ reply (second, R) events' last ∧
        terminal source rows last.state = some observation ∧ last.resources = final) ∧
    (∀ events, (∃ last, ConfigSteps Q (responseTable config rows) σ reply (second, R) events last ∧
        terminal source rows last.state = some observation ∧ last.resources = final) →
      ∃ events' last, EventsRel source rows events' events ∧
        ConfigSteps P config.builtins σ reply (first, R) events' last ∧
        terminal source rows last.state = some observation ∧ last.resources = final) := by
  let terminates (s : State) (o : TerminalObservation source rows) := terminal source rows s = some o
  have environment := setting.program.getters
  have backReplies : ConfigTrace.RelatedReplyForward (fun es fs => EventsRel source rows fs es)
      Q (responseTable config rows) P config.builtins σ reply reply
      (fun t s => InvariantRel source rows Q (responseTable config rows) σ effect s t)
      (ResourceWF Q (responseTable config rows)) :=
    @ConfigTrace.RelatedReplyProgress.replyForward _ _ _ _ _ _ _ _ _ _
      (setting.relatedReplyBackward stateful names resolution resources sourcePure)
  constructor
  · intro events observed
    exact ConfigTrace.related_observation_ordinary (left := terminates) (right := terminates)
      (EventsRel.refl source rows) EventsRel.append setting.ordinaryStrictForward
      (@ConfigTrace.RelatedReplyProgress.replyForward _ _ _ _ _ _ _ _ _ _
        (setting.relatedReplyProgress stateful names resolution resources))
      (fun rel obs => rel.1.terminal_forward environment obs) stateful.pureResourceFree related wf observed
  · intro events observed
    exact ConfigTrace.related_observation_ordinary (left := terminates) (right := terminates)
      (eventLists := fun es fs => EventsRel source rows fs es)
      (EventsRel.refl source rows) (fun first rest => first.append rest)
      setting.ordinaryStrictBackward backReplies
      (fun rel obs => rel.1.terminal_backward environment obs) sourcePure related wf observed

/-- 解決を有効にしない表の設定の構成版の停止と非停止。非停止の選択と、対応する有限の事象列の後の非停止の選択が
両方向で保たれる。 -/
theorem CoreSetting.config_related_divergence [StandardModel.RowLookup config.builtins]
    [StandardModel.RowEnv Q (responseTable config rows)]
    (setting : CoreSetting source rows config P Q σ) {reply : Builtins.StatefulResponses}
    (stateful : (responseTable config rows).StatefulCoreAssumptions Q reply) (names : ReplyNamesPreserved reply)
    (resolution : ReplyRespectsResolution (IOName (responseTable config rows)) reply)
    (resources : ResourceCallsAgree source rows Q (responseTable config rows) reply)
    (sourcePure : config.builtins.PureResourceFree) {first second}
    (related : InvariantRel source rows Q (responseTable config rows) σ effect first second)
    (R : ResourceState) (wf : ResourceWF Q (responseTable config rows) R) :
    (ConfigDiverges P config.builtins σ reply (first, R) ↔
        ConfigDiverges Q (responseTable config rows) σ reply (second, R)) ∧
      (∀ events, (∃ z, ConfigSteps P config.builtins σ reply (first, R) events z ∧
          ConfigDiverges P config.builtins σ reply z) →
        ∃ events' z, EventsRel source rows events events' ∧
          ConfigSteps Q (responseTable config rows) σ reply (second, R) events' z ∧
          ConfigDiverges Q (responseTable config rows) σ reply z) ∧
      (∀ events, (∃ z, ConfigSteps Q (responseTable config rows) σ reply (second, R) events z ∧
          ConfigDiverges Q (responseTable config rows) σ reply z) →
        ∃ events' z, EventsRel source rows events' events ∧
          ConfigSteps P config.builtins σ reply (first, R) events' z ∧
          ConfigDiverges P config.builtins σ reply z) := by
  have start : ConfigTrace.Lift (InvariantRel source rows Q (responseTable config rows) σ effect)
      (ResourceWF Q (responseTable config rows)) (first, R) (second, R) := ⟨related, rfl, wf⟩
  exact ⟨ConfigTrace.related_divergence_ordinary setting.ordinaryStrictForward setting.ordinaryStrictBackward
      (setting.relatedReplyProgress stateful names resolution resources)
      (setting.relatedReplyBackward stateful names resolution resources sourcePure)
      sourcePure stateful.pureResourceFree start,
    ConfigTrace.related_diverging_prefixes_ordinary (EventsRel.refl source rows) EventsRel.append
      setting.ordinaryStrictForward setting.ordinaryStrictBackward
      (setting.relatedReplyProgress stateful names resolution resources)
      (setting.relatedReplyBackward stateful names resolution resources sourcePure)
      sourcePure stateful.pureResourceFree start⟩

end
end Benitoite.Release.Refinement.Surface.PredicateSimulation
