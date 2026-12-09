import Benitoite.Release.Refinement.Surface.PredicateSimulationObservationBridge
import Benitoite.Release.Refinement.Surface.PredicateSimulationEvents
import Benitoite.Release.Refinement.SafeCheckConfig

/-! # 資源表を伴う構成への篩の模倣の持ち上げ

状態の対応 `Rel` を、資源表の等しさと資源表の不変条件 `Inv` を加えた構成の対応 `ConfigTrace.Lift Rel Inv` に
持ち上げる。`Inv` には、対応先の型付けを応答の契約で保つための資源表の整形式などを置く。
状態付きの応答を読まない位置の段は、旧規則の一段に射影し、既存の一段の模倣 `Trace.Forward` を
資源表を保つ構成の有限列へ移す。応答を読む位置の段（IO、明示 close、要求取得、自動解放）は、
両側で読む応答の対応を `ConfigTrace.ReplyForward` として明示の前提に取る
（設計書 01-12「Release frames and runtime-error continuations: `with`」）。 -/
namespace Benitoite.Release.Refinement.Surface.PredicateSimulation.ConfigTrace
noncomputable section

/-- 状態の対応に、資源表の等しさと資源表の不変条件を加えた構成の対応。 -/
def Lift (Rel : State → State → Prop) (Inv : ResourceState → Prop) (c d : Config) : Prop :=
  Rel c.state d.state ∧ c.resources = d.resources ∧ Inv c.resources

/-- 状態の対応と同じ資源表に、両側の構成の型付けと資源表の整形式を加える。 -/
def TypedLift (Rel : State → State → Prop) (P : Refinement.Program) (B : Builtins)
    (Q : Refinement.Program) (D : Builtins) (σ : PathEnv) (e f : Eff) (c d : Config) : Prop :=
  Rel c.state d.state ∧ c.resources = d.resources ∧ ConfigTyE P B σ e c ∧ ConfigTyE Q D σ f d

/-- 一段とその対応先の有限実行に、それぞれの保存を適用する。 -/
theorem TypedLift.step_preserved {Rel P B Q D σ e f reply reply' c d c' d' label events}
    (leftFormed : P.WellFormed) (leftTyped : P.WellTyped B) (leftEffects : P.EffectsOk B)
    (leftCore : B.StatefulCoreAssumptions P reply)
    (rightFormed : Q.WellFormed) (rightTyped : Q.WellTyped D) (rightEffects : Q.EffectsOk D)
    (rightCore : D.StatefulCoreAssumptions Q reply') (paths : σ.Valid)
    (initial : TypedLift Rel P B Q D σ e f c d)
    (original : ConfigStep P B σ reply c label c') (resolved : ConfigSteps Q D σ reply' d events d')
    (related : Rel c'.state d'.state) (sameResources : c'.resources = d'.resources) :
    TypedLift Rel P B Q D σ e f c' d' :=
  ⟨related, sameResources,
    ConfigTyE.step_preserved leftFormed leftTyped leftEffects leftCore paths initial.2.2.1 original,
    ConfigTyE.steps_preserved rightFormed rightTyped rightEffects rightCore paths initial.2.2.2 resolved⟩

/-- 構成の一段に、同じ事象列の対応先の有限列を与える模倣。 -/
def FiniteForward (P : Refinement.Program) (B : Builtins) (Q : Refinement.Program) (D : Builtins)
    (σ : PathEnv) (reply reply' : Builtins.StatefulResponses) (Rel : Config → Config → Prop) : Prop :=
  ∀ {c d label c'}, Rel c d → ConfigStep P B σ reply c label c' →
    ∃ d', ConfigSteps Q D σ reply' d label.toList d' ∧ Rel c' d'

/-- 状態付きの応答を読む位置からの元の構成の段に、対応先の構成の有限列を与える条件。 -/
def ReplyForward (P : Refinement.Program) (B : Builtins) (Q : Refinement.Program) (D : Builtins)
    (σ : PathEnv) (reply reply' : Builtins.StatefulResponses) (Rel : State → State → Prop)
    (Inv : ResourceState → Prop) : Prop :=
  ∀ {s t R label c'}, Rel s t → Inv R → s.ReadsReply B → ConfigStep P B σ reply (s, R) label c' →
    ∃ d', ConfigSteps Q D σ reply' (t, R) label.toList d' ∧ Lift Rel Inv c' d'

/-- 資源表を読まないラベルの事象は、事象列の各要素でも資源表を読まない。 -/
theorem ordinary_toList {label : Option Event} (ordinary : Event.Ordinary label) :
    ∀ ev ∈ label.toList, Event.Ordinary (some ev) := by
  intro ev mem
  cases label with
  | none => cases mem
  | some e =>
    simp only [Option.toList, List.mem_singleton] at mem
    subst mem
    exact ordinary

/-- 旧規則の一段の模倣と、応答を読む段の条件から、構成の模倣を得る。
応答を読まない段は、旧規則の同じラベルの一段に射影し、対応先の有限列を同じ資源表で持ち上げる。 -/
theorem finiteForward_of_state {P B Q D σ reply reply' Rel Inv rank}
    (forward : Trace.Forward P B Q D σ Rel rank) (replies : ReplyForward P B Q D σ reply reply' Rel Inv)
    (pure : D.PureResourceFree) :
    FiniteForward P B Q D σ reply reply' (Lift Rel Inv) := by
  intro c d label c' related step
  obtain ⟨s, R⟩ := c
  obtain ⟨t, R2⟩ := d
  obtain ⟨rel, same, inv⟩ := related
  change R = R2 at same
  cases same
  change Rel s t at rel
  change Inv R at inv
  by_cases reads : s.ReadsReply B
  · exact replies rel inv reads step
  · obtain ⟨s', R'⟩ := c'
    obtain ⟨old, rfl, ordinary⟩ := step.ordinary_of_not_reads reads
    obtain ⟨t', steps, rel', _⟩ := forward rel old
    exact ⟨(t', _), ConfigSteps.of_steps pure (ordinary_toList ordinary) steps, rel', rfl, inv⟩

/-- 構成の一段の模倣を、同じ順序の全事象列を持つ構成の有限列へ延ばす。 -/
theorem finite {P B Q D σ reply reply' Rel c d events z}
    (forward : FiniteForward P B Q D σ reply reply' Rel) (related : Rel c d)
    (steps : ConfigSteps P B σ reply c events z) :
    ∃ z', ConfigSteps Q D σ reply' d events z' ∧ Rel z z' := by
  induction steps generalizing d with
  | nil => exact ⟨_, .nil, related⟩
  | cons step _ ih =>
    obtain ⟨next, first, rel⟩ := forward related step
    obtain ⟨last, remaining, lastRel⟩ := ih rel
    exact ⟨last, ConfigSteps.append first remaining, lastRel⟩

/-- 応答を読む一段は、指定された事象列の関係を満たす有限列に対応する。 -/
def RelatedReplyForward (eventLists : List Event → List Event → Prop)
    (P : Refinement.Program) (B : Builtins) (Q : Refinement.Program) (D : Builtins)
    (σ : PathEnv) (reply reply' : Builtins.StatefulResponses) (Rel : State → State → Prop)
    (Inv : ResourceState → Prop) : Prop :=
  ∀ {s t R label c'}, Rel s t → Inv R → s.ReadsReply B → ConfigStep P B σ reply (s, R) label c' →
    ∃ events d', eventLists label.toList events ∧
      ConfigSteps Q D σ reply' (t, R) events d' ∧ Lift Rel Inv c' d'

/-- 同じ事象列を返す応答段は、反射的な事象列の対応を満たす。 -/
theorem ReplyForward.related {eventLists P B Q D σ reply reply' Rel Inv}
    (replies : ReplyForward P B Q D σ reply reply' Rel Inv) (refl : ∀ es, eventLists es es) :
    RelatedReplyForward eventLists P B Q D σ reply reply' Rel Inv := by
  intro s t R label c' rel inv reads step
  obtain ⟨d', steps, last⟩ := replies rel inv reads step
  exact ⟨label.toList, d', refl _, steps, last⟩

/-- 応答を読まない段には旧規則の同じラベルを使い、応答を読む段には事象列の対応を使う。 -/
theorem finite_related {eventLists P B Q D σ reply reply' Rel Inv rank c d events z}
    (refl : ∀ es, eventLists es es)
    (append : ∀ {es fs gs hs}, eventLists es fs → eventLists gs hs → eventLists (es ++ gs) (fs ++ hs))
    (forward : Trace.Forward P B Q D σ Rel rank)
    (replies : RelatedReplyForward eventLists P B Q D σ reply reply' Rel Inv)
    (pure : D.PureResourceFree) (related : Lift Rel Inv c d)
    (steps : ConfigSteps P B σ reply c events z) :
    ∃ events' z', eventLists events events' ∧ ConfigSteps Q D σ reply' d events' z' ∧ Lift Rel Inv z z' := by
  have stepRelated : ∀ {c d label c'}, Lift Rel Inv c d → ConfigStep P B σ reply c label c' →
      ∃ events' d', eventLists label.toList events' ∧ ConfigSteps Q D σ reply' d events' d' ∧
        Lift Rel Inv c' d' := by
    rintro ⟨s, R⟩ ⟨t, S⟩ label c' ⟨rel, same, inv⟩ step
    change R = S at same
    subst S
    by_cases reads : s.ReadsReply B
    · exact replies rel inv reads step
    · obtain ⟨s', R'⟩ := c'
      obtain ⟨old, rfl, ordinary⟩ := step.ordinary_of_not_reads reads
      obtain ⟨t', steps, rel', _⟩ := forward rel old
      exact ⟨_, (t', _), refl _, ConfigSteps.of_steps pure (ordinary_toList ordinary) steps, rel', rfl, inv⟩
  induction steps generalizing d with
  | nil => exact ⟨[], _, refl _, .nil, related⟩
  | cons step _ ih =>
    obtain ⟨firstEvents, next, firstRel, first, rel⟩ := stepRelated related step
    obtain ⟨lastEvents, last, restRel, remaining, lastRel⟩ := ih rel
    exact ⟨firstEvents ++ lastEvents, last, append firstRel restRel, ConfigSteps.append first remaining, lastRel⟩

/-- 対応する事象列を持つ有限実行と、同じ終端観測と資源表を得る。 -/
theorem related_observation {Observation : Type} {eventLists P B Q D σ reply reply' Rel Inv rank s t}
    {left right : State → Observation → Prop}
    (refl : ∀ es, eventLists es es)
    (append : ∀ {es fs gs hs}, eventLists es fs → eventLists gs hs → eventLists (es ++ gs) (fs ++ hs))
    (forward : Trace.Forward P B Q D σ Rel rank)
    (replies : RelatedReplyForward eventLists P B Q D σ reply reply' Rel Inv)
    (terminalForward : Trace.TerminalForward Q D σ Rel left right)
    (pure : D.PureResourceFree) (related : Rel s t) {R : ResourceState} (inv : Inv R)
    {events : List Event} {observation : Observation} {final : ResourceState} :
    (∃ z, ConfigSteps P B σ reply (s, R) events z ∧ left z.state observation ∧ z.resources = final) →
      ∃ events' z', eventLists events events' ∧ ConfigSteps Q D σ reply' (t, R) events' z' ∧
        right z'.state observation ∧ z'.resources = final := by
  rintro ⟨z, steps, terminal, resources⟩
  obtain ⟨events', z', trace, steps', rel⟩ :=
    finite_related refl append forward replies pure (c := (s, R)) (d := (t, R)) ⟨related, rfl, inv⟩ steps
  obtain ⟨last, completion, observed⟩ := terminalForward rel.1 terminal
  refine ⟨events', (last, z'.resources), trace, ?_, observed, rel.2.1.symm.trans resources⟩
  simpa only [List.append_nil] using
    ConfigSteps.append steps' (ConfigSteps.of_steps (reply := reply') (R := z'.resources) pure (by simp) completion)

/-- 全事象列、終端観測、終端の資源表の同値は、両向きの構成の模倣と旧規則の終端の対応から従う。
終端の対応の事象を出さない有限列は、同じ資源表の構成の有限列へ持ち上げる。 -/
theorem observations {Observation : Type} {P B Q D σ reply reply' Rel Inv s t}
    {left right : State → Observation → Prop}
    (forward : FiniteForward P B Q D σ reply reply' (Lift Rel Inv))
    (backward : FiniteForward Q D P B σ reply' reply (Lift (fun t s => Rel s t) Inv))
    (terminalForward : Trace.TerminalForward Q D σ Rel left right)
    (terminalBackward : Trace.TerminalForward P B σ (fun t s => Rel s t) right left)
    (sourcePure : B.PureResourceFree) (targetPure : D.PureResourceFree)
    (related : Rel s t) (R : ResourceState) (inv : Inv R) (events : List Event) (observation : Observation)
    (final : ResourceState) :
    (∃ z, ConfigSteps P B σ reply (s, R) events z ∧ left z.state observation ∧ z.resources = final) ↔
      (∃ z, ConfigSteps Q D σ reply' (t, R) events z ∧ right z.state observation ∧
        z.resources = final) := by
  constructor
  · rintro ⟨z, steps, terminal, resources⟩
    obtain ⟨z', steps', rel⟩ := finite forward (c := (s, R)) (d := (t, R)) ⟨related, rfl, inv⟩ steps
    obtain ⟨last, completion, observed⟩ := terminalForward rel.1 terminal
    refine ⟨(last, z'.resources), ?_, observed, rel.2.1.symm.trans resources⟩
    simpa only [List.append_nil] using
      ConfigSteps.append steps' (ConfigSteps.of_steps (reply := reply') (R := z'.resources) targetPure
        (by simp) completion)
  · rintro ⟨z, steps, terminal, resources⟩
    obtain ⟨z', steps', rel⟩ := finite backward (c := (t, R)) (d := (s, R)) ⟨related, rfl, inv⟩ steps
    obtain ⟨last, completion, observed⟩ := terminalBackward rel.1 terminal
    refine ⟨(last, z'.resources), ?_, observed, rel.2.1.symm.trans resources⟩
    simpa only [List.append_nil] using
      ConfigSteps.append steps' (ConfigSteps.of_steps (reply := reply) (R := z'.resources) sourcePure
        (by simp) completion)

/-! ## 停止・非停止・無限列の構成版

旧の `Trace.Forward` の到達 `Descends` は各段のラベルを持たないので、資源表を読まない段に限るという条件を
各段へ渡せない。構成の一段の模倣 `Forward` は、対応先が少なくとも一段を持つ構成の到達 `ConfigDescends` か、
対応先が止まり元の順位が減ることを、構成の段として直接返す。 -/

/-- 構成の一段の模倣。対応先は少なくとも一段を進むか、対応先が止まり元の順位が減る。 -/
def Forward (P : Refinement.Program) (B : Builtins) (Q : Refinement.Program) (D : Builtins)
    (σ : PathEnv) (reply reply' : Builtins.StatefulResponses) (Rel : Config → Config → Prop)
    (rank : Config → Nat) : Prop :=
  ∀ {c d label c'}, Rel c d → ConfigStep P B σ reply c label c' →
    ∃ d', ConfigSteps Q D σ reply' d label.toList d' ∧ Rel c' d' ∧
      (ConfigDescends Q D σ reply' d' d ∨ (label = none ∧ d' = d ∧ rank c' < rank c))

theorem Forward.finiteForward {P B Q D σ reply reply' Rel rank}
    (forward : Forward P B Q D σ reply reply' Rel rank) : FiniteForward P B Q D σ reply reply' Rel := by
  intro c d label c' related step
  obtain ⟨d', steps, rel, _⟩ := forward related step
  exact ⟨d', steps, rel⟩

/-- 状態付きの応答を読む位置からの元の構成の段に、少なくとも一段を持つ対応先の有限列を与える条件。 -/
def ReplyProgress (P : Refinement.Program) (B : Builtins) (Q : Refinement.Program) (D : Builtins)
    (σ : PathEnv) (reply reply' : Builtins.StatefulResponses) (Rel : State → State → Prop)
    (Inv : ResourceState → Prop) : Prop :=
  ∀ {s t R label c'}, Rel s t → Inv R → s.ReadsReply B → ConfigStep P B σ reply (s, R) label c' →
    ∃ d', ConfigSteps Q D σ reply' (t, R) label.toList d' ∧ ConfigDescends Q D σ reply' d' (t, R) ∧
      Lift Rel Inv c' d'

theorem ReplyProgress.replyForward {P B Q D σ reply reply' Rel Inv}
    (replies : ReplyProgress P B Q D σ reply reply' Rel Inv) : ReplyForward P B Q D σ reply reply' Rel Inv := by
  intro s t R label c' rel inv reads step
  obtain ⟨d', steps, _, lift⟩ := replies rel inv reads step
  exact ⟨d', steps, lift⟩

/-- 応答を読む一段に、対応する事象列と少なくとも一段の構成の到達を与える。 -/
def RelatedReplyProgress (eventLists : List Event → List Event → Prop)
    (P : Refinement.Program) (B : Builtins) (Q : Refinement.Program) (D : Builtins)
    (σ : PathEnv) (reply reply' : Builtins.StatefulResponses) (Rel : State → State → Prop)
    (Inv : ResourceState → Prop) : Prop :=
  ∀ {s t R label c'}, Rel s t → Inv R → s.ReadsReply B → ConfigStep P B σ reply (s, R) label c' →
    ∃ events d', eventLists label.toList events ∧ ConfigSteps Q D σ reply' (t, R) events d' ∧
      ConfigDescends Q D σ reply' d' (t, R) ∧ Lift Rel Inv c' d'

theorem ReplyProgress.related {eventLists P B Q D σ reply reply' Rel Inv}
    (replies : ReplyProgress P B Q D σ reply reply' Rel Inv) (refl : ∀ es, eventLists es es) :
    RelatedReplyProgress eventLists P B Q D σ reply reply' Rel Inv := by
  intro s t R label c' rel inv reads step
  obtain ⟨d', steps, progress, last⟩ := replies rel inv reads step
  exact ⟨label.toList, d', refl _, steps, progress, last⟩

theorem RelatedReplyProgress.replyForward {eventLists P B Q D σ reply reply' Rel Inv}
    (replies : RelatedReplyProgress eventLists P B Q D σ reply reply' Rel Inv) :
    RelatedReplyForward eventLists P B Q D σ reply reply' Rel Inv := by
  intro s t R label c' rel inv reads step
  obtain ⟨events, d', trace, steps, _, lift⟩ := replies rel inv reads step
  exact ⟨events, d', trace, steps, lift⟩

/-- 構成の一段の後に構成の有限列を続けたものは、少なくとも一段を持つ構成の到達である。 -/
theorem descends_after {P B σ reply c label d events z} (step : ConfigStep P B σ reply c label d)
    (steps : ConfigSteps P B σ reply d events z) : ConfigDescends P B σ reply z c := by
  induction steps generalizing c label with
  | nil => exact .one step
  | cons next _ ih => exact .more step (ih next)

/-- 資源表を読まない事象だけの、少なくとも一段を持つ旧規則の有限列は、同じ資源表の構成の到達になる。 -/
theorem descends_of_plus {P B σ reply s events s' R} (pure : B.PureResourceFree)
    (ordinary : ∀ ev ∈ events, Event.Ordinary (some ev)) (plus : Trace.StepsPlus P B σ s events s') :
    ConfigDescends P B σ reply (s', R) (s, R) := by
  obtain ⟨label, middle, rest, step, steps, rfl⟩ := plus
  have first : Event.Ordinary label := by
    cases label with
    | none => trivial
    | some ev => exact ordinary ev (List.mem_append_left _ (by simp))
  have tail := ConfigSteps.of_steps (reply := reply) (R := R) pure
    (fun ev mem => ordinary ev (List.mem_append_right _ mem)) steps
  exact descends_after (ConfigStep.of_step pure first step) tail

/-- 旧規則の段の列を返す模倣と応答を読む段の進みから、構成の模倣を得る。
応答を読まない段は旧規則の同じラベルの一段に射影し、対応先の段の列を同じ資源表で持ち上げる。 -/
theorem forward_of_strict {P B Q D σ reply reply' Rel Inv rank}
    (forward : Trace.StrictForward P B Q D σ Rel rank)
    (replies : ReplyProgress P B Q D σ reply reply' Rel Inv) (pure : D.PureResourceFree) :
    Forward P B Q D σ reply reply' (Lift Rel Inv) (fun c => rank c.state) := by
  intro c d label c' related step
  obtain ⟨s, R⟩ := c
  obtain ⟨t, R2⟩ := d
  obtain ⟨rel, same, inv⟩ := related
  change R = R2 at same
  cases same
  change Rel s t at rel
  change Inv R at inv
  by_cases reads : s.ReadsReply B
  · obtain ⟨d', steps, descends, lift⟩ := replies rel inv reads step
    exact ⟨d', steps, lift, .inl descends⟩
  · obtain ⟨s', R'⟩ := c'
    obtain ⟨old, rfl, ordinary⟩ := step.ordinary_of_not_reads reads
    obtain ⟨t', steps, rel', progress⟩ := forward rel old
    refine ⟨(t', _), ConfigSteps.of_steps pure (ordinary_toList ordinary) steps, ⟨rel', rfl, inv⟩, ?_⟩
    rcases progress with plus | ⟨noLabel, sameTarget, less⟩
    · exact .inl (descends_of_plus pure (ordinary_toList ordinary) plus)
    · subst sameTarget
      exact .inr ⟨noLabel, rfl, less⟩

private theorem accessible_of_progress {P Q : Refinement.Program} {B D : Builtins}
    {σ : PathEnv} {reply reply' : Builtins.StatefulResponses}
    {Rel : Config → Config → Prop} {rank : Config → Nat} {c d : Config}
    (forward : ∀ {c d label c'}, Rel c d → ConfigStep P B σ reply c label c' →
      ∃ d', Rel c' d' ∧ (ConfigDescends Q D σ reply' d' d ∨ (d' = d ∧ rank c' < rank c)))
    (related : Rel c d)
    (target : Acc (ConfigTransition Q D σ reply') d) : Acc (ConfigTransition P B σ reply) c := by
  have paths := config_descends_accessible target
  induction paths generalizing c with
  | intro d _ ih =>
    have inner : ∀ n c, rank c = n → Rel c d → Acc (ConfigTransition P B σ reply) c := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n smaller =>
        intro c same related
        refine Acc.intro c ?_
        intro next nextStep
        obtain ⟨label, step⟩ := nextStep
        obtain ⟨nextTarget, nextRel, progress⟩ := forward related step
        rcases progress with targetSteps | ⟨rfl, less⟩
        · exact ih _ targetSteps nextRel (targetSteps.acc target)
        · exact smaller (rank next) (by simpa only [same] using less) next rfl nextRel
    exact inner (rank c) c rfl related

/-- 対応先の全選択が有限なら、順位が減る省略の段を含む元の全選択も有限である。 -/
theorem accessible {P B Q D σ reply reply' Rel rank c d}
    (forward : Forward P B Q D σ reply reply' Rel rank) (related : Rel c d)
    (target : Acc (ConfigTransition Q D σ reply') d) : Acc (ConfigTransition P B σ reply) c := by
  apply accessible_of_progress (rank := rank) (Q := Q) (D := D) (reply' := reply') ?_ related target
  intro c d label c' rel step
  obtain ⟨d', _, next, progress⟩ := forward rel step
  exact ⟨d', next, progress.imp id And.right⟩

private theorem accessible_related {eventLists P B Q D σ reply reply' Rel Inv rank c d}
    (forward : Trace.StrictForward P B Q D σ Rel rank)
    (replies : RelatedReplyProgress eventLists P B Q D σ reply reply' Rel Inv)
    (pure : D.PureResourceFree) (related : Lift Rel Inv c d)
    (target : Acc (ConfigTransition Q D σ reply') d) : Acc (ConfigTransition P B σ reply) c := by
  apply accessible_of_progress (rank := fun c => rank c.state) (Q := Q) (D := D) (reply' := reply') ?_ related target
  rintro ⟨s, R⟩ ⟨t, S⟩ label c' ⟨rel, same, inv⟩ step
  change R = S at same
  subst S
  by_cases reads : s.ReadsReply B
  · obtain ⟨_, next, _, _, progress, nextRel⟩ := replies rel inv reads step
    exact ⟨next, nextRel, .inl progress⟩
  · obtain ⟨s', R'⟩ := c'
    obtain ⟨old, rfl, ordinary⟩ := step.ordinary_of_not_reads reads
    obtain ⟨t', _, nextRel, progress⟩ := forward rel old
    refine ⟨(t', _), ⟨nextRel, rfl, inv⟩, ?_⟩
    rcases progress with plus | ⟨_, rfl, less⟩
    · exact .inl (descends_of_plus pure (ordinary_toList ordinary) plus)
    · exact .inr ⟨rfl, less⟩

/-- 両方向の構成の模倣は、停止と非停止を保存する。 -/
theorem divergence {P B Q D σ reply reply' Rel leftRank rightRank c d}
    (forward : Forward P B Q D σ reply reply' Rel leftRank)
    (backward : Forward Q D P B σ reply' reply (fun d c => Rel c d) rightRank)
    (related : Rel c d) : ConfigDiverges P B σ reply c ↔ ConfigDiverges Q D σ reply' d :=
  not_congr ⟨accessible backward related, accessible forward related⟩

/-- 各段のラベルと構成を持つ無限の実行の存在を、段の数が異なる両側で保存する。 -/
theorem infinite {P B Q D σ reply reply' Rel leftRank rightRank c d}
    (forward : Forward P B Q D σ reply reply' Rel leftRank)
    (backward : Forward Q D P B σ reply' reply (fun d c => Rel c d) rightRank)
    (related : Rel c d) :
    (∃ labels, InfiniteConfigExecution P B σ reply c labels) ↔
      (∃ labels, InfiniteConfigExecution Q D σ reply' d labels) := by
  rw [← config_diverges_iff_infinite, ← config_diverges_iff_infinite]
  exact divergence forward backward related

/-- 同じ有限の事象列の後に非停止の選択があることを保存する。 -/
theorem diverging_prefixes {P B Q D σ reply reply' Rel leftRank rightRank c d}
    (forward : Forward P B Q D σ reply reply' Rel leftRank)
    (backward : Forward Q D P B σ reply' reply (fun d c => Rel c d) rightRank)
    (related : Rel c d) (events : List Event) :
    (∃ z, ConfigSteps P B σ reply c events z ∧ ConfigDiverges P B σ reply z) ↔
      (∃ z, ConfigSteps Q D σ reply' d events z ∧ ConfigDiverges Q D σ reply' z) := by
  constructor
  · rintro ⟨z, steps, nontermination⟩
    obtain ⟨z', steps', rel⟩ := finite forward.finiteForward related steps
    exact ⟨z', steps', (divergence forward backward rel).mp nontermination⟩
  · rintro ⟨z, steps, nontermination⟩
    obtain ⟨z', steps', rel⟩ := finite backward.finiteForward related steps
    exact ⟨z', steps', (divergence forward backward rel).mpr nontermination⟩

/-- 逆向きの対応の持ち上げは、持ち上げた対応の逆向きである。 -/
theorem Lift.flip {Rel : State → State → Prop} {Inv : ResourceState → Prop} {c d : Config}
    (h : Lift (fun t s => Rel s t) Inv d c) : Lift Rel Inv c d := by
  obtain ⟨rel, same, inv⟩ := h
  refine ⟨rel, same.symm, ?_⟩
  rw [← same]
  exact inv

theorem Lift.unflip {Rel : State → State → Prop} {Inv : ResourceState → Prop} {c d : Config}
    (h : Lift Rel Inv c d) : Lift (fun t s => Rel s t) Inv d c := by
  obtain ⟨rel, same, inv⟩ := h
  refine ⟨rel, same.symm, ?_⟩
  rw [← same]
  exact inv

/-- 応答の対応で事象が変わる場合も、非停止の選択を両方向に保つ。 -/
theorem related_divergence {eventLists P B Q D σ reply reply' Rel Inv leftRank rightRank c d}
    (forward : Trace.StrictForward P B Q D σ Rel leftRank)
    (backward : Trace.StrictForward Q D P B σ (fun t s => Rel s t) rightRank)
    (replyForward : RelatedReplyProgress eventLists P B Q D σ reply reply' Rel Inv)
    (replyBackward : RelatedReplyProgress (fun es fs => eventLists fs es)
      Q D P B σ reply' reply (fun t s => Rel s t) Inv)
    (sourcePure : B.PureResourceFree) (targetPure : D.PureResourceFree)
    (related : Lift Rel Inv c d) : ConfigDiverges P B σ reply c ↔ ConfigDiverges Q D σ reply' d :=
  not_congr ⟨accessible_related (eventLists := fun es fs => eventLists fs es) backward replyBackward sourcePure related.unflip,
    accessible_related forward replyForward targetPure related⟩

/-- 非停止を選べる有限の先頭部分には、反対側にも対応する事象列がある。 -/
theorem related_diverging_prefixes {eventLists P B Q D σ reply reply' Rel Inv leftRank rightRank c d}
    (refl : ∀ es, eventLists es es)
    (append : ∀ {es fs gs hs}, eventLists es fs → eventLists gs hs → eventLists (es ++ gs) (fs ++ hs))
    (forward : Trace.StrictForward P B Q D σ Rel leftRank)
    (backward : Trace.StrictForward Q D P B σ (fun t s => Rel s t) rightRank)
    (replyForward : RelatedReplyProgress eventLists P B Q D σ reply reply' Rel Inv)
    (replyBackward : RelatedReplyProgress (fun es fs => eventLists fs es)
      Q D P B σ reply' reply (fun t s => Rel s t) Inv)
    (sourcePure : B.PureResourceFree) (targetPure : D.PureResourceFree) (related : Lift Rel Inv c d) :
    (∀ events, (∃ z, ConfigSteps P B σ reply c events z ∧ ConfigDiverges P B σ reply z) →
      ∃ events' z, eventLists events events' ∧ ConfigSteps Q D σ reply' d events' z ∧ ConfigDiverges Q D σ reply' z) ∧
    (∀ events, (∃ z, ConfigSteps Q D σ reply' d events z ∧ ConfigDiverges Q D σ reply' z) →
      ∃ events' z, eventLists events' events ∧ ConfigSteps P B σ reply c events' z ∧ ConfigDiverges P B σ reply z) := by
  have diverges {c d} (rel : Lift Rel Inv c d) :
      ConfigDiverges P B σ reply c ↔ ConfigDiverges Q D σ reply' d :=
    related_divergence forward backward replyForward replyBackward sourcePure targetPure rel
  constructor
  · rintro events ⟨z, steps, nontermination⟩
    obtain ⟨events', z', trace, steps', rel⟩ :=
      finite_related refl append forward.forward replyForward.replyForward targetPure related steps
    exact ⟨events', z', trace, steps', (diverges rel).mp nontermination⟩
  · rintro events ⟨z, steps, nontermination⟩
    obtain ⟨events', z', trace, steps', rel⟩ :=
      finite_related (eventLists := fun es fs => eventLists fs es) refl (fun h k => append h k)
        backward.forward replyBackward.replyForward
        sourcePure related.unflip steps
    exact ⟨events', z', trace, steps', (diverges rel.flip).mpr nontermination⟩

/-! ### 応答を読まない段だけを旧規則で模倣する場合

`Trace.OrdinaryStrictForward` は、IO と解放の事象を出さない旧規則の段だけを模倣する。応答を読む位置の段は
`RelatedReplyProgress` が受け持つので、構成の模倣にはこの弱い前提で足りる。 -/

theorem _root_.Benitoite.Release.Refinement.Event.Ordinary.noReply {label : Option Event}
    (ordinary : Event.Ordinary label) : NoReplyLabel label := by
  rcases label with _ | ev
  · trivial
  · cases ev with
    | io => exact ordinary.elim
    | release => exact ordinary.elim
    | pathBases => trivial

theorem _root_.Benitoite.Release.Refinement.Surface.PredicateSimulation.Trace.StrictForward.ordinary
    {P B Q D σ Rel rank} (forward : Trace.StrictForward P B Q D σ Rel rank) :
    Trace.OrdinaryStrictForward P B Q D σ Rel rank :=
  fun related _ step => forward related step

/-- 応答を読まない段には旧規則の同じラベルを使い、応答を読む段には事象列の対応を使う。 -/
theorem finite_related_ordinary {eventLists P B Q D σ reply reply' Rel Inv rank c d events z}
    (refl : ∀ es, eventLists es es)
    (append : ∀ {es fs gs hs}, eventLists es fs → eventLists gs hs → eventLists (es ++ gs) (fs ++ hs))
    (forward : Trace.OrdinaryStrictForward P B Q D σ Rel rank)
    (replies : RelatedReplyForward eventLists P B Q D σ reply reply' Rel Inv)
    (pure : D.PureResourceFree) (related : Lift Rel Inv c d)
    (steps : ConfigSteps P B σ reply c events z) :
    ∃ events' z', eventLists events events' ∧ ConfigSteps Q D σ reply' d events' z' ∧ Lift Rel Inv z z' := by
  have stepRelated : ∀ {c d label c'}, Lift Rel Inv c d → ConfigStep P B σ reply c label c' →
      ∃ events' d', eventLists label.toList events' ∧ ConfigSteps Q D σ reply' d events' d' ∧
        Lift Rel Inv c' d' := by
    rintro ⟨s, R⟩ ⟨t, S⟩ label c' ⟨rel, same, inv⟩ step
    change R = S at same
    subst S
    by_cases reads : s.ReadsReply B
    · exact replies rel inv reads step
    · obtain ⟨s', R'⟩ := c'
      obtain ⟨old, rfl, ordinary⟩ := step.ordinary_of_not_reads reads
      obtain ⟨t', steps, rel', _⟩ := forward rel ordinary.noReply old
      exact ⟨_, (t', _), refl _, ConfigSteps.of_steps pure (ordinary_toList ordinary) steps, rel', rfl, inv⟩
  induction steps generalizing d with
  | nil => exact ⟨[], _, refl _, .nil, related⟩
  | cons step _ ih =>
    obtain ⟨firstEvents, next, firstRel, first, rel⟩ := stepRelated related step
    obtain ⟨lastEvents, last, restRel, remaining, lastRel⟩ := ih rel
    exact ⟨firstEvents ++ lastEvents, last, append firstRel restRel, ConfigSteps.append first remaining, lastRel⟩

/-- 対応する事象列を持つ有限実行と、同じ終端観測と資源表を得る。 -/
theorem related_observation_ordinary {Observation : Type} {eventLists P B Q D σ reply reply' Rel Inv rank s t}
    {left right : State → Observation → Prop}
    (refl : ∀ es, eventLists es es)
    (append : ∀ {es fs gs hs}, eventLists es fs → eventLists gs hs → eventLists (es ++ gs) (fs ++ hs))
    (forward : Trace.OrdinaryStrictForward P B Q D σ Rel rank)
    (replies : RelatedReplyForward eventLists P B Q D σ reply reply' Rel Inv)
    (terminalForward : Trace.TerminalForward Q D σ Rel left right)
    (pure : D.PureResourceFree) (related : Rel s t) {R : ResourceState} (inv : Inv R)
    {events : List Event} {observation : Observation} {final : ResourceState} :
    (∃ z, ConfigSteps P B σ reply (s, R) events z ∧ left z.state observation ∧ z.resources = final) →
      ∃ events' z', eventLists events events' ∧ ConfigSteps Q D σ reply' (t, R) events' z' ∧
        right z'.state observation ∧ z'.resources = final := by
  rintro ⟨z, steps, terminal, resources⟩
  obtain ⟨events', z', trace, steps', rel⟩ :=
    finite_related_ordinary refl append forward replies pure (c := (s, R)) (d := (t, R)) ⟨related, rfl, inv⟩ steps
  obtain ⟨last, completion, observed⟩ := terminalForward rel.1 terminal
  refine ⟨events', (last, z'.resources), trace, ?_, observed, rel.2.1.symm.trans resources⟩
  simpa only [List.append_nil] using
    ConfigSteps.append steps' (ConfigSteps.of_steps (reply := reply') (R := z'.resources) pure (by simp) completion)

private theorem accessible_related_ordinary {eventLists P B Q D σ reply reply' Rel Inv rank c d}
    (forward : Trace.OrdinaryStrictForward P B Q D σ Rel rank)
    (replies : RelatedReplyProgress eventLists P B Q D σ reply reply' Rel Inv)
    (pure : D.PureResourceFree) (related : Lift Rel Inv c d)
    (target : Acc (ConfigTransition Q D σ reply') d) : Acc (ConfigTransition P B σ reply) c := by
  apply accessible_of_progress (rank := fun c => rank c.state) (Q := Q) (D := D) (reply' := reply') ?_ related target
  rintro ⟨s, R⟩ ⟨t, S⟩ label c' ⟨rel, same, inv⟩ step
  change R = S at same
  subst S
  by_cases reads : s.ReadsReply B
  · obtain ⟨_, next, _, _, progress, nextRel⟩ := replies rel inv reads step
    exact ⟨next, nextRel, .inl progress⟩
  · obtain ⟨s', R'⟩ := c'
    obtain ⟨old, rfl, ordinary⟩ := step.ordinary_of_not_reads reads
    obtain ⟨t', _, nextRel, progress⟩ := forward rel ordinary.noReply old
    refine ⟨(t', _), ⟨nextRel, rfl, inv⟩, ?_⟩
    rcases progress with plus | ⟨_, rfl, less⟩
    · exact .inl (descends_of_plus pure (ordinary_toList ordinary) plus)
    · exact .inr ⟨rfl, less⟩

/-- 応答の対応で事象が変わる場合も、非停止の選択を両方向に保つ。 -/
theorem related_divergence_ordinary {eventLists P B Q D σ reply reply' Rel Inv leftRank rightRank c d}
    (forward : Trace.OrdinaryStrictForward P B Q D σ Rel leftRank)
    (backward : Trace.OrdinaryStrictForward Q D P B σ (fun t s => Rel s t) rightRank)
    (replyForward : RelatedReplyProgress eventLists P B Q D σ reply reply' Rel Inv)
    (replyBackward : RelatedReplyProgress (fun es fs => eventLists fs es)
      Q D P B σ reply' reply (fun t s => Rel s t) Inv)
    (sourcePure : B.PureResourceFree) (targetPure : D.PureResourceFree)
    (related : Lift Rel Inv c d) : ConfigDiverges P B σ reply c ↔ ConfigDiverges Q D σ reply' d :=
  not_congr ⟨accessible_related_ordinary (eventLists := fun es fs => eventLists fs es) backward replyBackward
      sourcePure related.unflip,
    accessible_related_ordinary forward replyForward targetPure related⟩

/-- 非停止を選べる有限の先頭部分には、反対側にも対応する事象列がある。 -/
theorem related_diverging_prefixes_ordinary {eventLists P B Q D σ reply reply' Rel Inv leftRank rightRank c d}
    (refl : ∀ es, eventLists es es)
    (append : ∀ {es fs gs hs}, eventLists es fs → eventLists gs hs → eventLists (es ++ gs) (fs ++ hs))
    (forward : Trace.OrdinaryStrictForward P B Q D σ Rel leftRank)
    (backward : Trace.OrdinaryStrictForward Q D P B σ (fun t s => Rel s t) rightRank)
    (replyForward : RelatedReplyProgress eventLists P B Q D σ reply reply' Rel Inv)
    (replyBackward : RelatedReplyProgress (fun es fs => eventLists fs es)
      Q D P B σ reply' reply (fun t s => Rel s t) Inv)
    (sourcePure : B.PureResourceFree) (targetPure : D.PureResourceFree) (related : Lift Rel Inv c d) :
    (∀ events, (∃ z, ConfigSteps P B σ reply c events z ∧ ConfigDiverges P B σ reply z) →
      ∃ events' z, eventLists events events' ∧ ConfigSteps Q D σ reply' d events' z ∧ ConfigDiverges Q D σ reply' z) ∧
    (∀ events, (∃ z, ConfigSteps Q D σ reply' d events z ∧ ConfigDiverges Q D σ reply' z) →
      ∃ events' z, eventLists events' events ∧ ConfigSteps P B σ reply c events' z ∧ ConfigDiverges P B σ reply z) := by
  have diverges {c d} (rel : Lift Rel Inv c d) :
      ConfigDiverges P B σ reply c ↔ ConfigDiverges Q D σ reply' d :=
    related_divergence_ordinary forward backward replyForward replyBackward sourcePure targetPure rel
  constructor
  · rintro events ⟨z, steps, nontermination⟩
    obtain ⟨events', z', trace, steps', rel⟩ :=
      finite_related_ordinary refl append forward replyForward.replyForward targetPure related steps
    exact ⟨events', z', trace, steps', (diverges rel).mp nontermination⟩
  · rintro events ⟨z, steps, nontermination⟩
    obtain ⟨events', z', trace, steps', rel⟩ :=
      finite_related_ordinary (eventLists := fun es fs => eventLists fs es) refl (fun h k => append h k)
        backward replyBackward.replyForward sourcePure related.unflip steps
    exact ⟨events', z', trace, steps', (diverges rel.flip).mpr nontermination⟩

/-- 構成の模倣は、同値な対応へ移せる。 -/
theorem Forward.mono {P B Q D σ reply reply' Rel Rel' rank}
    (forward : Forward P B Q D σ reply reply' Rel rank)
    (into : ∀ {c d}, Rel' c d → Rel c d) (back : ∀ {c d}, Rel c d → Rel' c d) :
    Forward P B Q D σ reply reply' Rel' rank := by
  intro c d label c' related step
  obtain ⟨d', steps, rel, progress⟩ := forward (into related) step
  exact ⟨d', steps, back rel, progress⟩

/-- 逆向きの状態の対応を持ち上げた模倣を、持ち上げた対応の逆向きの模倣として読む。 -/
theorem Forward.flip {P B Q D σ reply reply' Rel Inv rank}
    (forward : Forward Q D P B σ reply' reply (Lift (fun t s => Rel s t) Inv) rank) :
    Forward Q D P B σ reply' reply (fun d c => Lift Rel Inv c d) rank :=
  forward.mono (fun h => Lift.unflip h) (fun h => Lift.flip h)

/-- 同じ事象列についての効果の被覆も、終端観測と資源表の同値と表の被覆の一致から従う。 -/
theorem effects {Observation : Type} {P B Q D σ reply reply' Rel Inv s t}
    {left right : State → Observation → Prop}
    (forward : FiniteForward P B Q D σ reply reply' (Lift Rel Inv))
    (backward : FiniteForward Q D P B σ reply' reply (Lift (fun t s => Rel s t) Inv))
    (terminalForward : Trace.TerminalForward Q D σ Rel left right)
    (terminalBackward : Trace.TerminalForward P B σ (fun t s => Rel s t) right left)
    (sourcePure : B.PureResourceFree) (targetPure : D.PureResourceFree)
    (related : Rel s t) (R : ResourceState) (inv : Inv R) (Γ : Ctx) (Φ : List Pred) (ε : Eff)
    (covered : ∀ ev, Event.Covered B Γ Φ ε ev ↔ Event.Covered D Γ Φ ε ev)
    (events : List Event) (observation : Observation) (final : ResourceState) :
    (∃ z, ConfigSteps P B σ reply (s, R) events z ∧ left z.state observation ∧ z.resources = final ∧
      ∀ ev ∈ events, Event.Covered B Γ Φ ε ev) ↔
      (∃ z, ConfigSteps Q D σ reply' (t, R) events z ∧ right z.state observation ∧
        z.resources = final ∧ ∀ ev ∈ events, Event.Covered D Γ Φ ε ev) := by
  have same := observations (left := left) (right := right) forward backward terminalForward terminalBackward sourcePure targetPure
    related R inv events observation final
  constructor
  · rintro ⟨z, steps, terminal, resources, coverage⟩
    obtain ⟨z', steps', terminal', resources'⟩ := same.mp ⟨z, steps, terminal, resources⟩
    exact ⟨z', steps', terminal', resources', fun ev mem => (covered ev).mp (coverage ev mem)⟩
  · rintro ⟨z, steps, terminal, resources, coverage⟩
    obtain ⟨z', steps', terminal', resources'⟩ := same.mpr ⟨z, steps, terminal, resources⟩
    exact ⟨z', steps', terminal', resources', fun ev mem => (covered ev).mpr (coverage ev mem)⟩

end
end Benitoite.Release.Refinement.Surface.PredicateSimulation.ConfigTrace

namespace Benitoite.Release.Refinement.Surface.PredicateSimulation
noncomputable section

/-- 両向きの応答の対応がある場合に、同じ終端観測と資源表を持つ対応する事象列を得る。 -/
theorem InvariantRel.config_related_observations {source rows P B Q D σ effect reply Inv leftRank rightRank first second}
    (forward : Trace.Forward P B Q D σ (InvariantRel source rows Q D σ effect) leftRank)
    (backward : Trace.Forward Q D P B σ (fun t s => InvariantRel source rows Q D σ effect s t) rightRank)
    (replyForward : ConfigTrace.RelatedReplyForward (EventsRel source rows)
      P B Q D σ reply reply (InvariantRel source rows Q D σ effect) Inv)
    (replyBackward : ConfigTrace.RelatedReplyForward (fun es fs => EventsRel source rows fs es)
      Q D P B σ reply reply (fun t s => InvariantRel source rows Q D σ effect s t) Inv)
    (sourcePure : B.PureResourceFree) (targetPure : D.PureResourceFree)
    (environment : GetterEnvironment source P)
    (related : InvariantRel source rows Q D σ effect first second) (R : ResourceState) (inv : Inv R)
    (observation : TerminalObservation source rows) (final : ResourceState) :
    (∀ events, (∃ last, ConfigSteps P B σ reply (first, R) events last ∧
        terminal source rows last.state = some observation ∧ last.resources = final) →
      ∃ events' last, EventsRel source rows events events' ∧ ConfigSteps Q D σ reply (second, R) events' last ∧
        terminal source rows last.state = some observation ∧ last.resources = final) ∧
    (∀ events, (∃ last, ConfigSteps Q D σ reply (second, R) events last ∧
        terminal source rows last.state = some observation ∧ last.resources = final) →
      ∃ events' last, EventsRel source rows events' events ∧ ConfigSteps P B σ reply (first, R) events' last ∧
        terminal source rows last.state = some observation ∧ last.resources = final) := by
  let terminates (s : State) (o : TerminalObservation source rows) := terminal source rows s = some o
  constructor
  · intro events observed
    exact ConfigTrace.related_observation (left := terminates) (right := terminates)
      (EventsRel.refl source rows) EventsRel.append forward replyForward
      (fun rel obs => rel.1.terminal_forward environment obs) targetPure related inv observed
  · intro events observed
    exact ConfigTrace.related_observation (left := terminates) (right := terminates)
      (eventLists := fun es fs => EventsRel source rows fs es)
      (EventsRel.refl source rows) (fun first rest => first.append rest)
      backward replyBackward (fun rel obs => rel.1.terminal_backward environment obs) sourcePure related inv observed

/-- 実状態の対応の構成への持ち上げ。応答を読む段の両向きの対応を前提に、全事象列、
正常値・失敗・終了の同じ観測、終端の資源表の同値を得る。`Inv` は始点の資源表に課す不変条件であり、
応答を読む段の対応がその保存を受け持つ。 -/
theorem InvariantRel.config_observations {source rows P B Q D σ effect reply Inv leftRank rightRank first second}
    (forward : Trace.Forward P B Q D σ (InvariantRel source rows Q D σ effect) leftRank)
    (backward : Trace.Forward Q D P B σ (fun t s => InvariantRel source rows Q D σ effect s t) rightRank)
    (replyForward : ConfigTrace.ReplyForward P B Q D σ reply reply (InvariantRel source rows Q D σ effect) Inv)
    (replyBackward : ConfigTrace.ReplyForward Q D P B σ reply reply
      (fun t s => InvariantRel source rows Q D σ effect s t) Inv)
    (sourcePure : B.PureResourceFree) (targetPure : D.PureResourceFree)
    (environment : GetterEnvironment source P)
    (related : InvariantRel source rows Q D σ effect first second) (R : ResourceState) (inv : Inv R)
    (events : List Event) (observation : TerminalObservation source rows) (final : ResourceState) :
    (∃ last, ConfigSteps P B σ reply (first, R) events last ∧
        terminal source rows last.state = some observation ∧ last.resources = final) ↔
      (∃ last, ConfigSteps Q D σ reply (second, R) events last ∧
        terminal source rows last.state = some observation ∧ last.resources = final) := by
  apply ConfigTrace.observations (left := fun s o => terminal source rows s = some o)
    (right := fun s o => terminal source rows s = some o)
    (ConfigTrace.finiteForward_of_state forward replyForward targetPure)
    (ConfigTrace.finiteForward_of_state backward replyBackward sourcePure) ?_ ?_ sourcePure targetPure
    related R inv events observation final
  · intro s t obs relation observed
    exact relation.1.terminal_forward environment observed
  · intro t s obs relation observed
    exact relation.1.terminal_backward environment observed

/-- 同じ有限観測と終端の資源表に必要な事象の効果も、両表の被覆が同じなら保持する。 -/
theorem InvariantRel.config_effects {source rows P B Q D σ effect reply Inv leftRank rightRank first second}
    (forward : Trace.Forward P B Q D σ (InvariantRel source rows Q D σ effect) leftRank)
    (backward : Trace.Forward Q D P B σ (fun t s => InvariantRel source rows Q D σ effect s t) rightRank)
    (replyForward : ConfigTrace.ReplyForward P B Q D σ reply reply (InvariantRel source rows Q D σ effect) Inv)
    (replyBackward : ConfigTrace.ReplyForward Q D P B σ reply reply
      (fun t s => InvariantRel source rows Q D σ effect s t) Inv)
    (sourcePure : B.PureResourceFree) (targetPure : D.PureResourceFree)
    (environment : GetterEnvironment source P)
    (related : InvariantRel source rows Q D σ effect first second) (R : ResourceState) (inv : Inv R)
    (Γ : Ctx) (Φ : List Pred) (ε : Eff)
    (coverage : ∀ event, Event.Covered B Γ Φ ε event ↔ Event.Covered D Γ Φ ε event)
    (events : List Event) (observation : TerminalObservation source rows) (final : ResourceState) :
    (∃ last, ConfigSteps P B σ reply (first, R) events last ∧
        terminal source rows last.state = some observation ∧ last.resources = final ∧
        ∀ event ∈ events, Event.Covered B Γ Φ ε event) ↔
      (∃ last, ConfigSteps Q D σ reply (second, R) events last ∧
        terminal source rows last.state = some observation ∧ last.resources = final ∧
        ∀ event ∈ events, Event.Covered D Γ Φ ε event) := by
  apply ConfigTrace.effects (left := fun s o => terminal source rows s = some o)
    (right := fun s o => terminal source rows s = some o)
    (ConfigTrace.finiteForward_of_state forward replyForward targetPure)
    (ConfigTrace.finiteForward_of_state backward replyBackward sourcePure) ?_ ?_ sourcePure targetPure
    related R inv Γ Φ ε coverage events observation final
  · intro s t obs relation observed
    exact relation.1.terminal_forward environment observed
  · intro t s obs relation observed
    exact relation.1.terminal_backward environment observed

/-- 実状態の対応の構成への持ち上げ。旧規則の段の列を返す両向きの模倣と、応答を読む段の両向きの進みから、
停止と非停止、各段のラベルを持つ無限の実行、同じ有限の事象列の後の非停止を、同じ始点の資源表から保存する。 -/
theorem InvariantRel.config_divergence {source rows P B Q D σ effect reply Inv leftRank rightRank first second}
    (forward : Trace.StrictForward P B Q D σ (InvariantRel source rows Q D σ effect) leftRank)
    (backward : Trace.StrictForward Q D P B σ (fun t s => InvariantRel source rows Q D σ effect s t) rightRank)
    (replyForward : ConfigTrace.ReplyProgress P B Q D σ reply reply (InvariantRel source rows Q D σ effect) Inv)
    (replyBackward : ConfigTrace.ReplyProgress Q D P B σ reply reply
      (fun t s => InvariantRel source rows Q D σ effect s t) Inv)
    (sourcePure : B.PureResourceFree) (targetPure : D.PureResourceFree)
    (related : InvariantRel source rows Q D σ effect first second) (R : ResourceState) (inv : Inv R) :
    (ConfigDiverges P B σ reply (first, R) ↔ ConfigDiverges Q D σ reply (second, R)) ∧
    ((∃ labels, InfiniteConfigExecution P B σ reply (first, R) labels) ↔
      (∃ labels, InfiniteConfigExecution Q D σ reply (second, R) labels)) ∧
    (∀ events, (∃ last, ConfigSteps P B σ reply (first, R) events last ∧ ConfigDiverges P B σ reply last) ↔
      (∃ last, ConfigSteps Q D σ reply (second, R) events last ∧ ConfigDiverges Q D σ reply last)) := by
  have lifted : ConfigTrace.Forward P B Q D σ reply reply
      (ConfigTrace.Lift (InvariantRel source rows Q D σ effect) Inv) (fun c => leftRank c.state) :=
    ConfigTrace.forward_of_strict forward replyForward targetPure
  have lowered : ConfigTrace.Forward Q D P B σ reply reply
      (fun d c => ConfigTrace.Lift (InvariantRel source rows Q D σ effect) Inv c d) (fun c => rightRank c.state) :=
    ConfigTrace.Forward.flip (ConfigTrace.forward_of_strict backward replyBackward sourcePure)
  have start : ConfigTrace.Lift (InvariantRel source rows Q D σ effect) Inv (first, R) (second, R) :=
    ⟨related, rfl, inv⟩
  exact ⟨ConfigTrace.divergence lifted lowered start, ConfigTrace.infinite lifted lowered start,
    fun events => ConfigTrace.diverging_prefixes lifted lowered start events⟩

end
end Benitoite.Release.Refinement.Surface.PredicateSimulation
