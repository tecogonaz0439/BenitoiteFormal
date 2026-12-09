import Benitoite.Release.Refinement.SafeCheckObservations

/-! # 事象を出さない段を許した模倣からの観測保存 -/
namespace Benitoite.Release.Refinement.Surface.PredicateSimulation.Trace
noncomputable section
open SafeCheckErasure CheckErasure

/-- 一段に対応する有限実行。対応する実行が空のときは、元の順位が減る。 -/
def Forward (P : Refinement.Program) (B : Builtins) (Q : Refinement.Program) (D : Builtins)
    (σ : PathEnv) (R : State → State → Prop) (rank : State → Nat) : Prop :=
  ∀ {s t label s'}, R s t → Step P B σ s label s' →
    ∃ t', Steps Q D σ t label.toList t' ∧ R s' t' ∧
      (Descends Q D σ t' t ∨ (label = none ∧ t' = t ∧ rank s' < rank s))

/-- 少なくとも一段を持ち、各段のラベルの事象をこの順に並べた有限実行。
`Descends` と異なり段の列そのものを持つので、事象ごとの条件を各段へ渡せる。 -/
def StepsPlus (P : Refinement.Program) (B : Builtins) (σ : PathEnv) (first : State) (events : List Event)
    (last : State) : Prop :=
  ∃ label middle rest, Step P B σ first label middle ∧ Steps P B σ middle rest last ∧
    events = label.toList ++ rest

theorem StepsPlus.one {P B σ first label last} (step : Step P B σ first label last) :
    StepsPlus P B σ first label.toList last :=
  ⟨label, last, [], step, .nil, (List.append_nil _).symm⟩

theorem StepsPlus.steps {P B σ first events last} (plus : StepsPlus P B σ first events last) :
    Steps P B σ first events last := by
  obtain ⟨label, middle, rest, step, steps, rfl⟩ := plus
  exact .cons step steps

private theorem descends_after {P B σ first label middle events last}
    (step : Step P B σ first label middle) (steps : Steps P B σ middle events last) :
    Descends P B σ last first := by
  induction steps generalizing first label with
  | nil => exact .one step
  | cons next _ ih => exact .more step (ih next)

theorem StepsPlus.descends {P B σ first events last} (plus : StepsPlus P B σ first events last) :
    Descends P B σ last first := by
  obtain ⟨label, middle, rest, step, steps, rfl⟩ := plus
  exact descends_after step steps

/-- 有限実行の後に少なくとも一段を持つ有限実行を続けたものも、少なくとも一段を持つ。 -/
theorem StepsPlus.prepend {P B σ first middle last events tail}
    (steps : Steps P B σ first events middle) (plus : StepsPlus P B σ middle tail last) :
    StepsPlus P B σ first (events ++ tail) last := by
  induction steps with
  | nil => exact plus
  | @cons s t u label rest step _ ih =>
    exact ⟨label, t, rest ++ tail, step, (ih plus).steps, List.append_assoc _ _ _⟩

/-- 一段の模倣のうち、対応する実行が少なくとも一段を持つことを段の列として返すもの。
対応する実行が空のときは、`Forward` と同じく元の順位が減る。 -/
def StrictForward (P : Refinement.Program) (B : Builtins) (Q : Refinement.Program) (D : Builtins)
    (σ : PathEnv) (R : State → State → Prop) (rank : State → Nat) : Prop :=
  ∀ {s t label s'}, R s t → Step P B σ s label s' →
    ∃ t', Steps Q D σ t label.toList t' ∧ R s' t' ∧
      (StepsPlus Q D σ t label.toList t' ∨ (label = none ∧ t' = t ∧ rank s' < rank s))

/-- 段の列を返す模倣は、到達だけを返す模倣でもある。 -/
theorem StrictForward.forward {P B Q D σ R rank} (h : StrictForward P B Q D σ R rank) :
    Forward P B Q D σ R rank := by
  intro s t label s' related step
  obtain ⟨t', steps, rel, progress⟩ := h related step
  exact ⟨t', steps, rel, progress.imp StepsPlus.descends id⟩

/-- 一段の模倣を、同じ順序の全事象列を持つ有限実行へ延ばす。 -/
theorem finite {P B Q D σ R rank s t events z}
    (forward : Forward P B Q D σ R rank) (related : R s t)
    (steps : Steps P B σ s events z) :
    ∃ z', Steps Q D σ t events z' ∧ R z z' := by
  induction steps generalizing t with
  | nil => exact ⟨_,.nil,related⟩
  | cons step rest ih =>
    obtain ⟨next,first,rel,_⟩ := forward related step
    obtain ⟨last,remaining,lastRel⟩ := ih rel
    exact ⟨last,steps_append first remaining,lastRel⟩

/-- 対応先の全選択が有限なら、順位が減る省略の段を含む元の全選択も有限である。 -/
theorem accessible {P B Q D σ R rank s t}
    (forward : Forward P B Q D σ R rank) (related : R s t)
    (target : Acc (Transition Q D σ) t) : Acc (Transition P B σ) s := by
  have paths := descends_accessible target
  induction paths generalizing s with
  | intro t ht ih =>
    have inner : ∀ n s, rank s = n → R s t → Acc (Transition P B σ) s := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n smaller =>
        intro s same related
        refine Acc.intro s ?_
        intro next nextStep
        obtain ⟨label,step⟩ := nextStep
        obtain ⟨nextTarget,_,nextRel,progress⟩ := forward related step
        rcases progress with targetSteps | ⟨_,rfl,less⟩
        · exact ih _ targetSteps nextRel (targetSteps.acc target)
        · exact smaller (rank next) (by simpa only [same] using less) next rfl nextRel
    exact inner (rank s) s rfl related

/-- 両方向の一段の模倣は、停止と非停止を保存する。 -/
theorem divergence {P B Q D σ R leftRank rightRank s t}
    (forward : Forward P B Q D σ R leftRank)
    (backward : Forward Q D P B σ (fun t s => R s t) rightRank)
    (related : R s t) : Diverges P B σ s ↔ Diverges Q D σ t := by
  exact not_congr ⟨accessible backward related,accessible forward related⟩

/-- 無限実行の存在を、段の数が異なる両側で保存する。 -/
theorem infinite {P B Q D σ R leftRank rightRank s t}
    (forward : Forward P B Q D σ R leftRank)
    (backward : Forward Q D P B σ (fun t s => R s t) rightRank)
    (related : R s t) :
    (∃ labels, InfiniteExecution P B σ s labels) ↔
      (∃ labels, InfiniteExecution Q D σ t labels) := by
  rw [← diverges_iff_infinite,← diverges_iff_infinite]
  exact divergence forward backward related

/-- 同じ有限の事象列の後に無限実行を選べることを保存する。 -/
theorem diverging_prefixes {P B Q D σ R leftRank rightRank s t}
    (forward : Forward P B Q D σ R leftRank)
    (backward : Forward Q D P B σ (fun t s => R s t) rightRank)
    (related : R s t) (events : List Event) :
    (∃ z, Steps P B σ s events z ∧ Diverges P B σ z) ↔
      (∃ z, Steps Q D σ t events z ∧ Diverges Q D σ z) := by
  constructor
  · rintro ⟨z,steps,nontermination⟩
    obtain ⟨z',steps',rel⟩ := finite forward related steps
    exact ⟨z',steps',(divergence forward backward rel).mp nontermination⟩
  · rintro ⟨z,steps,nontermination⟩
    obtain ⟨z',steps',rel⟩ := finite backward related steps
    exact ⟨z',steps',(divergence forward backward rel).mpr nontermination⟩

/-- 対応する状態の終端観測は、事象を出さない有限実行で対応する。 -/
def TerminalForward {Observation : Type} (Q : Refinement.Program) (D : Builtins) (σ : PathEnv)
    (R : State → State → Prop) (left right : State → Observation → Prop) : Prop :=
  ∀ {s t observation}, R s t → left s observation →
    ∃ t', Steps Q D σ t [] t' ∧ right t' observation

/-- 全事象列と終端観測の同値は、一段の模倣と終端の対応から従う。 -/
theorem observations {Observation : Type} {P B Q D σ R leftRank rightRank s t}
    {left right : State → Observation → Prop}
    (forward : Forward P B Q D σ R leftRank)
    (backward : Forward Q D P B σ (fun t s => R s t) rightRank)
    (terminalForward : TerminalForward Q D σ R left right)
    (terminalBackward : TerminalForward P B σ (fun t s => R s t) right left)
    (related : R s t) (events : List Event) (observation : Observation) :
    (∃ z, Steps P B σ s events z ∧ left z observation) ↔
      (∃ z, Steps Q D σ t events z ∧ right z observation) := by
  constructor
  · rintro ⟨z,steps,terminal⟩
    obtain ⟨z',steps',rel⟩ := finite forward related steps
    obtain ⟨last,completion,observed⟩ := terminalForward rel terminal
    exact ⟨last,by simpa only [List.append_nil] using steps_append steps' completion,observed⟩
  · rintro ⟨z,steps,terminal⟩
    obtain ⟨z',steps',rel⟩ := finite backward related steps
    obtain ⟨last,completion,observed⟩ := terminalBackward rel terminal
    exact ⟨last,by simpa only [List.append_nil] using steps_append steps' completion,observed⟩

/-- 同じ事象列についての効果の被覆は、終端観測の同値と表の被覆の一致から従う。 -/
theorem effects {Observation : Type} {P B Q D σ R leftRank rightRank s t}
    {left right : State → Observation → Prop}
    (forward : Forward P B Q D σ R leftRank)
    (backward : Forward Q D P B σ (fun t s => R s t) rightRank)
    (terminalForward : TerminalForward Q D σ R left right)
    (terminalBackward : TerminalForward P B σ (fun t s => R s t) right left)
    (related : R s t) (Γ : Ctx) (Φ : List Pred) (ε : Eff)
    (covered : ∀ ev, Event.Covered B Γ Φ ε ev ↔ Event.Covered D Γ Φ ε ev)
    (events : List Event) (observation : Observation) :
    (∃ z, Steps P B σ s events z ∧ left z observation ∧
      ∀ ev ∈ events, Event.Covered B Γ Φ ε ev) ↔
      (∃ z, Steps Q D σ t events z ∧ right z observation ∧
        ∀ ev ∈ events, Event.Covered D Γ Φ ε ev) := by
  constructor
  · rintro ⟨z,steps,terminal,coverage⟩
    obtain ⟨z',steps',terminal'⟩ :=
      (observations forward backward terminalForward terminalBackward related events observation).mp
        ⟨z,steps,terminal⟩
    exact ⟨z',steps',terminal',fun ev mem => (covered ev).mp (coverage ev mem)⟩
  · rintro ⟨z,steps,terminal,coverage⟩
    obtain ⟨z',steps',terminal'⟩ :=
      (observations forward backward terminalForward terminalBackward related events observation).mpr
        ⟨z,steps,terminal⟩
    exact ⟨z',steps',terminal',fun ev mem => (covered ev).mpr (coverage ev mem)⟩

end
end Benitoite.Release.Refinement.Surface.PredicateSimulation.Trace

namespace Benitoite.Release.Refinement.Surface.PredicateSimulation
noncomputable section

/-- 状態付きの応答を読む旧規則のラベル（IO と解放の事象）でない。 -/
def NoReplyLabel : Option Event → Prop
  | some (.io ..) | some (.release ..) => False
  | _ => True

/-- 状態付きの応答を読む旧規則のラベル以外の一段の模倣。段の列を返す。 -/
def Trace.OrdinaryStrictForward (P : Refinement.Program) (B : Builtins) (Q : Refinement.Program) (D : Builtins)
    (σ : PathEnv) (R : State → State → Prop) (rank : State → Nat) : Prop :=
  ∀ {s t label s'}, R s t → NoReplyLabel label → Step P B σ s label s' →
    ∃ t', Steps Q D σ t label.toList t' ∧ R s' t' ∧
      (Trace.StepsPlus Q D σ t label.toList t' ∨ (label = none ∧ t' = t ∧ rank s' < rank s))

end
end Benitoite.Release.Refinement.Surface.PredicateSimulation
