import Benitoite.Release.Refinement.SafeCheckObservations
import Benitoite.Release.Refinement.FiniteStepPreservation

/-! # 資源表を伴う構成での検査の消去

旧規則の一段を、資源表を伴う構成の一段 `ConfigStep` へ持ち上げる補題と、その逆の射影を置く。
資源表を読まない段は、旧規則の同じラベルの一段で資源表を保つ。IO、明示 close、要求取得、自動解放の段は、
状態付きの応答を読み、資源表を変えうる（設計書 01-12「Release frames and runtime-error continuations: `with`」）。

この上で、閉じた評価で成功した検査の消去（`CheckErasure`）と、プログラム全体の消去の対応
（`SafeCheckErasure.StateRel`）を構成へ移す。構成の対応は、計算の状態の対応と資源表の等しさである。
応答を読む段は、両側で同じ状態付きの応答を読むので、事象と資源表の変化が一致する。 -/
namespace Benitoite.Release.Refinement
noncomputable section

/-! ## 旧規則の段の持ち上げと射影 -/

/-- 純粋な実行区分の組込みは、資源関連の正規鍵を持たない。 -/
def Builtins.PureResourceFree (B : Builtins) : Prop :=
  ∀ b s, B.sig b = some s → s.kind = .pure → ResourceOperation.lookup b = none

/-- 状態付きの信頼条件の `resource_kind` は、純粋な区分の組込みを資源の正規鍵から除く。 -/
theorem Builtins.StatefulCoreAssumptions.pureResourceFree {P : Program} {B : Builtins}
    {reply : Builtins.StatefulResponses}
    (h : B.StatefulCoreAssumptions P reply) : B.PureResourceFree := by
  intro b s sig kind
  have dispatch := h.resource_kind b s sig
  cases key : ResourceOperation.lookup b with
  | none => rfl
  | some op =>
    rw [key] at dispatch
    rcases op with _ | (_ | _) <;> simp [ResourceFunction.kind, kind] at dispatch

/-- 資源表を読まない旧規則のラベル。事象なしか起点の発行である。 -/
def Event.Ordinary : Option Event → Prop
  | none => True
  | some (.pathBases _ _) => True
  | some (.io ..) => False
  | some (.release ..) => False

/-- 状態付きの応答を読む位置。資源関数、ハンドラのない IO と終了、先頭の解放の枠である。 -/
def State.ReadsReply (B : Builtins) : State → Prop
  | .run q k _ =>
    match q.view with
    | .app (.prim b _ _ _) _ =>
      ∃ sg, B.sig b = some sg ∧ (sg.kind = .resourceClose ∨ sg.kind = .resourceRequest ∨
        ((sg.kind = .io ∨ sg.kind = .exit) ∧ NoHandler k (.prim b)))
    | .ret _ | .escape _ => ¬ k.NoReleaseHead
    | _ => False
  | .error _ k _ | .exit _ _ k _ => ¬ k.NoReleaseHead
  | .matchRun .. => False

/-- 資源に依らない状態からの旧規則の段は、IO と解放の事象を出さない。 -/
theorem Step.ordinary_of_independent {P B σ s label s'} (shape : s.ResourceIndependent)
    (step : Step P B σ s label s') : Event.Ordinary label := by
  cases step <;> simp_all [State.ResourceIndependent, Cont.NoReleaseHead, Event.Ordinary]

/-- ストアと起点を扱う組込みの旧規則の段は、IO と解放の事象を出さない。 -/
theorem Step.ordinary_of_internal {P B σ q k μ b ts es rs ws sg label s'}
    (view : q.view = .app (.prim b ts es rs) ws) (sig : B.sig b = some sg) (internal : sg.kind.Internal)
    (step : Step P B σ (.run q k μ) label s') : Event.Ordinary label := by
  have notIO : sg.kind ≠ .io := by intro h; rw [h] at internal; exact internal
  have notExit : sg.kind ≠ .exit := by intro h; rw [h] at internal; exact internal
  have notPure : sg.kind ≠ .pure := by intro h; rw [h] at internal; exact internal
  cases step <;> simp_all [Event.Ordinary]

/-- IO と解放の事象を出さない旧規則の一段は、資源表を保つ構成の一段になる。
純粋な組込みの段には、資源の正規鍵がないことを使う。 -/
theorem ConfigStep.of_step {P B σ reply s label s' R} (pure : B.PureResourceFree)
    (ordinary : Event.Ordinary label) (step : Step P B σ s label s') :
    ConfigStep P B σ reply (s, R) label (s', R) := by
  have copy := step
  cases step with
  | E_Prim view sig kind response => exact .E_Prim view sig kind (pure _ _ sig kind) response
  | E_Err view sig kind response => exact .E_Err view sig kind (pure _ _ sig kind) response
  | E_IO => simp [Event.Ordinary] at ordinary
  | E_IOErr => simp [Event.Ordinary] at ordinary
  | E_Exit => simp [Event.Ordinary] at ordinary
  | E_Release => simp [Event.Ordinary] at ordinary
  | E_RelErr => simp [Event.Ordinary] at ordinary
  | E_EscRel => simp [Event.Ordinary] at ordinary
  | E_EscRelErr => simp [Event.Ordinary] at ordinary
  | E_ErrRel => simp [Event.Ordinary] at ordinary
  | E_ErrRelErr => simp [Event.Ordinary] at ordinary
  | E_ExitRel => simp [Event.Ordinary] at ordinary
  | E_ExitRelErr => simp [Event.Ordinary] at ordinary
  | E_OpPrim view sig kind split found fresh => exact .E_OpPrim view sig kind split found fresh
  | E_RefNew view sig kind _ => exact .E_InternalPrim view sig (by simp [kind, PrimKind.Internal]) copy
  | E_RefGet view sig kind _ => exact .E_InternalPrim view sig (by simp [kind, PrimKind.Internal]) copy
  | E_RefSet view sig kind => exact .E_InternalPrim view sig (by simp [kind, PrimKind.Internal]) copy
  | E_RefUpdate view sig kind => exact .E_InternalPrim view sig (by simp [kind, PrimKind.Internal]) copy
  | E_ForceDone view sig kind _ => exact .E_InternalPrim view sig (by simp [kind, PrimKind.Internal]) copy
  | E_Force view sig kind _ => exact .E_InternalPrim view sig (by simp [kind, PrimKind.Internal]) copy
  | E_PathBasesApply view sig kind => exact .E_InternalPrim view sig (by simp [kind, PrimKind.Internal]) copy
  | @E_Lam q f signature body ws k μ view closure _ =>
    refine .E_Ordinary ?_ copy
    cases f <;> simp_all [State.ResourceIndependent, closeVal]
  | E_AtOk code => exact .E_Ordinary (by simp [State.ResourceIndependent, Closure.view, code]) copy
  | E_AtError code => exact .E_Ordinary (by simp [State.ResourceIndependent, Closure.view, code]) copy
  | E_AtPrepareError code => exact .E_Ordinary (by simp [State.ResourceIndependent, Closure.view, code]) copy
  | _ => exact .E_Ordinary (by simp_all [State.ResourceIndependent, Cont.NoReleaseHead]) copy

/-- 一段のラベルから事象だけを残した、構成の一段の有限列。 -/
theorem ConfigSteps.single {P B σ reply c label d} (step : ConfigStep P B σ reply c label d) :
    ConfigSteps P B σ reply c label.toList d := by
  cases label <;> exact .cons step .nil

/-- 事象列の順を保った構成の有限列の連結。 -/
theorem ConfigSteps.append {P B σ reply c d z a b}
    (h : ConfigSteps P B σ reply c a d) (g : ConfigSteps P B σ reply d b z) :
    ConfigSteps P B σ reply c (a ++ b) z := by
  induction h with
  | nil => exact g
  | cons step _ ih => simpa only [List.append_assoc] using ConfigSteps.cons step (ih g)

/-- IO と解放の事象を含まない旧規則の有限列は、同じ事象列と資源表の構成の有限列になる。 -/
theorem ConfigSteps.of_steps {P B σ reply s evs s' R} (pure : B.PureResourceFree)
    (ordinary : ∀ ev ∈ evs, Event.Ordinary (some ev)) (steps : Steps P B σ s evs s') :
    ConfigSteps P B σ reply (s, R) evs (s', R) := by
  induction steps with
  | nil => exact .nil
  | @cons s t u label events step _ ih =>
    have first : Event.Ordinary label := by
      cases label with
      | none => trivial
      | some ev => exact ordinary ev (by simp)
    exact .cons (ConfigStep.of_step pure first step)
      (ih (fun ev mem => ordinary ev (by simp [mem])))

/-- 少なくとも一段を持つ、構成の到達。 -/
inductive ConfigDescends (P : Program) (B : Builtins) (σ : PathEnv) (reply : Builtins.StatefulResponses) :
    Config → Config → Prop
  | one {c d label} : ConfigStep P B σ reply c label d → ConfigDescends P B σ reply d c
  | more {c d z label} : ConfigStep P B σ reply c label d → ConfigDescends P B σ reply z d →
      ConfigDescends P B σ reply z c

/-- 構成の段の逆向きの関係。Acc は全ての選択が有限であることを表す。 -/
def ConfigTransition (P : Program) (B : Builtins) (σ : PathEnv) (reply : Builtins.StatefulResponses)
    (d c : Config) : Prop := ∃ label, ConfigStep P B σ reply c label d

theorem ConfigDescends.acc {P B σ reply c d} (h : ConfigDescends P B σ reply d c)
    (ha : Acc (ConfigTransition P B σ reply) c) : Acc (ConfigTransition P B σ reply) d := by
  induction h with
  | one step => exact ha.inv ⟨_, step⟩
  | more step _ ih => exact ih (ha.inv ⟨_, step⟩)

/-- 一段の整礎性から、少なくとも一段を持つ構成の到達の整礎性を得る。 -/
theorem config_descends_accessible {P B σ reply c} (h : Acc (ConfigTransition P B σ reply) c) :
    Acc (ConfigDescends P B σ reply) c := by
  induction h with
  | intro c _ ih =>
    refine Acc.intro c ?_
    intro d hpath
    cases hpath with
    | one step => exact ih _ ⟨_, step⟩
    | more step rest => exact (ih _ ⟨_, step⟩).inv rest

/-- 非停止の選択があることを、整礎でない構成の遷移として表す。 -/
def ConfigDiverges (P : Program) (B : Builtins) (σ : PathEnv) (reply : Builtins.StatefulResponses)
    (c : Config) : Prop :=
  ¬ Acc (ConfigTransition P B σ reply) c

/-- 構成の無限の実行も、各段のラベルと構成を明示した同じ遷移関係で記録する。 -/
def InfiniteConfigExecution (P : Program) (B : Builtins) (σ : PathEnv)
    (reply : Builtins.StatefulResponses) (c : Config) (labels : Nat → Option Event) : Prop :=
  ∃ configs : Nat → Config, configs 0 = c ∧ ∀ n, ConfigStep P B σ reply (configs n) (labels n) (configs (n+1))

/-- 整礎でない構成の実行は、ラベルと構成を持つ無限の実行をちょうど表す。 -/
theorem config_diverges_iff_infinite {P B σ reply c} :
    ConfigDiverges P B σ reply c ↔ ∃ labels, InfiniteConfigExecution P B σ reply c labels := by
  classical
  constructor
  · intro hc
    have next : ∀ x, ConfigDiverges P B σ reply x →
        ∃ label y, ConfigStep P B σ reply x label y ∧ ConfigDiverges P B σ reply y := by
      intro x hx
      apply Classical.byContradiction
      intro h
      apply hx
      refine Acc.intro x ?_
      intro y hstep
      obtain ⟨label, step⟩ := hstep
      apply Classical.byContradiction
      intro hy
      exact h ⟨label, y, step, hy⟩
    let pick (x : {x : Config // ConfigDiverges P B σ reply x}) : {y : Config // ConfigDiverges P B σ reply y} :=
      ⟨Classical.choose (Classical.choose_spec (next x.val x.property)),
        (Classical.choose_spec (Classical.choose_spec (next x.val x.property))).2⟩
    let configs : Nat → {x : Config // ConfigDiverges P B σ reply x} :=
      fun n => Nat.rec ⟨c, hc⟩ (fun _ x => pick x) n
    let labels : Nat → Option Event := fun n => Classical.choose (next (configs n).val (configs n).property)
    refine ⟨labels, fun n => (configs n).val, rfl, ?_⟩
    intro n
    exact (Classical.choose_spec (Classical.choose_spec (next (configs n).val (configs n).property))).1
  · rintro ⟨labels, configs, start, steps⟩ acc
    have impossible : ∀ x, Acc (ConfigTransition P B σ reply) x →
        ∀ (configs : Nat → Config) (labels : Nat → Option Event), configs 0 = x →
          (∀ n, ConfigStep P B σ reply (configs n) (labels n) (configs (n+1))) → False := by
      intro x hx
      induction hx with
      | intro x _ ih =>
        intro configs labels start steps
        have step0 := steps 0
        rw [start] at step0
        exact ih (configs 1) ⟨labels 0, step0⟩ (fun n => configs (n+1)) (fun n => labels (n+1)) rfl
          (fun n => steps (n+1))
    exact impossible c acc configs labels start steps

/-- 応答を読まない位置からの構成の一段は、同じラベルの旧規則の一段に射影され、資源表を保つ。 -/
theorem ConfigStep.ordinary_of_not_reads {P B σ reply s label s' R R'}
    (step : ConfigStep P B σ reply (s, R) label (s', R')) (shape : ¬ s.ReadsReply B) :
    Step P B σ s label s' ∧ R' = R ∧ Event.Ordinary label := by
  cases step with
  | E_Ordinary independent step => exact ⟨step, rfl, step.ordinary_of_independent independent⟩
  | E_InternalPrim view sig internal step => exact ⟨step, rfl, step.ordinary_of_internal view sig internal⟩
  | E_Prim view sig kind _ response => exact ⟨.E_Prim view sig kind response, rfl, trivial⟩
  | E_Err view sig kind _ response => exact ⟨.E_Err view sig kind response, rfl, trivial⟩
  | E_OpPrim view sig kind split found fresh =>
    exact ⟨.E_OpPrim view sig kind split found fresh, rfl, trivial⟩
  | E_Use view => exact ⟨.E_Use view, rfl, trivial⟩
  | E_Resume view saved => exact ⟨.E_Resume view saved, rfl, trivial⟩
  | E_ResumeErr view used => exact ⟨.E_ResumeErr view used, rfl, trivial⟩
  | E_Drop view used => exact ⟨.E_Drop view used, rfl, trivial⟩
  | E_DropRel view saved => exact ⟨.E_DropRel view saved, rfl, trivial⟩
  | E_EscDrop view used => exact ⟨.E_EscDrop view used, rfl, trivial⟩
  | E_EscDropRel view saved => exact ⟨.E_EscDropRel view saved, rfl, trivial⟩
  | E_ErrDrop used => exact ⟨.E_ErrDrop used, rfl, trivial⟩
  | E_ErrDropRel saved => exact ⟨.E_ErrDropRel saved, rfl, trivial⟩
  | E_ExitDrop used => exact ⟨.E_ExitDrop used, rfl, trivial⟩
  | E_ExitDropRel saved => exact ⟨.E_ExitDropRel saved, rfl, trivial⟩
  | E_ResourceClose view sig kind =>
    exact (shape (by simp only [State.ReadsReply, view]; exact ⟨_, sig, .inl kind⟩)).elim
  | E_ResourceCloseErr view sig kind =>
    exact (shape (by simp only [State.ReadsReply, view]; exact ⟨_, sig, .inl kind⟩)).elim
  | E_ResourceRequest view sig kind =>
    exact (shape (by simp only [State.ReadsReply, view]; exact ⟨_, sig, .inr (.inl kind)⟩)).elim
  | E_ResourceRequestErr view sig kind =>
    exact (shape (by simp only [State.ReadsReply, view]; exact ⟨_, sig, .inr (.inl kind)⟩)).elim
  | E_IO view sig kind unhandled =>
    exact (shape (by simp only [State.ReadsReply, view]; exact ⟨_, sig, .inr (.inr ⟨.inl kind, unhandled⟩)⟩)).elim
  | E_IOErr view sig kind unhandled =>
    exact (shape (by simp only [State.ReadsReply, view]; exact ⟨_, sig, .inr (.inr ⟨kind, unhandled⟩)⟩)).elim
  | E_Exit view sig kind unhandled =>
    exact (shape (by simp only [State.ReadsReply, view]; exact ⟨_, sig, .inr (.inr ⟨.inr kind, unhandled⟩)⟩)).elim
  | E_Release view => exact (shape (by simp [State.ReadsReply, view, Cont.NoReleaseHead])).elim
  | E_EscRel view => exact (shape (by simp [State.ReadsReply, view, Cont.NoReleaseHead])).elim
  | E_ErrRel => exact (shape (by simp [State.ReadsReply, Cont.NoReleaseHead])).elim
  | E_ExitRel => exact (shape (by simp [State.ReadsReply, Cont.NoReleaseHead])).elim

/-! ## 閉じた評価で成功した検査の消去 -/

namespace CheckErasure
open RefinementCheck

/-- 検査の組込みは資源関連の正規鍵ではない。 -/
theorem checkName_lookup : ResourceOperation.lookup PublicNames.checkName = none := by
  simp [ResourceOperation.lookup, ResourceOperation.entries, PublicNames.checkName, List.lookup]

/-- 消去する呼出しの状態は、状態付きの応答を読む位置ではない。 -/
theorem call_not_reads {B q k μ t u v} (hq : q.view = call t u v)
    (hs : B.sig PublicNames.checkName = some signature) :
    ¬ (State.run q k μ).ReadsReply B := by
  simp only [State.ReadsReply, hq, call]
  rintro ⟨sg, sig, kinds⟩
  rw [hs] at sig
  cases sig
  simp [signature] at kinds

/-- 同じ値・継続・ストア・資源表のまま、事象のない一段だけを省く。 -/
theorem config_erased_step {P B σ reply q k μ R t u v render}
    (hq : q.view = call t u v)
    (hs : B.sig PublicNames.checkName = some signature)
    (hd : B.delta PublicNames.checkName [t,u] [] [] [v] =
      delta render PublicNames.checkName [t,u] [] [] [v])
    (hv : (Closure.pure (call t u v)).view = call t u v)
    (nt : t.norm = t) (nu : u.norm = u)
    (hc : t.core = u.core) (ha : accepts v u = true) :
    ConfigStep P B σ reply (.run q k μ, R) none (.run (Closure.pure (erase (call t u v))) k μ, R) := by
  rw [erase_check hv nt nu hc ha]
  apply ConfigStep.E_Prim (rs := []) hq hs rfl checkName_lookup
  simpa [Ty.normTys,nt,nu,delta,run_ok hc ha] using hd

/-- 成功した純粋な行の構成の次状態は一意であり、資源表を保つ。応答を読む遷移はない。 -/
theorem config_step_unique {P B σ reply q k μ R t u v render label dest}
    (hq : q.view = call t u v)
    (hs : B.sig PublicNames.checkName = some signature)
    (hd : B.delta PublicNames.checkName [t,u] [] [] [v] =
      delta render PublicNames.checkName [t,u] [] [] [v])
    (hv : (Closure.pure (call t u v)).view = call t u v)
    (nt : t.norm = t) (nu : u.norm = u)
    (hc : t.core = u.core) (ha : accepts v u = true)
    (h : ConfigStep P B σ reply (.run q k μ, R) label dest) :
    label = none ∧ dest = (.run (Closure.pure (erase (call t u v))) k μ, R) := by
  obtain ⟨s', R'⟩ := dest
  obtain ⟨step, rfl, _⟩ := h.ordinary_of_not_reads (call_not_reads hq hs)
  obtain ⟨rfl, rfl⟩ := step_unique hq hs hd hv nt nu hc ha step
  exact ⟨rfl, rfl⟩

/-- 事象のない段も含めた、構成の有限の実行列。 -/
def ConfigExecution (P : Program) (B : Builtins) (σ : PathEnv) (reply : Builtins.StatefulResponses) :
    Config → List (Option Event) → Config → Prop
  | c, [], z => c = z
  | c, label :: labels, z =>
    ∃ dest, ConfigStep P B σ reply c label dest ∧ ConfigExecution P B σ reply dest labels z

/-- 任意の継続と資源表の構成の実行を、事象なしの一段を除いてそのまま保存する。
有限列の残りの順と長さ、事象列、終端の構成（資源表を含む）、無限列が一致する。 -/
theorem config_observations_preserved {P B σ reply q k μ R t u v render}
    (hq : q.view = call t u v)
    (hs : B.sig PublicNames.checkName = some signature)
    (hd : B.delta PublicNames.checkName [t,u] [] [] [v] =
      delta render PublicNames.checkName [t,u] [] [] [v])
    (hv : (Closure.pure (call t u v)).view = call t u v)
    (nt : t.norm = t) (nu : u.norm = u)
    (hc : t.core = u.core) (ha : accepts v u = true) :
    let source : Config := (.run q k μ, R)
    let target : Config := (.run (Closure.pure (erase (call t u v))) k μ, R)
    (∀ labels z, ConfigExecution P B σ reply source (none :: labels) z ↔
      ConfigExecution P B σ reply target labels z) ∧
    (∀ events z, z.state.Final →
      (ConfigSteps P B σ reply source events z ↔ ConfigSteps P B σ reply target events z)) ∧
    (∀ labels, InfiniteConfigExecution P B σ reply source (fun n => match n with
        | 0 => none | n+1 => labels n) ↔ InfiniteConfigExecution P B σ reply target labels) := by
  dsimp only
  have first := config_erased_step (P := P) (σ := σ) (reply := reply) (k := k) (μ := μ) (R := R)
    hq hs hd hv nt nu hc ha
  have unique := fun {label dest} => config_step_unique (P := P) (σ := σ) (reply := reply)
    (k := k) (μ := μ) (R := R) (label := label) (dest := dest) hq hs hd hv nt nu hc ha
  refine ⟨?_,?_,?_⟩
  · intro labels z
    constructor
    · rintro ⟨dest,step,rest⟩
      cases (unique step).2
      exact rest
    · intro rest; exact ⟨_,first,rest⟩
  · intro events z final
    constructor
    · intro run
      cases run with
      | nil =>
        cases k <;> simp_all [Config.state, State.Final, call]
      | cons step rest =>
        obtain ⟨rfl,rfl⟩ := unique step
        exact rest
    · intro rest
      exact ConfigSteps.cons first rest
  · intro labels
    constructor
    · rintro ⟨configs,start,steps⟩
      have zero := steps 0
      rw [start] at zero
      have eq := (unique zero).2
      exact ⟨fun n => configs (n+1),eq,fun n => steps (n+1)⟩
    · rintro ⟨configs,start,steps⟩
      refine ⟨fun n => match n with | 0 => (.run q k μ, R) | n+1 => configs n,rfl,?_⟩
      intro n
      cases n with
      | zero => simpa only [start] using first
      | succ n => exact steps n

end CheckErasure

/-! ## プログラム全体の消去の対応 -/

namespace SafeCheckErasure
open CheckErasure RefinementCheck

/-- 構成の対応。計算の状態は消去の対応を持ち、外部の資源表は等しい。 -/
def ConfigRel (c d : Config) : Prop := StateRel c.state d.state ∧ c.resources = d.resources

/-- 構成の一段を、消去後の一段又は検査の事象なしの省略で対応させる。省略では silentRank が減る。 -/
def ConfigMatches (P : Program) (B : Builtins) (σ : PathEnv) (reply : Builtins.StatefulResponses)
    (c d : Config) (label : Option Event) (c' : Config) : Prop :=
  ∃ d', (ConfigStep (eraseProgram P) B σ reply d label d' ∨
    (label = none ∧ d' = d ∧ silentRank c'.state < silentRank c.state)) ∧ ConfigRel c' d'

/-- 応答を読まない元の段は、旧規則の模倣を同じ資源表の構成の段へ持ち上げる。 -/
private theorem ordinary_matches {P B σ reply s t label s' R} (ha : Agreement B)
    (pure : B.PureResourceFree) (hr : StateRel s t) (step : Step P B σ s label s')
    (ordinary : Event.Ordinary label) :
    ConfigMatches P B σ reply (s, R) (t, R) label (s', R) := by
  obtain ⟨t', hm, rel⟩ := state_step ha hr step
  rcases hm with target | ⟨rfl, rfl, less⟩
  · exact ⟨(t', R), .inl (ConfigStep.of_step pure ordinary target), rel, rfl⟩
  · exact ⟨_, .inr ⟨rfl, rfl, less⟩, rel, rfl⟩

/-- 純粋でない区分の組込みの適用は、消去後も同じ view を持つ。 -/
private theorem view_right {B : Builtins} {q q' b ts es rs ws s} (ha : Agreement B)
    (hq : ClosureRel q q') (view : q.view = .app (.prim b ts es rs) ws)
    (sig : B.sig b = some s) (kind : s.kind ≠ .pure) :
    q'.view = .app (.prim b ts es rs) ws := by
  rcases hq.app view with same | ⟨t, u, v, cap, _, root, _⟩
  · exact same
  · rw [view] at root
    simp only [call] at root
    cases root
    rw [ha.signature] at sig
    cases sig
    exact (kind rfl).elim

/-- 元の継続の先頭の解放の枠は、消去後の継続でも同じ値の解放の枠である。 -/
private theorem release_head {k l v} (h : ContRel (.release v :: k) l) :
    ∃ l', l = .release v :: l' ∧ ContRel k l' := by
  cases h with
  | cons hf hk => cases hf; exact ⟨_, rfl, hk⟩

/-- 消去後の継続の先頭の解放の枠は、元の継続でも同じ値の解放の枠である。 -/
private theorem release_head_right {k l v} (h : ContRel k (.release v :: l)) :
    ∃ k', k = .release v :: k' ∧ ContRel k' l := by
  cases h with
  | cons hf hk => cases hf; exact ⟨_, rfl, hk⟩

/-- 構成の一段の模倣。応答を読む段では、両側が同じ状態付きの応答を読む。 -/
theorem config_state_step {P B σ reply c d label c'} (ha : Agreement B) (pure : B.PureResourceFree)
    (hr : ConfigRel c d) (hs : ConfigStep P B σ reply c label c') :
    ConfigMatches P B σ reply c d label c' := by
  obtain ⟨s, R⟩ := c
  obtain ⟨t, R2⟩ := d
  obtain ⟨hr, same⟩ := hr
  change R = R2 at same
  subst same
  change StateRel s t at hr
  cases hs with
  | E_Ordinary independent step =>
    exact ordinary_matches ha pure hr step (step.ordinary_of_independent independent)
  | E_InternalPrim view sig internal step =>
    exact ordinary_matches ha pure hr step (step.ordinary_of_internal view sig internal)
  | E_Prim view sig kind _ response => exact ordinary_matches ha pure hr (.E_Prim view sig kind response) trivial
  | E_Err view sig kind _ response => exact ordinary_matches ha pure hr (.E_Err view sig kind response) trivial
  | E_OpPrim view sig kind split found fresh =>
    exact ordinary_matches ha pure hr (.E_OpPrim view sig kind split found fresh) trivial
  | E_Use view => exact ordinary_matches ha pure hr (.E_Use view) trivial
  | E_Resume view saved => exact ordinary_matches ha pure hr (.E_Resume view saved) trivial
  | E_ResumeErr view used => exact ordinary_matches ha pure hr (.E_ResumeErr view used) trivial
  | E_Drop view used => exact ordinary_matches ha pure hr (.E_Drop view used) trivial
  | E_DropRel view saved => exact ordinary_matches ha pure hr (.E_DropRel view saved) trivial
  | E_EscDrop view used => exact ordinary_matches ha pure hr (.E_EscDrop view used) trivial
  | E_EscDropRel view saved => exact ordinary_matches ha pure hr (.E_EscDropRel view saved) trivial
  | E_ErrDrop used => exact ordinary_matches ha pure hr (.E_ErrDrop used) trivial
  | E_ErrDropRel saved => exact ordinary_matches ha pure hr (.E_ErrDropRel saved) trivial
  | E_ExitDrop used => exact ordinary_matches ha pure hr (.E_ExitDrop used) trivial
  | E_ExitDropRel saved => exact ordinary_matches ha pure hr (.E_ExitDropRel saved) trivial
  | E_ResourceClose view sig kind key response =>
    cases hr with
    | run hq hk hm =>
      exact ⟨_, .inl (.E_ResourceClose (view_right ha hq view sig (by simp [kind])) sig kind key response),
        .run (.refl _) hk hm, rfl⟩
  | E_ResourceCloseErr view sig kind key response =>
    cases hr with
    | run hq hk hm =>
      exact ⟨_, .inl (.E_ResourceCloseErr (view_right ha hq view sig (by simp [kind])) sig kind key response),
        .error hk hm, rfl⟩
  | E_ResourceRequest view sig kind key response =>
    cases hr with
    | run hq hk hm =>
      exact ⟨_, .inl (.E_ResourceRequest (view_right ha hq view sig (by simp [kind])) sig kind key response),
        .run (.refl _) hk hm, rfl⟩
  | E_ResourceRequestErr view sig kind key response =>
    cases hr with
    | run hq hk hm =>
      exact ⟨_, .inl (.E_ResourceRequestErr (view_right ha hq view sig (by simp [kind])) sig kind key response),
        .error hk hm, rfl⟩
  | E_IO view sig kind unhandled response =>
    cases hr with
    | run hq hk hm =>
      exact ⟨_, .inl (.E_IO (view_right ha hq view sig (by simp [kind])) sig kind (hk.noHandler unhandled) response),
        .run (.refl _) hk hm, rfl⟩
  | E_IOErr view sig kind unhandled response =>
    cases hr with
    | run hq hk hm =>
      exact ⟨_, .inl (.E_IOErr (view_right ha hq view sig (by rcases kind with h | h <;> simp [h])) sig kind
        (hk.noHandler unhandled) response),
        .error hk hm, rfl⟩
  | E_Exit view sig kind unhandled response =>
    cases hr with
    | run hq hk hm =>
      exact ⟨_, .inl (.E_Exit (view_right ha hq view sig (by simp [kind])) sig kind (hk.noHandler unhandled) response),
        .exit hk hm, rfl⟩
  | @E_Release q w v k μ _ out R' view response =>
    cases hr with
    | run hq hk hm =>
      obtain ⟨l, rfl, rest⟩ := release_head hk
      have view' := (view ▸ hq.view).ret_inv
      refine ⟨_, .inl (.E_Release view' response), ?_, rfl⟩
      rcases out with (_ | _) | _ | _
      · exact .run (.refl _) rest hm
      · exact .error rest hm
      · exact .run (.refl _) rest hm
      · exact .error rest hm
  | @E_EscRel q w v k μ _ out R' view response =>
    cases hr with
    | run hq hk hm =>
      obtain ⟨l, rfl, rest⟩ := release_head hk
      have view' := (view ▸ hq.view).escape_inv
      refine ⟨_, .inl (.E_EscRel view' response), ?_, rfl⟩
      rcases out with (_ | _) | _ | _
      · exact .run (.refl _) rest hm
      · exact .error rest hm
      · exact .run (.refl _) rest hm
      · exact .error rest hm
  | @E_ErrRel rs v k μ _ out R' response =>
    cases hr with
    | error hk hm =>
      obtain ⟨l, rfl, rest⟩ := release_head hk
      refine ⟨_, .inl (.E_ErrRel response), ?_, rfl⟩
      rcases out with (_ | _) | _ | _ <;> exact .error rest hm
  | @E_ExitRel n rs v k μ _ out R' response =>
    cases hr with
    | exit hk hm =>
      obtain ⟨l, rfl, rest⟩ := release_head hk
      refine ⟨_, .inl (.E_ExitRel response), ?_, rfl⟩
      rcases out with (_ | _) | _ | _ <;> exact .exit rest hm

/-- 構成の模倣を、同じ事象列の有限列へ持ち上げる。終点の資源表も一致する。 -/
theorem config_finite_forward {P B σ reply c d evs z} (ha : Agreement B) (pure : B.PureResourceFree)
    (hr : ConfigRel c d) (hs : ConfigSteps P B σ reply c evs z) :
    ∃ z', ConfigSteps (eraseProgram P) B σ reply d evs z' ∧ ConfigRel z z' := by
  induction hs generalizing d with
  | nil => exact ⟨_, .nil, hr⟩
  | cons step _ ih =>
    obtain ⟨d', hm, hr'⟩ := config_state_step ha pure hr step
    obtain ⟨z', hrest, hz⟩ := ih hr'
    rcases hm with hstep | ⟨rfl, rfl, _⟩
    · exact ⟨_, .cons hstep hrest, hz⟩
    · exact ⟨_, hrest, hz⟩

/-- 計算の実行でない状態の消去後の一段には、元の一段がある。 -/
private theorem nonrun_reflect {P B σ s t label t'} (hr : StateRel s t)
    (notRun : ¬ ∃ q k μ, t = .run q k μ) (hs : Step (eraseProgram P) B σ t label t') :
    ∃ s', Step P B σ s label s' ∧ StateRel s' t' := by
  cases hr with
  | run => exact (notRun ⟨_, _, _, rfl⟩).elim
  | matchRun harms hk hm =>
    cases hs with
    | E_MatchSkip hg halt =>
      obtain ⟨guard,body,hg',_,_⟩ := harms.get_right hg
      exact ⟨_,(.E_MatchSkip hg' halt),.matchRun harms hk hm⟩
    | E_MatchBody hg halt =>
      obtain ⟨guard,body,hg',hb,hguard⟩ := harms.get_right hg
      cases hguard
      exact ⟨_,(.E_MatchBody hg' halt),.run (.code hb) hk hm⟩
    | E_MatchGuard hg halt =>
      obtain ⟨guard,body,hg',hb,hguard⟩ := harms.get_right hg
      cases hguard with
      | some hc => exact ⟨_,(.E_MatchGuard hg' halt),
          .run (.code hc) (.cons (.guardF harms (.code hb)) hk) hm⟩
  | error hk hm =>
    cases hs with
    | E_ErrPopGuard => cases hk with
      | cons hf hk => cases hf; exact ⟨_,.E_ErrPopGuard,.error hk hm⟩
    | E_ErrPopLet => cases hk with
      | cons hf hk => cases hf; exact ⟨_,.E_ErrPopLet,.error hk hm⟩
    | E_ErrPopMark => cases hk with
      | cons hf hk => cases hf; exact ⟨_,.E_ErrPopMark,.error hk hm⟩
    | E_ErrPopUpdate => cases hk with
      | cons hf hk => cases hf; exact ⟨_,.E_ErrPopUpdate,.error hk hm⟩
    | E_ErrPopHandle => cases hk with
      | cons hf hk => cases hf; exact ⟨_,.E_ErrPopHandle,.error hk hm⟩
    | E_ErrRel h => cases hk with
      | cons hf hk => cases hf; exact ⟨_,(.E_ErrRel h),.error hk hm⟩
    | E_ErrRelErr h => cases hk with
      | cons hf hk => cases hf; exact ⟨_,(.E_ErrRelErr h),.error hk hm⟩
    | E_ErrDrop cell =>
      obtain ⟨c,hcell,hc⟩ := hm.some_right cell
      cases hc
      cases hk with
      | cons hf hk => cases hf; exact ⟨_,(.E_ErrDrop hcell),.error hk hm⟩
    | E_ErrDropRel cell =>
      obtain ⟨c,hcell,hc⟩ := hm.some_right cell
      cases hc with
      | cont hc => cases hk with
        | cons hf hk => cases hf; exact ⟨_,(.E_ErrDropRel hcell),.error (hc.releases.append hk) (hm.set .used)⟩
  | exit hk hm =>
    cases hs with
    | E_ExitPopGuard => cases hk with
      | cons hf hk => cases hf; exact ⟨_,.E_ExitPopGuard,.exit hk hm⟩
    | E_ExitPopLet => cases hk with
      | cons hf hk => cases hf; exact ⟨_,.E_ExitPopLet,.exit hk hm⟩
    | E_ExitPopMark => cases hk with
      | cons hf hk => cases hf; exact ⟨_,.E_ExitPopMark,.exit hk hm⟩
    | E_ExitPopUpdate => cases hk with
      | cons hf hk => cases hf; exact ⟨_,.E_ExitPopUpdate,.exit hk hm⟩
    | E_ExitPopHandle => cases hk with
      | cons hf hk => cases hf; exact ⟨_,.E_ExitPopHandle,.exit hk hm⟩
    | E_ExitRel h => cases hk with
      | cons hf hk => cases hf; exact ⟨_,(.E_ExitRel h),.exit hk hm⟩
    | E_ExitRelErr h => cases hk with
      | cons hf hk => cases hf; exact ⟨_,(.E_ExitRelErr h),.exit hk hm⟩
    | E_ExitDrop cell =>
      obtain ⟨c,hcell,hc⟩ := hm.some_right cell
      cases hc
      cases hk with
      | cons hf hk => cases hf; exact ⟨_,(.E_ExitDrop hcell),.exit hk hm⟩
    | E_ExitDropRel cell =>
      obtain ⟨c,hcell,hc⟩ := hm.some_right cell
      cases hc with
      | cont hc => cases hk with
        | cons hf hk => cases hf; exact ⟨_,(.E_ExitDropRel hcell),.exit (hc.releases.append hk) (hm.set .used)⟩

/-- 消去後の構成の一段を、同じ事象列を持つ元の構成の有限列へ戻す。元の列は少なくとも一段を持つ。 -/
theorem config_state_reflect {P B σ reply c d label d'} (ha : Agreement B) (pure : B.PureResourceFree)
    (hr : ConfigRel c d) (hs : ConfigStep (eraseProgram P) B σ reply d label d') :
    ∃ c', ConfigSteps P B σ reply c label.toList c' ∧ ConfigDescends P B σ reply c' c ∧
      ConfigRel c' d' := by
  classical
  obtain ⟨s, R⟩ := c
  obtain ⟨t, R2⟩ := d
  obtain ⟨hr, same⟩ := hr
  change R = R2 at same
  subst same
  change StateRel s t at hr
  have core : ∀ {t' : State}, Step (eraseProgram P) B σ t label t' → Event.Ordinary label →
      ∃ c', ConfigSteps P B σ reply (s, R) label.toList c' ∧ ConfigDescends P B σ reply c' (s, R) ∧
        ConfigRel c' (t', R) := by
    intro t' step ordinary
    cases hr with
    | @run q q' k k' μ μ' hq hk hm =>
      by_cases root : ∃ t u v cap, Site t u v ∧ q.view = call t u v ∧ q' = .mk cap (.ret (ok u v))
      · obtain ⟨t, u, x, cap, site, hview, rfl⟩ := root
        have first := config_erased_step (P := P) (σ := σ) (reply := reply) (k := k) (μ := μ) (R := R)
          hview ha.signature (ha.delta t u x) (site.stable.view Capture.empty).1
          site.normalSource site.normalExpected site.core site.accepts
        rw [erase_check (site.stable.view Capture.empty).1 site.normalSource site.normalExpected
          site.core site.accepts] at first
        have hready : RootReady (Closure.pure (.ret (ok u x))) (.mk cap (.ret (ok u x))) := by
          rintro ⟨t', u', v', cap', _, hv, _⟩
          simp [Closure.pure, Closure.view, Closure.code, Closure.capture, call] at hv
        obtain ⟨source, hstep, hrel⟩ := run_reflect_core (.returned site.result_static) hk hm hready step
        have second := ConfigStep.of_step (reply := reply) (R := R) pure ordinary hstep
        exact ⟨(source, R), .cons first (ConfigSteps.single second), .more first (.one second), hrel, rfl⟩
      · obtain ⟨source, hstep, hrel⟩ := run_reflect_core hq hk hm root step
        have second := ConfigStep.of_step (reply := reply) (R := R) pure ordinary hstep
        exact ⟨(source, R), ConfigSteps.single second, .one second, hrel, rfl⟩
    | matchRun harms hk hm =>
      obtain ⟨source, hstep, hrel⟩ :=
        nonrun_reflect (.matchRun harms hk hm) (by rintro ⟨_, _, _, h⟩; cases h) step
      have second := ConfigStep.of_step (reply := reply) (R := R) pure ordinary hstep
      exact ⟨(source, R), ConfigSteps.single second, .one second, hrel, rfl⟩
    | error hk hm =>
      obtain ⟨source, hstep, hrel⟩ := nonrun_reflect (.error hk hm) (by rintro ⟨_, _, _, h⟩; cases h) step
      have second := ConfigStep.of_step (reply := reply) (R := R) pure ordinary hstep
      exact ⟨(source, R), ConfigSteps.single second, .one second, hrel, rfl⟩
    | exit hk hm =>
      obtain ⟨source, hstep, hrel⟩ := nonrun_reflect (.exit hk hm) (by rintro ⟨_, _, _, h⟩; cases h) step
      have second := ConfigStep.of_step (reply := reply) (R := R) pure ordinary hstep
      exact ⟨(source, R), ConfigSteps.single second, .one second, hrel, rfl⟩
  cases hs with
  | E_Ordinary independent step => exact core step (step.ordinary_of_independent independent)
  | E_InternalPrim view sig internal step => exact core step (step.ordinary_of_internal view sig internal)
  | E_Prim view sig kind _ response => exact core (.E_Prim view sig kind response) trivial
  | E_Err view sig kind _ response => exact core (.E_Err view sig kind response) trivial
  | E_OpPrim view sig kind split found fresh => exact core (.E_OpPrim view sig kind split found fresh) trivial
  | E_Use view => exact core (.E_Use view) trivial
  | E_Resume view saved => exact core (.E_Resume view saved) trivial
  | E_ResumeErr view used => exact core (.E_ResumeErr view used) trivial
  | E_Drop view used => exact core (.E_Drop view used) trivial
  | E_DropRel view saved => exact core (.E_DropRel view saved) trivial
  | E_EscDrop view used => exact core (.E_EscDrop view used) trivial
  | E_EscDropRel view saved => exact core (.E_EscDropRel view saved) trivial
  | E_ErrDrop used => exact core (.E_ErrDrop used) trivial
  | E_ErrDropRel saved => exact core (.E_ErrDropRel saved) trivial
  | E_ExitDrop used => exact core (.E_ExitDrop used) trivial
  | E_ExitDropRel saved => exact core (.E_ExitDropRel saved) trivial
  | E_ResourceClose view sig kind key response =>
    cases hr with
    | @run q _ k _ μ _ hq hk hm =>
      have step := ConfigStep.E_ResourceClose (P := P) (σ := σ) (k := k) (μ := μ)
        (view ▸ hq.view).app_right sig kind key response
      exact ⟨_, ConfigSteps.single step, .one step, .run (.refl _) hk hm, rfl⟩
  | E_ResourceCloseErr view sig kind key response =>
    cases hr with
    | @run q _ k _ μ _ hq hk hm =>
      have step := ConfigStep.E_ResourceCloseErr (P := P) (σ := σ) (k := k) (μ := μ)
        (view ▸ hq.view).app_right sig kind key response
      exact ⟨_, ConfigSteps.single step, .one step, .error hk hm, rfl⟩
  | E_ResourceRequest view sig kind key response =>
    cases hr with
    | @run q _ k _ μ _ hq hk hm =>
      have step := ConfigStep.E_ResourceRequest (P := P) (σ := σ) (k := k) (μ := μ)
        (view ▸ hq.view).app_right sig kind key response
      exact ⟨_, ConfigSteps.single step, .one step, .run (.refl _) hk hm, rfl⟩
  | E_ResourceRequestErr view sig kind key response =>
    cases hr with
    | @run q _ k _ μ _ hq hk hm =>
      have step := ConfigStep.E_ResourceRequestErr (P := P) (σ := σ) (k := k) (μ := μ)
        (view ▸ hq.view).app_right sig kind key response
      exact ⟨_, ConfigSteps.single step, .one step, .error hk hm, rfl⟩
  | E_IO view sig kind unhandled response =>
    cases hr with
    | @run q _ k _ μ _ hq hk hm =>
      have step := ConfigStep.E_IO (P := P) (σ := σ) (k := k) (μ := μ)
        (view ▸ hq.view).app_right sig kind (hk.noHandler_right unhandled) response
      exact ⟨_, ConfigSteps.single step, .one step, .run (.refl _) hk hm, rfl⟩
  | E_IOErr view sig kind unhandled response =>
    cases hr with
    | @run q _ k _ μ _ hq hk hm =>
      have step := ConfigStep.E_IOErr (P := P) (σ := σ) (k := k) (μ := μ)
        (view ▸ hq.view).app_right sig kind (hk.noHandler_right unhandled) response
      exact ⟨_, ConfigSteps.single step, .one step, .error hk hm, rfl⟩
  | E_Exit view sig kind unhandled response =>
    cases hr with
    | @run q _ k _ μ _ hq hk hm =>
      have step := ConfigStep.E_Exit (P := P) (σ := σ) (k := k) (μ := μ)
        (view ▸ hq.view).app_right sig kind (hk.noHandler_right unhandled) response
      exact ⟨_, ConfigSteps.single step, .one step, .exit hk hm, rfl⟩
  | @E_Release q' w v l μ' _ out R' view response =>
    cases hr with
    | @run q _ k _ μ _ hq hk hm =>
      obtain ⟨k', rfl, rest⟩ := release_head_right hk
      by_cases root : ∃ t u v cap, Site t u v ∧ q.view = call t u v ∧ q' = .mk cap (.ret (ok u v))
      · obtain ⟨t, u, x, cap, site, hview, rfl⟩ := root
        have first := config_erased_step (P := P) (σ := σ) (reply := reply) (k := .release v :: k') (μ := μ)
          (R := R) hview ha.signature (ha.delta t u x) (site.stable.view Capture.empty).1
          site.normalSource site.normalExpected site.core site.accepts
        rw [erase_check (site.stable.view Capture.empty).1 site.normalSource site.normalExpected
          site.core site.accepts] at first
        have same : ok u x = w := by
          simpa [Closure.view, Closure.code, Closure.capture, site.result_static] using view
        subst same
        have readyView : (Closure.pure (.ret (ok u x))).view = .ret (ok u x) := by
          simp [Closure.pure, Closure.view, Closure.code, Closure.capture, site.result_static]
        have second := ConfigStep.E_Release (P := P) (B := B) (σ := σ) (k := k') (μ := μ) readyView response
        refine ⟨_, ConfigSteps.cons first (ConfigSteps.single second), .more first (.one second), ?_, rfl⟩
        rcases out with (_ | _) | _ | _
        · exact .run (.refl _) rest hm
        · exact .error rest hm
        · exact .run (.refl _) rest hm
        · exact .error rest hm
      · have step := ConfigStep.E_Release (P := P) (B := B) (σ := σ) (k := k') (μ := μ) (hq.ret_right root view) response
        refine ⟨_, ConfigSteps.single step, .one step, ?_, rfl⟩
        rcases out with (_ | _) | _ | _
        · exact .run (.refl _) rest hm
        · exact .error rest hm
        · exact .run (.refl _) rest hm
        · exact .error rest hm
  | @E_EscRel q' w v l μ' _ out R' view response =>
    cases hr with
    | @run q _ k _ μ _ hq hk hm =>
      obtain ⟨k', rfl, rest⟩ := release_head_right hk
      have step := ConfigStep.E_EscRel (P := P) (B := B) (σ := σ) (k := k') (μ := μ)
        (view ▸ hq.view).escape_right response
      refine ⟨_, ConfigSteps.single step, .one step, ?_, rfl⟩
      rcases out with (_ | _) | _ | _
      · exact .run (.refl _) rest hm
      · exact .error rest hm
      · exact .run (.refl _) rest hm
      · exact .error rest hm
  | @E_ErrRel rs v l μ' _ out R' response =>
    cases hr with
    | @error _ k _ μ _ hk hm =>
      obtain ⟨k', rfl, rest⟩ := release_head_right hk
      have step := ConfigStep.E_ErrRel (P := P) (B := B) (σ := σ) (rs := rs) (k := k') (μ := μ) response
      refine ⟨_, ConfigSteps.single step, .one step, ?_, rfl⟩
      rcases out with (_ | _) | _ | _ <;> exact .error rest hm
  | @E_ExitRel n rs v l μ' _ out R' response =>
    cases hr with
    | @exit _ _ k _ μ _ hk hm =>
      obtain ⟨k', rfl, rest⟩ := release_head_right hk
      have step := ConfigStep.E_ExitRel (P := P) (B := B) (σ := σ) (n := n) (rs := rs) (k := k') (μ := μ) response
      refine ⟨_, ConfigSteps.single step, .one step, ?_, rfl⟩
      rcases out with (_ | _) | _ | _ <;> exact .exit rest hm

/-- 消去後の任意の構成の有限列を、同じ事象列を持つ元の構成の有限列へ戻す。 -/
theorem config_finite_backward {P B σ reply c d evs z} (ha : Agreement B) (pure : B.PureResourceFree)
    (hr : ConfigRel c d) (hs : ConfigSteps (eraseProgram P) B σ reply d evs z) :
    ∃ z', ConfigSteps P B σ reply c evs z' ∧ ConfigRel z' z := by
  induction hs generalizing c with
  | nil => exact ⟨_, .nil, hr⟩
  | cons step _ ih =>
    obtain ⟨c', hsteps, _, hr'⟩ := config_state_reflect ha pure hr step
    obtain ⟨z', hrest, hz⟩ := ih hr'
    exact ⟨z', ConfigSteps.append hsteps hrest, hz⟩

/-- 元の構成の終端の観測は、対応する消去後の構成でも同じである。 -/
theorem config_terminal_forward {c d obs} (h : ConfigRel c d) (ho : terminal c.state = some obs) :
    terminal d.state = some obs :=
  terminal_forward h.1 ho

/-- 消去後の終端へ対応する元の構成は、高々根の検査一段で同じ終端観測と資源表を持つ。 -/
theorem config_terminal_backward {P B σ reply c d obs} (ha : Agreement B) (pure : B.PureResourceFree)
    (h : ConfigRel c d) (ho : terminal d.state = some obs) :
    ∃ z, ConfigSteps P B σ reply c [] z ∧ terminal z.state = some obs ∧ z.resources = c.resources := by
  obtain ⟨z, steps, hz⟩ := terminal_backward (P := P) (σ := σ) ha h.1 ho
  exact ⟨(z, c.resources), ConfigSteps.of_steps pure (by simp) steps, hz, rfl⟩

/-- 有限の事象列、終端の値・失敗 payload・終了の観測、終端の資源表が、両方向で一致する。 -/
theorem config_observations_preserved {P B σ reply c d} (ha : Agreement B) (pure : B.PureResourceFree)
    (hr : ConfigRel c d) :
    ∀ evs obs R,
      (∃ z, ConfigSteps P B σ reply c evs z ∧ terminal z.state = some obs ∧ z.resources = R) ↔
      (∃ z, ConfigSteps (eraseProgram P) B σ reply d evs z ∧ terminal z.state = some obs ∧
        z.resources = R) := by
  intro evs obs R
  constructor
  · rintro ⟨z, hs, ho, hR⟩
    obtain ⟨z', ht, hrel⟩ := config_finite_forward ha pure hr hs
    exact ⟨z', ht, config_terminal_forward hrel ho, hrel.2.symm.trans hR⟩
  · rintro ⟨z, hs, ho, hR⟩
    obtain ⟨z', ht, hrel⟩ := config_finite_backward ha pure hr hs
    obtain ⟨z'', hfinal, hobs, hres⟩ := config_terminal_backward ha pure hrel ho
    exact ⟨z'', by simpa only [List.append_nil] using ConfigSteps.append ht hfinal, hobs,
      hres.trans (hrel.2.trans hR)⟩

/-- 同じ事象列が要求する効果の被覆と、終端の観測・資源表を、同じ効果の下で比較する。 -/
theorem config_effects_preserved {P B σ reply c d} (ha : Agreement B) (pure : B.PureResourceFree)
    (hr : ConfigRel c d) (Γ : Ctx) (Φ : List Pred) (ε : Eff) (events : List Event)
    (obs : TerminalObservation) (R : ResourceState) :
    (∃ z, ConfigSteps P B σ reply c events z ∧ terminal z.state = some obs ∧ z.resources = R ∧
      ∀ ev ∈ events, Event.Covered B Γ Φ ε ev) ↔
      (∃ z, ConfigSteps (eraseProgram P) B σ reply d events z ∧ terminal z.state = some obs ∧
        z.resources = R ∧ ∀ ev ∈ events, Event.Covered B Γ Φ ε ev) := by
  constructor
  · rintro ⟨z, hs, ho, hR, he⟩
    obtain ⟨z', ht, hobs, hR'⟩ := (config_observations_preserved ha pure hr events obs R).mp ⟨z, hs, ho, hR⟩
    exact ⟨z', ht, hobs, hR', he⟩
  · rintro ⟨z, hs, ho, hR, he⟩
    obtain ⟨z', ht, hobs, hR'⟩ := (config_observations_preserved ha pure hr events obs R).mpr ⟨z, hs, ho, hR⟩
    exact ⟨z', ht, hobs, hR', he⟩

/-- 元の構成の実行の全選択が有限なら、消去後の構成の実行の全選択も有限である。 -/
theorem config_termination_forward {P B σ reply c d} (ha : Agreement B) (pure : B.PureResourceFree)
    (hr : ConfigRel c d) (ht : Acc (ConfigTransition P B σ reply) c) :
    Acc (ConfigTransition (eraseProgram P) B σ reply) d := by
  have hnonempty := config_descends_accessible ht
  induction hnonempty generalizing d with
  | intro c _ ih =>
    refine Acc.intro d ?_
    intro d' hstep
    obtain ⟨label, step⟩ := hstep
    obtain ⟨c', _, nonempty, hrel⟩ := config_state_reflect ha pure hr step
    exact ih _ nonempty hrel (nonempty.acc ht)

/-- 消去後の構成の実行の全選択が有限なら、元の構成の実行の全選択も有限である。
省略の段は silentRank を減らす。 -/
theorem config_termination_backward {P B σ reply c d} (ha : Agreement B) (pure : B.PureResourceFree)
    (hr : ConfigRel c d) (ht : Acc (ConfigTransition (eraseProgram P) B σ reply) d) :
    Acc (ConfigTransition P B σ reply) c := by
  induction ht generalizing c with
  | intro d _ ih =>
    have inner : ∀ n c, silentRank (Config.state c) = n → ConfigRel c d →
        Acc (ConfigTransition P B σ reply) c := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n hn =>
        intro c he hr
        refine Acc.intro c ?_
        intro c' hstep
        obtain ⟨label, step⟩ := hstep
        obtain ⟨d', hm, hrel⟩ := config_state_step ha pure hr step
        rcases hm with matched | ⟨_, rfl, less⟩
        · exact ih _ ⟨_, matched⟩ hrel
        · exact hn (silentRank (Config.state c')) (by simpa only [he] using less) c' rfl hrel
    exact inner (silentRank (Config.state c)) c rfl hr

/-- 構成の実行の停止と非停止の保存。 -/
theorem config_divergence_preserved {P B σ reply c d} (ha : Agreement B) (pure : B.PureResourceFree)
    (hr : ConfigRel c d) :
    ConfigDiverges P B σ reply c ↔ ConfigDiverges (eraseProgram P) B σ reply d :=
  not_congr ⟨config_termination_forward ha pure hr, config_termination_backward ha pure hr⟩

/-- 構成の無限の実行が存在することは、消去の前後で一致する。 -/
theorem config_infinite_preserved {P B σ reply c d} (ha : Agreement B) (pure : B.PureResourceFree)
    (hr : ConfigRel c d) :
    (∃ labels, InfiniteConfigExecution P B σ reply c labels) ↔
      (∃ labels, InfiniteConfigExecution (eraseProgram P) B σ reply d labels) := by
  rw [← config_diverges_iff_infinite, ← config_diverges_iff_infinite]
  exact config_divergence_preserved ha pure hr

/-- 任意の有限の事象列の後に非停止を選べることも、資源表を含めて両方向に保存する。 -/
theorem config_diverging_prefixes_preserved {P B σ reply c d} (ha : Agreement B)
    (pure : B.PureResourceFree) (hr : ConfigRel c d) (evs : List Event) :
    (∃ z, ConfigSteps P B σ reply c evs z ∧ ConfigDiverges P B σ reply z) ↔
      (∃ z, ConfigSteps (eraseProgram P) B σ reply d evs z ∧ ConfigDiverges (eraseProgram P) B σ reply z) := by
  constructor
  · rintro ⟨z, hs, hd⟩
    obtain ⟨z', ht, hrel⟩ := config_finite_forward ha pure hr hs
    exact ⟨z', ht, (config_divergence_preserved ha pure hrel).mp hd⟩
  · rintro ⟨z, hs, hd⟩
    obtain ⟨z', ht, hrel⟩ := config_finite_backward ha pure hr hs
    exact ⟨z', ht, (config_divergence_preserved ha pure hrel).mpr hd⟩

/-- 開始の構成の対応。プログラム全体と main の消去で、同じ資源表から始める。 -/
theorem config_initial_relation (main : Comp) (R : ResourceState) :
    ConfigRel (.run (Closure.pure main) [] Store.empty, R)
      (.run (Closure.pure (erase main)) [] Store.empty, R) :=
  ⟨.run (.code (erase_code main)) .nil (.refl _), rfl⟩

end SafeCheckErasure

end
end Benitoite.Release.Refinement
