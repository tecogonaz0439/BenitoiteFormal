import Benitoite.Release.Refinement.Surface.ScopeConnection
import Benitoite.Release.Refinement.SafeCheckConfig

/-! # 範囲の接続の構成への持ち上げ

局所解析の評価関係が返す値と、受理した出現の範囲の事実は、実行の状態を読まない。
資源表を伴う構成でも、純粋な組込みの検査の呼出しは資源表を保つ一段で同じ δ の値へ進み、
その状態からの構成の一段はこの一段だけである。したがって、到達した値について
`scope_check_core` が与える範囲の事実は、構成の実行でもそのまま成り立つ
（設計書 01-12「Release frames and runtime-error continuations: `with`」）。 -/
namespace Benitoite.Release.Refinement.Surface.ScopeSound
noncomputable section

open Benitoite.Scope.Inference
open ScopeState ScopeLower ScopeAccept
open Benitoite.Scope.Domain (Range Target)

private theorem fixed_map_inj {left right : List RangeExpr} :
    List.map RangeIx.fixed left = List.map RangeIx.fixed right ↔ left = right :=
  List.map_inj_right (fun _ _ h => RangeIx.fixed.inj h)

/-- 純粋な組込みの呼出しの状態からの構成の一段は、資源表を保つ δ の一段だけである。 -/
theorem config_pure_step_unique {P : Refinement.Program} {B : Builtins} {σ : PathEnv}
    {reply : Builtins.StatefulResponses} {q : Closure} {K : Cont} {μ : Store} {R : ResourceState}
    {b : PrimName} {ts : List Ty} {es : List Eff} {rs : List RangeExpr} {ws : List Refinement.Val}
    {s : PrimSig} {v : Refinement.Val} {label : Option Event} {dest : Config}
    (hq : q.view = .app (.prim b ts es (List.map RangeIx.fixed rs)) ws)
    (hs : B.sig b = some s) (hpure : s.kind = .pure)
    (hδ : B.delta b (Ty.normTys ts) (es.map Eff.norm) rs ws = some (.val v))
    (step : ConfigStep P B σ reply (.run q K μ, R) label dest) :
    label = none ∧ dest = (.run (Closure.pure (.ret v)) K μ, R) := by
  have notReads : ¬ (State.run q K μ).ReadsReply B := by
    simp only [State.ReadsReply, hq]
    rintro ⟨sg, sig, kinds⟩
    rw [hs] at sig
    cases sig
    simp [hpure] at kinds
  obtain ⟨s', R'⟩ := dest
  obtain ⟨old, rfl, _⟩ := step.ordinary_of_not_reads notReads
  cases old with
  | E_AtOk code => simp [Closure.view, code] at hq
  | E_AtError code => simp [Closure.view, code] at hq
  | E_AtPrepareError code => simp [Closure.view, code] at hq
  | _ => simp_all [fixed_map_inj, closeVal]

/-- 同じ R の接続の構成の形。Scope の規則の実行が本番の δ なら、局所解析の評価関係が返す値は、
同じ範囲の列を持つ核の組込みの呼出しが、資源表を保つ構成の一段で返す値と同じである。
この状態からの構成の一段はほかにない。 -/
theorem evalScope_config_step {T : ScopeTable Refinement.Val} {k : Key} {rule : ScopeRule Refinement.Val}
    (hrule : T.ruleAt k = some rule) {B : Builtins} {b : PrimName} {ts : List Ty} {es : List Eff}
    (hrun : rule.run = deltaRunAt B b ts es) {rs : List Range} {vs : List Refinement.Val} {v : Refinement.Val}
    (hev : EvalScope T k rs vs v) {s : PrimSig} (hs : B.sig b = some s) (hpure : s.kind = .pure)
    (pure : B.PureResourceFree) (P : Benitoite.Release.Refinement.Program) (σ : PathEnv)
    (reply : Builtins.StatefulResponses) {q : Closure}
    (hq : q.view = .app (.prim b ts es (fixedRanges rs)) vs) (K : Cont) (μ : Store) (R : ResourceState) :
    ConfigStep P B σ reply (.run q K μ, R) none (.run (Closure.pure (.ret v)) K μ, R) ∧
      ∀ label dest, ConfigStep P B σ reply (.run q K μ, R) label dest →
        label = none ∧ dest = (.run (Closure.pure (.ret v)) K μ, R) := by
  have hq' : q.view = .app (.prim b ts es (List.map RangeIx.fixed (rs.map .absolute))) vs := by
    rw [hq]
    simp [fixedRanges, List.map_map, Function.comp_def]
  have hδ : B.delta b (Ty.normTys ts) (es.map Eff.norm) (rs.map .absolute) vs = some (.val v) :=
    deltaRunAt_eq_some.mp (hrun ▸ evalScope_run hrule hev)
  exact ⟨ConfigStep.of_step pure trivial (evalScope_core_step hrule hrun hev hs hpure P σ hq K μ),
    fun _ _ step => config_pure_step_unique hq' hs hpure hδ step⟩

/-- 接続定理の構成の形（検査の成功値、資源表を伴う核の実行の形）。`scope_check_core` と同じ前提で、
検査の呼出しは資源表を保つ一段で δ の値 v へ進み、その状態からの構成の一段はほかにない。
v が `Ok(w)` なら、w は対象 t を保持し、t は推論した範囲 R に属し、rs の位置 0 の範囲 S は R を覆い、
t は S に属する。範囲の事実は資源表に依らない。 -/
theorem scope_check_config {ok : ConName} {pattern : String → Option Range} {T : ScopeTable Refinement.Val}
    {L : Limits} {key : Key} {scope : Interval.BindingScope} {body : Block}
    (hT : TableSound (models ok pattern) T) {k : Key} {b : PrimName} {ts : List Ty} {es : List Eff}
    {rs : List Range} {labels positions} {args : Exprs}
    (hacc : OccurrenceAccepted ok T L key scope body k
      (.call (.primName b ts es (fixedRanges rs)) labels positions args))
    {env env' : Locals} (hreach : ReachBlock T key env body k env')
    {vals vs : List Refinement.Val} (hargs : ArgEvals T env' (argsKey k (.primName b ts es (fixedRanges rs))) args vals)
    (hord : contractOrder positions vals = some vs) {B : Builtins} {Csp : CheckSpec}
    (hrule : T.ruleAt k = some (checkRule Csp (deltaRunAt B b ts es))) {v : Refinement.Val}
    (hδ : B.delta b (Ty.normTys ts) (es.map Eff.norm) (rs.map .absolute) vs = some (.val v))
    {s : PrimSig} (hs : B.sig b = some s) (hpure : s.kind = .pure) (pure : B.PureResourceFree)
    (op : OpPrim) (pos : Position) (P : Benitoite.Release.Refinement.Program) (σ : PathEnv)
    (reply : Builtins.StatefulResponses) {q : Closure}
    (hq : q.view = .app (.prim b ts es (fixedRanges rs)) vs) (K : Cont) (μ : Store) (R : ResourceState) :
    desugarExpr op pos (.primName b ts es (fixedRanges rs)) = .ret (.prim b ts es (fixedRanges rs)) ∧
      directCallee (.primName b ts es (fixedRanges rs)) = some (.app (.prim b ts es (fixedRanges rs)) []) ∧
      ConfigStep P B σ reply (.run q K μ, R) none (.run (Closure.pure (.ret v)) K μ, R) ∧
      (∀ label dest, ConfigStep P B σ reply (.run q K μ, R) label dest →
        label = none ∧ dest = (.run (Closure.pure (.ret v)) K μ, R)) ∧
      ∀ w, okPayload ok v = some w →
        ∃ st xs, (k, st) ∈ (analyzeBody ok T L key scope body).2 ∧
          contractOrder positions (lowerArgs (argsKey k (.primName b ts es (fixedRanges rs))) args) = some xs ∧
          ∃ t, w.target? = some t ∧ t.kind = Csp.kind ∧ (Csp.bound (xs.map (absArg T st))).index.Mem t ∧
            ∃ S, rs[0]? = some S ∧ S.Covers (Csp.bound (xs.map (absArg T st))).index ∧ S.Mem t := by
  obtain ⟨desugared, callee, coreStep, ranges⟩ :=
    scope_check_core hT hacc hreach hargs hord hrule hδ hs hpure op pos P σ hq K μ
  have hq' : q.view = .app (.prim b ts es (List.map RangeIx.fixed (rs.map .absolute))) vs := by
    rw [hq]
    simp [fixedRanges, List.map_map, Function.comp_def]
  exact ⟨desugared, callee, ConfigStep.of_step pure trivial coreStep,
    fun _ _ step => config_pure_step_unique hq' hs hpure hδ step, ranges⟩

end
end Benitoite.Release.Refinement.Surface.ScopeSound
