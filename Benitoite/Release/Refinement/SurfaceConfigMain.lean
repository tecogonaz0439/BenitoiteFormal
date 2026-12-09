import Benitoite.Release.Refinement.SurfaceMain
import Benitoite.Release.Refinement.MainConfigTargets

/-! # 表層のプログラムの開始構成と、資源表を含む主定理の系

表層の main を空の資源表から始めた構成について、開始の型付けと、エフェクトの健全性・対象健全性の系を述べる
（設計書 01-12「Properties to verify」、07-04「Correspondence with 01-12」）。

脱糖の型の保存（`desugar_typed`）は従前と同じ言明である。表層の型付けと脱糖した核のプログラムの三検査には、実行の
資源表を加えない。下の系は、状態付きの信頼条件が含む `CoreAssumptions` から同じ `desugar_typed` を適用し、資源表は
開始の構成（`Config.initial`）で初めて空の表として現れる。

ここの系は表層の公開の主定理である。`SurfaceMain` の `legacy_surface_effect_soundness`・`legacy_surface_target_sound` は
資源表を持たない旧の関係についての系であり、公開の主定理ではない。
-/
namespace Benitoite.Release.Refinement.Surface
noncomputable section

/-- main の開始の構成。main の宣言の型付けと開始の条件から、宣言した効果 ε を継続の末尾に持ち、資源表が空の
開始の構成の型付けを得る。 -/
theorem main_config_start {p : Program} {B : Builtins} {op : OpPrim} {ε : Eff} {σ : PathEnv}
    (hwf : p.WellFormed) (hwt : p.WellTyped B op) (hc : B.CoreAssumptions (desugarProgram op p))
    (hm : p.HasMain ε) (hr : σ.Ready (desugarProgram op p) B (.run mainClosure [] Store.empty)) :
    ∃ a, MainReturn a ∧ ClosureTy (desugarProgram op p) B StoreTy.empty [] none mainClosure a ε ∧
      StartCondition (desugarProgram op p) B σ mainClosure ∧
      ConfigTyE (desugarProgram op p) B σ ε (Config.initial mainClosure) ∧
      (Config.initial mainClosure).resources = ResourceState.empty := by
  obtain ⟨hf, ht, _⟩ := desugar_typed hwf hwt hc.values
  obtain ⟨a, hret, hq, hs⟩ := main_start hwf hm hr
  exact ⟨a, hret, hq, hs, config_initial_typing hf ht hc hq hs, rfl⟩

/-- 空の効果を宣言した main を空の資源表から始めた構成の実行が到達した構成は、事象を伴う遷移をせず、未処理の操作を
呼ばない。事象の列は空で、資源表は空のままである。 -/
theorem surface_config_effect_soundness {p : Program} {B : Builtins} {op : OpPrim} {σ : PathEnv}
    {reply : Builtins.StatefulResponses}
    (hwf : p.WellFormed) (hwt : p.WellTyped B op)
    (hc : B.StatefulCoreAssumptions (desugarProgram op p) reply) (hm : p.HasMain Eff.empty)
    (hr : σ.Ready (desugarProgram op p) B (.run mainClosure [] Store.empty)) :
    ∀ evs c, ConfigSteps (desugarProgram op p) B σ reply (Config.initial mainClosure) evs c →
      ((∀ ev c', ¬ ConfigStep (desugarProgram op p) B σ reply c (some ev) c') ∧ ¬ UnhandledOp c.state) ∧
        evs = [] ∧ c.resources = ResourceState.empty := by
  intro evs c hsteps
  obtain ⟨hf, ht, he⟩ := desugar_typed hwf hwt hc.toCoreAssumptions.values
  obtain ⟨a, _, hq, hs⟩ := main_start hwf hm hr
  exact ⟨config_effect_soundness _ _ σ reply hf ht he hc _ a hq hs evs c hsteps,
    config_effect_soundness_resources hf ht he hc hq hs evs c hsteps⟩

/-- main の宣言した同じ効果 ε が、空の資源表から始めた構成の実行の到達先での IO の対象を許す。 -/
theorem surface_config_target_sound {p : Program} {B : Builtins} {op : OpPrim} {σ : PathEnv} {ε : Eff}
    {reply : Builtins.StatefulResponses}
    (hwf : p.WellFormed) (hwt : p.WellTyped B op)
    (hc : B.StatefulCoreAssumptions (desugarProgram op p) reply)
    (hm : p.HasMain ε) (hr : σ.Ready (desugarProgram op p) B (.run mainClosure [] Store.empty)) :
    ∀ evs c c' b ws o obs, ConfigSteps (desugarProgram op p) B σ reply (Config.initial mainClosure) evs c →
      ConfigStep (desugarProgram op p) B σ reply c (some (.io b ws o obs)) c' →
      ∃ e l, B.sig b = some e ∧ e.opEff = some l ∧ ∀ t ∈ obs, Eff.Allows σ B.effKind ε l t := by
  obtain ⟨hf, hp, he⟩ := desugar_typed hwf hwt hc.toCoreAssumptions.values
  obtain ⟨a, _, hq, hs⟩ := main_start hwf hm hr
  exact config_reachable_target_sound _ _ σ reply hf hp he hc _ a ε hq hs

/-- 同じ到達先の、事象の種類によらない形。解放（明示 close・自動解放）と起点の発行の事象は対象を持たない。 -/
theorem surface_config_target_sound_event {p : Program} {B : Builtins} {op : OpPrim} {σ : PathEnv} {ε : Eff}
    {reply : Builtins.StatefulResponses}
    (hwf : p.WellFormed) (hwt : p.WellTyped B op)
    (hc : B.StatefulCoreAssumptions (desugarProgram op p) reply)
    (hm : p.HasMain ε) (hr : σ.Ready (desugarProgram op p) B (.run mainClosure [] Store.empty)) :
    ∀ evs c c' ev, ConfigSteps (desugarProgram op p) B σ reply (Config.initial mainClosure) evs c →
      ConfigStep (desugarProgram op p) B σ reply c (some ev) c' →
      ∀ t ∈ ev.targets, ∃ b ws o obs e l, ev = .io b ws o obs ∧ B.sig b = some e ∧ e.opEff = some l ∧
        Eff.Allows σ B.effKind ε l t := by
  obtain ⟨hf, hp, he⟩ := desugar_typed hwf hwt hc.toCoreAssumptions.values
  obtain ⟨a, _, hq, hs⟩ := main_start hwf hm hr
  exact config_reachable_target_sound_event _ _ σ reply hf hp he hc _ a ε hq hs

end
end Benitoite.Release.Refinement.Surface
