import Benitoite.Release.Refinement.SurfaceTargetStepExamples
import Benitoite.Release.Refinement.SurfaceConfigMain

/-!
# 資源表を含む構成での対象健全性の具体例

`SurfaceTargetObservedExamples`・`SurfaceTargetStepExamples` の表層のプログラムと実例の表（`ExternalModels.targets`）
の例を、資源表を含む構成の遷移に移して確かめる（設計書 01-12「Properties to verify」、07-04「Properties proved」）。応答の表は、
資源に分類されない IO を実例の表の応答から資源表を保って持ち上げ、資源関数・資源の IO・四資源の解放の応答を任意の
関係 `reply` に任せる `ScopeModels.statefulResponses reply (table p)` である。この表は状態付きの信頼条件を満たす
（`ExternalModels.targets_stateful`）。

- 表層の main を空の資源表から始めた構成の実行は、観測 `/data/a.txt` を持つ読取りの事象へ到達し、その観測は main の
  宣言した効果が許す（`config_main_observed`）。
- 本番の規則は、`/etc/passwd` を読む同じ main を上限 `{File.Read["/data/**"]}` で型付けない。構成の到達先の対象
  健全性から導く（`config_narrow_rejected`）。
- 末尾に `{File.Write["/data/**"], File.Read}` を持つ型付きの構成からは、観測に `/etc/passwd` を含む書き込みの事象の
  遷移はない（`config_no_write_event_passwd`。一段の対象健全性）。
- 範囲付きの読取りの閉包を空の資源表から始めた実行が到達したどの読取りの事象も `/etc/passwd` を観測しない
  （`config_readCall_no_passwd`）。この閉包は一段で観測 `/data/a.txt` を持つ事象へ進み、その観測を開始の効果が許す
  （`config_readCall_observed`・`config_readCall_allowed`）。
-/
namespace Benitoite.Release.Refinement.Surface.ConfigTargetExamples
noncomputable section
open StandardModel TargetObservedExamples TargetStepExamples Scope.Domain

/-- 資源に分類されない IO を実例の表から持ち上げた応答の表。 -/
abbrev replies (p : String) (reply : Builtins.StatefulResponses) : Builtins.StatefulResponses :=
  ScopeModels.statefulResponses reply (table p)

/-- 実例の表と持ち上げた応答の表は、状態付きの信頼条件を満たす。 -/
theorem stateful (p : String) (reply : Builtins.StatefulResponses) :
    (table p).StatefulCoreAssumptions (core p) (replies p reply) :=
  ExternalModels.targets_stateful _ (hasFile p) reply

/-- 資源に分類されない名前の IO の応答は、資源表を保つ状態付きの応答として読める。 -/
theorem lift_io (p : String) (reply : Builtins.StatefulResponses) {b : PrimName} {ws : List Val} {o : Outcome}
    {obs : List Target} (R : ResourceState) (key : ResourceOperation.lookup b = none) :
    ∀ ts es, (table p).ioResponse b ts es ws o obs → (replies p reply).ioResponse b ts es ws R o obs R :=
  fun _ _ old => (Builtins.StatefulResponses.withNonResourceIO_iff key).mpr ⟨old, rfl⟩

theorem config_facts (p : String) (reply : Builtins.StatefulResponses) :
    (core p).WellFormed ∧ (core p).WellTyped (table p) ∧ (core p).EffectsOk (table p) ∧
      (table p).StatefulCoreAssumptions (core p) (replies p reply) := by
  have hc := stateful p reply
  obtain ⟨hf, hp, he⟩ := desugar_typed (wellFormed p) (wellTyped p) hc.toCoreAssumptions.values
  exact ⟨hf, hp, he, hc⟩

private theorem passwd_not_allowed (σ : PathEnv) (κ : EffName → Option Kind) :
    ¬ Eff.Allows σ κ dataRead "File.Read" (.path ["etc", "passwd"]) := by
  rintro ⟨k, r, -, hm, ht⟩
  simp [dataRead, Eff.mem, Eff.test, Eff.atoms] at hm
  subst hm
  revert ht
  simp [RangeExpr.Mem, RangeExpr.resolve, Range.Mem, PathPattern.Matches]

/-! ## 表層の main -/

/-- 表層の main を空の資源表から始めた構成の実行は、観測 `/data/a.txt` を持つ読取りの事象へ到達する。到達は事象の
ない旧規則の段を資源表を保って持ち上げ、読取りの段は状態付きの応答として読む。その観測は main の宣言した効果が許す
（`surface_config_target_sound` の適用）。 -/
theorem config_main_observed (reply : Builtins.StatefulResponses) :
    ∃ c c' obs, ConfigSteps (core "/data/a.txt") (table "/data/a.txt") σ0 (replies "/data/a.txt" reply)
        (Config.initial mainClosure) [] c ∧
      ConfigStep (core "/data/a.txt") (table "/data/a.txt") σ0 (replies "/data/a.txt" reply) c
        (some (.io "File.readText" [.const (.string "/data/a.txt")] (.err "IO") obs)) c' ∧
      c'.resources = ResourceState.empty ∧ Target.path ["data", "a.txt"] ∈ obs ∧
      ∃ e l, (table "/data/a.txt").sig "File.readText" = some e ∧ e.opEff = some l ∧
        ∀ t ∈ obs, Eff.Allows σ0 (table "/data/a.txt").effKind readEff l t := by
  have hc := stateful "/data/a.txt" reply
  obtain ⟨hs, hst⟩ := reach "/data/a.txt"
  have hsteps := ConfigSteps.of_steps (reply := replies "/data/a.txt" reply) (R := ResourceState.empty)
    hc.pureResourceFree (fun _ h => by cases h) hs
  have hio := ConfigStep.of_io_step (R := ResourceState.empty)
    (lift_io "/data/a.txt" reply ResourceState.empty (by rfl)) hst
  exact ⟨_, _, _, hsteps, hio, rfl, by decide +kernel,
    surface_config_target_sound (wellFormed _) (wellTyped _) hc (hasMain _) (ready _) _ _ _ _ _ _ _
      hsteps hio⟩

/-- 本番の規則は、`/etc/passwd` を読む main を上限 `{File.Read["/data/**"]}` で型付けない。型付けたとすると、
空の資源表から始めた構成の実行が到達した読取りの事象の観測 `/etc/passwd` を、構成の到達先の対象健全性から上限が
許すことになる。 -/
theorem config_narrow_rejected (reply : Builtins.StatefulResponses) (a : Ty) :
    ¬ ClosureTy (core "/etc/passwd") (table "/etc/passwd") StoreTy.empty [] none mainClosure a dataRead := by
  intro hq
  obtain ⟨hf, hp, he, hc⟩ := config_facts "/etc/passwd" reply
  obtain ⟨-, -, -, hstart⟩ := main_start (B := table "/etc/passwd") (op := op) (wellFormed "/etc/passwd")
    (hasMain "/etc/passwd") (ready "/etc/passwd")
  obtain ⟨hs, hst⟩ := reach "/etc/passwd"
  have hsteps := ConfigSteps.of_steps (reply := replies "/etc/passwd" reply) (R := ResourceState.empty)
    hc.pureResourceFree (fun _ h => by cases h) hs
  have hio := ConfigStep.of_io_step (R := ResourceState.empty)
    (lift_io "/etc/passwd" reply ResourceState.empty (by rfl)) hst
  obtain ⟨e, l, hsig, hop, hall⟩ := config_reachable_target_sound _ _ _ _ hf hp he hc _ a dataRead hq hstart
    _ _ _ _ _ _ _ hsteps hio
  have he' : e = ModelTargets.readTextSig := by
    have : (table "/etc/passwd").sig "File.readText" = some ModelTargets.readTextSig := rfl
    rw [this] at hsig; exact (Option.some.inj hsig).symm
  subst he'
  have hl : l = "File.Read" := by
    simp [ModelTargets.readTextSig, ScopeSignatures.unscopedIO] at hop; exact hop.symm
  subst hl
  exact passwd_not_allowed _ _ (hall _ (by decide +kernel))

/-! ## 範囲付きの上限と読取りの閉包 -/

/-- 一段の対象健全性から: 末尾に `{File.Write["/data/**"], File.Read}` を持つどの型付きの構成からも、観測に
`/etc/passwd` を含む書き込みの事象の遷移はない。資源表と応答の表 `reply` によらない。 -/
theorem config_no_write_event_passwd (p : String) (reply : Builtins.StatefulResponses) {c c' : Config}
    {ws : List Val} {o : Outcome} {obs : List Target}
    (hs : ConfigTyE (core p) (table p) σ0 writeReadBound c) (hobs : passwd ∈ obs) :
    ¬ ConfigStep (core p) (table p) σ0 (replies p reply) c (some (.io "File.writeTextIn" ws o obs)) c' := by
  intro hst
  obtain ⟨hf, hp, he, hc⟩ := config_facts p reply
  obtain ⟨e, l, hsig, hop, hall⟩ := hs.io_target_sound hf hp he hc hst
  rw [sig_write] at hsig
  cases hsig
  simp [ScopeSignatures.writeTextIn, ScopeSignatures.ioIn] at hop
  subst hop
  exact passwd_write_not_allowed _ (hall passwd hobs)

/-- 到達先の対象健全性から: 範囲付きの読取りの閉包を空の資源表から始めた構成の実行が到達したどの読取りの事象も
`/etc/passwd` を観測しない。 -/
theorem config_readCall_no_passwd (p : String) (reply : Builtins.StatefulResponses) {evs : List Event}
    {c c' : Config} {ws : List Val} {o : Outcome} {obs : List Target}
    (hsteps : ConfigSteps (core p) (table p) σ0 (replies p reply) (Config.initial readClosure) evs c)
    (hst : ConfigStep (core p) (table p) σ0 (replies p reply) c (some (.io "File.readTextIn" ws o obs)) c') :
    passwd ∉ obs := by
  intro hobs
  obtain ⟨hf, hp, he, hc⟩ := config_facts p reply
  obtain ⟨e, l, hsig, hop, hall⟩ := config_reachable_target_sound _ _ _ _ hf hp he hc _ _ _
    (readClosure_typed p) (readClosure_start p) _ _ _ _ _ _ _ hsteps hst
  rw [sig_read] at hsig
  cases hsig
  simp [ScopeSignatures.readTextIn, ScopeSignatures.ioIn] at hop
  subst hop
  obtain ⟨k, r, -, hm, hmem⟩ := hall passwd hobs
  simp [readBound, Eff.mem, Eff.test, Eff.atoms] at hm
  subst hm
  revert hmem
  simp [dataRange, passwd, RangeExpr.Mem, RangeExpr.resolve, Range.Mem, PathPattern.Matches]

/-- 範囲付きの読取りの閉包の開始の構成は、一段で観測 `/data/a.txt` を持つ読取りの事象へ進み、資源表を保つ
（読取りの失敗の応答）。 -/
theorem config_readCall_observed (p : String) (reply : Builtins.StatefulResponses) :
    ConfigStep (core p) (table p) σ0 (replies p reply) (Config.initial readClosure)
      (some (.io "File.readTextIn" [.checked dataTarget] (.err "IO") [dataTarget]))
      (.error ["IO"] [] Store.empty, ResourceState.empty) :=
  ConfigStep.of_io_step (lift_io p reply ResourceState.empty (by rfl)) (readCall_observed p)

/-- 到達した事象の観測 `/data/a.txt` は、開始の効果 `{File.Read["/data/**"]}` が許す（前提が空疎でないこと）。 -/
theorem config_readCall_allowed (p : String) (reply : Builtins.StatefulResponses) :
    Eff.Allows σ0 (table p).effKind readBound "File.Read" dataTarget := by
  obtain ⟨hf, hp, he, hc⟩ := config_facts p reply
  obtain ⟨e, l, hsig, hop, hall⟩ := config_reachable_target_sound _ _ _ _ hf hp he hc _ _ _
    (readClosure_typed p) (readClosure_start p) [] _ _ _ _ _ _ .nil (config_readCall_observed p reply)
  rw [sig_read] at hsig
  cases hsig
  simp [ScopeSignatures.readTextIn, ScopeSignatures.ioIn] at hop
  subst hop
  exact hall dataTarget (List.mem_singleton_self _)

end
end Benitoite.Release.Refinement.Surface.ConfigTargetExamples
