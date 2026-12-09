import Benitoite.Release.Refinement.Model
import Benitoite.Release.Refinement.ModelTargets
import Benitoite.Release.Refinement.ModelHttpConditions
import Benitoite.Release.Refinement.ResourceReleaseModel

/-! # 三つの実表が構成する条件と状態付き応答 -/
namespace Benitoite.Release.Refinement.ScopeModels
noncomputable section

/-- 登録された範囲付きモデルに従って非資源 IO を処理する。
専用呼出しと資源 IO は渡された関係を使い、従来の抽象資源だけは元の解放結果を保つ。 -/
def statefulResponses (reply : Builtins.StatefulResponses) (B : Builtins) :
    Builtins.StatefulResponses :=
  { reply.withNonResourceIO B with
    resourceResponse := fun b ts es rs ws R out err R' =>
      (∃ fn, ResourceOperation.lookup b = some (.call fn)) ∧
        reply.resourceResponse b ts es rs ws R out err R'
    releaseResponse := fun v R out R' =>
      match v with
      | .const (.opaque name _) =>
        if name = "File.Handle" ∧ B.isResource name = true then
          R' = R ∧ ∃ err, out = .released err ∧ B.releaseResponse v err
        else reply.releaseResponse v R out R'
      | _ => reply.releaseResponse v R out R' }

theorem releaseFileHandle_iff {reply B id R out R'} (resource : B.isResource "File.Handle" = true) :
    (statefulResponses reply B).releaseResponse (.const (.opaque "File.Handle" id)) R out R' ↔
      R' = R ∧ ∃ err, out = .released err ∧ B.releaseResponse (.const (.opaque "File.Handle" id)) err := by
  simp [statefulResponses, resource]

private theorem fileHandle_ne_kind (kind : ResourceKind) :
    "File.Handle" ≠ kind.opaqueName := by
  cases kind <;> decide

/-- 四資源の自動解放は、始点と終点を含めて渡された応答に一致する。 -/
theorem releaseResource_iff {reply B} {kind : ResourceKind} {id R out R'} :
    (statefulResponses reply B).releaseResponse (.const (.opaque kind.opaqueName id)) R out R' ↔
      reply.releaseResponse (.const (.opaque kind.opaqueName id)) R out R' := by
  simp [statefulResponses, Ne.symm (fileHandle_ne_kind kind)]

theorem model_sig_unclassified {b s} (sig : Model.builtins.sig b = some s) :
    ResourceOperation.lookup b = none := by
  rcases Model.sig_cases sig with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl

theorem targets_sig_unclassified {b s} (sig : ModelTargets.builtins.sig b = some s) :
    ResourceOperation.lookup b = none := by
  rcases ModelTargets.sig_cases sig with
    ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
    ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
    ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl

theorem http_sig_unclassified {b s} (sig : ModelHttp.builtins.sig b = some s) :
    ResourceOperation.lookup b = none := by
  rcases ModelHttp.sig_cases sig with
    ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl

theorem targets_resource_name {o} (resource : ModelTargets.builtins.isResource o = true) :
    o = "File.Handle" := eq_of_beq resource

/-- 登録された署名に資源操作がなく、資源型が従来の抽象資源に限られる表を持ち上げる。
従来の Core の各条件を保ち、IO と解放の全応答について資源表の保存を得る。 -/
theorem statefulCore {P B} (reply : Builtins.StatefulResponses)
    (core : Builtins.CoreAssumptions P B) (targets : Builtins.TargetAgreement P B)
    (unclassified : ∀ b s, B.sig b = some s → ResourceOperation.lookup b = none)
    (kinds : B.LegacyKinds)
    (legacy : ∀ o, B.isResource o = true → o = "File.Handle")
    (valKind : B.valKind "File.Handle" = none) :
    Builtins.StatefulCoreAssumptions P B (statefulResponses reply B) where
  toCoreAssumptions := core
  resource_kind := by
    intro b s sig
    rw [unclassified b s sig]
    exact kinds b s sig
  resource_shape := by
    intro b s fn sig key
    rw [unclassified b s sig] at key
    cases key
  statefulResponses := {
    resource_exists := by
      intro Ψ b sg ts es rs ws a e R fn _ sig key _ _
      rw [unclassified b sg sig] at key
      cases key
    resource_valid := by
      intro Ψ b sg ts es rs ws a e R out err R' _ sig _ _ response
      obtain ⟨⟨fn, key⟩, _⟩ := response
      rw [unclassified b sg sig] at key
      cases key
    io_exists := by
      intro Ψ b sg ts es rs ws a e R _ sig kind args _
      exact core.responses.nonResourceIO_exists reply R (unclassified b sg sig) sig kind args
    io_valid := by
      intro Ψ b sg ts es rs ws a e R out obs R' _ sig args wf response
      have key := unclassified b sg sig
      simpa only [key] using
        core.responses.nonResourceIO_valid (reply := reply)
          core.toNormalRangeAssumptions targets key sig args wf response
    release_exists := by
      intro Ψ v o R _ typed resource _
      have name := legacy o resource
      subst o
      obtain ⟨id, rfl⟩ := ResourceRelease.canonical typed valKind
      obtain ⟨err, released⟩ := core.release_exists Ψ _ _ typed resource
      exact ⟨.released err, R, (releaseFileHandle_iff resource).mpr ⟨rfl, err, rfl, released⟩⟩
    release_valid := by
      intro Ψ v o R out R' _ typed resource wf response
      have name := legacy o resource
      subst o
      obtain ⟨id, rfl⟩ := ResourceRelease.canonical typed valKind
      obtain ⟨same, err, result, released⟩ := (releaseFileHandle_iff resource).mp response
      exact ⟨Or.inr ⟨fileHandle_ne_kind, same, err, result, released⟩, same.symm ▸ wf⟩ }

/-- 同じ P の三つの表の二十五条件を、それぞれの実証明から構成する。 -/
theorem conditions (P : Program) (hp : ScopeDeclarations.HasHttp P) :
    ModelScopeConditions P Model.builtins ∧
    ModelScopeConditions P ModelTargets.builtins ∧
    ModelScopeConditions P ModelHttp.builtins :=
  ⟨Model.scopeConditions P,ModelTargets.scopeConditions P hp.file,ModelHttp.scopeConditions P hp⟩

/-- 有限宣言の具体 P でも、三モデルを同時に構成できる。 -/
example : ModelScopeConditions ScopeDeclarations.program Model.builtins ∧
    ModelScopeConditions ScopeDeclarations.program ModelTargets.builtins ∧
    ModelScopeConditions ScopeDeclarations.program ModelHttp.builtins :=
  conditions ScopeDeclarations.program ScopeDeclarations.program_hasHttp

/-- 各表の外部応答三条件と資源解放を別々に受け取り、各 Core と対象条件を得る。 -/
example (P : Program) (hp : ScopeDeclarations.HasHttp P)
    (em : Model.builtins.ExternalAssumptions P)
    (et : ModelTargets.builtins.ExternalAssumptions P)
    (eh : ModelHttp.builtins.ExternalAssumptions P)
    (rm : ∀ Ψ v o, HasTypeV P Model.builtins Ψ [] [] [] v (.opaque o (.fixed .top)) →
      Model.builtins.isResource o = true → ∃ r, Model.builtins.releaseResponse v r)
    (rt : ∀ Ψ v o, HasTypeV P ModelTargets.builtins Ψ [] [] [] v (.opaque o (.fixed .top)) →
      ModelTargets.builtins.isResource o = true → ∃ r, ModelTargets.builtins.releaseResponse v r)
    (rh : ∀ Ψ v o, HasTypeV P ModelHttp.builtins Ψ [] [] [] v (.opaque o (.fixed .top)) →
      ModelHttp.builtins.isResource o = true → ∃ r, ModelHttp.builtins.releaseResponse v r) :
    (Model.builtins.CoreAssumptions P ∧ Model.builtins.TargetAgreement P) ∧
    (ModelTargets.builtins.CoreAssumptions P ∧ ModelTargets.builtins.TargetAgreement P) ∧
    (ModelHttp.builtins.CoreAssumptions P ∧ ModelHttp.builtins.TargetAgreement P) := by
  obtain ⟨m,t,h⟩ := conditions P hp
  exact ⟨⟨m.core em rm (Model.normalRanges P),m.toTargetAgreement⟩,⟨t.core et rt (ModelTargets.normalRanges P),t.toTargetAgreement⟩,⟨h.core eh rh (ModelHttp.normalRanges P),h.toTargetAgreement⟩⟩
end
end Benitoite.Release.Refinement.ScopeModels
