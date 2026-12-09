import Benitoite.Release.Refinement.ScopeConstraintInstances
import Benitoite.Release.Refinement.TargetModelConditions

/-! # 非資源 IO の状態付き応答と、参照・起点発行のモデル -/
namespace Benitoite.Release.Refinement

/-- 非資源 IO の結果と対象観測を従来の表から取り、資源表を保持する。
資源に分類された名前の IO と、専用呼出し・解放の関係は渡された表から取る。 -/
def Builtins.StatefulResponses.withNonResourceIO (reply : Builtins.StatefulResponses)
    (B : Builtins) : Builtins.StatefulResponses :=
  { reply with
    ioResponse := fun b ts es ws R out obs R' =>
      match ResourceOperation.lookup b with
      | none => B.ioResponse b ts es ws out obs ∧ R' = R
      | some _ => reply.ioResponse b ts es ws R out obs R' }

theorem Builtins.StatefulResponses.withNonResourceIO_iff {reply : Builtins.StatefulResponses}
    {B b ts es ws R out obs R'} (key : ResourceOperation.lookup b = none) :
    (reply.withNonResourceIO B).ioResponse b ts es ws R out obs R' ↔
      B.ioResponse b ts es ws out obs ∧ R' = R := by
  simp only [withNonResourceIO, key]

theorem Builtins.StatefulResponses.withNonResourceIO_classified {reply : Builtins.StatefulResponses}
    {B b ts es ws R out obs R' op} (key : ResourceOperation.lookup b = some op) :
    (reply.withNonResourceIO B).ioResponse b ts es ws R out obs R' ↔
      reply.ioResponse b ts es ws R out obs R' := by
  simp only [withNonResourceIO, key]

/-- 非資源 IO の応答は、任意の始点で従来の存在条件から構成できる。 -/
theorem Builtins.ResponseAssumptions.nonResourceIO_exists {P B Ψ b sg ts es rs ws a e}
    (h : Builtins.ResponseAssumptions P B) (reply : Builtins.StatefulResponses)
    (R : ResourceState) (key : ResourceOperation.lookup b = none)
    (sig : B.sig b = some sg) (kind : sg.kind = .io ∨ sg.kind = .exit)
    (args : BuiltinArgs P B Ψ b sg ts es rs ws a e) :
    ∃ out obs R', (reply.withNonResourceIO B).ioResponse b ts es ws R out obs R' := by
  obtain ⟨out, obs, old⟩ := h.io_exists Ψ b sg ts es rs ws a e sig kind args
  exact ⟨out, obs, R, (Builtins.StatefulResponses.withNonResourceIO_iff key).mpr ⟨old, rfl⟩⟩

/-- 持ち上げた非資源 IO の全応答について、従来の応答条件と資源表の保存を得る。 -/
theorem Builtins.ResponseAssumptions.nonResourceIO_valid {P B Ψ b sg ts es rs ws a e R out obs R'}
    {reply : Builtins.StatefulResponses} (h : Builtins.ResponseAssumptions P B)
    (normal : Builtins.NormalRangeAssumptions P B) (target : Builtins.TargetAgreement P B)
    (key : ResourceOperation.lookup b = none) (sig : B.sig b = some sg)
    (args : BuiltinArgs P B Ψ b sg ts es rs ws a e) (wf : ResourceWF P B R)
    (response : (reply.withNonResourceIO B).ioResponse b ts es ws R out obs R') :
    ((sg.kind = .io ∧ ∀ n, out ≠ .exit n) ∨ (sg.kind = .exit ∧ ∀ v, out ≠ .val v)) ∧
    Outcome.Typed P B Ψ out a ∧ AdequateResult ws out ∧ out.RangesPreserved ws ∧
    Scope.Signature.ShapeTargets Val.target? (sg.shapeAt ws) ws obs ∧ ResourceWF P B R' ∧ R' = R := by
  obtain ⟨old, same⟩ := (Builtins.StatefulResponses.withNonResourceIO_iff key).mp response
  have kind := h.io_kind Ψ b sg ts es rs ws a e out obs sig args old
  have ioOrExit : sg.kind = .io ∨ sg.kind = .exit := kind.imp And.left And.left
  obtain ⟨typed, adequate⟩ := h.io_typed Ψ b sg ts es rs ws a e out obs sig ioOrExit args old
  refine ⟨kind, typed, adequate, ?_, target.io_target Ψ b sg ts es rs ws a e out obs sig ioOrExit args old,
    same.symm ▸ wf, same⟩
  intro v closed value
  rw [value] at old
  rcases kind with ⟨io, _⟩ | ⟨_, nonValue⟩
  · exact normal.io_ranges Ψ b sg ts es rs ws a e v obs sig io args closed old
  · exact (nonValue v value).elim

end Benitoite.Release.Refinement

namespace Benitoite.Release.Refinement.Model
noncomputable section

open ScopeSignatures

/-- 参照二行と、引数のない起点発行だけを登録する。 -/
def entries : List (PrimName × PrimSig) := [
  ("Reference.get",refGet),("Reference.set",refSet),(pathBasesName,pathBases)]

def effects (l : EffName) : Option (List PrimName) :=
  if l = stateEff then some []
  else if l = processEnvironmentEff then some [pathBasesName] else none

/-- 制約の意味は共通表と同じ骨格で判定する。応答の関係は空である。 -/
def builtins : Builtins :=
  { ScopeSignatures.builtins (fun _ _ _ _ _ => none) (fun _ _ _ _ _ _ => False) with
    sig := fun b => entries.lookup b
    effects := effects
    ioResponse := fun _ _ _ _ _ _ => False }

/-- 成功する全 lookup を、名前も含めた三つの場合へ戻す。 -/
theorem sig_cases {b s} (h : builtins.sig b = some s) :
    (b = "Reference.get" ∧ s = refGet) ∨
    (b = "Reference.set" ∧ s = refSet) ∨
    (b = pathBasesName ∧ s = pathBases) := by
  have hm := ScopeSignatures.lookup_mem h
  simpa only [entries,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] using hm

/-- この表の組込みは従前の九種に限られる。 -/
theorem legacyKinds : builtins.LegacyKinds := by
  intro b sg lookup
  rcases sig_cases lookup with
    ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide

private theorem common_lookup {b s} (h : builtins.sig b = some s) :
    (ScopeSignatures.builtins (fun _ _ _ _ _ => none) (fun _ _ _ _ _ _ => False)).sig b = some s := by
  rcases sig_cases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rfl

/-- 型・行・値の全入力について、同じ三行の八つの保存則を構成する。 -/
theorem substitutionAssumptions (P : Program) : builtins.SubstitutionAssumptions P where
  sat_rename := (ScopeSignatures.substitutionAssumptions P (fun _ _ _ _ _ => none) (fun _ _ _ _ _ _ => False)).sat_rename
  admits_rename := by
    intro b sg C Γ Δ ts ξ hs hi ha hb h
    exact (ScopeSignatures.substitutionAssumptions P (fun _ _ _ _ _ => none) (fun _ _ _ _ _ _ => False)).admits_rename
      b sg C Γ Δ ts ξ (common_lookup hs) hi ha hb h
  sat_values := by
    intro Ψ Q C Γ Δ Ξ ν a p _ _ h
    exact (ModelConstraints.sat_values _ _ a p ν).mpr h
  admits_values := by
    intro b sg Ψ Q C Γ Δ Ξ ν ts hs _ _ h
    exact (ScopeSignatures.admits_iff_count (common_lookup hs)).mpr
      (by simpa using (ScopeSignatures.admits_iff_count (common_lookup hs)).mp h)
  sat_renameTypes := (ScopeSignatures.substitutionAssumptions P (fun _ _ _ _ _ => none) (fun _ _ _ _ _ _ => False)).sat_renameTypes
  admits_renameTypes := by
    intro b sg C D Γ Δ ts ρ hs ren ha hb h
    exact (ScopeSignatures.substitutionAssumptions P (fun _ _ _ _ _ => none) (fun _ _ _ _ _ _ => False)).admits_renameTypes
      b sg C D Γ Δ ts ρ (common_lookup hs) ren ha hb h
  sat_subst := (ScopeSignatures.substitutionAssumptions P (fun _ _ _ _ _ => none) (fun _ _ _ _ _ _ => False)).sat_subst
  admits_subst := by
    intro b sg C0 C1 ts ts' es' hs ha wf images count
    exact (ScopeSignatures.substitutionAssumptions P (fun _ _ _ _ _ => none) (fun _ _ _ _ _ _ => False)).admits_subst
      b sg C0 C1 ts ts' es' (common_lookup hs) ha wf images count

/-- データ宣言に依存しない三署名は、任意のプログラムで形成される。 -/
theorem sig_scoped (P : Program) {b s} (h : builtins.sig b = some s) :
    PrimSig.Scoped P s := by
  rcases sig_cases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals constructor
  all_goals simp [refGet,refSet,pathBases,PrimSig.tel,signatureTel,
    NamesWF,Ty.SourceScoped,Ty.WF,Tel.WF,Ty.WFList,RangeIx.WF,
    Ty.RowsIn,Tel.RowsIn,Ty.RowsInList,Eff.RowsIn,
    Ty.RangesScoped,Tel.RangesScoped,rangesScopedTypes,Eff.RangesScoped,
    Eff.WF,Eff.single,Eff.Canonical,Eff.norm,Ty.normTys,
    Ty.HasKind,kindsTel,kindsList,kindsEff,TypeCtx.kinds,TypeCtx.valueParam,
    Tel.Sorted,Ty.Sorted,sortedTys,sortedEff,
    Tel.Declared,Ty.Declared,declaredTys,declaredEff,
    PrimSig.OperationWF,BinderTypes.TargetWF,Ty.TargetWF]

theorem sat_unconstrained (t : Ty) : builtins.sat [] t.norm ({} : TParam) :=
  ModelConstraints.sat_unconstrained _ _ _

theorem admits_sat {b s C ts} (h : builtins.sig b = some s)
    (ha : s.admits C.constraints (Ty.normTys ts)) :
    SatAll builtins C ts (s.tparams.map TParamDecl.constraints) :=
  ScopeSignatures.admits_sat (common_lookup h) ha

/-- 起点発行の八欄は、同じ三行の効果表の所属を使う。 -/
theorem pathBases_shape {b s} (h : builtins.sig b = some s) (hk : s.kind = .pathBases) :
    s.PathBasesShape builtins b := by
  rcases sig_cases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · cases hk
  · cases hk
  · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,[pathBasesName],rfl,by simp⟩

private theorem no_io {b s} (h : builtins.sig b = some s) :
    ¬ (s.kind = .io ∨ s.kind = .exit) := by
  rcases sig_cases h with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;>
    simp [refGet,refSet,pathBases]

theorem io_op {b s} (h : builtins.sig b = some s) (hk : s.kind = .io ∨ s.kind = .exit) :
    builtins.ShapeOk b s := (no_io h hk).elim

theorem opEff_io {b s l} (h : builtins.sig b = some s) (hl : s.opEff = some l) :
    s.kind = .io ∨ s.kind = .exit ∨ s.kind = .pathBases := by
  rcases sig_cases h with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩
  · cases hl
  · cases hl
  · exact .inr (.inr rfl)

theorem effect_ops {l bs b} (hl : builtins.effects l = some bs) (hb : b ∈ bs) :
    ∃ s, builtins.sig b = some s ∧ (s.kind = .io ∨ s.kind = .exit ∨ s.kind = .pathBases) ∧
      s.opEff = some l := by
  change effects l = some bs at hl
  unfold effects at hl
  split at hl
  · cases hl; cases hb
  · split at hl
    · rename_i he
      cases hl
      simp only [List.mem_singleton] at hb
      subst b
      exact ⟨pathBases,rfl,.inr (.inr rfl),by rw [he]; rfl⟩
    · cases hl

theorem state_effect : builtins.effects stateEff = some [] := rfl

theorem ref_get : ∃ s, builtins.sig builtins.refGet = some s ∧ s.kind = .refGet :=
  ⟨refGet,rfl,rfl⟩

theorem ref_set : ∃ s, builtins.sig builtins.refSet = some s ∧ s.kind = .refSet :=
  ⟨refSet,rfl,rfl⟩

theorem store_shape {b s} (h : builtins.sig b = some s) (hk : s.kind ≠ .pathBases) :
    s.StoreShape := by
  rcases sig_cases h with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩
  · simp [PrimSig.StoreShape,refGet,TypeCtx.valueParam]
  · simp [PrimSig.StoreShape,refSet,TypeCtx.valueParam]
  · exact (hk rfl).elim

theorem store_admits {b s C ts} (h : builtins.sig b = some s)
    (count : ts.length = s.tparams.length) : s.admits C ts :=
  (ScopeSignatures.admits_iff_count (common_lookup h)).mpr count

/-- pure の署名がないため、純粋応答を要求する型付き呼出しはない。 -/
theorem delta_typed {P Ψ b sg ts es rs ws a e}
    (hs : builtins.sig b = some sg) (hk : sg.kind = .pure)
    (_ : BuiltinArgs P builtins Ψ b sg ts es rs ws a e) :
    ∃ out, builtins.delta b ts es rs ws = some out ∧ (∀ n, out ≠ .exit n) ∧
      Outcome.Typed P builtins Ψ out a ∧ AdequateResult ws out := by
  rcases sig_cases hs with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> cases hk

theorem io_typed {P Ψ b sg ts es rs ws a e out obs}
    (hs : builtins.sig b = some sg) (hk : sg.kind = .io ∨ sg.kind = .exit)
    (_ : BuiltinArgs P builtins Ψ b sg ts es rs ws a e)
    (_ : builtins.ioResponse b ts es ws out obs) :
    Outcome.Typed P builtins Ψ out a ∧ AdequateResult ws out := (no_io hs hk).elim

theorem io_kind {P Ψ b sg ts es rs ws a e out obs}
    (_ : builtins.sig b = some sg)
    (_ : BuiltinArgs P builtins Ψ b sg ts es rs ws a e)
    (hr : builtins.ioResponse b ts es ws out obs) :
    (sg.kind = .io ∧ ∀ n, out ≠ .exit n) ∨ (sg.kind = .exit ∧ ∀ v, out ≠ .val v) :=
  hr.elim

/-- IO の存在条件は lookup と kind の不一致で除き、δ の未定義を使わない。 -/
theorem io_exists {P Ψ b sg ts es rs ws a e}
    (hs : builtins.sig b = some sg) (hk : sg.kind = .io ∨ sg.kind = .exit)
    (_ : BuiltinArgs P builtins Ψ b sg ts es rs ws a e) :
    ∃ out obs, builtins.ioResponse b ts es ws out obs := (no_io hs hk).elim

theorem responseAssumptions (P : Program) : builtins.ResponseAssumptions P where
  delta_typed := fun _ _ _ _ _ _ _ _ _ => delta_typed
  io_typed := fun _ _ _ _ _ _ _ _ _ _ _ => io_typed
  io_kind := fun _ _ _ _ _ _ _ _ _ _ _ => io_kind
  io_exists := fun _ _ _ _ _ _ _ _ _ => io_exists

/-- IO の署名がないことから、全ての型付き応答の対象条件を構成する。 -/
theorem targetAgreement (P : Program) : builtins.TargetAgreement P where
  io_target := by
    intro Ψ b sg ts es rs ws a e out obs hs hk _ _
    exact (no_io hs hk).elim

/-- 同じ P と三行の表について、置換・応答・対象と表の二十五条件を出力する。 -/
theorem scopeConditions (P : Program) : ModelScopeConditions P builtins where
  toSubstitutionAssumptions := substitutionAssumptions P
  toResponseAssumptions := responseAssumptions P
  toTargetAgreement := targetAgreement P
  sig_scoped := fun _ _ => sig_scoped P
  sat_unconstrained := fun t _ => sat_unconstrained t
  admits_sat := fun _ _ _ _ => admits_sat
  pathBases_shape := fun _ _ => pathBases_shape
  io_op := fun _ _ => io_op
  opEff_io := fun _ _ _ => opEff_io
  effect_ops := fun _ _ _ => effect_ops
  state_effect := state_effect
  ref_get := ref_get
  ref_set := ref_set
  store_shape := fun _ _ => store_shape
  store_admits := fun _ _ _ _ hs _ _ _ _ _ _ => store_admits hs

/-- この模型の δ は未定義、IO 関係は空なので、正常応答の条件は実装から従う。 -/
theorem normalRanges (P : Program) : Builtins.NormalRangeAssumptions P builtins where
  delta_ranges := by
    intro Ψ b sg ts es rs ws a e v _ _ _ _ h
    cases h
  io_ranges := by
    intro Ψ b sg ts es rs ws a e v obs _ _ _ _ h
    cases h

/-- 宣言・応答の読者は、外部応答と資源解放を別の入力として保持する。 -/
example (P : Program) (external : builtins.ExternalAssumptions P)
    (release : ∀ Ψ v o, HasTypeV P builtins Ψ [] [] [] v (.opaque o (.fixed .top)) →
      builtins.isResource o = true → ∃ r, builtins.releaseResponse v r) :
    builtins.CoreAssumptions P ∧ builtins.TargetAgreement P :=
  ⟨(scopeConditions P).core external release (normalRanges P),(scopeConditions P).toTargetAgreement⟩

/-- 同じ開いた変数でも、束縛位置に鍵制約がなければ受理しない。 -/
example : builtins.sat [⟨false,true⟩] (.tvar 0) ⟨false,true⟩ ∧
    ¬ builtins.sat [({} : TParam)] (.tvar 0) ⟨false,true⟩ := by
  simp [builtins,ScopeSignatures.builtins,ModelConstraints.sat,StandardKeyTyping.carrier,
    Benitoite.Release.satB,Benitoite.Release.satisfiesB]

end
end Benitoite.Release.Refinement.Model
