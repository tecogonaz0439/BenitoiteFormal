import Benitoite.Release.Refinement.StandardListResponse
import Benitoite.Release.Refinement.StandardHeadTailResponse

/-! # 入力列の長さと等しい Integer を返す精密な行 -/
namespace Benitoite.Release.Refinement.StandardListLengthResponse
noncomputable section
open StandardCollections
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def predicate (result xs : Term) : Pred := .eq result (.measure .listLength xs)

/-- 成功した長さを後続の検査の根拠として使うため、元の列との等号を渡す。 -/
def signature : PrimSig :=
  ⟨[TypeCtx.valueParam],0,["xs"],[.list (.tvar 0)],
    .refined (.base .integer) (predicate (.var 0) (.var 1)),
    Eff.empty,(fun _ ts => ts.length = 1),.pure,none,[],.untargeted⟩

theorem instantiated {a : Ty} (_wf : a.WF 0 0 0) :
    instantiatedTel (Tel.instR [] signature.tel) [a] [] =
      .param "xs" (.list a.norm)
        (.done (.refined (.base .integer) (predicate (.var 0) (.var 1))) Eff.empty) := by
  simp [signature,predicate,PrimSig.tel,signatureTel,instantiatedTel,Tel.instR,Tel.substRAt,
    Tel.mapRanges,Tel.rawMapRanges,Ty.rawMapRanges,Eff.rawMapRanges,Tel.bind,Tel.rawBind,
    Ty.rawBind,rawBindTys,Eff.rawBind,Tel.norm,Ty.norm,Ty.normTys,Eff.norm,Eff.empty,
    typeEnvAt,SubstEnv.up,rowFails,substAtoms_nil,instAtoms_nil,predBind,termBind,
    termBind?,upValues,Ty.refineNorm,Ty.packRefinements,Ty.refinementPredicates,
    Pred.conjuncts,Pred.ofConjuncts,Ty.core,Ty.shiftV,Ty.shiftV_of_wf_zero _wf]

private theorem value_response {P B Ψ a xs}
    (ground : (Val.list xs).Ground)
    (ret : Ty.Annotation P [] [] (.refined (.base .integer)
      (predicate (.var 0) (.listValue (Val.toTermSlots xs))))) :
    ∃ out, lengthDelta "List.length" [a] [] [] [.list xs] = some out ∧
      Outcome.Typed P B Ψ out (.refined (.base .integer)
        (predicate (.var 0) (.listValue (Val.toTermSlots xs)))) ∧
      AdequateResult [.list xs] out ∧ (∀ n, out ≠ .exit n) := by
  refine ⟨countReply xs.length,rfl,?_⟩
  cases converted : StandardScalar.integerConvert .integer64 xs.length with
  | none =>
    refine ⟨by simp [countReply,converted,Outcome.Typed],?_,by intro n; simp [countReply,converted]⟩
    intro σ _ _
    simp [countReply,converted,Outcome.Adequate]
  | some value =>
    have eq := (StandardScalar.integerConvert_some .integer64 xs.length value).mp converted
    have eq64 : Benitoite.Release.Integer64Value.toInt value = xs.length := eq
    have closed : termBind (openingEnv (some (.integer value.toInt)))
        (.listValue (Val.toTermSlots xs)) = .listValue (Val.toTermSlots xs) := by
      unfold termBind
      rw [Term.bind_closed (Val.observation_wf ground rfl)]
      rfl
    have typed : HasTypeVQ P B Ψ Qempty [] [] [] (.const (.integer value)) (.base .integer) :=
      .V_Const trivial
    have refined := StandardHeadTail.refine_value typed rfl (sort := .integer) rfl ret (by
      simp [predicate,Pred.open,predBind,termBind_var,termBind_measure,Option.getD_some,closed,
        Pred.evalWith,Pred.atomReady,termReady,Term.observe,Observation.measure,
        Val.toTermSlots_eq_map,MatchFacts.observeSlots_length,interpretSlots_length,Pred.atomValue,
        integerAs,observeAs,Term.interpret,Observation.sort,Observation.integerD,eq64])
    simp only [countReply,converted]
    exact ⟨⟨refined,trivial⟩,by intro σ _ _; trivial,by intro n; simp⟩

/-- 任意の型引数と実入力を同じ δ へ渡す。表現外の停止は正常値へ変えない。 -/
theorem response {P B Ψ ts es rs ws r e}
    (args : BuiltinArgs P B Ψ "List.length" signature ts es rs ws r e) :
    ∃ out, lengthDelta "List.length" ts es rs ws = some out ∧
      Outcome.Typed P B Ψ out r ∧ AdequateResult ws out ∧ (∀ n, out ≠ .exit n) := by
  have count : ts.length = 1 := args.admissible.typeCount
  obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp count
  have rows : es = [] := List.length_eq_zero_iff.mp args.admissible.rowCount
  have ranges : rs = [] := List.length_eq_zero_iff.mp args.ranges.1
  subst es; subst rs
  have ann := args.signature.types a (by simp)
  have na : a.norm = a := (args.types a (by simp)).2
  have values := args.arguments
  rw [instantiated ann.wf,na] at values
  cases values with
  | param _ hx rest =>
    obtain ⟨xs,rfl,_⟩ := StandardHeadTail.list_elements hx ann
    have ground := args.ground (.list xs) (by simp)
    have bx (ν : ObservationEnv) : bindSlots ν (Val.toTermSlots xs) = Val.toTermSlots xs := by
      exact Term.listValue.inj (Option.some.inj (Term.bind_closed (Val.observation_wf ground rfl) ν))
    simp [Tel.bind,Tel.rawBind,Ty.rawBind,Eff.rawBind,Tel.norm,Ty.norm,Tel.argumentsEnv,valEnv,
      SubstEnv.up,rawBindTys,Ty.normTys,Ty.refineNorm,Ty.packRefinements,Ty.refinementPredicates,
      Pred.conjuncts,Pred.ofConjuncts,Ty.core,Eff.norm,Eff.empty,rowFails,substAtoms_nil,instAtoms_nil,
      predicate,predBind,termBind,termBind?,upValues,Val.toTerm?,Ty.shiftV,
      bx,←Val.toTermSlots_eq_map] at rest
    cases rest with
    | done ret => exact value_response ground ⟨ret.wf.1,ret.sorted.1,ret.declared.1⟩

/-- 通常の応答の算法を共有し、署名だけを精密にする。 -/
def table (base : Builtins) : Builtins :=
  {StandardListResponse.table base with
    sig := fun name => if name = "List.length" then some signature else none}

end
end Benitoite.Release.Refinement.StandardListLengthResponse
