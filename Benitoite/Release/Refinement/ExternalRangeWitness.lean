import Benitoite.Release.Refinement.ExternalCheck
import Benitoite.Release.Refinement.ExternalResponse
import Benitoite.Release.Refinement.ExternalModelResponse
import Benitoite.Release.Refinement.Semantics
import Benitoite.Release.Refinement.ProgramWellFormed
import Benitoite.Release.Refinement.TypeBounds
import Benitoite.Release.Refinement.RangeState
import Benitoite.Release.Refinement.RangeScope

/-! # 外部受信の型注釈と範囲閉性の分離

未使用の型パラメータにも範囲を含む注釈を置けるかを、外部の carrier の形成で検査する。
-/
namespace Benitoite.Release.Refinement.ExternalRangeWitness
noncomputable section

def openEffect : Eff := .mk (fun a => decide (a = .name "Open" (.rvar 0))) []
def openType : Ty := .fn [] [] (.base .unit) openEffect

def signature : ExternalSignature :=
  ⟨⟨0⟩,"phantom",[],[],.done (.data "Phantom" [openType]) Eff.empty,[]⟩

def program : Program :=
  { defs := fun _ => none
    cons := fun c => if c = "Phantom.Make" then some ⟨"Phantom",1,[]⟩ else none
    ops := fun _ => none
    effects := fun _ => none
    classes := fun _ => none
    impls := fun _ => none
    externals := [(.function ⟨0⟩,.function ⟨0⟩ signature)] }

def result : Ty := .data "Phantom" [openType]
def value : Val := .con "Phantom.Make" [openType] []

private theorem arity : program.DataArity "Phantom" 1 := by
  constructor
  · exact ⟨"Phantom.Make",⟨"Phantom",1,[]⟩,by simp [program],rfl⟩
  · intro c cd hl _
    by_cases hc : c = "Phantom.Make"
    · subst c
      simp only [program, ↓reduceIte, Option.some.injEq] at hl
      cases hl
      rfl
    · simp [program,hc] at hl

private theorem open_annotation : Ty.Annotation program [] [] openType := by
  constructor <;> simp [openType,openEffect,Ty.WF,Ty.WFList,Ty.Sorted,Ty.Declared,
    Eff.WF,Eff.Canonical,Eff.norm,NamesWF,sortedTys,sortedEff,declaredTys,declaredEff]

private theorem open_kind : openType.HasKind program [] .value := by
  simp [openType,openEffect,Ty.HasKind,kindsEff,kindsList,NamesWF]

private theorem result_annotation : Ty.Annotation program [] [] result :=
  ⟨⟨open_annotation.wf,trivial⟩,⟨open_annotation.sorted,trivial⟩,
    ⟨⟨1,arity,rfl⟩,open_annotation.declared,trivial⟩⟩

/-- 外部の構造条件だけでは、未使用型引数の範囲閉性は得られない。 -/
theorem carrier (B : Builtins) (Ψ : StoreTy) : ExternalCarrier program B Ψ value result := by
  apply ExternalCarrier.data (cd := ⟨"Phantom",1,[]⟩)
  · simp [program]
  · rfl
  · refine ⟨rfl,?_⟩
    intro i a k ha hk
    cases i with
    | zero =>
      cases Option.some.inj ha
      cases Option.some.inj hk
      exact ⟨open_kind,fun _ => by trivial⟩
    | succ i => simp at ha
  · simp
  · exact .nil
  · exact result_annotation

theorem open_type_not_scoped : ¬ openType.RangesScoped 0 := by
  intro h
  have hi := h.2.2.1 "Open" (.rvar 0) (by simp [openEffect])
  exact Nat.not_lt_zero 0 hi

theorem value_not_scoped : ¬ value.RangesScoped 0 := by
  intro h
  exact open_type_not_scoped (h.1 openType List.mem_cons_self)

private theorem constructor_eq {c cd} (hl : program.cons c = some cd) :
    c = "Phantom.Make" ∧ cd = ⟨"Phantom",1,[]⟩ := by
  by_cases hc : c = "Phantom.Make"
  · subst c
    simp only [program, ↓reduceIte, Option.some.injEq] at hl
    exact ⟨rfl,hl.symm⟩
  · simp [program,hc] at hl

private theorem external_result : ExternalValueType program ⟨0⟩ true result := by
  apply ExternalValueType.data ["Phantom.Make"]
  · simp
  · simp
  · intro c
    constructor
    · intro hc
      cases List.mem_singleton.mp hc
      exact ⟨⟨"Phantom",1,[]⟩,by simp [program],rfl⟩
    · rintro ⟨cd,hl,_⟩
      exact List.mem_singleton.mpr (constructor_eq hl).1
  · exact arity
  · intro c cd hl _ a ha
    have hcd := (constructor_eq hl).2
    subst cd
    cases ha

private theorem no_occurrence {path id} : ¬ ExternalOccurrence program result path id := by
  intro h
  cases h with
  | field hl _ _ slot _ =>
    have hcd := (constructor_eq hl).2
    subst_vars
    cases slot

/-- 静的な外部署名の現在の形成条件も、未使用の型引数の範囲を検査しない。 -/
theorem signature_wf : signature.WF program := by
  have hk : result.HasKind program [] .value := ⟨TyCon.arity_data arity,open_kind,trivial⟩
  refine ⟨rfl,rfl,?_,⟨hk,by simp [kindsEff,kindsList,Eff.empty]⟩,?_,by simp [signature],
    .done external_result rfl,?_⟩
  · exact ⟨⟨result_annotation.wf,trivial,rfl⟩,⟨result_annotation.sorted,trivial⟩,
      ⟨result_annotation.declared,trivial⟩⟩
  · intro use
    simp only [signature,List.not_mem_nil,false_iff]
    intro h
    cases h with
    | result occurrence => exact no_occurrence occurrence
  · simp [signature,result,openType,openEffect,Tel.RowsIn,Ty.RowsIn,Ty.RowsInList,Eff.RowsIn,Eff.empty]

theorem external_wf : program.ExternalWF := by
  refine ⟨by simp [program],?_⟩
  intro key decl hm
  simp only [program,List.mem_singleton,Prod.mk.injEq] at hm
  rcases hm with ⟨rfl,rfl⟩
  exact ⟨rfl,signature_wf⟩

theorem check_accepts : externalCheck program value result = true := by
  simp [externalCheck,externalCheckFields,program,value,result]

theorem checked_outcome : externalCheckedOutcome program result (.val value) = .val value := by
  simp [externalCheckedOutcome,check_accepts]

theorem program_wf : program.WellFormed := by
  refine ⟨?_,?_,?_,?_,?_,?_,external_wf,rfl⟩
  · intro f d hd; cases hd
  · intro c cd hl
    have he := (constructor_eq hl).2
    subst cd
    exact ⟨arity,by intro a ha; cases ha⟩
  · intro o d hd; cases hd
  · intro cl cd hd; cases hd
  · intro i d hd; cases hd
  · intro d info hi; cases hi

private theorem bound_tel : Tel.bind (typeEnv []) signature.parameters = .done result Eff.empty := by
  have h := Tel.substAt_nil_of_wf (c := 0) [] signature.parameters signature_wf.annotation.wf
  change Tel.bind (typeEnv []) signature.parameters = signature.parameters.norm at h
  exact h

/-- 実行時の型・値引数が空であっても、宣言内の未使用型引数は残る。 -/
theorem arguments (B : Builtins) (Ψ : StoreTy)
    (allowed : ExternalCallAdmissible program B [] signature []) :
    ExternalArgs program B Ψ signature [] [] result Eff.empty := by
  refine ⟨allowed,?_,by simp,by simp,
    ⟨result_annotation.wf,rfl⟩,⟨trivial,rfl⟩⟩
  rw [bound_tel]
  exact .done signature_wf.annotation

private theorem lookup : program.externalFunction ⟨0⟩ = some signature := by
  simp [program,Program.externalFunction]

private theorem instantiated : signature.instantiate [] [] = some (result,Eff.empty) := by
  unfold ExternalSignature.instantiate
  rw [if_pos (show ([] : List Ty).length = signature.tparams.length from rfl),bound_tel]
  simp only [Tel.instantiate]
  rfl

private theorem value_ground : value.Ground :=
  ⟨(by intro a ha; cases List.mem_singleton.mp ha; exact open_annotation.wf),trivial⟩

/-- 実際の外部モデルの応答関係はこの正常値を許す。基になる組込み表には依存しない。 -/
theorem response (base : Builtins) : ExternalModel.response program base ⟨0⟩ [] [] (.val value) [] := by
  refine ⟨rfl,?_⟩
  intro Ψ d a e hd args
  have same := Option.some.inj (lookup.symm.trans hd)
  subst d
  have equal := Option.some.inj (instantiated.symm.trans args.instantiate)
  cases equal
  exact ⟨⟨carrier base Ψ,value_ground⟩,by intro n; simp⟩

private theorem received : externalReceive program signature [] [] (.val value) = some (.val value) := by
  simp [externalReceive,instantiated,checked_outcome]

def source : State := .run (Closure.pure (.externalCall ⟨0⟩ [] [])) [] Store.empty
def destination : State := .run (Closure.pure (.ret value)) [] Store.empty

theorem source_ranges : source.RangesClosed := by
  refine ⟨⟨trivial,?_⟩,?_,?_⟩
  · exact ⟨by simp,True.intro⟩
  · intro f hf; cases hf
  · intro l c hc; cases hc

/-- 宣言と生の入力の閉性だけでは、外部の正常受信の範囲閉性は保てない。 -/
theorem step (base : Builtins) (release : Val → Option Benitoite.Release.ErrKind → Prop) (σ : PathEnv) :
    Step program (ExternalModel.builtins program base release) σ source none destination := by
  apply Step.E_External (decl := signature) (out := .val value) (obs := [])
  · rfl
  · exact lookup
  · exact response base
  · exact received

theorem destination_not_scoped : ¬ destination.RangesClosed := by
  intro h
  exact value_not_scoped h.1.2

/-- 具体化元の署名の閉性を許容条件に加えると、この呼出しは静的に排除される。 -/
theorem call_rejected (B : Builtins) : ¬ ExternalCallAdmissible program B [] signature [] := by
  intro h
  exact open_type_not_scoped h.signatureRanges.1.1

theorem arguments_rejected (B : Builtins) (Ψ : StoreTy) :
    ¬ ExternalArgs program B Ψ signature [] [] result Eff.empty := by
  intro h
  exact call_rejected B h.admissible

end
end Benitoite.Release.Refinement.ExternalRangeWitness
