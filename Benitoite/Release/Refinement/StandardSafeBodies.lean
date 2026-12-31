import Benitoite.Release.Refinement.StandardSafeAccess
import Benitoite.Release.Refinement.StandardOrdinaryCoreProgram

/-! # 固定した安全な入口の通常core本体 -/
namespace Benitoite.Release.Refinement.StandardSafe
open InternalContracts
noncomputable section
set_option linter.unusedSimpArgs false

private theorem read_carrier {P B Ψ Q C Γ Φ v a p} (h : HasTypeVQ P B Ψ Q C Γ Φ v (.refined a p))
 (ann : Ty.Annotation P C Γ a) : HasTypeVQ P B Ψ Q C Γ Φ v a :=
 .V_Sub₀ h .forget ann.wf ann.sorted ann.declared

def a : Ty := .tvar 0
def headAlts : List Alt := [⟨headRestPattern,[0,1]⟩]
def headBody : Comp := .match (.var 0) [.mk headAlts none (.ret (.var 1))]
def headRow : StandardContracts.Row :=
 ⟨"Internal.safeHead",C,0,safeHead a,some headBody,.core,[.nonempty]⟩

private theorem head_pattern {P} : PatTy P headRestPattern (nonempty a) [a,.list a] := by
 apply PatTy.P_Refined
 exact .P_List (.cons .P_Var .nil) .nil (by intro h; cases h)

private theorem head_alts {P} : AltsTy P headAlts (nonempty a) [a,.list a] := by
 refine ⟨by simp [headAlts],rfl,?_,?_⟩
 · intro alt h; cases Option.some.inj h; rfl
 · intro alt h; cases List.mem_singleton.mp h
   exact ⟨[a,.list a],head_pattern,List.Perm.refl _,rfl⟩

private theorem head_annotation {P} : Ty.Annotation P C [] (.dependentFn (safeHead a)) := by
 unfold a
 constructor
 · simp [safeHead,safeGet,safeTail,checkedGet,sameLengthGet,checkedIntegerProjection,checkedLengthProjection,checkedLength,checkedLengthValues,checkedIndexProjection,checkedIndexValues,nonemptyFromList,nonemptyToList,nonemptyMap,nonnegativeIndex,nonempty,nonemptyType,nonemptyPredicate,checkedIntegerType,checkedLengthType,checkedIndexType,integerField,lengthField,lengthValues,indexValue,indexValues,getField,length,NamesWF,Ty.WF,Tel.WF,Ty.WFList,Pred.WF,Pred.VarsIn,Term.VarsIn,Ty.NotContCore,Ty.core,Eff.WF,Eff.Canonical,Eff.empty,Eff.norm,Eff.shiftV,predBind,termBind,Ty.shiftV,C]
 · simp [safeHead,safeGet,safeTail,checkedGet,sameLengthGet,checkedIntegerProjection,checkedLengthProjection,checkedLength,checkedLengthValues,checkedIndexProjection,checkedIndexValues,nonemptyFromList,nonemptyToList,nonemptyMap,nonnegativeIndex,nonempty,nonemptyType,nonemptyPredicate,checkedIntegerType,checkedLengthType,checkedIndexType,integerField,lengthField,lengthValues,indexValue,indexValues,getField,length,Ty.Sorted,Tel.Sorted,Pred.Sorted,Term.HasSort,Term.References,Term.VarsIn,Term.Shape,Ctx.Readable,Ordinary,Ty.core,Ty.HasSort,Ty.sort?,Ctx.extend,Eff.shiftV,predBind,termBind,Ty.shiftV,Measure.input,Measure.output,sortedEff,sortedTys,Eff.empty]
 · simp [safeHead,safeGet,safeTail,checkedGet,sameLengthGet,checkedIntegerProjection,checkedLengthProjection,checkedLength,checkedLengthValues,checkedIndexProjection,checkedIndexValues,nonemptyFromList,nonemptyToList,nonemptyMap,nonnegativeIndex,nonempty,nonemptyType,nonemptyPredicate,checkedIntegerType,checkedLengthType,checkedIndexType,integerField,lengthField,lengthValues,indexValue,indexValues,getField,length,Ty.Declared,Tel.Declared,Pred.Declared,Term.Declared,Ctx.declarationSelf,Ctx.Readable,Ordinary,Ty.core,Ctx.extend,Eff.shiftV,predBind,termBind,Ty.shiftV,declaredEff,declaredTys,Eff.empty]
   all_goals repeat' apply And.intro
   all_goals
     refine ⟨_, _, _, Term.HasData.var (by rfl) (by rfl), by rfl, rfl, by rfl, by rfl, ?_, ?_⟩
     · simp [Ty.WF]
     · rfl


private theorem head_body {P B} : TelBodyTy P B StoreTy.empty (QTel (safeHead a)) C [] [] (safeHead a) headBody := by
 apply TelBodyTy.param
 apply TelBodyTy.done
 apply HasTypeCQ.C_Match (obs := none)
 · exact .V_Var rfl (by intro b t e h; cases h)
 · intro t ht; cases ht
 · apply HasTypeArmsQ.plainEmpty head_alts
   · simp [pathFacts,FactsWF]
   · exact .C_Return (.V_Var rfl (by intro b t e h; cases h))
   · apply HasTypeArmsQ.nil
     exact ⟨by simp [a,C,Ty.WF,Ty.shiftV],trivial,trivial⟩
 · exact (Tel.regular_context (Ctx.Regular.empty _ C) (head_annotation (P := P))).declared 0 _ rfl
 · simpa [headBody,headAlts,unguardedPats,Ty.shiftV,a,nonempty,nonemptyType,nonemptyPredicate,predBind,termBind,termBind?] using nonempty_exhaustive P a

theorem head_row_typed (P : Program) (B : Builtins) : headRow.BodyTyped P B := by
 refine ⟨_,rfl,?_,?_,?_,?_⟩
 · simp [headRow,safeHead,Tel.names,Tel.inputs,NamesWF]
 · simp [headRow,Def.tel,signatureTel,safeHead,Tel.names,Tel.inputs,Tel.result,Tel.effect,
   nonempty,nonemptyType,Ty.HasKind,kindsTel,kindsList,kindsEff,C,a,TypeCtx.kinds,TypeCtx.valueParam,Ty.NotContCore,Ty.core,Ty.shiftV,Eff.empty]
 · exact head_annotation.range_empty
 · exact head_body

def toListBody : Comp := .ret (.var 0)
def toListRow : StandardContracts.Row :=
 ⟨"Internal.NonEmptyList.toList",C,0,nonemptyToList a,some toListBody,.core,[.nonempty]⟩

private theorem toList_body {P B} : TelBodyTy P B StoreTy.empty (QTel (nonemptyToList a)) C [] []
 (nonemptyToList a) toListBody := by
 apply TelBodyTy.param
 apply TelBodyTy.done
 apply HasTypeCQ.C_Return
 have input : HasTypeVQ P B StoreTy.empty (QTel (nonemptyToList a)) C
   (Ctx.extend [] (nonempty a)) [] (.var 0) (nonempty a) :=
   .V_Var rfl (by intro b t e h; cases h)
 have ann : Ty.Annotation P C (Ctx.extend [] (nonempty a)) (.list a) :=
   ⟨by simp [Ty.WF,C,a],trivial,trivial⟩
 have base := read_carrier input ann
 apply HasTypeVQ.V_Refine₀ base rfl rfl
 · simp [length,Pred.Sorted,Term.HasSort,Term.References,Term.Shape,Term.VarsIn,Ctx.Readable,
    Ordinary,Ty.HasSort,Ty.sort?,Ty.core,Ctx.extend,Ty.shiftV,a,nonempty,nonemptyType,
    nonemptyPredicate,predBind,termBind,termBind?,Measure.input,Measure.output]
 · decide
 · change Entails [] .empty _ _ (.and (.lt (.integer 0) (.measure .listLength (.var 0)))
     (.eq (.measure .listLength (.var 0)) (.measure .listLength (.var 0))))
   refine .and_intro (.hyp ?_) .eq_refl
   simp [Ctx.facts,Ctx.extend,a,nonempty,nonemptyType,nonemptyPredicate,Ty.shiftV,
    Ty.assume,Ty.carrierFacts,Ty.refinementPredicates,Ty.core,Pred.conjuncts,Pred.open,
    openingEnv,predBind,termBind,termBind?]
 · trivial
 · simp [length,Pred.Declared,Term.Declared,Ctx.declarationSelf,Ctx.Readable,Ordinary,Ty.core,
    Ctx.extend,Ty.shiftV,a,nonempty,nonemptyType,nonemptyPredicate,predBind,termBind,termBind?]

private theorem toList_annotation {P} : Ty.Annotation P C [] (.dependentFn (nonemptyToList a)) := by
 unfold a
 constructor
 · simp [safeHead,safeGet,safeTail,checkedGet,sameLengthGet,checkedIntegerProjection,checkedLengthProjection,checkedLength,checkedLengthValues,checkedIndexProjection,checkedIndexValues,nonemptyFromList,nonemptyToList,nonemptyMap,nonnegativeIndex,nonempty,nonemptyType,nonemptyPredicate,checkedIntegerType,checkedLengthType,checkedIndexType,integerField,lengthField,lengthValues,indexValue,indexValues,getField,length,NamesWF,Ty.WF,Tel.WF,Ty.WFList,Pred.WF,Pred.VarsIn,Term.VarsIn,Ty.NotContCore,Ty.core,Eff.WF,Eff.Canonical,Eff.empty,Eff.norm,Eff.shiftV,predBind,termBind,Ty.shiftV,C]
 · simp [safeHead,safeGet,safeTail,checkedGet,sameLengthGet,checkedIntegerProjection,checkedLengthProjection,checkedLength,checkedLengthValues,checkedIndexProjection,checkedIndexValues,nonemptyFromList,nonemptyToList,nonemptyMap,nonnegativeIndex,nonempty,nonemptyType,nonemptyPredicate,checkedIntegerType,checkedLengthType,checkedIndexType,integerField,lengthField,lengthValues,indexValue,indexValues,getField,length,Ty.Sorted,Tel.Sorted,Pred.Sorted,Term.HasSort,Term.References,Term.VarsIn,Term.Shape,Ctx.Readable,Ordinary,Ty.core,Ty.HasSort,Ty.sort?,Ctx.extend,Eff.shiftV,predBind,termBind,Ty.shiftV,Measure.input,Measure.output,sortedEff,sortedTys,Eff.empty]
 · simp [safeHead,safeGet,safeTail,checkedGet,sameLengthGet,checkedIntegerProjection,checkedLengthProjection,checkedLength,checkedLengthValues,checkedIndexProjection,checkedIndexValues,nonemptyFromList,nonemptyToList,nonemptyMap,nonnegativeIndex,nonempty,nonemptyType,nonemptyPredicate,checkedIntegerType,checkedLengthType,checkedIndexType,integerField,lengthField,lengthValues,indexValue,indexValues,getField,length,Ty.Declared,Tel.Declared,Pred.Declared,Term.Declared,Ctx.declarationSelf,Ctx.Readable,Ordinary,Ty.core,Ctx.extend,Eff.shiftV,predBind,termBind,Ty.shiftV,declaredEff,declaredTys,Eff.empty]
   all_goals repeat' apply And.intro
   all_goals
     refine ⟨_, _, _, Term.HasData.var (by rfl) (by rfl), by rfl, rfl, by rfl, by rfl, ?_, ?_⟩
     · simp [Ty.WF]
     · rfl

theorem toList_row_typed (P : Program) (B : Builtins) : toListRow.BodyTyped P B := by
 refine ⟨_,rfl,?_,?_,?_,?_⟩
 · simp [toListRow,nonemptyToList,Tel.names,Tel.inputs,NamesWF]
 · simp [toListRow,Def.tel,signatureTel,nonemptyToList,Tel.names,Tel.inputs,Tel.result,Tel.effect,
   nonempty,nonemptyType,Ty.HasKind,kindsTel,kindsList,kindsEff,C,a,TypeCtx.kinds,
   TypeCtx.valueParam,Ty.NotContCore,Ty.core,Ty.shiftV,Eff.empty]
 · exact toList_annotation.range_empty
 · exact toList_body


def safeGetBody : Comp := .app (.prim "%List.getFront" [a] [] []) [.var 1,.var 0]
def sameLengthBody : Comp := .match (.var 1)
 [.mk [⟨.con names.checkedIndexCtor [.wild,.var,.wild],[0]⟩] none
  (.app (.prim "%List.getFront" [.tvar 1] [] []) [.var 1,.var 0])]
def checkedGetBody : Comp := .match (.var 0)
 [.mk [⟨.con names.checkedIndexCtor [.wild,.wild,.var],[0]⟩] none (.ret (.var 0))]
def fromListBody : Comp := .match (.var 0)
 [.mk [⟨.list [] none [],[]⟩] none
  (.ret (.con "Result.Error" [nonempty a,.data names.emptyListError []]
    [.con "Benitoite.NonEmptyList.EmptyListError.EmptyList" [] []])),
 .mk headAlts none (.ret (.con "Result.Ok" [nonempty a,.data names.emptyListError []] [.var 2]))]

def getRow : StandardContracts.Row :=
 ⟨"Internal.safeGet",C,0,safeGet a,some safeGetBody,.core,[.listAccess]⟩
def checkedRow : StandardContracts.Row :=
 ⟨"Internal.CheckedIndex.get",C,0,checkedGet names a,some checkedGetBody,.core,[.checkedIndex]⟩
def sameRow : StandardContracts.Row :=
 ⟨"Internal.sameLengthGet",D2,0,sameLengthGet names a (.tvar 1),some sameLengthBody,.core,[.equalLengthAccess]⟩
def fromListRow : StandardContracts.Row :=
 ⟨"Internal.NonEmptyList.fromList",C,0,nonemptyFromList names a,some fromListBody,.core,[.nonempty]⟩
def nonemptyHeadRow : StandardContracts.Row := {headRow with name := "Internal.NonEmptyList.head"}

/-- 内部の新しい入口。公開BNTの引数ラベルや旧nominal型とは区別する。 -/
def bodyRows : List StandardContracts.Row := [headRow,getRow,checkedRow,sameRow,fromListRow,toListRow,nonemptyHeadRow]
def definitions : List (FunName × Def) := bodyRows.filterMap fun r => r.definition.map (r.name,·)
def safeProgram : Program := program (fun f => definitions.lookup f)

private theorem empty_map_range : mapRangeAtoms (rangeAt 0 []) (fun _ => false) = (fun _ => false) := by
 funext a; cases a <;> simp [mapRangeAtoms]

private theorem cx_arity : TyCon.arity safeProgram (.data names.checkedIndex) = some 1 :=
 TyCon.arity_data checkedIndex_arity
private theorem result_kind_arity : TyCon.arity safeProgram (.data names.result) = some 2 :=
 TyCon.arity_data result_arity
private theorem empty_kind_arity : TyCon.arity safeProgram (.data names.emptyListError) = some 0 :=
 TyCon.arity_data emptyListError_arity

local macro "safe_simp" : tactic => `(tactic|
 simp_all [cx_arity,result_kind_arity,empty_kind_arity,empty_map_range,headRow,toListRow,getRow,checkedRow,sameRow,fromListRow,nonemptyHeadRow,
  safeHead,safeGet,checkedGet,sameLengthGet,nonemptyFromList,nonemptyToList,Tel.arity,C,D2,a,frontSig,PrimSig.tel,Def.tel,signatureTel,TypeCtx.valueParam,TypeCtx.kinds,
  TypeCtx.constraints,TParamDecl.constraints,TypeAnnotations,Ty.Annotation,Ty.WF,Tel.WF,Ty.WFList,
  Ty.Sorted,Tel.Sorted,sortedTys,sortedEff,Ty.Declared,Tel.Declared,declaredTys,declaredEff,
  Ty.HasKind,kindsTel,kindsList,kindsEff,NamesWF,Eff.WF,Eff.Canonical,Eff.empty,Eff.row,
  Eff.norm,Ty.NotContCore,Ordinary,Ty.core,Builtins.RangeAdmissible,instantiatedTel,Tel.instR,Tel.substRAt,
  Tel.mapRanges,Tel.rawMapRanges,Ty.rawMapRanges,Eff.rawMapRanges,mapRangeAtoms,Tel.bind,
  Tel.rawBind,Ty.bind,Ty.rawBind,rawBindTys,Ty.norm,Tel.norm,Ty.normTys,typeEnvAt,SubstEnv.up,
  SubstEnv.rangesOnly,Eff.rawBind,rowFails,substAtoms_nil,instAtoms_nil,Qsig,QTel,
  QTy,QTys,QEff,Qempty,Eff.RowsIn,Tel.RowsIn,Ty.RowsIn,Ty.RowsInList,RowTransport,NoFail,
  Eff.test,Eff.atoms,Eff.fails,shiftVTys,Eff.shiftV,Ty.shiftV,Tel.shiftV,Ctx.extend,bindParams,
  localExtend,Pred.lift,liftMany,predBind,termBind,termBind?,nonnegativeIndex,nonempty,nonemptyType,
  nonemptyPredicate,Pred.Sorted,Pred.Declared,Pred.WellFormed,Pred.WF,Pred.VarsIn,Term.HasSort,Term.Declared,
  Term.References,Term.VarsIn,Term.Shape,Ty.HasSort,Ty.sort?,Measure.input,Measure.output,Ctx.Readable,
  Ctx.declarationSelf,length,indexValue,indexValues,getField,checkedIndexType,Tel.argumentsEnv,
  valEnv,Val.toTerm?,upValues,Ty.refineNorm,Ty.packRefinements,Ty.refinementPredicates,Pred.conjuncts,Pred.ofConjuncts,Tel.names,Tel.inputs,Tel.result,Tel.effect])

private theorem front_function {P Γ Φ Q} (two : Bool) :
 HasTypeVQ P builtins StoreTy.empty Q (if two then D2 else C) Γ Φ
  (.prim "%List.getFront" [.tvar (if two then 1 else 0)] [] [])
  (.fn ["xs","index"] [.list (.tvar (if two then 1 else 0)),.base .integer]
    (.tvar (if two then 1 else 0)) Eff.empty) := by
 have lookup : builtins.sig "%List.getFront" = some frontSig := by rfl
 have range : builtins.RangeAdmissible "%List.getFront" frontSig [] := by safe_simp
 have names : NamesWF frontSig.names frontSig.params := by safe_simp
 have admissible : PrimitiveAdmissible (if two then D2 else C) Γ.length frontSig Q
  [.tvar (if two then 1 else 0)] [] := by
  cases two <;> constructor
  all_goals first | (constructor <;> safe_simp) | safe_simp
  all_goals rintro (_|i) t p ht hp <;> safe_simp <;> subst_vars
  all_goals simp [builtins,Benitoite.Release.satB]
 have inst : SignatureInstance P (if two then D2 else C) Γ (Tel.instR [] frontSig.tel)
  (TypeCtx.kinds frontSig.tparams) [.tvar (if two then 1 else 0)] [] := by
  cases two <;> refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first
   | (solve | simp [a,Ty.RangesScoped])
   | (solve | safe_simp)
   | (solve | constructor <;> safe_simp)
   | (solve | intro t ht; simp only [List.mem_singleton] at ht; subst t; constructor <;> safe_simp)
   | (solve | refine ⟨rfl,?_⟩; rintro (_|i) t k ht hk <;> safe_simp <;> subst_vars <;> safe_simp)
   | (solve | intro e he; cases he)
 have typed := HasTypeVQ.V_Prim (Ψ := StoreTy.empty) (Φ := Φ) lookup range names admissible inst
 apply typed.convert
 · cases two <;> safe_simp
   all_goals first
    | simpa [FnView.toTel,Ty.toTel,Ty.shiftV,shiftVTys,Eff.shiftV,Eff.empty] using (Ty.foldFn_toTel
        ⟨["xs","index"],[.list (.tvar 0),.base .integer],.tvar 0,Eff.empty,by simp [NamesWF]⟩)
    | simpa [FnView.toTel,Ty.toTel,Ty.shiftV,shiftVTys,Eff.shiftV,Eff.empty] using (Ty.foldFn_toTel
        ⟨["xs","index"],[.list (.tvar 1),.base .integer],.tvar 1,Eff.empty,by simp [NamesWF]⟩)
 · cases two <;> constructor <;> safe_simp

private theorem get_body : TelBodyTy safeProgram builtins StoreTy.empty (QTel (safeGet a)) C [] []
 (safeGet a) safeGetBody := by
 apply TelBodyTy.param
 apply TelBodyTy.param
 apply TelBodyTy.done
 apply HasTypeCQ.C_App (front_function false)
 refine .cons (.V_Var rfl (by intro b t e h; cases h)) (.cons ?_ .nil)
 exact read_carrier (.V_Var rfl (by intro b t e h; cases h)) ⟨trivial,trivial,trivial⟩

private theorem get_annotation : Ty.Annotation safeProgram C [] (.dependentFn (safeGet a)) :=
 declarations_annotation ⟨"safeGet",C,0,safeGet a,none,.core,[]⟩
 (by simp [declarationRows,InternalContracts.all,List.zipIdx,a])

theorem get_row_typed : getRow.BodyTyped safeProgram builtins := by
 refine ⟨_,rfl,?_,?_,get_annotation.range_empty,get_body⟩
 · safe_simp
 · safe_simp

private def cxPattern (index : Bool) : Pat :=
 .con names.checkedIndexCtor (if index then [.wild,.var,.wild] else [.wild,.wild,.var])
private def cxAlts (index : Bool) : List Alt := [⟨cxPattern index,[0]⟩]

private theorem cx_pattern (index : Bool) (p : Pred) :
 PatTy safeProgram (cxPattern index) (.refined (.data names.checkedIndex [a]) p)
  [if index then .base .integer else a] := by
 apply PatTy.P_Refined
 apply PatTy.P_Con (cd := ⟨names.checkedIndex,1,[.list (.tvar 0),.base .integer,.tvar 0]⟩) (ts := [a]) rfl rfl
 · intro a ha
   simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
   rcases ha with rfl | rfl | rfl <;> simp [Ty.WF]
 · cases index <;> safe_simp
   · exact .cons .P_Wild (.cons .P_Wild (.cons .P_Var .nil))
   · exact .cons .P_Wild (.cons .P_Var (.cons .P_Wild .nil))

private theorem cx_only {c cd} (h : safeProgram.cons c = some cd) (owner : cd.data = names.checkedIndex) :
 c=names.checkedIndexCtor ∧ cd=⟨names.checkedIndex,1,[.list (.tvar 0),.base .integer,.tvar 0]⟩ := by
 have mem : (c,cd) ∈ constructors := by
  obtain ⟨before,after,eq,_⟩ := List.lookup_eq_some_iff.mp h
  rw [eq]
  exact List.mem_append_right _ (List.mem_cons_self ..)
 simp only [constructors,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
 rcases mem with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
 all_goals simp_all [names]

private theorem cx_exhaustive (index : Bool) (T : Ty) (p : Pred) :
 Exhaustive safeProgram (.refined (.data names.checkedIndex [T]) p) [cxPattern index] := by
 intro v hv
 have hc : Inhabits safeProgram (.data names.checkedIndex [T.norm]) v := by
  simpa [Ty.refined_norm_core,Ty.norm,Ty.normTys,Ty.core] using hv.core
 rcases hc.data_inv _ _ rfl with ⟨c,tys,args,cd,rfl,lookup,owner,ntys,wf,fields⟩ | impossible
 · obtain ⟨rfl,rfl⟩ := cx_only lookup owner
   cases fields with
   | cons v0 rest => cases rest with
     | cons v1 rest => cases rest with
       | cons v2 rest =>
         cases rest
         exact ⟨cxPattern index,by simp,by cases index <;> simp [cxPattern,matchVal,matchList]⟩
 · simp [names] at impossible

private theorem cx_alts (index : Bool) (p : Pred) :
 AltsTy safeProgram (cxAlts index) (.refined (.data names.checkedIndex [a]) p)
 [if index then .base .integer else a] := by
 refine ⟨by simp [cxAlts],by cases index <;> rfl,?_,?_⟩
 · intro alt h; cases Option.some.inj h; cases index <;> rfl
 · intro alt h; cases List.mem_singleton.mp h
   exact ⟨_,cx_pattern index p,List.Perm.refl _,rfl⟩

private theorem checked_annotation : Ty.Annotation safeProgram C [] (.dependentFn (checkedGet names a)) :=
 declarations_annotation ⟨"CheckedIndex.get",C,0,checkedGet names a,none,.core,[]⟩
 (by simp [declarationRows,InternalContracts.all,List.zipIdx,a])
private theorem same_annotation : Ty.Annotation safeProgram D2 [] (.dependentFn (sameLengthGet names a (.tvar 1))) :=
 declarations_annotation ⟨"sameLengthGet",D2,0,sameLengthGet names a (.tvar 1),none,.core,[]⟩
 (by simp [declarationRows,InternalContracts.all,List.zipIdx,a])


private theorem checked_body : TelBodyTy safeProgram builtins StoreTy.empty (QTel (checkedGet names a)) C [] []
 (checkedGet names a) checkedGetBody := by
 apply TelBodyTy.param
 apply TelBodyTy.done
 apply HasTypeCQ.C_Match (obs := none)
 · exact .V_Var rfl (by intro b t e h; cases h)
 · intro t ht; cases ht
 · apply HasTypeArmsQ.plainEmpty (cx_alts false _)
   · simp [pathFacts,FactsWF]
   · exact .C_Return (.V_Var rfl (by intro b t e h; cases h))
   · apply HasTypeArmsQ.nil
     exact ⟨by safe_simp,trivial,trivial⟩
 · exact (Tel.regular_context (Ctx.Regular.empty _ C) (checked_annotation)).declared 0 _ rfl
 · simpa [checkedGetBody,cxPattern,cxAlts,unguardedPats,checkedIndexType,Ty.shiftV,a,
     predBind,termBind,termBind?,indexValue,indexValues,getField,length] using cx_exhaustive false a
       (.and (.le (.integer 0) (indexValue names (.var 0)))
         (.lt (indexValue names (.var 0)) (length (indexValues names (.var 0)))))

private theorem same_body : TelBodyTy safeProgram builtins StoreTy.empty (QTel (sameLengthGet names a (.tvar 1))) D2 [] []
 (sameLengthGet names a (.tvar 1)) sameLengthBody := by
 apply TelBodyTy.param
 apply TelBodyTy.param
 apply TelBodyTy.done
 apply HasTypeCQ.C_Match (obs := none)
 · exact .V_Var rfl (by intro b t e h; cases h)
 · intro t ht; cases ht
 · apply HasTypeArmsQ.plainEmpty (cx_alts true _)
   · simp [pathFacts,FactsWF]
   · apply HasTypeCQ.C_App (front_function true)
     refine .cons ?_ (.cons (.V_Var rfl (by intro b t e h; cases h)) .nil)
     exact read_carrier (.V_Var rfl (by intro b t e h; cases h)) ⟨by safe_simp,trivial,trivial⟩
   · apply HasTypeArmsQ.nil
     exact ⟨by safe_simp,trivial,trivial⟩
 · exact (Tel.regular_context (Ctx.Regular.empty _ D2) (same_annotation)).declared 1 _ rfl
 · simpa [sameLengthBody,cxPattern,cxAlts,unguardedPats,checkedIndexType,Ty.shiftV,a,
     predBind,termBind,termBind?,indexValue,indexValues,getField,length] using cx_exhaustive true a
       (.and (.le (.integer 0) (indexValue names (.var 0)))
         (.lt (indexValue names (.var 0)) (length (indexValues names (.var 0)))))

theorem checked_row_typed : checkedRow.BodyTyped safeProgram builtins := by
 refine ⟨_,rfl,?_,?_,checked_annotation.range_empty,checked_body⟩ <;> safe_simp

theorem same_row_typed : sameRow.BodyTyped safeProgram builtins := by
 refine ⟨_,rfl,?_,?_,same_annotation.range_empty,same_body⟩ <;> safe_simp

private def outputType : Ty := .data names.result [nonempty a,.data names.emptyListError []]
private def emptyErrorType : Ty := .data names.emptyListError []
private theorem output_annotation (Γ : Ctx) : Ty.Annotation safeProgram C Γ outputType := by
 constructor <;> simp [outputType,safeProgram,emptyErrorType,Ty.WF,Ty.WFList,Ty.Sorted,sortedTys,
  Ty.Declared,declaredTys,nonempty,nonemptyType,nonemptyPredicate,Ty.NotContCore,Ty.core,
  Pred.WF,Pred.VarsIn,Pred.Sorted,Pred.Declared,Term.HasSort,Term.References,Term.VarsIn,
  Term.Shape,Term.Declared,Ctx.declarationSelf,Ctx.Readable,Ordinary,Ty.HasSort,Ty.sort?,
  Measure.input,Measure.output,Ctx.extend,Ty.shiftV,C,a]
 all_goals exact ⟨.list a,rfl,by intro b t e h; cases h⟩

private theorem result_kinds : TypeArgsKinded safeProgram C
 [nonempty a,emptyErrorType] [.value,.value] := by
 refine ⟨rfl,?_⟩
 rintro (_|(_|i)) t k ht hk <;> simp at ht hk <;> subst_vars <;> safe_simp
 all_goals simp [emptyErrorType,Ty.HasKind,empty_kind_arity,Ty.NotContCore,Ty.core,kindsList]

private theorem error_typed {Γ Φ Q} : HasTypeVQ safeProgram builtins StoreTy.empty Q C Γ Φ
 (.con "Benitoite.NonEmptyList.EmptyListError.EmptyList" [] []) emptyErrorType := by
 refine .V_Con (cd := ⟨names.emptyListError,0,[]⟩) rfl rfl
  ⟨rfl,by intro i t k h; cases h⟩ (by intro a h; cases h) .nil ?_
 exact ⟨trivial,trivial,⟨⟨0,emptyListError_arity,rfl⟩,trivial⟩⟩

private theorem error_result {Γ Φ Q} : HasTypeVQ safeProgram builtins StoreTy.empty Q C Γ Φ
 (.con "Result.Error" [nonempty a,emptyErrorType]
  [.con "Benitoite.NonEmptyList.EmptyListError.EmptyList" [] []]) outputType := by
 refine .V_Con (cd := ⟨names.result,2,[.tvar 1]⟩) rfl rfl result_kinds
  (by intro a h; cases List.mem_singleton.mp h; simp [Ty.WF]) ?_ (output_annotation Γ)
 have values := HasTypeVsQ.cons (error_typed (Γ:=Γ) (Φ:=Φ) (Q:=Q)) HasTypeVsQ.nil
 simpa [emptyErrorType,Ty.subst,Ty.substAt,substTypeAt,Ty.bind,Ty.rawBind,
  Ty.norm,Ty.normTys,rawBindTys,typeEnvAt] using values

private theorem ok_result {Γ Φ Q v} (value : HasTypeVQ safeProgram builtins StoreTy.empty Q C Γ Φ v (nonempty a)) :
 HasTypeVQ safeProgram builtins StoreTy.empty Q C Γ Φ
 (.con "Result.Ok" [nonempty a,emptyErrorType] [v]) outputType := by
 refine .V_Con (cd := ⟨names.result,2,[.tvar 0]⟩) rfl rfl result_kinds
  (by intro a h; cases List.mem_singleton.mp h; simp [Ty.WF]) ?_ (output_annotation Γ)
 have values := HasTypeVsQ.cons value HasTypeVsQ.nil
 simpa [nonempty,nonemptyType,nonemptyPredicate,a,Ty.subst,Ty.substAt,substTypeAt,Ty.bind,Ty.rawBind,
  Ty.norm,Ty.normTys,rawBindTys,typeEnvAt,Ty.shiftV,Ty.refineNorm,Ty.packRefinements,
  Ty.refinementPredicates,Pred.conjuncts,Pred.ofConjuncts,predBind,termBind,termBind?,upValues,
  Ty.core,SubstEnv.up,Ty.NotContCore] using values

private theorem empty_alts : AltsTy safeProgram [⟨.list [] none [],[]⟩] (.list a) [] := by
 refine ⟨by simp,rfl,?_,?_⟩
 · intro alt h; cases Option.some.inj h; rfl
 · intro alt h; cases List.mem_singleton.mp h
   refine ⟨[],.P_List .nil .nil (by intro h; cases h; rfl),List.Perm.refl [],?_⟩
   rfl
private theorem list_head_alts : AltsTy safeProgram headAlts (.list a) [a,.list a] := by
 refine ⟨by simp [headAlts],rfl,?_,?_⟩
 · intro alt h; cases Option.some.inj h; rfl
 · intro alt h; cases List.mem_singleton.mp h
   exact ⟨_,.P_List (.cons .P_Var .nil) .nil (by intro h; cases h),List.Perm.refl _,rfl⟩

private theorem list_exhaustive : Exhaustive safeProgram (.list a) [.list [] none [],headRestPattern] := by
 intro v hv
 obtain ⟨xs,rfl,_⟩ := hv.list_inv _ rfl
 cases xs with
 | nil => exact ⟨.list [] none [],by simp,by simp [matchVal,matchList]⟩
 | cons x xs => exact ⟨headRestPattern,by simp,by simp [headRestPattern,matchVal,matchList]⟩

private theorem fromList_annotation : Ty.Annotation safeProgram C [] (.dependentFn (nonemptyFromList names a)) :=
 declarations_annotation ⟨"NonEmptyList.fromList",C,0,nonemptyFromList names a,none,.core,[]⟩
 (by simp [declarationRows,InternalContracts.all,List.zipIdx,a])


private theorem fromList_body : TelBodyTy safeProgram builtins StoreTy.empty (QTel (nonemptyFromList names a)) C [] []
 (nonemptyFromList names a) fromListBody := by
 apply TelBodyTy.param
 apply TelBodyTy.done
 apply HasTypeCQ.C_Match (obs := some (.var 0))
 · exact .V_Var rfl (by intro b t e h; cases h)
 · intro t h; cases Option.some.inj h
   refine ⟨rfl,.list,?_⟩
   safe_simp
 · apply HasTypeArmsQ.plainEmpty empty_alts
   · simp [pathFacts,matchedTests,patternTest?,nonemptyPattern,PathTest.predicate,excludedTests,excludedTest?,headAlts,headRestPattern,FactsWF,Pred.VarsIn]
     all_goals first | (solve | safe_simp) | (solve | constructor <;> constructor <;> safe_simp)
   · exact .C_Return error_result
   · apply HasTypeArmsQ.plainEmpty list_head_alts
     · simp [pathFacts,matchedTests,patternTest?,nonemptyPattern,PathTest.predicate,excludedTests,excludedTest?,headAlts,headRestPattern,FactsWF,Pred.VarsIn]
       all_goals first | (solve | safe_simp) | (solve | constructor <;> safe_simp)
     · apply HasTypeCQ.C_Return
       apply ok_result
       apply HasTypeVQ.V_Refine₀ (a:=.list a) (.V_Var (i:=2) rfl (by intro b t e h; cases h)) (sort:=.list) rfl rfl
       · safe_simp
       · decide
       · apply Entails.hyp
         apply List.mem_append_right
         change (Pred.lt (.integer 0) (.measure .listLength (.var 2))) ∈
          [(Pred.lt (.integer 0) (.measure .listLength (.var 2))),(Pred.lt (.integer 0) (.measure .listLength (.var 2)))]
         simp
       · trivial
       · safe_simp
     · apply HasTypeArmsQ.nil
       exact ⟨(output_annotation _).wf,(output_annotation _).sorted,(output_annotation _).declared⟩
 · exact (Tel.regular_context (Ctx.Regular.empty _ C) (fromList_annotation)).declared 0 _ rfl
 · simpa [fromListBody,headAlts,unguardedPats,Ty.shiftV,a] using list_exhaustive

theorem fromList_row_typed : fromListRow.BodyTyped safeProgram builtins := by
 refine ⟨_,rfl,?_,?_,fromList_annotation.range_empty,?_⟩
 · safe_simp
 · safe_simp
 · exact fromList_body

theorem nonempty_head_row_typed : nonemptyHeadRow.BodyTyped safeProgram builtins :=
 head_row_typed safeProgram builtins

/-- 全7本の同じRow.definitionを同じP.defsへ登録し、その本体を検査する。 -/
theorem registered_bodies : ∀ row ∈ bodyRows,
 ∃ d, safeProgram.defs row.name = some d ∧ row.definition = some d ∧
 d.tel = row.tel ∧ d.WellTyped safeProgram builtins := by
 intro row mem
 simp only [bodyRows,List.mem_cons,List.not_mem_nil,or_false] at mem
 rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
 all_goals first
  | obtain ⟨d,eq,typed⟩ := head_row_typed safeProgram builtins
    cases Option.some.inj eq
    exact ⟨_,rfl,rfl,rfl,typed⟩
  | obtain ⟨d,eq,typed⟩ := get_row_typed
    cases Option.some.inj eq
    exact ⟨_,rfl,rfl,rfl,typed⟩
  | obtain ⟨d,eq,typed⟩ := checked_row_typed
    cases Option.some.inj eq
    exact ⟨_,rfl,rfl,rfl,typed⟩
  | obtain ⟨d,eq,typed⟩ := same_row_typed
    cases Option.some.inj eq
    exact ⟨_,rfl,rfl,rfl,typed⟩
  | obtain ⟨d,eq,typed⟩ := fromList_row_typed
    cases Option.some.inj eq
    exact ⟨_,rfl,rfl,rfl,typed⟩
  | obtain ⟨d,eq,typed⟩ := toList_row_typed safeProgram builtins
    cases Option.some.inj eq
    exact ⟨_,rfl,rfl,rfl,typed⟩
  | obtain ⟨d,eq,typed⟩ := nonempty_head_row_typed
    cases Option.some.inj eq
    exact ⟨_,rfl,rfl,rfl,typed⟩

/-- 固定依存列と同じtparams/neffs/telを読む。ラベルは内部名である。 -/
theorem fixed_body_contracts :
 bodyRows.map (fun r => (r.tparams.length,r.neffs,r.tel)) =
 [(1,0,safeHead a),(1,0,safeGet a),(1,0,checkedGet names a),
 (2,0,sameLengthGet names a (.tvar 1)),(1,0,nonemptyFromList names a),
 (1,0,nonemptyToList a),(1,0,safeHead a)] := rfl

example {row} (mem : row ∈ bodyRows) :
 ∃ d, safeProgram.defs row.name = some d ∧ d.WellTyped safeProgram builtins := by
 obtain ⟨d,lookup,_,_,typed⟩ := registered_bodies row mem
 exact ⟨d,lookup,typed⟩
example {row} (mem : row ∈ bodyRows) :
 ∃ d, safeProgram.defs row.name = some d ∧ d.WellTyped safeProgram builtins ∧
 (d.tparams.length,d.neffs,d.tel) ∈
 [(1,0,safeHead a),(1,0,safeGet a),(1,0,checkedGet names a),
 (2,0,sameLengthGet names a (.tvar 1)),(1,0,nonemptyFromList names a),
 (1,0,nonemptyToList a),(1,0,safeHead a)] := by
 obtain ⟨d,lookup,eq,tel,typed⟩ := registered_bodies row mem
 have same : (d.tparams.length,d.neffs,d.tel)=(row.tparams.length,row.neffs,row.tel) := by
  cases row with
  | mk name params effects signature body impl relations =>
   cases impl <;> cases body <;> simp [StandardContracts.Row.definition] at eq
   subst d
   simpa [Def.tel] using congrArg (fun t => (params.length,effects,t)) (StandardContracts.signatureTel_rebuild signature)
 have hm : (d.tparams.length,d.neffs,d.tel) ∈ bodyRows.map (fun r => (r.tparams.length,r.neffs,r.tel)) :=
  List.mem_map.mpr ⟨row,mem,same.symm⟩
 rw [fixed_body_contracts] at hm
 exact ⟨d,lookup,typed,hm⟩
example {row} (mem : row ∈ declarationRows) :
 Ty.Annotation safeProgram row.tparams [] (.dependentFn row.tel) := declarations_annotation row mem

private def headDefinition : Def := ⟨C,0,["xs"],[nonempty a],a,Eff.empty,headBody, []⟩
private theorem head_reference {Γ Φ Q} :
 HasTypeVQ safeProgram builtins StoreTy.empty Q C Γ Φ
 (.fnRef headRow.name [a] []) (.dependentFn (safeHead a)) := by
 have lookup : safeProgram.defs headRow.name=some headDefinition := rfl
 have ns : NamesWF headDefinition.names headDefinition.params := by simp [headDefinition,NamesWF]
 have ad : Admissible builtins C Γ.length (TypeCtx.constraints headDefinition.tparams) 0
  (Qsig headDefinition.params headDefinition.ret headDefinition.eff) Q [a] [] headDefinition.eff := by
  refine ⟨?_,?_,rfl,?_,?_,?_,?_⟩
  · refine ⟨rfl,?_⟩
    rintro (_|i) t p ht hp
    · simp [headDefinition,C,a,TypeCtx.constraints,TypeCtx.valueParam,TParamDecl.constraints] at ht hp
      subst t; subst p; rfl
    · simp at ht
  all_goals simp [headDefinition]
  all_goals safe_simp
 have inst : SignatureInstance safeProgram C Γ headDefinition.tel
  (TypeCtx.kinds headDefinition.tparams) [a] [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try simp only [headDefinition]
  all_goals first
   | (solve | simp [a,Ty.RangesScoped])
   | (solve | safe_simp)
   | (solve | constructor <;> safe_simp)
   | (solve | intro t ht; cases List.mem_singleton.mp ht; constructor <;> safe_simp)
   | (solve | refine ⟨rfl,?_⟩; rintro (_|i) t k ht hk <;> safe_simp <;> subst_vars <;> safe_simp)
   | (solve | intro e he; cases he)
 have typed := HasTypeVQ.fun_empty (Ψ:=StoreTy.empty) (Φ:=Φ) lookup ns (by rfl) ad inst
 simpa [headDefinition,safeHead,headRow,nonempty,nonemptyType,nonemptyPredicate,a,
  Def.tel,signatureTel,instantiatedTel,Tel.bind,Tel.rawBind,Ty.rawBind,rawBindTys,
  Ty.bind,Ty.norm,Ty.normTys,Tel.norm,Eff.rawBind,Eff.norm,Eff.empty,rowFails,substAtoms_nil,
  instAtoms_nil,typeEnvAt,SubstEnv.up,Ty.shiftV,Ty.refineNorm,Ty.packRefinements,
  Ty.refinementPredicates,Pred.conjuncts,Pred.ofConjuncts,Ty.core,predBind,termBind,termBind?,upValues] using typed

/-- 同じP.defsの型付け済み定義を、通常の依存呼出し規則で実際に参照する。 -/
theorem head_reference_body : TelBodyTy safeProgram builtins StoreTy.empty (QTel (safeHead a)) C [] []
 (safeHead a) (.app (.fnRef headRow.name [a] []) [.var 0]) := by
 apply TelBodyTy.param
 apply TelBodyTy.done
 apply HasTypeCQ.C_DependentApp head_reference
 refine .param ⟨by safe_simp,by safe_simp,by safe_simp⟩ (.V_Var rfl (by intro b t e h; cases h)) ?_
 safe_simp
 apply HasTypeTelArgsQ.done
 constructor <;> safe_simp

example : TelBodyTy safeProgram builtins StoreTy.empty (QTel (safeHead a)) C [] []
 (safeHead a) (.app (.fnRef headRow.name [a] []) [.var 0]) := head_reference_body

/-- 固定した九つの精密getter。すべて同じ一変数の構成子パターンを使う。 -/
inductive PreciseGetter where
 | minimum | maximum | value | lengthMinimum | lengthMaximum | checkedLength | lengthValues | indexValue | indexValues
 deriving DecidableEq
def PreciseGetter.tel : PreciseGetter → Tel
 | .minimum => checkedIntegerProjection names 0
 | .maximum => checkedIntegerProjection names 1
 | .value => checkedIntegerProjection names 2
 | .lengthMinimum => checkedLengthProjection names a 0
 | .lengthMaximum => checkedLengthProjection names a 1
 | .checkedLength => InternalContracts.checkedLength names a
 | .lengthValues => checkedLengthValues names a
 | .indexValue => checkedIndexProjection names a
 | .indexValues => checkedIndexValues names a
def PreciseGetter.context : PreciseGetter → TypeCtx
 | .minimum => []
 | .maximum => []
 | .value => []
 | .lengthMinimum => C
 | .lengthMaximum => C
 | .checkedLength => C
 | .lengthValues => C
 | .indexValue => C
 | .indexValues => C
def PreciseGetter.owner : PreciseGetter → String
 | .minimum => names.checkedInteger
 | .maximum => names.checkedInteger
 | .value => names.checkedInteger
 | .lengthMinimum => names.checkedLength
 | .lengthMaximum => names.checkedLength
 | .checkedLength => names.checkedLength
 | .lengthValues => names.checkedLength
 | .indexValue => names.checkedIndex
 | .indexValues => names.checkedIndex
def PreciseGetter.fields : PreciseGetter → List Ty
 | .minimum => [.base .integer,.base .integer,.base .integer]
 | .maximum => [.base .integer,.base .integer,.base .integer]
 | .value => [.base .integer,.base .integer,.base .integer]
 | .lengthMinimum => [.base .integer,.base .integer,.base .integer,.list a]
 | .lengthMaximum => [.base .integer,.base .integer,.base .integer,.list a]
 | .checkedLength => [.base .integer,.base .integer,.base .integer,.list a]
 | .lengthValues => [.base .integer,.base .integer,.base .integer,.list a]
 | .indexValue => [.list a,.base .integer,a]
 | .indexValues => [.list a,.base .integer,a]
def PreciseGetter.position : PreciseGetter → Nat
 | .minimum => 0
 | .maximum => 1
 | .value => 2
 | .lengthMinimum => 0
 | .lengthMaximum => 1
 | .checkedLength => 2
 | .lengthValues => 3
 | .indexValue => 1
 | .indexValues => 0
def PreciseGetter.input (g : PreciseGetter) : Ty := g.tel.inputs.headD (.base .unit)
def PreciseGetter.carrier (g : PreciseGetter) : Ty := g.fields.getD g.position (.base .unit)
def PreciseGetter.pattern (g : PreciseGetter) : Pat := .con g.owner (g.fields.zipIdx.map fun (_,i) => if i=g.position then .var else .wild)
def PreciseGetter.alts (g : PreciseGetter) : List Alt := [⟨g.pattern,[0]⟩]
def PreciseGetter.measure : PreciseGetter → Option Measure
 | .minimum => none
 | .maximum => none
 | .value => none
 | .lengthMinimum => none
 | .lengthMaximum => none
 | .checkedLength => none
 | .lengthValues => some .listLength
 | .indexValue => none
 | .indexValues => some .listLength
def PreciseGetter.ref (g : PreciseGetter) : FieldRef := ⟨g.owner,g.owner,g.position,if g.measure.isSome then .list else .integer⟩
def PreciseGetter.links (g : PreciseGetter) : List FieldLink := [⟨0,0,[g.ref],g.measure,[],none,.integer,none⟩]
def PreciseGetter.body (g : PreciseGetter) : Comp := .match (.var 0) [.mk g.alts none (.ret (.var 0))]
def PreciseGetter.row (g : PreciseGetter) : StandardContracts.Row := ⟨"Range." ++ (match g with
 | .minimum => "minimum"
 | .maximum => "maximum"
 | .value => "value"
 | .lengthMinimum => "lengthMinimum"
 | .lengthMaximum => "lengthMaximum"
 | .checkedLength => "checkedLength"
 | .lengthValues => "lengthValues"
 | .indexValue => "indexValue"
 | .indexValues => "indexValues"
),g.context,0,g.tel,some g.body,.core,[]⟩
def PreciseGetter.all : List PreciseGetter := [.minimum,.maximum,.value,.lengthMinimum,.lengthMaximum,.checkedLength,.lengthValues,.indexValue,.indexValues]

local macro "precise_simp" : tactic => `(tactic|
 (simp_all [PreciseGetter.tel,PreciseGetter.context,PreciseGetter.owner,PreciseGetter.fields,
   PreciseGetter.position,PreciseGetter.input,PreciseGetter.carrier,PreciseGetter.pattern,
   PreciseGetter.alts,PreciseGetter.measure,PreciseGetter.ref,PreciseGetter.links,
   PreciseGetter.row,checkedIntegerProjection,checkedLengthProjection,checkedLength,
   checkedLengthValues,checkedIndexProjection,checkedIndexValues,checkedIntegerType,checkedLengthType,
   integerField,lengthField,lengthValues,viewTerm,fieldFacts,FieldLink.predicate,FieldLink.sort,fieldRelation,routeTerm,receiverTerm]
  <;> safe_simp))

private theorem precise_annotation (g : PreciseGetter) :
    Ty.Annotation safeProgram g.context [] (.dependentFn g.tel) := by
  cases g
  case minimum =>
    exact declarations_annotation ⟨"Range.minimum",[],0,checkedIntegerProjection names 0,none,.core,[]⟩
      (by simp [declarationRows,InternalContracts.all,List.zipIdx,a])
  case maximum =>
    exact declarations_annotation ⟨"Range.maximum",[],0,checkedIntegerProjection names 1,none,.core,[]⟩
      (by simp [declarationRows,InternalContracts.all,List.zipIdx,a])
  case value =>
    exact declarations_annotation ⟨"Range.value",[],0,checkedIntegerProjection names 2,none,.core,[]⟩
      (by simp [declarationRows,InternalContracts.all,List.zipIdx,a])
  case lengthMinimum =>
    exact declarations_annotation ⟨"Range.lengthMinimum",C,0,checkedLengthProjection names a 0,none,.core,[]⟩
      (by simp [declarationRows,InternalContracts.all,List.zipIdx,a])
  case lengthMaximum =>
    exact declarations_annotation ⟨"Range.lengthMaximum",C,0,checkedLengthProjection names a 1,none,.core,[]⟩
      (by simp [declarationRows,InternalContracts.all,List.zipIdx,a])
  case checkedLength =>
    exact declarations_annotation ⟨"Range.checkedLength",C,0,checkedLength names a,none,.core,[]⟩
      (by simp [declarationRows,InternalContracts.all,List.zipIdx,a])
  case lengthValues =>
    exact declarations_annotation ⟨"Range.lengthValues",C,0,checkedLengthValues names a,none,.core,[]⟩
      (by simp [declarationRows,InternalContracts.all,List.zipIdx,a])
  case indexValue =>
    exact declarations_annotation ⟨"Range.indexValue",C,0,checkedIndexProjection names a,none,.core,[]⟩
      (by simp [declarationRows,InternalContracts.all,List.zipIdx,a])
  case indexValues =>
    exact declarations_annotation ⟨"Range.indexValues",C,0,checkedIndexValues names a,none,.core,[]⟩
      (by simp [declarationRows,InternalContracts.all,List.zipIdx,a])

private theorem precise_alts (g : PreciseGetter) :
    AltsTy safeProgram g.alts g.input [g.carrier] := by
  cases g <;> refine ⟨by decide,rfl,?_,?_⟩
  all_goals first | (solve | intro alt h; cases Option.some.inj h; rfl) | skip
  case minimum.refine_2 =>
    intro alt h; cases List.mem_singleton.mp h
    refine ⟨[PreciseGetter.carrier .minimum],.P_Refined ?_,List.Perm.refl _,rfl⟩
    apply PatTy.P_Con (cd := ⟨names.checkedInteger,0,[.base .integer,.base .integer,.base .integer]⟩) (ts := []) rfl rfl
    · intro t ht; simp at ht; rcases ht with rfl | rfl | rfl <;> simp [Ty.WF]
    · exact (.cons .P_Var (.cons .P_Wild (.cons .P_Wild .nil)))
  case maximum.refine_2 =>
    intro alt h; cases List.mem_singleton.mp h
    refine ⟨[PreciseGetter.carrier .maximum],.P_Refined ?_,List.Perm.refl _,rfl⟩
    apply PatTy.P_Con (cd := ⟨names.checkedInteger,0,[.base .integer,.base .integer,.base .integer]⟩) (ts := []) rfl rfl
    · intro t ht; simp at ht; rcases ht with rfl | rfl | rfl <;> simp [Ty.WF]
    · exact (.cons .P_Wild (.cons .P_Var (.cons .P_Wild .nil)))
  case value.refine_2 =>
    intro alt h; cases List.mem_singleton.mp h
    refine ⟨[PreciseGetter.carrier .value],.P_Refined ?_,List.Perm.refl _,rfl⟩
    apply PatTy.P_Con (cd := ⟨names.checkedInteger,0,[.base .integer,.base .integer,.base .integer]⟩) (ts := []) rfl rfl
    · intro t ht; simp at ht; rcases ht with rfl | rfl | rfl <;> simp [Ty.WF]
    · exact (.cons .P_Wild (.cons .P_Wild (.cons .P_Var .nil)))
  case lengthMinimum.refine_2 =>
    intro alt h; cases List.mem_singleton.mp h
    refine ⟨[PreciseGetter.carrier .lengthMinimum],.P_Refined ?_,List.Perm.refl _,rfl⟩
    apply PatTy.P_Con (cd := ⟨names.checkedLength,1,[.base .integer,.base .integer,.base .integer,.list (.tvar 0)]⟩) (ts := [a]) rfl rfl
    · intro t ht; simp at ht; rcases ht with rfl | rfl | rfl | rfl <;> simp [Ty.WF]
    · exact (.cons .P_Var (.cons .P_Wild (.cons .P_Wild (.cons .P_Wild .nil))))
  case lengthMaximum.refine_2 =>
    intro alt h; cases List.mem_singleton.mp h
    refine ⟨[PreciseGetter.carrier .lengthMaximum],.P_Refined ?_,List.Perm.refl _,rfl⟩
    apply PatTy.P_Con (cd := ⟨names.checkedLength,1,[.base .integer,.base .integer,.base .integer,.list (.tvar 0)]⟩) (ts := [a]) rfl rfl
    · intro t ht; simp at ht; rcases ht with rfl | rfl | rfl | rfl <;> simp [Ty.WF]
    · exact (.cons .P_Wild (.cons .P_Var (.cons .P_Wild (.cons .P_Wild .nil))))
  case checkedLength.refine_2 =>
    intro alt h; cases List.mem_singleton.mp h
    refine ⟨[PreciseGetter.carrier .checkedLength],.P_Refined ?_,List.Perm.refl _,rfl⟩
    apply PatTy.P_Con (cd := ⟨names.checkedLength,1,[.base .integer,.base .integer,.base .integer,.list (.tvar 0)]⟩) (ts := [a]) rfl rfl
    · intro t ht; simp at ht; rcases ht with rfl | rfl | rfl | rfl <;> simp [Ty.WF]
    · exact (.cons .P_Wild (.cons .P_Wild (.cons .P_Var (.cons .P_Wild .nil))))
  case lengthValues.refine_2 =>
    intro alt h; cases List.mem_singleton.mp h
    refine ⟨[PreciseGetter.carrier .lengthValues],.P_Refined ?_,List.Perm.refl _,rfl⟩
    apply PatTy.P_Con (cd := ⟨names.checkedLength,1,[.base .integer,.base .integer,.base .integer,.list (.tvar 0)]⟩) (ts := [a]) rfl rfl
    · intro t ht; simp at ht; rcases ht with rfl | rfl | rfl | rfl <;> simp [Ty.WF]
    · exact (.cons .P_Wild (.cons .P_Wild (.cons .P_Wild (.cons .P_Var .nil))))
  case indexValue.refine_2 =>
    intro alt h; cases List.mem_singleton.mp h
    refine ⟨[PreciseGetter.carrier .indexValue],.P_Refined ?_,List.Perm.refl _,rfl⟩
    apply PatTy.P_Con (cd := ⟨names.checkedIndex,1,[.list (.tvar 0),.base .integer,.tvar 0]⟩) (ts := [a]) rfl rfl
    · intro t ht; simp at ht; rcases ht with rfl | rfl | rfl <;> simp [Ty.WF]
    · exact (.cons .P_Wild (.cons .P_Var (.cons .P_Wild .nil)))
  case indexValues.refine_2 =>
    intro alt h; cases List.mem_singleton.mp h
    refine ⟨[PreciseGetter.carrier .indexValues],.P_Refined ?_,List.Perm.refl _,rfl⟩
    apply PatTy.P_Con (cd := ⟨names.checkedIndex,1,[.list (.tvar 0),.base .integer,.tvar 0]⟩) (ts := [a]) rfl rfl
    · intro t ht; simp at ht; rcases ht with rfl | rfl | rfl <;> simp [Ty.WF]
    · exact (.cons .P_Var (.cons .P_Wild (.cons .P_Wild .nil)))

private theorem precise_links (g : PreciseGetter) : LinksValid g.alts 1 g.links := by
  intro link hl
  cases List.mem_singleton.mp hl
  cases g <;> refine ⟨_,rfl,⟨_,_,rfl⟩,by decide,rfl,?_,by decide⟩
  case refl.minimum => exact BinderPath.con (j := 0) (i := 0) rfl rfl rfl .var
  case refl.maximum => exact BinderPath.con (j := 1) (i := 0) rfl rfl rfl .var
  case refl.value => exact BinderPath.con (j := 2) (i := 0) rfl rfl rfl .var
  case refl.lengthMinimum => exact BinderPath.con (j := 0) (i := 0) rfl rfl rfl .var
  case refl.lengthMaximum => exact BinderPath.con (j := 1) (i := 0) rfl rfl rfl .var
  case refl.checkedLength => exact BinderPath.con (j := 2) (i := 0) rfl rfl rfl .var
  case refl.lengthValues => exact BinderPath.con (j := 3) (i := 0) rfl rfl rfl .var
  case refl.indexValue => exact BinderPath.con (j := 1) (i := 0) rfl rfl rfl .var
  case refl.indexValues => exact BinderPath.con (j := 0) (i := 0) rfl rfl rfl .var

private theorem precise_field_wf (g : PreciseGetter) :
    FactsWF safeProgram g.context (bindParams (Ctx.extend [] g.input) [g.carrier])
      (fieldFacts 1 (some (.var 0)) g.links) := by
  intro p hp
  cases List.mem_singleton.mp hp
  cases g <;> constructor <;> precise_simp
  all_goals
    refine ⟨_,_,_,Term.HasData.var rfl rfl,rfl,rfl,rfl,rfl,?_,rfl⟩
    simp [Ty.WF]


private theorem precise_only (g : PreciseGetter) {c cd}
    (lookup : safeProgram.cons c = some cd) (owner : cd.data = g.owner) :
    c = g.owner ∧ cd.args = g.fields := by
  have mem : (c,cd) ∈ constructors := by
    obtain ⟨before,after,eq,_⟩ := List.lookup_eq_some_iff.mp lookup
    rw [eq]
    exact List.mem_append_right _ List.mem_cons_self
  cases g <;> simp only [constructors,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  all_goals rcases mem with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals simp_all [PreciseGetter.owner,PreciseGetter.fields,names,a]

private theorem precise_exhaustive (g : PreciseGetter) :
    Exhaustive safeProgram g.input [g.pattern] := by
  intro v hv
  have hc := hv.core
  cases g
  case minimum =>
    change Inhabits safeProgram (.data names.checkedInteger []) v at hc
    rcases hc.data_inv _ _ rfl with ⟨c,tys,args,cd,rfl,lookup,owner,ntys,wf,fields⟩ | impossible
    · obtain ⟨ceq,feq⟩ := precise_only .minimum lookup owner
      subst c
      have cdEq : cd = ⟨names.checkedInteger,0,PreciseGetter.fields .minimum⟩ := Option.some.inj lookup.symm
      cases cdEq
      cases fields with | cons v0 fields =>
       cases fields with | cons v1 fields =>
        cases fields with | cons v2 fields =>
         cases fields
         exact ⟨PreciseGetter.pattern .minimum,by simp,by rfl⟩
    · simp [names] at impossible
  case maximum =>
    change Inhabits safeProgram (.data names.checkedInteger []) v at hc
    rcases hc.data_inv _ _ rfl with ⟨c,tys,args,cd,rfl,lookup,owner,ntys,wf,fields⟩ | impossible
    · obtain ⟨ceq,feq⟩ := precise_only .maximum lookup owner
      subst c
      have cdEq : cd = ⟨names.checkedInteger,0,PreciseGetter.fields .maximum⟩ := Option.some.inj lookup.symm
      cases cdEq
      cases fields with | cons v0 fields =>
       cases fields with | cons v1 fields =>
        cases fields with | cons v2 fields =>
         cases fields
         exact ⟨PreciseGetter.pattern .maximum,by simp,by rfl⟩
    · simp [names] at impossible
  case value =>
    change Inhabits safeProgram (.data names.checkedInteger []) v at hc
    rcases hc.data_inv _ _ rfl with ⟨c,tys,args,cd,rfl,lookup,owner,ntys,wf,fields⟩ | impossible
    · obtain ⟨ceq,feq⟩ := precise_only .value lookup owner
      subst c
      have cdEq : cd = ⟨names.checkedInteger,0,PreciseGetter.fields .value⟩ := Option.some.inj lookup.symm
      cases cdEq
      cases fields with | cons v0 fields =>
       cases fields with | cons v1 fields =>
        cases fields with | cons v2 fields =>
         cases fields
         exact ⟨PreciseGetter.pattern .value,by simp,by rfl⟩
    · simp [names] at impossible
  case lengthMinimum =>
    change Inhabits safeProgram (.data names.checkedLength [a]) v at hc
    rcases hc.data_inv _ _ rfl with ⟨c,tys,args,cd,rfl,lookup,owner,ntys,wf,fields⟩ | impossible
    · obtain ⟨ceq,feq⟩ := precise_only .lengthMinimum lookup owner
      subst c
      have cdEq : cd = ⟨names.checkedLength,1,PreciseGetter.fields .lengthMinimum⟩ := Option.some.inj lookup.symm
      cases cdEq
      cases fields with | cons v0 fields =>
       cases fields with | cons v1 fields =>
        cases fields with | cons v2 fields =>
         cases fields with | cons v3 fields =>
          cases fields
          exact ⟨PreciseGetter.pattern .lengthMinimum,by simp,by rfl⟩
    · simp [names] at impossible
  case lengthMaximum =>
    change Inhabits safeProgram (.data names.checkedLength [a]) v at hc
    rcases hc.data_inv _ _ rfl with ⟨c,tys,args,cd,rfl,lookup,owner,ntys,wf,fields⟩ | impossible
    · obtain ⟨ceq,feq⟩ := precise_only .lengthMaximum lookup owner
      subst c
      have cdEq : cd = ⟨names.checkedLength,1,PreciseGetter.fields .lengthMaximum⟩ := Option.some.inj lookup.symm
      cases cdEq
      cases fields with | cons v0 fields =>
       cases fields with | cons v1 fields =>
        cases fields with | cons v2 fields =>
         cases fields with | cons v3 fields =>
          cases fields
          exact ⟨PreciseGetter.pattern .lengthMaximum,by simp,by rfl⟩
    · simp [names] at impossible
  case checkedLength =>
    change Inhabits safeProgram (.data names.checkedLength [a]) v at hc
    rcases hc.data_inv _ _ rfl with ⟨c,tys,args,cd,rfl,lookup,owner,ntys,wf,fields⟩ | impossible
    · obtain ⟨ceq,feq⟩ := precise_only .checkedLength lookup owner
      subst c
      have cdEq : cd = ⟨names.checkedLength,1,PreciseGetter.fields .checkedLength⟩ := Option.some.inj lookup.symm
      cases cdEq
      cases fields with | cons v0 fields =>
       cases fields with | cons v1 fields =>
        cases fields with | cons v2 fields =>
         cases fields with | cons v3 fields =>
          cases fields
          exact ⟨PreciseGetter.pattern .checkedLength,by simp,by rfl⟩
    · simp [names] at impossible
  case lengthValues =>
    change Inhabits safeProgram (.data names.checkedLength [a]) v at hc
    rcases hc.data_inv _ _ rfl with ⟨c,tys,args,cd,rfl,lookup,owner,ntys,wf,fields⟩ | impossible
    · obtain ⟨ceq,feq⟩ := precise_only .lengthValues lookup owner
      subst c
      have cdEq : cd = ⟨names.checkedLength,1,PreciseGetter.fields .lengthValues⟩ := Option.some.inj lookup.symm
      cases cdEq
      cases fields with | cons v0 fields =>
       cases fields with | cons v1 fields =>
        cases fields with | cons v2 fields =>
         cases fields with | cons v3 fields =>
          cases fields
          exact ⟨PreciseGetter.pattern .lengthValues,by simp,by rfl⟩
    · simp [names] at impossible
  case indexValue =>
    change Inhabits safeProgram (.data names.checkedIndex [a]) v at hc
    rcases hc.data_inv _ _ rfl with ⟨c,tys,args,cd,rfl,lookup,owner,ntys,wf,fields⟩ | impossible
    · obtain ⟨ceq,feq⟩ := precise_only .indexValue lookup owner
      subst c
      have cdEq : cd = ⟨names.checkedIndex,1,PreciseGetter.fields .indexValue⟩ := Option.some.inj lookup.symm
      cases cdEq
      cases fields with | cons v0 fields =>
       cases fields with | cons v1 fields =>
        cases fields with | cons v2 fields =>
         cases fields
         exact ⟨PreciseGetter.pattern .indexValue,by simp,by rfl⟩
    · simp [names] at impossible
  case indexValues =>
    change Inhabits safeProgram (.data names.checkedIndex [a]) v at hc
    rcases hc.data_inv _ _ rfl with ⟨c,tys,args,cd,rfl,lookup,owner,ntys,wf,fields⟩ | impossible
    · obtain ⟨ceq,feq⟩ := precise_only .indexValues lookup owner
      subst c
      have cdEq : cd = ⟨names.checkedIndex,1,PreciseGetter.fields .indexValues⟩ := Option.some.inj lookup.symm
      cases cdEq
      cases fields with | cons v0 fields =>
       cases fields with | cons v1 fields =>
        cases fields with | cons v2 fields =>
         cases fields
         exact ⟨PreciseGetter.pattern .indexValues,by simp,by rfl⟩
    · simp [names] at impossible

private theorem precise_path_wf (g : PreciseGetter) :
    FactsWF safeProgram g.context (Ctx.extend [] g.input)
      (pathFacts (some (.var 0)) (matchedTests g.alts ++ excludedTests g.alts)) := by
  intro p hp
  have exactFacts : pathFacts (some (.var 0)) (matchedTests g.alts ++ excludedTests g.alts) =
      [.constructorIs (.var 0) g.owner,.not (.constructorIs (.var 0) g.owner)] := by cases g <;> rfl
  rw [exactFacts] at hp
  rcases List.mem_cons.mp hp with rfl | hp
  · cases g <;> constructor <;> precise_simp
    all_goals exact ⟨_,⟨_,Term.HasData.var rfl rfl⟩,_,rfl,rfl⟩
  · cases List.mem_singleton.mp hp
    cases g <;> constructor <;> precise_simp
    all_goals exact ⟨_,⟨_,Term.HasData.var rfl rfl⟩,_,rfl,rfl⟩

private def PreciseGetter.before (g : PreciseGetter) : Ctx := Ctx.extend [] g.input
private def PreciseGetter.armContext (g : PreciseGetter) : Ctx := bindParams g.before [g.carrier]
private def PreciseGetter.armConditions (g : PreciseGetter) : List Pred :=
    fieldFacts 1 (some (.var 0)) g.links ++ liftMany 1 (pathFacts (some (.var 0)) (matchedTests g.alts) ++ [])

private theorem precise_result_annotation (g : PreciseGetter) :
    Ty.Annotation safeProgram g.context g.before g.tel.result := by
  have ha := precise_annotation g
  cases g <;> exact ⟨ha.wf.2.1,ha.sorted.2.1,ha.declared.2.1⟩

private theorem precise_result_shift_annotation (g : PreciseGetter) :
    Ty.Annotation safeProgram g.context g.armContext (g.tel.result.shiftV 1 0) :=
  (ShiftMap.outer g.before [g.carrier]).annotation (precise_result_annotation g)


private theorem integer_symmetry {Ξ : List Pred} (x y : Term) (h : Entails [] .empty S Ξ (.eq x y)) : Entails [] .empty S Ξ (.eq y x) := by
  have checked : CertificateKernel.check [] .empty [] (.and (.eq (.var 0) (.var 1)) (.eq (.var 0) (.var 0)))
      (.eq (.var 1) (.var 0))
      (.substitute (.eq (.var 0) (.var 1)) (.var 0) (.var 1) (.hyp 0) (.use 1) .integer) = true := by decide
  exact Entails.checkedAt (fun i => if i=0 then some x else some y) (.nil _ _) (.empty _ _) checked (.and_intro h .eq_refl)

private theorem integer_lower {Ξ : List Pred} (x y z : Term)
    (h : Entails [] .empty S Ξ (.eq x y)) (r : Entails [] .empty S Ξ (.le z y)) : Entails [] .empty S Ξ (.le z x) := by
  have checked : CertificateKernel.check [] .empty [] (.and (.eq (.var 0) (.var 1)) (.le (.var 2) (.var 1)))
      (.le (.var 2) (.var 0))
      (.substitute (.le (.var 3) (.var 0)) (.var 1) (.var 0) (.symm (.hyp 0)) (.use 1) .integer) = true := by decide
  exact Entails.checkedAt (fun i => if i=0 then some x else if i=1 then some y else some z) (.nil _ _) (.empty _ _) checked (.and_intro h r)

private theorem integer_upper {Ξ : List Pred} (x y z : Term)
    (h : Entails [] .empty S Ξ (.eq x y)) (r : Entails [] .empty S Ξ (.le y z)) : Entails [] .empty S Ξ (.le x z) := by
  have checked : CertificateKernel.check [] .empty [] (.and (.eq (.var 0) (.var 1)) (.le (.var 1) (.var 2)))
      (.le (.var 0) (.var 2))
      (.substitute (.le (.var 0) (.var 3)) (.var 1) (.var 0) (.symm (.hyp 0)) (.use 1) .integer) = true := by decide
  exact Entails.checkedAt (fun i => if i=0 then some x else if i=1 then some y else some z) (.nil _ _) (.empty _ _) checked (.and_intro h r)

private theorem integer_strictUpper {Ξ : List Pred} (x y z : Term)
    (h : Entails [] .empty S Ξ (.eq x y)) (r : Entails [] .empty S Ξ (.lt y z)) : Entails [] .empty S Ξ (.lt x z) := by
  have checked : CertificateKernel.check [] .empty [] (.and (.eq (.var 0) (.var 1)) (.lt (.var 1) (.var 2)))
      (.lt (.var 0) (.var 2))
      (.substitute (.lt (.var 0) (.var 3)) (.var 1) (.var 0) (.symm (.hyp 0)) (.use 1) .integer) = true := by decide
  exact Entails.checkedAt (fun i => if i=0 then some x else if i=1 then some y else some z) (.nil _ _) (.empty _ _) checked (.and_intro h r)

private theorem integer_equality {Ξ : List Pred} (x y z : Term)
    (h : Entails [] .empty S Ξ (.eq x y)) (r : Entails [] .empty S Ξ (.eq y z)) : Entails [] .empty S Ξ (.eq x z) := by
  have checked : CertificateKernel.check [] .empty [] (.and (.eq (.var 0) (.var 1)) (.eq (.var 1) (.var 2)))
      (.eq (.var 0) (.var 2))
      (.substitute (.eq (.var 1) (.var 0)) (.var 1) (.var 2) (.hyp 1) (.use 0) .integer) = true := by decide
  exact Entails.checkedAt (fun i => if i=0 then some x else if i=1 then some y else some z) (.nil _ _) (.empty _ _) checked (.and_intro h r)

private theorem precise_length_entails :
    Entails [] .empty (Ctx.sortTable PreciseGetter.checkedLength.armContext) (PreciseGetter.checkedLength.armContext.facts ++ PreciseGetter.checkedLength.armConditions)
      (.and (.eq (.var 0) (lengthField names 2 (.var 1)))
        (.and (.eq (.var 0) (length (lengthValues names (.var 1))))
          (.and (.le (lengthField names 0 (.var 1)) (.var 0))
            (.le (.var 0) (lengthField names 1 (.var 1)))))) := by
  have field : Entails [] .empty (Ctx.sortTable PreciseGetter.checkedLength.armContext) (PreciseGetter.checkedLength.armContext.facts ++ PreciseGetter.checkedLength.armConditions)
      (.eq (.var 0) (lengthField names 2 (.var 1))) := .hyp (List.mem_append_right _ List.mem_cons_self)
  have stored : Entails [] .empty (Ctx.sortTable PreciseGetter.checkedLength.armContext) (PreciseGetter.checkedLength.armContext.facts ++ PreciseGetter.checkedLength.armConditions)
      (.eq (lengthField names 2 (.var 1)) (length (lengthValues names (.var 1)))) := by
    apply Entails.hyp
    apply List.mem_append_left
    apply Ctx.mem_facts.mpr
    refine ⟨1,PreciseGetter.input .checkedLength,(.eq (lengthField names 2 (.var 0)) (length (lengthValues names (.var 0)))),rfl,?_,rfl⟩
    precise_simp
    simp [Ty.assume,Ty.carrierFacts,Ty.refinementPredicates,Pred.conjuncts,Ty.core]
  have lower : Entails [] .empty (Ctx.sortTable PreciseGetter.checkedLength.armContext) (PreciseGetter.checkedLength.armContext.facts ++ PreciseGetter.checkedLength.armConditions)
      (.le (lengthField names 0 (.var 1)) (lengthField names 2 (.var 1))) := by
    apply Entails.hyp
    apply List.mem_append_left
    apply Ctx.mem_facts.mpr
    refine ⟨1,PreciseGetter.input .checkedLength,(.le (lengthField names 0 (.var 0)) (lengthField names 2 (.var 0))),rfl,?_,rfl⟩
    precise_simp
    simp [Ty.assume,Ty.carrierFacts,Ty.refinementPredicates,Pred.conjuncts,Ty.core]
  have upper : Entails [] .empty (Ctx.sortTable PreciseGetter.checkedLength.armContext) (PreciseGetter.checkedLength.armContext.facts ++ PreciseGetter.checkedLength.armConditions)
      (.le (lengthField names 2 (.var 1)) (lengthField names 1 (.var 1))) := by
    apply Entails.hyp
    apply List.mem_append_left
    apply Ctx.mem_facts.mpr
    refine ⟨1,PreciseGetter.input .checkedLength,(.le (lengthField names 2 (.var 0)) (lengthField names 1 (.var 0))),rfl,?_,rfl⟩
    precise_simp
    simp [Ty.assume,Ty.carrierFacts,Ty.refinementPredicates,Pred.conjuncts,Ty.core]
  exact .and_intro field (.and_intro (integer_equality _ _ _ field stored)
    (.and_intro (integer_lower _ _ _ field lower) (integer_upper _ _ _ field upper)))

private theorem precise_values_entails :
    Entails [] .empty (Ctx.sortTable PreciseGetter.lengthValues.armContext) (PreciseGetter.lengthValues.armContext.facts ++ PreciseGetter.lengthValues.armConditions)
      (.and (.eq (length (.var 0)) (lengthField names 2 (.var 1)))
        (.and (.le (lengthField names 0 (.var 1)) (length (.var 0)))
          (.le (length (.var 0)) (lengthField names 1 (.var 1))))) := by
  have field : Entails [] .empty (Ctx.sortTable PreciseGetter.lengthValues.armContext) (PreciseGetter.lengthValues.armContext.facts ++ PreciseGetter.lengthValues.armConditions)
      (.eq (length (.var 0)) (length (lengthValues names (.var 1)))) := .hyp (List.mem_append_right _ List.mem_cons_self)
  have stored : Entails [] .empty (Ctx.sortTable PreciseGetter.lengthValues.armContext) (PreciseGetter.lengthValues.armContext.facts ++ PreciseGetter.lengthValues.armConditions)
      (.eq (lengthField names 2 (.var 1)) (length (lengthValues names (.var 1)))) := by
    apply Entails.hyp
    apply List.mem_append_left
    apply Ctx.mem_facts.mpr
    refine ⟨1,PreciseGetter.input .lengthValues,(.eq (lengthField names 2 (.var 0)) (length (lengthValues names (.var 0)))),rfl,?_,rfl⟩
    precise_simp
    simp [Ty.assume,Ty.carrierFacts,Ty.refinementPredicates,Pred.conjuncts,Ty.core]
  have lower : Entails [] .empty (Ctx.sortTable PreciseGetter.lengthValues.armContext) (PreciseGetter.lengthValues.armContext.facts ++ PreciseGetter.lengthValues.armConditions)
      (.le (lengthField names 0 (.var 1)) (lengthField names 2 (.var 1))) := by
    apply Entails.hyp
    apply List.mem_append_left
    apply Ctx.mem_facts.mpr
    refine ⟨1,PreciseGetter.input .lengthValues,(.le (lengthField names 0 (.var 0)) (lengthField names 2 (.var 0))),rfl,?_,rfl⟩
    precise_simp
    simp [Ty.assume,Ty.carrierFacts,Ty.refinementPredicates,Pred.conjuncts,Ty.core]
  have upper : Entails [] .empty (Ctx.sortTable PreciseGetter.lengthValues.armContext) (PreciseGetter.lengthValues.armContext.facts ++ PreciseGetter.lengthValues.armConditions)
      (.le (lengthField names 2 (.var 1)) (lengthField names 1 (.var 1))) := by
    apply Entails.hyp
    apply List.mem_append_left
    apply Ctx.mem_facts.mpr
    refine ⟨1,PreciseGetter.input .lengthValues,(.le (lengthField names 2 (.var 0)) (lengthField names 1 (.var 0))),rfl,?_,rfl⟩
    precise_simp
    simp [Ty.assume,Ty.carrierFacts,Ty.refinementPredicates,Pred.conjuncts,Ty.core]
  have equal := integer_equality _ _ _ field (integer_symmetry _ _ stored)
  exact .and_intro equal (.and_intro (integer_lower _ _ _ equal lower) (integer_upper _ _ _ equal upper))

private theorem precise_index_entails :
    Entails [] .empty (Ctx.sortTable PreciseGetter.indexValue.armContext) (PreciseGetter.indexValue.armContext.facts ++ PreciseGetter.indexValue.armConditions)
      (.and (.eq (.var 0) (indexValue names (.var 1)))
        (.and (.le (.integer 0) (.var 0)) (.lt (.var 0) (length (indexValues names (.var 1)))))) := by
  have field : Entails [] .empty (Ctx.sortTable PreciseGetter.indexValue.armContext) (PreciseGetter.indexValue.armContext.facts ++ PreciseGetter.indexValue.armConditions)
      (.eq (.var 0) (indexValue names (.var 1))) := .hyp (List.mem_append_right _ List.mem_cons_self)
  have lower : Entails [] .empty (Ctx.sortTable PreciseGetter.indexValue.armContext) (PreciseGetter.indexValue.armContext.facts ++ PreciseGetter.indexValue.armConditions)
      (.le (.integer 0) (indexValue names (.var 1))) := by
    apply Entails.hyp
    apply List.mem_append_left
    apply Ctx.mem_facts.mpr
    refine ⟨1,PreciseGetter.input .indexValue,(.le (.integer 0) (indexValue names (.var 0))),rfl,?_,rfl⟩
    precise_simp
    simp [Ty.assume,Ty.carrierFacts,Ty.refinementPredicates,Pred.conjuncts,Ty.core]
  have upper : Entails [] .empty (Ctx.sortTable PreciseGetter.indexValue.armContext) (PreciseGetter.indexValue.armContext.facts ++ PreciseGetter.indexValue.armConditions)
      (.lt (indexValue names (.var 1)) (length (indexValues names (.var 1)))) := by
    apply Entails.hyp
    apply List.mem_append_left
    apply Ctx.mem_facts.mpr
    refine ⟨1,PreciseGetter.input .indexValue,(.lt (indexValue names (.var 0)) (length (indexValues names (.var 0)))),rfl,?_,rfl⟩
    precise_simp
    simp [Ty.assume,Ty.carrierFacts,Ty.refinementPredicates,Pred.conjuncts,Ty.core]
  exact .and_intro field (.and_intro (integer_lower _ _ _ field lower) (integer_strictUpper _ _ _ field upper))

private theorem precise_return (g : PreciseGetter) (Q : NoFailCtx) (R : Option Ty) (L : LocalCtx) :
    HasTypeCQ safeProgram builtins StoreTy.empty Q g.context g.armContext g.armConditions
      R (.ret (.var 0)) (g.tel.result.shiftV 1 0) Eff.empty L := by
  apply HasTypeCQ.C_Return
  have ha := precise_result_shift_annotation g
  cases g
  case minimum =>
    apply HasTypeVQ.V_Refine₀ (t := .var 0) (sort := .integer)
      (HasTypeVQ.V_Var (a := PreciseGetter.carrier .minimum) rfl (by intro b t e h; cases h)) rfl rfl
    · exact ha.sorted.2
    · exact ha.wf.2.1
    · change Entails [] .empty _ _ _
      first | exact .hyp (List.mem_append_right _ (List.mem_cons_self)) | skip
    · exact ha.declared.1
    · exact ha.declared.2
  case maximum =>
    apply HasTypeVQ.V_Refine₀ (t := .var 0) (sort := .integer)
      (HasTypeVQ.V_Var (a := PreciseGetter.carrier .maximum) rfl (by intro b t e h; cases h)) rfl rfl
    · exact ha.sorted.2
    · exact ha.wf.2.1
    · change Entails [] .empty _ _ _
      first | exact .hyp (List.mem_append_right _ (List.mem_cons_self)) | skip
    · exact ha.declared.1
    · exact ha.declared.2
  case value =>
    apply HasTypeVQ.V_Refine₀ (t := .var 0) (sort := .integer)
      (HasTypeVQ.V_Var (a := PreciseGetter.carrier .value) rfl (by intro b t e h; cases h)) rfl rfl
    · exact ha.sorted.2
    · exact ha.wf.2.1
    · change Entails [] .empty _ _ _
      first | exact .hyp (List.mem_append_right _ (List.mem_cons_self)) | skip
    · exact ha.declared.1
    · exact ha.declared.2
  case lengthMinimum =>
    apply HasTypeVQ.V_Refine₀ (t := .var 0) (sort := .integer)
      (HasTypeVQ.V_Var (a := PreciseGetter.carrier .lengthMinimum) rfl (by intro b t e h; cases h)) rfl rfl
    · exact ha.sorted.2
    · exact ha.wf.2.1
    · change Entails [] .empty _ _ _
      first | exact .hyp (List.mem_append_right _ (List.mem_cons_self)) | skip
    · exact ha.declared.1
    · exact ha.declared.2
  case lengthMaximum =>
    apply HasTypeVQ.V_Refine₀ (t := .var 0) (sort := .integer)
      (HasTypeVQ.V_Var (a := PreciseGetter.carrier .lengthMaximum) rfl (by intro b t e h; cases h)) rfl rfl
    · exact ha.sorted.2
    · exact ha.wf.2.1
    · change Entails [] .empty _ _ _
      first | exact .hyp (List.mem_append_right _ (List.mem_cons_self)) | skip
    · exact ha.declared.1
    · exact ha.declared.2
  case checkedLength =>
    apply HasTypeVQ.V_Refine₀ (t := .var 0) (sort := .integer)
      (HasTypeVQ.V_Var (a := PreciseGetter.carrier .checkedLength) rfl (by intro b t e h; cases h)) rfl rfl
    · exact ha.sorted.2
    · exact ha.wf.2.1
    · change Entails [] .empty _ _ _
      simpa [PreciseGetter.tel,checkedLength,checkedLengthValues,checkedIndexProjection,Ty.shiftV,Pred.open,openingEnv,predBind,termBind,termBind?,upValues,integerField,lengthField,lengthValues,indexValue,indexValues,getField,length] using precise_length_entails
    · exact ha.declared.1
    · exact ha.declared.2
  case lengthValues =>
    apply HasTypeVQ.V_Refine₀ (t := .var 0) (sort := .list)
      (HasTypeVQ.V_Var (a := PreciseGetter.carrier .lengthValues) rfl (by intro b t e h; cases h)) rfl rfl
    · exact ha.sorted.2
    · exact ha.wf.2.1
    · change Entails [] .empty _ _ _
      simpa [PreciseGetter.tel,checkedLength,checkedLengthValues,checkedIndexProjection,Ty.shiftV,Pred.open,openingEnv,predBind,termBind,termBind?,upValues,integerField,lengthField,lengthValues,indexValue,indexValues,getField,length] using precise_values_entails
    · exact ha.declared.1
    · exact ha.declared.2
  case indexValue =>
    apply HasTypeVQ.V_Refine₀ (t := .var 0) (sort := .integer)
      (HasTypeVQ.V_Var (a := PreciseGetter.carrier .indexValue) rfl (by intro b t e h; cases h)) rfl rfl
    · exact ha.sorted.2
    · exact ha.wf.2.1
    · change Entails [] .empty _ _ _
      simpa [PreciseGetter.tel,checkedLength,checkedLengthValues,checkedIndexProjection,Ty.shiftV,Pred.open,openingEnv,predBind,termBind,termBind?,upValues,integerField,lengthField,lengthValues,indexValue,indexValues,getField,length] using precise_index_entails
    · exact ha.declared.1
    · exact ha.declared.2
  case indexValues =>
    apply HasTypeVQ.V_Refine₀ (t := .var 0) (sort := .list)
      (HasTypeVQ.V_Var (a := PreciseGetter.carrier .indexValues) rfl (by intro b t e h; cases h)) rfl rfl
    · exact ha.sorted.2
    · exact ha.wf.2.1
    · change Entails [] .empty _ _ _
      first | exact .hyp (List.mem_append_right _ (List.mem_cons_self)) | skip
    · exact ha.declared.1
    · exact ha.declared.2

private theorem precise_body (g : PreciseGetter) :
    TelBodyTy safeProgram builtins StoreTy.empty (QTel g.tel) g.context [] [] g.tel g.body := by
  cases htel : g.tel with
  | done r e => cases g <;> cases htel
  | param label input rest =>
    have hinput : input = g.input := by cases g <;> cases htel <;> rfl
    have hrest : rest = .done g.tel.result Eff.empty := by cases g <;> cases htel <;> rfl
    rw [hinput,hrest]
    apply TelBodyTy.param
    apply TelBodyTy.done
    apply HasTypeCQ.C_Match (obs := some (.var 0))
    · exact .V_Var (a := g.input) (by cases g <;> rfl) (by cases g <;> intro b t e h <;> cases h)
    · intro t ht
      cases Option.some.inj ht
      refine ⟨rfl,.data,?_⟩
      have lookup : (Ctx.extend [] g.input)[0]? = some (some g.input) := by cases g <;> rfl
      have ordinary : Ordinary g.input := by cases g <;> intro b t e h <;> cases h
      exact ⟨⟨g.input,lookup,ordinary⟩,g.input,lookup,by cases g <;> rfl⟩
    · exact .plain (precise_alts g) (precise_links g) (precise_field_wf g)
        (precise_path_wf g) (precise_return g _ _ _) (.nil (precise_result_annotation g))
    · have hr := Tel.regular_context (Ctx.Regular.empty safeProgram g.context) (precise_annotation g)
      rw [htel,hinput,hrest] at hr
      exact hr.declared 0 _ (by cases g <;> rfl)
    · simpa only [PreciseGetter.body,unguardedPats,PreciseGetter.alts,List.map_cons,List.map_nil,List.append_nil] using precise_exhaustive g

/-- 固定19行のうち精密getter九行を、同じ依存列と実本体で検査する。 -/
theorem precise_row_typed (g : PreciseGetter) : g.row.BodyTyped safeProgram builtins := by
  refine ⟨_,rfl,?_,?_,?_,?_⟩
  · cases g <;> precise_simp
  · cases g <;> precise_simp
    all_goals first
      | exact TyCon.arity_data checkedInteger_arity
      | exact TyCon.arity_data checkedLength_arity
      | exact TyCon.arity_data checkedIndex_arity
  · simpa only [PreciseGetter.row,Def.tel,StandardContracts.signatureTel_rebuild] using (precise_annotation g).range_empty
  · simpa only [PreciseGetter.row,Def.tel,StandardContracts.signatureTel_rebuild,telBodyTyR_nil] using precise_body g

/-- 九行を同じ有限の表で読み、追加の意味論的仮定を要求しない。 -/
theorem precise_rows_typed : ∀ g ∈ PreciseGetter.all, g.row.BodyTyped safeProgram builtins :=
  fun g _ => precise_row_typed g

example : PreciseGetter.minimum.row.BodyTyped safeProgram builtins := precise_row_typed .minimum
example : PreciseGetter.lengthValues.row.BodyTyped safeProgram builtins := precise_row_typed .lengthValues
example : PreciseGetter.indexValue.row.BodyTyped safeProgram builtins := precise_row_typed .indexValue

/-! ## 公開の NonEmptyList.tail の精密な本体 -/

/-- 公開の `NonEmptyList.tail` の依存列。公開の引数名 value を保ち、型は `safeTail` と同じ
（非空の列を受け、長さが一つ少ない列を返す）。 -/
def publicTailTel : Tel := .param "value" (nonempty a)
  (.done (.refined (.list (a.shiftV 1 0))
    (.eq (length (.var 0)) (.add (length (.var 1)) (.integer (-1))))) Eff.empty)

/-- 名前の欄を除き、`safeTail` と同じ入力・結果・効果を持つ。 -/
theorem publicTailTel_contract :
    publicTailTel.inputs = (safeTail a).inputs ∧ publicTailTel.result = (safeTail a).result ∧
      publicTailTel.effect = (safeTail a).effect := ⟨rfl, rfl, rfl⟩

/-- 合成表の `List.tail` の応答を読む本体。`Some` の欄の長さは入力の長さから1を引いた値である。
`None` の腕は `List.tail` の契約（`None` なら入力が空）と引数の非空の篩が矛盾するので、型の上で
届かない。 -/
def publicTailBody : Comp := .letIn (.app (.prim "List.tail" [a] [] []) [.var 0])
  (.match (.var 0)
    [.mk [⟨.con "Option.None" [],[]⟩] none (.ret (.list [])),
     .mk [⟨.con "Option.Some" [.var],[0]⟩] none (.ret (.var 0))])

/-- 公開名を鍵とする精密な本体の行（合成表の b032）。 -/
def publicTailRow : StandardContracts.Row :=
  ⟨"NonEmptyList.tail",C,0,publicTailTel,some publicTailBody,.core,[.nonempty,.listAccess]⟩

/-! ## 公開の NonEmptyList.fromList・toList・head の精密な本体

型の名前 `NonEmptyList[T]` は篩付きの List の別名 `List[T]{xs | 0 < List.length(xs)}`（`nonemptyType T`）として
読む（設計書 03-06「NonEmptyList」）。三つの公開名の行は、内部の安全な入口（`fromListRow`・`toListRow`・`headRow`）
と同じ本体と型を持ち、公開の引数名（`values`・`value`）だけが違う。名目の record（`first`・`rest`）を読まない。 -/

/-- 公開の `NonEmptyList.fromList` の依存列。公開の引数名 values を保ち、型は `nonemptyFromList` と同じ。 -/
def publicFromListTel : Tel := .param "values" (.list a)
  (.done (.data names.result [nonempty (a.shiftV 1 0), .data names.emptyListError []]) Eff.empty)

/-- 公開の `NonEmptyList.toList` の依存列。公開の引数名 value を保ち、型は `nonemptyToList` と同じ。 -/
def publicToListTel : Tel := .param "value" (nonempty a)
  (.done (.refined (.list (a.shiftV 1 0))
    (.and (.lt (.integer 0) (length (.var 0))) (.eq (length (.var 0)) (length (.var 1))))) Eff.empty)

/-- 公開の `NonEmptyList.head` の依存列。公開の引数名 value を保ち、型は `safeHead` と同じ。 -/
def publicHeadTel : Tel := .param "value" (nonempty a) (.done (a.shiftV 1 0) Eff.empty)

/-- 名前の欄を除き、三つの公開の依存列は内部の契約と同じ入力・結果・効果を持つ。 -/
theorem publicNonempty_contracts :
    (publicFromListTel.inputs = (nonemptyFromList names a).inputs ∧
      publicFromListTel.result = (nonemptyFromList names a).result ∧
      publicFromListTel.effect = (nonemptyFromList names a).effect) ∧
    (publicToListTel.inputs = (nonemptyToList a).inputs ∧
      publicToListTel.result = (nonemptyToList a).result ∧
      publicToListTel.effect = (nonemptyToList a).effect) ∧
    (publicHeadTel.inputs = (safeHead a).inputs ∧ publicHeadTel.result = (safeHead a).result ∧
      publicHeadTel.effect = (safeHead a).effect) :=
  ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩

/-- 公開名を鍵とする精密な本体の行（合成表の b029）。本体は `fromListRow` と同じ。 -/
def publicFromListRow : StandardContracts.Row :=
  ⟨"NonEmptyList.fromList",C,0,publicFromListTel,some fromListBody,.core,[.nonempty]⟩
/-- 公開名を鍵とする精密な本体の行（合成表の b030）。本体は `toListRow` と同じ。 -/
def publicToListRow : StandardContracts.Row :=
  ⟨"NonEmptyList.toList",C,0,publicToListTel,some toListBody,.core,[.nonempty]⟩
/-- 公開名を鍵とする精密な本体の行（合成表の b031）。本体は `headRow` と同じ。 -/
def publicHeadRow : StandardContracts.Row :=
  ⟨"NonEmptyList.head",C,0,publicHeadTel,some headBody,.core,[.nonempty]⟩

private theorem publicHead_annotation {P} : Ty.Annotation P C [] (.dependentFn publicHeadTel) := by
 unfold publicHeadTel a
 constructor
 · simp [publicHeadTel,a,safeHead,safeGet,safeTail,checkedGet,sameLengthGet,checkedIntegerProjection,checkedLengthProjection,checkedLength,checkedLengthValues,checkedIndexProjection,checkedIndexValues,nonemptyFromList,nonemptyToList,nonemptyMap,nonnegativeIndex,nonempty,nonemptyType,nonemptyPredicate,checkedIntegerType,checkedLengthType,checkedIndexType,integerField,lengthField,lengthValues,indexValue,indexValues,getField,length,NamesWF,Ty.WF,Tel.WF,Ty.WFList,Pred.WF,Pred.VarsIn,Term.VarsIn,Ty.NotContCore,Ty.core,Eff.WF,Eff.Canonical,Eff.empty,Eff.norm,Eff.shiftV,predBind,termBind,Ty.shiftV,C]
 · simp [publicHeadTel,a,safeHead,safeGet,safeTail,checkedGet,sameLengthGet,checkedIntegerProjection,checkedLengthProjection,checkedLength,checkedLengthValues,checkedIndexProjection,checkedIndexValues,nonemptyFromList,nonemptyToList,nonemptyMap,nonnegativeIndex,nonempty,nonemptyType,nonemptyPredicate,checkedIntegerType,checkedLengthType,checkedIndexType,integerField,lengthField,lengthValues,indexValue,indexValues,getField,length,Ty.Sorted,Tel.Sorted,Pred.Sorted,Term.HasSort,Term.References,Term.VarsIn,Term.Shape,Ctx.Readable,Ordinary,Ty.core,Ty.HasSort,Ty.sort?,Ctx.extend,Eff.shiftV,predBind,termBind,Ty.shiftV,Measure.input,Measure.output,sortedEff,sortedTys,Eff.empty]
 · simp [publicHeadTel,a,safeHead,safeGet,safeTail,checkedGet,sameLengthGet,checkedIntegerProjection,checkedLengthProjection,checkedLength,checkedLengthValues,checkedIndexProjection,checkedIndexValues,nonemptyFromList,nonemptyToList,nonemptyMap,nonnegativeIndex,nonempty,nonemptyType,nonemptyPredicate,checkedIntegerType,checkedLengthType,checkedIndexType,integerField,lengthField,lengthValues,indexValue,indexValues,getField,length,Ty.Declared,Tel.Declared,Pred.Declared,Term.Declared,Ctx.declarationSelf,Ctx.Readable,Ordinary,Ty.core,Ctx.extend,Eff.shiftV,predBind,termBind,Ty.shiftV,declaredEff,declaredTys,Eff.empty]
   all_goals repeat' apply And.intro
   all_goals
     refine ⟨_, _, _, Term.HasData.var (by rfl) (by rfl), by rfl, rfl, by rfl, by rfl, ?_, ?_⟩
     · simp [Ty.WF]
     · rfl

private theorem publicToList_annotation {P} : Ty.Annotation P C [] (.dependentFn publicToListTel) := by
 unfold publicToListTel a
 constructor
 · simp [publicToListTel,a,safeHead,safeGet,safeTail,checkedGet,sameLengthGet,checkedIntegerProjection,checkedLengthProjection,checkedLength,checkedLengthValues,checkedIndexProjection,checkedIndexValues,nonemptyFromList,nonemptyToList,nonemptyMap,nonnegativeIndex,nonempty,nonemptyType,nonemptyPredicate,checkedIntegerType,checkedLengthType,checkedIndexType,integerField,lengthField,lengthValues,indexValue,indexValues,getField,length,NamesWF,Ty.WF,Tel.WF,Ty.WFList,Pred.WF,Pred.VarsIn,Term.VarsIn,Ty.NotContCore,Ty.core,Eff.WF,Eff.Canonical,Eff.empty,Eff.norm,Eff.shiftV,predBind,termBind,Ty.shiftV,C]
 · simp [publicToListTel,a,safeHead,safeGet,safeTail,checkedGet,sameLengthGet,checkedIntegerProjection,checkedLengthProjection,checkedLength,checkedLengthValues,checkedIndexProjection,checkedIndexValues,nonemptyFromList,nonemptyToList,nonemptyMap,nonnegativeIndex,nonempty,nonemptyType,nonemptyPredicate,checkedIntegerType,checkedLengthType,checkedIndexType,integerField,lengthField,lengthValues,indexValue,indexValues,getField,length,Ty.Sorted,Tel.Sorted,Pred.Sorted,Term.HasSort,Term.References,Term.VarsIn,Term.Shape,Ctx.Readable,Ordinary,Ty.core,Ty.HasSort,Ty.sort?,Ctx.extend,Eff.shiftV,predBind,termBind,Ty.shiftV,Measure.input,Measure.output,sortedEff,sortedTys,Eff.empty]
 · simp [publicToListTel,a,safeHead,safeGet,safeTail,checkedGet,sameLengthGet,checkedIntegerProjection,checkedLengthProjection,checkedLength,checkedLengthValues,checkedIndexProjection,checkedIndexValues,nonemptyFromList,nonemptyToList,nonemptyMap,nonnegativeIndex,nonempty,nonemptyType,nonemptyPredicate,checkedIntegerType,checkedLengthType,checkedIndexType,integerField,lengthField,lengthValues,indexValue,indexValues,getField,length,Ty.Declared,Tel.Declared,Pred.Declared,Term.Declared,Ctx.declarationSelf,Ctx.Readable,Ordinary,Ty.core,Ctx.extend,Eff.shiftV,predBind,termBind,Ty.shiftV,declaredEff,declaredTys,Eff.empty]
   all_goals repeat' apply And.intro
   all_goals
     refine ⟨_, _, _, Term.HasData.var (by rfl) (by rfl), by rfl, rfl, by rfl, by rfl, ?_, ?_⟩
     · simp [Ty.WF]
     · rfl

/-- 公開名 value の toList の本体は、内部の toList と同じ判断で型付く（`TelBodyTy.param` は引数名を読まない）。 -/
theorem publicToList_row_typed (P : Program) (B : Builtins) : publicToListRow.BodyTyped P B := by
 obtain ⟨d,hd,_,kinds,_,body⟩ := toList_row_typed P B
 simp only [toListRow,StandardContracts.Row.definition,Option.some.injEq] at hd
 subst hd
 change TelBodyTy P B StoreTy.empty (QTel (nonemptyToList a)) C [] [] (nonemptyToList a) toListBody at body
 refine ⟨_,rfl,?_,kinds,publicToList_annotation.range_empty,?_⟩
 · simp [publicToListRow,publicToListTel,Tel.names,Tel.inputs,NamesWF]
 · change TelBodyTy P B StoreTy.empty (QTel publicToListTel) C [] [] publicToListTel toListBody
   cases body with
   | param tail => exact .param tail

/-- 公開名 value の head の本体は、内部の head と同じ判断で型付く。 -/
theorem publicHead_row_typed (P : Program) (B : Builtins) : publicHeadRow.BodyTyped P B := by
 obtain ⟨d,hd,_,kinds,_,body⟩ := head_row_typed P B
 simp only [headRow,StandardContracts.Row.definition,Option.some.injEq] at hd
 subst hd
 change TelBodyTy P B StoreTy.empty (QTel (safeHead a)) C [] [] (safeHead a) headBody at body
 refine ⟨_,rfl,?_,kinds,publicHead_annotation.range_empty,?_⟩
 · simp [publicHeadRow,publicHeadTel,Tel.names,Tel.inputs,NamesWF]
 · change TelBodyTy P B StoreTy.empty (QTel publicHeadTel) C [] [] publicHeadTel headBody
   cases body with
   | param tail => exact .param tail

end
end Benitoite.Release.Refinement.StandardSafe

/-! ## Checked系の検査関数の篩付き本体 -/
namespace Benitoite.Release.Refinement.StandardSafe.Checks
open InternalContracts StandardOrdinaryCoreProgram
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
inductive Kind where
 | integer | length | index
 deriving DecidableEq

def Kind.api : Kind → API
 | .integer => .checkInteger | .length => .checkLength | .index => .checkIndex
def Kind.context (k : Kind) : TypeCtx := k.api.context
def Kind.tel : Kind → Tel
 | .integer => checkInteger names | .length => checkLength names (.tvar 0) | .index => checkIndex names (.tvar 0)
def Kind.success : Kind → Ty
 | .integer => checkedIntegerType names
 | .length => checkedLengthType names (.tvar 0)
 | .index => checkedIndexType names (.tvar 0)
def Kind.carrier (k : Kind) : Ty := k.success.core
def Kind.error : Kind → Ty
 | .integer => .data "Benitoite.Range.RangeError" []
 | .length => .data "Benitoite.Range.LengthError" []
 | .index => .data "Benitoite.Range.IndexError" []
def Kind.result (k : Kind) : Ty := .data names.result [k.success,k.error]
def checkError : Ty := .data "Refinement.CheckError" []
def Kind.checked (k : Kind) : Ty := .data "Result" [k.success,checkError]

/-- 合成表へ接続する際に供給する有限宣言と実際の組込みの型。 -/
structure Environment (P : Program) (B : Builtins) where
 arity : StandardArities P
 cons : ∀ c : ConAt, c.usesNominalList = false → P.cons c.name = some c.declaration
 options : StandardActualListBodies.ListOptionDeclarations P
 prim : ∀ Q Γ Φ (p : Prim), HasTypeVQ P B StoreTy.empty Q p.context Γ Φ
   (.prim p.name p.args [] []) (.fn p.names p.inputs p.result Eff.empty)
 check : ∀ Q Γ Φ (k : Kind), HasTypeVQ P B StoreTy.empty Q k.context Γ Φ
   (.prim "Refinement.check" [k.carrier,k.success] [] [])
   (.fn ["value"] [k.carrier] k.checked Eff.empty)
 resultArity : P.DataArity "Result" 2
 checkErrorArity : P.DataArity "Refinement.CheckError" 0
 ok : P.cons "Result.Ok" = some ⟨"Result",2,[.tvar 0]⟩
 error : P.cons "Result.Error" = some ⟨"Result",2,[.tvar 1]⟩
 only : ∀ c cd, P.cons c = some cd → cd.data = "Result" → c="Result.Ok" ∨ c="Result.Error"

local macro "check_arities" : tactic => `(tactic|
 (have ar_ci := (by assumption : Environment _ _).arity .ci (by decide)
  have ar_cl := (by assumption : Environment _ _).arity .cl (by decide)
  have ar_cx := (by assumption : Environment _ _).arity .cx (by decide)
  have ar_result := (by assumption : Environment _ _).arity .result (by decide)
  have ar_range := (by assumption : Environment _ _).arity .rangeError (by decide)
  have ar_length := (by assumption : Environment _ _).arity .lengthError (by decide)
  have ar_index := (by assumption : Environment _ _).arity .indexError (by decide)
  have ak_ci := TyCon.arity_data ar_ci
  have ak_cl := TyCon.arity_data ar_cl
  have ak_cx := TyCon.arity_data ar_cx
  have ak_result := TyCon.arity_data ar_result
  have ak_range := TyCon.arity_data ar_range
  have ak_length := TyCon.arity_data ar_length
  have ak_index := TyCon.arity_data ar_index))
inductive Plain where
 | integerRecord | lengthRecord | indexRecord | rangeInvalid | rangeOutside | lengthInvalid | lengthOutside | indexOutside
 deriving DecidableEq
def Plain.old : Plain → ConAt
 | .integerRecord => .integerRecord | .lengthRecord => .lengthRecord | .indexRecord => .indexRecord
 | .rangeInvalid => .rangeInvalid | .rangeOutside => .rangeOutside
 | .lengthInvalid => .lengthInvalid | .lengthOutside => .lengthOutside | .indexOutside => .indexOutside

local macro "check_simp" : tactic => `(tactic|
 simp_all [Plain.old,Kind.context,Kind.api,Kind.tel,Kind.success,Kind.carrier,Kind.error,Kind.result,Kind.checked,checkError,
 checkInteger,checkLength,checkIndex,checkedIntegerType,checkedLengthType,checkedIndexType,
 integerField,lengthField,lengthValues,indexValue,indexValues,getField,length,predBind,termBind,termBind?,
 API.context,API.names,API.inputs,API.result,DataId.owner,DataId.count,
 StandardOrdinaryCoreBodies.Record.owner,StandardOrdinaryCoreBodies.Record.fields,StandardOrdinaryCoreBodies.Record.arity,StandardOrdinaryCoreBodies.Record.type,names,
 TypeCtx.valueParam,TypeCtx.kinds,Ty.HasKind,kindsTel,kindsList,kindsEff,
 Ty.WF,Tel.WF,Ty.WFList,Ty.Sorted,Tel.Sorted,sortedTys,sortedEff,
 Ty.Declared,Tel.Declared,declaredTys,declaredEff,
 Pred.WF,Pred.VarsIn,Term.VarsIn,Pred.Sorted,Term.HasSort,Term.References,Term.Shape,
 Ctx.Readable,Ctx.declarationSelf,Ty.HasSort,Ty.sort?,Ordinary,Ty.NotContCore,Ty.core,
 Ctx.extend,Ty.shiftV,shiftVTys,Tel.shiftV,Eff.shiftV,Eff.empty,Eff.WF,Eff.Canonical,Eff.norm,
 Measure.input,Measure.output,Pred.Declared,Term.Declared,
 ConAt.context,ConAt.name,ConAt.owner,ConAt.count,ConAt.fields,ConAt.args,ConAt.inputs,ConAt.result,ConAt.declaration,
 Ty.subst,Ty.substAt,substTypeAt,Ty.bind,Ty.rawBind,rawBindTys,typeEnvAt,SubstEnv.up,Eff.rawBind,Ty.norm,Ty.normTys])

private theorem success_annotation {P B} (env : Environment P B) (k : Kind) (Γ : Ctx) :
 Ty.Annotation P k.context Γ k.success := by
 check_arities
 have ci := (env.cons .integerRecord (by decide))
 have cl := (env.cons .lengthRecord (by decide))
 have cx := (env.cons .indexRecord (by decide))
 cases k <;> constructor
 all_goals first
  | (solve | check_simp)
  | skip
 all_goals
   check_simp
   repeat' apply And.intro
   all_goals
     refine ⟨_,_,_,Term.HasData.var (by rfl) (by rfl),(by first | exact ci | exact cl | exact cx),rfl,by rfl,by rfl,?_,?_⟩
     · simp [Ty.WF]
     · rfl

private theorem result_annotation {P B} (env : Environment P B) (k : Kind) (Γ : Ctx) :
 Ty.Annotation P k.context Γ k.result := by
 have hs := success_annotation env k Γ
 have ar := (env.arity .result (by decide))
 have er := env.arity (match k with | .integer => .rangeError | .length => .lengthError | .index => .indexError)
   (by cases k <;> intro impossible <;> cases impossible)
 cases k <;> constructor
 all_goals first
  | exact ⟨hs.wf,trivial,trivial⟩
  | exact ⟨hs.sorted,trivial,trivial⟩
  | exact ⟨⟨2,ar,rfl⟩,hs.declared,⟨⟨0,er,rfl⟩,trivial⟩,trivial⟩

private theorem success_kind {P B} (env : Environment P B) (k : Kind) :
 Ty.HasKind P (TypeCtx.kinds k.context) k.success .value := by
 check_arities
 cases k <;> check_simp

private theorem result_value {P B Q Γ Φ v} (env : Environment P B) (k : Kind) (ok : Bool)
 (typed : HasTypeVQ P B StoreTy.empty Q k.context Γ Φ v (if ok then k.success else k.error)) :
 HasTypeVQ P B StoreTy.empty Q k.context Γ Φ
  (.con (if ok then "Result.Ok" else "Result.Error") [k.success,k.error] [v]) k.result := by
 check_arities
 have hs := success_kind env k
 have lookup : P.cons (if ok then "Result.Ok" else "Result.Error") =
   some ⟨names.result,2,[.tvar (if ok then 0 else 1)]⟩ := by
   cases k <;> cases ok
   · exact (env.cons .integerError (by decide))
   · exact (env.cons .integerOk (by decide))
   · exact (env.cons .lengthError (by decide))
   · exact (env.cons .lengthOk (by decide))
   · exact (env.cons .indexError (by decide))
   · exact (env.cons .indexOk (by decide))
 have ann := result_annotation env k Γ
 apply HasTypeVQ.V_Con lookup rfl
 · cases k <;> cases ok <;> refine ⟨rfl,?_⟩
   all_goals rintro (_|(_|i)) t kd ht hk <;> check_simp <;> subst_vars <;> check_simp
 · intro t ht
   change t ∈ [Ty.tvar (if ok then 0 else 1)] at ht
   cases List.mem_singleton.mp ht
   cases ok <;> simp [Ty.WF]
 · cases k <;> cases ok
   all_goals
     simpa [Ty.subst,Ty.substAt,substTypeAt,Ty.bind,Ty.rawBind,rawBindTys,typeEnvAt,SubstEnv.up,
       Ty.norm,Ty.normTys,Kind.success,Kind.error,checkedIntegerType,checkedLengthType,checkedIndexType,
       integerField,lengthField,lengthValues,indexValue,indexValues,getField,length,
       predBind,termBind,termBind?,Ty.refineNorm,Ty.packRefinements,Ty.refinementPredicates,Pred.conjuncts,Pred.ofConjuncts,Ty.core]
       using HasTypeVsQ.cons typed HasTypeVsQ.nil
 · exact ann

def finish (k : Kind) (value failure : Val) : Comp :=
 .letIn (.app (.prim "Refinement.check" [k.carrier,k.success] [] []) [value])
 (.match (.var 0) [
  .mk [⟨.con "Result.Ok" [.var],[0]⟩] none
   (.ret (.con "Result.Ok" [k.success,k.error] [.var 0])),
  .mk [⟨.con "Result.Error" [.wild],[]⟩] none
   (.ret (.con "Result.Error" [k.success,k.error] [failure]))])

private theorem checked_annotation {P B} (env : Environment P B) (k : Kind) (Γ : Ctx) :
 Ty.Annotation P k.context Γ k.checked := by
 have hs := success_annotation env k Γ
 exact ⟨⟨hs.wf,trivial,trivial⟩,⟨hs.sorted,trivial,trivial⟩,
   ⟨⟨2,env.resultArity,rfl⟩,hs.declared,⟨⟨0,env.checkErrorArity,rfl⟩,trivial⟩,trivial⟩⟩

private theorem checked_alts {P B} (env : Environment P B) (k : Kind) :
 AltsTy P [⟨.con "Result.Ok" [.var],[0]⟩] k.checked [k.success] ∧
 AltsTy P [⟨.con "Result.Error" [.wild],[]⟩] k.checked [] := by
 constructor
 · refine ⟨by simp,rfl,?_,?_⟩
   · intro alt h; cases Option.some.inj h; rfl
   · intro alt h; cases List.mem_singleton.mp h
     refine ⟨[k.success],?_,List.Perm.refl _,rfl⟩
     apply PatTy.P_Con env.ok rfl
     · intro a ha; cases List.mem_singleton.mp ha; simp [Ty.WF]
     · have hs := PatTy.P_Var (P := P) (a := k.success)
       cases k <;> simpa [Kind.success,Ty.subst,Ty.substAt,substTypeAt,Ty.bind,Ty.rawBind,rawBindTys,
         typeEnvAt,SubstEnv.up,Ty.norm,Ty.normTys,checkedIntegerType,checkedLengthType,checkedIndexType,
         integerField,lengthField,lengthValues,indexValue,indexValues,getField,length,
         predBind,termBind,termBind?,Ty.refineNorm,Ty.packRefinements,Ty.refinementPredicates,Pred.conjuncts,Pred.ofConjuncts,Ty.core]
         using PatTys.cons hs PatTys.nil
 · refine ⟨by simp,rfl,?_,?_⟩
   · intro alt h; cases Option.some.inj h; rfl
   · intro alt h; cases List.mem_singleton.mp h
     exact ⟨[],.P_Con env.error rfl (by intro a ha; cases List.mem_singleton.mp ha; simp [Ty.WF])
       (.cons .P_Wild .nil),List.Perm.refl _,rfl⟩

private theorem checked_exhaustive {P B} (env : Environment P B) (k : Kind) :
 Exhaustive P k.checked [.con "Result.Ok" [.var],.con "Result.Error" [.wild]] := by
 intro v hv
 change Inhabits P (.data "Result" [k.success.norm,checkError.norm]) v at hv
 rcases hv.data_inv _ _ rfl with ⟨c,ts,vs,cd,rfl,lookup,owner,ntys,wf,fields⟩ | impossible
 · rcases env.only _ _ lookup owner with rfl | rfl
   · cases Option.some.inj (lookup.symm.trans env.ok)
     cases fields with
     | cons h rest =>
       cases rest
       exact ⟨.con "Result.Ok" [.var],by simp,by simp [matchVal,matchList]⟩
   · cases Option.some.inj (lookup.symm.trans env.error)
     cases fields with
     | cons h rest =>
       cases rest
       exact ⟨.con "Result.Error" [.wild],by simp,by simp [matchVal,matchList]⟩
 · rcases impossible with ⟨bad,_⟩; simp at bad

private theorem finish_typed {P B Q Γ Φ R value failure Δ} (env : Environment P B) (k : Kind)
 (hv : HasTypeVQ P B StoreTy.empty Q k.context Γ Φ value k.carrier)
 (hf : HasTypeVQ P B StoreTy.empty Q k.context (Γ.extend k.checked) (Φ.map Pred.lift) failure k.error) :
 HasTypeCQ P B StoreTy.empty Q k.context Γ Φ R (finish k value failure) k.result Eff.empty Δ := by
 have ann := result_annotation env k Γ
 have shifted : k.result.shiftV 1 0 = k.result := by cases k <;> check_simp
 apply HasTypeCQ.C_Let (a := k.checked)
 · exact .C_App (env.check Q Γ Φ k) (.cons hv .nil)
 · rw [shifted]
   apply HasTypeCQ.C_Match (a := k.checked) (obs := none)
   · exact .V_Var (by cases k <;> check_simp) (by intro b t e h; cases h)
   · intro t ht; cases ht
   · apply HasTypeArmsQ.plainEmpty (checked_alts env k).1 (by simp [pathFacts,FactsWF])
     · have typed := result_value env k true
         (v := .var 0) (Q := Q) (Γ := bindParams (Γ.extend k.checked) [k.success])
         (Φ := liftMany 1 (Φ.map Pred.lift)) (.V_Var (by cases k <;> check_simp) (by cases k <;> check_simp))
       apply HasTypeCQ.C_Return
       simpa only [Bool.true_eq,ite_true,List.length_singleton,shifted,pathFacts,List.nil_append] using typed
     · apply HasTypeArmsQ.plainEmpty (checked_alts env k).2 (by simp [pathFacts,FactsWF])
       · have typed := result_value env k false hf
         apply HasTypeCQ.C_Return
         simpa [pathFacts,liftMany_eq,bindParams,show Ty.shiftV 0 0 = id from funext (fun t => t.shiftV_zero 0),show Pred.shiftV 0 0 = id from funext (fun p => p.shiftV_zero 0)] using typed
       · apply HasTypeArmsQ.nil
         exact result_annotation env k _
   · exact (checked_annotation env k _).declared
   · exact checked_exhaustive env k
 · exact ann.declared

private theorem plain_wf (c : Plain) : ∀ t ∈ c.old.declaration.args, t.WF 0 c.old.declaration.ntys 0 := by
 cases c <;> intro t ht
 all_goals simp_all [Plain.old,ConAt.declaration,ConAt.fields,ConAt.count,
   StandardOrdinaryCoreBodies.Record.fields,StandardOrdinaryCoreBodies.Record.arity,Ty.WF]
 all_goals first
  | (solve | subst t; change True; trivial)
  | (solve | rcases ht with rfl | rfl <;> simp [Ty.WF])
  | (solve | rcases ht with rfl | rfl | rfl <;> simp [Ty.WF])

private theorem plain_constructor {P B Γ Φ Q vs} (env : Environment P B) (c : Plain)
 (values : HasTypeVsQ P B StoreTy.empty Q c.old.context Γ Φ vs c.old.inputs) :
 HasTypeVQ P B StoreTy.empty Q c.old.context Γ Φ (.con c.old.name c.old.args vs) c.old.result := by
 check_arities
 have lookup := env.cons c.old (by cases c <;> rfl)
 cases c
 all_goals apply HasTypeVQ.V_Con lookup rfl
 all_goals first
  | exact plain_wf _
  | exact values
  | (solve | refine ⟨rfl,?_⟩; rintro (_|i) t kd ht hk <;> check_simp <;> subst_vars <;> check_simp)
  | (constructor <;> check_simp)

private def int : Ty := .base .integer
private def bool : Ty := .base .boolean
private def zero : Val := .const (.integer ⟨0,by decide⟩)
private def compare (greater : Bool) (i j : Nat) : Comp :=
 .app (.prim (if greater then "%Integer.greater" else "%Integer.less") [] [] []) [.var i,.var j]
private def listLength (i : Nat) : Comp := .app (.prim "List.length" [.tvar 0] [] []) [.var i]
private def failure (k : Kind) (invalid : Bool) (args : List Val) : Val :=
 .con (match k,invalid with
 | .integer,true => "Benitoite.Range.RangeError.InvalidBounds"
 | .integer,false => "Benitoite.Range.RangeError.OutOfRange"
 | .length,true => "Benitoite.Range.LengthError.InvalidBounds"
 | .length,false => "Benitoite.Range.LengthError.OutOfRange"
 | .index,_ => "Benitoite.Range.IndexError.OutOfBounds") [] args
private def error (k : Kind) (invalid : Bool) (args : List Val) : Comp :=
 .ret (.con "Result.Error" [k.success,k.error] [failure k invalid args])

def integerBody : Comp := .letIn (compare true 2 1)
 (.ite (.var 0) (error .integer true [.var 3,.var 2])
  (.letIn (compare false 1 3)
   (.ite (.var 0) (error .integer false [.var 4,.var 3,.var 2])
    (.letIn (compare true 2 3)
     (.ite (.var 0) (error .integer false [.var 5,.var 4,.var 3])
      (finish .integer (.con names.checkedIntegerCtor [] [.var 5,.var 4,.var 3])
       (failure .integer false [.var 6,.var 5,.var 4])))))))

def lengthBody : Comp := .letIn (.app (.prim "%Integer.less" [] [] []) [.var 2,zero])
 (.ite (.var 0) (error .length true [.var 3,.var 2])
  (.letIn (compare false 2 3)
   (.ite (.var 0) (error .length true [.var 4,.var 3])
    (.letIn (listLength 2)
     (.letIn (compare false 0 5)
      (.ite (.var 0) (error .length false [.var 6,.var 5,.var 1])
       (.letIn (compare false 5 1)
        (.ite (.var 0) (error .length false [.var 7,.var 6,.var 2])
         (finish .length (.con names.checkedLengthCtor [.tvar 0] [.var 7,.var 6,.var 2,.var 5])
          (failure .length false [.var 8,.var 7,.var 3]))))))))))

def indexBody : Comp := .letIn (listLength 0)
 (.letIn (.app (.prim "%Integer.less" [] [] []) [.var 2,zero])
  (.ite (.var 0) (error .index false [.var 3,.var 1])
   (.letIn (compare false 3 1)
    (.ite (.var 0)
     (.letIn (.app (.prim "List.get" [.tvar 0] [] []) [.var 3,.var 4])
      (.match (.var 0) [
       .mk [⟨.con "Option.None" [],[]⟩] none (error .index false [.var 5,.var 3]),
       .mk [⟨.con "Option.Some" [.var],[0]⟩] none
        (finish .index (.con names.checkedIndexCtor [.tvar 0] [.var 5,.var 6,.var 0])
         (failure .index false [.var 7,.var 5]))]))
     (error .index false [.var 4,.var 2])))))

def Kind.body : Kind → Comp
 | .integer => integerBody | .length => lengthBody | .index => indexBody
def Kind.row (k : Kind) : StandardContracts.Row :=
 ⟨k.api.name,k.context,0,k.tel,some k.body,.core,[]⟩

local macro "check_var" : tactic => `(tactic|
 (refine HasTypeVQ.V_Var rfl ?_; intro b t e h; cases h))
local macro "check_values" : tactic => `(tactic|
 (repeat' first
  | exact HasTypeVsQ.nil
  | apply HasTypeVsQ.cons
  | check_var
  | exact HasTypeVQ.V_Const trivial))
local macro "check_error" k:term "," c:term : tactic => `(tactic|
 (apply HasTypeCQ.C_Return
  apply result_value (by assumption) $k false
  apply plain_constructor (by assumption) $c
  check_values))
local macro "check_call" p:term : tactic => `(tactic|
 (apply HasTypeCQ.C_App ((by assumption : Environment _ _).prim _ _ _ $p)
  check_values))
local macro "check_if" : tactic => `(tactic|
 (apply HasTypeCQ.C_If
  · check_var
  · rfl))
local macro "check_declared" k:term : tactic => `(tactic| exact (result_annotation (by assumption) $k _).declared)

private theorem integer_body_typed {P B} (env : Environment P B) :
 TelBodyTy P B StoreTy.empty (QTel (checkInteger names)) [] [] [] (checkInteger names) integerBody := by
 apply TelBodyTy.param; apply TelBodyTy.param; apply TelBodyTy.param; apply TelBodyTy.done
 dsimp only [integerBody,compare,error,failure]
 apply HasTypeCQ.C_Let (a := bool)
 · check_call .greaterInteger
 · check_if
   · check_error Kind.integer, Plain.rangeInvalid
   · apply HasTypeCQ.C_Let (a := bool)
     · check_call .lessInteger
     · check_if
       · check_error Kind.integer, Plain.rangeOutside
       · apply HasTypeCQ.C_Let (a := bool)
         · check_call .greaterInteger
         · check_if
           · check_error Kind.integer, Plain.rangeOutside
           · apply finish_typed env .integer
             · apply plain_constructor env .integerRecord; check_values
             · apply plain_constructor env .rangeOutside; check_values
         · check_declared Kind.integer
     · check_declared Kind.integer
 · check_declared Kind.integer

private theorem length_body_typed {P B} (env : Environment P B) :
 TelBodyTy P B StoreTy.empty (QTel (checkLength names (.tvar 0))) C [] []
 (checkLength names (.tvar 0)) lengthBody := by
 apply TelBodyTy.param; apply TelBodyTy.param; apply TelBodyTy.param; apply TelBodyTy.done
 dsimp only [lengthBody,compare,listLength,error,failure]
 apply HasTypeCQ.C_Let (a := bool)
 · check_call .lessLength
 · check_if
   · check_error Kind.length, Plain.lengthInvalid
   · apply HasTypeCQ.C_Let (a := bool)
     · check_call .lessLength
     · check_if
       · check_error Kind.length, Plain.lengthInvalid
       · apply HasTypeCQ.C_Let (a := int)
         · check_call .length
         · apply HasTypeCQ.C_Let (a := bool)
           · check_call .lessLength
           · check_if
             · check_error Kind.length, Plain.lengthOutside
             · apply HasTypeCQ.C_Let (a := bool)
               · check_call .lessLength
               · check_if
                 · check_error Kind.length, Plain.lengthOutside
                 · apply finish_typed env .length
                   · apply plain_constructor env .lengthRecord; check_values
                   · apply plain_constructor env .lengthOutside; check_values
               · check_declared Kind.length
           · check_declared Kind.length
         · check_declared Kind.length
     · check_declared Kind.length
 · check_declared Kind.length

private theorem option_alts {P B} (env : Environment P B) :
 AltsTy P [⟨.con "Option.None" [],[]⟩] (.data "Option" [.tvar 0]) [] ∧
 AltsTy P [⟨.con "Option.Some" [.var],[0]⟩] (.data "Option" [.tvar 0]) [.tvar 0] := by
 constructor
 · refine ⟨by simp,rfl,?_,?_⟩
   · intro alt h; cases Option.some.inj h; rfl
   · intro alt h; cases List.mem_singleton.mp h
     exact ⟨[],.P_Con env.options.none_decl rfl (by simp) .nil,List.Perm.refl _,rfl⟩
 · refine ⟨by simp,rfl,?_,?_⟩
   · intro alt h; cases Option.some.inj h; rfl
   · intro alt h; cases List.mem_singleton.mp h
     exact ⟨[.tvar 0],.P_Con env.options.some_decl rfl
       (by intro a ha; cases List.mem_singleton.mp ha; simp [Ty.WF])
       (.cons .P_Var .nil),List.Perm.refl _,rfl⟩

private theorem option_exhaustive {P B} (env : Environment P B) :
 Exhaustive P (.data "Option" [.tvar 0]) [.con "Option.None" [],.con "Option.Some" [.var]] := by
 intro v hv
 change Inhabits P (.data "Option" [.tvar 0]) v at hv
 rcases hv.data_inv _ _ rfl with ⟨c,ts,vs,cd,rfl,lookup,owner,ntys,wf,fields⟩ | impossible
 · rcases env.options.only _ _ lookup owner with rfl | rfl
   · cases Option.some.inj (lookup.symm.trans env.options.none_decl)
     cases fields
     exact ⟨.con "Option.None" [],by simp,by simp [matchVal,matchList]⟩
   · cases Option.some.inj (lookup.symm.trans env.options.some_decl)
     cases fields with
     | cons h rest =>
       cases rest
       exact ⟨.con "Option.Some" [.var],by simp,by simp [matchVal,matchList]⟩
 · rcases impossible with ⟨bad,_⟩; simp at bad

private theorem index_body_typed {P B} (env : Environment P B) :
 TelBodyTy P B StoreTy.empty (QTel (checkIndex names (.tvar 0))) C [] []
 (checkIndex names (.tvar 0)) indexBody := by
 apply TelBodyTy.param; apply TelBodyTy.param; apply TelBodyTy.done
 dsimp only [indexBody,compare,listLength,error,failure]
 apply HasTypeCQ.C_Let (a := int)
 · check_call .length
 · apply HasTypeCQ.C_Let (a := bool)
   · check_call .lessLength
   · check_if
     · check_error Kind.index, Plain.indexOutside
     · apply HasTypeCQ.C_Let (a := bool)
       · check_call .lessLength
       · check_if
         · apply HasTypeCQ.C_Let (a := .data "Option" [.tvar 0])
           · check_call .get
           · apply HasTypeCQ.C_Match (obs := none)
             · check_var
             · intro t ht; cases ht
             · apply HasTypeArmsQ.plainEmpty (option_alts env).1 (by simp [pathFacts,FactsWF])
               · check_error Kind.index, Plain.indexOutside
               · apply HasTypeArmsQ.plainEmpty (option_alts env).2 (by simp [pathFacts,FactsWF])
                 · apply finish_typed env .index
                   · apply plain_constructor env .indexRecord; check_values
                   · apply plain_constructor env .indexOutside; check_values
                 · apply HasTypeArmsQ.nil
                   exact result_annotation env .index _
             · exact ⟨⟨1,(env.arity .option (by decide)),rfl⟩,trivial,trivial⟩
             · exact option_exhaustive env
           · check_declared Kind.index
         · check_error Kind.index, Plain.indexOutside
       · check_declared Kind.index
   · check_declared Kind.index
 · check_declared Kind.index

private theorem telescope_annotation {P B} (env : Environment P B) (k : Kind) :
 Ty.Annotation P k.context [] (.dependentFn k.tel) := by
 cases k
 · exact checkInteger_annotation names ((env.arity .ci (by decide))) ((env.arity .result (by decide)))
     ((env.arity .rangeError (by decide))) ((env.cons .integerRecord (by decide)))
 · exact checkLength_annotation names ((env.arity .cl (by decide))) ((env.arity .result (by decide)))
     ((env.arity .lengthError (by decide))) ((env.cons .lengthRecord (by decide)))
 · exact checkIndex_annotation names ((env.arity .cx (by decide))) ((env.arity .result (by decide)))
     ((env.arity .indexError (by decide))) ((env.cons .indexRecord (by decide)))

theorem row_typed {P B} (env : Environment P B) (k : Kind) : k.row.BodyTyped P B := by
 refine ⟨_,rfl,?_,?_,?_,?_⟩
 · cases k <;> simp [Kind.row,Kind.tel,Kind.api,checkInteger,checkLength,checkIndex,Tel.names,Tel.inputs,NamesWF]
 · have typed : Ty.HasKind P (TypeCtx.kinds k.context) (.dependentFn k.tel) .value := by
     check_arities
     cases k <;> check_simp
   simpa only [Kind.row,StandardContracts.Row.definition,Def.tel,StandardContracts.signatureTel_rebuild] using typed
 · have ann := (telescope_annotation env k).range_empty
   simpa only [Kind.row,StandardContracts.Row.definition,Def.tel,StandardContracts.signatureTel_rebuild] using ann
 · cases k
   · exact integer_body_typed env
   · exact length_body_typed env
   · exact index_body_typed env

theorem checkInteger_row_typed {P B} (env : Environment P B) : (Kind.row .integer).BodyTyped P B := row_typed env .integer
theorem checkLength_row_typed {P B} (env : Environment P B) : (Kind.row .length).BodyTyped P B := row_typed env .length
theorem checkIndex_row_typed {P B} (env : Environment P B) : (Kind.row .index).BodyTyped P B := row_typed env .index

/-- Checked系の一層の述語。既存の明示的な検査と同じ閉じた評価を照合する。 -/
def Kind.predicate (k : Kind) : Pred :=
 match k.success with | .refined _ p => p | _ => .falsity

def checkValue (k : Kind) (value : Val) : Bool :=
 match value.toTerm? with | some term => (k.predicate.open term).closedTrue | none => false

theorem integer_check_true (lo hi value : Integer64Value)
 (lower : lo.toInt ≤ value.toInt) (upper : value.toInt ≤ hi.toInt) :
 checkValue .integer
 (.con StandardSafe.names.checkedIntegerCtor [] [.const (.integer lo),.const (.integer hi),.const (.integer value)])
 = true := by
 simp [checkValue,Kind.predicate,Kind.success,checkedIntegerType,integerField,getField,StandardSafe.names,
 Ty.sort?,Ty.core,Val.toTerm?,Val.toTermSlots,Pred.open,predBind,termBind,termBind?,bindSlots,slotBind,
 Pred.closedTrue,Pred.evalClosed,Pred.WF,Pred.VarsIn,Term.VarsIn,varsInSlots,varsInSlot,
 Pred.Sorted,Term.HasSort,Term.References,Term.Shape,Ctx.Readable,Term.Source,
 Pred.evalWith,Pred.atomReady,termReady,Term.observe,observeSlots,Observation.sort,
 Pred.atomValue,integerAs,observeAs,Term.interpret,interpretPath,interpretPathSlot,projectPath,Observation.integerD,lower,upper]
theorem length_check_true (lo hi n : Integer64Value) (xs : List Val) (element : Ty)
 (ground : (Val.list xs).Ground)
 (count : n.toInt = xs.length) (lower : lo.toInt ≤ n.toInt) (upper : n.toInt ≤ hi.toInt) :
 checkValue .length
 (.con StandardSafe.names.checkedLengthCtor [element]
   [.const (.integer lo),.const (.integer hi),.const (.integer n),.list xs])
 = true := by
 have closed : termWF 0 (.listValue (Val.toTermSlots xs)) := Val.observation_wf ground rfl
 have refs : Term.References [] (.listValue (Val.toTermSlots xs)) :=
   Term.varsIn_mono closed (by intro i hi; omega)
 have bind (ν : ObservationEnv) : bindSlots ν (Val.toTermSlots xs) = Val.toTermSlots xs :=
   Term.listValue.inj (Option.some.inj (Term.bind_closed closed ν))
 simp [checkValue,Kind.predicate,Kind.success,checkedLengthType,lengthField,lengthValues,getField,length,StandardSafe.names,
 Ty.sort?,Ty.core,Val.toTerm?,Val.toTermSlots,Pred.open,predBind,termBind,termBind?,bindSlots,slotBind,
 Pred.closedTrue,Pred.evalClosed,Pred.WF,Pred.VarsIn,Term.VarsIn,varsInSlots,varsInSlot,
 Pred.Sorted,Term.HasSort,Term.References,Term.Shape,Ctx.Readable,Term.Source,
 Pred.evalWith,Pred.atomReady,termReady,Term.observe,observeSlots,Observation.sort,Observation.measure,
 Pred.atomValue,integerAs,observeAs,Term.interpret,interpretPath,interpretPathSlot,projectPath,Observation.integerD,lower,upper,count,
 bind,show varsInSlots (fun i => i<0) (Val.toTermSlots xs) from closed,
 show varsInSlots (Ctx.Readable []) (Val.toTermSlots xs) from refs,
 MatchFacts.observeSlots_length,interpretSlots_length,Val.toTermSlots_eq_map]

 simp_all [termWF,Term.VarsIn,Val.toTermSlots_eq_map,Measure.input,Measure.output]
 exact refs
theorem index_check_true (i : Integer64Value) (xs : List Val) (element : Val) (a : Ty)
 (ground : (Val.list xs).Ground) (ge : element.Ground)
 (lower : 0 ≤ i.toInt) (upper : i.toInt < xs.length) :
 checkValue .index
 (.con StandardSafe.names.checkedIndexCtor [a] [.list xs,.const (.integer i),element])
 = true := by
 have closed : termWF 0 (.listValue (Val.toTermSlots xs)) := Val.observation_wf ground rfl
 have refs : Term.References [] (.listValue (Val.toTermSlots xs)) :=
   Term.varsIn_mono closed (by intro i hi; omega)
 have bind (ν : ObservationEnv) : bindSlots ν (Val.toTermSlots xs) = Val.toTermSlots xs :=
   Term.listValue.inj (Option.some.inj (Term.bind_closed closed ν))
 have slot : varsInSlot (fun i => i<0) element.toTerm? := by
   cases ht : element.toTerm? with
   | none => trivial
   | some t => exact Val.observation_wf ge ht
 have slotrefs : varsInSlot (Ctx.Readable []) element.toTerm? := by
   cases ht : element.toTerm? with
   | none => trivial
   | some t => exact Term.varsIn_mono (Val.observation_wf ge ht) (by intro i hi; omega)
 have slotbind (ν : ObservationEnv) : slotBind ν element.toTerm? = element.toTerm? := by
   cases ht : element.toTerm? with
   | none => rfl
   | some t => exact Term.bind_closed (Val.observation_wf ge ht) ν
 simp [checkValue,Kind.predicate,Kind.success,checkedIndexType,indexValue,indexValues,getField,length,StandardSafe.names,
 Ty.sort?,Ty.core,Val.toTerm?,Val.toTermSlots,Pred.open,predBind,termBind,termBind?,bindSlots,slotBind,
 Pred.closedTrue,Pred.evalClosed,Pred.WF,Pred.VarsIn,Term.VarsIn,varsInSlots,
 Pred.Sorted,Term.HasSort,Term.References,Term.Shape,Ctx.Readable,Term.Source,
 Pred.evalWith,Pred.atomReady,termReady,Term.observe,observeSlots,Observation.sort,Observation.measure,
 Pred.atomValue,integerAs,observeAs,Term.interpret,interpretPath,interpretPathSlot,projectPath,Observation.integerD,lower,upper,
 bind,slot,slotrefs,slotbind,MatchFacts.observeSlots_length,interpretSlots_length,Val.toTermSlots_eq_map]
 simp_all [termWF,Term.VarsIn,Val.toTermSlots_eq_map,Measure.input,Measure.output]
 simpa only [varsInSlot,Term.VarsIn,Term.References] using And.intro closed (And.intro True.intro (And.intro refs True.intro))


end
end Benitoite.Release.Refinement.StandardSafe.Checks
