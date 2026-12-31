import Benitoite.Release.Refinement.StandardModelSafeBodies

/-! # 合成表の上の Range の記録型の生成取得

処理系の署名と同じ篩付きの結果を持つ九つの生成取得（`StandardSafe.FieldGetter`）を、合成プログラムの同じ構成子を
持つ本体の型付けの環境（`StandardModel.BodyEnv`）で検査する。本体は欄を一つ束縛する一腕の構成子パターンであり、
腕の欄の観測の事実（`fieldFacts`）が結果の篩をそのまま与える。証明の構成は同じ形の精密な getter
（StandardModelSafeBodies）と同じで、引数の型に篩がない点だけが違う。 -/
namespace Benitoite.Release.Refinement.StandardSafe.Composed
open InternalContracts
noncomputable section
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

variable {externals : List (ExternalKey × ExternalDecl)}

@[simp] private theorem checkedInteger_arity : (StandardModel.program externals).DataArity names.checkedInteger 0 :=
 StandardModel.data_arity _ _ (c := names.checkedIntegerCtor) rfl rfl (by decide)
@[simp] private theorem checkedLength_arity : (StandardModel.program externals).DataArity names.checkedLength 1 :=
 StandardModel.data_arity _ _ (c := names.checkedLengthCtor) rfl rfl (by decide)
@[simp] private theorem checkedIndex_arity : (StandardModel.program externals).DataArity names.checkedIndex 1 :=
 StandardModel.data_arity _ _ (c := names.checkedIndexCtor) rfl rfl (by decide)

local macro "field_simp" : tactic => `(tactic|
 (simp_all [FieldGetter.tel,FieldGetter.context,FieldGetter.owner,FieldGetter.fields,FieldGetter.args,
   FieldGetter.position,FieldGetter.input,FieldGetter.carrier,FieldGetter.pattern,FieldGetter.result,
   FieldGetter.predicate,FieldGetter.alts,FieldGetter.measure,FieldGetter.sort,FieldGetter.ref,FieldGetter.links,
   FieldGetter.row,FieldGetter.name,FieldGetter.field,viewTerm,fieldFacts,FieldLink.predicate,FieldLink.sort,
   fieldRelation,routeTerm,receiverTerm,names,a,C,TypeCtx.valueParam,TypeCtx.kinds,TypeCtx.constraints,TParamDecl.constraints,
   Ty.Annotation,Ty.WF,Tel.WF,Ty.WFList,Ty.Sorted,Tel.Sorted,sortedTys,sortedEff,Ty.Declared,Tel.Declared,
   declaredTys,declaredEff,Ty.HasKind,kindsTel,kindsList,kindsEff,NamesWF,Eff.WF,Eff.Canonical,Eff.empty,
   Eff.norm,Ty.NotContCore,Ordinary,Ty.core,Eff.shiftV,Ty.shiftV,shiftVTys,Tel.shiftV,Ctx.extend,bindParams,
   Pred.lift,liftMany,predBind,termBind,termBind?,Pred.Sorted,Pred.Declared,Pred.WF,Pred.VarsIn,Term.HasSort,
   Term.Declared,Term.References,Term.VarsIn,Term.Shape,Ty.HasSort,Ty.sort?,Measure.input,Measure.output,
   Ctx.Readable,Ctx.declarationSelf,length,getField,Tel.names,Tel.inputs,Tel.result,Tel.effect,
   Def.tel,signatureTel,StandardContracts.Row.definition,Ty.subst,Ty.substAt,substTypeAt,typeEnvAt,Ty.normTys]))

private theorem field_annotation (g : FieldGetter) :
    Ty.Annotation (StandardModel.program externals) g.context [] (.dependentFn g.tel) := by
  cases g <;> constructor
  all_goals field_simp
  all_goals repeat' apply And.intro
  all_goals first
    | exact checkedInteger_arity.1 | exact checkedInteger_arity.2
    | exact checkedLength_arity.1 | exact checkedLength_arity.2
    | exact checkedIndex_arity.1 | exact checkedIndex_arity.2
    | (refine ⟨_, _, _, Term.HasData.var (by rfl) (by rfl), by rfl, rfl, by rfl, by rfl, ?_, ?_⟩
       all_goals first
         | (simp [Ty.HasSort, Ty.subst, Ty.substAt, substTypeAt, typeEnvAt, Ty.sort?, Ty.norm, Ty.normTys]; done)
         | (simp [Ty.WF]; done)
         | rfl)
    | skip

private theorem field_alts (g : FieldGetter) :
    AltsTy (StandardModel.program externals) g.alts g.input [g.carrier] := by
  cases g <;> refine ⟨by decide,rfl,?_,?_⟩
  all_goals first | (solve | intro alt h; cases Option.some.inj h; rfl) | skip
  case integerMinimum.refine_2 =>
    intro alt h; cases List.mem_singleton.mp h
    refine ⟨[FieldGetter.carrier .integerMinimum],?_,List.Perm.refl _,rfl⟩
    apply PatTy.P_Con (cd := ⟨names.checkedInteger,0,[.base .integer,.base .integer,.base .integer]⟩) (ts := []) rfl rfl
    · intro t ht; simp at ht; rcases ht with rfl | rfl | rfl <;> simp [Ty.WF]
    · exact (.cons .P_Var (.cons .P_Wild (.cons .P_Wild .nil)))
  case integerMaximum.refine_2 =>
    intro alt h; cases List.mem_singleton.mp h
    refine ⟨[FieldGetter.carrier .integerMaximum],?_,List.Perm.refl _,rfl⟩
    apply PatTy.P_Con (cd := ⟨names.checkedInteger,0,[.base .integer,.base .integer,.base .integer]⟩) (ts := []) rfl rfl
    · intro t ht; simp at ht; rcases ht with rfl | rfl | rfl <;> simp [Ty.WF]
    · exact (.cons .P_Wild (.cons .P_Var (.cons .P_Wild .nil)))
  case integerValue.refine_2 =>
    intro alt h; cases List.mem_singleton.mp h
    refine ⟨[FieldGetter.carrier .integerValue],?_,List.Perm.refl _,rfl⟩
    apply PatTy.P_Con (cd := ⟨names.checkedInteger,0,[.base .integer,.base .integer,.base .integer]⟩) (ts := []) rfl rfl
    · intro t ht; simp at ht; rcases ht with rfl | rfl | rfl <;> simp [Ty.WF]
    · exact (.cons .P_Wild (.cons .P_Wild (.cons .P_Var .nil)))
  case lengthMinimum.refine_2 =>
    intro alt h; cases List.mem_singleton.mp h
    refine ⟨[FieldGetter.carrier .lengthMinimum],?_,List.Perm.refl _,rfl⟩
    apply PatTy.P_Con (cd := ⟨names.checkedLength,1,[.base .integer,.base .integer,.base .integer,.list (.tvar 0)]⟩) (ts := [a]) rfl rfl
    · intro t ht; simp at ht; rcases ht with rfl | rfl | rfl | rfl <;> simp [Ty.WF]
    · exact (.cons .P_Var (.cons .P_Wild (.cons .P_Wild (.cons .P_Wild .nil))))
  case lengthMaximum.refine_2 =>
    intro alt h; cases List.mem_singleton.mp h
    refine ⟨[FieldGetter.carrier .lengthMaximum],?_,List.Perm.refl _,rfl⟩
    apply PatTy.P_Con (cd := ⟨names.checkedLength,1,[.base .integer,.base .integer,.base .integer,.list (.tvar 0)]⟩) (ts := [a]) rfl rfl
    · intro t ht; simp at ht; rcases ht with rfl | rfl | rfl | rfl <;> simp [Ty.WF]
    · exact (.cons .P_Wild (.cons .P_Var (.cons .P_Wild (.cons .P_Wild .nil))))
  case length.refine_2 =>
    intro alt h; cases List.mem_singleton.mp h
    refine ⟨[FieldGetter.carrier .length],?_,List.Perm.refl _,rfl⟩
    apply PatTy.P_Con (cd := ⟨names.checkedLength,1,[.base .integer,.base .integer,.base .integer,.list (.tvar 0)]⟩) (ts := [a]) rfl rfl
    · intro t ht; simp at ht; rcases ht with rfl | rfl | rfl | rfl <;> simp [Ty.WF]
    · exact (.cons .P_Wild (.cons .P_Wild (.cons .P_Var (.cons .P_Wild .nil))))
  case lengthValues.refine_2 =>
    intro alt h; cases List.mem_singleton.mp h
    refine ⟨[FieldGetter.carrier .lengthValues],?_,List.Perm.refl _,rfl⟩
    apply PatTy.P_Con (cd := ⟨names.checkedLength,1,[.base .integer,.base .integer,.base .integer,.list (.tvar 0)]⟩) (ts := [a]) rfl rfl
    · intro t ht; simp at ht; rcases ht with rfl | rfl | rfl | rfl <;> simp [Ty.WF]
    · exact (.cons .P_Wild (.cons .P_Wild (.cons .P_Wild (.cons .P_Var .nil))))
  case indexValues.refine_2 =>
    intro alt h; cases List.mem_singleton.mp h
    refine ⟨[FieldGetter.carrier .indexValues],?_,List.Perm.refl _,rfl⟩
    apply PatTy.P_Con (cd := ⟨names.checkedIndex,1,[.list (.tvar 0),.base .integer,.tvar 0]⟩) (ts := [a]) rfl rfl
    · intro t ht; simp at ht; rcases ht with rfl | rfl | rfl <;> simp [Ty.WF]
    · exact (.cons .P_Var (.cons .P_Wild (.cons .P_Wild .nil)))
  case index.refine_2 =>
    intro alt h; cases List.mem_singleton.mp h
    refine ⟨[FieldGetter.carrier .index],?_,List.Perm.refl _,rfl⟩
    apply PatTy.P_Con (cd := ⟨names.checkedIndex,1,[.list (.tvar 0),.base .integer,.tvar 0]⟩) (ts := [a]) rfl rfl
    · intro t ht; simp at ht; rcases ht with rfl | rfl | rfl <;> simp [Ty.WF]
    · exact (.cons .P_Wild (.cons .P_Var (.cons .P_Wild .nil)))

private theorem field_links (g : FieldGetter) : LinksValid g.alts 1 g.links := by
  intro link hl
  cases List.mem_singleton.mp hl
  cases g <;> refine ⟨_,rfl,⟨_,_,rfl⟩,by decide,rfl,?_,by decide⟩
  case refl.integerMinimum => exact BinderPath.con (j := 0) (i := 0) rfl rfl rfl .var
  case refl.integerMaximum => exact BinderPath.con (j := 1) (i := 0) rfl rfl rfl .var
  case refl.integerValue => exact BinderPath.con (j := 2) (i := 0) rfl rfl rfl .var
  case refl.lengthMinimum => exact BinderPath.con (j := 0) (i := 0) rfl rfl rfl .var
  case refl.lengthMaximum => exact BinderPath.con (j := 1) (i := 0) rfl rfl rfl .var
  case refl.length => exact BinderPath.con (j := 2) (i := 0) rfl rfl rfl .var
  case refl.lengthValues => exact BinderPath.con (j := 3) (i := 0) rfl rfl rfl .var
  case refl.indexValues => exact BinderPath.con (j := 0) (i := 0) rfl rfl rfl .var
  case refl.index => exact BinderPath.con (j := 1) (i := 0) rfl rfl rfl .var

private theorem field_field_wf (g : FieldGetter) :
    FactsWF (StandardModel.program externals) g.context (bindParams (Ctx.extend [] g.input) [g.carrier])
      (fieldFacts 1 (some (.var 0)) g.links) := by
  intro p hp
  cases List.mem_singleton.mp hp
  cases g <;> constructor <;> field_simp
  all_goals
    refine ⟨_,_,_,Term.HasData.var rfl rfl,rfl,rfl,rfl,rfl,?_,rfl⟩
    simp [Ty.WF]

private theorem field_only {P : Program} {B : Builtins} [env : StandardModel.BodyEnv externals P B] (g : FieldGetter) {c cd}
    (lookupP : P.cons c = some cd) (owner : cd.data = g.owner) :
    c = g.owner ∧ cd.args = g.fields := by
  have lookup : (StandardModel.program externals).cons c = some cd := env.extends_.consData lookupP owner
    (by cases g <;> exact Or.inl (by first | exact checkedInteger_arity.1 | exact checkedLength_arity.1 | exact checkedIndex_arity.1))
  have mem := StandardModel.data_only g.owner [g.owner] (by cases g <;> decide) lookup owner
  rw [List.mem_singleton] at mem
  subst mem
  refine ⟨rfl,?_⟩
  cases g <;> cases Option.some.inj (lookup.symm.trans rfl) <;> rfl

private theorem field_exhaustive {P : Program} {B : Builtins} [env : StandardModel.BodyEnv externals P B] (g : FieldGetter) :
    Exhaustive P g.input [g.pattern] := by
  intro v hv
  have hc := hv.core
  have declared : (StandardModel.program externals).HasData g.owner := by
    cases g <;> exact Or.inl (by first | exact checkedInteger_arity.1 | exact checkedLength_arity.1 | exact checkedIndex_arity.1)
  cases g
  all_goals
    rcases hc.data_inv _ _ rfl with ⟨c,tys,args,cd,rfl,lookup,owner,ntys,wf,fields⟩ | impossible
    · obtain ⟨ceq,feq⟩ := field_only (externals := externals) _ lookup owner
      subst c
      simp only [FieldGetter.fields] at feq
      rw [feq] at fields
      first
        | (cases fields with | cons v0 fields =>
            cases fields with | cons v1 fields =>
             cases fields with | cons v2 fields =>
              cases fields
              exact ⟨_,List.mem_cons_self,by rfl⟩)
        | (cases fields with | cons v0 fields =>
            cases fields with | cons v1 fields =>
             cases fields with | cons v2 fields =>
              cases fields with | cons v3 fields =>
               cases fields
               exact ⟨_,List.mem_cons_self,by rfl⟩)
    · simp [FieldGetter.input,FieldGetter.owner,names] at impossible

private theorem field_path_wf (g : FieldGetter) :
    FactsWF (StandardModel.program externals) g.context (Ctx.extend [] g.input)
      (pathFacts (some (.var 0)) (matchedTests g.alts ++ excludedTests g.alts)) := by
  intro p hp
  have exactFacts : pathFacts (some (.var 0)) (matchedTests g.alts ++ excludedTests g.alts) =
      [.constructorIs (.var 0) g.owner,.not (.constructorIs (.var 0) g.owner)] := by cases g <;> rfl
  rw [exactFacts] at hp
  rcases List.mem_cons.mp hp with rfl | hp
  · cases g <;> constructor <;> field_simp
    all_goals exact ⟨_,⟨_,Term.HasData.var rfl rfl⟩,_,rfl,rfl⟩
  · cases List.mem_singleton.mp hp
    cases g <;> constructor <;> field_simp
    all_goals exact ⟨_,⟨_,Term.HasData.var rfl rfl⟩,_,rfl,rfl⟩

private def _root_.Benitoite.Release.Refinement.StandardSafe.FieldGetter.before (g : FieldGetter) : Ctx := Ctx.extend [] g.input
private def _root_.Benitoite.Release.Refinement.StandardSafe.FieldGetter.armContext (g : FieldGetter) : Ctx := bindParams g.before [g.carrier]
private def _root_.Benitoite.Release.Refinement.StandardSafe.FieldGetter.armConditions (g : FieldGetter) : List Pred :=
    fieldFacts 1 (some (.var 0)) g.links ++ liftMany 1 (pathFacts (some (.var 0)) (matchedTests g.alts) ++ [])

private theorem field_result_annotation (g : FieldGetter) :
    Ty.Annotation (StandardModel.program externals) g.context g.before g.tel.result := by
  have ha := field_annotation (externals := externals) g
  cases g <;> exact ⟨ha.wf.2.1,ha.sorted.2.1,ha.declared.2.1⟩

private theorem field_result_shift_annotation (g : FieldGetter) :
    Ty.Annotation (StandardModel.program externals) g.context g.armContext (g.tel.result.shiftV 1 0) :=
  (ShiftMap.outer g.before [g.carrier]).annotation (field_result_annotation g)

private theorem field_return {P : Program} {B : Builtins} [env : StandardModel.BodyEnv externals P B] (g : FieldGetter)
    (Q : NoFailCtx) (R : Option Ty) (L : LocalCtx) :
    HasTypeCQ P (B) StoreTy.empty Q g.context g.armContext g.armConditions
      R (.ret (.var 0)) (g.tel.result.shiftV 1 0) Eff.empty L := by
  apply HasTypeCQ.C_Return
  have ha := (field_result_shift_annotation (externals := externals) g).ofExtends env.extends_
  cases g
  all_goals
    first
      | refine HasTypeVQ.V_Refine₀ (t := .var 0) (sort := .integer)
          (HasTypeVQ.V_Var rfl (by intro b t e h; cases h)) rfl rfl ?_ ?_ ?_ ?_ ?_
      | refine HasTypeVQ.V_Refine₀ (t := .var 0) (sort := .list)
          (HasTypeVQ.V_Var rfl (by intro b t e h; cases h)) rfl rfl ?_ ?_ ?_ ?_ ?_
    · exact ha.sorted.2
    · exact ha.wf.2.1
    · change Entails [] .empty _ _ _
      exact .hyp (List.mem_append_right _ (List.mem_cons_self))
    · exact ha.declared.1
    · exact ha.declared.2

private theorem field_body {P : Program} {B : Builtins} [env : StandardModel.BodyEnv externals P B] (g : FieldGetter) :
    TelBodyTy P (B) StoreTy.empty (QTel g.tel) g.context [] [] g.tel g.body := by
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
    · exact .plain ((field_alts (externals := externals) g).ofExtends env.extends_) (field_links g)
        ((field_field_wf (externals := externals) g).ofExtends env.extends_)
        ((field_path_wf (externals := externals) g).ofExtends env.extends_) (field_return g _ _ _)
        (.nil ((field_result_annotation (externals := externals) g).ofExtends env.extends_))
    · have hr := Tel.regular_context (Ctx.Regular.empty P g.context)
        ((field_annotation (externals := externals) g).ofExtends env.extends_)
      rw [htel,hinput,hrest] at hr
      exact hr.declared 0 _ (by cases g <;> rfl)
    · simpa only [FieldGetter.body,unguardedPats,FieldGetter.alts,List.map_cons,List.map_nil,List.append_nil] using field_exhaustive g

/-- Range の記録型の九つの生成取得は、本体の型付けの環境で、処理系と同じ篩付きの結果の署名で型付く。 -/
theorem field_row_typed {P : Program} {B : Builtins} [env : StandardModel.BodyEnv externals P B] (g : FieldGetter) :
    g.row.BodyTyped P (B) := by
  refine ⟨_,rfl,?_,?_,?_,?_⟩
  · cases g <;> field_simp
  · cases g <;> field_simp
    all_goals first
      | exact TyCon.arity_data (env.extends_.dataArity checkedInteger_arity)
      | exact TyCon.arity_data (env.extends_.dataArity checkedLength_arity)
      | exact TyCon.arity_data (env.extends_.dataArity checkedIndex_arity)
  · simpa only [FieldGetter.row,Def.tel,StandardContracts.signatureTel_rebuild] using
      ((field_annotation (externals := externals) g).ofExtends env.extends_).range_empty
  · simpa only [FieldGetter.row,Def.tel,StandardContracts.signatureTel_rebuild,telBodyTyR_nil] using field_body g

/-- 合成表の本体として型付く。 -/
theorem field_getter_typed_of {P : Program} {B : Builtins} [StandardModel.BodyEnv externals P B] (g : FieldGetter) :
    g.definition.WellTyped P B := by
  obtain ⟨d,hd,typed⟩ := field_row_typed (externals := externals) (P := P) (B := B) g
  cases Option.some.inj (hd.symm.trans g.row_definition)
  exact typed

end
end Benitoite.Release.Refinement.StandardSafe.Composed
