import Benitoite.Release.Refinement.StandardModelResponse
import Benitoite.Release.Refinement.StandardModelGeneral

/-! # 合成表の名前で参照するListのmapとfilterの本体

合成プログラムは、同じ公開名に通常側と精密側の二つの元の定義を持つListのmap・filterとその
補助を、内部の名前（`FunctionNames.rename`）で持つ。元の本体と関数参照の名前だけが異なる
合成用の定義を、元の証明の構成（StandardActualListBodies・StandardHeadTailBodies）で検査する。
通常側の補助は、合成表のList.getと精密なList.appendの署名から結果の篩を忘れて読む。 -/
namespace Benitoite.Release.Refinement.StandardModelOrdinaryList
noncomputable section
open StandardBodies

private def valueParams (n : Nat) : List TParamDecl := List.replicate n TypeCtx.valueParam
private def resultType (filter : Bool) : Ty := if filter then .tvar 0 else .tvar 1
private def callbackType (filter : Bool) : Ty :=
  .fn ["value"] [.tvar 0] (if filter then .base .boolean else .tvar 1) (Eff.row 0)
private def fromTel (filter : Bool) : Tel :=
  .param "xs" (.list (.tvar 0)) (.param (if filter then "p" else "f") (callbackType filter)
    (.param "i" (.base .integer) (.param "acc" (.list (resultType filter))
      (.done (.list (resultType filter)) (Eff.row 0)))))
private def fromName (filter : Bool) : String := if filter then "%List.filterFrom.ordinary" else "%List.mapFrom.ordinary"
private def typeArgs (filter : Bool) : List Ty := if filter then [.tvar 0] else [.tvar 0,.tvar 1]
private def one : Val := .const (.integer ⟨1,by decide⟩)
private def zero : Val := .const (.integer ⟨0,by decide⟩)
private def increment (i : Nat) : Comp := .app (.prim "%Integer.add" [] [] []) [.var i,one]
private def appendValue (acc x : Nat) (a : Ty) : Comp :=
  .app (.prim "List.append" [a] [] []) [.var acc,.var x]
private def recurse (filter : Bool) (xs f i acc : Nat) : Comp :=
  .app (.fnRef (fromName filter) (typeArgs filter) [Eff.row 0]) [.var xs,.var f,.var i,.var acc]

private def listFromAfterCall (filter : Bool) : Comp :=
  if filter then
    .ite (.var 0)
      (.letIn (increment 4)
        (.letIn (appendValue 4 2 (.tvar 0)) (recurse true 8 7 1 0)))
      (.letIn (increment 4) (recurse true 7 6 0 4))
  else
    .letIn (increment 4)
      (.letIn (appendValue 4 1 (.tvar 1)) (recurse false 8 7 1 0))

private def listFromArms (filter : Bool) : List Arm :=
  [.mk [⟨.con "Option.None" [],[]⟩] none (.ret (.var 1)),
   .mk [⟨.con "Option.Some" [.var],[0]⟩] none
    (.letIn (.app (.var 4) [.var 0]) (listFromAfterCall filter))]

/-- get の Some の値、callback の値、加算、append をそれぞれ一度だけ束縛する。 -/
private def listFromBody (filter : Bool) : Comp :=
  .letIn (.app (.prim "List.get" [.tvar 0] [] []) [.var 3,.var 1])
    (.match (.var 0) (listFromArms filter))

/-- 実ソースの mapFrom/filterFrom と同じ引数と通常の再帰呼出し。 -/
private def listFromRow (filter : Bool) : StandardContracts.Row :=
  ⟨fromName filter,valueParams (if filter then 1 else 2),1,fromTel filter,
    some (listFromBody filter),.core,[if filter then .listFilter else .listMap]⟩

private def listHigherRow (filter : Bool) : StandardContracts.Row :=
  ⟨if filter then "List.filter" else "List.map",valueParams (if filter then 1 else 2),1,
    .param "xs" (.list (.tvar 0)) (.param (if filter then "p" else "f") (callbackType filter)
      (.done (.list (resultType filter)) (Eff.row 0))),
    some (.app (.fnRef (fromName filter) (typeArgs filter) [Eff.row 0])
      [.var 1,.var 0,zero,.list []]),.core,[if filter then .listFilter else .listMap]⟩

/-- 参照する三つの組込み署名。許容は型引数の個数だけを検査する。 -/
private def listGetSig : PrimSig :=
  ⟨valueParams 1,0,["xs","i"],[.list (.tvar 0),.base .integer],.data "Option" [.tvar 0],
    Eff.empty,(fun _ ts => ts.length = 1),.pure,none,[],.untargeted⟩
private def listAppendSig : PrimSig :=
  ⟨valueParams 1,0,["xs","x"],[.list (.tvar 0),.tvar 0],.list (.tvar 0),
    Eff.empty,(fun _ ts => ts.length = 1),.pure,none,[],.untargeted⟩
def additionSignature : PrimSig :=
  ⟨[],0,["left","right"],[.base .integer,.base .integer],.base .integer,
    Eff.empty,(fun _ ts => ts = []),.pure,none,[],.untargeted⟩

private theorem subst_row_self :
    substAtoms [Eff.row 0] (Eff.row 0).atoms = (Eff.row 0).atoms := by
  funext a
  cases a with
  | name l r => simp [substAtoms,Eff.row,Eff.atoms,Eff.test]
  | rho i => cases i <;> simp [substAtoms,Eff.row,Eff.atoms,Eff.test]


private def listFromDefinition (filter : Bool) : Def :=
  ⟨valueParams (if filter then 1 else 2),1,(fromTel filter).names,(fromTel filter).inputs,
    (fromTel filter).result,(fromTel filter).effect,listFromBody filter, []⟩

local macro "list_simp" : tactic => `(tactic|
  simp_all [valueParams,resultType,callbackType,fromTel,fromName,typeArgs,
    listFromRow,listHigherRow,listGetSig,listAppendSig,additionSignature,
    listFromDefinition,Def.tel,PrimSig.tel,signatureTel,Tel.names,Tel.inputs,Tel.result,Tel.effect,
    TypeCtx.valueParam,TypeCtx.kinds,TypeCtx.constraints,TParamDecl.constraints,
    TypeAnnotations,Ty.Annotation,Ty.WF,Tel.WF,Ty.WFList,Ty.Sorted,Tel.Sorted,sortedTys,sortedEff,
    Ty.Declared,Tel.Declared,declaredTys,declaredEff,Ty.HasKind,kindsTel,kindsList,kindsEff,
    NamesWF,Eff.WF,Eff.Canonical,Eff.empty,Eff.row,Eff.norm,Ordinary,Ty.core,
    Builtins.RangeAdmissible,instantiatedTel,Tel.instR,Tel.substRAt,Tel.mapRanges,Tel.rawMapRanges,Ty.rawMapRanges,Eff.rawMapRanges,mapRangeAtoms,Tel.bind,Tel.rawBind,Ty.bind,Ty.rawBind,rawBindTys,
    Ty.norm,Tel.norm,Ty.normTys,typeEnvAt,SubstEnv.up,SubstEnv.rangesOnly,
    Eff.rawBind,rowFails,subst_row_self,substAtoms_nil,instAtoms_nil,
    Qsig,QTel,QTy,QTys,QEff,Qempty,Eff.RowsIn,Tel.RowsIn,Ty.RowsIn,Ty.RowsInList,
    RowTransport,NoFail,Eff.test,Eff.atoms,Eff.fails,shiftVTys,Eff.shiftV,Ty.shiftV,Tel.shiftV,Ctx.extend,
    bindParams,localExtend,Pred.lift,liftMany])

private theorem variable_annotation {P Γ} (filter : Bool) (i : Nat)
    (inside : i < (if filter then 1 else 2)) :
    Ty.Annotation P (valueParams (if filter then 1 else 2)) Γ (.tvar i) := by
  cases filter <;> constructor <;> list_simp

private theorem primitive_typed {P B Ψ Q C Γ Φ b s ts ns as r}
    (lookup : B.sig b = some s)
    (range : B.RangeAdmissible b s []) (names : NamesWF s.names s.params)
    (admissible : PrimitiveAdmissible C Γ.length s Q ts [])
    (inst : SignatureInstance P C Γ (Tel.instR [] s.tel) (TypeCtx.kinds s.tparams) ts [])
    (normal : (.dependentFn (instantiatedTel (Tel.instR [] s.tel) ts []) : Ty).norm =
      (Ty.fn ns as r Eff.empty).norm)
    (annotation : Ty.Annotation P C Γ (.fn ns as r Eff.empty)) :
    HasTypeVQ P B Ψ Q C Γ Φ (.prim b ts [] []) (.fn ns as r Eff.empty) :=
  (HasTypeVQ.V_Prim lookup range names admissible inst).convert normal annotation

private theorem singleton_kind {P C a}
    (kind : Ty.HasKind P (TypeCtx.kinds C) a .value) (ordinary : Ordinary a) :
    TypeArgsKinded P C [a] [.value] := by
  refine ⟨rfl,?_⟩
  rintro (_|j) b k hb hk
  · cases Option.some.inj hb
    cases Option.some.inj hk
    exact ⟨kind,fun _ => ordinary⟩
  · simp at hb

private theorem list_primitive {P B Ψ Q Γ Φ} (filter : Bool) (i : Nat)
    (inside : i < (if filter then 1 else 2))
    (arity : P.DataArity "Option" 1)
    (get : B.sig "List.get" = some listGetSig)
    (append : ∀ Ψ Q Γ Φ i, i < (if filter then 1 else 2) →
      HasTypeVQ P B Ψ Q (valueParams (if filter then 1 else 2)) Γ Φ
        (.prim "List.append" [.tvar i] [] [])
        (.fn ["xs","x"] [.list (.tvar i),.tvar i] (.list (.tvar i)) Eff.empty))
    (addition : B.sig "%Integer.add" = some additionSignature) :
    HasTypeVQ P B Ψ Q (valueParams (if filter then 1 else 2)) Γ Φ
      (.prim "List.get" [.tvar i] [] [])
      (.fn ["xs","i"] [.list (.tvar i),.base .integer] (.data "Option" [.tvar i]) Eff.empty) ∧
    HasTypeVQ P B Ψ Q (valueParams (if filter then 1 else 2)) Γ Φ
      (.prim "List.append" [.tvar i] [] [])
      (.fn ["xs","x"] [.list (.tvar i),.tvar i] (.list (.tvar i)) Eff.empty) ∧
    HasTypeVQ P B Ψ Q (valueParams (if filter then 1 else 2)) Γ Φ
      (.prim "%Integer.add" [] [] [])
      (.fn ["left","right"] [.base .integer,.base .integer] (.base .integer) Eff.empty) := by
  have ann := variable_annotation (P := P) (Γ := Γ) filter i inside
  have ar : ∃ n, P.DataArity "Option" n ∧ 1 = n := ⟨1,arity,rfl⟩
  have kind : Ty.HasKind P (TypeCtx.kinds (valueParams (if filter then 1 else 2))) (.tvar i) .value := by
    simp [valueParams,TypeCtx.kinds,TypeCtx.valueParam,inside,Ty.HasKind]
  constructor
  · apply primitive_typed get
    · list_simp
    · list_simp
    · constructor <;> list_simp
    · constructor
      · list_simp
      · intro a ha; cases List.mem_singleton.mp ha; exact ann
      · exact singleton_kind kind (by intro b t e; simp [Ty.core])
      · intro e he; cases he
      · intro e he; cases he
      · constructor <;> list_simp
      · simp [Ty.RangesScoped]
      · intro e he; cases he
    · list_simp
      simpa [FnView.toTel,Ty.toTel,shiftVTys,Ty.shiftV,Eff.shiftV,Eff.empty] using Ty.foldFn_toTel ⟨["xs","i"],[.list (.tvar i),.base .integer],.data "Option" [.tvar i],Eff.empty,by simp [NamesWF]⟩
    · constructor <;> list_simp
  · constructor
    · exact append _ _ _ _ i inside
    · apply primitive_typed addition
      · list_simp
      · list_simp
      · constructor <;> list_simp
      · constructor
        · list_simp
        · intro a ha; cases ha
        · exact ⟨rfl,by intro j a k ha; cases ha⟩
        · intro e he; cases he
        · intro e he; cases he
        · constructor <;> list_simp
        · simp [Ty.RangesScoped]
        · intro e he; cases he
      · list_simp
        simpa [FnView.toTel,Ty.toTel,shiftVTys,Ty.shiftV,Eff.shiftV,Eff.empty] using Ty.foldFn_toTel ⟨["left","right"],[.base .integer,.base .integer],.base .integer,Eff.empty,by simp [NamesWF]⟩
      · constructor <;> list_simp

private theorem from_annotation {P Γ} (filter : Bool) :
    Ty.Annotation P (valueParams (if filter then 1 else 2)) Γ (.dependentFn (fromTel filter)) := by
  cases filter <;> constructor <;> list_simp

private theorem from_instance {P Γ} (filter : Bool) :
    SignatureInstance P (valueParams (if filter then 1 else 2)) Γ
      (listFromDefinition filter).tel (TypeCtx.kinds (listFromDefinition filter).tparams) (typeArgs filter) [Eff.row 0] := by
  have selfrow := subst_row_self
  simp only [Eff.row,Eff.atoms] at selfrow
  cases filter <;> constructor
  all_goals
    solve
    | list_simp
    | (constructor <;> list_simp)
    | (list_simp; constructor <;> constructor <;> list_simp)
    | (intro e he; cases List.mem_singleton.mp he; constructor <;> list_simp)
    | (intro e he; cases List.mem_singleton.mp he; list_simp)
    | (simp [typeArgs,Ty.RangesScoped,Eff.RangesScoped,Eff.row,rangesScopedTypes])
    | (constructor; list_simp; rintro (_|(_|j)) a k ha hk <;> list_simp <;> (subst_vars; list_simp))

private theorem fold_from (filter : Bool) : Ty.foldFn (fromTel filter) =
    .fn (fromTel filter).names (fromTel filter).inputs (.list (resultType filter)) (Eff.row 0) := by
  cases filter
  · simpa [FnView.toTel,Ty.toTel,fromTel,callbackType,resultType,Tel.names,Tel.inputs,
      shiftVTys,Ty.shiftV,Eff.shiftV,Eff.row] using
      Ty.foldFn_toTel ⟨(fromTel false).names,(fromTel false).inputs,.list (.tvar 1),Eff.row 0,
        by simp [fromTel,Tel.names,Tel.inputs,NamesWF]⟩
  · simpa [FnView.toTel,Ty.toTel,fromTel,callbackType,resultType,Tel.names,Tel.inputs,
      shiftVTys,Ty.shiftV,Eff.shiftV,Eff.row] using
      Ty.foldFn_toTel ⟨(fromTel true).names,(fromTel true).inputs,.list (.tvar 0),Eff.row 0,
        by simp [fromTel,Tel.names,Tel.inputs,NamesWF]⟩

private theorem from_function {P B Ψ Q Γ Φ} (filter : Bool)
    (lookup : P.defs (fromName filter) = some (listFromDefinition filter))
    (sat : ∀ i, i < (if filter then 1 else 2) →
      B.sat (TypeCtx.constraints (valueParams (if filter then 1 else 2))) (.tvar i) {}) :
    HasTypeVQ P B Ψ Q (valueParams (if filter then 1 else 2)) Γ Φ
      (.fnRef (fromName filter) (typeArgs filter) [Eff.row 0])
      (.fn (fromTel filter).names (fromTel filter).inputs (.list (resultType filter)) (Eff.row 0)) := by
  have selfrow := subst_row_self
  simp only [Eff.row,Eff.atoms] at selfrow
  have names : NamesWF (listFromDefinition filter).names (listFromDefinition filter).params := by
    cases filter <;> simp [listFromDefinition,fromTel,NamesWF,Tel.names,Tel.inputs]
  have admissible : Admissible B (valueParams (if filter then 1 else 2)) Γ.length
      (TypeCtx.constraints (listFromDefinition filter).tparams) 1
      (Qsig (listFromDefinition filter).params (listFromDefinition filter).ret (listFromDefinition filter).eff) Q
      (typeArgs filter) [Eff.row 0] (listFromDefinition filter).eff := by
    cases filter <;> constructor
    all_goals first | (constructor <;> list_simp) | list_simp
    all_goals rintro (_|(_|j)) a p ha hp <;> list_simp
    all_goals subst_vars; list_simp
    all_goals first | exact sat 0 (by decide) | exact sat 1 (by decide)
  have typed := HasTypeVQ.fun_empty (Ψ := Ψ) (Φ := Φ) lookup names (by rfl) admissible (from_instance filter)
  apply typed.convert
  · have fold := fold_from filter
    cases filter <;> list_simp
  · cases filter <;> constructor <;> list_simp

/-- Option の同じ二つの宣言と、他の Option 構成子がないことを照合する。 -/
abbrev ListOptionDeclarations := StandardActualListBodies.ListOptionDeclarations

private theorem option_alternatives {P} (decls : ListOptionDeclarations P) :
    AltsTy P [⟨.con "Option.None" [],[]⟩] (.data "Option" [.tvar 0]) [] ∧
    AltsTy P [⟨.con "Option.Some" [.var],[0]⟩] (.data "Option" [.tvar 0]) [.tvar 0] := by
  constructor
  · refine ⟨by simp,rfl,?_,?_⟩
    · intro alt h; cases Option.some.inj h; rfl
    · intro alt h; cases List.mem_singleton.mp h
      exact ⟨[],.P_Con decls.none_decl rfl (by simp) .nil,by simp,rfl⟩
  · refine ⟨by simp,rfl,?_,?_⟩
    · intro alt h; cases Option.some.inj h; rfl
    · intro alt h; cases List.mem_singleton.mp h
      refine ⟨[.tvar 0],.P_Con decls.some_decl rfl ?_ (.cons .P_Var .nil),by simp,rfl⟩
      intro a ha; cases List.mem_singleton.mp ha; simp [Ty.WF]

private theorem option_exhaustive {P} (decls : ListOptionDeclarations P) (a : Ty) :
    Exhaustive P (.data "Option" [a]) [.con "Option.None" [],.con "Option.Some" [.var]] := by
  intro v inhabitant
  change Inhabits P (.data "Option" [a.norm]) v at inhabitant
  have aux : ∀ t v, Inhabits P t v → t = .data "Option" [a.norm] →
      ∃ p ∈ [Pat.con "Option.None" [],.con "Option.Some" [.var]], (matchVal p v).isSome := by
    intro t v h eq
    cases h <;> try (solve | cases eq)
    case const c => cases c <;> cases eq
    case atError => simp [atErrorType] at eq
    case con c ts tys args cd lookup ntys wf fields =>
      have owner := (Ty.data.inj eq).1
      rcases decls.only c cd lookup owner with hc | hc
      · subst c
        have hd := Option.some.inj (lookup.symm.trans decls.none_decl)
        subst cd
        cases fields
        exact ⟨.con "Option.None" [],by simp,by simp [matchVal,matchList]⟩
      · subst c
        have hd := Option.some.inj (lookup.symm.trans decls.some_decl)
        subst cd
        cases fields with
        | cons value rest =>
          cases rest
          exact ⟨.con "Option.Some" [.var],by simp,by simp [matchVal,matchList]⟩
  exact aux _ _ inhabitant rfl

private theorem pure_effect {P B Ψ Q C Γ Φ R m a Δ} (ann : Ty.Annotation P C Γ a)
    (typed : HasTypeCQ P B Ψ Q C Γ Φ R m a Eff.empty Δ) :
    HasTypeCQ P B Ψ Q C Γ Φ R m a (Eff.row 0) Δ := by
  apply HasTypeCQ.C_Sub₀ typed .refl _ ann.wf ann.sorted ann.declared
  constructor
  · intro a h; simp [Eff.mem,Eff.empty,Eff.test,Eff.atoms] at h
  · intro t h; simp [Eff.memFail,Eff.empty,Eff.fails] at h

local macro "list_var" : tactic => `(tactic| (refine HasTypeVQ.V_Var rfl ?_; intro b t e; list_simp))

local macro "list_index_step" f:term : tactic => `(tactic|
  (apply pure_effect (by constructor <;> list_simp)
   apply HasTypeCQ.C_App ($f _ _)
   exact .cons (by list_var) (.cons (.V_Const trivial) .nil)))
local macro "list_append_step" f:term : tactic => `(tactic|
  (apply pure_effect (by constructor <;> list_simp)
   apply HasTypeCQ.C_App ($f _ _)
   exact .cons (by list_var) (.cons (by list_var) .nil)))
local macro "list_recurse_step" f:term : tactic => `(tactic|
  (apply HasTypeCQ.C_App ($f _ _)
   exact .cons (by list_var) (.cons (by list_var) (.cons (by list_var) (.cons (by list_var) .nil)))))

private theorem from_body {P B} (filter : Bool) (decls : ListOptionDeclarations P)
    (get : B.sig "List.get" = some listGetSig)
    (append : ∀ Ψ Q Γ Φ i, i < (if filter then 1 else 2) →
      HasTypeVQ P B Ψ Q (valueParams (if filter then 1 else 2)) Γ Φ
        (.prim "List.append" [.tvar i] [] [])
        (.fn ["xs","x"] [.list (.tvar i),.tvar i] (.list (.tvar i)) Eff.empty))
    (addition : B.sig "%Integer.add" = some additionSignature)
    (lookup : P.defs (fromName filter) = some (listFromDefinition filter))
    (sat : ∀ i, i < (if filter then 1 else 2) →
      B.sat (TypeCtx.constraints (valueParams (if filter then 1 else 2))) (.tvar i) {}) :
    TelBodyTy P B StoreTy.empty (QTel (fromTel filter))
      (valueParams (if filter then 1 else 2)) [] [] (fromTel filter) (listFromBody filter) := by
  have ar : ∃ n, P.DataArity "Option" n ∧ 1 = n := ⟨1,decls.arity,rfl⟩
  have getFn := fun Γ Φ => (list_primitive (P := P) (B := B) (Ψ := StoreTy.empty)
    (Q := QTel (fromTel filter)) (Γ := Γ) (Φ := Φ) filter 0 (by cases filter <;> decide)
      decls.arity get append addition).1
  have appendFn := fun Γ Φ => (list_primitive (P := P) (B := B) (Ψ := StoreTy.empty)
    (Q := QTel (fromTel filter)) (Γ := Γ) (Φ := Φ) filter (if filter then 0 else 1)
      (by cases filter <;> decide) decls.arity get append addition).2.1
  have addFn := fun Γ Φ => (list_primitive (P := P) (B := B) (Ψ := StoreTy.empty)
    (Q := QTel (fromTel filter)) (Γ := Γ) (Φ := Φ) filter 0 (by cases filter <;> decide)
      decls.arity get append addition).2.2
  have recFn := fun Γ Φ => from_function (P := P) (B := B) (Ψ := StoreTy.empty)
    (Q := QTel (fromTel filter)) (Γ := Γ) (Φ := Φ) filter lookup sat
  have alts := option_alternatives decls
  cases filter
  all_goals
    apply TelBodyTy.param; apply TelBodyTy.param; apply TelBodyTy.param; apply TelBodyTy.param
    apply TelBodyTy.done
    dsimp only [listFromBody,listFromArms,listFromAfterCall]
    apply HasTypeCQ.C_Let (a := .data "Option" [.tvar 0])
    · apply pure_effect (by constructor <;> list_simp)
      apply HasTypeCQ.C_App (getFn _ _)
      exact .cons (by list_var) (.cons (by list_var) .nil)
    · apply HasTypeCQ.C_Match (obs := none)
      · list_var
      · intro t h; cases h
      · apply HasTypeArmsQ.plainEmpty alts.1 (by simp [pathFacts,FactsWF])
        · apply pure_effect (by constructor <;> list_simp)
          exact .C_Return (by list_var)
        · apply HasTypeArmsQ.plainEmpty alts.2 (by simp [pathFacts,FactsWF])
          · apply HasTypeCQ.C_Let
            · apply HasTypeCQ.C_App
              · list_var
              · exact .cons (by list_var) .nil
            · first
              | (apply HasTypeCQ.C_Let (a := .base .integer)
                 · list_index_step addFn
                 · apply HasTypeCQ.C_Let (a := .list (.tvar 1))
                   · list_append_step appendFn
                   · list_recurse_step recFn
                   · list_simp
                 · list_simp)
              | (apply HasTypeCQ.C_If
                 · list_var
                 · rfl
                 · apply HasTypeCQ.C_Let (a := .base .integer)
                   · list_index_step addFn
                   · apply HasTypeCQ.C_Let (a := .list (.tvar 0))
                     · list_append_step appendFn
                     · list_recurse_step recFn
                     · list_simp
                   · list_simp
                 · apply HasTypeCQ.C_Let (a := .base .integer)
                   · list_index_step addFn
                   · list_recurse_step recFn
                   · list_simp)
            · list_simp
          · apply HasTypeArmsQ.nil; constructor <;> list_simp
      · list_simp
      · simpa [unguardedPats,Ty.shiftV,shiftVTys] using option_exhaustive decls (.tvar 0)
    · list_simp

/-- 同じ再帰定義と組込みの宣言から、通常本体の静的な結果型と効果を構成する。 -/
private theorem listFrom_body_typed {P B} (filter : Bool) (decls : ListOptionDeclarations P)
    (get : B.sig "List.get" = some listGetSig)
    (append : ∀ Ψ Q Γ Φ i, i < (if filter then 1 else 2) →
      HasTypeVQ P B Ψ Q (valueParams (if filter then 1 else 2)) Γ Φ
        (.prim "List.append" [.tvar i] [] [])
        (.fn ["xs","x"] [.list (.tvar i),.tvar i] (.list (.tvar i)) Eff.empty))
    (addition : B.sig "%Integer.add" = some additionSignature)
    (lookup : P.defs (listFromRow filter).name = some (listFromDefinition filter))
    (sat : ∀ i, i < (listFromRow filter).tparams.length →
      B.sat (TypeCtx.constraints (listFromRow filter).tparams) (.tvar i) {}) :
    (listFromRow filter).BodyTyped P B := by
  refine ⟨listFromDefinition filter,rfl,?_,?_,?_,?_⟩
  · cases filter <;> list_simp
  · cases filter <;> list_simp
  · exact (from_annotation (P := P) (Γ := []) filter).range_empty
  · cases filter <;> exact from_body _ decls get append addition lookup sat

/-- 公開 map/filter は同じ helper を、添字0と空のaccで一度呼ぶ。 -/
private theorem listHigher_body_typed {P B} (filter : Bool)
    (lookup : P.defs (listFromRow filter).name = some (listFromDefinition filter))
    (sat : ∀ i, i < (listHigherRow filter).tparams.length →
      B.sat (TypeCtx.constraints (listHigherRow filter).tparams) (.tvar i) {}) :
    (listHigherRow filter).BodyTyped P B := by
  have recFn := fun Γ Φ => from_function (P := P) (B := B) (Ψ := StoreTy.empty)
    (Q := QTel (listHigherRow filter).tel) (Γ := Γ) (Φ := Φ) filter lookup (by simpa [listHigherRow,valueParams] using sat)
  cases filter
  all_goals
    refine ⟨_,rfl,?_,?_,?_,TelBodyTy.param (TelBodyTy.param (TelBodyTy.done ?_))⟩
    · list_simp
    · list_simp
    · constructor <;> list_simp
    · apply HasTypeCQ.C_App (recFn _ _)
      refine .cons (by list_var) (.cons (by list_var) (.cons (.V_Const trivial) (.cons ?_ .nil)))
      exact .V_List .nil (by list_simp) (by list_simp) (by list_simp)



-- 合成用のDefの型付け。元の本体は関数参照名だけが異なる。
theorem from_typed {P B} (filter : Bool) (decls : ListOptionDeclarations P)
    (get : B.sig "List.get" = some listGetSig)
    (append : ∀ Ψ Q Γ Φ i, i < (if filter then 1 else 2) →
      HasTypeVQ P B Ψ Q (valueParams (if filter then 1 else 2)) Γ Φ
        (.prim "List.append" [.tvar i] [] [])
        (.fn ["xs","x"] [.list (.tvar i),.tvar i] (.list (.tvar i)) Eff.empty))
    (addition : B.sig "%Integer.add" = some additionSignature)
    (lookup : P.defs (fromName filter) = some (listFromDefinition filter))
    (sat : ∀ i, i < (listFromRow filter).tparams.length →
      B.sat (TypeCtx.constraints (listFromRow filter).tparams) (.tvar i) {}) :
    (listFromDefinition filter).WellTyped P B :=
  by
    obtain ⟨d, hd, ht⟩ := listFrom_body_typed filter decls get append addition lookup sat
    cases Option.some.inj (hd.symm.trans rfl)
    exact ht

theorem higher_typed {P B} (filter : Bool)
    (lookup : P.defs (fromName filter) = some (listFromDefinition filter))
    (sat : ∀ i, i < (listHigherRow filter).tparams.length →
      B.sat (TypeCtx.constraints (listHigherRow filter).tparams) (.tvar i) {}) :
    (listHigherRow filter).BodyTyped P B := listHigher_body_typed filter lookup sat

end
end Benitoite.Release.Refinement.StandardModelOrdinaryList

/-! # 添字と累積の長さを検査するmap・filter（合成表の名前） -/
namespace Benitoite.Release.Refinement.StandardModelPreciseList
open StandardHeadTail
noncomputable section
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

private def params (filter : Bool) : TypeCtx := List.replicate (if filter then 1 else 2) TypeCtx.valueParam
private def output (filter : Bool) : Ty := if filter then .tvar 0 else .tvar 1
private def arguments (filter : Bool) : List Ty := if filter then [.tvar 0] else [.tvar 0,.tvar 1]
private def callback (filter : Bool) : Ty :=
  .fn ["value"] [.tvar 0] (if filter then .base .boolean else .tvar 1) (Eff.row 0)
private def relation (filter : Bool) (a b : Term) : Pred := if filter then .le a b else .eq a b

def fromName (filter : Bool) : String := if filter then "%List.filterFrom.refined" else "%List.mapFrom.refined"
/-- 累積の長さと添字の関係。map は等号、filter は ≤ である。 -/
def invariant (filter : Bool) (acc index : Term) : Pred :=
  relation filter (length acc) index
/-- 引数は元の列・callback・元の列の長さ・添字・累積の順である。 -/
def fromTel (filter : Bool) : Tel :=
  .param "xs" (.list (.tvar 0)) (.param (if filter then "p" else "f") (callback filter)
    (.param "n" (.refined (.base .integer) (.eq (.var 0) (length (.var 2))))
      (.param "i" (.refined (.base .integer) (.le (.var 0) (.var 1)))
        (.param "acc" (.refined (.list (output filter)) (invariant filter (.var 0) (.var 1)))
          (.done (.refined (.list (output filter)) (relation filter (length (.var 0)) (length (.var 5)))) (Eff.row 0))))))
def publicTel (filter : Bool) : Tel :=
  .param "xs" (.list (.tvar 0)) (.param (if filter then "p" else "f") (callback filter)
    (.done (.refined (.list (output filter)) (relation filter (length (.var 0)) (length (.var 2)))) (Eff.row 0)))

private def one : Val := .const (.integer ⟨1,by decide⟩)
private def zero : Val := .const (.integer ⟨0,by decide⟩)
private def recurse (filter : Bool) (xs f n i acc : Nat) : Comp :=
  .app (.fnRef (fromName filter) (arguments filter) [Eff.row 0]) [.var xs,.var f,.var n,.var i,.var acc]
private def increment : Comp := .app (.prim addName [] [] []) [.var 4,one]
/-- 添字を一つ進めてから、要素（mapはcallbackの値、filterは元の要素）を累積へ足す。 -/
private def appended (filter : Bool) : Comp :=
  .letIn increment
    (.letIn (.app (.prim "List.append" [output filter] [] []) [.var 4,.var (if filter then 2 else 1)])
      (recurse filter 9 8 7 1 0))
private def skipped : Comp := .letIn increment (recurse true 8 7 6 0 4)
private def afterCallback (filter : Bool) : Comp :=
  if filter then .ite (.var 0) (appended true) skipped else appended false
/-- `i < n` の枝。要素を一度だけ読み、callbackの結果を一度束縛する。 -/
private def inRange (filter : Bool) : Comp :=
  .letIn (.app (.prim "List.getFront" [.tvar 0] [] []) [.var 5,.var 2])
    (.letIn (.app (.var 5) [.var 0]) (afterCallback filter))

/-- 添字が長さに届けば累積を返し、届かなければ一要素を処理して再帰する。 -/
def fromBody (filter : Bool) : Comp :=
  .letIn (.app (.prim lessName [] [] []) [.var 1,.var 2])
    (.ite (.var 0) (inRange filter) (.ret (.var 1)))
/-- 長さを一度だけ求め、添字0と空の累積で補助を呼ぶ。 -/
def publicBody (filter : Bool) : Comp :=
  .letIn (.app (.prim "List.length" [.tvar 0] [] []) [.var 1])
    (.app (.fnRef (fromName filter) (arguments filter) [Eff.row 0]) [.var 2,.var 1,.var 0,zero,.list []])
def fromRow (filter : Bool) : StandardContracts.Row :=
  ⟨fromName filter,params filter,1,fromTel filter,some (fromBody filter),.core,[if filter then .listFilter else .listMap]⟩
def publicRow (filter : Bool) : StandardContracts.Row :=
  ⟨if filter then "List.filter" else "List.map",params filter,1,publicTel filter,some (publicBody filter),.core,
    [if filter then .listFilter else .listMap]⟩
def fromDefinition (filter : Bool) : Def :=
  ⟨params filter,1,(fromTel filter).names,(fromTel filter).inputs,(fromTel filter).result,(fromTel filter).effect,fromBody filter, []⟩
def publicDefinition (filter : Bool) : Def :=
  ⟨params filter,1,(publicTel filter).names,(publicTel filter).inputs,(publicTel filter).result,(publicTel filter).effect,publicBody filter, []⟩

private theorem row_self : substAtoms [Eff.row 0] (Eff.row 0).atoms = (Eff.row 0).atoms := by
  funext a
  cases a with
  | name l r => simp [substAtoms,Eff.row,Eff.atoms,Eff.test]
  | rho i => cases i <;> simp [substAtoms,Eff.row,Eff.atoms,Eff.test]

/-- 本体と公開の NonEmptyList.tail が読む型引数を一つ持つ五つの組込み。 -/
private inductive Primitive where | head | tail | length | front | append
private def Primitive.name : Primitive → String
  | .head => "List.head" | .tail => "List.tail"
  | .length => "List.length" | .front => "List.getFront" | .append => "List.append"
private def Primitive.signature : Primitive → PrimSig
  | .head => headSignature | .tail => tailSignature
  | .length => StandardListLengthResponse.signature | .front => StandardSafe.frontSig
  | .append => appendSignature
private def Primitive.tel (p : Primitive) (a : Ty) : Tel :=
  match p with
  | .head => .param "xs" (.list a) (.done (.refined (.data "Option" [a]) (headPredicate (.var 0) (.var 1))) Eff.empty)
  | .tail => .param "xs" (.list a) (.done (.refined (.data "Option" [.list a]) (tailPredicate (.var 0) (.var 1))) Eff.empty)
  | .length => .param "xs" (.list a)
      (.done (.refined (.base .integer) (StandardListLengthResponse.predicate (.var 0) (.var 1))) Eff.empty)
  | .front => .param "xs" (.list a) (.param "index" (.base .integer) (.done a Eff.empty))
  | .append => .param "xs" (.list a) (.param "x" a (.done (.refined (.list a) (appendPredicate (.var 0) (.var 2))) Eff.empty))

/-- 比較と加算の具体化した依存列（StandardOperatorPrecision.instantiated の二項の形）。 -/
private def operatorTel (less : Bool) : Tel :=
  .param "left" (.base .integer) (.param "right" (.base .integer)
    (.done (if less then .refined (.base .boolean) (predicateIff (boolCond (.var 0) true) (.lt (.var 2) (.var 1)))
      else .refined (.base .integer) (.eq (.var 0) (.add (.var 2) (.var 1)))) Eff.empty))

private def headType (xs : Term) : Ty := .refined (.data "Option" [.tvar 0])
  (headPredicate (.var 0) (termBind (fun i => some (.var (i+1))) xs))
private def tailType (xs : Term) : Ty := .refined (.data "Option" [.list (.tvar 0)])
  (tailPredicate (.var 0) (termBind (fun i => some (.var (i+1))) xs))
private def lessType (i n : Term) : Ty := .refined (.base .boolean)
  (predicateIff (boolCond (.var 0) true)
    (.lt (termBind (fun k => some (.var (k+1))) i) (termBind (fun k => some (.var (k+1))) n)))
private def addType (i : Term) : Ty := .refined (.base .integer)
  (.eq (.var 0) (.add (termBind (fun k => some (.var (k+1))) i) (.integer 1)))
private def lengthType (xs : Term) : Ty := .refined (.base .integer)
  (StandardListLengthResponse.predicate (.var 0) (termBind (fun k => some (.var (k+1))) xs))
private def appendType (filter : Bool) (xs : Term) : Ty := .refined (.list (output filter))
  (appendPredicate (.var 0) (termBind (fun k => some (.var (k+1))) xs))

private theorem empty_range : mapRangeAtoms (rangeAt 0 []) (fun _ => false) = (fun _ => false) := by
  funext a; cases a <;> simp [mapRangeAtoms]

local macro "walk_simp" : tactic => `(tactic|
 try simp_all [InternalContracts.length,InternalContracts.nonemptyMap,InternalContracts.nonempty,nonemptyType,nonemptyPredicate,headType,tailType,lessType,addType,lengthType,appendType,operatorTel,empty_range,Tel.argumentsEnv,valEnv,Val.toTerm?,Primitive.name,Primitive.signature,Primitive.tel,params,output,arguments,callback,relation,invariant,fromName,fromTel,publicTel,fromRow,
   publicRow,fromDefinition,publicDefinition,headSignature,tailSignature,appendSignature,StandardListLengthResponse.signature,StandardListLengthResponse.predicate,StandardSafe.frontSig,
   headPredicate,tailPredicate,appendPredicate,length,someField,lessName,addName,predicateIff,boolCond,one,zero,
   Def.tel,PrimSig.tel,signatureTel,Tel.names,Tel.inputs,Tel.result,Tel.effect,
   TypeCtx.valueParam,TypeCtx.kinds,TypeCtx.constraints,TParamDecl.constraints,
   TypeAnnotations,RowAnnotations,Ty.Annotation,Ty.WF,Tel.WF,Ty.WFList,Ty.Sorted,Tel.Sorted,sortedTys,sortedEff,
   Ty.Declared,Tel.Declared,declaredTys,declaredEff,Ty.HasKind,kindsTel,kindsList,kindsEff,
   NamesWF,Eff.WF,Eff.Canonical,Eff.empty,Eff.row,Eff.norm,Ordinary,Ty.core,Ty.NotContCore,
   Builtins.RangeAdmissible,instantiatedTel,Tel.instR,Tel.substRAt,Tel.mapRanges,Tel.rawMapRanges,
   Ty.rawMapRanges,Eff.rawMapRanges,mapRangeAtoms,Tel.bind,Tel.rawBind,Ty.bind,Ty.rawBind,rawBindTys,
   Ty.norm,Tel.norm,Ty.normTys,typeEnvAt,SubstEnv.up,SubstEnv.rangesOnly,Eff.rawBind,rowFails,
   substAtoms_nil,instAtoms_nil,row_self,Qsig,QTel,QTy,QTys,QEff,Qempty,Eff.RowsIn,Tel.RowsIn,Ty.RowsIn,Ty.RowsInList,
   RowTransport,NoFail,SatAll,Eff.test,Eff.atoms,Eff.fails,Eff.shiftV,Ty.shiftV,shiftVTys,Tel.shiftV,Ctx.extend,
   bindParams,localExtend,Pred.lift,liftMany,predBind,termBind,termBind?,upValues,
   Ty.refineNorm,Ty.packRefinements,Ty.refinementPredicates,Pred.conjuncts,Pred.ofConjuncts,
   Pred.Sorted,Pred.WF,Pred.Declared,Pred.VarsIn,Term.HasSort,Term.References,Term.VarsIn,Term.Shape,
   Term.Declared,Ctx.Readable,Ctx.declarationSelf,Ty.HasSort,Ty.sort?,Measure.input,Measure.output,Comparison.Allowed])

/-- 非空 map・公開の参照・Option の補題が使う宣言と制約充足。添字の本体の組込みの署名を含めない。 -/
structure Common (P : Program) (B : Builtins) : Prop where
  declarations : StandardActualListBodies.ListOptionDeclarations P
  sat : ∀ C a, B.sat C a {}

/-- 添字で読む補助と公開の本体が使う組込みの署名と、補助の定義の lookup。 -/
structure Inputs (P : Program) (B : Builtins) : Prop extends Common P B where
  length : B.sig "List.length" = some StandardListLengthResponse.signature
  front : B.sig "List.getFront" = some StandardSafe.frontSig
  less : B.sig lessName = some lessEntry.signature
  add : B.sig addName = some addEntry.signature
  append : B.sig "List.append" = some appendSignature
  helpers : ∀ filter, P.defs (fromName filter) = some (fromDefinition filter)

/-- 公開の NonEmptyList.tail の本体が使う Option の宣言・tail の署名・制約充足。 -/
structure TailInputs (P : Program) (B : Builtins) : Prop extends Common P B where
  tail : B.sig "List.tail" = some tailSignature

private theorem from_instance {P Γ} (filter : Bool) :
    SignatureInstance P (params filter) Γ (fromDefinition filter).tel
      (TypeCtx.kinds (fromDefinition filter).tparams) (arguments filter) [Eff.row 0] := by
  have selfrow := row_self
  simp only [Eff.row,Eff.atoms] at selfrow
  cases filter <;> constructor
  all_goals
    solve
    | walk_simp
    | (constructor <;> walk_simp)
    | (walk_simp; constructor <;> constructor <;> walk_simp)
    | (intro e he; cases List.mem_singleton.mp he; constructor <;> walk_simp)
    | (intro e he; cases List.mem_singleton.mp he; walk_simp)
    | (simp [arguments,Ty.RangesScoped,Eff.RangesScoped,Eff.row,rangesScopedTypes])
    | (constructor; walk_simp; rintro (_|(_|j)) a k ha hk <;> walk_simp <;> (subst_vars; walk_simp))

private theorem from_reference {P B Ψ Q Γ Φ} (inp : Inputs P B) (filter : Bool) :
    HasTypeVQ P B Ψ Q (params filter) Γ Φ (.fnRef (fromName filter) (arguments filter) [Eff.row 0])
      (.dependentFn (fromTel filter)) := by
  have selfrow := row_self
  simp only [Eff.row,Eff.atoms] at selfrow
  have names : NamesWF (fromDefinition filter).names (fromDefinition filter).params := by cases filter <;> walk_simp
  have ad : Admissible B (params filter) Γ.length
      (TypeCtx.constraints (fromDefinition filter).tparams) 1
      (Qsig (fromDefinition filter).params (fromDefinition filter).ret (fromDefinition filter).eff) Q
      (arguments filter) [Eff.row 0] (fromDefinition filter).eff := by
    cases filter <;> constructor
    all_goals first | (constructor <;> walk_simp) | walk_simp
    all_goals rintro (_|(_|j)) a p ha hp <;> walk_simp <;> subst_vars
    all_goals exact inp.sat _ _
  have typed := HasTypeVQ.fun_empty (Ψ := Ψ) (Φ := Φ) (inp.helpers filter) names (by rfl) ad (from_instance filter)
  have same : instantiatedTel (fromDefinition filter).tel (arguments filter) [Eff.row 0] = fromTel filter := by
    cases filter <;> walk_simp
  rw [same] at typed
  exact typed

local macro "declarations_solve" ident:ident : tactic => `(tactic|
 first
 | (exact ⟨_,_,_,Term.HasData.var rfl rfl,($ident).declarations.none_decl,rfl⟩)
 | (exact ⟨_,_,_,Term.HasData.var rfl rfl,($ident).declarations.some_decl,rfl⟩)
 | (exact ⟨_,⟨_,Term.HasData.var rfl rfl⟩,_,($ident).declarations.none_decl,rfl⟩)
 | (exact ⟨_,⟨_,Term.HasData.var rfl rfl⟩,_,($ident).declarations.some_decl,rfl⟩)
 | (refine ⟨_,_,_,Term.HasData.var rfl rfl,($ident).declarations.some_decl,rfl,rfl,rfl,?_,rfl⟩
    simp [Ty.WF]))

private theorem primitive_annotation {P B Γ} (inp : Common P B) (filter : Bool)
    (i : Nat) (inside : i < (if filter then 1 else 2)) (p : Primitive) :
    Ty.Annotation P (params filter) Γ (.dependentFn (p.tel (.tvar i))) := by
  have ar := TyCon.arity_data inp.declarations.arity
  cases filter <;> cases p <;> constructor
  all_goals simp only [Primitive.tel]
  all_goals walk_simp
  all_goals refine ⟨inp.declarations.arity,?_⟩
  all_goals first
    | declarations_solve inp
    | (refine ⟨?_,?_,?_⟩ <;> declarations_solve inp)

private theorem primitive_reference {P B Ψ Q Γ Φ} (inp : Common P B) (filter : Bool)
    (i : Nat) (inside : i < (if filter then 1 else 2)) (p : Primitive)
    (lookup : B.sig p.name = some p.signature) :
    HasTypeVQ P B Ψ Q (params filter) Γ Φ (.prim p.name [.tvar i] [] []) (.dependentFn (p.tel (.tvar i))) := by
  have ar := TyCon.arity_data inp.declarations.arity
  have range : B.RangeAdmissible p.name p.signature [] := by cases p <;> simp only [Primitive.name,Primitive.signature] <;> walk_simp
  have names : NamesWF p.signature.names p.signature.params := by cases p <;> simp only [Primitive.signature] <;> walk_simp
  have admissible : PrimitiveAdmissible (params filter) Γ.length p.signature Q [.tvar i] [] := by
    cases p <;> simp only [Primitive.signature] <;> constructor <;> walk_simp
  have normal : instantiatedTel (Tel.instR [] p.signature.tel) [.tvar i] [] = p.tel (.tvar i) := by
    clear lookup range names admissible ar
    cases p <;> simp only [Primitive.signature,Primitive.tel] <;> walk_simp
    all_goals funext a; cases a <;> simp [mapRangeAtoms]
  have inst : SignatureInstance P (params filter) Γ (Tel.instR [] p.signature.tel)
      (TypeCtx.kinds p.signature.tparams) [.tvar i] [] := by
    constructor
    · cases p <;> simp only [Primitive.signature] <;> walk_simp
    · intro t ht; cases List.mem_singleton.mp ht
      clear normal lookup range names admissible ar
      constructor <;> walk_simp
    · refine ⟨by cases p <;> rfl,?_⟩
      rintro (_|j) t k ht hk
      · cases Option.some.inj ht
        cases p <;> cases Option.some.inj hk <;> constructor <;> walk_simp
      · simp at ht
    · intro e he; cases he
    · intro e he; cases he
    · rw [normal]; exact primitive_annotation inp filter i inside p
    · simp [Ty.RangesScoped]
    · intro e he; cases he
  have typed := HasTypeVQ.V_Prim (Ψ := Ψ) (Φ := Φ) lookup range names admissible inst
  rw [normal] at typed
  exact typed

local macro "operator_simp" : tactic => `(tactic|
 (simp [StandardOperatorPrecision.Entry.signature,StandardOperatorArguments.signature,
   lessEntry,addEntry,StandardOperatorPrecision.Entry.unary,StandardOperatorPrecision.Entry.result,
   StandardOperatorPrecision.Entry.predicate,StandardOperatorPrecision.Entry.output,StandardOperatorPrecision.Entry.input,
   StandardOperatorPrecision.integerBase,StandardOperatorPrecision.Order.comparison,StandardOrderResponse.predicate,
   StandardScalar.integerComparePred,StandardOrderResponse.Kind.base,embedTy,Benitoite.Interval.IntKind.type,predicateIff,boolCond,
   PrimSig.tel,signatureTel,Tel.instR,Tel.substRAt,Tel.mapRanges,Tel.rawMapRanges,Ty.rawMapRanges,Eff.rawMapRanges,
   mapRangeAtoms,empty_range,Ty.WF,Tel.WF,Ty.WFList,Pred.WF,Eff.WF,Eff.empty,Eff.Canonical,Term.VarsIn,Pred.VarsIn,
   Tel.norm,Ty.norm,Ty.normTys,Eff.norm,Ty.refineNorm,Ty.packRefinements,Ty.refinementPredicates,Pred.conjuncts,
   Pred.ofConjuncts,Ty.core,TypeCtx.kinds,Ty.NotContCore]))

private theorem operator_annotation {P Γ} (filter less : Bool) :
    Ty.Annotation P (params filter) Γ (.dependentFn (operatorTel less)) := by
  cases less <;> constructor
  all_goals walk_simp

theorem append_ordinary {P B Ψ Q Γ Φ} (inp : Inputs P B) (filter : Bool)
    (i : Nat) (inside : i < (if filter then 1 else 2)) :
    HasTypeVQ P B Ψ Q (params filter) Γ Φ (.prim "List.append" [.tvar i] [] [])
      (.fn ["xs","x"] [.list (.tvar i),.tvar i] (.list (.tvar i)) Eff.empty) := by
  have typed := primitive_reference (Ψ := Ψ) (Q := Q) (Γ := Γ) (Φ := Φ) inp.toCommon filter i inside .append inp.append
  let tel : Tel := .param "xs" (.list (.tvar i)) (.param "x" (.tvar i) (.done (.list (.tvar i)) Eff.empty))
  have ann : Ty.Annotation P (params filter) Γ (.dependentFn tel) := by
    constructor <;> simp only [tel] <;> walk_simp
  have ordinary : HasTypeVQ P B Ψ Q (params filter) Γ Φ (.prim "List.append" [.tvar i] [] []) (.dependentFn tel) :=
    .V_Sub₀ typed (.dependentFn (.tail .refl (.param₀ .refl (.param₀ .refl (.done .forget (Eff.Covers.refl _ _ _))))))
      ann.wf ann.sorted ann.declared
  apply ordinary.convert
  · exact Ty.norm_toTel (ns := ["xs","x"]) (ps := [.list (.tvar i),.tvar i]) (r := .list (.tvar i)) (e := Eff.empty) (by simp [NamesWF])
  · constructor <;> walk_simp

private theorem operator_reference {P B Ψ Q Γ Φ} (inp : Inputs P B) (filter less : Bool) :
    HasTypeVQ P B Ψ Q (params filter) Γ Φ (.prim (if less then lessName else addName) [] [] [])
      (.dependentFn (operatorTel less)) := by
  have lookup : B.sig (if less then lessName else addName) = some (if less then lessEntry else addEntry).signature := by
    cases less; exact inp.add; exact inp.less
  have range : B.RangeAdmissible (if less then lessName else addName) (if less then lessEntry else addEntry).signature [] := by
    cases less <;> simp [Builtins.RangeAdmissible,StandardOperatorPrecision.Entry.signature,StandardOperatorArguments.signature]
  have names : NamesWF (if less then lessEntry else addEntry).signature.names (if less then lessEntry else addEntry).signature.params := by
    cases less <;> simp [NamesWF,StandardOperatorPrecision.Entry.signature,StandardOperatorArguments.signature,
      StandardOperatorPrecision.Entry.unary,lessEntry,addEntry]
  have normal : instantiatedTel (Tel.instR [] (if less then lessEntry else addEntry).signature.tel) [] [] = operatorTel less := by
    rw [StandardOperatorPrecision.instantiated]
    cases less <;> rfl
  have admissible : PrimitiveAdmissible (params filter) Γ.length (if less then lessEntry else addEntry).signature Q [] [] := by
    cases less <;> constructor <;> simp [StandardOperatorPrecision.Entry.signature,StandardOperatorArguments.signature,
      lessEntry,addEntry,StandardOperatorPrecision.Entry.unary,StandardOperatorPrecision.Entry.result,
      StandardOperatorPrecision.Entry.predicate,StandardOperatorPrecision.Entry.output,StandardOperatorPrecision.Entry.input,
      Ty.normTys,Eff.RowsIn,Tel.RowsIn,Ty.RowsIn,Ty.RowsInList,Qsig,RowTransport,PrimSig.tel,signatureTel,Eff.empty,
      Eff.fails,Eff.atoms,Eff.test,QTy,QTys,QEff,Qempty]
  have inst : SignatureInstance P (params filter) Γ (Tel.instR [] (if less then lessEntry else addEntry).signature.tel)
      (TypeCtx.kinds (if less then lessEntry else addEntry).signature.tparams) [] [] := by
    constructor
    · cases less <;> operator_simp
    · intro t ht; cases ht
    · exact ⟨by cases less <;> rfl,by intro j a k ha; cases ha⟩
    · intro e he; cases he
    · intro e he; cases he
    · rw [normal]; exact operator_annotation filter less
    · simp
    · intro e he; cases he
  have typed := HasTypeVQ.V_Prim (Ψ := Ψ) (Φ := Φ) lookup range names admissible inst
  rw [normal] at typed
  exact typed


private theorem implication {Ξ : List Pred} {p q : Pred}
    (h : Entails [] .empty S Ξ (.or (.not p) q)) (hp : Entails [] .empty S Ξ p) : Entails [] .empty S Ξ q := by
  apply Entails.or_elim h
  · apply Entails.false_elim
    exact .not_elim (hp.weaken (fun _ h => List.mem_cons_of_mem _ h)) (.hyp List.mem_cons_self)
  · exact .hyp List.mem_cons_self

private def optionAlts (someCase : Bool) : List Alt :=
  if someCase then [⟨.con "Option.Some" [.var],[0]⟩] else [⟨.con "Option.None" [],[]⟩]
private theorem option_alts {P B} (inp : Common P B) (tailCase : Bool) (p : Pred) (someCase : Bool) :
    AltsTy P (optionAlts someCase) (.refined (.data "Option" [if tailCase then .list (.tvar 0) else .tvar 0]) p)
      (if someCase then [if tailCase then .list (.tvar 0) else .tvar 0] else []) := by
  let a : Ty := if tailCase then .list (.tvar 0) else .tvar 0
  cases someCase <;> refine ⟨by decide,rfl,?_,?_⟩
  all_goals first | (solve | intro alt h; cases Option.some.inj h; rfl) | skip
  · intro alt h; cases List.mem_singleton.mp h
    exact ⟨[],.P_Refined (.P_Con inp.declarations.none_decl rfl (by simp) .nil),by simp,rfl⟩
  · intro alt h; cases List.mem_singleton.mp h
    refine ⟨[a],.P_Refined (.P_Con inp.declarations.some_decl rfl ?_ (by cases tailCase <;> exact .cons .P_Var .nil)),by simp,rfl⟩
    intro t ht; cases List.mem_singleton.mp ht; simp [Ty.WF]

private theorem option_exhaustive {P B} (inp : Common P B) (a : Ty) (p : Pred) :
    Exhaustive P (.refined (.data "Option" [a]) p) [.con "Option.None" [],.con "Option.Some" [.var]] := by
  intro v inhabitant
  have hc : Inhabits P (.data "Option" [a.norm]) v := by
    simpa [Ty.refined_norm_core,Ty.norm,Ty.normTys,Ty.core] using inhabitant.core
  rcases hc.data_inv _ _ rfl with ⟨c,ts,args,cd,rfl,lookup,owner,ntys,wf,fields⟩ | impossible
  · rcases inp.declarations.only c cd lookup owner with rfl | rfl
    · cases Option.some.inj (lookup.symm.trans inp.declarations.none_decl)
      cases fields
      exact ⟨.con "Option.None" [],by simp,by rfl⟩
    · cases Option.some.inj (lookup.symm.trans inp.declarations.some_decl)
      cases fields with | cons x rest =>
        cases rest
        exact ⟨.con "Option.Some" [.var],by simp,by rfl⟩
  · simp [atErrorType] at impossible


private theorem option_paths {P B C Γ a p} (inp : Common P B)
    (lookup : Γ[0]? = some (some (.refined (.data "Option" [a]) p))) (which : Bool) :
    FactsWF P C Γ (pathFacts (some (.var 0)) (matchedTests (optionAlts which) ++ excludedTests (optionAlts which))) := by
  have len : 0 < Γ.length := (List.getElem?_eq_some_iff.mp lookup).1
  have read : Γ.Readable 0 := ⟨_,lookup,by intro b t e h; cases h⟩
  have core : (.refined (.data "Option" [a]) p : Ty).norm.core = .data "Option" [a.norm] := by
    simp [Ty.refined_norm_core,Ty.norm,Ty.normTys,Ty.core]
  have hw (ctor : ConName) (cd : ConDecl) (hc : P.cons ctor = some cd) (hd : cd.data = "Option") :
      Pred.WellFormed P C Γ (.constructorIs (.var 0) ctor) :=
    ⟨len,⟨read,_,lookup,rfl⟩,read,"Option",[a.norm],cd,.var lookup core,hc,hd⟩
  have facts : pathFacts (some (.var 0)) (matchedTests (optionAlts which) ++ excludedTests (optionAlts which)) =
      [.constructorIs (.var 0) (if which then "Option.Some" else "Option.None"),
       .not (.constructorIs (.var 0) (if which then "Option.Some" else "Option.None"))] := by cases which <;> rfl
  intro q hq
  rw [facts] at hq
  have base : Pred.WellFormed P C Γ (.constructorIs (.var 0) (if which then "Option.Some" else "Option.None")) := by
    cases which
    · exact hw _ _ inp.declarations.none_decl rfl
    · exact hw _ _ inp.declarations.some_decl rfl
  rcases List.mem_cons.mp hq with rfl | hq
  · exact base
  · cases List.mem_singleton.mp hq
    exact ⟨base.wf,base.sorted,base.declared⟩

private def tailLinks : List FieldLink := [⟨0,0,[someField],some .listLength,[],none,.integer,none⟩]
private theorem tail_links : LinksValid (optionAlts true) 1 tailLinks := by
  intro l hl
  cases List.mem_singleton.mp hl
  exact ⟨_,rfl,⟨_,_,rfl⟩,by decide,rfl,BinderPath.con (j := 0) (i := 0) rfl rfl rfl .var,by decide⟩

/-! ## 線形の含意の証明書

証明書は一時の探索（BytesLengthEntryExamples の proofSearch と同じ形で、組み合わせる事実を五つまで
試す）で得た。各証明書は `decide` で核の検査を通し、`Entails.checkedAt` (.nil _ _) (.empty _ _) で実際の項へ写す。 -/

-- 出口: 0=L(acc), 1=i, 2=n, 3=L(xs)。¬(i<n) と i≤n から i=n を導く。
private def exit_premise (filter : Bool) : Pred :=
  .and (relation filter (.var 0) (.var 1)) (.and (.le (.var 1) (.var 2))
    (.and (.eq (.var 2) (.var 3)) (.not (.lt (.var 1) (.var 2)))))
private def exit_goal (filter : Bool) : Pred := relation filter (.var 0) (.var 3)
private def exit_certificate (filter : Bool) : Certificate :=
  if filter then
    (.refute (.consume (.consume (.consume (.consume (.consume (.consume (.consume (.consume (.consume (.consume (.consume (.derive (.combine [(0,1), (1,1), (2,1), (5,1)] ⟨[0,0,0,0,0,0,0,0,0,0],(-1)⟩) (.closeLinear 6))))))))))))))
  else
    (.refute (.consume (.consume (.consume (.consume (.consume (.consume (.consume (.consume (.consume (.consume (.consume (.consume (.cases (.consume (.derive (.combine [(1,1), (4,1), (5,1), (6,1)] ⟨[0,0,0,0,0,0,0,0,0,0],(-1)⟩) (.closeLinear 7))) (.consume (.derive (.combine [(0,1), (2,1), (3,1), (6,1)] ⟨[0,0,0,0,0,0,0,0,0,0],(-1)⟩) (.closeLinear 7)))))))))))))))))
private theorem exit_checked (filter : Bool) :
    CertificateKernel.check [] .empty [] (exit_premise filter) (exit_goal filter) (exit_certificate filter) = true := by
  cases filter <;> decide

-- 添字の上限: 0=i, 1=n, 2=j。i<n と j=i+1 から j≤n。
private def bound_premise : Pred := .and (.lt (.var 0) (.var 1)) (.eq (.var 2) (.add (.var 0) (.integer 1)))
private def bound_goal : Pred := .le (.var 2) (.var 1)
private def bound_certificate : Certificate :=
  (.refute (.consume (.consume (.consume (.consume (.consume (.consume (.consume (.derive (.combine [(0,1), (1,1), (3,1)] ⟨[0,0,0,0,0,0],(-1)⟩) (.closeLinear 4))))))))))
private theorem bound_checked : CertificateKernel.check [] .empty [] bound_premise bound_goal bound_certificate = true := by decide

-- 累積: 0=L(acc), 1=i, 2=j, 3=L(acc')。
private def append_premise (filter : Bool) : Pred :=
  .and (relation filter (.var 0) (.var 1)) (.and (.eq (.var 2) (.add (.var 1) (.integer 1)))
    (.eq (.var 3) (.add (.var 0) (.integer 1))))
private def append_goal (filter : Bool) : Pred := relation filter (.var 3) (.var 2)
private def append_certificate (filter : Bool) : Certificate :=
  if filter then
    (.refute (.consume (.consume (.consume (.consume (.consume (.consume (.consume (.consume (.consume (.consume (.consume (.derive (.combine [(0,1), (2,1), (3,1), (5,1)] ⟨[0,0,0,0,0,0,0,0],(-1)⟩) (.closeLinear 6))))))))))))))
  else
    (.refute (.consume (.consume (.consume (.consume (.consume (.consume (.consume (.consume (.consume (.consume (.consume (.consume (.cases (.consume (.derive (.combine [(1,1), (2,1), (5,1), (6,1)] ⟨[0,0,0,0,0,0,0,0],(-1)⟩) (.closeLinear 7))) (.consume (.derive (.combine [(0,1), (3,1), (4,1), (6,1)] ⟨[0,0,0,0,0,0,0,0],(-1)⟩) (.closeLinear 7)))))))))))))))))
private theorem append_checked (filter : Bool) :
    CertificateKernel.check [] .empty [] (append_premise filter) (append_goal filter) (append_certificate filter) = true := by
  cases filter <;> decide

-- filter の読み飛ばし: 0=L(acc), 1=i, 2=j。
private def skip_premise : Pred := .and (.le (.var 0) (.var 1)) (.eq (.var 2) (.add (.var 1) (.integer 1)))
private def skip_goal : Pred := .le (.var 0) (.var 2)
private def skip_certificate : Certificate :=
  (.refute (.consume (.consume (.consume (.consume (.consume (.consume (.consume (.derive (.combine [(0,1), (2,1), (3,1)] ⟨[0,0,0,0,0,0],(-2)⟩) (.closeLinear 4))))))))))
private theorem skip_checked : CertificateKernel.check [] .empty [] skip_premise skip_goal skip_certificate = true := by decide

-- 開始: 0=n, 1=xs。長さの非負の葉で 0≤n を導く。
private def start_leaf : PreparedLeaf :=
  ⟨.le (.integer 0) (.measure .listLength (.var 1)),.measureNonnegative,[.var 1],[]⟩
private def start_premise : Pred := .eq (.var 0) (.measure .listLength (.var 1))
private def start_goal : Pred := .le (.integer 0) (.var 0)
private def start_certificate : Certificate :=
  (.refute (.builtin start_leaf (.consume (.consume (.consume (.consume (.consume (.consume (.derive (.combine [(0,1), (2,1), (3,1)] ⟨[0,0,0,0],(-1)⟩) (.closeLinear 4))))))))))
private theorem start_checked : CertificateKernel.check [] .empty [] start_premise start_goal start_certificate = true := by decide

-- 空の累積の長さ0から filter の ≤ を導く。
private def empty_le_premise : Pred := .eq (.var 0) (.integer 0)
private def empty_le_goal : Pred := .le (.var 0) (.integer 0)
private def empty_le_certificate : Certificate :=
  (.refute (.consume (.consume (.consume (.consume (.consume (.derive (.combine [(0,1), (2,1)] ⟨[0,0],(-1)⟩) (.closeLinear 3))))))))
private theorem empty_le_checked : CertificateKernel.check [] .empty [] empty_le_premise empty_le_goal empty_le_certificate = true := by decide

-- 条件値の真と偽は同時に成り立たない。
private def apart : Pred := .not (.and (boolCond (.var 0) true) (boolCond (.var 0) false))
private theorem apart_checked :
    CertificateKernel.check [] .empty [] .truth apart (.leaf ⟨apart,.booleanApart,[.var 0],[]⟩) = true := by decide

/-- 比較の結果が真の枝では、比較の述語が成り立つ。 -/
private theorem less_true {Ξ : List Pred} (c i n : Term)
    (fact : Entails [] .empty S Ξ (predicateIff (boolCond c true) (.lt i n)))
    (path : Entails [] .empty S Ξ (boolCond c true)) : Entails [] .empty S Ξ (.lt i n) := by
  apply Entails.or_elim fact
  · exact .and_right (.hyp List.mem_cons_self)
  · apply Entails.false_elim
    exact .not_elim (path.weaken (fun _ h => List.mem_cons_of_mem _ h)) (.and_left (.hyp List.mem_cons_self))

/-- 比較の結果が偽の枝では、比較の述語の否定が成り立つ。 -/
private theorem less_false {Ξ : List Pred} (c i n : Term)
    (fact : Entails [] .empty S Ξ (predicateIff (boolCond c true) (.lt i n)))
    (path : Entails [] .empty S Ξ (boolCond c false)) : Entails [] .empty S Ξ (.not (.lt i n)) := by
  apply Entails.or_elim fact
  · apply Entails.false_elim
    have h : Entails [] .empty S (Pred.and (boolCond c true) (.lt i n) :: Ξ)
        (.not (.and (boolCond c true) (boolCond c false))) :=
      Entails.checkedAt (fun _ => some c) (.nil _ _) (.empty _ _) apart_checked .truth
    exact .not_elim (.and_intro (.and_left (.hyp List.mem_cons_self))
      (path.weaken (fun _ h => List.mem_cons_of_mem _ h))) h
  · exact .and_right (.hyp List.mem_cons_self)

/-- 添字が長さに届いた枝では、累積の長さと元の列の長さが結果の関係を満たす。 -/
private theorem exit_entails {Ξ : List Pred} (filter : Bool) (acc i n xs : Term)
    (inv : Entails [] .empty S Ξ (invariant filter acc i)) (bound : Entails [] .empty S Ξ (.le i n))
    (size : Entails [] .empty S Ξ (.eq n (length xs))) (outside : Entails [] .empty S Ξ (.not (.lt i n))) :
    Entails [] .empty S Ξ (relation filter (length acc) (length xs)) := by
  let ν : ObservationEnv := fun k =>
    if k=0 then some (length acc) else if k=1 then some i else if k=2 then some n else some (length xs)
  cases filter
  · exact Entails.checkedAt ν (.nil _ _) (.empty _ _) (exit_checked false) (.and_intro inv (.and_intro bound (.and_intro size outside)))
  · exact Entails.checkedAt ν (.nil _ _) (.empty _ _) (exit_checked true) (.and_intro inv (.and_intro bound (.and_intro size outside)))

/-- 添字を一つ進めても長さを超えない。 -/
private theorem bound_entails {Ξ : List Pred} (i n j : Term)
    (inside : Entails [] .empty S Ξ (.lt i n)) (succ : Entails [] .empty S Ξ (.eq j (.add i (.integer 1)))) :
    Entails [] .empty S Ξ (.le j n) := by
  let ν : ObservationEnv := fun k => if k=0 then some i else if k=1 then some n else some j
  exact Entails.checkedAt ν (.nil _ _) (.empty _ _) bound_checked (.and_intro inside succ)

/-- 一要素を足した累積は、進めた添字との関係を保つ。 -/
private theorem append_entails {Ξ : List Pred} (filter : Bool) (acc i j acc' : Term)
    (inv : Entails [] .empty S Ξ (invariant filter acc i)) (succ : Entails [] .empty S Ξ (.eq j (.add i (.integer 1))))
    (append : Entails [] .empty S Ξ (appendPredicate acc' acc)) :
    Entails [] .empty S Ξ (invariant filter acc' j) := by
  let ν : ObservationEnv := fun k =>
    if k=0 then some (length acc) else if k=1 then some i else if k=2 then some j else some (length acc')
  cases filter
  · exact Entails.checkedAt ν (.nil _ _) (.empty _ _) (append_checked false) (.and_intro inv (.and_intro succ append))
  · exact Entails.checkedAt ν (.nil _ _) (.empty _ _) (append_checked true) (.and_intro inv (.and_intro succ append))

/-- filter で要素を残さない枝も、進めた添字との関係を保つ。 -/
private theorem skip_entails {Ξ : List Pred} (acc i j : Term)
    (inv : Entails [] .empty S Ξ (invariant true acc i)) (succ : Entails [] .empty S Ξ (.eq j (.add i (.integer 1)))) :
    Entails [] .empty S Ξ (invariant true acc j) := by
  let ν : ObservationEnv := fun k => if k=0 then some (length acc) else if k=1 then some i else some j
  exact Entails.checkedAt ν (.nil _ _) (.empty _ _) skip_checked (.and_intro inv succ)

/-- 長さは負でないので、添字0は長さ以下である。 -/
private theorem start_entails {Ξ : List Pred} (n xs : Term) (size : Entails [] .empty S Ξ (.eq n (length xs))) :
    Entails [] .empty S Ξ (.le (.integer 0) n) := by
  let ν : ObservationEnv := fun k => if k=0 then some n else some xs
  exact Entails.checkedAt ν (.nil _ _) (.empty _ _) start_checked size

/-- 空の累積は添字0との関係を満たす。 -/
private theorem empty_entails {Ξ : List Pred} (filter : Bool) :
    Entails [] .empty S Ξ (invariant filter (.listValue []) (.integer 0)) := by
  have zero : Entails [] .empty S Ξ (.eq (length (.listValue [])) (.integer 0)) := by
    apply Entails.closed (p := .eq (length (.listValue [])) (.integer 0)) (by decide) ⟨⟨trivial,rfl,rfl⟩,trivial,rfl⟩
    rfl
  cases filter
  · exact zero
  · exact Entails.checkedAt (fun _ => some (length (.listValue []))) (.nil _ _) (.empty _ _) empty_le_checked zero

private theorem pure_effect {P B Ψ Q C Γ Φ R m a L}
    (typed : HasTypeCQ P B Ψ Q C Γ Φ R m a Eff.empty L) :
    HasTypeCQ P B Ψ Q C Γ Φ R m a (Eff.row 0) L := by
  refine HasTypeCQ.C_Eff (ε' := Eff.row 0) typed ⟨?_,?_⟩
  · intro a h; simp [Eff.mem,Eff.empty,Eff.test,Eff.atoms] at h
  · intro t h; simp [Eff.memFail,Eff.empty,Eff.fails] at h

theorem variable_refinement {Γ : Ctx} {Φ : List Pred} {i : Nat} {a : Ty} {p : Pred}
    (hi : Γ[i]? = some (some (.refined a p))) (ordinary : Ordinary a) :
    Entails [] .empty Γ.sortTable (Γ.facts ++ Φ) (p.open (.var i)) := by
  apply Entails.of_conjuncts
  intro q hq
  rw [Pred.open,Pred.conjuncts_bind] at hq
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
  apply Entails.hyp
  apply List.mem_append_left
  apply Ctx.mem_facts.mpr
  refine ⟨i,.refined a p,r,hi,?_,rfl⟩
  rw [Ty.assume_refined ordinary]
  exact List.mem_append_right _ hr

open Lean Elab Tactic in
elab "walk_assumption" i:num a:term : tactic => do
  let target ← instantiateMVars (← (← getMainGoal).getType)
  -- `Entails L A S Ξ p` の仮定の列 `Ξ`（四つ目の引数）
  let condition := target.getAppArgs[3]!
  let args := condition.getAppArgs
  let ctx := args[args.size - 2]!.getAppArgs[0]!
  let facts := args[args.size - 1]!
  let ctxSyntax ← PrettyPrinter.delab ctx
  let factsSyntax ← PrettyPrinter.delab facts
  evalTactic (← `(tactic|
    have h := variable_refinement (Γ := $ctxSyntax) (Φ := $factsSyntax) (i := $i) (a := $a)
      (by rfl) (by intro b t e h; cases h);
    walk_simp; all_goals exact h))

private theorem variable_carrier {P B Ψ Q C Γ Φ i a p}
    (hi : Γ[i]? = some (some (.refined a p))) (ordinary : Ordinary a)
    (ann : Ty.Annotation P C Γ a) : HasTypeVQ P B Ψ Q C Γ Φ (.var i) a :=
  .V_Sub₀ (.V_Var hi ordinary) .forget ann.wf ann.sorted ann.declared

local macro "walk_var" : tactic => `(tactic|
 (apply HasTypeVQ.V_Var (by rfl); intro b t e h; cases h))


local macro "walk_fields" inp:ident : tactic => `(tactic|
 (intro p hp
  cases List.mem_singleton.mp hp
  constructor <;> simp only [tailLinks,fieldFacts,FieldLink.predicate,FieldLink.sort,fieldRelation,routeTerm,receiverTerm,viewTerm]
  all_goals walk_simp
  all_goals first | (solve | omega) | declarations_solve $inp))

local macro "walk_listvar" : tactic => `(tactic|
 first
 | walk_var
 | (apply variable_carrier rfl (by intro b t e h; cases h); constructor <;> walk_simp))

/-- 篩の付いた引数の位置へ、変数の担体の型を篩付きで渡す。含意の義務を残す。 -/
local macro "walk_refine" : tactic => `(tactic|
 (walk_simp
  first
  | apply HasTypeVQ.V_Refine₀ (a := .list (.tvar 0)) (sort := .list) (by walk_listvar) rfl rfl
  | apply HasTypeVQ.V_Refine₀ (a := .list (.tvar 1)) (sort := .list) (by walk_listvar) rfl rfl
  | apply HasTypeVQ.V_Refine₀ (a := .base .integer) (sort := .integer) (by walk_listvar) rfl rfl
  all_goals first | (solve | walk_simp) | skip))

local macro "walk_annotation" inp:ident : tactic => `(tactic|
 (constructor <;> walk_simp
  all_goals first | omega | rfl | declarations_solve $inp | (refine ⟨?_,?_,?_⟩ <;> declarations_solve $inp)))

/-- 補助の五引数の再帰呼出し。n・i・acc の篩の含意を、この順に義務として残す。 -/
local macro "walk_recur" recFn:ident inp:ident : tactic => `(tactic|
 (apply HasTypeCQ.C_DependentApp ($recFn _ _)
  refine .param (by walk_annotation $inp) (by walk_listvar) ?_
  walk_simp
  refine .param (by walk_annotation $inp) (by walk_var) ?_
  walk_simp
  refine .param (by walk_annotation $inp) (by walk_refine) ?_
  walk_simp
  refine .param (by walk_annotation $inp) (by walk_refine) ?_
  walk_simp
  refine .param (by walk_annotation $inp) ?_ (by
    walk_simp
    apply HasTypeTelArgsQ.done
    walk_annotation $inp)
  walk_refine))

local macro "walk_hyp" : tactic => `(tactic|
 (apply Entails.hyp
  apply List.mem_append_right
  first
  | exact List.mem_of_getElem? (i := 0) rfl
  | exact List.mem_of_getElem? (i := 1) rfl
  | exact List.mem_of_getElem? (i := 2) rfl
  | exact List.mem_of_getElem? (i := 3) rfl))

/-- 組込みの依存する呼出しを、引数ごとに型付けて束縛する。 -/
local macro "walk_call1" fn:ident inp:ident : tactic => `(tactic|
 (apply pure_effect
  apply HasTypeCQ.C_DependentApp ($fn _ _)
  refine .param (by walk_annotation $inp) (by walk_listvar) ?_
  walk_simp
  apply HasTypeTelArgsQ.done
  walk_annotation $inp))

local macro "walk_call2" fn:ident inp:ident : tactic => `(tactic|
 (apply pure_effect
  apply HasTypeCQ.C_DependentApp ($fn _ _)
  refine .param (by walk_annotation $inp) (by walk_listvar) ?_
  walk_simp
  refine .param (by walk_annotation $inp) (by first | walk_listvar | exact .V_Const trivial) ?_
  walk_simp
  apply HasTypeTelArgsQ.done
  walk_annotation $inp))

private theorem from_annotation {P Γ} (filter : Bool) :
    Ty.Annotation P (params filter) Γ (.dependentFn (fromTel filter)) := by
  cases filter <;> constructor <;> walk_simp

private theorem from_body {P B} (inp : Inputs P B) (filter : Bool) :
    TelBodyTy P B StoreTy.empty (QTel (fromTel filter)) (params filter) [] [] (fromTel filter) (fromBody filter) := by
  have frontFn := fun Γ Φ => primitive_reference (Ψ := StoreTy.empty) (Q := QTel (fromTel filter))
    (Γ := Γ) (Φ := Φ) inp.toCommon filter 0 (by cases filter <;> decide) .front inp.front
  have appendFn := fun Γ Φ => primitive_reference (Ψ := StoreTy.empty) (Q := QTel (fromTel filter))
    (Γ := Γ) (Φ := Φ) inp.toCommon filter (if filter then 0 else 1) (by cases filter <;> decide) .append inp.append
  have lessFn := fun Γ Φ => operator_reference (Ψ := StoreTy.empty) (Q := QTel (fromTel filter))
    (Γ := Γ) (Φ := Φ) inp filter true
  have addFn := fun Γ Φ => operator_reference (Ψ := StoreTy.empty) (Q := QTel (fromTel filter))
    (Γ := Γ) (Φ := Φ) inp filter false
  have recFn := fun Γ Φ => from_reference (Ψ := StoreTy.empty) (Q := QTel (fromTel filter))
    (Γ := Γ) (Φ := Φ) inp filter
  cases filter
  all_goals
    apply TelBodyTy.param; apply TelBodyTy.param; apply TelBodyTy.param; apply TelBodyTy.param
    apply TelBodyTy.param; apply TelBodyTy.done
    dsimp only [fromBody]
    apply HasTypeCQ.C_Let (a := lessType (.var 1) (.var 2))
    · walk_call2 lessFn inp
    · apply HasTypeCQ.C_If
      · apply variable_carrier rfl (by intro b t e h; cases h); constructor <;> walk_simp
      · rfl
      · dsimp only [inRange]
        apply HasTypeCQ.C_Let (a := .tvar 0)
        · walk_call2 frontFn inp
        · apply HasTypeCQ.C_Let
          · apply HasTypeCQ.C_App
            · walk_var
            · exact .cons (by walk_var) .nil
          · dsimp only [afterCallback,appended,skipped,increment,recurse]
            first
            | (apply HasTypeCQ.C_If
               · walk_var
               · rfl
               · apply HasTypeCQ.C_Let (a := addType (.var 4))
                 · walk_call2 addFn inp
                 · apply HasTypeCQ.C_Let (a := appendType true (.var 4))
                   · walk_call2 appendFn inp
                   · apply HasTypeCQ.C_DependentApp (recFn _ _)
                     refine .param (by walk_annotation inp) (by walk_listvar) ?_
                     walk_simp
                     refine .param (by walk_annotation inp) (by walk_var) ?_
                     walk_simp
                     refine .param (by walk_annotation inp) ?_ ?_
                     · walk_refine
                       walk_assumption 7 (.base .integer)
                     walk_simp
                     refine .param (by walk_annotation inp) ?_ ?_
                     · walk_refine
                       apply bound_entails (.var 6) (.var 7) (.var 1)
                       · apply less_true (.var 4) (.var 6) (.var 7)
                         · walk_assumption 4 (.base .boolean)
                         · walk_hyp
                       · walk_assumption 1 (.base .integer)
                     walk_simp
                     refine .param (by walk_annotation inp) ?_ (by
                       walk_simp
                       apply HasTypeTelArgsQ.done
                       walk_annotation inp)
                     walk_refine
                     apply append_entails true (.var 5) (.var 6) (.var 1) (.var 0)
                     · walk_assumption 5 (.list (.tvar 0))
                     · walk_assumption 1 (.base .integer)
                     · walk_assumption 0 (.list (.tvar 0))
                   · walk_simp
                 · walk_simp
               · apply HasTypeCQ.C_Let (a := addType (.var 4))
                 · walk_call2 addFn inp
                 · apply HasTypeCQ.C_DependentApp (recFn _ _)
                   refine .param (by walk_annotation inp) (by walk_listvar) ?_
                   walk_simp
                   refine .param (by walk_annotation inp) (by walk_var) ?_
                   walk_simp
                   refine .param (by walk_annotation inp) ?_ ?_
                   · walk_refine
                     walk_assumption 6 (.base .integer)
                   walk_simp
                   refine .param (by walk_annotation inp) ?_ ?_
                   · walk_refine
                     apply bound_entails (.var 5) (.var 6) (.var 0)
                     · apply less_true (.var 3) (.var 5) (.var 6)
                       · walk_assumption 3 (.base .boolean)
                       · walk_hyp
                     · walk_assumption 0 (.base .integer)
                   walk_simp
                   refine .param (by walk_annotation inp) ?_ (by
                     walk_simp
                     apply HasTypeTelArgsQ.done
                     walk_annotation inp)
                   walk_refine
                   apply skip_entails (.var 4) (.var 5) (.var 0)
                   · walk_assumption 4 (.list (.tvar 0))
                   · walk_assumption 0 (.base .integer)
                 · walk_simp)
            | (apply HasTypeCQ.C_Let (a := addType (.var 4))
               · walk_call2 addFn inp
               · apply HasTypeCQ.C_Let (a := appendType false (.var 4))
                 · walk_call2 appendFn inp
                 · apply HasTypeCQ.C_DependentApp (recFn _ _)
                   refine .param (by walk_annotation inp) (by walk_listvar) ?_
                   walk_simp
                   refine .param (by walk_annotation inp) (by walk_var) ?_
                   walk_simp
                   refine .param (by walk_annotation inp) ?_ ?_
                   · walk_refine
                     walk_assumption 7 (.base .integer)
                   walk_simp
                   refine .param (by walk_annotation inp) ?_ ?_
                   · walk_refine
                     apply bound_entails (.var 6) (.var 7) (.var 1)
                     · apply less_true (.var 4) (.var 6) (.var 7)
                       · walk_assumption 4 (.base .boolean)
                       · walk_hyp
                     · walk_assumption 1 (.base .integer)
                   walk_simp
                   refine .param (by walk_annotation inp) ?_ (by
                     walk_simp
                     apply HasTypeTelArgsQ.done
                     walk_annotation inp)
                   walk_refine
                   apply append_entails false (.var 5) (.var 6) (.var 1) (.var 0)
                   · walk_assumption 5 (.list (.tvar 1))
                   · walk_assumption 1 (.base .integer)
                   · walk_assumption 0 (.list (.tvar 1))
                 · walk_simp
               · walk_simp)
          · walk_simp
        · walk_simp
      · apply pure_effect
        apply HasTypeCQ.C_Return
        walk_refine
        first
        | apply exit_entails false (.var 1) (.var 2) (.var 3) (.var 5)
        | apply exit_entails true (.var 1) (.var 2) (.var 3) (.var 5)
        · first | walk_assumption 1 (.list (.tvar 1)) | walk_assumption 1 (.list (.tvar 0))
        · walk_assumption 2 (.base .integer)
        · walk_assumption 3 (.base .integer)
        · apply less_false (.var 0) (.var 2) (.var 3)
          · walk_assumption 0 (.base .boolean)
          · walk_hyp
    · walk_simp


/-- 同じ五引数の依存列を、通常のDef.WellTypedで検査する。 -/
theorem from_typed {P B} (inp : Inputs P B) (filter : Bool) :
    (fromRow filter).BodyTyped P B := by
  refine ⟨fromDefinition filter,rfl,?_,?_,?_,?_⟩
  · cases filter <;> walk_simp
  · cases filter <;> walk_simp
  · exact (from_annotation (P := P) (Γ := []) filter).range_empty
  · simpa only [Def.tel,fromDefinition,StandardContracts.signatureTel_rebuild,telBodyTyR_nil] using from_body inp filter

/-- 公開の二引数を保ち、長さを一度求めて、添字0と空の累積でhelperの不変条件を開始する。 -/
theorem public_typed {P B} (inp : Inputs P B) (filter : Bool) :
    (publicRow filter).BodyTyped P B := by
  have lengthFn := fun Γ Φ => primitive_reference (Ψ := StoreTy.empty) (Q := QTel (publicTel filter))
    (Γ := Γ) (Φ := Φ) inp.toCommon filter 0 (by cases filter <;> decide) .length inp.length
  have recFn := fun Γ Φ => from_reference (Ψ := StoreTy.empty) (Q := QTel (publicTel filter))
    (Γ := Γ) (Φ := Φ) inp filter
  cases filter
  all_goals
    refine ⟨publicDefinition _,rfl,?_,?_,?_,?_⟩
    · walk_simp
    · walk_simp
    · walk_annotation inp
    · rw [show (publicDefinition _).tel = publicTel _ from StandardContracts.signatureTel_rebuild _]
      apply TelBodyTy.param; apply TelBodyTy.param; apply TelBodyTy.done
      dsimp only [publicDefinition,publicBody]
      apply HasTypeCQ.C_Let (a := lengthType (.var 1))
      · walk_call1 lengthFn inp
      · apply HasTypeCQ.C_DependentApp (recFn _ _)
        refine .param (by walk_annotation inp) (by walk_listvar) ?_
        walk_simp
        refine .param (by walk_annotation inp) (by walk_var) ?_
        walk_simp
        refine .param (by walk_annotation inp) ?_ ?_
        · walk_refine
          walk_assumption 0 (.base .integer)
        walk_simp
        refine .param (by walk_annotation inp) ?_ ?_
        · apply HasTypeVQ.V_Refine₀ (a := .base .integer) (sort := .integer)
            (HasTypeVQ.V_Const (c := .integer ⟨0,by decide⟩) trivial) rfl rfl
          all_goals first | (solve | walk_simp) | skip
          apply start_entails (.var 0) (.var 2)
          walk_assumption 0 (.base .integer)
        walk_simp
        refine .param (by walk_annotation inp) ?_ (by
          walk_simp
          apply HasTypeTelArgsQ.done
          walk_annotation inp)
        first
        | apply HasTypeVQ.V_Refine₀ (a := .list (.tvar 1)) (sort := .list)
            (by exact .V_List .nil (by walk_simp) (by walk_simp) (by walk_simp)) rfl rfl
        | apply HasTypeVQ.V_Refine₀ (a := .list (.tvar 0)) (sort := .list)
            (by exact .V_List .nil (by walk_simp) (by walk_simp) (by walk_simp)) rfl rfl
        all_goals first | (solve | walk_simp) | skip
        first | exact empty_entails false | exact empty_entails true
      · walk_simp

local macro "walk_result" : tactic => `(tactic|
 (walk_simp
  first
  | apply HasTypeVQ.V_Refine₀ (a := .list (.tvar 0)) (sort := .list) (by walk_listvar) rfl rfl
  | apply HasTypeVQ.V_Refine₀ (a := .list (.tvar 1)) (sort := .list) (by walk_listvar) rfl rfl
  all_goals first | (solve | walk_simp) | skip))

private theorem public_instance {P Γ} (filter : Bool) :
    SignatureInstance P (params filter) Γ (publicDefinition filter).tel
      (TypeCtx.kinds (publicDefinition filter).tparams) (arguments filter) [Eff.row 0] := by
  have selfrow := row_self
  simp only [Eff.row,Eff.atoms] at selfrow
  cases filter <;> constructor
  all_goals
    solve
    | walk_simp
    | (constructor <;> walk_simp)
    | (walk_simp; constructor <;> constructor <;> walk_simp)
    | (intro e he; cases List.mem_singleton.mp he; constructor <;> walk_simp)
    | (intro e he; cases List.mem_singleton.mp he; walk_simp)
    | (simp [arguments,Ty.RangesScoped,Eff.RangesScoped,Eff.row,rangesScopedTypes])
    | (constructor; walk_simp; rintro (_|(_|j)) a k ha hk <;> walk_simp <;> (subst_vars; walk_simp))

private theorem public_reference {P B Ψ Q Γ Φ} (inp : Common P B) (filter : Bool)
    (lookup : P.defs (if filter then "%List.filter.refined" else "%List.map.refined") = some (publicDefinition filter)) :
    HasTypeVQ P B Ψ Q (params filter) Γ Φ (.fnRef ((if filter then "%List.filter.refined" else "%List.map.refined")) (arguments filter) [Eff.row 0])
      (.dependentFn (publicTel filter)) := by
  have selfrow := row_self
  simp only [Eff.row,Eff.atoms] at selfrow
  have names : NamesWF (publicDefinition filter).names (publicDefinition filter).params := by cases filter <;> walk_simp
  have ad : Admissible B (params filter) Γ.length
      (TypeCtx.constraints (publicDefinition filter).tparams) 1
      (Qsig (publicDefinition filter).params (publicDefinition filter).ret (publicDefinition filter).eff) Q
      (arguments filter) [Eff.row 0] (publicDefinition filter).eff := by
    cases filter <;> constructor
    all_goals first | (constructor <;> walk_simp) | walk_simp
    all_goals rintro (_|(_|j)) a p ha hp <;> walk_simp <;> subst_vars
    all_goals exact inp.sat _ _
  have typed := HasTypeVQ.fun_empty (Ψ := Ψ) (Φ := Φ) lookup names (by rfl) ad (public_instance filter)
  have same : instantiatedTel (publicDefinition filter).tel (arguments filter) [Eff.row 0] = publicTel filter := by
    cases filter <;> walk_simp
  rw [same] at typed
  exact typed


private def nonemptyTel : Tel := InternalContracts.nonemptyMap (.tvar 0) (.tvar 1) (Eff.row 0)
private def nonemptyBody : Comp := .letIn
  (.app (.fnRef "%List.map.refined" [.tvar 0,.tvar 1] [Eff.row 0]) [.var 1,.var 0]) (.ret (.var 0))
private def nonemptyRow : StandardContracts.Row :=
  ⟨"Internal.NonEmptyList.map",params false,1,nonemptyTel,some nonemptyBody,.core,[.nonempty,.listMap]⟩
private def nonemptyDefinition : Def :=
  ⟨params false,1,nonemptyTel.names,nonemptyTel.inputs,nonemptyTel.result,nonemptyTel.effect,nonemptyBody, []⟩

private theorem positive_eq {Ξ : List Pred} (xs ys : Term)
    (eq : Entails [] .empty S Ξ (.eq (length ys) (length xs)))
    (pos : Entails [] .empty S Ξ (.lt (.integer 0) (length xs))) :
    Entails [] .empty S Ξ (.lt (.integer 0) (length ys)) := by
  have checked : CertificateKernel.check [] .empty []
      (.and (.eq (.var 0) (.var 1)) (.lt (.integer 0) (.var 1)))
      (.lt (.integer 0) (.var 0))
      (.substitute (.lt (.integer 0) (.var 0)) (.var 1) (.var 0)
        (.symm (.hyp 0)) (.use 1) .integer) = true := by decide
  exact Entails.checkedAt (fun i => if i=0 then some (length ys) else some (length xs)) (.nil _ _) (.empty _ _) checked (.and_intro eq pos)

/-- 内部の非空map契約を、合成表の精密なList.mapの長さの等式から検査する。 -/
private theorem nonempty_typed {P B} (inp : Common P B)
    (lookup : P.defs "%List.map.refined" = some (publicDefinition false)) :
    nonemptyRow.BodyTyped P B := by
  have mapFn := fun Γ Φ => public_reference (Ψ := StoreTy.empty) (Q := QTel nonemptyTel)
    (Γ := Γ) (Φ := Φ) inp false lookup
  refine ⟨nonemptyDefinition,rfl,?_,?_,?_,?_⟩
  · simp only [nonemptyDefinition,nonemptyTel]; walk_simp
  · simp only [nonemptyDefinition,nonemptyTel]; walk_simp
  · simp only [nonemptyDefinition,nonemptyTel]; walk_annotation inp
  · rw [show nonemptyDefinition.tel = nonemptyTel from StandardContracts.signatureTel_rebuild _]
    apply TelBodyTy.param; apply TelBodyTy.param; apply TelBodyTy.done
    dsimp only [nonemptyDefinition,nonemptyBody]
    apply HasTypeCQ.C_Let (a := .refined (.list (.tvar 1)) (.eq (length (.var 0)) (length (.var 2))))
    · apply HasTypeCQ.C_DependentApp (mapFn _ _)
      refine .param (by walk_annotation inp) (by walk_listvar) ?_
      walk_simp
      refine .param (by walk_annotation inp) (by walk_var) ?_
      walk_simp
      apply HasTypeTelArgsQ.done
      walk_annotation inp
    · apply pure_effect
      apply HasTypeCQ.C_Return
      walk_result
      apply Entails.and_intro
      · apply positive_eq (.var 2) (.var 0)
        · walk_assumption 0 (.list (.tvar 1))
        · walk_assumption 2 (.list (.tvar 0))
      · walk_assumption 0 (.list (.tvar 1))
    · try simp only [nonemptyTel]
      walk_simp


/-- 公開の引数名valueを保ち、内部契約のxsと区別する。 -/
private def nonemptyPublicTel : Tel := .param "value" (InternalContracts.nonempty (.tvar 0))
  (.param "f" (callback false) (.done (.refined (.list (.tvar 1))
    (.and (.lt (.integer 0) (length (.var 0))) (.eq (length (.var 0)) (length (.var 2))))) (Eff.row 0)))
private def nonemptyPublicRow : StandardContracts.Row :=
  ⟨"NonEmptyList.map",params false,1,nonemptyPublicTel,some nonemptyBody,.core,[.nonempty,.listMap]⟩
private def nonemptyPublicDefinition : Def :=
  ⟨params false,1,nonemptyPublicTel.names,nonemptyPublicTel.inputs,nonemptyPublicTel.result,nonemptyPublicTel.effect,nonemptyBody, []⟩

/-- 公開名valueの非空mapの本体は、合成表の精密なList.mapを参照して型付く。 -/
theorem nonempty_public_typed {P B} (inp : Common P B)
    (lookup : P.defs "%List.map.refined"=some (publicDefinition false)) : nonemptyPublicRow.BodyTyped P B := by
  obtain ⟨d,hd,typed⟩ := nonempty_typed inp lookup
  have eq : d=nonemptyDefinition := Option.some.inj (hd.symm.trans rfl)
  subst d
  have body := typed.2.2.2
  rw [show nonemptyDefinition.tel=nonemptyTel from StandardContracts.signatureTel_rebuild _] at body
  refine ⟨nonemptyPublicDefinition,rfl,?_,?_,?_,?_⟩
  · simp only [nonemptyPublicDefinition,nonemptyPublicTel]; walk_simp
  · simp only [nonemptyPublicDefinition,nonemptyPublicTel]; walk_simp
  · simp only [nonemptyPublicDefinition,nonemptyPublicTel]; walk_annotation inp
  · rw [show nonemptyPublicDefinition.tel=nonemptyPublicTel from StandardContracts.signatureTel_rebuild _]
    cases body with
    | param tail => exact .param tail

/-! ## 公開の NonEmptyList.tail -/

private def tail_none_premise : Pred := .and (.lt (.integer 0) (.var 0)) (.eq (.var 0) (.integer 0))
private def tail_none_goal : Pred := .eq (.var 1) (.add (.var 0) (.integer (-1)))
private def tail_none_certificate : Certificate :=
  (.refute (.consume (.consume (.consume (.consume (.consume
    (.derive (.combine [(0,1),(1,1)] ⟨List.replicate 4 0,-1⟩) (.closeLinear 2))))))))
private theorem tail_none_checked :
    CertificateKernel.check [] .empty [] tail_none_premise tail_none_goal tail_none_certificate = true := by decide

private def tail_some_premise : Pred :=
  .and (.eq (.var 0) (.var 1)) (.eq (.var 1) (.add (.var 2) (.integer (-1))))
private def tail_some_goal : Pred := .eq (.var 0) (.add (.var 2) (.integer (-1)))
private def tail_some_certificate : Certificate :=
  .substitute (.eq (.var 0) (.add (.var 3) (.integer (-1)))) (.var 1) (.var 0) (.symm (.hyp 0)) (.use 1) .integer
private theorem tail_some_checked :
    CertificateKernel.check [] .empty [] tail_some_premise tail_some_goal tail_some_certificate = true := by decide

/-- `None` の腕の含意。`List.tail` の契約は `None` のとき入力が空であることを記し、入力の非空の篩と
矛盾するので、どの結論も導ける（腕は届かない）。 -/
private theorem tail_none_entails {Ξ : List Pred} (result xs empty : Term)
    (ct : Entails [] .empty S Ξ (headPredicate result xs))
    (path : Entails [] .empty S Ξ (.constructorIs result "Option.None"))
    (pos : Entails [] .empty S Ξ (.lt (.integer 0) (length xs))) :
    Entails [] .empty S Ξ (.eq (length empty) (.add (length xs) (.integer (-1)))) := by
  have zero := implication ct path
  exact Entails.checkedAt (fun i => if i=0 then some (length xs) else some (length empty)) (.nil _ _) (.empty _ _)
    tail_none_checked (.and_intro pos zero)

/-- `Some` の腕の含意。束縛した残りの列の長さは `Some` の欄の長さに等しく、`List.tail` の契約から
入力の長さより1小さい。 -/
private theorem tail_some_entails {Ξ : List Pred} (result xs ys : Term)
    (ct : Entails [] .empty S Ξ (tailPredicate result xs))
    (path : Entails [] .empty S Ξ (.constructorIs result "Option.Some"))
    (field : Entails [] .empty S Ξ (.eq (length ys) (length (.field someField result)))) :
    Entails [] .empty S Ξ (.eq (length ys) (.add (length xs) (.integer (-1)))) := by
  have shorter := implication (.and_right ct) path
  exact Entails.checkedAt
    (fun i => if i=0 then some (length ys) else if i=1 then some (length (.field someField result))
      else some (length xs)) (.nil _ _) (.empty _ _)
    tail_some_checked (.and_intro field shorter)

set_option maxHeartbeats 800000 in
private theorem public_tail_body {P B} (inp : TailInputs P B) :
    TelBodyTy P B StoreTy.empty (QTel StandardSafe.publicTailTel) StandardSafe.C [] []
      StandardSafe.publicTailTel StandardSafe.publicTailBody := by
  have dar := inp.declarations.arity
  have tailFn := fun Γ Φ => primitive_reference (Ψ := StoreTy.empty) (Q := QTel StandardSafe.publicTailTel)
    (Γ := Γ) (Φ := Φ) inp.toCommon true 0 (by decide) .tail inp.tail
  simp only [StandardSafe.publicTailTel, StandardSafe.publicTailBody, StandardSafe.a, StandardSafe.C] at tailFn ⊢
  apply TelBodyTy.param
  apply TelBodyTy.done
  apply HasTypeCQ.C_Let (a := tailType (.var 0))
  · apply HasTypeCQ.C_DependentApp (tailFn _ _)
    refine .param ⟨by walk_simp,by walk_simp,by walk_simp⟩ (by walk_listvar) ?_
    walk_simp
    apply HasTypeTelArgsQ.done
    constructor <;> walk_simp
    all_goals first | declarations_solve inp | (refine ⟨?_,?_,?_⟩ <;> declarations_solve inp)
  · apply HasTypeCQ.C_Match (obs := some (.var 0))
    · walk_var
    · intro t ht; cases Option.some.inj ht
      refine ⟨rfl,.data,?_⟩
      simp only [tailType]
      walk_simp
    · apply HasTypeArmsQ.plainEmpty (option_alts inp.toCommon true _ false)
      · simp only [tailType]
        exact option_paths inp.toCommon rfl false
      · apply HasTypeCQ.C_Return
        walk_simp
        apply HasTypeVQ.V_Refine₀ (a := .list (.tvar 0)) (sort := .list)
          (by exact .V_List .nil (by walk_simp) (by walk_simp) (by walk_simp)) rfl rfl
        all_goals first | (solve | walk_simp) | skip
        apply tail_none_entails
        · apply Entails.and_left; walk_assumption 0 (.data "Option" [.list (.tvar 0)])
        · exact .hyp (List.mem_append_right _ List.mem_cons_self)
        · walk_assumption 1 (.list (.tvar 0))
      · apply HasTypeArmsQ.plain (links := tailLinks) (option_alts inp.toCommon true _ true) tail_links
        · simp only [tailType]
          walk_fields inp
        · simp only [tailType]
          exact option_paths inp.toCommon rfl true
        · apply HasTypeCQ.C_Return
          walk_result
          apply tail_some_entails
          · walk_assumption 1 (.data "Option" [.list (.tvar 0)])
          · walk_hyp
          · walk_hyp
        · apply HasTypeArmsQ.nil
          constructor <;> walk_simp
    · walk_simp
      all_goals first | declarations_solve inp | (refine ⟨?_,?_,?_⟩ <;> declarations_solve inp)
    · simpa only [unguardedPats,List.map_cons,List.map_nil,List.append_nil,List.cons_append,List.nil_append,
        tailType,Ty.shiftV,shiftVTys] using option_exhaustive inp.toCommon (.list (.tvar 0)) _
  · walk_simp

/-- 公開の `NonEmptyList.tail` の本体は、合成表の精密な `List.tail` の `Some` の欄の長さから、
`safeTail` と同じ型（長さが入力より1小さい列）で型付く。 -/
theorem public_tail_typed {P B} (inp : TailInputs P B) : StandardSafe.publicTailRow.BodyTyped P B := by
  refine ⟨_,rfl,?_,?_,?_,?_⟩
  · simp only [StandardSafe.publicTailRow,StandardSafe.publicTailTel,StandardSafe.a,StandardSafe.C]; walk_simp
  · simp only [StandardSafe.publicTailRow,StandardSafe.publicTailTel,StandardSafe.a,StandardSafe.C]; walk_simp
  · simp only [StandardSafe.publicTailRow,StandardSafe.publicTailTel,StandardSafe.a,StandardSafe.C]
    walk_annotation inp
  · simpa only [StandardSafe.publicTailRow,Def.tel,StandardContracts.signatureTel_rebuild,telBodyTyR_nil]
      using public_tail_body inp


end
end Benitoite.Release.Refinement.StandardModelPreciseList

/-! ## 合成表の上の八つの本体 -/
namespace Benitoite.Release.Refinement.StandardModel
noncomputable section

private theorem precise_from (filter : Bool) :
    (if filter then Body.b102 else Body.b101).definition = StandardModelPreciseList.fromDefinition filter := by
  cases filter <;> rfl
private theorem precise_public (filter : Bool) :
    (if filter then Body.b104 else Body.b103).definition = StandardModelPreciseList.publicDefinition filter := by
  cases filter <;> rfl

section
variable {externals : List (ExternalKey × ExternalDecl)} {P : Program} {B : Builtins}

/-- 行の環境の表の List.get は、通常の helper が読む署名である。 -/
theorem get_signature_of [RowEnv P B] : B.sig "List.get" = some StandardBodies.listGetSig := by
  have h : B.sig Primitive.p259.name = some (Primitive.p259.signatureWith B.sat) := RowLookup.sig _
  rw [RowEnv.sat_eq (P := P)] at h
  refine h.trans ?_
  change some (StandardListRemainingResponse.API.signature _ .get) = some StandardBodies.listGetSig
  simp [StandardListRemainingResponse.API.signature,StandardListRemainingResponse.API.constraint,
    StandardListRemainingResponse.API.names,StandardListRemainingResponse.API.inputs,
    StandardListRemainingResponse.API.result,StandardBodies.listGetSig]
  rfl

private theorem precise_inputs [env : BodyEnv externals P B] : StandardModelPreciseList.Inputs P B :=
  { declarations := env.options
    sat := RowEnv.sat_empty (P := P)
    length := RowLookup.sig_eq rfl rfl
    front := RowLookup.sig_eq rfl rfl
    less := RowLookup.sig_eq rfl rfl
    add := RowLookup.sig_eq rfl rfl
    append := RowLookup.sig_eq rfl rfl
    helpers := fun filter => env.extends_.defs _ _ (by cases filter <;> rfl) }

/-- 非空 map と公開の参照が使う宣言と制約充足。 -/
private theorem precise_common [env : BodyEnv externals P B] : StandardModelPreciseList.Common P B :=
  ⟨env.options, RowEnv.sat_empty (P := P)⟩

/-- 公開の NonEmptyList.tail が使う宣言・tail の署名・制約充足。 -/
private theorem precise_tail [env : BodyEnv externals P B] : StandardModelPreciseList.TailInputs P B :=
  { declarations := env.options
    sat := RowEnv.sat_empty (P := P)
    tail := RowLookup.sig_eq rfl rfl }

/-- 通常側・精密側のListのmapとfilterと補助の八本は、本体の型付けの環境で型付く。通常側の四本は精密側の本体を指す。 -/
theorem list_bodies_typed_of [env : BodyEnv externals P B] (filter : Bool) :
    (if filter then Body.b130 else Body.b129).definition.WellTyped P B ∧
    (if filter then Body.b002 else Body.b001).definition.WellTyped P B ∧
    (if filter then Body.b102 else Body.b101).definition.WellTyped P B ∧
    (if filter then Body.b104 else Body.b103).definition.WellTyped P B := by
  have inputs := precise_inputs (externals := externals) (P := P) (B := B)
  have pf : (if filter then Body.b102 else Body.b101).definition.WellTyped P B := by
    rw [precise_from]
    obtain ⟨d, hd, ht⟩ := StandardModelPreciseList.from_typed inputs filter
    cases Option.some.inj (hd.symm.trans rfl)
    exact ht
  have pp : (if filter then Body.b104 else Body.b103).definition.WellTyped P B := by
    rw [precise_public]
    obtain ⟨d, hd, ht⟩ := StandardModelPreciseList.public_typed inputs filter
    cases Option.some.inj (hd.symm.trans rfl)
    exact ht
  -- 通常側の鍵は処理系の署名にそろえた精密側の本体を指す（`Body.same_target`）。
  refine ⟨?_, ?_, pf, pp⟩
  · cases filter <;> rw [Body.same_target] <;> exact pf
  · cases filter <;> rw [Body.same_target] <;> exact pp

/-- 非空の列の精密なmapは、表の精密なList.mapを参照して型付く。 -/
theorem nonempty_map_typed_of [env : BodyEnv externals P B] : Body.b105.definition.WellTyped P B := by
  obtain ⟨d, hd, ht⟩ := StandardModelPreciseList.nonempty_public_typed (precise_common (externals := externals))
    (env.extends_.defs _ _ rfl)
  cases Option.some.inj (hd.symm.trans rfl)
  exact ht

/-- 公開の非空の列の残りは、表の精密な List.tail を参照して型付く。 -/
theorem nonempty_tail_typed_of [env : BodyEnv externals P B] : Body.b032.definition.WellTyped P B := by
  obtain ⟨d, hd, ht⟩ := StandardModelPreciseList.public_tail_typed (precise_tail (externals := externals) (P := P) (B := B))
  cases Option.some.inj (hd.symm.trans rfl)
  exact ht

end

/-- 通常側・精密側のListのmapとfilterと補助の八本は、任意の外部宣言の合成表で型付く。 -/
theorem list_bodies_typed (externals : List (ExternalKey × ExternalDecl)) (filter : Bool) :
    (if filter then Body.b130 else Body.b129).definition.WellTyped (program externals) (builtins (program externals)) ∧
    (if filter then Body.b002 else Body.b001).definition.WellTyped (program externals) (builtins (program externals)) ∧
    (if filter then Body.b102 else Body.b101).definition.WellTyped (program externals) (builtins (program externals)) ∧
    (if filter then Body.b104 else Body.b103).definition.WellTyped (program externals) (builtins (program externals)) :=
  list_bodies_typed_of (externals := externals) filter

/-- 非空の列の精密なmapは、合成表の精密なList.mapを参照して型付く。 -/
theorem nonempty_map_typed (externals : List (ExternalKey × ExternalDecl)) :
    Body.b105.definition.WellTyped (program externals) (builtins (program externals)) :=
  nonempty_map_typed_of (externals := externals)

end
end Benitoite.Release.Refinement.StandardModel
