import Benitoite.Release.Refinement.StandardHeadTailResponse
import Benitoite.Release.Refinement.StandardActualListBodies
import Benitoite.Release.Refinement.StandardListLengthResponse
import Benitoite.Release.Refinement.StandardOperatorPrecisionResponse

/-! # 添字と累積の長さを検査するmap・filter

補助の mapFrom・filterFrom は、元の列の長さ `n` と添字 `i` を受け取り、`i < n` の間だけ
内部の組込み `List.getFront` で `i` 番目の要素を読む。累積の長さは map で `i` と等しく、
filter で `i` 以下である（設計書 01-12「Properties to verify」）。 -/
namespace Benitoite.Release.Refinement.StandardHeadTail
noncomputable section
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

private def params (filter : Bool) : TypeCtx := List.replicate (if filter then 1 else 2) TypeCtx.valueParam
private def output (filter : Bool) : Ty := if filter then .tvar 0 else .tvar 1
private def arguments (filter : Bool) : List Ty := if filter then [.tvar 0] else [.tvar 0,.tvar 1]
private def callback (filter : Bool) : Ty :=
  .fn ["value"] [.tvar 0] (if filter then .base .boolean else .tvar 1) (Eff.row 0)
private def relation (filter : Bool) (a b : Term) : Pred := if filter then .le a b else .eq a b

def fromName (filter : Bool) : String := if filter then "List.filterFrom" else "List.mapFrom"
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

/-- 精密な比較と加算の別名。処理系は同じ本体を `%Integer.less`・`%Integer.add` で呼び、
検査器は二項演算子を精密な別名へ写す（StandardOperatorPrecision）。 -/
def lessName : PrimName := "%Integer.less.refined"
def addName : PrimName := "%Integer.add.refined"
def lessEntry : StandardOperatorPrecision.Entry := .order .integer64 .lt
def addEntry : StandardOperatorPrecision.Entry := .add .integer64
theorem lessEntry_name : lessEntry.name = lessName := rfl
theorem addEntry_name : addEntry.name = addName := rfl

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

/-- 本体が読む型引数を一つ持つ三つの組込み。 -/
private inductive Primitive where | length | front | append
private def Primitive.name : Primitive → String
  | .length => "List.length" | .front => "List.getFront" | .append => "List.append"
private def Primitive.signature : Primitive → PrimSig
  | .length => StandardListLengthResponse.signature | .front => StandardSafe.frontSig
  | .append => appendSignature
private def Primitive.tel (p : Primitive) (a : Ty) : Tel :=
  match p with
  | .length => .param "xs" (.list a)
      (.done (.refined (.base .integer) (StandardListLengthResponse.predicate (.var 0) (.var 1))) Eff.empty)
  | .front => .param "xs" (.list a) (.param "index" (.base .integer) (.done a Eff.empty))
  | .append => .param "xs" (.list a) (.param "x" a (.done (.refined (.list a) (appendPredicate (.var 0) (.var 2))) Eff.empty))

/-- 比較と加算の具体化した依存列（StandardOperatorPrecision.instantiated の二項の形）。 -/
private def operatorTel (less : Bool) : Tel :=
  .param "left" (.base .integer) (.param "right" (.base .integer)
    (.done (if less then .refined (.base .boolean) (predicateIff (boolCond (.var 0) true) (.lt (.var 2) (.var 1)))
      else .refined (.base .integer) (.eq (.var 0) (.add (.var 2) (.var 1)))) Eff.empty))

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
 try simp_all [InternalContracts.length,InternalContracts.nonemptyMap,InternalContracts.nonempty,nonemptyType,nonemptyPredicate,lessType,addType,lengthType,appendType,operatorTel,empty_range,Tel.argumentsEnv,valEnv,Val.toTerm?,Primitive.name,Primitive.signature,Primitive.tel,params,output,arguments,callback,relation,invariant,fromName,fromTel,publicTel,fromRow,
   publicRow,fromDefinition,publicDefinition,appendSignature,StandardListLengthResponse.signature,StandardListLengthResponse.predicate,StandardSafe.frontSig,
   appendPredicate,length,lessName,addName,predicateIff,boolCond,one,zero,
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
    (lookup : P.defs (if filter then "List.filter" else "List.map") = some (publicDefinition filter)) :
    HasTypeVQ P B Ψ Q (params filter) Γ Φ (.fnRef ((if filter then "List.filter" else "List.map")) (arguments filter) [Eff.row 0])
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


def nonemptyTel : Tel := InternalContracts.nonemptyMap (.tvar 0) (.tvar 1) (Eff.row 0)
def nonemptyBody : Comp := .letIn
  (.app (.fnRef "List.map" [.tvar 0,.tvar 1] [Eff.row 0]) [.var 1,.var 0]) (.ret (.var 0))
def nonemptyRow : StandardContracts.Row :=
  ⟨"Internal.NonEmptyList.map",params false,1,nonemptyTel,some nonemptyBody,.core,[.nonempty,.listMap]⟩
def nonemptyDefinition : Def :=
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

/-- 固定19行の非空map契約を、同じList.mapの長さの等式から検査する。 -/
theorem nonempty_typed {P B} (inp : Common P B)
    (lookup : P.defs "List.map" = some (publicDefinition false)) :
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
def nonemptyPublicTel : Tel := .param "value" (InternalContracts.nonempty (.tvar 0))
  (.param "f" (callback false) (.done (.refined (.list (.tvar 1))
    (.and (.lt (.integer 0) (length (.var 0))) (.eq (length (.var 0)) (length (.var 2))))) (Eff.row 0)))
def nonemptyPublicRow : StandardContracts.Row :=
  ⟨"NonEmptyList.map",params false,1,nonemptyPublicTel,some nonemptyBody,.core,[.nonempty,.listMap]⟩
def nonemptyPublicDefinition : Def :=
  ⟨params false,1,nonemptyPublicTel.names,nonemptyPublicTel.inputs,nonemptyPublicTel.result,nonemptyPublicTel.effect,nonemptyBody, []⟩

/-- 固定19行の内部契約を保ち、公開名valueの同じ本体も検査する。 -/
theorem nonempty_public_typed {P B} (inp : Common P B)
    (lookup : P.defs "List.map"=some (publicDefinition false)) : nonemptyPublicRow.BodyTyped P B := by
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


/-- 同じ有限Pは四つの本体と非空mapを持つ。 -/
def program : Program := { StandardActualListBodies.program with
  defs := fun name =>
    if name = "List.mapFrom" then some (fromDefinition false)
    else if name = "List.filterFrom" then some (fromDefinition true)
    else if name = "List.map" then some (publicDefinition false)
    else if name = "List.filter" then some (publicDefinition true)
    else if name = "NonEmptyList.map" then some nonemptyPublicDefinition else none }

/-- 合成表の head・tail・append の行が読む精密な署名と実δ（StandardModelSignatures の source0）。 -/
def builtins : Builtins := { StandardActualListBodies.builtins with
  sig := fun name => if name = "List.head" then some headSignature
    else if name = "List.tail" then some tailSignature
    else if name = "List.append" then some appendSignature else none
  delta := fun name ts es rs ws => if name = "List.head"
    then StandardListRemainingResponse.delta .head name ts es rs ws
    else if name = "List.tail" then StandardListRemainingResponse.delta .tail name ts es rs ws
    else StandardCollections.insertDelta name ts es rs ws }

/-- 添字の本体が読む五つの組込みの精密な署名と実δ。 -/
def bodyBuiltins : Builtins := { StandardActualListBodies.builtins with
  sig := fun name => if name = "List.length" then some StandardListLengthResponse.signature
    else if name = "List.getFront" then some StandardSafe.frontSig
    else if name = lessName then some lessEntry.signature
    else if name = addName then some addEntry.signature
    else if name = "List.append" then some appendSignature else none
  delta := fun name ts es rs ws => if name = "List.length"
    then StandardCollections.lengthDelta name ts es rs ws
    else if name = "List.getFront" then StandardSafe.frontDelta name ts es rs ws
    else if name = lessName then lessEntry.delta name ts es rs ws
    else if name = addName then addEntry.delta name ts es rs ws
    else StandardCollections.insertDelta name ts es rs ws }

private theorem concrete_inputs : Inputs program bodyBuiltins := by
  have only : ∀ c cd, program.cons c = some cd → c = "Option.None" ∨ c = "Option.Some" := by
    intro c cd h
    change (if c = "Option.None" then some ⟨"Option",1,[]⟩
      else if c = "Option.Some" then some ⟨"Option",1,[.tvar 0]⟩ else none) = some cd at h
    split at h
    · exact Or.inl ‹_›
    · split at h
      · exact Or.inr ‹_›
      · cases h
  have declarations : StandardActualListBodies.ListOptionDeclarations program := by
    refine ⟨rfl,rfl,?_,fun c cd h _ => only c cd h⟩
    refine ⟨⟨"Option.None",_,rfl,rfl⟩,?_⟩
    intro c cd h _
    rcases only c cd h with rfl | rfl
    all_goals cases Option.some.inj h; rfl
  exact {
    declarations := declarations
    sat := fun _ _ => rfl
    length := rfl
    front := rfl
    less := rfl
    add := rfl
    append := rfl
    helpers := fun filter => by cases filter <;> rfl }

/-- 新しい依存列・本体は、同じ実際の宣言表のDef.WellTypedまで閉じる。 -/
theorem concrete_typed (filter : Bool) :
    (fromRow filter).BodyTyped program bodyBuiltins ∧ (publicRow filter).BodyTyped program bodyBuiltins :=
  ⟨from_typed concrete_inputs filter,public_typed concrete_inputs filter⟩

private theorem definition_of_row {r : StandardContracts.Row} {d : Def}
    (typed : r.BodyTyped program bodyBuiltins) (same : r.definition = some d) :
    d.WellTyped program bodyBuiltins := by
  obtain ⟨d',hd,ht⟩ := typed
  cases Option.some.inj (same.symm.trans hd)
  exact ht

theorem definition_typed {name d} (lookup : program.defs name = some d) : d.WellTyped program bodyBuiltins := by
  simp only [program] at lookup
  split at lookup
  · cases Option.some.inj lookup; exact definition_of_row (concrete_typed false).1 rfl
  · split at lookup
    · cases Option.some.inj lookup; exact definition_of_row (concrete_typed true).1 rfl
    · split at lookup
      · cases Option.some.inj lookup; exact definition_of_row (concrete_typed false).2 rfl
      · split at lookup
        · cases Option.some.inj lookup; exact definition_of_row (concrete_typed true).2 rfl
        · split at lookup
          · cases Option.some.inj lookup
            exact definition_of_row (nonempty_public_typed concrete_inputs.toCommon rfl) rfl
          · cases lookup

/-- 同じ有限表の五つの精密署名と実δを、全入力で照合する。 -/
theorem concrete_response {Ψ name sg ts es rs ws r e}
    (lookup : bodyBuiltins.sig name = some sg)
    (args : BuiltinArgs program bodyBuiltins Ψ name sg ts es rs ws r e) :
    ∃ out, bodyBuiltins.delta name ts es rs ws = some out ∧ Outcome.Typed program bodyBuiltins Ψ out r ∧
      AdequateResult ws out ∧ (∀ n,out ≠ .exit n) := by
  simp only [bodyBuiltins] at lookup
  split at lookup
  · rename_i eq; subst name; cases Option.some.inj lookup
    exact StandardListLengthResponse.response args
  · split at lookup
    · rename_i eq; subst name; cases Option.some.inj lookup
      exact StandardSafe.front_response_of (Or.inr rfl) args
    · split at lookup
      · rename_i eq; subst name; cases Option.some.inj lookup
        exact StandardOperatorPrecision.response lessEntry args
      · split at lookup
        · rename_i eq; subst name; cases Option.some.inj lookup
          exact StandardOperatorPrecision.response addEntry args
        · split at lookup
          · rename_i eq; subst name; cases Option.some.inj lookup
            exact append_response args
          · cases lookup

theorem concrete_nonempty_typed : nonemptyRow.BodyTyped program bodyBuiltins :=
  nonempty_typed concrete_inputs.toCommon rfl

theorem concrete_nonempty_public_typed : nonemptyPublicRow.BodyTyped program bodyBuiltins :=
  nonempty_public_typed concrete_inputs.toCommon rfl

end
end Benitoite.Release.Refinement.StandardHeadTail
