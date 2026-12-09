import Benitoite.Release.Refinement.MethodRangeExamples
import Benitoite.Release.Refinement.OperationRangeExamples
import Benitoite.Release.Refinement.Surface.CheckEntrypointsSound
import Benitoite.Release.Refinement.Surface.Theorems

/-! # 実際の表層の導出とchecker、範囲を保つ脱糖、拒否の責任の区別 -/
namespace Benitoite.Release.Refinement.Surface.MethodOperationRangeExamples
noncomputable section
open CheckDeclarations
open CheckMethodRangeExamples

private theorem method_input_sound : input.Sound := by
  refine ⟨⟨?_, ?_⟩, ⟨⟨?_⟩, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro c cd h; cases h
  · intro c cd h; cases h
  · intro i d h; cases h
  · intro f d h; cases h
  · intro f d h; cases h
  · intro f d h; cases h
  · intro c cd m ms hc hm
    change (if c = "Paths" then some classDecl else none) = some cd at hc
    split at hc
    · cases hc
      change (if m = "id" then some method else none) = some ms at hm
      split at hm
      · cases hm
        exact ⟨by trivial, by trivial, Check.empty_effect_support _, by exact ⟨trivial, trivial, Check.empty_effect_support _⟩⟩
      · cases hm
    · cases hc
  · intro f d h; cases h
  · intro C a p h; cases h
  · intro b signature C ts h; cases h
  · intro f r h; cases h
  · intro o t b ts h; cases h


def methodContext : Ctx := callerCtx ++ [some (pathTy (.fixed .top))]
def methodForms : List (Expr × Ty) :=
  [(closedName, .fn ["path"] [pathTy (.fixed .top)] (pathTy (.fixed .top)) Eff.empty),
   (.call closedName [some "path"] [0] (.cons (.local 1) .nil), pathTy (.fixed .top)),
   (.partialCall closedName ["path"] (.hole none 0 (pathTy (.fixed .top)) .nil)
     (pathTy (.fixed .top)) Eff.empty, .fn ["path"] [pathTy (.fixed .top)] (pathTy (.fixed .top)) Eff.empty),
   (.pipe (.local 1) closedName, pathTy (.fixed .top))]

private theorem method_context_support : CheckFormation.CtxSupport input.formation.atoms methodContext := by
  intro i t hi
  cases i with
  | zero => cases hi; trivial
  | succ i => cases i with
    | zero => cases hi; trivial
    | succ i => simp [methodContext, callerCtx] at hi

private theorem method_checked_typed {e a}
    (hs : Check.ExprSupport input e) (ha : a.Support (· ∈ input.formation.atoms))
    (hc : Check.checkExpr input [] methodContext [] none .other [] e = .ok (a, Eff.empty)) :
    HasTypeQ input.D input.B input.opPrim Qempty [] [] methodContext [] none .other e a Eff.empty :=
  (Check.checkExpr_sound (R := none) (path := []) method_input_sound method_context_support trivial hs ha (Check.empty_effect_support _) hc).1

/-- 同じ表層入力の値化・直接呼出し・部分適用・パイプに、実成功と有限な導出をそろえる。 -/
theorem method_forms_typed : ∀ e a, (e,a) ∈ methodForms →
    Check.checkExpr input [] methodContext [] none .other [] e = .ok (a, Eff.empty) ∧
    HasTypeQ input.D input.B input.opPrim Qempty [] [] methodContext [] none .other e a Eff.empty := by
  intro e a h
  simp only [methodForms, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals
    apply And.intro
    · cbv <;> congr 5 <;> funext x <;> simp [substAtoms_false, instAtoms_nil, substAtoms_nil, Eff.atoms]
    · apply method_checked_typed
      · simp [Check.ExprSupport, CheckSource.ExprSupport, closedName, name, CheckSource.HolesSupport,
          CheckSource.ExprsSupport, CheckArguments.HeadInputsSupport, CheckArguments.DictSupport,
          CheckArguments.DictsSupport, pathTy, Ty.Support, Ty.SupportList, Eff.Support, Eff.empty]
      · simp [pathTy, Ty.Support, Ty.SupportList, Eff.Support, Eff.empty]
      · cbv <;> congr 5 <;> funext x <;> simp [substAtoms_false, instAtoms_nil, substAtoms_nil, Eff.atoms]

/-- 同じ宣言でも範囲列の個数を変えた頭は受理しない。 -/
theorem wrong_range_count_rejected :
    ¬ RangeArguments [.path] [] [.path] ∧
    CheckArguments.head input.formation input.D input.B input.satDec input.admitsDec input.admitsRDec [] [] callerCtx []
      (name [] (.fixed .top)) (.method "Paths" (.base .unit) .local) = none := by
  constructor
  · intro h; cases h.1
  · exact CheckMethodRangeExamples.wrong_ranges_rejected.1

/-- pathの代わりにhostの変数を渡すと、証拠とcheckerの両方で拒否する。 -/
theorem wrong_range_kind_rejected :
    ¬ RangeArguments [.host] [.rvar 0] [.path] ∧
    CheckOpenArguments.head {input.formation with rangeKinds := [.host]} input.D input.builtinSource
      input.satDec input.admitsDec input.admitsRDec [] [] callerCtx []
      (name [.rvar 0] (.rvar 0)) (.method "Paths" (.base .unit) .local) = none := by
  constructor
  · intro h; have hx := h.2 0 (.rvar 0) .path rfl rfl; cases hx
  · exact CheckMethodRangeExamples.wrong_ranges_rejected.2

def badImplementation : ImplDecl := {implementation with target := pathTy (.rvar 0)}

/-- 核が表現する実装の頭の形成条件も、自由な範囲変数を断る。 -/
theorem implementation_head_not_scoped : ¬ badImplementation.Scoped declarations := by
  intro h
  have hr := h.2.1.2.2
  change 0 < 0 at hr
  omega

/-- 独立した表層入力の深さ0の形成判定も、同じ実装の頭を拒否する。 -/
theorem implementation_head_rejected :
    OpenRangeFormationCheck.ty [] 0 badImplementation.target = false := by rfl

/-- 宣言のRで型付かない実装本体を拒否する。実装側のパラメータ名の照合は核にはない。 -/
theorem implementation_body_mismatch_rejected :
    (checkImpl input "paths" [] {implementation with methods := (fun m =>
      if m = "id" then some (.last .unit) else none)}).toBool = false := by
  cbv

/-- 値化・部分適用・パイプで、選んだ一つの非空範囲列を核のメソッドへ保つ。 -/
theorem method_forms_desugar :
    desugarExpr input.opPrim .other closedName =
      .ret (.lam ["path"] [pathTy (.fixed .top)] (.meth (.var 1) "id" [] [] [.var 0] [.fixed .top])) ∧
    desugarExpr input.opPrim .other
      (.partialCall closedName ["path"] (.hole none 0 (pathTy (.fixed .top)) .nil) (pathTy (.fixed .top)) Eff.empty) =
      .ret (.lam ["path"] [pathTy (.fixed .top)] (.meth (.var 1) "id" [] [] [.var 0] [.fixed .top])) ∧
    desugarExpr input.opPrim .other (.pipe (.local 1) closedName) =
      .letIn (.ret (.var 1)) (.meth (.var 1) "id" [] [] [.var 0] [.fixed .top]) := by
  exact ⟨rfl, rfl, rfl⟩


namespace OperationForms
open CheckOperationRangeExamples
abbrev input := CheckOperationRangeExamples.input
abbrev declarations := CheckOperationRangeExamples.declarations
abbrev operation := CheckOperationRangeExamples.operation
abbrev builtins := CheckOperationRangeExamples.builtins

private theorem operation_input_sound : input.Sound := by
  refine ⟨⟨?_, ?_⟩, ⟨⟨?_⟩, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro c cd h; cases h
  · intro c cd h; cases h
  · intro i d h; cases h
  · intro f d h; cases h
  · intro b sg h; cases h
  · intro o od h
    change (if o = "fetch" then some operation else none) = some od at h
    split at h
    · cases h
      have he : Eff.Support (· ∈ input.formation.atoms) (.mk (fun a => match a with | .name n (.fixed .top) => decide (n = "Source") | _ => false) []) := by
        constructor
        · intro a ha
          cases a with
          | rho i => cases ha
          | name n ix => cases ix with
            | rvar i => cases ha
            | fixed r =>
              cases r <;> try cases ha
              case absolute range => cases range <;> simp_all [input, CheckOperationRangeExamples.input]
        · trivial
      refine ⟨?_, ?_, he, ?_⟩
      · change True ∧ True; exact ⟨trivial, trivial⟩
      · trivial
      · change True ∧ True ∧ _
        exact ⟨trivial, trivial, he⟩
    · cases h
  · intro c cd m ms hc hm; cases hc
  · intro f d h; cases h
  · intro C a p h; cases h
  · intro b sg C ts h; cases h
  · intro b rs h; cases h
  · intro o t b ts h; cases h


def path : Ty := CheckOperationRangeExamples.pathTy (.fixed .top)
def sourceEff : Eff := .mk (fun a => decide (a = .name "Source" (.fixed .top))) []
def opName : Expr := .opName "fetch" [] [.fixed .top]
def opContext : Ctx := [some path]
def operationForms : List (Expr × Ty × Eff) :=
  [(opName, .dependentFn (.param "path" path (.done path sourceEff)), Eff.empty),
   (.partialCall opName ["path"] (.hole none 0 path .nil) path sourceEff,
     .fn ["path"] [path] path sourceEff, Eff.empty),
   (.pipe (.local 0) opName, path, sourceEff)]

private theorem source_support : sourceEff.Support (· ∈ input.formation.atoms) := by
  simp [sourceEff, Eff.Support, input, CheckOperationRangeExamples.input, Ty.SupportList]

private theorem operation_checked_typed {e a ε}
    (hs : Check.ExprSupport input e) (ha : a.Support (· ∈ input.formation.atoms))
    (he : ε.Support (· ∈ input.formation.atoms))
    (hc : Check.checkExpr input [] opContext [] none .other [] e = .ok (a, ε)) :
    HasTypeQ input.D input.B input.opPrim Qempty [] [] opContext [] none .other e a ε :=
  (Check.checkExpr_sound (R := none) (path := []) operation_input_sound
    (by intro i t hi; cases i with
        | zero => cases hi; trivial
        | succ i => simp [opContext] at hi) trivial hs ha he hc).1

/-- 操作の値化・部分適用・パイプも、同じ入力の実成功から有限な表層導出を得る。 -/
theorem operation_forms_typed : ∀ e a ε, (e,a,ε) ∈ operationForms →
    Check.checkExpr input [] opContext [] none .other [] e = .ok (a, ε) ∧
    HasTypeQ input.D input.B input.opPrim Qempty [] [] opContext [] none .other e a ε := by
  intro e a ε h
  simp only [operationForms, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  all_goals
    apply And.intro
    · cbv <;> congr 10 <;> funext x <;> (cases x <;> simp [substAtoms_false, instAtoms_nil, substAtoms_nil, Eff.atoms, instAtoms] <;> (intro h1 h2; simp_all))
    · apply operation_checked_typed
      · simp [Check.ExprSupport, CheckSource.ExprSupport, opName, CheckSource.HolesSupport,
          CheckSource.ExprsSupport, CheckArguments.HeadInputsSupport, path, CheckOperationRangeExamples.pathTy,
          Ty.Support, Tel.Support, Ty.SupportList, source_support, Check.empty_effect_support]
      · simp [path, CheckOperationRangeExamples.pathTy, Ty.Support, Tel.Support, Ty.SupportList,
          source_support, Check.empty_effect_support]
      · first | exact source_support | exact Check.empty_effect_support _
      · cbv <;> congr 10 <;> funext x <;> (cases x <;> simp [substAtoms_false, instAtoms_nil, substAtoms_nil, Eff.atoms, instAtoms] <;> (intro h1 h2; simp_all))

/-- 操作の値化・部分適用・パイプも、同じ非空範囲列を核の操作値へ保つ。 -/
theorem operation_forms_desugar :
    desugarExpr input.opPrim .other opName = .ret (.op "fetch" [] [.fixed .top]) ∧
    desugarExpr input.opPrim .other (.partialCall opName ["path"] (.hole none 0 path .nil) path sourceEff) =
      .ret (.lam ["path"] [path] (.app (.op "fetch" [] [.fixed .top]) [.var 0])) ∧
    desugarExpr input.opPrim .other (.pipe (.local 0) opName) =
      .letIn (.ret (.var 0)) (.app (.op "fetch" [] [.fixed .top]) [.var 0]) := by
  exact ⟨rfl, rfl, rfl⟩


/-- 種類が同じpathでも、Topの値をSecretsのresumeへ渡すことはできない。 -/
theorem resume_range_checked :
    (Check.checkExpr input []
      [some (.cont (CheckOperationRangeExamples.pathTy (.fixed .secrets)) (.base .unit) Eff.empty),
        some (CheckOperationRangeExamples.pathTy (.fixed .secrets))] [] none .other []
      (.resume 0 (.local 1))).toBool = true ∧
    (Check.checkExpr input []
      [some (.cont (CheckOperationRangeExamples.pathTy (.fixed .secrets)) (.base .unit) Eff.empty),
        some (CheckOperationRangeExamples.pathTy (.fixed .top))] [] none .other []
      (.resume 0 (.local 1))).toBool = false := by
  constructor <;> cbv


end OperationForms

namespace Nested
open CheckOperationRangeExamples
abbrev input := CheckOperationRangeExamples.input

def operation : OpDecl := {CheckOperationRangeExamples.operation with
  params := [.list (CheckOperationRangeExamples.pathTy (.rvar 0))]
  ret := .list (CheckOperationRangeExamples.pathTy (.rvar 0))}
def nestedInput : Check.Input := {input with D := {input.D with
  ops := fun o => if o = "fetch" then some operation else none}}
def caller : Def := {CheckOperationRangeExamples.caller [.host] (.rvar 0) with
  params := [hostTy (.rvar 0), .list (CheckOperationRangeExamples.pathTy (.fixed .top))]}

/-- 二重の節の引数とresumeの結果に、入れ子のList内の同じRを保つ実成功。 -/
theorem nested_lists_checked : checkDef nestedInput [] caller = .ok () := by cbv

def wrongOuter : Clauses := .cons (.user "fetch") 1 0
  (.discard (.local 3) (.last (.handleE
    (.discard (callFetch (.rvar 0) 1) (.last (.resume 0 (.local 3)))) innerClause))) .nil 0 1

/-- 外のhostを内側のList[path]のresumeへ返すと拒否する。他の入力は成功例と同じである。 -/
theorem wrong_resume_rejected :
    (checkDef nestedInput [] {caller with body := .last (.handleE
      (.discard (callFetch (.fixed .top) 0) (.last (.local 1))) wrongOuter)}).toBool = false := by cbv

end Nested

/-- 外の範囲を含む対象型でも、すでに渡された局所辞書を使う有限な導出は存在する。 -/
theorem outer_dictionary_typed :
    OpenSurface.DictEv.HasType declarations builtins [.path] []
      [some (.dict "Paths" (pathTy (.rvar 0)))] (.local 0) (.dict "Paths" (pathTy (.rvar 0))) :=
  .local rfl

/-- 同じ辞書を引数として明示した開いた関数をcheckerも受理する。自動の実装探索とは分ける。 -/
theorem outer_dictionary_checked :
    checkDef input [] {CheckMethodRangeExamples.caller with
      params := [.dict "Paths" (pathTy (.rvar 1))]} = .ok () := by cbv


end
end Benitoite.Release.Refinement.Surface.MethodOperationRangeExamples
