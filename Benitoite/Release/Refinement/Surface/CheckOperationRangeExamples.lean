import Benitoite.Release.Refinement.Surface.CheckProgramSound
import Benitoite.Release.Refinement.Surface.CheckMaterialsSound
import Benitoite.Release.Refinement.Surface.OperationRangeExamples

/-! 操作と二重の範囲束縛節を、推論・Guide・再検査・全プログラムの入口で確認する。 -/
namespace Benitoite.Release.Refinement.Surface.CheckOperationRangeExamples
noncomputable section
open CheckDeclarations

def pathTy (ix : RangeIx) : Ty := .scoped "Scope.PathIn" .path ix
def hostTy (ix : RangeIx) : Ty := .scoped "Scope.HostIn" .host ix

def operation : OpDecl where
  eff := "Source"
  tparams := []
  names := ["path"]
  params := [pathTy (.rvar 0)]
  ret := pathTy (.rvar 0)
  rkinds := [.path]

def declarations : Declarations where
  funs := fun _ => none
  cons := fun _ => none
  classes := fun _ => none
  ops := fun o => if o = "fetch" then some operation else none
  effects := fun e => if e = "Source" then some ["fetch"] else none

abbrev builtins := OperationRangeExamples.builtins

def input : Check.Input where
  D := declarations
  builtinSource := .custom builtins
  opPrim := fun _ _ => none
  formation := ⟨[.name "Source" (.fixed .top)], fun _ => [], [], .runtime⟩
  proofSteps := 10
  ops := ["fetch"]
  effects := ["Source"]

def callFetch (ix : RangeIx) (arg : Nat) : Expr :=
  .call (.opName "fetch" [] [ix]) [some "path"] [0] (.cons (.local arg) .nil)

def innerClause : Clauses := .cons (.user "fetch") 1 0
  (.discard (.local 5) (.last (.resume 0 (.local 1)))) .nil 0 1

def outerClause : Clauses := .cons (.user "fetch") 1 0
  (.discard (.local 3) (.last (.handleE
    (.discard (callFetch (.rvar 0) 1) (.last (.resume 0 (.local 1)))) innerClause))) .nil 0 1

def nestedBody : Block := .last (.handleE
  (.discard (callFetch (.fixed .top) 0) (.last (.local 1))) outerClause)

def caller (ks : List Scope.Domain.Kind) (ix : RangeIx) : Def where
  tparams := []
  neffs := 0
  names := ["host", "path"]
  params := [hostTy ix, pathTy (.fixed .top)]
  ret := hostTy ix
  eff := Eff.empty
  rangeParams := ks
  body := nestedBody

/-- 外のhostと、二つの節が別々に束縛するpathを、実際のcheckerが受理する。 -/
theorem nested_open_checked : checkDef input [] (caller [.host] (.rvar 0)) = .ok () := by
  cbv

/-- 関数自身が範囲を束縛しない入口でも、二重の非空の節を受理する。 -/
theorem nested_closed_checked : checkDef input [] (caller [] (.fixed .top)) = .ok () := by
  cbv

private theorem input_sound : input.Sound := by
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
              case absolute range => cases range <;> simp_all [input]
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

private theorem caller_support (ks ix) : DefSupport input (caller ks ix) := by
  constructor
  · change True ∧ True ∧ True ∧ Eff.empty.Support (· ∈ input.formation.atoms)
    exact ⟨trivial, trivial, trivial, Check.empty_effect_support _⟩
  · trivial

/-- 受理した同じ入れ子の本体に、仮定を構成して一般の定義の健全性を適用する。 -/
theorem nested_typed :
    (caller [.host] (.rvar 0)).WellTyped input.D input.B input.opPrim ∧
    (caller [] (.fixed .top)).WellTyped input.D input.B input.opPrim := by
  exact ⟨checkDef_sound input_sound (caller_support _ _) (by intro c cd h; cases h) nested_open_checked,
    checkDef_sound input_sound (caller_support _ _) (by intro c cd h; cases h) nested_closed_checked⟩

/-- 閉じた節入口も、推論で生成した案内を再検査して二重の非空節を受理する。 -/
theorem closed_clause_entry_checked :
    (match CheckOpenInfer.inferClausesFuel 50 input {logic := input.logicCertificates} [] [] []
        [some (pathTy (.fixed .top)), some (hostTy (.fixed .top))] [] none
        (.mk (fun a => decide (a = .name "Source" (.fixed .top))) []) [] outerClause (hostTy (.fixed .top)) Eff.empty with
      | .error _ => false
      | .ok result => Check.checkClausesAt input [] [] []
          [some (pathTy (.fixed .top)), some (hostTy (.fixed .top))] [] none
          (.mk (fun a => decide (a = .name "Source" (.fixed .top))) []) [] outerClause (hostTy (.fixed .top)) Eff.empty
          (CheckFinite.guide input.formation.atoms (result.build Eff.empty))) = true := by
  cbv

def rangedEffect : Eff := .mk (fun a => decide (a = .name "File.Read" (.rvar 0))) []
def effectInput : Check.Input := {input with formation := {input.formation with atoms :=
  [.name "Source" (.fixed .top), .name "File.Read" (.rvar 0), .name "File.Read" (.rvar 1), .name "File.Read" (.rvar 2),
    .name "File.Read" (.fixed .top)]}}

/-- 節の効果にある外のRは二重の束縛の下で1、2へ移り、有限支持を保つ。 -/
theorem shifted_effect_checked :
    checkDef effectInput [] {caller [.host] (.rvar 0) with eff := rangedEffect} = .ok () := by
  cbv

/-- 必要な移し先の原子を一覧から外すと、同じ節入力の有限支持検査が拒否する。 -/
theorem missing_shifted_atom_rejected :
    CheckClauseRanges.check {input with formation := {input.formation with
      rangeKinds := [.host]
      atoms := [.name "Source" (.fixed .top), .name "File.Read" (.rvar 0)]}}
      [] [] none [] operation (.base .unit) rangedEffect = false := by
  cbv

/-- 操作名の値化・直接呼出し・部分適用・パイプは同じ一つの範囲列を保持する。 -/
theorem operation_forms_checked :
    (Check.checkExpr input [] [] [] none .other [] (.opName "fetch" [] [.fixed .top])).toBool = true ∧
    (Check.checkExpr input [] [some (pathTy (.fixed .top))] [] none .other [] (callFetch (.fixed .top) 0)).toBool = true ∧
    (Check.checkExpr input [] [] [] none .other []
      (.partialCall (.opName "fetch" [] [.fixed .top]) ["path"] (.hole none 0 (pathTy (.fixed .top)) .nil)
        (pathTy (.fixed .top)) (.mk (fun a => decide (a = .name "Source" (.fixed .top))) []))).toBool = true ∧
    (Check.checkExpr input [] [some (pathTy (.fixed .top))] [] none .other []
      (.pipe (.local 0) (.opName "fetch" [] [.fixed .top]))).toBool = true := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> cbv

/-- 同じ署名で、範囲の個数と種類が違う入力を拒否する。 -/
theorem wrong_ranges_rejected :
    CheckArguments.head input.formation input.D input.B input.satDec input.admitsDec input.admitsRDec [] [] [] []
      (.opName "fetch" [] []) .plain = none ∧
    CheckOpenArguments.head {input.formation with rangeKinds := [.host]} input.D input.builtinSource
      input.satDec input.admitsDec input.admitsRDec [] [] [] [] (.opName "fetch" [] [.rvar 0]) .plain = none := by
  constructor <;> cbv

def materials : CheckTables.Materials where
  defs := [("closed", caller [] (.fixed .top)), ("open", caller [.host] (.rvar 0))]
  ops := [("fetch", operation)]
  effects := [("Source", ["fetch"])]

/-- 同じ非空の操作と入れ子の節を、有限材料から構成した全プログラム入口が受理する。 -/
theorem program_checked : CheckTables.checkProgram (materials.input input) materials.program = .ok () ∧
    CheckTables.NamesComplete (materials.input input) materials.program := by
  exact ⟨by cbv, materials.names_complete input⟩

namespace ClauseTopCoverage

def readEffect (ix : RangeIx) : Eff := .mk (fun a => decide (a = .name "File.Read" ix)) []
def fixedPath : RangeIx := .fixed .secrets

def readDecl : Def where
  tparams := []
  neffs := 0
  names := ["path"]
  params := [pathTy (.rvar 0)]
  ret := .base .unit
  eff := readEffect (.rvar 0)
  rangeParams := [.path]
  body := .empty

def input : Check.Input := {CheckOperationRangeExamples.input with
  D := {declarations with funs := fun f => if f = "read" then some readDecl.toFunDecl else none}
  formation := {CheckOperationRangeExamples.input.formation with atoms :=
    [.name "Source" (.fixed .top), .name "File.Read" (.fixed .top), .name "File.Read" (.rvar 0)]}}

def fixedInput : Check.Input := {input with formation := {input.formation with
  atoms := .name "File.Read" fixedPath :: input.formation.atoms}}
def outerInput : Check.Input := {input with formation := {input.formation with
  atoms := .name "File.Read" (.rvar 1) :: input.formation.atoms}}

def readCall (ix : RangeIx) (arg : Nat) : Expr :=
  .call (.funName "read" [] [] [ix]) [some "path"] [0] (.cons (.local arg) .nil)

def clause (ix : RangeIx) (arg : Nat) : Clauses := .cons (.user "fetch") 1 0
  (.discard (readCall ix arg) (.last (.resume 0 (.local 1)))) .nil 0 1

def caller (ks : List Scope.Domain.Kind) (ix : RangeIx) (eff : Eff) (cs : Clauses) : Def where
  tparams := []
  neffs := 0
  names := ["outer", "path"]
  params := [pathTy ix, pathTy (.fixed .top)]
  ret := .base .unit
  eff := eff
  rangeParams := ks
  body := .last (.handleE (.discard (callFetch (.fixed .top) 0) (.last .unit)) cs)

/-- 同じFile.ReadのTopが、節だけが束縛する範囲を覆う。空・非空の外側文脈で受理する。 -/
theorem top_checked :
    checkDef input [] (caller [] (.fixed .top) (readEffect (.fixed .top)) (clause (.rvar 0) 1)) = .ok () ∧
    checkDef input [] (caller [.path] (.rvar 0) (readEffect (.fixed .top)) (clause (.rvar 0) 1)) = .ok () := by
  constructor <;> cbv

/-- 固定の範囲は、同じ節の全ての具体化を覆えない。 -/
theorem fixed_rejected :
    (let q := {fixedInput with formation := {fixedInput.formation with rangeKinds := [.path]}}
     let Γ := [some (pathTy (.fixed .top)), some (pathTy (.rvar 0))]
     let source : Eff := .mk (fun a => decide (a = .name "Source" (.fixed .top))) []
     match CheckOpenInfer.inferClausesFuel 50 q {logic := q.logicCertificates} [] [] [] Γ [] (some (.base .unit))
         source [] (clause (.rvar 0) 1) (.base .unit) (readEffect fixedPath) with
     | .error _ => false
     | .ok result => !CheckOpen.checkClausesAt q [] [] [] Γ [] (some (.base .unit)) source []
         (clause (.rvar 0) 1) (.base .unit) (readEffect fixedPath)
         (CheckFinite.guide q.formation.atoms (result.build (readEffect fixedPath)))) = true := by
  cbv

/-- 外の関数のRは節の下で番号1になる。同名のTopでもこの原子は覆わない。 -/
theorem outer_rejected :
    (checkDef outerInput [] (caller [.path] (.rvar 0) (readEffect (.fixed .top)) (clause (.rvar 1) 3))).toBool = false := by
  cbv

/-- 外のRを外の同じRで覆う対照例。同じ読み取りの引数と本体を受理する。 -/
theorem outer_same_checked :
    checkDef outerInput [] (caller [.path] (.rvar 0) (readEffect (.rvar 0)) (clause (.rvar 1) 3)) = .ok () := by
  cbv

def resultCaller (arg : Nat) : Def :=
  {caller [] (.fixed .top) Eff.empty .nil with
    ret := pathTy (.fixed .top)
    body := .last (.handleE (.discard (callFetch (.fixed .top) 0) (.last (.local 0)))
      (.cons (.user "fetch") 1 0 (.last (.local arg)) .nil 0 1))}

/-- 節のRを持つ引数をhandleの結果型へ漏らす形を拒否し、外の値を返す対照例は受理する。 -/
theorem result_escape_rejected :
    (checkDef CheckOperationRangeExamples.input [] (resultCaller 1)).toBool = false ∧
    checkDef CheckOperationRangeExamples.input [] (resultCaller 2) = .ok () := by
  constructor <;> cbv

end ClauseTopCoverage

end
end Benitoite.Release.Refinement.Surface.CheckOperationRangeExamples
