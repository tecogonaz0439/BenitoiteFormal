import Benitoite.Release.Refinement.Surface.CheckDeclarationsSound
import Benitoite.Release.Refinement.Surface.CheckProgramSound
import Benitoite.Release.Refinement.Surface.CheckMaterialsSound

/-! メソッドの範囲具体化を、実際の推論・再検査・実装入口で確認する。 -/
namespace Benitoite.Release.Refinement.Surface.CheckMethodRangeExamples
open CheckDeclarations
noncomputable section

def pathTy (ix : RangeIx) : Ty := .scoped "Scope.PathIn" .path ix

def method : MethSig := ⟨[], 0, ["path"], [pathTy (.rvar 0)], pathTy (.rvar 0), Eff.empty, [.path]⟩
def classDecl : ClassDecl := ⟨.value, [], fun m => if m = "id" then some method else none⟩
def declarations : Declarations where
  funs := fun _ => none
  cons := fun _ => none
  classes := fun c => if c = "Paths" then some classDecl else none

def builtins : Builtins :=
  { sig := fun _ => none, delta := fun _ _ _ _ _ => none,
    ioResponse := fun _ _ _ _ _ _ => False, releaseResponse := fun _ _ => False,
    isResource := fun _ => false, effects := fun _ => none, sat := fun _ _ _ => False,
    refGet := "get", refSet := "set" }

def input : Check.Input where
  D := declarations
  builtinSource := .custom builtins
  opPrim := fun _ _ => none
  formation := ⟨[], fun _ => [], [], .runtime⟩
  proofSteps := 10
  methods := ["id"]
  methodParamNames := fun _ _ => ["path"]

def implementation : ImplDecl where
  tparams := []
  dictParams := []
  cls := "Paths"
  target := .base .unit
  supers := fun _ => none
  methods := fun m => if m = "id" then some (.last (.local 0)) else none

/-- 宣言したRを引数と結果へ同時に使う実装を、実際の本体検査が受理する。 -/
theorem implementation_checked : checkImpl input "paths" [] implementation = .ok () := by
  cbv

private theorem input_sound : input.Sound := by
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

private theorem implementation_support : ImplSupport input implementation := by
  refine ⟨trivial, ?_, ?_⟩
  · intro m body h
    change (if m = "id" then some (.last (.local 0)) else none) = some body at h
    split at h
    · cases h; trivial
    · cases h
  · intro s u h; cases h

private theorem implementation_names : ImplNamesComplete input implementation := by
  constructor
  · intro cd hc m hm
    change (if implementation.cls = "Paths" then some classDecl else none) = some cd at hc
    simp only [implementation, ite_true] at hc
    cases hc
    by_cases he : m = "id"
    · simp [input, he]
    · simp [implementation, classDecl, he] at hm
  · intro s u h; cases h

/-- 同じ成功結果を一般の健全性に渡し、非空のBodyTyRを持つ実装を得る。 -/
theorem implementation_typed : implementation.WellTyped input.D input.B input.opPrim :=
  checkImpl_sound input_sound implementation_support implementation_names
    (by intro c cd h; cases h) implementation_checked

def name (xs : List RangeIx) (ix : RangeIx) : Expr :=
  .methName (.local 0) "id" [] [] [] ["path"] [pathTy ix] (pathTy ix) Eff.empty xs

def closedName : Expr := name [.fixed .top] (.fixed .top)
def callerCtx : Ctx := [some (.dict "Paths" (.base .unit))]

/-- 固定範囲のメソッド名を、推論したGuideによる再検査が関数値として受理する。 -/
theorem closed_name_checked :
    (Check.checkExpr input [] callerCtx [] none .other [] closedName).toBool = true := by
  cbv

/-- 個数と種類の誤りは、同じメソッドの頭の検査で拒否する。 -/
theorem wrong_ranges_rejected :
    CheckArguments.head input.formation input.D input.B input.satDec input.admitsDec input.admitsRDec [] [] callerCtx []
      (name [] (.fixed .top)) (.method "Paths" (.base .unit) .local) = none ∧
    CheckOpenArguments.head {input.formation with rangeKinds := [.host]} input.D input.builtinSource
      input.satDec input.admitsDec input.admitsRDec [] [] callerCtx []
      (name [.rvar 0] (.rvar 0)) (.method "Paths" (.base .unit) .local) = none := by
  constructor <;> cbv

def caller : Def where
  tparams := []
  neffs := 0
  names := ["dictionary"]
  params := [.dict "Paths" (.base .unit)]
  ret := .fn ["path"] [pathTy (.rvar 1)] (pathTy (.rvar 1)) Eff.empty
  eff := Eff.empty
  rangeParams := [.host, .path]
  body := .last (name [.rvar 1] (.rvar 1))

/-- 呼出し元の二種類のうちpathだけを選び、開いた本体の推論と再検査を通す。 -/
theorem open_caller_checked : checkDef input [] caller = .ok () := by
  cbv

/-- 直接呼出し・部分適用・パイプも同じ固定した範囲列を使う。 -/
theorem call_forms_checked :
    let Γ := callerCtx ++ [some (pathTy (.fixed .top))]
    (Check.checkExpr input [] Γ [] none .other []
      (.call closedName [some "path"] [0] (.cons (.local 1) .nil))).toBool = true ∧
    (Check.checkExpr input [] Γ [] none .other []
      (.partialCall closedName ["path"] (.hole none 0 (pathTy (.fixed .top)) .nil)
        (pathTy (.fixed .top)) Eff.empty)).toBool = true ∧
    (Check.checkExpr input [] Γ [] none .other [] (.pipe (.local 1) closedName)).toBool = true := by
  refine ⟨?_, ?_, ?_⟩ <;> cbv

def materials : CheckTables.Materials where
  classes := [("Paths", ⟨.value, [], [("id", method)]⟩)]
  impls := [("paths", ⟨implementation.toImplSig, [], [("id", ⟨["path"], .last (.local 0)⟩)]⟩)]

/-- 非空の範囲を持つ実装を、名前の完全性を持つ全プログラムの実入口が受理する。 -/
theorem program_checked :
    CheckTables.checkProgram (materials.input input) materials.program = .ok () ∧
    CheckTables.NamesComplete (materials.input input) materials.program := by
  exact ⟨by cbv, materials.names_complete input⟩

end
end Benitoite.Release.Refinement.Surface.CheckMethodRangeExamples
