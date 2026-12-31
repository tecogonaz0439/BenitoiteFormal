import Benitoite.Release.Refinement.Surface.OpenLeafFormation

/-! # 呼出し元の範囲変数をメソッドの型・行・範囲引数へ渡す局所例 -/
namespace Benitoite.Release.Refinement.Surface.OpenMethodRangeExamples
noncomputable section
open Scope.Domain
open OpenSurface

def signature : MethSig where
  tparams := [TypeCtx.valueParam]
  neffs := 1
  names := []
  params := []
  ret := .map (.scoped "Target" .path (.rvar 0)) (.tvar 0)
  eff := Eff.empty
  rkinds := [.path]

def classDecl : ClassDecl where
  supers := []
  methods := fun m => if m = "get" then some signature else none

def declarations : Declarations where
  funs := fun _ => none
  cons := fun _ => none
  classes := fun cl => if cl = "Store" then some classDecl else none

def builtins : Builtins where
  sig := fun _ => none
  delta := fun _ _ _ _ _ => none
  ioResponse := fun _ _ _ _ _ _ => False
  releaseResponse := fun _ _ => False
  isResource := fun _ => false
  effects := fun _ => none
  sat := fun _ _ _ => True
  refGet := "get"
  refSet := "set"

def typeArg : Ty := .scoped "Caller" .path (.rvar 0)
def rowArg : Eff := .mk (fun a => decide (a = .name "Read" (.rvar 0))) []
def context : Ctx := [some (.dict "Store" (.base .unit))]

private theorem empty_atoms (ρ : Nat → RangeIx) :
    mapRangeAtoms ρ (fun _ => false) = (fun _ => false) := by
  funext a
  simp [mapRangeAtoms]

theorem open_tel : openRangeTel [.rvar 0] signature.tel = signature.tel := by
  simp [openRangeTel, signature, MethSig.tel, signatureTel, Tel.rawMapRanges,
    Ty.rawMapRanges, Eff.rawMapRanges, empty_atoms, mapIx, aliasRangeEnv,
    Eff.empty, Tel.norm, Ty.norm, Ty.normTys, Eff.norm]

theorem instantiated_tel : instantiatedTel signature.tel [typeArg, .base .unit] [rowArg] =
    .done (.map (.scoped "Target" .path (.rvar 0)) typeArg) Eff.empty := by
  simp [instantiatedTel, signature, MethSig.tel, signatureTel, Tel.bind, Tel.rawBind,
    Ty.rawBind, Eff.rawBind, typeEnvAt, typeArg, rowArg, RangeIx.inst,
    Eff.empty, substAtoms_false, rowFails, instAtoms_nil, Tel.norm, Ty.norm,
    Ty.normTys, Eff.norm]

/-- 型・行実引数は呼出し元の範囲深さ1で一度だけ検査する。 -/
theorem signature_check : OpenLeafFormation.SignatureCheck declarations.core [.path] [] context
    (openRangeTel [.rvar 0] signature.tel) [.value, .value] [typeArg, .base .unit] [rowArg] := by
  rw [open_tel]
  constructor
  · simp [signature, MethSig.tel, signatureTel, Ty.WF, Tel.WF, Ty.WFList,
      Eff.WF, Eff.empty, Eff.Canonical, Eff.norm, RangeIx.WF]
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    all_goals constructor <;> simp [typeArg, Ty.WF, RangeIx.WF, Ty.Sorted, Ty.Declared]
  · refine ⟨rfl, ?_⟩
    intro i a k ha hk
    cases i with
    | zero => simp at ha hk; cases ha; cases hk; exact ⟨trivial, by simp [typeArg, Ordinary]⟩
    | succ i =>
      cases i with
      | zero => simp at ha hk; cases ha; cases hk; exact ⟨trivial, by simp [typeArg, Ordinary]⟩
      | succ i => simp at ha
  · intro e he
    simp only [List.mem_singleton] at he
    subst e
    constructor <;> simp [rowArg, Ty.WF, Ty.WFList, NamesWF, Eff.WF, Eff.Canonical,
      Eff.norm, Ty.normTys, Ty.Sorted, sortedTys, sortedEff, Ty.Declared, declaredTys, declaredEff]
  · simp [rowArg, kindsEff, kindsList]
  · rw [instantiated_tel]
    constructor <;> simp [typeArg, Ty.WF, Tel.WF, Ty.WFList, RangeIx.WF,
      Eff.WF, Eff.empty, Eff.Canonical, Eff.norm, Ty.Sorted, Tel.Sorted,
      sortedTys, sortedEff, Ty.Declared, Tel.Declared, declaredTys, declaredEff]
  · simp [typeArg, Ty.RangesScoped, RangeIx.WF]
  · intro e he
    simp only [List.mem_singleton] at he
    subst e
    simp [rowArg, Eff.RangesScoped, rangesScopedTypes, RangeIx.WF]

/-- 行引数にも同じ呼出し元の範囲文脈を使い、メソッドの文脈へ取り替えない。 -/
theorem rows_check : OpenLeafFormation.MethodRowsCheck [.path] [] context.length Qempty signature [rowArg] := by
  constructor
  · rfl
  · simp [rowArg, Eff.WF, Ty.WFList]
  · simp [signature, Eff.RowsIn, Ty.RowsInList, Eff.empty]
  · simp [signature, Qsig, QTys, QTy, QEff, Eff.empty, Benitoite.Release.Qempty]
  · simp [signature, RowTransport, Qsig, QTys, QTy, QEff, Eff.empty, Benitoite.Release.Qempty]

/-- 非空の範囲列、呼出し元の範囲変数を含む型・行引数、独立したUnit対象の辞書を持つ頭。 -/
theorem method_head : OpenSurface.CallHeadTy declarations builtins [.path] Qempty [] context
    (.methName (.local 0) "get" [typeArg] [rowArg] [] [] [] (.map (.scoped "Target" .path (.rvar 0)) typeArg) Eff.empty [.rvar 0])
    (.done (.map (.scoped "Target" .path (.rvar 0)) typeArg) Eff.empty) [] := by
  have hx : RangeArguments [.path] [.rvar 0] [.path] := by
    refine ⟨rfl, ?_⟩
    intro i ix k hi hk
    cases i <;> simp at hi hk
    cases hi; cases hk
    rfl
  have h := OpenSurface.CallHeadTy.methRanges (D := declarations) (B := builtins)
    (ks := [.path]) (Q := Qempty) (C := []) (Γ := context) (d := .local 0)
    (cl := "Store") (τ := .base .unit) (cd := classDecl) (m := "get") (ms := signature)
    (ss := [typeArg]) (es := [rowArg]) (us := []) (names := []) (ps := []) (rt := .map (.scoped "Target" .path (.rvar 0)) typeArg) (et := Eff.empty) (xs := [.rvar 0])
    (.local rfl) (by simp [declarations]) (by simp [classDecl]) (by simp [signature, NamesWF])
    (by intro σ; exact ⟨rfl, by intro i a p ha hp; trivial⟩)
    (by simp [signature, MethSig.tel, signatureTel, Tel.RangesScoped, Ty.RangesScoped,
      rangesScopedTypes, Eff.RangesScoped, Eff.empty, RangeIx.WF])
    (by simp [signature, MethSig.tel, signatureTel, Ty.WF, Tel.WF, Ty.WFList, RangeIx.WF,
      Eff.WF, Eff.empty, Eff.Canonical, Eff.norm])
    signature_check.sound rows_check.sound hx
  simpa only [open_tel, List.cons_append, List.nil_append, instantiated_tel] using h

/-- この成功例の型・行実引数は、深さ0で先に検査することはできない。 -/
theorem caller_inputs_open : ¬ typeArg.RangesScoped 0 ∧ ¬ rowArg.RangesScoped 0 := by
  constructor
  · simp [typeArg, Ty.RangesScoped, RangeIx.WF]
  · intro h
    have hi := h.1 "Read" (.rvar 0) (by simp [rowArg])
    exact Nat.not_lt_zero 0 hi

def resultType : Ty := .map (.scoped "Target" .path (.rvar 0)) typeArg

def methodExpr : Expr :=
  .methName (.local 0) "get" [typeArg] [rowArg] [] [] [] (.map (.scoped "Target" .path (.rvar 0)) typeArg) Eff.empty [.rvar 0]

private theorem result_annotation (Γ : Ctx) :
    Ty.AnnotationR declarations.core [.path] [] Γ (.dependentFn (.done resultType Eff.empty)) := by
  constructor <;> simp [resultType, typeArg, Ty.WF, Tel.WF, Ty.WFList, RangeIx.WF,
    Eff.WF, Eff.empty, Eff.Canonical, Eff.norm, Ty.Sorted, Tel.Sorted,
    sortedTys, sortedEff, Ty.Declared, Tel.Declared, declaredTys, declaredEff]

/-- 値にする位置で同じ範囲列を一つ選び、ラムダへ脱糖する表層導出。 -/
theorem method_value (op : OpPrim) {R p} :
    OpenSurface.HasTypeQ declarations builtins [.path] op Qempty [] [] context [] R p
      methodExpr (.fn [] [] resultType Eff.empty) Eff.empty := by
  apply OpenSurface.HasTypeQ.E_MethName method_head
  · simp [NamesWF]
  · constructor <;> simp [outerParams, resultType, typeArg, Ty.WF, Ty.WFList, NamesWF, RangeIx.WF,
      Eff.WF, Eff.empty, Eff.Canonical, Eff.norm, Ty.Sorted,
      sortedTys, sortedEff, Ty.Declared, declaredTys, declaredEff]
  · change OpenSurface.ValsTel declarations builtins [.path] [] (hideConts context) 0
      (hideConts context) [] [] (.done resultType Eff.empty) resultType Eff.empty
    exact .done (result_annotation (hideConts context))
  · change Ty.LeQ declarations.core [] .empty (hideConts context) [] resultType resultType
    exact .refl
  · change Eff.Covers (hideConts context) [] Eff.empty Eff.empty
    exact Eff.Covers.refl _ _ _
  · rfl

end
end Benitoite.Release.Refinement.Surface.OpenMethodRangeExamples
