import Benitoite.Release.Refinement.SurfaceCheckedMainExamples
import Benitoite.Release.Refinement.MathReadingBodySteps

/-! # 閉じた経路の本体の意味の前提を満たす例

`@reflect` の関数一本（`idInt(n: Integer) -> Integer` の `return n`）のプログラムで、本体の意味の実入口の定理
（`Program.reflectDefs_bodyMeaning_of_accepted`）の前提のうち、停止の義務の意味（`ObligationsDecrease`）を除く全てが同時に
満たせることを示す。組込みの表は完成した標準表（`SurfaceCheckedMainExamples` と同じ構成元）、演算子の表は空である。
実入口の検査（型付け・必須の判定・`@reflect` の宣言の検査）の成功はカーネルの評価で確かめる。定義の表がこの関数の行を
持つこと（`table_lookup`）も確かめ、結論が空の表について言うだけでないことを示す。 -/

namespace Benitoite.Release.Refinement.Surface.ReflectBodyMeaningEntryExamples
noncomputable section
open _root_.Benitoite.Release.Refinement.StandardModel CheckedMainExamples

/-- `@reflect` の `idInt(n: Integer) -> Integer` の `return n`。 -/
def idDef : Def where
  tparams := []
  neffs := 0
  names := ["n"]
  params := [.base .integer]
  ret := .base .integer
  eff := Eff.empty
  reflect := some {}
  body := .last (.returnE (.base .integer) (.local 0))

def rsource (externals : List (ExternalKey × ExternalDecl)) : Program :=
  { defs := fun f => if f = "idInt" then some idDef else none
    cons := (program externals).cons
    dataInfo := (program externals).dataInfo
    externals := externals
    reflectNames := ["idInt"] }

def rlinked (externals : List (ExternalKey × ExternalDecl)) : Refinement.Program :=
  linkProgram (program externals) (fun _ _ => none) (rsource externals)

/-- 完成した標準表を構成元から渡し、演算子の表を空にした入力。 -/
def rinput (externals : List (ExternalKey × ExternalDecl)) : Check.Input where
  D := (rsource externals).declarations
  builtinSource := .custom (complete nameLists (data externals) ApplicationExamples.noAssumptions)
  opPrim := fun _ _ => none
  formation := ⟨StandardSupport.atoms, fun _ => constructorNames, [], .runtime⟩
  proofSteps := 4
  defs := ["idInt"]
  dataNames := metadata.map Prod.fst
  ctorNames := constructorNames

def raccept : CheckAccept.AcceptInput where
  ok := "Result.Ok"
  rules := fun _ => none
  limits := ⟨⟨100, 100⟩, ⟨100, 100⟩⟩
  methodKey := fun i m => i ++ "." ++ m

private abbrev q : Check.Input := rinput positiveExternals
private abbrev p : Program := rsource positiveExternals

private theorem only_id {n d} (h : p.defs n = some d) : n = "idInt" ∧ d = idDef := by
  change (if n = "idInt" then some idDef else none) = some d at h
  split at h
  · exact ⟨‹n = "idInt"›, (Option.some.inj h).symm⟩
  · cases h

private theorem declaration_cases {f fd} (hf : q.D.funs f = some fd) : f = "idInt" ∧ fd = idDef.toFunDecl := by
  simp only [q, rinput, rsource, Program.declarations, Program.declarationsFor, Program.lookupFun] at hf
  by_cases hm : f = "idInt"
  · simp only [hm, ite_true, Option.some.injEq] at hf
    exact ⟨hm, hf.symm⟩
  · simp [hm] at hf

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem checked : CheckTables.checkProgram q p = .ok () := by with_unfolding_all rfl

set_option maxRecDepth 8192 in
theorem acceptance : CheckAccept.acceptProgram raccept q p = .ok () := by with_unfolding_all rfl

set_option maxRecDepth 8192 in
theorem reflect_ok : p.reflectAcceptOk q = true := by with_unfolding_all rfl

/-- 実入口の検査は通る。 -/
theorem accepted : CheckAccept.checkProgramAccepted q raccept p = .ok () := by
  simp only [CheckAccept.checkProgramAccepted, checked, acceptance, reflect_ok, ite_true]

set_option maxRecDepth 8192 in
/-- 定義の表は `idInt` の行を持つ。 -/
theorem table_lookup : ((p.reflectDefs q).lookup "idInt").isSome = true := by with_unfolding_all rfl

theorem prepared : CheckPreparation.prepare q p = ⟨q, p⟩ := by rfl

theorem input_sound : q.Sound := by
  refine ⟨⟨?_,?_⟩,⟨⟨?_⟩,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩
  · intro c cd hc
    have hm := cons_mem (externals := positiveExternals) hc
    exact List.mem_map.mpr ⟨(c,cd),hm,rfl⟩
  · intro c cd hc
    exact Ty.SupportList.iff.mpr fun a ha => (constructor_fields _ _ (cons_mem (externals := positiveExternals) hc) a ha).1
  · intro i id hi; cases hi
  · intro f fd hf
    obtain ⟨rfl, rfl⟩ := declaration_cases hf
    all_goals repeat' constructor
    all_goals intro a ha; cases ha
  · intro b s hs
    exact StandardSupport.complete nameLists (data positiveExternals) hs
  · intro o d ho; cases ho
  · intro c cd m ms hc hm; cases hc
  · intro f d hf
    change (program positiveExternals).externalFunction f = some d at hf
    by_cases hn : f = ⟨0⟩
    · subst f
      change some ExternalModelExamples.positiveSignature = some d at hf
      cases hf
      exact ⟨trivial,Check.empty_effect_support _⟩
    · have hk : (ExternalKey.function f == ExternalKey.function ⟨0⟩) = false := by
        simp_all [BEq.beq]
      simp [Refinement.Program.externalFunction,program,positiveExternals,List.lookup,hk] at hf
  · intro C a p h; cases h
  · intro b sg C ts hb _ h; cases h
  · intro b rs h; cases h
  · intro o t b ts h; cases h

theorem names_complete : CheckTables.NamesComplete q p where
  defs := by
    intro n d hd
    obtain ⟨rfl,rfl⟩ := only_id hd
    simp [q, rinput]
  impls := by intro i id hi; cases hi
  effects := by intro l os hl; cases hl
  operations := by intro o od ho; cases ho
  dataNames := fun _ _ hd => List.mem_map_of_mem (f := Prod.fst) (metadata_mem (externals := positiveExternals) hd)
  ctorNames := by
    intro c cd hc
    have hm := cons_mem (externals := positiveExternals) hc
    exact List.mem_map.mpr ⟨(c,cd),hm,rfl⟩

theorem definitions_support : ∀ n d, p.defs n = some d → CheckDeclarations.DefSupport q d := by
  intro n d hd
  obtain ⟨rfl,rfl⟩ := only_id hd
  refine ⟨?_, ?_⟩
  · repeat' constructor
    all_goals intro a ha; cases ha
  · repeat' constructor

theorem closed_bodies : ∀ f r dd, (p.reflectDefs q).lookup f = some r → p.defs f = some dd →
    dd.rangeParams = [] ∧ RangeClauseSource.block dd.body = false := by
  intro f r dd _ hd
  obtain ⟨rfl, rfl⟩ := only_id hd
  exact ⟨rfl, rfl⟩

theorem lookup_agree : ∀ g x, p.lookupFun Def.toFunDecl (@accessorDecl) testerDecl g = some x → q.D.funs g = some x :=
  fun _ _ h => h

theorem widening_absent : ∀ g, g ∈ reflectWideningNames → p.reflectFunKind g = none →
    ∀ d' : FunDecl, q.D.funs g = some d' → d'.ret.reflectSlot = .fixed .integer := by
  intro g hg _ d' hd'
  obtain ⟨rfl, -⟩ := declaration_cases hd'
  simp [reflectWideningNames] at hg
  exact absurd hg (by decide)

private theorem fresh : (program positiveExternals).defs "idInt" = none := rfl

theorem includes : Includes positiveExternals (rlinked positiveExternals) where
  extends_ := { Refinement.Program.Extends.refl (program positiveExternals) with
    defs := by
      intro f d hd
      have hn : f ≠ "idInt" := by intro h; subst f; rw [fresh] at hd; cases hd
      simpa [rlinked,linkProgram,desugarProgram,Program.lookupFun,rsource,hn] using hd }
  internal := by
    intro f d hn hd
    by_cases hm : f = "idInt"
    · subst f; simp only [String.startsWith_string_iff]; decide
    · simp [rlinked,linkProgram,desugarProgram,Program.lookupFun,rsource,hm,hn] at hd
  publicCollisions := by
    intro n hn
    have h0 := (Includes.refl positiveExternals).publicCollisions n hn
    have hm : n ≠ "idInt" := by
      intro h; subst n
      simp [FunctionNames.collisionNames] at hn
    simpa [rlinked,linkProgram,desugarProgram,Program.lookupFun,rsource,hm] using h0

private theorem linked_lookup : (rlinked positiveExternals).defs "idInt" = some (desugarDef (fun _ _ => none) idDef) := rfl

theorem signatures_agree :
    DeclarationAgreement.check StandardSupport.atoms q.D (rlinked positiveExternals) ["idInt"] [] = true := by
  simp only [DeclarationAgreement.check,DeclarationAgreement.functionsCheck,DeclarationAgreement.implementationsCheck,
    List.all_cons,List.all_nil,Bool.and_true]
  rw [linked_lookup]
  rfl

theorem realizes : q.D.Realizes (rlinked positiveExternals) := by
  apply DeclarationAgreement.realizes_of_check (D := q.D) (P := rlinked positiveExternals) (functions := ["idInt"])
      (implementations := []) (atoms := StandardSupport.atoms) (ht := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩)
      (includes.externalWF positive_wf)
  · intro f fd hf
    obtain ⟨rfl, _⟩ := declaration_cases hf; simp
  · intro i id hi; cases hi
  · intro f fd hf
    obtain ⟨rfl, rfl⟩ := declaration_cases hf
    repeat' constructor
    all_goals intro a ha; cases ha
  · intro f fd d hf hp
    obtain ⟨rfl, rfl⟩ := declaration_cases hf
    rw [linked_lookup] at hp
    cases hp
    repeat' constructor
    all_goals intro a ha; cases ha
  · intro i id hi; cases hi
  · intro i is id hi hp; cases hi
  · exact signatures_agree

theorem wellFormed : p.WellFormed where
  types := (MainExamples.wellFormed positiveExternals positive_wf).types
  defs := by
    intro f d hd
    obtain ⟨rfl, rfl⟩ := only_id hd
    refine ⟨by simp [idDef,FunDecl.coreNames,FunDecl.coreParams,FunDecl.dictTys,internalNames,NamesWF],?_,
      by simp [idDef,Block.Scoped,Expr.Scoped,FunDecl.coreParams]⟩
    change SignatureScopedR _ [] [] 0 (.param "n" (.base .integer) (.done (.base .integer) Eff.empty))
    have ha : Ty.Annotation p.declarations.core [] []
        (.dependentFn (.param "n" (.base .integer) (.done (.base .integer) Eff.empty))) :=
      ⟨by simp [Ty.WF,Tel.WF,Ty.WFList,Eff.WF,Eff.Canonical,Eff.norm,Eff.empty],
        by simp [Ty.Sorted,Tel.Sorted,sortedEff,sortedTys,Eff.empty],
        by simp [Ty.Declared,Tel.Declared,declaredEff,declaredTys,Eff.empty]⟩
    refine ⟨⟨ha.wf,?_,?_⟩,?_,?_,ha.range_empty⟩
    all_goals simp [Ty.RowsIn,Tel.RowsIn,Eff.RowsIn,Ty.RowsInList,Ty.RangesScoped,Eff.empty,
      Tel.RangesScoped,Eff.RangesScoped,rangesScopedTypes,Ty.HasKind,kindsTel,kindsEff,kindsList]
  impls := by intro i id hi; cases hi
  accessors := by intro f c k h; cases h
  testers := by intro f c h; cases h

/-- 停止の義務の意味を仮定に残せば、`idInt` だけのプログラムの定義の表は本体の意味を満たす。前提のほかの全ては上の
定理で満たした。 -/
theorem bodyMeaning (hdec : (p.reflectDefs q).ObligationsDecrease p.cons) : (p.reflectDefs q).BodyMeaning p.cons :=
  Program.reflectDefs_bodyMeaning_of_accepted accepted prepared input_sound names_complete definitions_support
    closed_bodies (CheckTables.Extends.refl _) lookup_agree widening_absent
    (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h) hdec
    realizes includes nameLists_wf (data positiveExternals) rfl wellFormed

end
end Benitoite.Release.Refinement.Surface.ReflectBodyMeaningEntryExamples
