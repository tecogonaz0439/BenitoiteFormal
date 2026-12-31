import Benitoite.Release.Refinement.AnnotationNormalizeCommute
import Benitoite.Release.Refinement.AnnotationNormalize
import Benitoite.Release.Refinement.ContextNormTransport
import Benitoite.Release.Refinement.Narrowing
import Benitoite.Release.Refinement.AdmissibleMap
import Benitoite.Release.Refinement.NormalizedApplication
import Benitoite.Release.Refinement.EffectFacts

/-! # 注釈の正規化の対応

注釈の正規化の対応 `NormalMap` と、引数・効果・節・失敗・事実の正規化の補題を置く。
-/

namespace Benitoite.Release.Refinement
noncomputable section
namespace AnnotationNormalizeTyping

theorem substTyValues_identity : substTyValues Val.var = Ty.norm := funext substTyValues_var

theorem satAll_norm {B C ts ks} (h : SatAll B C ts ks) :
    SatAll B C (ts.map Ty.norm) ks :=
  h.map Ty.norm (by intro a ha p hp; simpa only [Ty.norm_idem] using hp)

theorem list_length (vs : List Val) :
    (Val.mapRangesListN RangeIx.rvar vs).length = vs.length := by
  induction vs <;> simp_all only [Val.mapRangesListN, List.length_cons, List.length_nil]

/-- 正規形が一致し、元の継続位置を新しい文脈でも継続として読める対応。 -/
structure NormalMap (Γ Δ : Ctx) : Prop where
  eq : Γ.NormEq Δ
  cont : ∀ (i : Nat) (b t : Ty) (e : Eff), Γ[i]? = some (some (.cont b t e)) →
    ∃ (b' t' : Ty) (e' : Eff), Δ[i]? = some (some (.cont b' t' e'))

theorem NormalMap.refl (Γ : Ctx) : NormalMap Γ Γ :=
  ⟨.refl _, fun _ b t e h => ⟨b,t,e,h⟩⟩

theorem NormalMap.hide {Γ Δ} (h : NormalMap Γ Δ) :
    NormalMap (hideConts Γ) (hideConts Δ) := by
  refine ⟨h.eq.hide, ?_⟩
  intro i b t e hi
  exact False.elim ((hideConts_lookup.mp hi).2 b t e rfl)

theorem NormalMap.params {Γ Δ} (h : NormalMap Γ Δ) (ps : List Ty) :
    NormalMap (bindParams Γ ps) (bindParams Δ (ps.map Ty.norm)) := by
  refine ⟨h.eq.params ps, ?_⟩
  intro i b t e hi
  by_cases hil : i < ps.length
  · rw [bindParams, List.getElem?_append_left (by simpa using hil)] at hi
    simp only [List.getElem?_map] at hi
    obtain ⟨a, ha, he⟩ := Option.map_eq_some_iff.mp hi
    have hc : ∃ x y f, a = .cont x y f := by
      cases a <;> try cases he
      exact ⟨_,_,_,rfl⟩
    obtain ⟨bin,bout,eff,rfl⟩ := hc
    refine ⟨bin.norm.shiftV ps.length 0,bout.norm.shiftV ps.length 0,
      Eff.shiftV ps.length 0 (Eff.norm eff), ?_⟩
    rw [bindParams, List.getElem?_append_left (by simpa using hil)]
    simp only [← List.map_reverse, List.getElem?_map, List.length_map, ha,
      Option.map_some, Ty.norm, Ty.shiftV]
  · rw [bindParams, List.getElem?_append_right (by simpa using Nat.le_of_not_gt hil)] at hi
    simp only [List.length_map,List.length_reverse,List.getElem?_map] at hi
    obtain ⟨a,ha,he⟩ := Option.map_eq_some_iff.mp hi
    cases a with
    | none => cases he
    | some a =>
      have hc : ∃ x y e', a = .cont x y e' := by
        cases a <;> try cases he
        exact ⟨_,_,_,rfl⟩
      obtain ⟨x,y,e',rfl⟩ := hc
      obtain ⟨x',y',f',hh⟩ := h.cont _ x y e' ha
      refine ⟨x'.shiftV ps.length 0,y'.shiftV ps.length 0,f'.shiftV ps.length 0, ?_⟩
      rw [bindParams, List.getElem?_append_right (by simpa using Nat.le_of_not_gt hil)]
      simp only [List.length_map,List.length_reverse,List.getElem?_map,hh,Option.map_some,Ty.shiftV]

theorem NormalMap.one {Γ Δ} (h : NormalMap Γ Δ) (a : Ty) :
    NormalMap (Γ.extend a) (Δ.extend a.norm) := by
  simpa only [bindParams_single, List.map_cons, List.map_nil] using h.params [a]

theorem NormalMap.none {Γ Δ} (h : NormalMap Γ Δ) :
    NormalMap Γ.extendNone Δ.extendNone := by
  refine ⟨?_, ?_⟩
  · simpa only [Ctx.NormEq,Ctx.extendNone,List.map_cons,List.map_map,Option.map_map,
      Function.comp_def,Ty.norm_shiftV,Option.map_none] using congrArg
        (fun x => (Option.none : Option Ty) :: x.map (Option.map (Ty.shiftV 1 0))) h.eq
  · intro i b t e hi
    cases i with
    | zero => simp [Ctx.extendNone] at hi
    | succ i =>
      simp only [Ctx.extendNone,List.getElem?_cons_succ,List.getElem?_map] at hi
      obtain ⟨a,ha,he⟩ := Option.map_eq_some_iff.mp hi
      cases a with
      | none => cases he
      | some a =>
        have hc : ∃ x y f, a = .cont x y f := by
          cases a <;> try cases he
          exact ⟨_,_,_,rfl⟩
        obtain ⟨x,y,f,rfl⟩ := hc
        obtain ⟨x',y',f',hh⟩ := h.cont _ x y f ha
        exact ⟨x'.shiftV 1 0,y'.shiftV 1 0,Eff.shiftV 1 0 f',by simp only [Ctx.extendNone,List.getElem?_cons_succ,
          List.getElem?_map,hh,Option.map_some,Ty.shiftV]⟩

theorem NormalMap.annotation {Γ Δ} (h : NormalMap Γ Δ) {P C a} {B : Builtins}
    (ha : Ty.Annotation P C Γ a) : Ty.Annotation P C Δ a.norm :=
  (h.eq.annotation (B := B) ha).norm

theorem NormalMap.telAnnotation {Γ Δ} (h : NormalMap Γ Δ) {P C t} {B : Builtins}
    (ha : Ty.Annotation P C Γ (.dependentFn t)) :
    Ty.Annotation P C Δ (.dependentFn t.norm) := by
  have hx := h.eq.annotation (B := B) ha
  exact ⟨Tel.wf_norm hx.wf, Tel.sorted_norm hx.sorted, Tel.Declared.norm hx.declared⟩

theorem NormalMap.signature {Γ Δ} (h : NormalMap Γ Δ) {P C t ks ts es} {B : Builtins}
    (hi : SignatureInstance P C Γ t ks ts es) :
    SignatureInstance P C Δ t ks (ts.map Ty.norm) (es.map Eff.norm) := by
  have hx := hi.norm_images
  simp only [Ty.normTys_eq_map] at hx
  exact ⟨hx.source, fun a ha => h.eq.annotation (B := B) (hx.types a ha), hx.kinds,
    fun e he => h.eq.annotation (B := B) (hx.rows e he), hx.rowKinds,
    h.eq.annotation (B := B) hx.result, hx.typeRanges, hx.rowRanges⟩

private theorem rowTransport_norm {Q Q' es} (h : RowTransport Q Q' es) :
    RowTransport Q Q' (es.map Eff.norm) := by
  intro i hi
  cases he : es[i]? with
  | none => simpa only [List.getElem?_map,he,Option.map_none,Option.getD_none] using h i hi
  | some e => simpa only [List.getElem?_map,he,Option.map_some,Option.getD_some] using (h i hi).norm

theorem admissible_norm {B C nv tps ne Q Q' ts es e}
    (h : Admissible B C nv tps ne Q Q' ts es e) :
    Admissible B C nv tps ne Q Q' (ts.map Ty.norm) (es.map Eff.norm) e :=
  h.map Ty.norm Eff.norm (satAll_norm h.types)
    (fun a ha => ⟨Ty.wf_norm (h.typeScope a ha).1,(Ty.ordinary_norm _).mpr (h.typeScope a ha).2⟩)
    (fun e he => Eff.wf_norm (h.rowScope e he)) (rowTransport_norm h.noFailRows)

theorem methodRows_norm {C nv Q ms es} (h : MethodRowsAdmissible C nv Q ms es) :
    MethodRowsAdmissible C nv Q ms (es.map Eff.norm) :=
  h.map Eff.norm (fun e he => Eff.wf_norm (h.2.1 e he)) (rowTransport_norm h.2.2.2.2)

private theorem NormalMap.shiftE {Γ Δ} (h : NormalMap Γ Δ) (k : Nat) :
    NormalMap (Γ.shiftE k) (Δ.shiftE k) := by
  constructor
  · simpa only [Ctx.NormEq,Ctx.shiftE,Ctx.shiftEAt,List.map_map,Option.map_map,
      Function.comp_def,Ty.norm_shiftTypes] using
      congrArg (List.map (Option.map (shiftTypes k 0))) h.eq
  · intro i b t e hi
    simp only [Ctx.shiftE,Ctx.shiftEAt,List.getElem?_map] at hi
    obtain ⟨a,ha,he⟩ := Option.map_eq_some_iff.mp hi
    cases a with
    | none => cases he
    | some a =>
      have hc : ∃ x y f, a = .cont x y f := by
        cases a <;> try cases he
        exact ⟨_,_,_,rfl⟩
      obtain ⟨x,y,f,rfl⟩ := hc
      obtain ⟨x',y',f',hh⟩ := h.cont _ x y f ha
      exact ⟨shiftTypes k 0 x',shiftTypes k 0 y',shiftRowsTypes k 0 f',by simp only [Ctx.shiftE,Ctx.shiftEAt,List.getElem?_map,hh,
        Option.map_some,shiftTypes]⟩

private theorem NormalMap.fixedOne {Γ Δ} (h : NormalMap Γ Δ) (a : Ty) :
    NormalMap (Γ.extend a) (Δ.extend a) := by
  constructor
  · simpa only [Ctx.NormEq,Ctx.extend,List.map_cons,List.map_map,Option.map_some,
      Option.map_map,Function.comp_def,Ty.norm_shiftV] using
      congrArg (fun x => some (a.norm.shiftV 1 0) :: x.map (Option.map (Ty.shiftV 1 0))) h.eq
  · intro i b t e hi
    cases i with
    | zero => exact ⟨_,_,_,hi⟩
    | succ i =>
      simp only [Ctx.extend,List.getElem?_cons_succ,List.getElem?_map] at hi
      obtain ⟨x,hx,he⟩ := Option.map_eq_some_iff.mp hi
      cases x with
      | none => cases he
      | some x =>
        have hc : ∃ b' t' e', x = .cont b' t' e' := by
          cases x <;> try cases he
          exact ⟨_,_,_,rfl⟩
        obtain ⟨b',t',e',rfl⟩ := hc
        obtain ⟨x,y,f,hh⟩ := h.cont _ b' t' e' hx
        exact ⟨x.shiftV 1 0,y.shiftV 1 0,f.shiftV 1 0,by simp only [Ctx.extend,List.getElem?_cons_succ,List.getElem?_map,
          hh,Option.map_some,Ty.shiftV]⟩

theorem NormalMap.transport {Γ Δ} (h : NormalMap Γ Δ) (Φ : List Pred) :
    Transport (renEnv id) Γ Φ Δ Φ := by
  constructor
  · intro i a sort hi ha
    obtain ⟨b,hb,he⟩ := h.eq.lookup hi
    have hs := (Ty.hasSort_norm b sort).mp (he ▸ (Ty.hasSort_norm a sort).mpr ha)
    exact ⟨.var i,rfl,⟨b,hb,hs.ordinary⟩,b,hb,hs⟩
  · intro i a hi ho t ht
    cases ht
    obtain ⟨b,hb,he⟩ := h.eq.lookup hi
    exact ⟨b,hb,(Ty.ordinary_norm b).mp (he ▸ (Ty.ordinary_norm a).mpr ho)⟩
  · intro i; simp [renEnv,Ordinary,Ty.core]
  · intro p hp
    simpa only [renEnv,id_eq,predBind_id,h.eq.facts] using (Entails.hyp hp)
  · exact ObservationEnv.AllSigs.renaming _ _

theorem NormalMap.le {Γ Δ} (h : NormalMap Γ Δ) {P Φ a b}
    (ha : Ty.LeQ P L A Γ Φ a b) : Ty.LeQ P L A Δ Φ a.norm b.norm := by
  have hx := ha.rawBind (renEnv id) (h.transport Φ) (B := A)
    (by rw [ResultScope.rawBind_renEnv_id]; exact ScopeLe.refl _)
  simpa only [Ty.rawBind_id] using hx.norm

theorem NormalMap.covers {Γ Δ} (_h : NormalMap Γ Δ) {Φ e f}
    (he : Eff.Covers Γ Φ e f) : Eff.Covers Δ Φ e.norm f.norm := by
  exact Eff.covers_norm_left.mpr (Eff.covers_norm_right.mpr he)

theorem norm_return_shift (R : Option Ty) (k : Nat) :
    (R.map Ty.norm).map (Ty.shiftV k 0) = (R.map (Ty.shiftV k 0)).map Ty.norm := by
  cases R <;> simp only [Option.map_none,Option.map_some,Ty.norm_shiftV]

theorem norm_return_poly (R : Option Ty) (k n : Nat) :
    (R.map Ty.norm).map (fun a => (shiftTypes k 0 a).shiftV n 0) =
      (R.map (fun a => (shiftTypes k 0 a).shiftV n 0)).map Ty.norm := by
  cases R <;> simp only [Option.map_none,Option.map_some,Ty.norm_shiftV,Ty.norm_shiftTypes]

theorem norm_local_extend (L : LocalCtx) (n : Nat) :
    (localExtend n L).map (Option.map BuilderKind.norm) =
      localExtend n (L.map (Option.map BuilderKind.norm)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [localExtend,LocalCtx.extend,List.map_cons,Option.map_none]
    rw [List.map_map,show (Option.map BuilderKind.norm) ∘ (Option.map (renameKind (shiftIndex 1 0))) =
      (Option.map (renameKind (shiftIndex 1 0))) ∘ (Option.map BuilderKind.norm) from by
        funext x; cases x <;> simp only [Function.comp_def,Option.map_none,Option.map_some,renameKind_norm]]
      <;> simp only [←List.map_map,ih]

theorem norm_local_builder (L : LocalCtx) (k : BuilderKind) :
    (LocalCtx.extend (some (renameKind (shiftIndex 1 0) k)) L).map (Option.map BuilderKind.norm) =
      LocalCtx.extend (some (renameKind (shiftIndex 1 0) k.norm)) (L.map (Option.map BuilderKind.norm)) := by
  simp only [LocalCtx.extend,List.map_cons,List.map_map,Option.map_some,Option.map_map,
    Function.comp_def,renameKind_norm]

theorem local_kind_norm {Ψ L r k} (h : LocalRef.HasKind Ψ L r k) :
    LocalRef.HasKind Ψ (L.map (Option.map BuilderKind.norm)) r k.norm := by
  induction h with
  | bound hi => exact .bound (by simp only [List.getElem?_map,hi,Option.map_some])
  | loc hi => exact (LocalRef.HasKind.loc hi).normal
  | normal h ih => simpa only [BuilderKind.norm_idem] using ih

theorem normal_tel_bind (rest : Tel) (v : Val) :
    Tel.bind (Tel.argumentsEnv (v.mapRangesN RangeIx.rvar)) rest.norm =
      Tel.bind (Tel.argumentsEnv v) rest := by
  have he : Tel.argumentsEnv (v.mapRangesN RangeIx.rvar) = Tel.argumentsEnv v := by
    rw [argumentsEnv_eq,argumentsEnv_eq,Val.toTerm?_mapRangesN]
  rw [he,Tel.bind_norm]

private theorem NormalMap.extend {Γ Δ} (h : NormalMap Γ Δ) (a b : Ty)
    (he : a.norm = b.norm)
    (hc : ∀ x y e, a = .cont x y e → ∃ x' y' e', b = .cont x' y' e') :
    NormalMap (Γ.extend a) (Δ.extend b) := by
  constructor
  · simpa only [Ctx.NormEq,Ctx.extend,List.map_cons,List.map_map,Option.map_some,
      Option.map_map,Function.comp_def,Ty.norm_shiftV,he] using
      congrArg (fun x => some (b.norm.shiftV 1 0) :: x.map (Option.map (Ty.shiftV 1 0))) h.eq
  · intro i x y e hi
    cases i with
    | zero =>
      simp only [Ctx.extend,List.getElem?_cons_zero,Option.some.injEq] at hi
      have hx : ∃ u v f, a = .cont u v f := by
        cases a <;> try cases hi
        exact ⟨_,_,_,rfl⟩
      obtain ⟨u,v,f,ha⟩ := hx
      obtain ⟨u',v',f',hb⟩ := hc u v f ha
      exact ⟨u'.shiftV 1 0,v'.shiftV 1 0,Eff.shiftV 1 0 f',by simp only [Ctx.extend,
        List.getElem?_cons_zero,hb,Ty.shiftV]⟩
    | succ i =>
      simp only [Ctx.extend,List.getElem?_cons_succ,List.getElem?_map] at hi
      obtain ⟨oa,ha,heq⟩ := Option.map_eq_some_iff.mp hi
      cases oa with
      | none => cases heq
      | some a =>
        have hx : ∃ u v f, a = .cont u v f := by
          cases a <;> try cases heq
          exact ⟨_,_,_,rfl⟩
        obtain ⟨u,v,f,rfl⟩ := hx
        obtain ⟨u',v',f',hh⟩ := h.cont i u v f ha
        exact ⟨u'.shiftV 1 0,v'.shiftV 1 0,Eff.shiftV 1 0 f',by simp only [Ctx.extend,
          List.getElem?_cons_succ,List.getElem?_map,hh,Option.map_some,Ty.shiftV]⟩

private theorem NormalMap.fixedMany {Γ Δ} (h : NormalMap Γ Δ) (ps : List Ty) :
    NormalMap (Γ.extendMany ps) (Δ.extendMany ps) := by
  induction ps generalizing Γ Δ with
  | nil => exact h
  | cons a as ih => exact ih (h.fixedOne a)

theorem NormalMap.clause {Γ Δ} (h : NormalMap Γ Δ) (sg : OpSig) (t : Ty) (e : Eff) :
    NormalMap (sg.context Γ t e) (sg.context Δ t.norm e.norm) := by
  apply ((h.shiftE sg.tparams.length).fixedMany sg.params).extend
  · simp only [OpSig.continuation,Ty.norm,Ty.norm_shiftV,Ty.norm_shiftTypes,
      Eff.norm_shiftV,Eff.norm_shiftTypes,Ty.norm_idem,Eff.norm_idem]
  · intro x y f he
    exact ⟨_,_,_,rfl⟩

theorem NormalMap.failure {Γ Δ} (h : NormalMap Γ Δ) (E : Ty) :
    NormalMap (failureContext Γ E) (failureContext Δ E.norm) := by
  simpa only [failureContext,Ty.norm_shiftTypes] using
    ((h.shiftE 1).one (shiftTypes 1 0 E)).none

theorem NormalMap.facts {Γ Δ} (h : NormalMap Γ Δ) {P C Φ} {B : Builtins}
    (hf : FactsWF P C Γ Φ) : FactsWF P C Δ Φ := by
  intro p hp
  have ht := h.transport []
  simpa only [renEnv,id_eq,predBind_id] using
    (hf p hp).map ht.values ht.references (h.eq.declaration (B := B))

private theorem arguments_normalize (t : Tel) (vs : List Val) :
    Tel.arguments t (Val.mapRangesListN RangeIx.rvar vs) = Tel.arguments t vs := by
  induction vs generalizing t with
  | nil => rfl
  | cons v vs ih =>
    cases t with
    | done a e => simp only [Val.mapRangesListN,Tel.arguments]
    | param n a rest =>
      simp only [Tel.arguments,Val.mapRangesListN]
      have he : Tel.argumentsEnv (v.mapRangesN RangeIx.rvar) = Tel.argumentsEnv v := by
        rw [argumentsEnv_eq,argumentsEnv_eq,Val.toTerm?_mapRangesN]
      change Option.map _ (Tel.arguments (Tel.bind (Tel.argumentsEnv (v.mapRangesN RangeIx.rvar)) rest) _) = _
      rw [he,ih]

theorem normalized_arguments {t vs as a e}
    (h : Tel.arguments t vs = some (as,a,e)) :
    Tel.arguments t (Val.mapRangesListN RangeIx.rvar vs) = some (as.map Ty.norm,a.norm,e.norm) := by
  rw [arguments_normalize,h]
  obtain ⟨has,ha,he⟩ := Tel.arguments_normal h
  rw [has,ha,he]

theorem unguarded_normalize (arms : List Arm) :
    unguardedPats (Arm.mapRangesListN RangeIx.rvar arms) = unguardedPats arms := by
  induction arms with
  | nil => rfl
  | cons arm arms ih =>
    cases arm with
    | mk alts guard body => cases guard <;> simp only [Arm.mapRangesListN,unguardedPats,ih]

theorem handled_normalize (P : Program) (B : Builtins) (cs : List Clause) :
    handled P B (Clause.mapRangesListN RangeIx.rvar cs) = handled P B cs := by
  have hh : ∀ o, handles (Clause.mapRangesListN RangeIx.rvar cs) o = handles cs o := by
    intro o
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      cases c with
      | mk o' n k body nr =>
        simpa only [Clause.mapRangesListN,handles,List.any_cons,Clause.op] using congrArg (fun b => (o' == o) || b) ih
      | fail E body =>
        simpa only [Clause.mapRangesListN,handles,List.any_cons,Clause.op] using congrArg (fun b => (OpRef.fail == o) || b) ih
  have he := funext hh
  unfold handled
  rw [he]

theorem eff_test_norm (e : Eff) (a : Atom) : e.norm.test a = e.test a := by
  cases e; rfl

theorem norm_singleFail (a : Ty) : (Eff.singleFail a).norm = Eff.singleFail a.norm := by
  simp [Eff.singleFail,Eff.norm,Ty.normTys,Ty.norm_idem]

private theorem union_mem (e f : Eff) (a : Atom) :
    (e.union f).mem a ↔ e.mem a ∨ f.mem a := by
  unfold Eff.union
  rw [Eff.mem_norm]
  simp only [Eff.mem,Eff.test,Eff.atoms,Bool.or_eq_true]

private theorem union_memFail (e f : Eff) (t : Ty) :
    (e.union f).memFail t ↔ e.memFail t ∨ f.memFail t := by
  unfold Eff.union
  rw [Eff.norm_memFail]
  simp only [Eff.memFail,Eff.fails,List.mem_append,or_and_right,exists_or]

theorem norm_union (e f : Eff) : (e.union f).norm = e.norm.union f.norm := by
  have ha (a : Atom) : (e.union f).norm.mem a ↔ (e.norm.union f.norm).mem a := by
    simp only [Eff.mem_norm,union_mem]
  have ht (t : Ty) : (e.union f).norm.memFail t ↔ (e.norm.union f.norm).memFail t := by
    simp only [Eff.norm_memFail,union_memFail]
  exact Eff.eq_of_sub_of_sub (Eff.norm_idem _) (Eff.norm_idem _)
    ⟨fun a => (ha a).mp,fun t => (ht t).mp⟩ ⟨fun a => (ha a).mpr,fun t => (ht t).mpr⟩

theorem union_norm_left (e f : Eff) : e.norm.union f = e.union f := by
  have hef : Eff.Sub (e.norm.union f) (e.union f) := by
    constructor <;> intro a ha <;> simpa only [union_mem,union_memFail,Eff.mem_norm,Eff.norm_memFail] using ha
  have hfe : Eff.Sub (e.union f) (e.norm.union f) := by
    constructor <;> intro a ha <;> simpa only [union_mem,union_memFail,Eff.mem_norm,Eff.norm_memFail] using ha
  exact Eff.eq_of_sub_of_sub (Eff.norm_idem _) (Eff.norm_idem _) hef hfe

theorem union_norm_right (e f : Eff) : e.union f.norm = e.union f := by
  have hef : Eff.Sub (e.union f.norm) (e.union f) := by
    constructor <;> intro a ha <;> simpa only [union_mem,union_memFail,Eff.mem_norm,Eff.norm_memFail] using ha
  have hfe : Eff.Sub (e.union f) (e.union f.norm) := by
    constructor <;> intro a ha <;> simpa only [union_mem,union_memFail,Eff.mem_norm,Eff.norm_memFail] using ha
  exact Eff.eq_of_sub_of_sub (Eff.norm_idem _) (Eff.norm_idem _) hef hfe

theorem instTel_norm (t : Tel) (ts : List Ty) (es : List Eff) :
    instantiatedTel t (ts.map Ty.norm) (es.map Eff.norm) = instantiatedTel t ts es := by
  simpa only [Ty.normTys_eq_map] using instantiatedTel_norm_images t ts es

theorem instTel_norm_nil (t : Tel) (ts : List Ty) :
    instantiatedTel t (ts.map Ty.norm) [] = instantiatedTel t ts [] := by
  simpa only [List.map_nil] using instTel_norm t ts []

theorem kind_contents_norm (k : BuilderKind) : k.norm.contents = k.contents.norm := by
  cases k <;> rfl

theorem kind_parameters_norm (k : BuilderKind) (op : BuilderOp) :
    op.parameters k.norm = (op.parameters k).map Ty.norm := by
  cases k <;> cases op <;> rfl

theorem kind_result_norm (k : BuilderKind) (op : BuilderOp) :
    op.resultType k.norm = (op.resultType k).norm := by
  cases k <;> cases op <;> rfl

end AnnotationNormalizeTyping
end
end Benitoite.Release.Refinement
