import Benitoite.Release.Refinement.AnnotationNormalizeCommute
import Benitoite.Release.Refinement.AnnotationNormalize
import Benitoite.Release.Refinement.ContextNormTransport
import Benitoite.Release.Refinement.Narrowing
import Benitoite.Release.Refinement.AdmissibleMap
import Benitoite.Release.Refinement.NormalizedApplication
import Benitoite.Release.Refinement.EffectFacts

/-! # 注釈の正規化と型付け

範囲の恒等写像が行う注釈の正規化を、型付けの導出で検査する。
一般の値代入と表層の判断には依存しない。
-/
namespace Benitoite.Release.Refinement
noncomputable section

namespace AnnotationNormalizeTyping

private theorem substTyValues_identity : substTyValues Val.var = Ty.norm := funext substTyValues_var

private theorem satAll_norm {B C ts ks} (h : SatAll B C ts ks) :
    SatAll B C (ts.map Ty.norm) ks :=
  h.map Ty.norm (by intro a ha p hp; simpa only [Ty.norm_idem] using hp)

private theorem list_length (vs : List Val) :
    (Val.mapRangesListN RangeIx.rvar vs).length = vs.length := by
  induction vs <;> simp_all only [Val.mapRangesListN, List.length_cons, List.length_nil]

/-- 正規形が一致し、元の継続位置を新しい文脈でも継続として読める対応。 -/
private structure NormalMap (Γ Δ : Ctx) : Prop where
  eq : Γ.NormEq Δ
  cont : ∀ (i : Nat) (b t : Ty) (e : Eff), Γ[i]? = some (some (.cont b t e)) →
    ∃ (b' t' : Ty) (e' : Eff), Δ[i]? = some (some (.cont b' t' e'))

private theorem NormalMap.refl (Γ : Ctx) : NormalMap Γ Γ :=
  ⟨.refl _, fun _ b t e h => ⟨b,t,e,h⟩⟩

private theorem NormalMap.hide {Γ Δ} (h : NormalMap Γ Δ) :
    NormalMap (hideConts Γ) (hideConts Δ) := by
  refine ⟨h.eq.hide, ?_⟩
  intro i b t e hi
  exact False.elim ((hideConts_lookup.mp hi).2 b t e rfl)

private theorem NormalMap.params {Γ Δ} (h : NormalMap Γ Δ) (ps : List Ty) :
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

private theorem NormalMap.one {Γ Δ} (h : NormalMap Γ Δ) (a : Ty) :
    NormalMap (Γ.extend a) (Δ.extend a.norm) := by
  simpa only [bindParams_single, List.map_cons, List.map_nil] using h.params [a]

private theorem NormalMap.none {Γ Δ} (h : NormalMap Γ Δ) :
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

private theorem NormalMap.annotation {Γ Δ} (h : NormalMap Γ Δ) {P C a} {B : Builtins}
    (ha : Ty.Annotation P C Γ a) : Ty.Annotation P C Δ a.norm :=
  (h.eq.annotation (B := B) ha).norm


private theorem NormalMap.telAnnotation {Γ Δ} (h : NormalMap Γ Δ) {P C t} {B : Builtins}
    (ha : Ty.Annotation P C Γ (.dependentFn t)) :
    Ty.Annotation P C Δ (.dependentFn t.norm) := by
  have hx := h.eq.annotation (B := B) ha
  exact ⟨Tel.wf_norm hx.wf, Tel.sorted_norm hx.sorted, Tel.Declared.norm hx.declared⟩

private theorem NormalMap.signature {Γ Δ} (h : NormalMap Γ Δ) {P C t ks ts es} {B : Builtins}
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

private theorem admissible_norm {B C nv tps ne Q Q' ts es e}
    (h : Admissible B C nv tps ne Q Q' ts es e) :
    Admissible B C nv tps ne Q Q' (ts.map Ty.norm) (es.map Eff.norm) e :=
  h.map Ty.norm Eff.norm (satAll_norm h.types)
    (fun a ha => ⟨Ty.wf_norm (h.typeScope a ha).1,(Ty.ordinary_norm _).mpr (h.typeScope a ha).2⟩)
    (fun e he => Eff.wf_norm (h.rowScope e he)) (rowTransport_norm h.noFailRows)

private theorem methodRows_norm {C nv Q ms es} (h : MethodRowsAdmissible C nv Q ms es) :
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


private theorem NormalMap.transport {Γ Δ} (h : NormalMap Γ Δ) (Φ : List Pred) :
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

private theorem NormalMap.le {Γ Δ} (h : NormalMap Γ Δ) {P Φ a b}
    (ha : Ty.LeQ P Γ Φ a b) : Ty.LeQ P Δ Φ a.norm b.norm := by
  have hx := ha.rawBind (renEnv id) (h.transport Φ)
  simpa only [Ty.rawBind_id] using hx.norm

private theorem NormalMap.covers {Γ Δ} (_h : NormalMap Γ Δ) {Φ e f}
    (he : Eff.Covers Γ Φ e f) : Eff.Covers Δ Φ e.norm f.norm := by
  exact Eff.covers_norm_left.mpr (Eff.covers_norm_right.mpr he)

private theorem norm_return_shift (R : Option Ty) (k : Nat) :
    (R.map Ty.norm).map (Ty.shiftV k 0) = (R.map (Ty.shiftV k 0)).map Ty.norm := by
  cases R <;> simp only [Option.map_none,Option.map_some,Ty.norm_shiftV]

private theorem norm_return_poly (R : Option Ty) (k n : Nat) :
    (R.map Ty.norm).map (fun a => (shiftTypes k 0 a).shiftV n 0) =
      (R.map (fun a => (shiftTypes k 0 a).shiftV n 0)).map Ty.norm := by
  cases R <;> simp only [Option.map_none,Option.map_some,Ty.norm_shiftV,Ty.norm_shiftTypes]

private theorem norm_local_extend (L : LocalCtx) (n : Nat) :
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

private theorem norm_local_builder (L : LocalCtx) (k : BuilderKind) :
    (LocalCtx.extend (some (renameKind (shiftIndex 1 0) k)) L).map (Option.map BuilderKind.norm) =
      LocalCtx.extend (some (renameKind (shiftIndex 1 0) k.norm)) (L.map (Option.map BuilderKind.norm)) := by
  simp only [LocalCtx.extend,List.map_cons,List.map_map,Option.map_some,Option.map_map,
    Function.comp_def,renameKind_norm]

private theorem local_kind_norm {Ψ L r k} (h : LocalRef.HasKind Ψ L r k) :
    LocalRef.HasKind Ψ (L.map (Option.map BuilderKind.norm)) r k.norm := by
  induction h with
  | bound hi => exact .bound (by simp only [List.getElem?_map,hi,Option.map_some])
  | loc hi => exact (LocalRef.HasKind.loc hi).normal
  | normal h ih => simpa only [BuilderKind.norm_idem] using ih

private theorem normal_tel_bind (rest : Tel) (v : Val) :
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

private theorem NormalMap.clause {Γ Δ} (h : NormalMap Γ Δ) (sg : OpSig) (t : Ty) (e : Eff) :
    NormalMap (sg.context Γ t e) (sg.context Δ t.norm e.norm) := by
  apply ((h.shiftE sg.tparams.length).fixedMany sg.params).extend
  · simp only [OpSig.continuation,Ty.norm,Ty.norm_shiftV,Ty.norm_shiftTypes,
      Eff.norm_shiftV,Eff.norm_shiftTypes,Ty.norm_idem,Eff.norm_idem]
  · intro x y f he
    exact ⟨_,_,_,rfl⟩

private theorem NormalMap.failure {Γ Δ} (h : NormalMap Γ Δ) (E : Ty) :
    NormalMap (failureContext Γ E) (failureContext Δ E.norm) := by
  simpa only [failureContext,Ty.norm_shiftTypes] using
    ((h.shiftE 1).one (shiftTypes 1 0 E)).none

private theorem NormalMap.facts {Γ Δ} (h : NormalMap Γ Δ) {P C Φ} {B : Builtins}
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

private theorem normalized_arguments {t vs as a e}
    (h : Tel.arguments t vs = some (as,a,e)) :
    Tel.arguments t (Val.mapRangesListN RangeIx.rvar vs) = some (as.map Ty.norm,a.norm,e.norm) := by
  rw [arguments_normalize,h]
  obtain ⟨has,ha,he⟩ := Tel.arguments_normal h
  rw [has,ha,he]

private theorem unguarded_normalize (arms : List Arm) :
    unguardedPats (Arm.mapRangesListN RangeIx.rvar arms) = unguardedPats arms := by
  induction arms with
  | nil => rfl
  | cons arm arms ih =>
    cases arm with
    | mk alts guard body => cases guard <;> simp only [Arm.mapRangesListN,unguardedPats,ih]

private theorem handled_normalize (P : Program) (B : Builtins) (cs : List Clause) :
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

private theorem eff_test_norm (e : Eff) (a : Atom) : e.norm.test a = e.test a := by
  cases e; rfl

private theorem norm_singleFail (a : Ty) : (Eff.singleFail a).norm = Eff.singleFail a.norm := by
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

private theorem norm_union (e f : Eff) : (e.union f).norm = e.norm.union f.norm := by
  have ha (a : Atom) : (e.union f).norm.mem a ↔ (e.norm.union f.norm).mem a := by
    simp only [Eff.mem_norm,union_mem]
  have ht (t : Ty) : (e.union f).norm.memFail t ↔ (e.norm.union f.norm).memFail t := by
    simp only [Eff.norm_memFail,union_memFail]
  exact Eff.eq_of_sub_of_sub (Eff.norm_idem _) (Eff.norm_idem _)
    ⟨fun a => (ha a).mp,fun t => (ht t).mp⟩ ⟨fun a => (ha a).mpr,fun t => (ht t).mpr⟩

private theorem union_norm_left (e f : Eff) : e.norm.union f = e.union f := by
  have hef : Eff.Sub (e.norm.union f) (e.union f) := by
    constructor <;> intro a ha <;> simpa only [union_mem,union_memFail,Eff.mem_norm,Eff.norm_memFail] using ha
  have hfe : Eff.Sub (e.union f) (e.norm.union f) := by
    constructor <;> intro a ha <;> simpa only [union_mem,union_memFail,Eff.mem_norm,Eff.norm_memFail] using ha
  exact Eff.eq_of_sub_of_sub (Eff.norm_idem _) (Eff.norm_idem _) hef hfe

private theorem union_norm_right (e f : Eff) : e.union f.norm = e.union f := by
  have hef : Eff.Sub (e.union f.norm) (e.union f) := by
    constructor <;> intro a ha <;> simpa only [union_mem,union_memFail,Eff.mem_norm,Eff.norm_memFail] using ha
  have hfe : Eff.Sub (e.union f) (e.union f.norm) := by
    constructor <;> intro a ha <;> simpa only [union_mem,union_memFail,Eff.mem_norm,Eff.norm_memFail] using ha
  exact Eff.eq_of_sub_of_sub (Eff.norm_idem _) (Eff.norm_idem _) hef hfe

private theorem instTel_norm (t : Tel) (ts : List Ty) (es : List Eff) :
    instantiatedTel t (ts.map Ty.norm) (es.map Eff.norm) = instantiatedTel t ts es := by
  simpa only [Ty.normTys_eq_map] using instantiatedTel_norm_images t ts es

private theorem instTel_norm_nil (t : Tel) (ts : List Ty) :
    instantiatedTel t (ts.map Ty.norm) [] = instantiatedTel t ts [] := by
  simpa only [List.map_nil] using instTel_norm t ts []

private theorem kind_contents_norm (k : BuilderKind) : k.norm.contents = k.contents.norm := by
  cases k <;> rfl

private theorem kind_parameters_norm (k : BuilderKind) (op : BuilderOp) :
    op.parameters k.norm = (op.parameters k).map Ty.norm := by
  cases k <;> cases op <;> rfl

private theorem kind_result_norm (k : BuilderKind) (op : BuilderOp) :
    op.resultType k.norm = (op.resultType k).norm := by
  cases k <;> cases op <;> rfl

mutual
  private theorem value_normal {P B Ψ Q C Γ Φ v a}
      (h : HasTypeVQ P B Ψ Q C Γ Φ v a)
      (hA : Builtins.SubstitutionAssumptions P B) (hw : Ψ.WF) {Δ}
      (hm : NormalMap Γ Δ) :
      HasTypeVQ P B Ψ Q C Δ Φ (v.mapRangesN RangeIx.rvar) a.norm := by
    match h with
    | .V_Var hi ho =>
      obtain ⟨b,hb,he⟩ := hm.eq.lookup hi
      rw [he]
      exact .V_Normal (.V_Var hb ((Ty.ordinary_norm _).mp (he ▸ (Ty.ordinary_norm _).mpr ho)))
    | .V_Const (c := c) hc => exact (HasTypeVQ.V_Const hc).V_Normal
    | .V_Lam (ns := ns) (ps := ps) (r := r) (ε := e) hn hfw hs hb hd =>
      have ha : Ty.Annotation P C Δ (Ty.fn ns ps r e).norm := hm.annotation (B := B) ⟨hfw,hs,hd⟩
      simp only [Val.mapRangesN,Ty.mapRanges_rvar_fun,Ty.norm,Ty.normTys_eq_map] at ha ⊢
      refine .V_Lam (by simpa only [NamesWF,Ty.normTys_eq_map,List.length_map] using hn) ha.wf ha.sorted ?_ ha.declared
      simpa only [Val.normAnnotations,Comp.normAnnotations,Val.mapRangesN,Ty.mapRanges_rvar_fun,Comp.normAnnotations,
        List.length_map,Ty.norm_shiftV,Eff.norm_shiftV,Option.map_some,List.map_nil]
        using comp_normal hb hA hw.hide (hm.hide.params ps)
    | .V_DependentLam ha hb =>
      have hh := HasTypeVQ.V_DependentLam (hm.telAnnotation (B := B) ha)
        (telBody_normal hb hA hw.hide hm.hide)
      simpa only [Val.normAnnotations,Comp.normAnnotations,Val.mapRangesN,Tel.mapRanges_rvar,Ty.norm,Ty.norm_foldFn,
        Tel.norm_idem] using hh.V_Normal
    | .V_Closure ha hr ht =>
      exact (HasTypeVQ.V_Closure (hm.eq.annotation (B := B) ha) hr ht).V_Normal
    | .V_Fun hd hn hr ha hi =>
      have ha' := admissible_norm ha
      have hh := HasTypeVQ.V_Fun (Ψ := Ψ) (Φ := Φ) hd hn hr
        (by simpa only [hm.eq.length,Ty.normTys_eq_map] using ha') (by simpa only [Ty.normTys_eq_map] using hm.signature (B := B) hi)
      simpa only [Val.normAnnotations,Comp.normAnnotations,Val.mapRangesN,Ty.mapRanges_rvar_fun,Eff.mapRanges_rvar_fun,
        Ty.normTys_eq_map,instTel_norm,mapIx,List.map_map,Function.comp_def]
        using hh.V_Normal
    | .V_Prim hb hr hn ha hi =>
      have hh := HasTypeVQ.V_Prim (Ψ := Ψ) (Φ := Φ) hb hr hn
        (by simpa only [hm.eq.length,Ty.normTys_eq_map] using ha.norm) (hm.signature (B := B) hi)
      simpa only [Val.normAnnotations,Comp.normAnnotations,Val.mapRangesN,Ty.mapRanges_rvar_fun,Eff.mapRanges_rvar_fun,
        Ty.normTys_eq_map,instTel_norm,mapIx,List.map_map,Function.comp_def]
        using hh.V_Normal
    | .V_Op ho hn hs hi hkr =>
      have hh := HasTypeVQ.V_Op (Q := Q) (Ψ := Ψ) (Φ := Φ) ho hn (satAll_norm hs) (hm.signature (B := B) hi) hkr
      simpa only [Val.normAnnotations,Comp.normAnnotations,Val.mapRangesN,Ty.mapRanges_rvar_fun,Ty.normTys_eq_map,
        List.map_nil,instTel_norm_nil] using hh.V_Normal
    | .V_OpR ho hn hf hs hi =>
      have hh := HasTypeVQ.V_OpR (Q := Q) (Ψ := Ψ) (Φ := Φ) ho hn hf (satAll_norm hs) (hm.signature (B := B) hi)
      simpa only [Val.normAnnotations,Comp.normAnnotations,Val.mapRangesN,Ty.mapRanges_rvar_fun,Ty.normTys_eq_map,
        List.map_nil,List.map_cons,instTel_norm_nil,mapIx,List.map_map,
        Function.comp_def] using hh.V_Normal
    | .V_ExternalRef hd hf ha hi =>
      have hh := HasTypeVQ.V_ExternalRef (Q := Q) (Ψ := Ψ) (Φ := Φ) hd hf (ha.map hf Ty.norm) (hm.signature (B := B) hi)
      simpa only [Val.normAnnotations,Comp.normAnnotations,Val.mapRangesN,Ty.mapRanges_rvar_fun,Ty.normTys_eq_map,
        List.map_nil,instTel_norm_nil] using hh.V_Normal
    | .V_ExternalHandle (ts := ts) handle td hd hc hr hn ha =>
      simpa only [Val.mapRangesN,Ty.mapRanges_rvar_fun,Ty.norm,Ty.normTys_eq_map] using
        HasTypeVQ.V_ExternalHandle (ts := ts.map Ty.norm) handle td hd hc hr
          (by simpa only [List.length_map] using hn)
          (by simpa only [Ty.norm,Ty.normTys_eq_map] using hm.annotation (B := B) ha)
    | .V_PathBases hs => exact .V_PathBases hs
    | .V_ScopePattern hf hc hk => exact .V_ScopePattern hf hc hk
    | .V_Checked hk hc hr hrwf htw => exact .V_Checked hk hc hr hrwf htw
    | .V_CheckedRequest hk hc ht hg hr hm hrwf => exact .V_CheckedRequest hk hc ht hg hr hm hrwf
    | .V_CheckedAt ht hrwf => exact .V_CheckedAt ht hrwf
    | .V_AtError hs => simpa only [Val.mapRangesN,hs.errorType_eq,atErrorType,Ty.norm,Ty.normTys] using HasTypeVQ.V_AtError hs
    | .V_List hv hf hs hd =>
      exact .V_List (each_normal hv hA hw hm) (hm.annotation (B := B) ⟨hf,hs,hd⟩).wf
        (hm.annotation (B := B) ⟨hf,hs,hd⟩).sorted (hm.annotation (B := B) ⟨hf,hs,hd⟩).declared
    | .V_Map hk hv hn hs ha hb =>
      exact .V_Map (each_normal hk hA hw hm) (each_normal hv hA hw hm)
        (by simpa only [list_length] using hn) (by simpa only [Ty.norm_idem] using hs)
        (hm.annotation (B := B) ha) (hm.annotation (B := B) hb)
    | .V_Set hv hs ha =>
      exact .V_Set (each_normal hv hA hw hm) (by simpa only [Ty.norm_idem] using hs) (hm.annotation (B := B) ha)
    | .V_Dict (id := id) (ts := ts) (rs := rs) hi hs ht hk hf htarget hv ha hfit =>
      have hx := values_normal hv hA hw hm
      have he : (id.dictTys.map (Ty.subst ts [])).map Ty.norm = id.dictTys.map (Ty.subst (ts.map Ty.norm) []) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro a ha
        have he := (Ty.subst_norm_images_all a ts []).symm
        simpa only [Function.comp_def,List.map_nil,Ty.subst,Ty.substAt,substTypeAt,Ty.bind,Ty.norm_idem] using he
      rw [he] at hx
      have htarg : (id.targetAt rs).subst (ts.map Ty.norm) [] = ((id.targetAt rs).subst ts []).norm := by
        have he := Ty.subst_norm_images_all (id.targetAt rs) ts []
        simpa only [Function.comp_def,List.map_nil,Ty.subst,Ty.substAt,substTypeAt,Ty.bind,Ty.norm_idem] using he
      simpa only [Val.normAnnotations,Comp.normAnnotations,Val.mapRangesN,Ty.mapRanges_rvar_fun,mapIx_id_fun,List.map_id,Ty.norm,htarg]
        using HasTypeVQ.V_Dict hi (satAll_norm hs) (fun a ha => by
          obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
          exact hm.annotation (B := B) (ht b hb)) (by simpa only [Ty.normTys_eq_map] using hk.norm)
          hf htarget hx (by simpa only [Ty.norm,htarg] using hm.annotation (B := B) ha) hfit
    | .V_Raise ha hot hoe hk =>
      have hh := hm.annotation (B := B) ha
      simpa only [Val.normAnnotations,Comp.normAnnotations,Val.mapRangesN,Ty.mapRanges_rvar,Ty.norm,norm_singleFail,Ty.normTys_eq_map,List.map_cons,List.map_nil,Ty.norm_idem]
        using HasTypeVQ.V_Raise hh ((Ty.ordinary_norm _).mpr hot) ((Ty.ordinary_norm _).mpr hoe) hk.norm
    | .V_LocRef hl hd => exact (HasTypeVQ.V_LocRef hl (hd.context (hm.eq.declaration (B := B)))).V_Normal
    | .V_LocLazy hl hd => exact (HasTypeVQ.V_LocLazy hl (hd.context (hm.eq.declaration (B := B)))).V_Normal
    | .V_Bytes hb => exact .V_Bytes hb
    | .V_Con (cd := cd) (ts := ts) hc hn hk hf hv ha =>
      have hx := values_normal hv hA hw hm
      have he : (cd.args.map (Ty.subst ts [])).map Ty.norm = cd.args.map (Ty.subst (ts.map Ty.norm) []) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro a ha
        have he := (Ty.subst_norm_images_all a ts []).symm
        simpa only [Function.comp_def,List.map_nil,Ty.subst,Ty.substAt,substTypeAt,Ty.bind,Ty.norm_idem] using he
      rw [he] at hx
      simp only [Val.mapRangesN,Ty.mapRanges_rvar_fun,Ty.norm,Ty.normTys_eq_map]
      refine .V_Con hc (by simpa only [List.length_map,Ty.normTys_eq_map] using hn)
        (by simpa only [Ty.normTys_eq_map] using hk.norm) hf hx (by simpa only [Ty.norm,Ty.normTys_eq_map] using hm.annotation (B := B) ha)
    | .V_Super hv hc hs hd => exact .V_Super (value_normal hv hA hw hm) hc hs (hd.context (hm.eq.declaration (B := B))).norm
    | .V_Normal hv => simpa only [Ty.norm_idem] using value_normal hv hA hw hm
    | .V_Sub hv hl hf hs hd =>
      exact .V_Sub (value_normal hv hA hw hm) (hm.le hl) (hm.annotation (B := B) ⟨hf,hs,hd⟩).wf
        (hm.annotation (B := B) ⟨hf,hs,hd⟩).sorted (hm.annotation (B := B) ⟨hf,hs,hd⟩).declared
    | .V_Refine hv hs ht hp hf he hd hpd =>
      have hx := HasTypeVQ.V_Refine (value_normal hv hA hw hm) ((Ty.hasSort_norm _ _).mpr hs)
        (by simpa only [Val.toTerm?_mapRangesN] using ht)
        (Pred.Sorted.sortMap hm.eq.sortMap hp (fun _ h => (Ty.hasSort_norm _ _).mpr h)
          (fun h => (Ty.ordinary_norm _).mpr h))
        (by simpa only [hm.eq.length] using hf)
        (by simpa only [hm.eq.facts] using he.refine hm.eq.sortMap.sortTable)
        (hd.context (hm.eq.declaration (B := B))).norm
        (by simpa only [Ty.substV,Ty.bind,SubstEnv.valuesOnly,←Ty.rawSubstV_eq_rawBind,Ty.rawSubstV_id,upValues_id,predBind_id] using hpd.bind_values (hm.eq.declaration (B := B)))
      simpa only [Ty.norm,Ty.norm_idem] using hx.V_Normal

  private theorem values_normal {P B Ψ Q C Γ Φ vs as}
      (h : HasTypeVsQ P B Ψ Q C Γ Φ vs as)
      (hA : Builtins.SubstitutionAssumptions P B) (hw : Ψ.WF) {Δ} (hm : NormalMap Γ Δ) :
      HasTypeVsQ P B Ψ Q C Δ Φ (Val.mapRangesListN RangeIx.rvar vs) (as.map Ty.norm) := by
    match h with
    | .nil => exact .nil
    | .cons hv hs => exact .cons (value_normal hv hA hw hm) (values_normal hs hA hw hm)

  private theorem each_normal {P B Ψ Q C Γ Φ vs a}
      (h : HasTypeEachQ P B Ψ Q C Γ Φ vs a)
      (hA : Builtins.SubstitutionAssumptions P B) (hw : Ψ.WF) {Δ} (hm : NormalMap Γ Δ) :
      HasTypeEachQ P B Ψ Q C Δ Φ (Val.mapRangesListN RangeIx.rvar vs) a.norm := by
    match h with
    | .nil => exact .nil
    | .cons hv hs => exact .cons (value_normal hv hA hw hm) (each_normal hs hA hw hm)

  private theorem comp_normal {P B Ψ Q C Γ Φ R m a e L}
      (h : HasTypeCQ P B Ψ Q C Γ Φ R m a e L)
      (hA : Builtins.SubstitutionAssumptions P B) (hw : Ψ.WF) {Δ} (hm : NormalMap Γ Δ) :
      HasTypeCQ P B Ψ Q C Δ Φ (R.map Ty.norm) (m.mapRangesN RangeIx.rvar) a.norm e.norm
        (L.map (Option.map BuilderKind.norm)) := by
    match h with
    | .C_BuilderLet (kind := kind) ha hk hb hd =>
      have hx := comp_normal hb hA hw hm.none
      have ha' := hm.annotation (B := B) ha
      have hh := HasTypeCQ.C_BuilderLet (kind := kind.norm) (R := R.map Ty.norm)
        (by rw [kind_contents_norm]; exact ha')
        (by simpa only [kind_contents_norm,Ty.normTys_eq_map,List.map_cons,List.map_nil] using hk.norm)
        (by simpa only [norm_return_shift,Ty.norm_shiftV,Eff.norm_shiftV,norm_local_builder] using hx)
        (hd.context (hm.eq.declaration (B := B))).norm
      simpa only [Comp.normAnnotations,Comp.mapRangesN,BuilderKind.mapRangesN_rvar] using hh
    | .C_BuilderOp (kind := kind) (op := op) (ref := ref) (args := args) ha hk hr hv =>
      have hh := HasTypeCQ.C_BuilderOp (kind := kind.norm) (R := R.map Ty.norm)
        (by rw [kind_contents_norm]; exact hm.annotation (B := B) ha)
        (by simpa only [kind_contents_norm,Ty.normTys_eq_map,List.map_cons,List.map_nil] using hk.norm)
        (local_kind_norm hr) (by simpa only [kind_parameters_norm] using values_normal hv hA hw hm)
      simpa only [Comp.normAnnotations,Comp.mapRangesN,BuilderKind.mapRangesN_rvar,
        kind_result_norm,Eff.empty,Eff.norm,Ty.normTys,Order.sortUnique] using hh
    | .C_Return hv => exact .C_Return (value_normal hv hA hw hm)
    | .C_Let (a := x) hb hn hd =>
      exact .C_Let (comp_normal hb hA hw hm)
        (by simpa only [norm_return_shift,Ty.norm_shiftV,Eff.norm_shiftV,norm_local_extend]
          using comp_normal hn hA hw (hm.one x)) (hd.context (hm.eq.declaration (B := B))).norm
    | .C_App hv hs =>
      exact .C_App (value_normal hv hA hw hm) (by simpa only [Ty.normTys_eq_map] using values_normal hs hA hw hm)
    | .C_DependentApp (t := t) hv hs =>
      simpa only [Comp.mapRangesN,Ty.norm_idem,Eff.norm_idem,Ty.norm,Tel.norm_idem] using
        HasTypeCQ.C_DependentAppNorm (t := t.norm) (R := R.map Ty.norm) (Δ := L.map (Option.map BuilderKind.norm))
          (by simpa only [Ty.norm,Tel.norm_idem] using value_normal hv hA hw hm) (telArgs_normal hs hA hw hm)
    | .C_If hv ht hb hn =>
      exact .C_If (value_normal hv hA hw hm)
        (by simpa only [Val.toTerm?_mapRangesN] using ht)
        (comp_normal hb hA hw hm) (comp_normal hn hA hw hm)
    | .C_Match hv ho hs hd hex =>
      exact .C_Match (value_normal hv hA hw hm)
        (fun t ht => ⟨by simpa only [Val.toTerm?_mapRangesN] using (ho t ht).1,
          by obtain ⟨s,hs⟩ := (ho t ht).2; exact ⟨s,by simpa only [renEnv,id_eq,termBind_id] using Term.hasSort_termBind hs _ (hm.transport Φ).values (hm.transport Φ).references⟩⟩)
        (arms_normal hs hA hw hm) (hd.context (hm.eq.declaration (B := B))).norm
        (by rw [unguarded_normalize]; simpa only [substTyValues_var] using hex.subst_values Val.var)
    | .C_Lazy hb ha => exact .C_Lazy (comp_normal hb hA hw.hide hm.hide) (hm.annotation (B := B) ha)
    | .C_Escape hv ha => exact .C_Escape (value_normal hv hA hw hm) (hm.annotation (B := B) ha)
    | .C_Use hv hr hb he =>
      exact .C_Use (value_normal hv hA hw hm) hr (comp_normal hb hA hw hm)
        (by simpa only [eff_test_norm] using he)
    | .C_Handle hb he hs =>
      exact .C_Handle (comp_normal hb hA hw hm)
        (by simpa only [handled_normalize,Eff.sub_norm_left,union_norm_left] using he) (clauses_normal hs hA hw hm)
    | .C_Handle_Fail hb he hf hs =>
      simpa only [Comp.mapRangesN,norm_union] using HasTypeCQ.C_Handle_Fail
        (comp_normal hb hA hw hm) (by simpa only [Eff.sub_norm_left,union_norm_right,Eff.singleFail,Ty.norm_idem] using he) hf.norm (failure_normal hs hA hw hm)
    | .C_Resume (b := b) (t := t) (ε := e) (i := i) hi hv hd =>
      obtain ⟨b',t',e',hi'⟩ := hm.cont i b t e hi
      obtain ⟨other,ho,hn⟩ := hm.eq.lookup hi
      rw [hi'] at ho
      cases ho
      obtain ⟨hb,ht,he⟩ := Ty.cont.inj hn
      have hh := HasTypeCQ.C_ResumeNorm (R := R.map Ty.norm)
        (Δ := L.map (Option.map BuilderKind.norm)) hi'
        (hb ▸ value_normal hv hA hw hm) (ht ▸ (hd.context (hm.eq.declaration (B := B))).norm)
      simpa only [Comp.mapRangesN,Val.mapRangesN,←ht,←he] using hh
    | .C_ResumeNorm (b := b) (t := t) (ε := e) (i := i) hi hv hd =>
      obtain ⟨b',t',e',hi'⟩ := hm.cont i b t e hi
      obtain ⟨other,ho,hn⟩ := hm.eq.lookup hi
      rw [hi'] at ho
      cases ho
      obtain ⟨hb,ht,he⟩ := Ty.cont.inj hn
      have hh := HasTypeCQ.C_ResumeNorm (R := R.map Ty.norm)
        (Δ := L.map (Option.map BuilderKind.norm)) hi'
        (by simpa only [Ty.norm_idem,←hb] using value_normal hv hA hw hm)
        (by simpa only [←ht] using hd.context (hm.eq.declaration (B := B)))
      simpa only [Comp.mapRangesN,Val.mapRangesN,←ht,←he,Ty.norm_idem,Eff.norm_idem] using hh
    | .C_ResumeL hl hv hd =>
      exact .C_ResumeLNorm hl (by simp only [Option.map_map,Function.comp_def,Ty.norm_idem]) (value_normal hv hA hw hm)
        (hd.context (hm.eq.declaration (B := B))).norm
    | .C_ResumeLNorm hl hr hv hd =>
      simpa only [Comp.mapRangesN,Val.mapRangesN,Ty.norm_idem,Eff.norm_idem,Option.map_map,Function.comp_def] using
        HasTypeCQ.C_ResumeLNorm (Δ := L.map (Option.map BuilderKind.norm)) hl
          (by simpa only [Option.map_map,Function.comp_def,Ty.norm_idem] using hr)
          (by simpa only [Ty.norm_idem] using value_normal hv hA hw hm)
          (hd.context (hm.eq.declaration (B := B)))
    | .C_Normal hb => simpa only [Ty.norm_idem] using comp_normal hb hA hw hm
    | .C_Meth (ms := ms) (ss := ss) (τ := tau) hv hc hms hn hs hi hr ha hvs hann hkr =>
      have hv' := value_normal hv hA hw hm
      have hi' := hm.signature (B := B) hi
      simp only [List.map_append,List.map_cons,List.map_nil] at hi'
      have hh := HasTypeCQ.C_Meth (Δ := L.map (Option.map BuilderKind.norm)) (R := R.map Ty.norm) hv' hc hms hn (satAll_norm hs) hi'
        (by simpa only [hm.eq.length] using methodRows_norm hr)
        (by
          rw [show ss.map Ty.norm ++ [tau.norm] = (ss ++ [tau]).map Ty.norm from
            (by simp only [List.map_append,List.map_cons,List.map_nil]),instTel_norm]
          exact normalized_arguments ha) (values_normal hvs hA hw hm) (hm.annotation (B := B) hann) hkr
      simpa only [Comp.normAnnotations,Comp.mapRangesN,Ty.mapRanges_rvar_fun,Eff.mapRanges_rvar_fun,
        List.map_nil] using hh
    | .C_MethR (ms := ms) (ss := ss) (τ := tau) hv hc hms hn hs hi hr ha hvs hann hf =>
      have hi' := hm.signature (B := B) hi
      simp only [List.map_append,List.map_cons,List.map_nil] at hi'
      have hh := HasTypeCQ.C_MethR (Δ := L.map (Option.map BuilderKind.norm)) (R := R.map Ty.norm) (value_normal hv hA hw hm) hc hms hn
        (satAll_norm hs) hi' (by simpa only [hm.eq.length] using methodRows_norm hr)
        (by
          rw [show ss.map Ty.norm ++ [tau.norm] = (ss ++ [tau]).map Ty.norm from
            (by simp only [List.map_append,List.map_cons,List.map_nil]),instTel_norm]
          exact normalized_arguments ha) (values_normal hvs hA hw hm) (hm.annotation (B := B) hann) hf
      simpa only [Comp.normAnnotations,Comp.mapRangesN,Ty.mapRanges_rvar_fun,Eff.mapRanges_rvar_fun,
        List.map_cons,mapIx,List.map_map,Function.comp_def] using hh
    | .C_External (ts := ts) hd hf ha hs =>
      have hh := HasTypeCQ.C_External (R := R.map Ty.norm) (Δ := L.map (Option.map BuilderKind.norm))
        hd hf (ha.map hf Ty.norm) (by
          have hx := telArgs_normal hs hA hw hm
          change HasTypeTelArgsQ P B Ψ Q C Δ Φ _ (instantiatedTel _ (ts.map Ty.norm) []) _ _
          rw [instTel_norm_nil]
          simpa only [instantiatedTel,typeEnv,Tel.bind,Tel.norm_idem] using hx)
      simpa only [Comp.mapRangesN,Ty.mapRanges_rvar_fun] using hh
    | .C_IssuePathBases b sg hs hk he hp hr hf => exact .C_IssuePathBases b sg hs hk he hp hr hf
    | .C_CheckAt (bases := bases) (shape := shape) ha =>
      have hh := HasTypeCQ.C_CheckAt (R := R.map Ty.norm) (Δ := L.map (Option.map BuilderKind.norm))
        (atCall_normal ha hA hw hm)
      cases ha with
      | mk hs hk hb hp ht hv hi hr | text hs hk hb hp ht hv hi hr =>
        have herr : shape.errorType.norm = shape.errorType := by rw [hs.errorType_eq]; rfl
        cases bases <;> simpa only [Comp.mapRangesN,Ty.norm,Ty.normTys,herr,
          Ty.mapRanges_rvar,Val.normAnnotations,Option.map_some,Option.map_none,mapIx_id,
          Eff.empty,Eff.norm,Order.sortUnique] using hh
    | .C_Sub hb hl he hf hs hd =>
      exact .C_Sub (comp_normal hb hA hw hm) (hm.le hl) (hm.covers he)
        (hm.annotation (B := B) ⟨hf,hs,hd⟩).wf (hm.annotation (B := B) ⟨hf,hs,hd⟩).sorted
        (hm.annotation (B := B) ⟨hf,hs,hd⟩).declared
    | .C_Eff hb he => exact .C_Eff (comp_normal hb hA hw hm) (hm.covers he)

  private theorem telArgs_normal {P B Ψ Q C Γ Φ vs t a e}
      (h : HasTypeTelArgsQ P B Ψ Q C Γ Φ vs t a e)
      (hA : Builtins.SubstitutionAssumptions P B) (hw : Ψ.WF) {Δ} (hm : NormalMap Γ Δ) :
      HasTypeTelArgsQ P B Ψ Q C Δ Φ (Val.mapRangesListN RangeIx.rvar vs) t.norm a.norm e.norm := by
    match h with
    | .done ha => exact .done (hm.telAnnotation (B := B) ha)
    | .param ha hv hs =>
      apply HasTypeTelArgsQ.param (hm.annotation (B := B) ha) (value_normal hv hA hw hm)
      rw [normal_tel_bind]
      simpa only [Tel.norm_idem,Tel.bind] using telArgs_normal hs hA hw hm

  private theorem telBody_normal {P B Ψ Q C Γ Φ t body}
      (h : TelBodyTy P B Ψ Q C Γ Φ t body)
      (hA : Builtins.SubstitutionAssumptions P B) (hw : Ψ.WF) {Δ} (hm : NormalMap Γ Δ) :
      TelBodyTy P B Ψ Q C Δ Φ t.norm (body.mapRangesN RangeIx.rvar) := by
    match h with
    | .done hb => exact .done (comp_normal hb hA hw hm)
    | .param (a := a) hb => exact .param (telBody_normal hb hA hw (hm.one a))

  private theorem arms_normal {P B Ψ Q C Γ Φ R obs arms a b e L}
      (h : HasTypeArmsQ P B Ψ Q C Γ Φ R obs arms a b e L)
      (hA : Builtins.SubstitutionAssumptions P B) (hw : Ψ.WF) {Δ} (hm : NormalMap Γ Δ) :
      HasTypeArmsQ P B Ψ Q C Δ Φ (R.map Ty.norm) obs (Arm.mapRangesListN RangeIx.rvar arms)
        a.norm b.norm e.norm (L.map (Option.map BuilderKind.norm)) := by
    match h with
    | .nil ha => exact .nil (hm.annotation (B := B) ha)
    | .plain (δ := delta) (alts := alts) hp hl hf hx hb hs =>
      have hp' : AltsTy P alts a.norm (delta.map Ty.norm) := by
        simpa only [substTyValues_identity] using hp.subst_values Val.var
      refine .plain hp' (by simpa only [List.length_map] using hl)
        (by simpa only [List.length_map] using (hm.params delta).facts (B := B) hf)
        (hm.facts (B := B) hx) ?_ (arms_normal hs hA hw hm)
      simpa only [List.length_map,norm_return_shift,Ty.norm_shiftV,Eff.norm_shiftV,norm_local_extend]
        using comp_normal hb hA hw (hm.params delta)
    | .guarded (δ := delta) (alts := alts) hp hl hf hx ha hg hb hs =>
      have hp' : AltsTy P alts a.norm (delta.map Ty.norm) := by
        simpa only [substTyValues_identity] using hp.subst_values Val.var
      refine .guarded hp' (by simpa only [List.length_map] using hl)
        (by simpa only [List.length_map] using (hm.params delta).facts (B := B) hf)
        (hm.facts (B := B) hx)
        ((hm.params delta).hide.eq.annotation (B := B) ha) ?_ ?_ (arms_normal hs hA hw hm)
      · have hh := comp_normal hg hA hw (hm.params delta).hide
        have hann := (hm.params delta).hide.eq.annotation (B := B) ha
        exact .C_Sub (by simpa only [List.length_map,norm_local_extend,Option.map_none,Eff.empty,Eff.norm,Ty.normTys,Order.sortUnique] using hh)
          (.convert (Ty.norm_idem _)) (.refl _ _ _) hann.wf hann.sorted hann.declared
      · simpa only [List.length_map,norm_return_shift,Ty.norm_shiftV,Eff.norm_shiftV,norm_local_extend]
          using comp_normal hb hA hw (hm.params delta)

  private theorem clauses_normal {P B Ψ Q C Γ Φ R eb cs t e L}
      (h : HasTypeClausesQ P B Ψ Q C Γ Φ R eb cs t e L)
      (hA : Builtins.SubstitutionAssumptions P B) (hw : Ψ.WF) {Δ} (hm : NormalMap Γ Δ) :
      HasTypeClausesQ P B Ψ Q C Δ Φ (R.map Ty.norm) eb.norm (Clause.mapRangesListN RangeIx.rvar cs)
        t.norm e.norm (L.map (Option.map BuilderKind.norm)) := by
    match h with
    | .nil => exact .nil
    | .cons (sg := sg) hc hn hN hK hf hb hs =>
      refine .cons (by simpa only [substEffValues_var] using hc.subst_values Val.var) hn hN hK hf ?_ (clauses_normal hs hA hw hm)
      simpa only [Clause.mapRangesListN,liftRanges_rvar,norm_return_poly,Ty.norm_shiftV,
        Ty.norm_shiftTypes,Eff.norm_shiftV,Eff.norm_shiftTypes,List.map_nil]
        using comp_normal hb hA hw.hide (hm.clause sg t e)
    | .consRanges (od := od) hd hl hn hN hK hf hb hs =>
      refine .consRanges hd hl hn hN hK hf ?_ (clauses_normal hs hA hw hm)
      intro us hu
      simpa only [Clause.mapRangesListN,liftRanges_rvar,norm_return_poly,Ty.norm_shiftV,
        Ty.norm_shiftTypes,Eff.norm_shiftV,Eff.norm_shiftTypes,List.map_nil,
        Comp.mapRangesN_rvar_instR]
        using comp_normal (hb us hu) hA hw.hide (hm.clause (od.sigR us) t e)

  private theorem failure_normal {P B Ψ Q C Γ Φ E R cs t e L}
      (h : HasFailureClause P B Ψ Q C Γ Φ E R cs t e L)
      (hA : Builtins.SubstitutionAssumptions P B) (hw : Ψ.WF) {Δ} (hm : NormalMap Γ Δ) :
      HasFailureClause P B Ψ Q C Δ Φ E.norm (R.map Ty.norm) (Clause.mapRangesListN RangeIx.rvar cs)
        t.norm e.norm (L.map (Option.map BuilderKind.norm)) := by
    match h with
    | .one ha ht he hb =>
      simp only [Clause.mapRangesListN,Ty.mapRanges_rvar]
      refine .one (hm.annotation (B := B) ha) (hm.annotation (B := B) ht) ?_ ?_
      · intro e he'
        simp only [List.mem_cons] at he'
        rcases he' with rfl | he'
        · exact hm.annotation (B := B) (he _ (by simp))
        · cases he'
      · simpa only [Clause.mapRangesListN,Ty.mapRanges_rvar,norm_return_poly,Ty.norm_shiftV,
          Ty.norm_shiftTypes,Eff.norm_shiftV,Eff.norm_shiftTypes,List.map_nil]
          using comp_normal hb hA hw.hide (hm.failure E)

  private theorem atCall_normal {P B Ψ Q C Γ Φ kind name shape bases pattern input index}
      (h : AtCallAdmissible P B Ψ Q C Γ Φ kind name shape bases pattern input index)
      (hA : Builtins.SubstitutionAssumptions P B) (hw : Ψ.WF) {Δ} (hm : NormalMap Γ Δ) :
      AtCallAdmissible P B Ψ Q C Δ Φ kind name shape (bases.map Val.normAnnotations)
        (pattern.mapRangesN RangeIx.rvar) (input.mapRangesN RangeIx.rvar) index := by
    match h with
    | .mk hs hk hb hp ht hv hi hr =>
      refine .mk hs hk ?_ (value_normal hp hA hw hm) ht ?_ hi hr
      · intro v he
        obtain ⟨b,hb',rfl⟩ := Option.map_eq_some_iff.mp he
        exact value_normal (hb b hb') hA hw hm
      · simpa only [Ty.norm_idem] using value_normal hv hA hw hm
    | .text hs hk hb hp ht hv hi hr =>
      refine .text hs hk ?_ (value_normal hp hA hw hm) ht ?_ hi hr
      · intro v he
        obtain ⟨b,hb',rfl⟩ := Option.map_eq_some_iff.mp he
        exact value_normal (hb b hb') hA hw hm
      · simpa only [Ty.norm_idem] using value_normal hv hA hw hm
end


/-- 公開の値の補題では、元の型を保つ。通常変数と継続の型は正規化だけから戻さない。 -/
private theorem value_exact {P B Ψ Q C Γ Φ v a}
    (h : HasTypeVQ P B Ψ Q C Γ Φ v a)
    (hA : Builtins.SubstitutionAssumptions P B) (hw : Ψ.WF) :
    HasTypeVQ P B Ψ Q C Γ Φ (v.mapRangesN RangeIx.rvar) a := by
  have hn := value_normal h hA hw (NormalMap.refl Γ)
  match h, hn with
  | .V_Var hi ho, hn => exact .V_Var hi ho
  | .V_Const hc, hn => exact .V_Const hc
  | .V_Lam hnames hf hs hb hd, hn => exact hn.convert (Ty.norm_idem _) ⟨hf,hs,hd⟩
  | .V_DependentLam ha hb, hn => exact hn.convert (Ty.norm_idem _) ha
  | .V_Closure ha hr ht, hn => exact .V_Closure ha hr ht
  | .V_Fun hd hnames hr ha hi, hn => exact hn.convert (Ty.norm_idem _) hi.result
  | .V_Prim hb hr hnames ha hi, hn => exact hn.convert (Ty.norm_idem _) hi.result
  | .V_Op ho hnames hs hi hkr, hn => exact hn.convert (Ty.norm_idem _) hi.result
  | .V_OpR ho hnames hf hs hi, hn => exact hn.convert (Ty.norm_idem _) hi.result
  | .V_ExternalRef hd hf ha hi, hn => exact hn.convert (Ty.norm_idem _) hi.result
  | .V_ExternalHandle handle td hd hc hr hlen ha, hn => exact hn.convert (Ty.norm_idem _) ha
  | .V_PathBases hs, hn => exact .V_PathBases hs
  | .V_ScopePattern hf hc hk, hn => exact .V_ScopePattern hf hc hk
  | .V_Checked hk hc hr hrwf htw, hn => exact .V_Checked hk hc hr hrwf htw
  | .V_CheckedRequest hk hc ht hg hr hm hrwf, hn => exact .V_CheckedRequest hk hc ht hg hr hm hrwf
  | .V_CheckedAt ht hrwf, hn => exact .V_CheckedAt ht hrwf
  | .V_AtError hs, hn => exact .V_AtError hs
  | .V_Map hk hv hlen hs ha hb, hn =>
    exact hn.convert (Ty.norm_idem _) ⟨⟨ha.wf,hb.wf⟩,⟨ha.sorted,hb.sorted⟩,⟨ha.declared,hb.declared⟩⟩
  | .V_Set hv hs ha, hn => exact hn.convert (Ty.norm_idem _) ⟨ha.wf,ha.sorted,ha.declared⟩
  | .V_Dict hi hs ht hk hf htarget hv ha _, hn => exact hn.convert (Ty.norm_idem _) ha
  | .V_Raise ha hot hoe hk, hn => exact hn.convert (Ty.norm_idem _) ha
  | .V_LocRef hl hd, hn => exact .V_LocRef hl hd
  | .V_LocLazy hl hd, hn => exact .V_LocLazy hl hd
  | .V_Bytes hb, hn => exact .V_Bytes hb
  | .V_Con hc hlen hk hf hv ha, hn => exact hn.convert (Ty.norm_idem _) ha
  | .V_Super hv hc hs hd, hn => exact .V_Super (value_exact hv hA hw) hc hs hd
  | .V_List hv hf hs hd, hn => exact hn.convert (Ty.norm_idem _) ⟨hf,hs,hd⟩
  | .V_Sub hv hl hf hs hd, hn => exact .V_Sub (value_exact hv hA hw) hl hf hs hd
  | .V_Normal hv, hn => exact .V_Normal (value_exact hv hA hw)
  | .V_Refine hv hs ht hp hf he hd hpd, hn =>
    exact .V_Refine (value_exact hv hA hw) hs (by simpa only [Val.toTerm?_mapRangesN] using ht)
      hp hf he hd hpd
termination_by structural h

private theorem values_exact {P B Ψ Q C Γ Φ vs as}
    (h : HasTypeVsQ P B Ψ Q C Γ Φ vs as)
    (hA : Builtins.SubstitutionAssumptions P B) (hw : Ψ.WF) :
    HasTypeVsQ P B Ψ Q C Γ Φ (Val.mapRangesListN RangeIx.rvar vs) as := by
  match h with
  | .nil => exact .nil
  | .cons hv hs => exact .cons (value_exact hv hA hw) (values_exact hs hA hw)

private theorem each_exact {P B Ψ Q C Γ Φ vs a}
    (h : HasTypeEachQ P B Ψ Q C Γ Φ vs a)
    (hA : Builtins.SubstitutionAssumptions P B) (hw : Ψ.WF) :
    HasTypeEachQ P B Ψ Q C Γ Φ (Val.mapRangesListN RangeIx.rvar vs) a := by
  match h with
  | .nil => exact .nil
  | .cons hv hs => exact .cons (value_exact hv hA hw) (each_exact hs hA hw)

private theorem values_types_normal {P B Ψ Q C Γ Φ vs as}
    (h : HasTypeVsQ P B Ψ Q C Γ Φ vs as) :
    HasTypeVsQ P B Ψ Q C Γ Φ vs (as.map Ty.norm) := by
  match h with
  | .nil => exact .nil
  | .cons hv hs => exact .cons hv.V_Normal (values_types_normal hs)

private theorem upSubst_identity (n : Nat) : upSubst n Val.var = Val.var := by
  funext i
  unfold upSubst
  split
  · rfl
  · simp only [Val.rename]
    congr 1
    omega

private theorem upLocal_identity (n : Nat) : upLocalSubst n LocalRef.bound = LocalRef.bound := by
  funext i
  unfold upLocalSubst
  split
  · rfl
  · simp only [LocalRef.rename]
    congr 1
    omega

private theorem local_identity (Ψ : StoreTy) (L : LocalCtx) :
    LocalSubstOk Ψ L Val.var LocalRef.bound L := by
  intro i k hi
  rw [substKind_var]
  exact (LocalRef.HasKind.bound hi).normal

private theorem local_many {Ψ L L'} (h : LocalSubstOk Ψ L Val.var LocalRef.bound L')
    (hw : Ψ.WF) (n : Nat) :
    LocalSubstOk Ψ (localExtend n L) Val.var LocalRef.bound (localExtend n L') := by
  induction n with
  | zero => exact h
  | succ n ih =>
    simpa only [localExtend,Option.map_none,upSubst_identity,upLocal_identity]
      using ih.extend hw none

private theorem local_builder {Ψ L L'} (h : LocalSubstOk Ψ L Val.var LocalRef.bound L')
    (hw : Ψ.WF) (k : BuilderKind) :
    LocalSubstOk Ψ (LocalCtx.extend (some (renameKind (shiftIndex 1 0) k)) L)
      Val.var LocalRef.bound (LocalCtx.extend (some (renameKind (shiftIndex 1 0) k.norm)) L') := by
  simpa only [Option.map_some,substKind_var,upSubst_identity,upLocal_identity]
    using h.extend hw (some k)

private theorem local_apply {Ψ L L' r k} (h : LocalSubstOk Ψ L Val.var LocalRef.bound L')
    (hw : Ψ.WF) (hr : LocalRef.HasKind Ψ L r k) : LocalRef.HasKind Ψ L' r k.norm := by
  have ht := hr.subst hw h
  cases r <;> simpa only [LocalRef.subst,substKind_var] using ht

private theorem failure_body_context {P B Ψ Q C Γ Φ E R m a e L}
    (ha : Ty.Annotation P C Γ E)
    (h : HasTypeCQ P B Ψ Q (TypeCtx.valueParam::C) (failureContext Γ E) (liftMany 2 Φ) R m a e L)
    (hA : Builtins.SubstitutionAssumptions P B) (hw : Ψ.WF) :
    HasTypeCQ P B Ψ Q (TypeCtx.valueParam::C) (failureContext Γ E.norm) (liftMany 2 Φ) R m a e L := by
  have hE : Ty.Annotation P (TypeCtx.valueParam::C) (Γ.shiftE 1) (shiftTypes 1 0 E) := by
    apply (TypeCtxMap.shiftEAt Γ 1 0).annotation (by simp) ha
    simpa only [shiftIndex_add,List.singleton_append,List.length_cons,List.length_nil] using
      TypeParamRenaming.prefix C [TypeCtx.valueParam]
  have hn := Ctx.Narrows.underNone (Ctx.Narrows.here (Φ := Φ)
    (Ty.LeQ.convert (Ty.norm_idem _)) hE.norm.wf hE.wf hE.sorted hE.declared)
  have heq : liftMany 2 Φ = (Φ.map Pred.lift).map Pred.lift := rfl
  have hm : Ctx.Narrows P (TypeCtx.valueParam::C)
      (failureContext Γ E) (liftMany 2 Φ) (failureContext Γ E.norm) (liftMany 2 Φ) := by
    simpa only [failureContext,Ty.norm_shiftTypes,heq] using hn
  exact h.narrow hA.toValueAssumptions hw hm

private theorem builder_result_annotation {P C Γ k} (ha : Ty.Annotation P C Γ k.contents)
    (op : BuilderOp) : Ty.Annotation P C Γ (op.resultType k) := by
  cases op with
  | copy => exact ha
  | length | append | appendAll => exact ⟨trivial,trivial,trivial⟩

mutual
  private theorem comp_exact {P B Ψ Q C Γ Φ R m a e L}
      (h : HasTypeCQ P B Ψ Q C Γ Φ R m a e L)
      (hA : Builtins.SubstitutionAssumptions P B) (hw : Ψ.WF) {L'}
      (hL : LocalSubstOk Ψ L Val.var LocalRef.bound L') :
      HasTypeCQ P B Ψ Q C Γ Φ R (m.mapRangesN RangeIx.rvar) a e L' := by
    match h with
    | .C_BuilderLet (kind := kind) ha hk hb hd =>
      simp only [Comp.mapRangesN,BuilderKind.mapRangesN_rvar]
      exact .C_BuilderLet (by rw [kind_contents_norm]; exact ha.norm)
        (by simpa only [kind_contents_norm,Ty.normTys_eq_map,List.map_cons,List.map_nil] using hk.norm)
        (comp_exact hb hA hw (local_builder hL hw kind)) hd
    | .C_BuilderOp (kind := kind) (op := op) (ref := ref) (args := args) ha hk hr hv =>
      have hh := HasTypeCQ.C_BuilderOp (kind := kind.norm) (R := R) (Δ := L')
        (by rw [kind_contents_norm]; exact ha.norm)
        (by simpa only [kind_contents_norm,Ty.normTys_eq_map,List.map_cons,List.map_nil] using hk.norm)
        (local_apply hL hw hr) (by rw [kind_parameters_norm]; exact values_types_normal (values_exact hv hA hw))
      have hann := builder_result_annotation ha op
      have ht : HasTypeCQ P B Ψ Q C Γ Φ R
          (.builderOp kind.norm op ref (Val.mapRangesListN RangeIx.rvar args)) (op.resultType kind).norm Eff.empty L' := by
        simpa only [kind_result_norm] using hh
      simpa only [Comp.mapRangesN,BuilderKind.mapRangesN_rvar] using ht.convert (Ty.norm_idem _) hann
    | .C_Return hv => exact .C_Return (value_exact hv hA hw)
    | .C_Let hb hn hd =>
      exact .C_Let (comp_exact hb hA hw hL)
        (comp_exact hn hA hw (local_many hL hw 1)) hd
    | .C_App hv hs => exact .C_App (value_exact hv hA hw) (values_exact hs hA hw)
    | .C_DependentApp hv hs => exact .C_DependentApp (value_exact hv hA hw) (telArgs_exact hs hA hw)
    | .C_If hv ht hb hn =>
      exact .C_If (value_exact hv hA hw) (by simpa only [Val.toTerm?_mapRangesN] using ht)
        (comp_exact hb hA hw hL) (comp_exact hn hA hw hL)
    | .C_Match hv ho hs hd hex =>
      exact .C_Match (value_exact hv hA hw)
        (fun t ht => ⟨by simpa only [Val.toTerm?_mapRangesN] using (ho t ht).1,(ho t ht).2⟩)
        (arms_exact hs hA hw hL) hd (by simpa only [unguarded_normalize] using hex)
    | .C_Lazy hb ha => exact .C_Lazy (comp_exact hb hA hw.hide (local_identity _ _)) ha
    | .C_Escape hv ha => exact .C_Escape (value_exact hv hA hw) ha
    | .C_Use hv hr hb he => exact .C_Use (value_exact hv hA hw) hr (comp_exact hb hA hw hL) he
    | .C_Handle hb he hs =>
      exact .C_Handle (comp_exact hb hA hw hL) (by simpa only [handled_normalize] using he)
        (clauses_exact hs hA hw hL)
    | .C_Handle_Fail hb he hf hs =>
      exact .C_Handle_Fail (comp_exact hb hA hw hL)
        (by simpa only [Eff.singleFail,Ty.norm_idem] using he) hf (failure_exact hs hA hw hL)
    | .C_Resume hi hv hd => exact .C_Resume hi (value_exact hv hA hw) hd
    | .C_ResumeL hl hv hd => exact .C_ResumeL hl (value_exact hv hA hw) hd
    | .C_ResumeNorm hi hv hd => exact .C_ResumeNorm hi (value_exact hv hA hw) hd
    | .C_ResumeLNorm hl hr hv hd => exact .C_ResumeLNorm hl hr (value_exact hv hA hw) hd
    | .C_Normal hb => exact .C_Normal (comp_exact hb hA hw hL)
    | .C_Meth (ss := ss) (τ := tau) hv hc hms hn hs hi hr ha hvs hann hkr =>
      have hi' := hi.norm_images
      simp only [Ty.normTys_eq_map,List.map_append,List.map_cons,List.map_nil] at hi'
      have hh := HasTypeCQ.C_Meth (Δ := L') (R := R) (value_normal hv hA hw (.refl Γ))
        hc hms hn (satAll_norm hs) hi' (methodRows_norm hr)
        (by
          rw [show ss.map Ty.norm ++ [tau.norm] = (ss ++ [tau]).map Ty.norm from
            (by simp only [List.map_append,List.map_cons,List.map_nil]),instTel_norm]
          exact normalized_arguments ha)
        (values_normal hvs hA hw (.refl Γ)) hann.norm hkr
      obtain ⟨_,hat,hae⟩ := Tel.arguments_normal ha
      simpa only [Comp.mapRangesN,Ty.mapRanges_rvar_fun,Eff.mapRanges_rvar_fun,List.map_nil,hat,hae] using hh
    | .C_MethR (ss := ss) (τ := tau) hv hc hms hn hs hi hr ha hvs hann hf =>
      have hi' := hi.norm_images
      simp only [Ty.normTys_eq_map,List.map_append,List.map_cons,List.map_nil] at hi'
      have hh := HasTypeCQ.C_MethR (Δ := L') (R := R) (value_normal hv hA hw (.refl Γ))
        hc hms hn (satAll_norm hs) hi' (methodRows_norm hr)
        (by
          rw [show ss.map Ty.norm ++ [tau.norm] = (ss ++ [tau]).map Ty.norm from
            (by simp only [List.map_append,List.map_cons,List.map_nil]),instTel_norm]
          exact normalized_arguments ha)
        (values_normal hvs hA hw (.refl Γ)) hann.norm hf
      obtain ⟨_,hat,hae⟩ := Tel.arguments_normal ha
      simpa only [Comp.mapRangesN,Ty.mapRanges_rvar_fun,Eff.mapRanges_rvar_fun,List.map_cons,mapIx,
        List.map_map,Function.comp_def,hat,hae] using hh
    | .C_External (ts := ts) hd hf ha hs =>
      have hh := HasTypeCQ.C_External (Δ := L') (R := R) hd hf (ha.map hf Ty.norm) (by
        change HasTypeTelArgsQ P B Ψ Q C Γ Φ _ (instantiatedTel _ (ts.map Ty.norm) []) _ _
        rw [instTel_norm_nil]
        exact telArgs_exact hs hA hw)
      simpa only [Comp.mapRangesN,Ty.mapRanges_rvar_fun] using hh
    | .C_IssuePathBases b sg hs hk he hp hr hf => exact .C_IssuePathBases b sg hs hk he hp hr hf
    | .C_CheckAt (shape := shape) (bases := bases) ha =>
      have hh := HasTypeCQ.C_CheckAt (R := R) (Δ := L') (atCall_exact ha hA hw)
      cases ha with
      | mk hs hk hb hp ht hv hi hr | text hs hk hb hp ht hv hi hr =>
        have herr : shape.errorType.norm = shape.errorType := by rw [hs.errorType_eq]; rfl
        cases bases <;> simpa only [Comp.mapRangesN,Ty.mapRanges_rvar,herr,Val.normAnnotations,
          Option.map_some,Option.map_none,mapIx_id] using hh
    | .C_Sub hb hl he hf hs hd => exact .C_Sub (comp_exact hb hA hw hL) hl he hf hs hd
    | .C_Eff hb he => exact .C_Eff (comp_exact hb hA hw hL) he

  private theorem telArgs_exact {P B Ψ Q C Γ Φ vs t a e}
      (h : HasTypeTelArgsQ P B Ψ Q C Γ Φ vs t a e)
      (hA : Builtins.SubstitutionAssumptions P B) (hw : Ψ.WF) :
      HasTypeTelArgsQ P B Ψ Q C Γ Φ (Val.mapRangesListN RangeIx.rvar vs) t a e := by
    match h with
    | .done ha => exact .done ha
    | .param (v := v) ha hv hs =>
      refine .param ha (value_exact hv hA hw) ?_
      have he : Tel.argumentsEnv (v.mapRangesN RangeIx.rvar) = Tel.argumentsEnv v := by
        rw [argumentsEnv_eq,argumentsEnv_eq,Val.toTerm?_mapRangesN]
      rw [he]
      exact telArgs_exact hs hA hw

  private theorem telBody_exact {P B Ψ Q C Γ Φ t body}
      (h : TelBodyTy P B Ψ Q C Γ Φ t body)
      (hA : Builtins.SubstitutionAssumptions P B) (hw : Ψ.WF) :
      TelBodyTy P B Ψ Q C Γ Φ t (body.mapRangesN RangeIx.rvar) := by
    match h with
    | .done hb => exact .done (comp_exact hb hA hw (local_identity _ _))
    | .param hb => exact .param (telBody_exact hb hA hw)

  private theorem arms_exact {P B Ψ Q C Γ Φ R obs arms a b e L}
      (h : HasTypeArmsQ P B Ψ Q C Γ Φ R obs arms a b e L)
      (hA : Builtins.SubstitutionAssumptions P B) (hw : Ψ.WF) {L'}
      (hL : LocalSubstOk Ψ L Val.var LocalRef.bound L') :
      HasTypeArmsQ P B Ψ Q C Γ Φ R obs (Arm.mapRangesListN RangeIx.rvar arms) a b e L' := by
    match h with
    | .nil ha => exact .nil ha
    | .plain (δ := delta) hp hl hf hx hb hs =>
      exact .plain hp hl hf hx (comp_exact hb hA hw (local_many hL hw delta.length)) (arms_exact hs hA hw hL)
    | .guarded (δ := delta) hp hl hf hx ha hg hb hs =>
      exact .guarded hp hl hf hx ha (comp_exact hg hA hw (local_many hL hw delta.length))
        (comp_exact hb hA hw (local_many hL hw delta.length)) (arms_exact hs hA hw hL)

  private theorem clauses_exact {P B Ψ Q C Γ Φ R eb cs t e L}
      (h : HasTypeClausesQ P B Ψ Q C Γ Φ R eb cs t e L)
      (hA : Builtins.SubstitutionAssumptions P B) (hw : Ψ.WF) {L'}
      (hL : LocalSubstOk Ψ L Val.var LocalRef.bound L') :
      HasTypeClausesQ P B Ψ Q C Γ Φ R eb (Clause.mapRangesListN RangeIx.rvar cs) t e L' := by
    match h with
    | .nil => exact .nil
    | .cons hc hn hN hK hf hb hs =>
      simp only [Clause.mapRangesListN,liftRanges_rvar]
      exact .cons hc hn hN hK hf (comp_exact hb hA hw.hide (local_identity _ _)) (clauses_exact hs hA hw hL)
    | .consRanges hd hl hn hN hK hf hb hs =>
      simp only [Clause.mapRangesListN,liftRanges_rvar]
      refine .consRanges hd hl hn hN hK hf ?_ (clauses_exact hs hA hw hL)
      intro us hu
      simpa only [Comp.mapRangesN_rvar_instR] using
        comp_exact (hb us hu) hA hw.hide (local_identity _ _)

  private theorem failure_exact {P B Ψ Q C Γ Φ E R cs t e L}
      (h : HasFailureClause P B Ψ Q C Γ Φ E R cs t e L)
      (hA : Builtins.SubstitutionAssumptions P B) (hw : Ψ.WF) {L'}
      (_hL : LocalSubstOk Ψ L Val.var LocalRef.bound L') :
      HasFailureClause P B Ψ Q C Γ Φ E.norm R (Clause.mapRangesListN RangeIx.rvar cs) t e L' := by
    match h with
    | .one ha ht he hb =>
      simp only [Clause.mapRangesListN,Ty.mapRanges_rvar]
      exact .one ha.norm ht he (failure_body_context ha
        (comp_exact hb hA hw.hide (local_identity _ _)) hA hw.hide)

  private theorem atCall_exact {P B Ψ Q C Γ Φ kind name shape bases pattern input index}
      (h : AtCallAdmissible P B Ψ Q C Γ Φ kind name shape bases pattern input index)
      (hA : Builtins.SubstitutionAssumptions P B) (hw : Ψ.WF) :
      AtCallAdmissible P B Ψ Q C Γ Φ kind name shape (bases.map Val.normAnnotations)
        (pattern.mapRangesN RangeIx.rvar) (input.mapRangesN RangeIx.rvar) index := by
    match h with
    | .mk hs hk hb hp ht hv hi hr =>
      refine .mk hs hk ?_ (value_exact hp hA hw) ht (value_exact hv hA hw) hi hr
      intro v he
      obtain ⟨b,hb',rfl⟩ := Option.map_eq_some_iff.mp he
      exact value_exact (hb b hb') hA hw
    | .text hs hk hb hp ht hv hi hr =>
      refine .text hs hk ?_ (value_exact hp hA hw) ht (value_exact hv hA hw) hi hr
      intro v he
      obtain ⟨b,hb',rfl⟩ := Option.map_eq_some_iff.mp he
      exact value_exact (hb b hb') hA hw
end

end AnnotationNormalizeTyping

/-- 型・値文脈と結果の型を保つ注釈の正規化。 -/
theorem HasTypeVQ.normAnnotations {P B Ψ Q C Γ Φ v a}
    (h : HasTypeVQ P B Ψ Q C Γ Φ v a)
    (hA : Builtins.SubstitutionAssumptions P B) (hw : Ψ.WF) :
    HasTypeVQ P B Ψ Q C Γ Φ v.normAnnotations a :=
  AnnotationNormalizeTyping.value_exact h hA hw

theorem HasTypeVsQ.normAnnotations {P B Ψ Q C Γ Φ vs as}
    (h : HasTypeVsQ P B Ψ Q C Γ Φ vs as)
    (hA : Builtins.SubstitutionAssumptions P B) (hw : Ψ.WF) :
    HasTypeVsQ P B Ψ Q C Γ Φ (Val.mapRangesListN RangeIx.rvar vs) as :=
  AnnotationNormalizeTyping.values_exact h hA hw

theorem HasTypeEachQ.normAnnotations {P B Ψ Q C Γ Φ vs a}
    (h : HasTypeEachQ P B Ψ Q C Γ Φ vs a)
    (hA : Builtins.SubstitutionAssumptions P B) (hw : Ψ.WF) :
    HasTypeEachQ P B Ψ Q C Γ Φ (Val.mapRangesListN RangeIx.rvar vs) a :=
  AnnotationNormalizeTyping.each_exact h hA hw

/-- return・値文脈・経路条件・局所文脈と、結果の型・効果を保つ。 -/
theorem HasTypeCQ.normAnnotations {P B Ψ Q C Γ Φ R m a e L}
    (h : HasTypeCQ P B Ψ Q C Γ Φ R m a e L)
    (hA : Builtins.SubstitutionAssumptions P B) (hw : Ψ.WF) :
    HasTypeCQ P B Ψ Q C Γ Φ R m.normAnnotations a e L :=
  AnnotationNormalizeTyping.comp_exact h hA hw (AnnotationNormalizeTyping.local_identity Ψ L)

theorem HasTypeTelArgsQ.normAnnotations {P B Ψ Q C Γ Φ vs t a e}
    (h : HasTypeTelArgsQ P B Ψ Q C Γ Φ vs t a e)
    (hA : Builtins.SubstitutionAssumptions P B) (hw : Ψ.WF) :
    HasTypeTelArgsQ P B Ψ Q C Γ Φ (Val.mapRangesListN RangeIx.rvar vs) t a e :=
  AnnotationNormalizeTyping.telArgs_exact h hA hw

theorem TelBodyTy.normAnnotations {P B Ψ Q C Γ Φ t body}
    (h : TelBodyTy P B Ψ Q C Γ Φ t body)
    (hA : Builtins.SubstitutionAssumptions P B) (hw : Ψ.WF) :
    TelBodyTy P B Ψ Q C Γ Φ t body.normAnnotations :=
  AnnotationNormalizeTyping.telBody_exact h hA hw

/-- 依存ラムダの注釈に合わせ、依存列と終端のreturn契約も正規化する。 -/
theorem TelBodyTy.normAnnotations_norm {P B Ψ Q C Γ Φ t body}
    (h : TelBodyTy P B Ψ Q C Γ Φ t body)
    (hA : Builtins.SubstitutionAssumptions P B) (hw : Ψ.WF) :
    TelBodyTy P B Ψ Q C Γ Φ t.norm body.normAnnotations :=
  AnnotationNormalizeTyping.telBody_normal h hA hw (AnnotationNormalizeTyping.NormalMap.refl Γ)

theorem HasTypeArmsQ.normAnnotations {P B Ψ Q C Γ Φ R obs arms a b e L}
    (h : HasTypeArmsQ P B Ψ Q C Γ Φ R obs arms a b e L)
    (hA : Builtins.SubstitutionAssumptions P B) (hw : Ψ.WF) :
    HasTypeArmsQ P B Ψ Q C Γ Φ R obs (Arm.mapRangesListN RangeIx.rvar arms) a b e L :=
  AnnotationNormalizeTyping.arms_exact h hA hw (AnnotationNormalizeTyping.local_identity Ψ L)

theorem HasTypeClausesQ.normAnnotations {P B Ψ Q C Γ Φ R eb cs t e L}
    (h : HasTypeClausesQ P B Ψ Q C Γ Φ R eb cs t e L)
    (hA : Builtins.SubstitutionAssumptions P B) (hw : Ψ.WF) :
    HasTypeClausesQ P B Ψ Q C Γ Φ R eb (Clause.mapRangesListN RangeIx.rvar cs) t e L :=
  AnnotationNormalizeTyping.clauses_exact h hA hw (AnnotationNormalizeTyping.local_identity Ψ L)

/-- fail節の構文に書かれた型を正規化するため、判断の失敗型も正規化する。 -/
theorem HasFailureClause.normAnnotations {P B Ψ Q C Γ Φ E R cs t e L}
    (h : HasFailureClause P B Ψ Q C Γ Φ E R cs t e L)
    (hA : Builtins.SubstitutionAssumptions P B) (hw : Ψ.WF) :
    HasFailureClause P B Ψ Q C Γ Φ E.norm R (Clause.mapRangesListN RangeIx.rvar cs) t e L :=
  AnnotationNormalizeTyping.failure_exact h hA hw (AnnotationNormalizeTyping.local_identity Ψ L)

theorem AtCallAdmissible.normAnnotations {P B Ψ Q C Γ Φ kind name shape bases pattern input index}
    (h : AtCallAdmissible P B Ψ Q C Γ Φ kind name shape bases pattern input index)
    (hA : Builtins.SubstitutionAssumptions P B) (hw : Ψ.WF) :
    AtCallAdmissible P B Ψ Q C Γ Φ kind name shape (bases.map Val.normAnnotations)
      pattern.normAnnotations input.normAnnotations index :=
  AnnotationNormalizeTyping.atCall_exact h hA hw

/-- 範囲について閉じた値は、任意の範囲列による具体化の後も同じ型を持つ。 -/
theorem HasTypeVQ.instR_closed {P B Ψ Q C Γ Φ v a}
    (h : HasTypeVQ P B Ψ Q C Γ Φ v a)
    (hA : Builtins.SubstitutionAssumptions P B) (hw : Ψ.WF)
    (hc : v.RangesScoped 0) (rs : List RangeExpr) :
    HasTypeVQ P B Ψ Q C Γ Φ (v.instR rs) a := by
  by_cases he : rs = []
  · subst rs; exact h
  · rw [hc.instR_eq_normAnnotations he]
    exact h.normAnnotations hA hw

end
end Benitoite.Release.Refinement
