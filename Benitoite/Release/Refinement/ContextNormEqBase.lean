import Benitoite.Release.Refinement.TypedFacts
import Benitoite.Release.Refinement.SubstitutionContracts

/-! # 正規形が等しい文脈の基本性質

一般の値代入を使わず、参照・注釈・事実・束縛下の対応を示す。
値代入を使う移送は `ContextNormEq` に置く。
-/
namespace Benitoite.Release.Refinement

/-- None の位置と、各束縛型の正規形を保つ。 -/
def Ctx.NormEq (Γ Δ : Ctx) : Prop :=
  Γ.map (Option.map Ty.norm) = Δ.map (Option.map Ty.norm)

theorem Ctx.NormEq.refl (Γ : Ctx) : Γ.NormEq Γ := rfl

theorem Ctx.NormEq.symm {Γ Δ : Ctx} (h : Γ.NormEq Δ) : Δ.NormEq Γ := Eq.symm h

theorem Ctx.NormEq.length {Γ Δ : Ctx} (h : Γ.NormEq Δ) : Γ.length = Δ.length := by
  have hh := congrArg List.length h
  simpa only [List.length_map] using hh

theorem Ctx.NormEq.lookup {Γ Δ : Ctx} (h : Γ.NormEq Δ) {i : Nat} {a : Ty}
    (ha : Γ[i]? = some (some a)) :
    ∃ b, Δ[i]? = some (some b) ∧ a.norm = b.norm := by
  have hh := congrArg (fun (xs : Ctx) => xs[i]?) h
  simp only [List.getElem?_map,ha,Option.map_some] at hh
  cases hb : Δ[i]? with
  | none => simp [hb] at hh
  | some b => cases b with
    | none => simp [hb] at hh
    | some b => exact ⟨b,rfl,by simpa only [hb,Option.map_some,Option.some.injEq] using hh⟩

theorem substTyValues_var (a : Ty) : substTyValues Val.var a = a.norm := by
  change (a.rawBind (valEnv Val.var)).norm = a.norm
  have he : valEnv Val.var = renEnv id := rfl
  rw [he,Ty.rawBind_id]

theorem substEffValues_var (e : Eff) : substEffValues Val.var e = e.norm := by
  change (Eff.rawBind (valEnv Val.var) e).norm = e.norm
  have he : valEnv Val.var = renEnv id := rfl
  rw [he,Eff.rawBind_id]

theorem Ctx.NormEq.valueImages {P B Ψ Q C Γ Δ Φ} (h : Γ.NormEq Δ) :
    TypedValueImages P B Ψ Q C Γ Δ Φ Val.var := by
  intro i a hi ho
  obtain ⟨b,hb,he⟩ := h.lookup hi
  rw [substTyValues_var,he]
  exact .V_Normal (.V_Var hb ((Ty.ordinary_norm b).mp (he ▸ (Ty.ordinary_norm a).mpr ho)))

theorem Ctx.NormEq.sortMap {Γ Δ : Ctx} (h : Γ.NormEq Δ) : SortMap Γ Δ := by
  constructor
  intro i a hi
  obtain ⟨b,hb,he⟩ := h.lookup hi
  refine ⟨b,hb,?_,?_⟩
  · intro sort hs
    exact (Ty.hasSort_norm b sort).mp (he ▸ (Ty.hasSort_norm a sort).mpr hs)
  · intro ho
    exact (Ty.ordinary_norm b).mp (he ▸ (Ty.ordinary_norm a).mpr ho)

theorem Ctx.NormEq.declaration {P C Γ Δ} {B : Builtins} (h : Γ.NormEq Δ) :
    DeclarationImages P C Γ Δ (fun i => some (.var i)) := by
  constructor
  · intro i a hi ho t ht
    cases ht
    exact (h.valueImages (P := P) (B := B) (Ψ := StoreTy.empty)
      (Q := Qempty) (C := C) (Φ := []) i a hi ho).observation_declared rfl
  · intro i a d ts hi hd
    rw [bindDataArgs_id, Ty.dataCore_args_norm hd]
    exact (h.valueImages (P := P) (B := B) (Ψ := StoreTy.empty)
      (Q := Qempty) (C := C) (Φ := []) i a hi (Ty.ordinary_of_dataCore hd)).data_observation
      (by simpa only [substTyValues_var,Ty.norm_idem] using hd) rfl

theorem Ctx.NormEq.annotation {P C Γ Δ a} {B : Builtins} (h : Γ.NormEq Δ)
    (ha : Ty.Annotation P C Γ a) : Ty.Annotation P C Δ a := by
  exact ⟨by simpa only [h.length] using ha.wf,ha.sorted.sortMap h.sortMap,
    ha.declared.context (h.declaration (B := B))⟩

theorem Ctx.facts_map_norm (Γ : Ctx) : Ctx.facts (Γ.map (Option.map Ty.norm)) = Γ.facts := by
  simp only [Ctx.facts,List.zipIdx_map,List.flatMap_map]
  congr 1
  funext pair
  obtain ⟨a,i⟩ := pair
  cases a <;> simp [Ty.assume_norm]

theorem Ctx.NormEq.facts {Γ Δ : Ctx} (h : Γ.NormEq Δ) : Γ.facts = Δ.facts := by
  rw [←Ctx.facts_map_norm Γ,←Ctx.facts_map_norm Δ,h]

theorem Ctx.NormEq.shiftV {Γ Δ : Ctx} (h : Γ.NormEq Δ) (k c : Nat) :
    Ctx.NormEq (Γ.map (Option.map (Ty.shiftV k c))) (Δ.map (Option.map (Ty.shiftV k c))) := by
  have hh := congrArg (List.map (Option.map (Ty.shiftV k c))) h
  simpa only [Ctx.NormEq,List.map_map,Option.map_map,Function.comp_def,Ty.norm_shiftV] using hh

theorem Ctx.norm_bindParams (Γ : Ctx) (ps : List Ty) :
    (bindParams Γ ps).map (Option.map Ty.norm) =
      bindParams (Γ.map (Option.map Ty.norm)) (ps.map Ty.norm) := by
  simp only [bindParams,List.map_append,List.map_map,List.map_reverse,List.length_map,
    Option.map_some,Option.map_map,Function.comp_def,Ty.norm_shiftV]

theorem Ctx.NormEq.params {Γ Δ : Ctx} (h : Γ.NormEq Δ) (ps : List Ty) :
    (bindParams Γ ps).NormEq (bindParams Δ (ps.map Ty.norm)) := by
  change (bindParams Γ ps).map (Option.map Ty.norm) = _
  rw [Ctx.norm_bindParams,Ctx.norm_bindParams,h]
  simp only [List.map_map,Function.comp_def,Ty.norm_idem]

theorem Ctx.norm_hideConts (Γ : Ctx) :
    (hideConts Γ).map (Option.map Ty.norm) = hideConts (Γ.map (Option.map Ty.norm)) := by
  simp only [hideConts,List.map_map]
  apply List.map_congr_left
  intro oa hmem
  cases oa with
  | none => rfl
  | some a =>
    dsimp only [Function.comp_def,Option.map_some]
    by_cases ho : Ordinary a
    · have hon := (Ty.ordinary_norm a).mpr ho
      have hs : hideConts [some a] = [some a] := by
        cases he : a.core <;> simp only [hideConts,List.map_cons,List.map_nil,he]
        all_goals first | rfl | exact False.elim (ho _ _ _ he)
      have ht : hideConts [some a.norm] = [some a.norm] := by
        cases he : a.norm.core <;> simp only [hideConts,List.map_cons,List.map_nil,he]
        all_goals first | rfl | exact False.elim (hon _ _ _ he)
      have hs' := congrArg (fun (xs : Ctx) => xs[0]?) hs
      have ht' := congrArg (fun (xs : Ctx) => xs[0]?) ht
      simp only [hideConts,List.map_cons,List.map_nil,List.getElem?_cons_zero,Option.some.injEq] at hs' ht'
      rw [hs',ht']
      rfl
    · have hon : ¬ Ordinary a.norm := fun h => ho ((Ty.ordinary_norm a).mp h)
      have hs : hideConts [some a] = [none] := by
        cases he : a.core <;> simp only [hideConts,List.map_cons,List.map_nil,he]
        all_goals first | rfl | exact False.elim (ho (by simp [Ordinary,he]))
      have ht : hideConts [some a.norm] = [none] := by
        cases he : a.norm.core <;> simp only [hideConts,List.map_cons,List.map_nil,he]
        all_goals first | rfl | exact False.elim (hon (by simp [Ordinary,he]))
      have hs' := congrArg (fun (xs : Ctx) => xs[0]?) hs
      have ht' := congrArg (fun (xs : Ctx) => xs[0]?) ht
      simp only [hideConts,List.map_cons,List.map_nil,List.getElem?_cons_zero,Option.some.injEq] at hs' ht'
      rw [hs',ht']
      rfl

theorem Ctx.NormEq.hide {Γ Δ : Ctx} (h : Γ.NormEq Δ) :
    (hideConts Γ).NormEq (hideConts Δ) := by
  change (hideConts Γ).map (Option.map Ty.norm) = _
  rw [Ctx.norm_hideConts,Ctx.norm_hideConts,h]

theorem substKind_var (b : BuilderKind) : substKind Val.var b = b.norm := by
  cases b <;> simp only [substKind,BuilderKind.norm,substTyValues_var]

theorem Ctx.NormEq.variable {P B Ψ Q C Φ i a} {Γ Δ : Ctx} (h : Γ.NormEq Δ)
    (hi : Γ[i]? = some (some a)) (ho : Ordinary a) :
    HasTypeVQ P B Ψ Q C Δ Φ (.var i) a.norm := by
  simpa only [substTyValues_var] using h.valueImages (P := P) (B := B) (Ψ := Ψ)
    (Q := Q) (C := C) (Φ := Φ) i a hi ho

end Benitoite.Release.Refinement
