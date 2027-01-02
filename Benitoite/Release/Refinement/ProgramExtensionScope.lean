import Benitoite.Release.Refinement.ProgramExtensionTransportDecls
import Benitoite.Release.Refinement.CoreScope

/-! # 旧宣言の移送: 核の照会の範囲

`Program.Extends P P'` の下で、核の照会の範囲 `Ctx.scope P Γ vs` は `Ctx.scope P' Γ vs` に含まれる（名前の欄は、表の行を
同じ値で引けることから出る）。主張の列の部分型の条件 `VClaims.SubOk` も P' へ移る。
-/

namespace Benitoite.Release.Refinement
noncomputable section
variable {P P' : Program}

private theorem LogicDefs.lookup_of_mem_fst {L : LogicDefs} {f : FunName} (hf : f ∈ L.map Prod.fst) :
    ∃ d, L.lookup f = some d := by
  induction L with
  | nil => cases hf
  | cons y ys ih =>
    obtain ⟨g, d'⟩ := y
    by_cases hg : f = g
    · subst hg; exact ⟨d', by simp [List.lookup]⟩
    · simp only [List.map_cons, List.mem_cons] at hf
      rcases hf with hf | hf
      · exact absurd hf hg
      · obtain ⟨d, hd⟩ := ih hf
        exact ⟨d, by simp only [List.lookup, beq_false_of_ne hg, hd]⟩

private theorem LogicDefs.mem_fst_of_lookup {L : LogicDefs} {f : FunName} {d : LogicDef}
    (h : L.lookup f = some d) : f ∈ L.map Prod.fst := by
  induction L with
  | nil => simp [List.lookup] at h
  | cons y ys ih =>
    obtain ⟨g, d'⟩ := y
    by_cases hg : f = g
    · subst hg; simp
    · simp only [List.map_cons, List.mem_cons]
      exact .inr (ih (by simpa only [List.lookup, beq_false_of_ne hg] using h))

/-- P の表の名前は、P' の表の名前である。 -/
theorem Program.Extends.logic_names (h : P.Extends P') {f : FunName}
    (hf : f ∈ P.logic.map Prod.fst) : f ∈ P'.logic.map Prod.fst :=
  let ⟨_, hd⟩ := LogicDefs.lookup_of_mem_fst hf
  LogicDefs.mem_fst_of_lookup (h.logic _ _ hd)

/-- 核の照会の範囲は、拡張したプログラムの範囲に含まれる。 -/
theorem Ctx.scope_ofExtends_le (h : P.Extends P') (Γ : Ctx) (vs : List VClaim) :
    ScopeLe (Ctx.scope P Γ vs) (Ctx.scope P' Γ vs) :=
  ⟨fun _ hf => h.logic_names hf, fun _ _ hm => (nomatch hm), fun _ hx => hx⟩

/-- 主張の列の部分型の条件は、拡張したプログラムへ移る。 -/
theorem VClaims.SubOk.ofExtends (h : P.Extends P') {Γ : Ctx} {Φ : List Pred} :
    ∀ {vs : List VClaim}, VClaims.SubOk P Γ Φ vs → VClaims.SubOk P' Γ Φ vs
  | [], _ => .nil
  | _ :: vs, .cons hx hvs =>
    .cons (((hx.ofExtends h).mono_logic h.logic).mono_scope (Ctx.scope_ofExtends_le h Γ vs)) (hvs.ofExtends h)

end
end Benitoite.Release.Refinement
