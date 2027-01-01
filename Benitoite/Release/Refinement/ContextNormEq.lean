import Benitoite.Release.Refinement.ContextNormEqBase
import Benitoite.Release.Refinement.SubstTyping
import Benitoite.Release.Refinement.Narrowing

/-! # 正規形が等しい文脈の値代入による移送

構文と注釈だけの基本性質は `ContextNormEqBase` に置く。
このモジュールは既存の代入による公開補題を同じ言明で保つ。
-/
namespace Benitoite.Release.Refinement

theorem Ctx.NormEq.substOk {P B Ψ Q C Γ Δ Φ R} (h : Γ.NormEq Δ)
    (hc : ∀ (i : Nat) (b t : Ty) (e : Eff), Γ[i]? = some (some (.cont b t e)) →
      ∃ (b' t' : Ty) (e' : Eff), Δ[i]? = some (some (.cont b' t' e'))) :
    SubstOk P B Ψ Q C Γ Φ Δ Φ R Val.var := by
  intro i a hi
  by_cases ho : a.Ordinary
  · exact .ordinary ho (h.valueImages i a hi ho)
  · by_cases hs : ∃ b t e, a = .cont b t e
    · obtain ⟨b,t,e,rfl⟩ := hs
      obtain ⟨b',t',e',hb⟩ := hc i b t e hi
      obtain ⟨other,he,hEq⟩ := h.lookup hi
      rw [hb] at he
      cases he
      exact .contVar rfl rfl ⟨b',t',e',hb,by rw [substTyValues_var]; exact hEq.symm⟩
    · exact .hidden ho (by intro b t e he; exact hs ⟨b,t,e,he⟩)

theorem Ctx.NormEq.comp {P B Ψ Q C Γ Δ Φ R m a e L}
    (h : Γ.NormEq Δ)
    (hc : ∀ (i : Nat) (b t : Ty) (e : Eff), Γ[i]? = some (some (.cont b t e)) →
      ∃ (b' t' : Ty) (e' : Eff), Δ[i]? = some (some (.cont b' t' e')))
    (ha : Builtins.SubstitutionAssumptions P B) (hw : Ψ.WF)
    (ht : HasTypeCQ P B Ψ Q C Γ Φ R m a e L) :
    HasTypeCQ P B Ψ Q C Δ Φ (R.map Ty.norm) (m.subst Val.var LocalRef.bound)
      a.norm (Eff.norm e) (L.map (Option.map BuilderKind.norm)) := by
  have hL : LocalSubstOk Ψ L Val.var LocalRef.bound (L.map (Option.map BuilderKind.norm)) := by
    intro i b hb
    rw [substKind_var]
    exact .bound (by simp only [List.getElem?_map,hb,Option.map_some])
  have hh := ht.subst ha hw (by intro i; trivial) (h.substOk hc)
    (fun p hp => by simpa only [valEnv,Val.toTerm?,predBind_id] using
      (Ctx.Derives.hyp (List.mem_append_right Δ.facts hp))) LocalRef.bound hL
  rw [show substTyValues Val.var = Ty.norm from funext substTyValues_var] at hh
  simpa only [substEffValues_var] using hh

theorem Ctx.NormEq.resume {P B Ψ Q C Γ Δ Φ i v b t e} {R : Option Ty} {L : LocalCtx} (h : Γ.NormEq Δ)
    (hc : ∀ (i : Nat) (b t : Ty) (e : Eff), Γ[i]? = some (some (.cont b t e)) →
      ∃ (b' t' : Ty) (e' : Eff), Δ[i]? = some (some (.cont b' t' e')))
    (ha : Builtins.SubstitutionAssumptions P B) (hw : Ψ.WF)
    (hi : Γ[i]? = some (some (.cont b t e)))
    (hv : HasTypeVQ P B Ψ Q C Γ Φ v b) (hd : Ty.Declared P C Γ t) :
    HasTypeCQ P B Ψ Q C Δ Φ (R.map Ty.norm)
      (.resume (.var i) (v.subst Val.var LocalRef.bound)) t.norm (Eff.norm e)
      (L.map (Option.map BuilderKind.norm)) := by
  exact h.comp hc ha hw (.C_Resume hi hv hd)

theorem Ctx.NormEq.lambda {P B Ψ Q C Γ Δ Φ ns ps body r e} (h : Γ.NormEq Δ)
    (hc : ∀ (i : Nat) (b t : Ty) (e : Eff), Γ[i]? = some (some (.cont b t e)) →
      ∃ (b' t' : Ty) (e' : Eff), Δ[i]? = some (some (.cont b' t' e')))
    (ha : Builtins.SubstitutionAssumptions P B) (hw : Ψ.WF) (hn : NamesWF ns ps)
    (hAnn : Ty.Annotation P C Γ (.fn ns ps r e))
    (hb : HasTypeCQ P B (hideBuilders Ψ) Q C (bindParams (hideConts Γ) ps)
      (liftMany ps.length Φ) (some (r.shiftV ps.length 0)) body
      (r.shiftV ps.length 0) (Eff.shiftV ps.length 0 e) []) :
    HasTypeVQ P B Ψ Q C Δ Φ ((Val.lam ns ps body).subst Val.var LocalRef.bound)
      (Ty.fn ns ps r e).norm := by
  have hs := HasTypeVQ.V_Lam hn hAnn.wf hAnn.sorted hb hAnn.declared
  have out := hs.subst ha hw (by intro i; trivial) (h.substOk (R := none) hc)
    (fun p hp => by simpa only [valEnv,Val.toTerm?,predBind_id] using
      (Ctx.Derives.hyp (List.mem_append_right Δ.facts hp))) LocalRef.bound
  simpa only [substTyValues_var] using out

end Benitoite.Release.Refinement
