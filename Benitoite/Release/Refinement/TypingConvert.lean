import Benitoite.Release.Refinement.TypingJudgments

/-! # 閉包の型と型付けの判断の変換

閉包の型 `ClosureTy`、篩の整数の型付けと判断の変換の補題、空の捕捉、条件の無い判断の略記を置く。
-/

namespace Benitoite.Release.Refinement
variable {P : Program}

/-- 本体の局所参照はcode0とLで検査し、実行用codeとの対応をρで保持する。 -/
inductive ClosureTy (P : Program) (B : Builtins) :
    StoreTy → List Ty → Option Ty → Closure → Ty → Eff → Prop where
  | mk {Ψ ss R cap code0 code Γ Φ Rs a e L ρ} :
      CaptureOk P B Ψ R Γ Φ cap →
      HasTypeCQ P B Ψ Qempty [] (bindParams Γ ss) (liftMany ss.length Φ) Rs code0 a e L →
      CaptureLocals Ψ (upSubst ss.length cap.env) L ρ →
      code = code0.resolveLocals ρ → TypeAnnotations P [] Γ ss →
      TypeAnnotations P [] [] (ss.map cap.closeTy) → cap.closeRAt ss.length Rs = R →
      Ty.Annotation P [] (bindParams [] (ss.map cap.closeTy)) (cap.closeTyAt ss.length a) →
      Ty.Annotation P [] (bindParams [] (ss.map cap.closeTy))
        (.dependentFn (.done (cap.closeTyAt ss.length a) (cap.closeEffAt ss.length e))) →
      (∀ r, Rs = some r → Ty.Declared P [] (bindParams Γ ss) r) →
      (∀ r, R = some r → Ty.Declared P [] (bindParams [] (ss.map cap.closeTy)) r) →
      ClosureTy P B Ψ (ss.map cap.closeTy) R (.mk cap code)
        (cap.closeTyAt ss.length a) (cap.closeEffAt ss.length e)

theorem HasTypeVQ.refine_integer {P B store Q C Γ Φ v a t p}
    (h : HasTypeVQ P B store Q C Γ Φ v a) (hi : a.IntegerCarrier) (ht : v.toTerm? = some t)
    (hda : Ty.Declared P C Γ a) (hdp : Pred.Declared P C Γ (some a) p)
    (hs : Pred.Sorted Γ (some a) p) (hw : p.WF (Γ.length+1))
    (he : Entails [] .empty Γ.sortTable (Γ.facts ++ Φ) (p.open t)) : HasTypeVQ P B store Q C Γ Φ v (.refined a p) :=
  .V_Refine (vs := []) h hi ht hs hw (Entails.ofEmpty he) hda hdp nofun nofun nofun

theorem HasTypeVQ.convert {P B Ψ Q C Γ Φ v a b}
    (h : HasTypeVQ P B Ψ Q C Γ Φ v a) (he : a.norm = b.norm)
    (hb : Ty.Annotation P C Γ b) : HasTypeVQ P B Ψ Q C Γ Φ v b :=
  .V_Sub (vs := []) h (.convert he) hb.wf hb.sorted hb.declared nofun nofun nofun

theorem HasTypeCQ.convert {P B Ψ Q C Γ Φ R m a b e L}
    (h : HasTypeCQ P B Ψ Q C Γ Φ R m a e L) (he : a.norm = b.norm)
    (hb : Ty.Annotation P C Γ b) : HasTypeCQ P B Ψ Q C Γ Φ R m b e L :=
  .C_Sub (vs := []) h (.convert he) (Eff.Covers.refl Γ Φ e) hb.wf hb.sorted hb.declared nofun nofun nofun

theorem CaptureOk.empty (P : Program) (B : Builtins) (Ψ : StoreTy) (R : Option Ty) :
    CaptureOk P B Ψ R [] [] Capture.empty := by
  refine .mk (vs := []) ?_ rfl ?_ ?_ ?_ ?_ ?_ ?_ nofun nofun nofun
  · intro i a hi; cases hi
  · intro i a hi; cases hi
  · intro i a hi; cases hi
  · intro p hp; cases hp
  · intro ov ho; cases ho
  · intro i a hi; cases hi
  · intro p hp; cases hp

abbrev HasTypeTelArgs (P : Program) (B : Builtins) (Ψ : StoreTy) := HasTypeTelArgsQ P B Ψ Qempty

/-- 欄の事実を使わない腕は空の経路列で導出できる。 -/
theorem HasTypeArmsQ.plainEmpty {P B Ψ Q C Γ Φ Δ R obs alts body arms a b ε δ}
    (hp : AltsTy P alts a δ)
    (hw : FactsWF P C Γ (pathFacts obs (matchedTests alts ++ excludedTests alts)))
    (hb : HasTypeCQ P B Ψ Q C (bindParams Γ δ)
      (liftMany δ.length (pathFacts obs (matchedTests alts) ++ Φ))
      (R.map (Ty.shiftV δ.length 0)) body (b.shiftV δ.length 0) (ε.shiftV δ.length 0)
      (localExtend δ.length Δ))
    (hs : HasTypeArmsQ P B Ψ Q C Γ (pathFacts obs (excludedTests alts) ++ Φ) R obs arms a b ε Δ) :
    HasTypeArmsQ P B Ψ Q C Γ Φ R obs (.mk alts none body :: arms) a b ε Δ := by
  apply HasTypeArmsQ.plain (links := []) hp (by intro l hl; cases hl) _ hw _ hs
  · cases obs <;> intro p hp <;> cases hp
  · cases obs <;> exact hb

/-- guard と本体の双方で欄の事実を使わない腕。 -/
theorem HasTypeArmsQ.guardedEmpty {P B Ψ Q C Γ Φ Δ R obs alts guard body arms a b ε δ p}
    (hp : AltsTy P alts a δ)
    (hw : FactsWF P C Γ (pathFacts obs (matchedTests alts ++ excludedTests alts)))
    (ha : Ty.Annotation P C (hideConts (bindParams Γ δ)) (.refined (.base .boolean) p))
    (hg : HasTypeCQ P B Ψ Q C (hideConts (bindParams Γ δ))
      (liftMany δ.length (pathFacts obs (matchedTests alts) ++ Φ))
      none guard (.refined (.base .boolean) p) Eff.empty (localExtend δ.length Δ))
    (hb : HasTypeCQ P B Ψ Q C (bindParams Γ δ)
      (p.open (.boolean true) :: liftMany δ.length (pathFacts obs (matchedTests alts) ++ Φ))
      (R.map (Ty.shiftV δ.length 0)) body (b.shiftV δ.length 0) (ε.shiftV δ.length 0)
      (localExtend δ.length Δ))
    (hs : HasTypeArmsQ P B Ψ Q C Γ Φ R obs arms a b ε Δ) :
    HasTypeArmsQ P B Ψ Q C Γ Φ R obs (.mk alts (some guard) body :: arms) a b ε Δ := by
  apply HasTypeArmsQ.guarded (links := []) hp (by intro l hl; cases hl) _ hw ha _ _ hs
  · cases obs <;> intro p hp <;> cases hp
  · cases obs <;> exact hg
  · cases obs <;> exact hb

abbrev HasTypeV (P : Program) (B : Builtins) (Ψ : StoreTy) := HasTypeVQ P B Ψ Qempty
abbrev HasTypeVs (P : Program) (B : Builtins) (Ψ : StoreTy) := HasTypeVsQ P B Ψ Qempty
abbrev HasTypeEach (P : Program) (B : Builtins) (Ψ : StoreTy) := HasTypeEachQ P B Ψ Qempty
abbrev HasTypeC (P : Program) (B : Builtins) (Ψ : StoreTy) := HasTypeCQ P B Ψ Qempty
abbrev HasTypeArms (P : Program) (B : Builtins) (Ψ : StoreTy) := HasTypeArmsQ P B Ψ Qempty
abbrev HasTypeClauses (P : Program) (B : Builtins) (Ψ : StoreTy) := HasTypeClausesQ P B Ψ Qempty
abbrev HasTypeCL (P : Program) (B : Builtins) (Ψ : StoreTy) (C : TypeCtx)
    (Δ : LocalCtx) (Γ : Ctx) (Φ : List Pred) (R : Option Ty) (m : Comp) (a : Ty) (ε : Eff) :=
  HasTypeCQ P B Ψ Qempty C Γ Φ R m a ε Δ

/-- 範囲パラメータを持たない関数参照。 -/
theorem HasTypeVQ.fun_empty {P B Ψ Q C Γ Φ f d ts es}
    (hd : P.defs f = some d) (hn : NamesWF d.names d.params) (hr : d.rkinds = [])
    (ha : Admissible B C Γ.length (TypeCtx.constraints d.tparams) d.neffs
      (Qsig d.params d.ret d.eff) Q ts es d.eff)
    (hi : SignatureInstance P C Γ d.tel (TypeCtx.kinds d.tparams) ts es) :
    HasTypeVQ P B Ψ Q C Γ Φ (.fnRef f ts es)
      (.dependentFn (instantiatedTel d.tel ts es)) := by
  have had : d.RangeAdmissible [] := by
    simp [Def.RangeAdmissible, RangesFit, hr]
  simpa only [List.map_nil, Def.instTel_nil] using
    HasTypeVQ.V_Fun hd hn had ha (by simpa only [Def.instTel_nil] using hi)

/-! ## 構成子の別名

`V_Sub`・`V_Refine`・`C_Sub`・`CaptureOk.mk` の別名と、条件を移す補題の前提 `Ctx.Derives`。今の別名は構成子
そのもので、`Ctx.Derives` は空の表と空の範囲の導出そのものである。暗黙の引数は構成子の定義（`TypingJudgments.lean`）の
順に写す（`@` つきの適用も構成子と同じ形で書ける）。 -/

theorem HasTypeVQ.V_Sub₀ {P B Ψ Q C Γ Φ v a b}
    (hv : HasTypeVQ P B Ψ Q C Γ Φ v a) (hle : Ty.LeQ P [] .empty Γ Φ a b)
    (hw : Ty.WF 0 C.length Γ.length b) (hs : Ty.Sorted Γ b) (hd : Ty.Declared P C Γ b) :
    HasTypeVQ P B Ψ Q C Γ Φ v b :=
  .V_Sub (vs := []) hv (hle.mono_scope (Ctx.scope_empty_le P Γ [])) hw hs hd nofun nofun nofun

theorem HasTypeVQ.V_Refine₀ {P B Ψ Q C Γ Φ v a t p sort}
    (hv : HasTypeVQ P B Ψ Q C Γ Φ v a) (hsort : Ty.HasSort a sort) (ht : v.toTerm? = some t)
    (hp : Pred.Sorted Γ (some a) p) (hw : Pred.WF (Γ.length+1) p)
    (he : Entails [] .empty Γ.sortTable (Γ.facts ++ Φ) (p.open t))
    (hda : Ty.Declared P C Γ a) (hdp : Pred.Declared P C Γ (some a) p) :
    HasTypeVQ P B Ψ Q C Γ Φ v (.refined a p) :=
  .V_Refine (vs := []) hv hsort ht hp hw (Entails.ofEmpty he) hda hdp nofun nofun nofun

theorem HasTypeCQ.C_Sub₀ {P B Ψ Q C Γ Φ Δ R m a b ε ε'}
    (hm : HasTypeCQ P B Ψ Q C Γ Φ R m a ε Δ) (hle : Ty.LeQ P [] .empty Γ Φ a b) (heff : Eff.Covers Γ Φ ε' ε)
    (hw : Ty.WF 0 C.length Γ.length b) (hs : Ty.Sorted Γ b) (hd : Ty.Declared P C Γ b) :
    HasTypeCQ P B Ψ Q C Γ Φ R m b ε' Δ :=
  .C_Sub (vs := []) hm (hle.mono_scope (Ctx.scope_empty_le P Γ [])) heff hw hs hd nofun nofun nofun

theorem CaptureOk.mk₀ {P B Ψ R Γ Φ cap}
    (hwf : Ctx.CaptureWF 0 0 Γ) (hlen : cap.values.length = Γ.length)
    (hvals : ∀ (i : Nat) (a : Ty), Γ[i]? = some (some a) → ∃ v, cap.values[i]? = some (some v))
    (hsort : ∀ (i : Nat) (a : Ty), Γ[i]? = some (some a) → a.CaptureSorted Γ ∧ a.CaptureDeclared P [] Γ)
    (hphi : ∀ p ∈ Φ, p.WF Γ.length ∧ Pred.Sorted Γ none p ∧ Pred.Declared P [] Γ none p)
    (hground : ∀ ov ∈ cap.values, ∀ v, ov = some v → v.Ground)
    (himg : ∀ i a, Γ[i]? = some (some a) → ImageOk P B Ψ Qempty [] [] [] R cap.env i a)
    (hcond : ∀ p ∈ Γ.facts ++ Φ, Entails [] .empty [] [] (predBind (valEnv cap.env).values p)) :
    CaptureOk P B Ψ R Γ Φ cap :=
  .mk (vs := []) hwf hlen hvals hsort hphi hground himg (fun p hp => Entails.ofEmpty (hcond p hp)) nofun nofun nofun

/-- 正当化した主張の列。 -/
def VClaims.Justified (P : Program) (B : Builtins) (Ψ : StoreTy) (Q : NoFailCtx) (C : TypeCtx) (Γ : Ctx) (Φ : List Pred)
    (vs : List VClaim) : Prop :=
  (∀ x ∈ vs, HasTypeVQ P B Ψ Q C Γ Φ x.v x.d) ∧ (∀ x ∈ vs, x.d.norm = x.c.norm) ∧ (∀ x ∈ vs, x.v.toTerm? = some x.t)

/-- 文脈 `Δ`・条件 `Ξ` で、正当化した主張を足した大域の範囲の閉じた部分から `p` を導ける（表は空のまま）。 -/
def Ctx.Derives (P : Program) (B : Builtins) (store : StoreTy) (Q : NoFailCtx) (C : TypeCtx)
    (Δ : Ctx) (Ξ : List Pred) (p : Pred) : Prop :=
  ∃ vs, VClaims.Justified P B store Q C Δ Ξ vs ∧
    Entails [] (Ctx.scope P Δ vs).closedPart Δ.sortTable (Δ.facts ++ Ξ) p

theorem Ctx.Derives.of_entails {P B store Q C Δ Ξ p}
    (h : Entails [] .empty Δ.sortTable (Δ.facts ++ Ξ) p) : Ctx.Derives P B store Q C Δ Ξ p :=
  ⟨[], ⟨nofun, nofun, nofun⟩, Entails.ofEmpty h⟩

/-- 表が空なら、範囲を外して空の範囲の導出に戻す（一時の橋）。 -/
theorem Ctx.Derives.toEntails {P B store Q C Δ Ξ p} (h : Ctx.Derives P B store Q C Δ Ξ p) :
    Entails [] .empty Δ.sortTable (Δ.facts ++ Ξ) p := by
  obtain ⟨_, _, he⟩ := h
  exact he.stripScope_nil

end Benitoite.Release.Refinement
