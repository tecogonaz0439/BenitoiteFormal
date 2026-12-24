import Benitoite.Release.Refinement.Surface.ReflectPatternBindings

/-! # `match` の腕の列と `match` の式の、本体の写しの言明

`match` の式の写しは、照合する式の場合ごとに、照合する値の項と案内の型 `h.ty 0` を局所の列に一度積み、腕の列を写す。
型付けは照合する値を文脈に積んだ後の型 `(h.ty 0).shiftV 1 0` で腕を検査する（`Check.checkExprAt_matchE`）。

腕の列の言明（`Arms.ReflectTyped`）は、腕ごとに次の形で示す。

- 選択肢の束縛は、照合する値を積んだ腕の環境から積む。束縛の sort の位置の対応は、腕の束縛型 `δ` と写しの選択肢の
  束縛の対応（`Arms.bindSlots_of_altsTy`）から得る。
- 残りの腕には、選択肢の束縛を積まない腕の環境と、更新した除外の条件を渡す。guard の無い腕では
  `excl ∧ ¬Sᵢ` の形、guard のある腕では `excl ∧ ¬⋁ᵢ (Sᵢ ∧ Gᵢ)` の形である。
- guard は、束縛を積んだ文脈の継続を隠した文脈（`hideConts`）で真偽値の篩型で検査され、経路 `excl ∧ Sᵢ` で写す。本体は
  経路 `excl ∧ Sᵢ ∧ Gᵢ` で写す。

腕の検査は包摂と篩の導入の層を持たない案内の節点だけで通る（`Check.checkArmsAt_reflectPeel`）ので、写しが層を外した
案内を読んでも、検査と同じ節点を読む。
-/

namespace Benitoite.Release.Refinement.Surface

open Check

/-! ## 補助 -/

/-- 腕の検査は、案内が腕の列の節点（`Arms_nil`・`Arms_plain`・`Arms_guarded`）のときだけ通るので、案内は包摂と篩の
導入の層を持たない。 -/
theorem Check.checkArmsAt_reflectPeel {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx}
    {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {arms : Arms} {a b : Ty} {ε : Eff} {g : Guide}
    (hc : Check.checkArmsAt q rows Δ C Γ Φ R p path arms a b ε g = true) : g.reflectPeel = g := by
  rw [Check.checkArmsAt.eq_def] at hc
  split at hc <;> first | rfl | (simp only [Check.Guide.reflectPeel]) | simp at hc

/-- 継続の型の局所を隠した文脈の支持。 -/
theorem CheckFormation.CtxSupport.hideConts {s : List Atom} {Γ : Ctx} (h : CheckFormation.CtxSupport s Γ) :
    CheckFormation.CtxSupport s (Refinement.hideConts Γ) := by
  intro i a ha
  simp only [Refinement.hideConts, List.getElem?_map] at ha
  cases hg : Γ[i]? with
  | none => simp [hg] at ha
  | some o =>
    rw [hg] at ha
    cases o with
    | none => simp at ha
    | some b =>
      simp only [Option.map_some, Option.some.injEq] at ha
      split at ha
      · cases ha
      · cases ha
        exact h i _ hg

/-- `match` の式の検査（`E_Match` の節点）の成功: 注釈の型 `b` は検査の型と `rawTyEq` で等しい（照合する式と腕の列の検査は
`Check.checkExprAt_matchE`）。 -/
theorem Check.checkExprAt_matchE_ty {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx}
    {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {b : Ty} {s : Expr} {arms : Arms} {a : Ty}
    {ε : Eff} {h : Hints} {gs ga : Guide}
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.matchE b s arms) a ε (.node .E_Match h [gs, ga]) = true) :
    CheckCompare.rawTyEq q.formation.atoms b a = true := by
  rw [Check.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true, Check.allChecks] at hc
  exact hc.2.2.2.1

/-! ## 腕の組

腕の列の言明と `match` の式の言明が使う、腕の列の検査と `match` の式の検査（`E_Match`）の分解の事実を、検査器の組に
ついての命題に切り出す（`ReflectChecker.ArmsSpec`）。 -/

/-- 腕の列の検査の成功は、層を持たない案内（`Arms_nil`・`Arms_plain`・`Arms_guarded` の節点）でだけ起きる。 -/
def ReflectChecker.ArmsPeelSpec (K : ReflectChecker) : Prop :=
  ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {arms : Arms} {a b : Ty} {ε : Eff} {g : Guide},
    K.checkArmsAt q rows Δ C Γ Φ R p path arms a b ε g = true → g.reflectPeel = g

/-- 案内が無い（`.unknown`）とき、腕の列の検査は通らない。 -/
def ReflectChecker.ArmsUnknownSpec (K : ReflectChecker) : Prop :=
  ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {arms : Arms} {a b : Ty} {ε : Eff},
    K.checkArmsAt q rows Δ C Γ Φ R p path arms a b ε .unknown = false

/-- guard の無い腕の検査（`Arms_plain`）の成功の形。 -/
def ReflectChecker.ArmsPlainSpec (K : ReflectChecker) : Prop :=
  ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {alts : List Alternative} {body : Block} {rest : Arms} {a b : Ty} {ε : Eff}
    {h : Hints} {gb gr : Guide},
    K.checkArmsAt q rows Δ C Γ Φ R p path (.cons alts none body rest) a b ε (.node .Arms_plain h [gb, gr]) = true →
    ∃ δ, CheckPatterns.altsTy q.formation q.D.core (Alternative.toCoreList alts) a = some δ ∧
      (∃ Φ', K.checkBlockAt q rows (localExtend δ.length Δ) C (bindParams Γ δ) Φ' (R.map (Ty.shiftV δ.length 0)) p
        (child path 0) body (b.shiftV δ.length 0) (ε.shiftV δ.length 0) gb = true) ∧
      ∃ Φ'', K.checkArmsAt q rows Δ C Γ Φ'' R p (child path 1) rest a b ε gr = true

/-- guard のある腕の検査（`Arms_guarded`）の成功の形。 -/
def ReflectChecker.ArmsGuardedSpec (K : ReflectChecker) : Prop :=
  ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {alts : List Alternative} {guard : Expr} {body : Block} {rest : Arms}
    {a b : Ty} {ε : Eff} {h : Hints} {gg gb gr : Guide},
    K.checkArmsAt q rows Δ C Γ Φ R p path (.cons alts (some guard) body rest) a b ε
      (.node .Arms_guarded h [gg, gb, gr]) = true →
    ∃ δ, CheckPatterns.altsTy q.formation q.D.core (Alternative.toCoreList alts) a = some δ ∧
      (∃ Φ', K.checkExprAt q rows (localExtend δ.length Δ) C (hideConts (bindParams Γ δ)) Φ' none .other
        (child path 0) guard (.refined (.base .boolean) (h.pred 0)) Eff.empty gg = true) ∧
      (∃ Φ', K.checkBlockAt q rows (localExtend δ.length Δ) C (bindParams Γ δ) Φ' (R.map (Ty.shiftV δ.length 0)) p
        (child path 1) body (b.shiftV δ.length 0) (ε.shiftV δ.length 0) gb = true) ∧
      K.checkArmsAt q rows Δ C Γ Φ R p (child path 2) rest a b ε gr = true

/-- `match` の式の検査（`E_Match`）の成功の形: 注釈の型は検査の型と `rawTyEq` で等しく、照合する式は案内の型で、腕の列は
照合する値を積んだ文脈で検査される。 -/
def ReflectChecker.MatchSpec (K : ReflectChecker) : Prop :=
  ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {b : Ty} {s : Expr} {arms : Arms} {a : Ty} {ε : Eff} {h : Hints}
    {gs ga : Guide},
    K.checkExprAt q rows Δ C Γ Φ R p path (.matchE b s arms) a ε (.node .E_Match h [gs, ga]) = true →
    CheckCompare.rawTyEq q.formation.atoms b a = true ∧
      K.checkExprAt q rows Δ C Γ Φ R .other (child path 0) s (h.ty 0) ε gs = true ∧
      K.checkArmsAt q rows (localExtend 1 Δ) C (Γ.extend (h.ty 0)) (Φ.map Pred.lift) (R.map (Ty.shiftV 1 0)) p
        (child path 1) arms ((h.ty 0).shiftV 1 0) (b.shiftV 1 0) (ε.shiftV 1 0) ga = true

/-- 腕の組。 -/
structure ReflectChecker.ArmsSpec (K : ReflectChecker) : Prop where
  peel : K.ArmsPeelSpec
  unknown : K.ArmsUnknownSpec
  plain_inv : K.ArmsPlainSpec
  guarded_inv : K.ArmsGuardedSpec
  matchE_inv : K.MatchSpec

theorem Check.reflectChecker_armsSpec : Check.reflectChecker.ArmsSpec where
  peel := by
    intro q rows Δ C Γ Φ R p path arms a b ε g hc
    exact Check.checkArmsAt_reflectPeel (show Check.checkArmsAt q rows Δ C Γ Φ R p path arms a b ε g = true from hc)
  unknown := by
    intro q rows Δ C Γ Φ R p path arms a b ε
    show Check.checkArmsAt q rows Δ C Γ Φ R p path arms a b ε .unknown = false
    rw [Check.checkArmsAt.eq_def]; simp
  plain_inv := by
    intro q rows Δ C Γ Φ R p path alts body rest a b ε h gb gr hc
    exact Check.checkArmsAt_plain (show Check.checkArmsAt q rows Δ C Γ Φ R p path (.cons alts none body rest) a b ε
      (.node .Arms_plain h [gb, gr]) = true from hc)
  guarded_inv := by
    intro q rows Δ C Γ Φ R p path alts guard body rest a b ε h gg gb gr hc
    exact Check.checkArmsAt_guarded (show Check.checkArmsAt q rows Δ C Γ Φ R p path (.cons alts (some guard) body rest)
      a b ε (.node .Arms_guarded h [gg, gb, gr]) = true from hc)
  matchE_inv := by
    intro q rows Δ C Γ Φ R p path b s arms a ε h gs ga hc
    change Check.checkExprAt q rows Δ C Γ Φ R p path (.matchE b s arms) a ε (.node .E_Match h [gs, ga]) = true at hc
    exact ⟨Check.checkExprAt_matchE_ty hc, Check.checkExprAt_matchE hc⟩

theorem Expr.reflectReadsPeeled_matchE (B : ReflectBodyEnv) (b : Ty) (s : Expr) (arms : Arms) :
    Expr.ReflectReadsPeeled B (.matchE b s arms) := by
  intro E path g
  simp only [Expr.reflectCases?, Check.Guide.reflectPeel_idem]

private theorem guideSupport_two {s : List Atom} {r : Rule} {h : Hints} {g1 g2 : Guide}
    (hs : (Guide.node r h [g1, g2]).Support s) : h.Support s ∧ g1.Support s ∧ g2.Support s := by
  simp only [Check.Guide.Support, Check.GuidesSupport] at hs
  exact ⟨hs.1, hs.2.1, hs.2.2.1⟩

private theorem guideSupport_three {s : List Atom} {r : Rule} {h : Hints} {g1 g2 g3 : Guide}
    (hs : (Guide.node r h [g1, g2, g3]).Support s) : h.Support s ∧ g1.Support s ∧ g2.Support s ∧ g3.Support s := by
  simp only [Check.Guide.Support, Check.GuidesSupport] at hs
  exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩

/-- 本体の結果の型を束縛の数だけずらしても、結果の位置の対応は変わらない。 -/
private theorem atExpected_unshift {o : ReflectSlotOut} {b : Ty} {n : Nat}
    (h : o.AtExpectedSlot (b.shiftV n 0).erase.reflectSlot) : o.AtExpectedSlot b.erase.reflectSlot := by
  intro c hc
  have h1 := h c hc
  rw [ErasedTy.reflectSlot_erase, Ty.reflectSlot_shiftV] at h1
  rw [ErasedTy.reflectSlot_erase]
  exact h1

/-- 腕の一つの結果（本体の場合に経路の条件を付けた場合と、残りの腕の場合の連結）の条件。 -/
private theorem armResult {S : List SortSlot} {b : Ty} {here : Pred} {ob orest : ReflectSlotOut}
    {obs : List MetricObligation} (hh : Pred.TypeArgsSafe S here)
    (hb : ReflectSlotOut.Safe S ob ∧ ob.AtExpectedSlot b.erase.reflectSlot) (hr : ReflectTypedResult S b orest)
    (hobs : ∀ x ∈ obs, MetricObligation.ArgsSafe S x) :
    ReflectTypedResult S b
      { cases := reflectLive (ob.cases.map (ReflectSlotCase.guarded here)) ++ orest.cases,
        obligations := obs ++ ob.obligations ++ orest.obligations } := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨c1, hc1, rfl⟩ := List.mem_map.mp (reflectLive_mem hc)
      exact ReflectSlotCase.guarded_safe hh (hb.1.1 c1 hc1)
    · exact hr.1.1 c hc
  · intro x hx
    simp only [List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact hobs x hx
    · exact hb.1.2 x hx
    · exact hr.1.2 x hx
  · intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨c1, hc1, rfl⟩ := List.mem_map.mp (reflectLive_mem hc)
      exact hb.2 c1 hc1
    · exact hr.2 c hc

/-- 腕の複数の選択肢の結果（選択肢ごとの場合の連結と、残りの腕の場合の連結）の条件。 -/
private theorem armsSelResult {S : List SortSlot} {b : Ty} {α : Type} {rs : List α}
    (cs : α → List ReflectSlotCase) (os : α → List MetricObligation) {orest : ReflectSlotOut}
    (hrs : ∀ x ∈ rs, (∀ c ∈ cs x, ReflectSlotCase.Safe S c) ∧ (∀ ob ∈ os x, MetricObligation.ArgsSafe S ob) ∧
      ∀ c ∈ cs x, SlotCompatible c.2.2.reflectSlot b.erase.reflectSlot)
    (hr : ReflectTypedResult S b orest) :
    ReflectTypedResult S b
      { cases := rs.flatMap cs ++ orest.cases, obligations := rs.flatMap os ++ orest.obligations } := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨x, hx, hcx⟩ := List.mem_flatMap.mp hc
      exact (hrs x hx).1 c hcx
    · exact hr.1.1 c hc
  · intro ob hob
    rcases List.mem_append.mp hob with hob | hob
    · obtain ⟨x, hx, hobx⟩ := List.mem_flatMap.mp hob
      exact (hrs x hx).2.1 ob hobx
    · exact hr.1.2 ob hob
  · intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨x, hx, hcx⟩ := List.mem_flatMap.mp hc
      exact (hrs x hx).2.2 c hcx
    · exact hr.2 c hc

/-! ## 腕の列 -/

/-- 空の腕の列: 写しの結果は場合も義務も無い。 -/
theorem Arms.ReflectTypedFor.nil {K : ReflectChecker} {S : List SortSlot} {B : ReflectBodyEnv}
    {Renv : ReflectEnv} : Arms.nil.ReflectTypedFor K S B Renv := by
  intro q rows Δ C Γ Φ R p path' b ε E path st sr excl g o _ _ _ _ _ _ _ _ _ _ _ ho
  unfold Arms.reflectCases? at ho
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp ho
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> intro x hx <;> cases hx

theorem Arms.ReflectTyped.nil {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} :
    Arms.nil.ReflectTyped S B Renv :=
  Arms.ReflectTypedFor.nil (K := Check.reflectChecker)

/-- guard の無い腕: 選択肢が一つか束縛の無い選択肢の列なら、その条件 `c` と束縛で本体を経路 `excl ∧ c` で写し、残りの腕を
除外の条件 `excl ∧ ¬c` で写す。束縛する選択肢が複数なら、選択肢ごとの選ぶ条件 `Sᵢ` と束縛で本体を経路 `excl ∧ Sᵢ` で
写し、残りの腕を除外の条件 `excl ∧ ¬⋁ᵢ Sᵢ` で写す。本体は束縛を積んだ文脈 `bindParams Γ δ` で検査される。 -/
theorem Arms.ReflectTypedFor.cons_plain {K : ReflectChecker} (hA : K.ArmsSpec)
    {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv}
    {alts : List Alternative} {body : Block} {rest : Arms} (ihb : body.ReflectTypedFor K S B Renv)
    (ihr : rest.ReflectTypedFor K S B Renv) : (Arms.cons alts none body rest).ReflectTypedFor K S B Renv := by
  intro q rows Δ C Γ Φ R p path' b ε E path st sr excl g o hD hV hE hok hsup hsr hes hpath hexcl hst hc ho
  have hok' : body.reflectOk Renv (decide (p = .tail)) = true ∧ rest.reflectOk Renv (decide (p = .tail)) = true := by
    simpa only [Arms.reflectOk, Bool.and_eq_true] using hok
  have hpeel := hA.peel hc
  unfold Arms.reflectCases? at ho
  replace ho := Option.bind_eq_some_iff.mp ho
  obtain ⟨gs, hgs, ho⟩ := ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr, hn, hl⟩
  · rw [hpeel] at hu
    subst hu
    rw [hA.unknown] at hc
    cases hc
  · rw [hpeel] at hn
    subst hn
    simp only [List.mem_singleton] at hr
    subst hr
    obtain ⟨gb, gr, rfl⟩ : ∃ gb gr, gs = [gb, gr] := by
      match gs, hl with
      | [gb, gr], _ => exact ⟨gb, gr, rfl⟩
    obtain ⟨δ, hδ, ⟨Φ', hcb⟩, ⟨Φ'', hcr⟩⟩ := hA.plain_inv hc
    have hs := guideSupport_two hsup.guide
    have hδs : Ty.SupportList (· ∈ q.formation.atoms) δ :=
      CheckPatterns.altsTy_support hsup.input ((Ty.support_shiftV_iff _ _ _ _).mpr hsr) hδ
    have hslots := Arms.bindSlots_of_altsTy (st := st) hD.patterns hsup.input hsr hδ
    have hbody : ∀ (bs : List (Option Term × Ty)) (pth : Pred), ReflectBindsSafe S bs → Pred.TypeArgsSafe S pth →
        δ.map Ty.reflectSlot = bs.map (fun x => x.2.reflectSlot) → ∀ ob,
        body.reflectCases? B (E.pushAll bs) (reflectPathWith path pth) gb = some ob →
        ReflectSlotOut.Safe S ob ∧ ob.AtExpectedSlot b.erase.reflectSlot := by
      intro bs pth hbs hpth hsl ob hob
      have h1 := ihb q rows (localExtend δ.length Δ) C (bindParams Γ δ) Φ' (R.map (Ty.shiftV δ.length 0)) p
        (child path' 0) (b.shiftV δ.length 0) (ε.shiftV δ.length 0) (E.pushAll bs) (reflectPathWith path pth) gb ob
        (hD.pushAll bs) (hV.pushAll hsl) (hE.pushBinds hbs) hok'.1
        ⟨Check.CtxSupport.bind hsup.ctx hδs, CheckSupportForReflection.ret_shift hsup.ret _ 0,
          (Ty.support_shiftV_iff _ _ _ _).mpr hsup.ty, hs.2.1, hsup.input⟩ hes.2.1
        (reflectPathWith_safe hpath hpth) hcb hob
      exact ⟨h1.1, atExpected_unshift h1.2⟩
    have hrest : ∀ ex, Pred.TypeArgsSafe S ex → ∀ or',
        rest.reflectCases? B E path st sr ex gr = some or' → ReflectTypedResult S b or' :=
      fun ex hex or' hor => ihr q rows Δ C Γ Φ'' R p (child path' 1) b ε E path st sr ex gr or' hD hV hE hok'.2
        ⟨hsup.ctx, hsup.ret, hsup.ty, hs.2.2, hsup.input⟩ hsr hes.2.2 hpath hex hst hcr hor
    cases halt : reflectAlternatives? B st sr alts with
    | some cb =>
      obtain ⟨c, bs⟩ := cb
      rw [halt] at ho
      dsimp only at ho
      obtain ⟨ob, hob, ho⟩ := Option.bind_eq_some_iff.mp ho
      obtain ⟨or', hor, rfl⟩ := Option.map_eq_some_iff.mp ho
      have hcs := reflectAlternatives?_safe hst halt
      have hhere := reflectAnd_typeArgsSafe hexcl hcs.1
      have hb := hbody bs _ hcs.2 hhere (hslots.1 c bs halt) ob hob
      have hr := hrest _ (reflectAnd_typeArgsSafe hexcl (reflectNot_typeArgsSafe hcs.1)) or' hor
      have := armResult (obs := []) hhere hb hr (fun x hx => by cases hx)
      simpa using this
    | none =>
      rw [halt] at ho
      dsimp only at ho
      obtain ⟨sel, hsel, ho⟩ := Option.bind_eq_some_iff.mp ho
      obtain ⟨rs, hrs, ho⟩ := Option.bind_eq_some_iff.mp ho
      obtain ⟨or', hor, rfl⟩ := Option.map_eq_some_iff.mp ho
      have hsels := reflectAltSelections?_safe hst hsel
      have hex : Pred.TypeArgsSafe S (reflectAnd excl (reflectNot (reflectOrList (sel.map Prod.fst)))) := by
        refine reflectAnd_typeArgsSafe hexcl (reflectNot_typeArgsSafe (reflectOrList_typeArgsSafe _ ?_))
        intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact (hsels y hy).1
      refine armsSelResult Prod.fst Prod.snd ?_ (hrest _ hex or' hor)
      intro x hx
      obtain ⟨⟨si, bs⟩, hy, hx'⟩ := reflectMapM_mem hrs x hx
      obtain ⟨ob, hob, rfl⟩ := Option.map_eq_some_iff.mp hx'
      have hhere := reflectAnd_typeArgsSafe hexcl (hsels _ hy).1
      have hb := hbody bs _ (hsels _ hy).2 hhere (hslots.2 sel hsel _ hy) ob hob
      refine ⟨?_, hb.1.2, ?_⟩
      · intro c hc
        obtain ⟨c1, hc1, rfl⟩ := List.mem_map.mp (reflectLive_mem hc)
        exact ReflectSlotCase.guarded_safe hhere (hb.1.1 c1 hc1)
      · intro c hc
        obtain ⟨c1, hc1, rfl⟩ := List.mem_map.mp (reflectLive_mem hc)
        exact hb.2 c1 hc1

theorem Arms.ReflectTyped.cons_plain {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv}
    {alts : List Alternative} {body : Block} {rest : Arms} (ihb : body.ReflectTyped S B Renv)
    (ihr : rest.ReflectTyped S B Renv) : (Arms.cons alts none body rest).ReflectTyped S B Renv :=
  Arms.ReflectTypedFor.cons_plain Check.reflectChecker_armsSpec ihb ihr

/-- guard のある腕: 選択肢の条件 `Sᵢ`（選択肢が一つなら照合の条件 `c`）と束縛で、guard を経路 `excl ∧ Sᵢ` で写し、その
真の条件 `Gᵢ` を足した経路 `excl ∧ Sᵢ ∧ Gᵢ` で本体を写す。残りの腕は除外の条件 `excl ∧ ¬⋁ᵢ (Sᵢ ∧ Gᵢ)`（選択肢が一つなら
`excl ∧ ¬(c ∧ G)`）で写す。最初に照合した選択肢の guard が偽なら、同じ腕の別の選択肢でなく残りの腕へ進む（除外の条件は
選択肢ごとの `Sᵢ ∧ Gᵢ` の和の否定であり、`Sᵢ` の和の否定ではない）。guard は束縛を積んだ文脈の継続を隠した文脈で、真偽値の
篩型で検査される。 -/
theorem Arms.ReflectTypedFor.cons_guarded {K : ReflectChecker} (hA : K.ArmsSpec)
    {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv}
    {alts : List Alternative} {ge : Expr} {body : Block} {rest : Arms} (ihg : ge.ReflectTypedFor K S B Renv)
    (ihb : body.ReflectTypedFor K S B Renv) (ihr : rest.ReflectTypedFor K S B Renv) :
    (Arms.cons alts (some ge) body rest).ReflectTypedFor K S B Renv := by
  intro q rows Δ C Γ Φ R p path' b ε E path st sr excl g o hD hV hE hok hsup hsr hes hpath hexcl hst hc ho
  have hok' : ge.reflectOk Renv false = true ∧ body.reflectOk Renv (decide (p = .tail)) = true ∧
      rest.reflectOk Renv (decide (p = .tail)) = true := by
    simpa only [Arms.reflectOk, Bool.and_eq_true, and_assoc] using hok
  have hpeel := hA.peel hc
  unfold Arms.reflectCases? at ho
  replace ho := Option.bind_eq_some_iff.mp ho
  obtain ⟨gs, hgs, ho⟩ := ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr, hn, hl⟩
  · rw [hpeel] at hu
    subst hu
    rw [hA.unknown] at hc
    cases hc
  · rw [hpeel] at hn
    subst hn
    simp only [List.mem_singleton] at hr
    subst hr
    obtain ⟨gg, gb, gr, rfl⟩ : ∃ gg gb gr, gs = [gg, gb, gr] := by
      match gs, hl with
      | [gg, gb, gr], _ => exact ⟨gg, gb, gr, rfl⟩
    obtain ⟨δ, hδ, ⟨Φg, hcg⟩, ⟨Φ', hcb⟩, hcr⟩ := hA.guarded_inv hc
    have hs := guideSupport_three hsup.guide
    have hδs : Ty.SupportList (· ∈ q.formation.atoms) δ :=
      CheckPatterns.altsTy_support hsup.input ((Ty.support_shiftV_iff _ _ _ _).mpr hsr) hδ
    have hslots := Arms.bindSlots_of_altsTy (st := st) hD.patterns hsup.input hsr hδ
    -- guard: 束縛を積んだ環境で、継続を隠した文脈の検査に当てる。
    have hguard : ∀ (bs : List (Option Term × Ty)) (pth : Pred), ReflectBindsSafe S bs → Pred.TypeArgsSafe S pth →
        δ.map Ty.reflectSlot = bs.map (fun x => x.2.reflectSlot) → ∀ og,
        ge.reflectCases? B (E.pushAll bs) (reflectPathWith path pth) gg = some og → ReflectSlotOut.Safe S og := by
      intro bs pth hbs hpth hsl og hog
      have hsupg : CheckSupportForReflection q (hideConts (bindParams Γ δ)) none
          (.refined (.base .boolean) (hh.pred 0)) gg :=
        ⟨CheckFormation.CtxSupport.hideConts (Check.CtxSupport.bind hsup.ctx hδs), (fun r hr => by cases hr),
          (by simp [Ty.Support]), hs.2.1, hsup.input⟩
      exact (ihg q rows (localExtend δ.length Δ) C (hideConts (bindParams Γ δ)) Φg none .other (child path' 0)
        (.refined (.base .boolean) (hh.pred 0)) Eff.empty (E.pushAll bs) (reflectPathWith path pth) gg og
        (hD.pushAll bs) (hV.pushAll hsl).hideConts (hE.pushBinds hbs) (by simpa using hok'.1) hsupg hes.1
        (reflectPathWith_safe hpath hpth) hcg hog).1
    have hbody : ∀ (bs : List (Option Term × Ty)) (pth : Pred), ReflectBindsSafe S bs → Pred.TypeArgsSafe S pth →
        δ.map Ty.reflectSlot = bs.map (fun x => x.2.reflectSlot) → ∀ ob,
        body.reflectCases? B (E.pushAll bs) (reflectPathWith path pth) gb = some ob →
        ReflectSlotOut.Safe S ob ∧ ob.AtExpectedSlot b.erase.reflectSlot := by
      intro bs pth hbs hpth hsl ob hob
      have h1 := ihb q rows (localExtend δ.length Δ) C (bindParams Γ δ) Φ' (R.map (Ty.shiftV δ.length 0)) p
        (child path' 1) (b.shiftV δ.length 0) (ε.shiftV δ.length 0) (E.pushAll bs) (reflectPathWith path pth) gb ob
        (hD.pushAll bs) (hV.pushAll hsl) (hE.pushBinds hbs) hok'.2.1
        ⟨Check.CtxSupport.bind hsup.ctx hδs, CheckSupportForReflection.ret_shift hsup.ret _ 0,
          (Ty.support_shiftV_iff _ _ _ _).mpr hsup.ty, hs.2.2.1, hsup.input⟩ hes.2.1
        (reflectPathWith_safe hpath hpth) hcb hob
      exact ⟨h1.1, atExpected_unshift h1.2⟩
    have hrest : ∀ ex, Pred.TypeArgsSafe S ex → ∀ or',
        rest.reflectCases? B E path st sr ex gr = some or' → ReflectTypedResult S b or' :=
      fun ex hex or' hor => ihr q rows Δ C Γ Φ R p (child path' 2) b ε E path st sr ex gr or' hD hV hE hok'.2.2
        ⟨hsup.ctx, hsup.ret, hsup.ty, hs.2.2.2, hsup.input⟩ hsr hes.2.2 hpath hex hst hcr hor
    cases halt : reflectAlternatives? B st sr alts with
    | some cb =>
      obtain ⟨c, bs⟩ := cb
      rw [halt] at ho
      dsimp only at ho
      obtain ⟨og, hog, ho⟩ := Option.bind_eq_some_iff.mp ho
      obtain ⟨pg, hpg, ho⟩ := Option.bind_eq_some_iff.mp ho
      obtain ⟨ob, hob, ho⟩ := Option.bind_eq_some_iff.mp ho
      obtain ⟨or', hor, rfl⟩ := Option.map_eq_some_iff.mp ho
      have hcs := reflectAlternatives?_safe hst halt
      have hsl := hslots.1 c bs halt
      have hgo := hguard bs _ hcs.2 (reflectAnd_typeArgsSafe hexcl hcs.1) hsl og hog
      have hpgs : Pred.TypeArgsSafe S pg := reflectCasesPred?_safe hgo.1 hpg
      have hcg := reflectAnd_typeArgsSafe hcs.1 hpgs
      have hhere := reflectAnd_typeArgsSafe hexcl hcg
      have hb := hbody bs _ hcs.2 hhere hsl ob hob
      have hr := hrest _ (reflectAnd_typeArgsSafe hexcl (reflectNot_typeArgsSafe hcg)) or' hor
      exact armResult hhere hb hr hgo.2
    | none =>
      rw [halt] at ho
      dsimp only at ho
      obtain ⟨sel, hsel, ho⟩ := Option.bind_eq_some_iff.mp ho
      obtain ⟨rs, hrs, ho⟩ := Option.bind_eq_some_iff.mp ho
      obtain ⟨or', hor, rfl⟩ := Option.map_eq_some_iff.mp ho
      have hsels := reflectAltSelections?_safe hst hsel
      -- 選択肢ごとの結果: 選ぶ条件と guard の真の条件の連言 `Sᵢ ∧ Gᵢ` と、本体の場合と、guard と本体の義務。
      have hmem : ∀ x ∈ rs, Pred.TypeArgsSafe S x.1 ∧ (∀ c ∈ x.2.1, ReflectSlotCase.Safe S c) ∧
          (∀ ob ∈ x.2.2, MetricObligation.ArgsSafe S ob) ∧
          ∀ c ∈ x.2.1, SlotCompatible c.2.2.reflectSlot b.erase.reflectSlot := by
        intro x hx
        obtain ⟨⟨si, bs⟩, hy, hx'⟩ := reflectMapM_mem hrs x hx
        dsimp only at hx'
        obtain ⟨og, hog, hx'⟩ := Option.bind_eq_some_iff.mp hx'
        obtain ⟨pg, hpg, hx'⟩ := Option.bind_eq_some_iff.mp hx'
        obtain ⟨ob, hob, rfl⟩ := Option.map_eq_some_iff.mp hx'
        have hsi := (hsels _ hy).1
        have hsl := hslots.2 sel hsel _ hy
        have hgo := hguard bs _ (hsels _ hy).2 (reflectAnd_typeArgsSafe hexcl hsi) hsl og hog
        have hpgs : Pred.TypeArgsSafe S pg := reflectCasesPred?_safe hgo.1 hpg
        have hsg := reflectAnd_typeArgsSafe hsi hpgs
        have hhere := reflectAnd_typeArgsSafe hexcl hsg
        have hb := hbody bs _ (hsels _ hy).2 hhere hsl ob hob
        refine ⟨hsg, ?_, ?_, ?_⟩
        · intro c hc
          obtain ⟨c1, hc1, rfl⟩ := List.mem_map.mp (reflectLive_mem hc)
          exact ReflectSlotCase.guarded_safe hhere (hb.1.1 c1 hc1)
        · intro ob' hob'
          rcases List.mem_append.mp hob' with hob' | hob'
          · exact hgo.2 ob' hob'
          · exact hb.1.2 ob' hob'
        · intro c hc
          obtain ⟨c1, hc1, rfl⟩ := List.mem_map.mp (reflectLive_mem hc)
          exact hb.2 c1 hc1
      have hex : Pred.TypeArgsSafe S (reflectAnd excl (reflectNot (reflectOrList (rs.map Prod.fst)))) := by
        refine reflectAnd_typeArgsSafe hexcl (reflectNot_typeArgsSafe (reflectOrList_typeArgsSafe _ ?_))
        intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact (hmem y hy).1
      exact armsSelResult (fun r => r.2.1) (fun r => r.2.2)
        (fun x hx => ⟨(hmem x hx).2.1, (hmem x hx).2.2.1, (hmem x hx).2.2.2⟩) (hrest _ hex or' hor)

theorem Arms.ReflectTyped.cons_guarded {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv}
    {alts : List Alternative} {ge : Expr} {body : Block} {rest : Arms} (ihg : ge.ReflectTyped S B Renv)
    (ihb : body.ReflectTyped S B Renv) (ihr : rest.ReflectTyped S B Renv) :
    (Arms.cons alts (some ge) body rest).ReflectTyped S B Renv :=
  Arms.ReflectTypedFor.cons_guarded Check.reflectChecker_armsSpec ihg ihb ihr

/-! ## `match` の式 -/

/-- `match` の式: 照合する式の言明を `E_Match` の節点の子の案内と案内の型 `h.ty 0` で当て、その結果の各場合について、
照合する値の項と `h.ty 0` を積んだ環境と、照合する値を積んだ文脈 `Γ.extend (h.ty 0)` で、腕の列の言明を照合する型
`h.ty 0`（型付けの側は `(h.ty 0).shiftV 1 0`）、除外の条件 `.truth`、場合の guard を足した経路で当てる。照合する値は、
照合する式の結果の安全と `h.ty 0` への一方向の位置の対応から安全である。注釈の型は検査の型に等しい。 -/
theorem Expr.ReflectTypedFor.matchE {K : ReflectChecker} (hK : K.CoreSpec) (hA : K.ArmsSpec)
    {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {b : Ty} {s : Expr}
    {arms : Arms} (ihs : s.ReflectTypedFor K S B Renv) (iha : arms.ReflectTypedFor K S B Renv) :
    (Expr.matchE b s arms).ReflectTypedFor K S B Renv := by
  intro q rows Δ C Γ Φ R p path' a ε E path g
  refine Expr.ReflectTypedAtFor.of_peeled hK (Expr.reflectReadsPeeled_matchE B b s arms) ?_ g a ε
  intro a ε g hp o hD hV hE hok hsup hes hpath hc ho
  have hok' : s.reflectOk Renv false = true ∧ arms.reflectOk Renv (decide (p = .tail)) = true := by
    simpa only [Expr.reflectOk, Bool.and_eq_true] using hok
  unfold Expr.reflectCases? at ho
  rw [hp] at ho
  split at ho
  · next h gs ga =>
    obtain ⟨hba, hcs, hca⟩ := hA.matchE_inv hc
    have hs := guideSupport_two hsup.guide
    have hts : (h.ty 0).Support (· ∈ q.formation.atoms) := hs.1.ty 0
    have hba' := (CheckCompare.rawTyEq_spec hes.1 hsup.ty).mp hba
    subst hba'
    obtain ⟨os, hos, ho⟩ := Option.bind_eq_some_iff.mp ho
    obtain ⟨rs, hrs, rfl⟩ := Option.map_eq_some_iff.mp ho
    have hso : ReflectTypedResult S (h.ty 0) os :=
      ihs q rows Δ C Γ Φ R .other (child path' 0) (h.ty 0) ε E path gs os hD hV hE (by simpa using hok'.1)
        ⟨hsup.ctx, hsup.ret, hts, hs.2.1, hsup.input⟩ hes.2.1 hpath hcs hos
    have harm : ∀ c ∈ os.cases, ∀ oa,
        arms.reflectCases? B (E.push c.2.1 (h.ty 0)) (reflectPathWith path c.1) c.2.1 (h.ty 0) .truth ga = some oa →
        ReflectTypedResult S (b.shiftV 1 0) oa := by
      intro c hc' oa hoa
      exact iha q rows (localExtend 1 Δ) C (Γ.extend (h.ty 0)) (Φ.map Pred.lift) (R.map (Ty.shiftV 1 0)) p
        (child path' 1) (b.shiftV 1 0) (ε.shiftV 1 0) (E.push c.2.1 (h.ty 0)) (reflectPathWith path c.1) c.2.1 (h.ty 0)
        .truth ga oa (hD.push _ _) (hV.push _ _) (hE.push_cases_compatible hso.1 hso.2 c hc') hok'.2
        ⟨CheckFormation.CtxSupport.extend hsup.ctx hts, CheckSupportForReflection.ret_shift hsup.ret 1 0,
          (Ty.support_shiftV_iff _ _ _ _).mpr hsup.ty, hs.2.2, hsup.input⟩
        hts hes.2.2 (reflectPathWith_safe hpath (hso.1.1 c hc').1) trivial
        ((hso.1.1 c hc').2.of_compatible (hso.2 c hc')) hca hoa
    have hmem : ∀ x ∈ rs, ∃ c ∈ os.cases, ∃ oa,
        arms.reflectCases? B (E.push c.2.1 (h.ty 0)) (reflectPathWith path c.1) c.2.1 (h.ty 0) .truth ga = some oa ∧
        x = (reflectLive (oa.cases.map (ReflectSlotCase.guarded c.1)), oa.obligations) := by
      intro x hx
      obtain ⟨⟨gc, te, ty⟩, hc', hx'⟩ := reflectMapM_mem hrs x hx
      obtain ⟨oa, hoa, rfl⟩ := Option.map_eq_some_iff.mp hx'
      exact ⟨(gc, te, ty), hc', oa, hoa, rfl⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro c hc'
      obtain ⟨x, hx, hcx⟩ := List.mem_flatMap.mp hc'
      obtain ⟨c0, hc0, oa, hoa, rfl⟩ := hmem x hx
      obtain ⟨c1, hc1, rfl⟩ := List.mem_map.mp (reflectLive_mem hcx)
      exact ReflectSlotCase.guarded_safe (hso.1.1 c0 hc0).1 ((harm c0 hc0 oa hoa).1.1 c1 hc1)
    · intro ob hob
      rcases List.mem_append.mp hob with hob | hob
      · exact hso.1.2 ob hob
      · obtain ⟨x, hx, hobx⟩ := List.mem_flatMap.mp hob
        obtain ⟨c0, hc0, oa, hoa, rfl⟩ := hmem x hx
        exact (harm c0 hc0 oa hoa).1.2 ob hobx
    · intro c hc'
      obtain ⟨x, hx, hcx⟩ := List.mem_flatMap.mp hc'
      obtain ⟨c0, hc0, oa, hoa, rfl⟩ := hmem x hx
      obtain ⟨c1, hc1, rfl⟩ := List.mem_map.mp (reflectLive_mem hcx)
      exact atExpected_unshift (n := 1) (harm c0 hc0 oa hoa).2 c1 hc1
  · cases ho

theorem Expr.ReflectTyped.matchE {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {b : Ty} {s : Expr}
    {arms : Arms} (ihs : s.ReflectTyped S B Renv) (iha : arms.ReflectTyped S B Renv) :
    (Expr.matchE b s arms).ReflectTyped S B Renv :=
  Expr.ReflectTypedFor.matchE Check.reflectChecker_coreSpec Check.reflectChecker_armsSpec ihs iha

end Benitoite.Release.Refinement.Surface
