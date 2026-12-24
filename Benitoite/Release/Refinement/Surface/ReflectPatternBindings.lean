import Benitoite.Release.Refinement.Surface.ReflectRecordPattern

/-! # パターンの束縛の対応を、局所の列を伸ばす所で使う

全てのパターンについての束縛の sort の位置の対応（`Pattern.reflectBindSlots_all`）を、実際に局所の列を伸ばす所に当てる。

- `bindPat`・`lastPat` は注釈の型 `t` で照合し、型付けも同じ型で束縛の型を求める（`k = 0`。
  `Pattern.reflectBindSlots_here`）。`match` の腕は、写しが照合する型 `sr` で照合し、型付けは照合する値を文脈に積んだ後の
  `sr.shiftV 1 0` で照合する（`k = 1`。`Pattern.reflectBindSlots_scrutinee`）。
- `lastPat` は束縛を続きに渡さないので、照合の条件の安全だけを使う（`Block.ReflectTyped.lastPat`）。`bindPat` は、
  見える局所の対応（束縛の対応から）、環境の安全（照合の安全から）、宣言の対応（局所によらない）を別々に示して、続きの
  言明に渡す（`Block.ReflectTyped.bindPat`）。sort の列の等しさから項の安全を導くことはしない。
- 腕の選択肢: 型付けの選択肢の列の成功（`CheckPatterns.altsTy`）から、各選択肢の束縛型の計算と並べ替えを取り出し
  （`CheckPatterns.altsTy_each`・`CheckPatterns.altsTy_head`）、位置の列で選ぶ列の一般の補題（`selectSlots_map_eq`）と、
  選ぶ条件が束縛を変えないこと（`reflectSelectConds_snd`）で、写しの選択肢の束縛の対応を得る
  （`reflectAlternatives?_bindSlots`・`reflectAltSelections?_bindSlots`）。空の選択肢の列は、`altsTy` が先頭の選択肢を
  求めるので型付けが断る。
-/

namespace Benitoite.Release.Refinement.Surface
open Check CheckAdmissible

/-! ## 照合する型のずらし -/

/-- `bindPat`・`lastPat` の束縛の対応（`k = 0`）: 写しと型付けが同じ注釈の型で照合する。 -/
theorem Pattern.reflectBindSlots_here {q : Check.Input} {B : ReflectBodyEnv} {pat : Pattern} {t : Ty}
    {st : Option Term} {δ : List Ty} {pr : Pred} {bs : List (Option Term × Ty)}
    (hD : ReflectPatternDeclsAgree q B) (hq : q.formation.Sound q.D.core) (ht : t.Support (· ∈ q.formation.atoms))
    (hδ : CheckPatterns.surfacePatTy q.formation q.D pat t = some δ) (hr : pat.reflectMatch? B st t = some (pr, bs)) :
    δ.map Ty.reflectSlot = bs.map fun x => x.2.reflectSlot :=
  Pattern.reflectBindSlots_all q B pat 0 t st δ pr bs hD hq ht (by rw [Ty.shiftV_zero]; exact hδ) hr

/-- `match` の腕の束縛の対応（`k = 1`）: 写しは照合する型 `sr` で、型付けは照合する値を文脈に積んだ後の型
`sr.shiftV 1 0` で照合する（`Arms.ReflectTyped` の照合する型）。 -/
theorem Pattern.reflectBindSlots_scrutinee {q : Check.Input} {B : ReflectBodyEnv} {pat : Pattern} {sr : Ty}
    {st : Option Term} {δ : List Ty} {pr : Pred} {bs : List (Option Term × Ty)}
    (hD : ReflectPatternDeclsAgree q B) (hq : q.formation.Sound q.D.core) (hs : sr.Support (· ∈ q.formation.atoms))
    (hδ : CheckPatterns.surfacePatTy q.formation q.D pat (sr.shiftV 1 0) = some δ)
    (hr : pat.reflectMatch? B st sr = some (pr, bs)) :
    δ.map Ty.reflectSlot = bs.map fun x => x.2.reflectSlot :=
  Pattern.reflectBindSlots_all q B pat 1 sr st δ pr bs hD hq hs hδ hr

/-! ## 位置の列で選ぶ -/

/-- 位置ごとに対応する二つの列から同じ位置の列で選べば、選んだ列も位置ごとに対応する。位置の列に重複や抜けがあってもよい
（選択肢が腕の束縛を過不足なく並べ替えること `Perm` は、型付けの側の条件で、ここでは求めない）。 -/
theorem selectSlots_map_eq {α β γ : Type} {xs : List α} {ys : List β} {xs' : List α} {ys' : List β}
    {slots : List Nat} {f : α → γ} {g : β → γ} (h : xs.map f = ys.map g)
    (hx : selectSlots xs slots = some xs') (hy : selectSlots ys slots = some ys') : xs'.map f = ys'.map g := by
  have e1 := selectSlots_map f xs slots
  have e2 := selectSlots_map g ys slots
  rw [hx, h, e2, hy] at e1
  simp only [Option.map_some, Option.some.injEq] at e1
  exact e1.symm

/-- 一方の列から選べれば、他方の列からも同じ位置の列で選べ、選んだ列は位置ごとに対応する。 -/
theorem selectSlots_map_eq_exists {α β γ : Type} {xs : List α} {ys : List β} {xs' : List α}
    {slots : List Nat} {f : α → γ} {g : β → γ} (h : xs.map f = ys.map g)
    (hx : selectSlots xs slots = some xs') : ∃ ys', selectSlots ys slots = some ys' ∧ xs'.map f = ys'.map g := by
  have e1 := selectSlots_map f xs slots
  rw [hx, h, selectSlots_map g ys slots] at e1
  cases hy : selectSlots ys slots with
  | none => rw [hy] at e1; cases e1
  | some ys' =>
    rw [hy] at e1
    simp only [Option.map_some, Option.some.injEq] at e1
    exact ⟨ys', rfl, e1.symm⟩

/-- 選択肢を選ぶ条件の列は、束縛を変えない（条件だけを前の選択肢の否定で強める）。 -/
theorem reflectSelectConds_snd {β : Type} : (p : Pred) → (rs : List (Pred × β)) →
    (reflectSelectConds p rs).map Prod.snd = rs.map Prod.snd
  | _, [] => rfl
  | p, (m, b) :: rest => by
    simp only [reflectSelectConds, List.map_cons, reflectSelectConds_snd _ rest]

/-! ## 型付けの選択肢の列 -/

/-- 空の選択肢の列は、先頭の選択肢が無いので型付けが断る。 -/
theorem CheckPatterns.altsTy_nil (q : CheckFormation.Input) (P : Refinement.Program) (a : Ty) :
    CheckPatterns.altsTy q P [] a = none := rfl

/-- 選択肢の列の型付けの束縛型は、先頭の選択肢の束縛型である（選択肢が一つのとき、全ての束縛が空のときに使う）。 -/
theorem CheckPatterns.altsTy_head {q : CheckFormation.Input} {P : Refinement.Program} {first : Alt} {rest : List Alt}
    {a : Ty} {δ : List Ty} (h : CheckPatterns.altsTy q P (first :: rest) a = some δ) :
    CheckPatterns.patTy q P first.pat a = some δ := by
  unfold CheckPatterns.altsTy at h
  obtain ⟨f, hf, h⟩ := Option.bind_eq_some_iff.mp h
  simp only [List.head?_cons, Option.some.injEq] at hf
  subst hf
  obtain ⟨γ, hg, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    exact hg
  · cases h

/-- 選択肢の列の型付けの成功から、各選択肢の束縛型の計算の成功、並べ替えの条件、腕の束縛の型の列への並べ替えを取り
出す（計算の結果を残す。`CheckPatterns.altsTy_sound` は計算の結果を捨てた関係を返す）。 -/
theorem CheckPatterns.altsTy_each {q : CheckFormation.Input} {P : Refinement.Program} {alts : List Alt} {a : Ty}
    {δ : List Ty} (hq : q.Sound P) (ha : a.Support (· ∈ q.atoms)) (h : CheckPatterns.altsTy q P alts a = some δ)
    {alt : Alt} (hm : alt ∈ alts) :
    ∃ γ, CheckPatterns.patTy q P alt.pat a = some γ ∧ alt.slots.Perm (List.range γ.length) ∧
      selectSlots γ alt.slots = some δ := by
  have hδs := CheckPatterns.altsTy_support hq ha h
  unfold CheckPatterns.altsTy at h
  obtain ⟨first, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨γ0, _, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · next hc =>
    simp only [Option.some.injEq] at h
    subst h
    cases alts with
    | nil => cases hm
    | cons f rest =>
      simp only [CheckPatterns.checkAlts, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
      -- 選択肢ごとの検査（`CheckPatterns.checkAlt`）を、定義の本体の形で読む。
      have hc' : (match CheckPatterns.patTy q P alt.pat a with
          | none => false
          | some γ => decide (alt.slots.Perm (List.range γ.length)) &&
              match selectSlots γ alt.slots with
              | none => false
              | some ds => CheckArguments.tysEq q.atoms ds γ0) = true := hc.2.2 alt hm
      cases hg : CheckPatterns.patTy q P alt.pat a with
      | none => simp [hg] at hc'
      | some γ =>
        simp only [hg, Bool.and_eq_true, decide_eq_true_eq] at hc'
        cases hs : selectSlots γ alt.slots with
        | none => simp [hs] at hc'
        | some ds =>
          have hds : Ty.SupportList (· ∈ q.atoms) ds :=
            Ty.SupportList.iff.mpr fun x hx =>
              Ty.SupportList.iff.mp (CheckPatterns.patTy_support hq ha hg) x
                (Benitoite.Release.Refinement.selectSlots_mem hs x hx)
          have he := CheckArguments.tysEq_sound hds hδs (by simpa only [hs] using hc'.2)
          exact ⟨γ, rfl, hc'.1, he ▸ hs⟩
  · cases h

/-! ## 写しの選択肢の束縛 -/

theorem option_mapM_cons_some {α β : Type} {g : α → Option β} {x : α} {xs : List α} {ys : List β}
    (h : (x :: xs).mapM g = some ys) : ∃ y ys', g x = some y ∧ xs.mapM g = some ys' ∧ ys = y :: ys' := by
  simp only [List.mapM_cons] at h
  cases hx : g x with
  | none => simp [hx] at h
  | some y =>
    cases hxs : xs.mapM g with
    | none => simp [hx, hxs] at h
    | some ys' =>
      simp [hx, hxs] at h
      exact ⟨y, ys', rfl, rfl, h.symm⟩

/-- 腕の選択肢の写し（`reflectAlternatives?`）の束縛は、型付けの腕の束縛型と位置ごとに同じ sort の位置を持つ。選択肢が
一つなら、その選択肢の照合の束縛（型付けの先頭の選択肢の束縛型）。複数なら、写しは全ての束縛が空のときだけ成功し、
先頭の選択肢の束縛の対応から腕の束縛型も空である。空の列は型付けが断る。 -/
theorem reflectAlternatives?_bindSlots {q : Check.Input} {B : ReflectBodyEnv} {sr : Ty} {st : Option Term}
    {δ : List Ty} {c : Pred} {bs : List (Option Term × Ty)}
    (hD : ReflectPatternDeclsAgree q B) (hq : q.formation.Sound q.D.core) (hs : sr.Support (· ∈ q.formation.atoms)) :
    (alts : List Alternative) →
    CheckPatterns.altsTy q.formation q.D.core (Alternative.toCoreList alts) (sr.shiftV 1 0) = some δ →
    reflectAlternatives? B st sr alts = some (c, bs) →
    δ.map Ty.reflectSlot = bs.map fun x => x.2.reflectSlot
  | [], hδ, _ => by
    rw [show Alternative.toCoreList [] = [] from rfl, CheckPatterns.altsTy_nil] at hδ
    cases hδ
  | [alt], hδ, hr => by
    have h1 := CheckPatterns.altsTy_head (first := alt.toCore) (rest := []) hδ
    simp only [reflectAlternatives?] at hr
    exact Pattern.reflectBindSlots_scrutinee hD hq hs h1 hr
  | alt1 :: alt2 :: rest, hδ, hr => by
    have h1 := CheckPatterns.altsTy_head (first := alt1.toCore) (rest := (alt2 :: rest).map Alternative.toCore) hδ
    simp only [reflectAlternatives?] at hr
    obtain ⟨rs, hrs, hr⟩ := Option.bind_eq_some_iff.mp hr
    split at hr
    · next hall =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨_, rfl⟩ := hr
      obtain ⟨r1, rs', hr1, _, rfl⟩ := option_mapM_cons_some hrs
      have hb := Pattern.reflectBindSlots_scrutinee hD hq hs h1 hr1
      have he : r1.2 = [] := by
        have := List.all_eq_true.mp hall r1 (by simp)
        simpa using this
      rw [he] at hb
      simpa using hb
    · cases hr

/-- 変数を束縛する選択肢を複数持つ腕の写し（`reflectAltSelections?`）の全ての結果について、選んだ束縛は型付けの腕の
束縛型と位置ごとに同じ sort の位置を持つ: 各選択肢の照合の束縛は型付けのその選択肢の束縛型に対応し（`k = 1`）、同じ
位置の列（`alt.slots`）で選ぶので、選んだ列も対応する。選ぶ条件は束縛を変えない。 -/
theorem reflectAltSelections?_bindSlots {q : Check.Input} {B : ReflectBodyEnv} {sr : Ty} {st : Option Term}
    {δ : List Ty} {alts : List Alternative} {sel : List (Pred × List (Option Term × Ty))}
    (hD : ReflectPatternDeclsAgree q B) (hq : q.formation.Sound q.D.core) (hs : sr.Support (· ∈ q.formation.atoms))
    (hδ : CheckPatterns.altsTy q.formation q.D.core (Alternative.toCoreList alts) (sr.shiftV 1 0) = some δ)
    (hr : reflectAltSelections? B st sr alts = some sel) :
    ∀ r ∈ sel, δ.map Ty.reflectSlot = r.2.map fun x => x.2.reflectSlot := by
  unfold reflectAltSelections? at hr
  obtain ⟨rs, hrs, rfl⟩ := Option.map_eq_some_iff.mp hr
  intro r hr'
  have h2 : r.2 ∈ rs.map Prod.snd := by
    rw [← reflectSelectConds_snd .truth rs]
    exact List.mem_map.mpr ⟨r, hr', rfl⟩
  obtain ⟨y, hy, hye⟩ := List.mem_map.mp h2
  obtain ⟨alt, halt, hg⟩ := reflectMapM_mem hrs y hy
  obtain ⟨⟨m, bs⟩, hm, hsel⟩ := Option.bind_eq_some_iff.mp hg
  obtain ⟨bs', hbs', rfl⟩ := Option.map_eq_some_iff.mp hsel
  obtain ⟨γ, hγ, _, hγs⟩ := CheckPatterns.altsTy_each hq ((Ty.support_shiftV_iff _ _ _ _).mpr hs) hδ
    (List.mem_map.mpr ⟨alt, halt, rfl⟩ : alt.toCore ∈ Alternative.toCoreList alts)
  have hb := Pattern.reflectBindSlots_scrutinee hD hq hs hγ hm
  rw [← hye]
  exact selectSlots_map_eq hb hγs hbs'

/-! ## `lastPat`・`bindPat` -/

private theorem guideSupport_one {s : List Atom} {r : Rule} {h : Hints} {g' : Guide}
    (hs : (Guide.node r h [g']).Support s) : h.Support s ∧ g'.Support s := by
  simp only [Check.Guide.Support, Check.GuidesSupport] at hs
  exact ⟨hs.1, hs.2.1⟩

/-- パターンで終わるブロックの検査（`B_LastPat` の節点）の成功: 注釈の型 `t` でパターンの束縛型が求まり、検査の型は
unit で、照合する式は `t` で検査される。 -/
theorem Check.checkBlockAt_lastPat {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx}
    {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {n : BindKind} {pat : Pattern} {t : Ty}
    {e : Expr} {a : Ty} {ε : Eff} {h : Hints} {ge : Guide}
    (hc : Check.checkBlockAt q rows Δ C Γ Φ R p path (.lastPat n pat t e) a ε (.node .B_LastPat h [ge]) = true) :
    (∃ δ, CheckPatterns.surfacePatTy q.formation q.D pat t = some δ) ∧
      CheckCompare.rawTyEq q.formation.atoms (.base .unit) a = true ∧
      Check.checkExprAt q rows Δ C Γ Φ R .other (child path 0) e t ε ge = true := by
  rw [Check.checkBlockAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  cases hδ : CheckPatterns.surfacePatTy q.formation q.D pat t with
  | none => simp [hδ] at hc
  | some δ =>
    simp only [hδ, Check.allChecks, Bool.and_eq_true, Bool.and_true] at hc
    exact ⟨⟨δ, rfl⟩, hc.1, hc.2.2.2.2⟩

/-- パターンの束縛の検査（`B_BindPat` の節点）の成功: 注釈の型 `t` でパターンの束縛型 `δ` が求まり、束縛する式は `t` で、
続きは束縛を積んだ文脈 `bindParams Γ δ` で検査される（写しが続きの前に積む束縛と同じ照合の型）。 -/
theorem Check.checkBlockAt_bindPat {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx}
    {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {n : BindKind} {pat : Pattern} {t : Ty}
    {e : Expr} {rest : Block} {a : Ty} {ε : Eff} {h : Hints} {ge gr : Guide}
    (hc : Check.checkBlockAt q rows Δ C Γ Φ R p path (.bindPat n pat t e rest) a ε (.node .B_BindPat h [ge, gr]) = true) :
    ∃ δ, CheckPatterns.surfacePatTy q.formation q.D pat t = some δ ∧
      Check.checkExprAt q rows Δ C Γ Φ R .other (child path 0) e t ε ge = true ∧
      Check.checkBlockAt q rows (localExtend δ.length Δ) C (bindParams Γ δ) (liftMany δ.length Φ)
        (R.map (Ty.shiftV δ.length 0)) p (child path 1) rest (a.shiftV δ.length 0) (ε.shiftV δ.length 0) gr = true := by
  rw [Check.checkBlockAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  cases hδ : CheckPatterns.surfacePatTy q.formation q.D pat t with
  | none => simp [hδ] at hc
  | some δ =>
    simp only [hδ, Check.allChecks, Bool.and_eq_true, Bool.and_true] at hc
    exact ⟨δ, rfl, hc.2.2.2.1, hc.2.2.2.2.1⟩

/-- パターンの束縛の組: パターンで終わるブロック（`B_LastPat`）とパターンの束縛（`B_BindPat`）の検査の成功の形。 -/
def ReflectChecker.PatSpec (K : ReflectChecker) : Prop :=
  (∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {n : BindKind} {pat : Pattern} {t : Ty} {e : Expr} {a : Ty} {ε : Eff} {h : Hints}
    {ge : Guide},
    K.checkBlockAt q rows Δ C Γ Φ R p path (.lastPat n pat t e) a ε (.node .B_LastPat h [ge]) = true →
    (∃ δ, CheckPatterns.surfacePatTy q.formation q.D pat t = some δ) ∧
      CheckCompare.rawTyEq q.formation.atoms (.base .unit) a = true ∧
      K.checkExprAt q rows Δ C Γ Φ R .other (child path 0) e t ε ge = true) ∧
  (∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {n : BindKind} {pat : Pattern} {t : Ty} {e : Expr} {rest : Block} {a : Ty}
    {ε : Eff} {h : Hints} {ge gr : Guide},
    K.checkBlockAt q rows Δ C Γ Φ R p path (.bindPat n pat t e rest) a ε (.node .B_BindPat h [ge, gr]) = true →
    ∃ δ, CheckPatterns.surfacePatTy q.formation q.D pat t = some δ ∧
      K.checkExprAt q rows Δ C Γ Φ R .other (child path 0) e t ε ge = true ∧
      K.checkBlockAt q rows (localExtend δ.length Δ) C (bindParams Γ δ) (liftMany δ.length Φ)
        (R.map (Ty.shiftV δ.length 0)) p (child path 1) rest (a.shiftV δ.length 0) (ε.shiftV δ.length 0) gr = true)

theorem Check.reflectChecker_patSpec : Check.reflectChecker.PatSpec := by
  refine ⟨fun {q rows Δ C Γ Φ R p path n pat t e a ε h ge} hc => ?_,
    fun {q rows Δ C Γ Φ R p path n pat t e rest a ε h ge gr} hc => ?_⟩
  · change Check.checkBlockAt q rows Δ C Γ Φ R p path (.lastPat n pat t e) a ε (.node .B_LastPat h [ge]) = true at hc
    exact Check.checkBlockAt_lastPat hc
  · change Check.checkBlockAt q rows Δ C Γ Φ R p path (.bindPat n pat t e rest) a ε
      (.node .B_BindPat h [ge, gr]) = true at hc
    exact Check.checkBlockAt_bindPat hc

theorem Block.reflectReadsPeeled_lastPat (B : ReflectBodyEnv) (k : BindKind) (pat : Pattern) (t : Ty) (e : Expr) :
    Block.ReflectReadsPeeled B (.lastPat k pat t e) := by
  intro E path g
  simp only [Block.reflectCases?, Check.Guide.reflectChildren_peel]

theorem Block.reflectReadsPeeled_bindPat (B : ReflectBodyEnv) (k : BindKind) (pat : Pattern) (t : Ty) (e : Expr)
    (rest : Block) : Block.ReflectReadsPeeled B (.bindPat k pat t e rest) := by
  intro E path g
  simp only [Block.reflectCases?, Check.Guide.reflectChildren_peel]

/-- パターンで終わるブロック: 照合する式の言明を注釈の型 `t` で当てる。結果は unit の値の場合で、guard は照合する式の
場合の guard と照合の条件の連言である。照合の条件の安全は、照合する値の安全と `t` への一方向の位置の対応から得る
（束縛は続きに渡さないので、束縛の対応は使わない）。停止の義務は照合する式の義務のままである。 -/
theorem Block.ReflectTypedFor.lastPat {K : ReflectChecker} (hK : K.CoreSpec) (hP : K.PatSpec)
    {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {k : BindKind}
    {pat : Pattern} {t : Ty} {e : Expr} (ih : e.ReflectTypedFor K S B Renv) :
    (Block.lastPat k pat t e).ReflectTypedFor K S B Renv := by
  intro q rows Δ C Γ Φ R p path' a ε E path g
  refine Block.ReflectTypedAtFor.of_peeled hK (Block.reflectReadsPeeled_lastPat B k pat t e) ?_ g a ε
  intro a ε g hp o hD hV hE hok hsup hes hpath hc ho
  unfold Block.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨oe, hoe, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr, hn, hl⟩
  · rw [hp] at hu
    subst hu
    rw [hK.unknown.2] at hc
    cases hc
  · rw [hp] at hn
    subst hn
    simp only [List.mem_singleton] at hr
    subst hr
    match gs, hl with
    | [ge], _ =>
      obtain ⟨_, hta, hce⟩ := hP.1 hc
      have hs := guideSupport_one hsup.guide
      have hta := (CheckCompare.rawTyEq_spec (by trivial) hsup.ty).mp hta
      subst hta
      have hte : ReflectTypedResult S t oe :=
        ih q rows Δ C Γ Φ R .other (child path' 0) t ε E path ge oe hD hV hE (by simpa [Block.reflectOk] using hok)
          ⟨hsup.ctx, hsup.ret, hes.1, hs.2, hsup.input⟩ hes.2 hpath hce hoe
      refine ⟨⟨?_, hte.1.2⟩, ?_⟩
      · intro c hc'
        obtain ⟨⟨gc, te, ty⟩, hc0, hx⟩ := reflectMapM_mem hcs c hc'
        obtain ⟨⟨cm, bs⟩, hm, rfl⟩ := Option.map_eq_some_iff.mp hx
        have hms := Pattern.reflectMatch?_safe_of_compatible B (hte.1.1 _ hc0).2 (hte.2 _ hc0) hm
        exact ⟨reflectAnd_typeArgsSafe (hte.1.1 _ hc0).1 hms.1, True.intro, rfl⟩
      · intro c hc'
        obtain ⟨⟨gc, te, ty⟩, hc0, hx⟩ := reflectMapM_mem hcs c hc'
        obtain ⟨⟨cm, bs⟩, hm, rfl⟩ := Option.map_eq_some_iff.mp hx
        show SlotCompatible (ErasedTy.sort .unit).reflectSlot (Ty.base .unit).erase.reflectSlot
        simp only [Ty.erase]
        exact SlotCompatible.refl _

theorem Block.ReflectTyped.lastPat {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {k : BindKind}
    {pat : Pattern} {t : Ty} {e : Expr} (ih : e.ReflectTyped S B Renv) :
    (Block.lastPat k pat t e).ReflectTyped S B Renv :=
  Block.ReflectTypedFor.lastPat Check.reflectChecker_coreSpec Check.reflectChecker_patSpec ih

/-- パターンの束縛: 束縛する式の言明を `B_BindPat` の節点の子の案内と注釈の型 `t` で当て、その結果の各場合の項を `t` で
照合する。照合が成功した場合の束縛の列を積んだ環境と、検査の続きの文脈 `bindParams Γ δ` で、続きの言明を当てる。続きに
渡す三つの条件は別々に示す: 見える局所の対応はパターンの束縛の対応（`k = 0`）から、環境の安全は照合の安全から、宣言の
対応は局所を積んでも変わらないことから。続きの経路は、束縛する式の場合の guard と照合の条件を足した経路である。 -/
theorem Block.ReflectTypedFor.bindPat {K : ReflectChecker} (hK : K.CoreSpec) (hP : K.PatSpec)
    {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {k : BindKind}
    {pat : Pattern} {t : Ty} {e : Expr} {rest : Block} (ihe : e.ReflectTypedFor K S B Renv) (ihr : rest.ReflectTypedFor K S B Renv) :
    (Block.bindPat k pat t e rest).ReflectTypedFor K S B Renv := by
  intro q rows Δ C Γ Φ R p path' a ε E path g
  refine Block.ReflectTypedAtFor.of_peeled hK (Block.reflectReadsPeeled_bindPat B k pat t e rest) ?_ g a ε
  intro a ε g hp o hD hV hE hok hsup hes hpath hc ho
  have hok' : e.reflectOk Renv false = true ∧ rest.reflectOk Renv (decide (p = .tail)) = true := by
    simpa only [Block.reflectOk, Bool.and_eq_true] using hok
  unfold Block.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨oe, hoe, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨rs, hrs, rfl⟩ := Option.map_eq_some_iff.mp ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr, hn, hl⟩
  · rw [hp] at hu
    subst hu
    rw [hK.unknown.2] at hc
    cases hc
  · rw [hp] at hn
    subst hn
    simp only [List.mem_singleton] at hr
    subst hr
    match gs, hl with
    | [ge, gr], _ =>
      obtain ⟨δ, hδ, hce, hcr⟩ := hP.2 hc
      have hs : hh.Support q.formation.atoms ∧ ge.Support q.formation.atoms ∧ gr.Support q.formation.atoms := by
        have h0 := hsup.guide
        simp only [Check.Guide.Support, Check.GuidesSupport] at h0
        exact ⟨h0.1, h0.2.1, h0.2.2.1⟩
      have hte : ReflectTypedResult S t oe :=
        ihe q rows Δ C Γ Φ R .other (child path' 0) t ε E path ge oe hD hV hE (by simpa using hok'.1)
          ⟨hsup.ctx, hsup.ret, hes.1, hs.2.1, hsup.input⟩ hes.2.1 hpath hce hoe
      have hδs : Ty.SupportList (· ∈ q.formation.atoms) δ := CheckPatterns.surfacePatTy_support hsup.input hes.1 hδ
      -- 照合の条件の安全（照合する値の安全と、`t` への一方向の位置の対応から）。
      have hmatch : ∀ c ∈ oe.cases, ∀ cm bs, pat.reflectMatch? B c.2.1 t = some (cm, bs) →
          Pred.TypeArgsSafe S (reflectAnd c.1 cm) ∧ ReflectBindsSafe S bs := by
        intro c hc' cm bs hm
        have hms := Pattern.reflectMatch?_safe_of_compatible B (hte.1.1 c hc').2 (hte.2 c hc') hm
        exact ⟨reflectAnd_typeArgsSafe (hte.1.1 c hc').1 hms.1, hms.2⟩
      have hrest : ∀ c ∈ oe.cases, ∀ cm bs, pat.reflectMatch? B c.2.1 t = some (cm, bs) → ∀ o',
          rest.reflectCases? B (E.pushAll bs) (reflectPathWith path (reflectAnd c.1 cm)) gr = some o' →
          ReflectTypedResult S (a.shiftV δ.length 0) o' := by
        intro c hc' cm bs hm o' ho'
        have hms := hmatch c hc' cm bs hm
        -- 見える局所の対応は、束縛の sort の位置の対応から（項の安全には使わない）。
        have hslots := Pattern.reflectBindSlots_here hD.patterns hsup.input hes.1 hδ hm
        exact ihr q rows (localExtend δ.length Δ) C (bindParams Γ δ) (liftMany δ.length Φ)
          (R.map (Ty.shiftV δ.length 0)) p (child path' 1) (a.shiftV δ.length 0) (ε.shiftV δ.length 0)
          (E.pushAll bs) (reflectPathWith path (reflectAnd c.1 cm)) gr o'
          (hD.pushAll bs) (hV.pushAll hslots) (hE.pushBinds hms.2) hok'.2
          ⟨Check.CtxSupport.bind hsup.ctx hδs, CheckSupportForReflection.ret_shift hsup.ret _ 0,
            (Ty.support_shiftV_iff _ _ _ _).mpr hsup.ty, hs.2.2, hsup.input⟩ hes.2.2
          (reflectPathWith_safe hpath hms.1) hcr ho'
      have hmem : ∀ x ∈ rs, ∃ c ∈ oe.cases, ∃ cm bs, pat.reflectMatch? B c.2.1 t = some (cm, bs) ∧ ∃ o',
          rest.reflectCases? B (E.pushAll bs) (reflectPathWith path (reflectAnd c.1 cm)) gr = some o' ∧
          x = (reflectLive (o'.cases.map (ReflectSlotCase.guarded (reflectAnd c.1 cm))), o'.obligations) := by
        intro x hx
        obtain ⟨⟨gc, te, ty⟩, hc', hx'⟩ := reflectMapM_mem hrs x hx
        obtain ⟨⟨cm, bs⟩, hm, hx'⟩ := Option.bind_eq_some_iff.mp hx'
        obtain ⟨o', ho', rfl⟩ := Option.map_eq_some_iff.mp hx'
        exact ⟨(gc, te, ty), hc', cm, bs, hm, o', ho', rfl⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro c hc'
        obtain ⟨x, hx, hcx⟩ := List.mem_flatMap.mp hc'
        obtain ⟨c0, hc0, cm, bs, hm, o', ho', rfl⟩ := hmem x hx
        have hc'' := reflectLive_mem hcx
        obtain ⟨c1, hc1, rfl⟩ := List.mem_map.mp hc''
        exact ReflectSlotCase.guarded_safe (hmatch c0 hc0 cm bs hm).1 ((hrest c0 hc0 cm bs hm o' ho').1.1 c1 hc1)
      · intro ob hob
        rcases List.mem_append.mp hob with hob | hob
        · exact hte.1.2 ob hob
        · obtain ⟨x, hx, hobx⟩ := List.mem_flatMap.mp hob
          obtain ⟨c0, hc0, cm, bs, hm, o', ho', rfl⟩ := hmem x hx
          exact (hrest c0 hc0 cm bs hm o' ho').1.2 ob hobx
      · intro c hc'
        obtain ⟨x, hx, hcx⟩ := List.mem_flatMap.mp hc'
        obtain ⟨c0, hc0, cm, bs, hm, o', ho', rfl⟩ := hmem x hx
        have hc'' := reflectLive_mem hcx
        obtain ⟨c1, hc1, rfl⟩ := List.mem_map.mp hc''
        have h1 := (hrest c0 hc0 cm bs hm o' ho').2 c1 hc1
        rw [ErasedTy.reflectSlot_erase, Ty.reflectSlot_shiftV] at h1
        rw [ErasedTy.reflectSlot_erase]
        exact h1

theorem Block.ReflectTyped.bindPat {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {k : BindKind}
    {pat : Pattern} {t : Ty} {e : Expr} {rest : Block} (ihe : e.ReflectTyped S B Renv) (ihr : rest.ReflectTyped S B Renv) :
    (Block.bindPat k pat t e rest).ReflectTyped S B Renv :=
  Block.ReflectTypedFor.bindPat Check.reflectChecker_coreSpec Check.reflectChecker_patSpec ihe ihr

/-! ## 腕の検査の成功と選択肢の束縛

腕の検査（`Arms_plain`・`Arms_guarded` の節点）の成功から、照合する型 `sr.shiftV 1 0` での腕の束縛型 `δ` と、束縛を
積んだ文脈での本体（と guard）の検査、残りの腕の検査を取り出す。文脈に足す事実の列は、本体の言明が全ての列について
量化するので、存在で述べる。写しの選択肢の束縛は、その `δ` と位置ごとに同じ sort の位置を持つ。 -/

/-- guard の無い腕の検査の成功。 -/
theorem Check.checkArmsAt_plain {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx}
    {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {alts : List Alternative} {body : Block}
    {rest : Arms} {a b : Ty} {ε : Eff} {h : Hints} {gb gr : Guide}
    (hc : Check.checkArmsAt q rows Δ C Γ Φ R p path (.cons alts none body rest) a b ε
      (.node .Arms_plain h [gb, gr]) = true) :
    ∃ δ, CheckPatterns.altsTy q.formation q.D.core (Alternative.toCoreList alts) a = some δ ∧
      (∃ Φ', Check.checkBlockAt q rows (localExtend δ.length Δ) C (bindParams Γ δ) Φ' (R.map (Ty.shiftV δ.length 0)) p
        (child path 0) body (b.shiftV δ.length 0) (ε.shiftV δ.length 0) gb = true) ∧
      ∃ Φ'', Check.checkArmsAt q rows Δ C Γ Φ'' R p (child path 1) rest a b ε gr = true := by
  rw [Check.checkArmsAt.eq_def] at hc
  cases hδ : CheckPatterns.altsTy q.formation q.D.core (Alternative.toCoreList alts) a with
  | none => simp [hδ] at hc
  | some δ =>
    simp only [hδ, Check.allChecks, Bool.and_eq_true, Bool.and_true] at hc
    exact ⟨δ, rfl, ⟨_, hc.2.2.2.2.1⟩, ⟨_, hc.2.2.2.2.2⟩⟩

/-- guard のある腕の検査の成功。guard は束縛を積んだ文脈（継続を隠す）で真偽値の篩型で、本体は束縛を積んだ文脈で、
残りの腕は元の文脈で検査される。 -/
theorem Check.checkArmsAt_guarded {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx}
    {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {alts : List Alternative} {guard : Expr}
    {body : Block} {rest : Arms} {a b : Ty} {ε : Eff} {h : Hints} {gg gb gr : Guide}
    (hc : Check.checkArmsAt q rows Δ C Γ Φ R p path (.cons alts (some guard) body rest) a b ε
      (.node .Arms_guarded h [gg, gb, gr]) = true) :
    ∃ δ, CheckPatterns.altsTy q.formation q.D.core (Alternative.toCoreList alts) a = some δ ∧
      (∃ Φ', Check.checkExprAt q rows (localExtend δ.length Δ) C (hideConts (bindParams Γ δ)) Φ' none .other
        (child path 0) guard (.refined (.base .boolean) (h.pred 0)) Eff.empty gg = true) ∧
      (∃ Φ', Check.checkBlockAt q rows (localExtend δ.length Δ) C (bindParams Γ δ) Φ' (R.map (Ty.shiftV δ.length 0)) p
        (child path 1) body (b.shiftV δ.length 0) (ε.shiftV δ.length 0) gb = true) ∧
      Check.checkArmsAt q rows Δ C Γ Φ R p (child path 2) rest a b ε gr = true := by
  rw [Check.checkArmsAt.eq_def] at hc
  cases hδ : CheckPatterns.altsTy q.formation q.D.core (Alternative.toCoreList alts) a with
  | none => simp [hδ] at hc
  | some δ =>
    simp only [hδ, Check.allChecks, Bool.and_eq_true, Bool.and_true] at hc
    exact ⟨δ, rfl, ⟨_, hc.2.2.2.2.2.1⟩, ⟨_, hc.2.2.2.2.2.2.1⟩, hc.2.2.2.2.2.2.2⟩

/-- 腕の検査が通るとき、腕の束縛型 `δ`（照合する型 `sr.shiftV 1 0`）は、写しのどちらの選択肢の束縛とも位置ごとに同じ
sort の位置を持つ（guard の有無によらない。腕の束縛型を求める所は同じである）。 -/
theorem Arms.bindSlots_of_altsTy {q : Check.Input} {B : ReflectBodyEnv} {sr : Ty} {st : Option Term}
    {alts : List Alternative} {δ : List Ty}
    (hD : ReflectPatternDeclsAgree q B) (hq : q.formation.Sound q.D.core) (hs : sr.Support (· ∈ q.formation.atoms))
    (hδ : CheckPatterns.altsTy q.formation q.D.core (Alternative.toCoreList alts) (sr.shiftV 1 0) = some δ) :
    (∀ c bs, reflectAlternatives? B st sr alts = some (c, bs) → δ.map Ty.reflectSlot = bs.map fun x => x.2.reflectSlot) ∧
      ∀ sel, reflectAltSelections? B st sr alts = some sel →
        ∀ r ∈ sel, δ.map Ty.reflectSlot = r.2.map fun x => x.2.reflectSlot :=
  ⟨fun _ _ hr => reflectAlternatives?_bindSlots hD hq hs alts hδ hr,
    fun _ hr => reflectAltSelections?_bindSlots hD hq hs hδ hr⟩


/-! ## 判定の関数の分岐の排他性

本体の写しが呼出しを判定の関数として写すのは、`testerOf` が構成子を返し、`@reflect` の関数の宣言の型が無いときである。
`testerOf` は通常の定義と欄の参照の無い名前で判定の関数の表を引き、表が指す構成子の宣言があるときだけ構成子を返すので、
その名前は断片の判定の環境で判定の関数であり、`@reflect` の関数でも欄の参照でも幅を広げる変換でもない。 -/

theorem Program.reflectBodyEnv_testerOf {formation : CheckFormation.Input} {p : Program} {U : ReflectUniverse}
    {f g : FunName} {c : ConName} (h : (p.reflectBodyEnv formation U f).testerOf g = some c) :
    p.defs g = none ∧ p.accessors g = none ∧ p.testers g = some c ∧ (p.cons c).isSome = true := by
  simp only [Program.reflectBodyEnv] at h
  cases hd : p.defs g with
  | some _ => simp [hd] at h
  | none =>
    cases ha : p.accessors g with
    | some _ => simp [hd, ha] at h
    | none =>
      simp only [hd, ha] at h
      obtain ⟨c', ht, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨cd, hc, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨rfl, rfl, ht, by simp [hc]⟩

theorem Program.reflectFunKind_of_testerOf {formation : CheckFormation.Input} {p : Program} {U : ReflectUniverse}
    {f g : FunName} {c : ConName} (h : (p.reflectBodyEnv formation U f).testerOf g = some c) :
    p.reflectFunKind g = some .tester := by
  obtain ⟨hd, ha, ht, hc⟩ := Program.reflectBodyEnv_testerOf h
  obtain ⟨cd, hc⟩ := Option.isSome_iff_exists.mp hc
  simp only [Program.reflectFunKind, Program.lookupFun, hd, ha, ht, hc, Option.map_some]

/-- `testerOf` が構成子を返す名前は、断片の判定の環境で判定の関数であり、`@reflect` の関数でも欄の参照でもない（幅を
広げる変換の名前の列 `w` によらない）。 -/
theorem ReflectEnv.ofProgram_of_testerOf {formation : CheckFormation.Input} {p : Program} {U : ReflectUniverse}
    {f g : FunName} {c : ConName} (w : List FunName) (h : (p.reflectBodyEnv formation U f).testerOf g = some c) :
    (ReflectEnv.ofProgram p w).reflect g = false ∧ (ReflectEnv.ofProgram p w).accessor g = false ∧
      (ReflectEnv.ofProgram p w).tester g = true := by
  have hk := Program.reflectFunKind_of_testerOf h
  refine ⟨?_, ?_, ?_⟩
  · simp only [ReflectEnv.ofProgram, Program.isReflectFun, hk]
    simp
  · simp only [ReflectEnv.ofProgram, Program.isReflectAccessor, hk]
  · simp only [ReflectEnv.ofProgram, Program.isReflectTester, hk]

/-- `testerOf` が構成子を返す名前は、断片の判定の環境（`ReflectEnv.ofProgramWithWidening`）で幅を広げる変換でない。 -/
theorem ReflectEnv.ofProgramWithWidening_of_testerOf {formation : CheckFormation.Input} {p : Program}
    {U : ReflectUniverse} {f g : FunName} {c : ConName} (h : (p.reflectBodyEnv formation U f).testerOf g = some c) :
    (ReflectEnv.ofProgramWithWidening p).widening g = false := by
  have hk := Program.reflectFunKind_of_testerOf h
  show (reflectWideningNames.filter fun f => (p.reflectFunKind f).isNone).contains g = false
  cases hc : (reflectWideningNames.filter fun f => (p.reflectFunKind f).isNone).contains g with
  | false => rfl
  | true =>
    have hm := List.mem_filter.mp (List.elem_iff.mp hc)
    rw [hk] at hm
    simp at hm

end Benitoite.Release.Refinement.Surface
