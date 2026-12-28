import Benitoite.Release.Refinement.MathReadingCoveragePlain
import Benitoite.Release.Refinement.MathReadingReflectCallBody
import Benitoite.Release.Refinement.MathReadingAccessors
import Benitoite.Release.Refinement.Surface.ReflectCoverage

/-!
# パターンの束縛の値の意味

写しのパターンの照合（`Pattern.reflectMatch?`）が返す束縛の値の項の解釈が、型付け（`CheckPatterns.surfacePatTy`）の
束縛の型の列の意味を満たすことを示す（`Pattern.reflectBindMeaning_all`）。照合の条件が真で、照合する値が照合する型の
意味を満たすことを前提に置く。手本は束縛の sort の位置の対応 `Pattern.reflectBindSlots_all` である。

- `_`・変数・定数・範囲: 束縛は無いか、照合する値そのものである（変数の束縛の型は正規化した照合する型）。
- 構成子と record: 照合の条件の構成子の判定から、照合する値は判定の構成子の観測である（`Pattern.constructorIs_value`）。
  欄の観測は、宣言の欄の型に照合する型の型引数を代入した型の意味を満たし（`Pattern.conField_meaning`。欄の型が効果の行を
  持たないこと `hrows` が要る）、欄の項の解釈はその観測である（`Pattern.fieldTerm_meaning`）。record の束縛は宣言の順に
  並べ替えた列で、書かなかった欄は束縛を作らない。
- リスト: 長さの条件が要素の位置を範囲の内に置き、要素の項の解釈はその位置の要素の観測である
  （`Pattern.elemValue_meaning`）。残りの束縛は範囲の内の部分の列である。
-/
namespace Benitoite.Release.Refinement.Surface

/-- パターンの束縛の値の意味の言明: パターンの型付けが束縛の型の列 `δ` を返し、写しの照合が成り立ち、照合の条件が真で、
照合する値が照合する型の意味を満たせば、束縛の値の列は束縛の型の列の意味を満たす。 -/
def Pattern.ReflectBindMeaning (q : Check.Input) (B : ReflectBodyEnv) (cons : ConName → Option ConDecl)
    (ι : SymbolModel) (η ηΓ : ObservationEnvModel) (ts : List Ty) (pat : Pattern) : Prop :=
  ∀ (t : Ty) (δ : List Ty) (s : Option Term) (m : Pred) (bs : List (Option Term × Ty)),
    t.Support (· ∈ q.formation.atoms) →
    CheckPatterns.surfacePatTy q.formation q.D pat t = some δ →
    pat.reflectMatch? B s t = some (m, bs) → m.interpret ι η = true →
    MathMeaning cons ι ηΓ (t.subst ts []) (s.bind (Term.interpret ι η)) →
    MathMeanings cons ι ηΓ (δ.map (·.subst ts [])) (bs.map fun b => b.1.bind (Term.interpret ι η))

theorem Pattern.reflectBindMeaning_wild (q : Check.Input) (B : ReflectBodyEnv) (cons : ConName → Option ConDecl)
    (ι : SymbolModel) (η ηΓ : ObservationEnvModel) (ts : List Ty) :
    Pattern.ReflectBindMeaning q B cons ι η ηΓ ts .wild := by
  intro t δ s m bs _ hδ hr _ _
  rw [CheckPatterns.surfacePatTy_wild] at hδ
  cases hδ
  simp only [Pattern.reflectMatch?, Option.some.injEq, Prod.mk.injEq] at hr
  obtain ⟨_, rfl⟩ := hr
  exact .nil

theorem Pattern.reflectBindMeaning_var (q : Check.Input) (B : ReflectBodyEnv) (cons : ConName → Option ConDecl)
    (ι : SymbolModel) (η ηΓ : ObservationEnvModel) (ts : List Ty) :
    Pattern.ReflectBindMeaning q B cons ι η ηΓ ts .var := by
  intro t δ s m bs ht hδ hr _ hm
  rw [CheckPatterns.surfacePatTy_var] at hδ
  cases hδ
  simp only [Pattern.reflectMatch?, Option.some.injEq, Prod.mk.injEq] at hr
  obtain ⟨_, rfl⟩ := hr
  refine .cons ?_ .nil
  rw [Ty.normWith_eq_norm _ _ ht]
  exact (MathMeaning.norm_subst_iff t ts _).mpr hm

theorem Pattern.reflectBindMeaning_leaf (q : Check.Input) (B : ReflectBodyEnv) (cons : ConName → Option ConDecl)
    (ι : SymbolModel) (η ηΓ : ObservationEnvModel) (ts : List Ty) (pat : Pattern)
    (hp : pat = .unit ∨ (∃ n, pat = .integer n) ∨ (∃ n, pat = .negInt n) ∨ (∃ b, pat = .boolean b) ∨
      (∃ c, pat = .character c) ∨ (∃ s, pat = .string s) ∨ (∃ lo hi, pat = .range lo hi)) :
    Pattern.ReflectBindMeaning q B cons ι η ηΓ ts pat := by
  intro t δ s m bs _ hδ hr _ _
  rcases hp with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩
  all_goals
    have hδ0 : δ = [] := by
      first
        | exact CheckPatterns.patTy_const_some hδ
        | exact CheckPatterns.patTy_range_some hδ
    subst hδ0
    rw [Pattern.reflectMatch?] at hr
    first
      | (obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.mp hr
         cases he
         exact .nil)
      | (obtain ⟨_, _, hr⟩ := Option.bind_eq_some_iff.mp hr
         split at hr <;> first | (cases hr; exact .nil) | cases hr)

/-- 篩を外した型が data の型なら、型引数を代入した型の意味は、型引数ごとに代入した data の型の意味を含む。 -/
theorem MathMeaning.subst_strip_data {cons : ConName → Option ConDecl} {ι : SymbolModel} {η : ObservationEnvModel}
    {ts : List Ty} {o : Option Observation} {d : DataName} {us : List Ty} (t : Ty)
    (h : t.stripTopRefinements = .data d us) (hm : MathMeaning cons ι η (t.subst ts []) o) :
    MathMeaning cons ι η (.data d (us.map (·.subst ts []))) o := by
  cases t <;> try (simp [Ty.stripTopRefinements] at h; done)
  · simp only [Ty.stripTopRefinements, Ty.data.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rwa [Ty.subst_data_map] at hm
  · rename_i a p
    simp only [Ty.stripTopRefinements] at h
    exact MathMeaning.subst_strip_data a h (MathMeaning.subst_refined_iff.mp hm).1

/-- 意味の列の連結。 -/
theorem MathMeanings.append' {cons : ConName → Option ConDecl} {ι : SymbolModel} {η : ObservationEnvModel} :
    {as : List Ty} → {os : List (Option Observation)} → {bs : List Ty} → {ps : List (Option Observation)} →
    MathMeanings cons ι η as os → MathMeanings cons ι η bs ps → MathMeanings cons ι η (as ++ bs) (os ++ ps)
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons hm hs, h => .cons hm (MathMeanings.append' hs h)

/-- 構成子の欄の値の意味: 照合する型の構成子 `c` の写しの欄の型の列（`conFields?`）の位置 `i` の型 `F` は、照合する値
（構成子 `c` の観測）の位置 `i` の欄の観測で、型引数を代入した意味を満たす。 -/
theorem Pattern.conField_meaning {cons : ConName → Option ConDecl} {ι : SymbolModel} {η : ObservationEnvModel}
    {q : Check.Input} {B : ReflectBodyEnv} {c : ConName} {t : Ty} {d : DataName} {fs : List Ty}
    {τs : List Ty} {xs : List (Option Observation)} {i : Nat} {F : Ty}
    (hcons : cons = q.D.core.cons) (hDp : ReflectPatternDeclsAgree q B) (hqs : q.formation.Sound q.D.core)
    (hrows : ∀ c cd, q.D.core.cons c = some cd → ∀ f ∈ cd.args, f.RowsIn (· < 0))
    (ht : t.Support (· ∈ q.formation.atoms))
    (hwf : ∀ cd, q.D.core.cons c = some cd → CheckFormation.wfTys q.formation 0 cd.ntys 0 cd.args = true)
    (hfs : B.conFields? c t = some (d, fs)) (hF : fs[i]? = some F)
    (hm : MathMeaning cons ι η (t.subst τs []) (some (.dataValue c xs))) :
    MathMeaning cons ι η (F.subst τs []) (xs[i]?.join) := by
  obtain ⟨us, cd, hstrip, hcdB, _, hlen, rfl⟩ := ReflectBodyEnv.conFields?_some hfs
  have hcd : q.D.core.cons c = some cd := by
    show q.D.cons c = some cd
    rw [← hDp.cons]; exact hcdB
  rw [hDp.fields c cd hcd, hDp.substTy, List.getElem?_map] at hF
  cases hA : cd.args[i]? with
  | none => rw [hA] at hF; cases hF
  | some A =>
    rw [hA] at hF
    simp only [Option.map_some, Option.some.injEq] at hF
    subst hF
    have hmd := MathMeaning.subst_strip_data t hstrip hm
    obtain ⟨c', cd', fs', heq, hc', _, hfs'⟩ := MathMeaning.data_cases hmd
    simp only [Option.some.injEq, Observation.dataValue.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    rw [hcons, hcd] at hc'
    cases hc'
    have hk : (cd.args.map (Ty.subst ((us.map (·.subst τs [])).map Ty.norm) []))[i]? =
        some (A.subst ((us.map (·.subst τs [])).map Ty.norm) []) := by
      simp [hA]
    obtain ⟨ox, hox, hmx⟩ := MathMeanings.getElem? hfs' hk
    rw [hox]
    simp only [Option.join_some]
    have hfields := hqs.fields c cd hcd
    have hAs : A.Support (· ∈ q.formation.atoms) :=
      Ty.SupportList.iff.mp hfields A (List.mem_of_getElem? hA)
    have hws : ∀ t ∈ cd.args, t.WF 0 cd.ntys 0 := Ty.wfList_iff.mp (CheckFormation.wfTys_sound hfields (hwf cd hcd))
    have hus : Ty.SupportList (· ∈ q.formation.atoms) us := by
      have := (Ty.support_core_iff _ t).mpr ht
      rw [Ty.core_eq_stripTopRefinements, hstrip] at this
      simpa only [Ty.Support] using this
    rw [CheckFormation.substTy_eq hAs hus (by simp),
      Ty.subst_subst_typeArgs (hws A (List.mem_of_getElem? hA)) (by omega)
        (hrows c cd hcd A (List.mem_of_getElem? hA)) τs]
    rwa [← Ty.normTys_eq_map, Ty.subst_norm_images] at hmx

/-- 構成子の欄の項の値の意味: 照合する値の項の解釈が構成子 `c` の観測なら、欄の項（`reflectFieldTerm?`）の解釈は、
その位置の欄の観測である（欄の型の意味が観測の sort を定める）。 -/
theorem Pattern.fieldTerm_meaning {cons : ConName → Option ConDecl} {ι : SymbolModel} {η ηΓ : ObservationEnvModel}
    {d : DataName} {c : ConName} {k : Nat} {F : Ty} {τs : List Ty} {st : Term} {xs : List (Option Observation)}
    {v : Option Term} (hst : st.interpret ι η = some (.dataValue c xs))
    (hm : MathMeaning cons ι ηΓ (F.subst τs []) (xs[k]?.join))
    (hv : reflectFieldTerm? d c k F (some st) = some v) :
    MathMeaning cons ι ηΓ (F.subst τs []) (v.bind (Term.interpret ι η)) := by
  simp only [reflectFieldTerm?, Option.bind_some] at hv
  unfold reflectFieldValue? at hv
  revert hv
  cases hsl : F.erase.reflectSlot with
  | fixed so =>
    intro hv; cases hv
    simp only [Option.bind_some, Term.interpret, interpretPath_eq_projectPath, hst]
    rw [ErasedTy.reflectSlot_erase, Ty.reflectSlot_fixed_iff] at hsl
    obtain ⟨ob, hob, hso⟩ := hm.subst_observed hsl
    have hx : xs[k]? = some (some ob) := by
      cases hxk : xs[k]? with
      | none => rw [hxk] at hob; cases hob
      | some y => rw [hxk] at hob; simp only [Option.join_some] at hob; rw [hob]
    simp only [projectPath, Observation.projectField, ↓reduceIte, hx, hso]
    rw [← hob]
    exact hm
  | unobserved =>
    intro hv; cases hv
    simp only [Option.bind_some]
    rw [fieldProjTerm_interpret_eval, hst]
    simpa [LogicBuiltin.evalFieldProj] using hm
  | tvar _ => intro hv; cases hv

/-- 構成子の欄の列の束縛の値の意味: 欄ごとに、型付けの欄の型が写しの欄の型と等しく、欄の観測が欄の型の意味を満たし、
子のパターンが `Pattern.ReflectBindMeaning` を満たせば、連結した束縛の値の列も束縛の型の列の意味を満たす。 -/
theorem Pattern.reflectMatchFields?_meaning {cons : ConName → Option ConDecl} {ι : SymbolModel}
    {η ηΓ : ObservationEnvModel} {q : Check.Input} {B : ReflectBodyEnv} {τs : List Ty}
    {st : Term} {d : DataName} {c : ConName} {xs : List (Option Observation)}
    (hst : st.interpret ι η = some (.dataValue c xs)) :
    (start : Nat) → (fs : List Ty) → (ps : List Pattern) → (Ts : List Ty) → {pr : Pred} →
    {bs : List (Option Term × Ty)} → {δ : List Ty} →
    Pattern.reflectMatchFields? B st d c start fs ps = some (pr, bs) →
    CheckPatterns.patTys q.formation q.D.core (ps.map Pattern.toCore) Ts = some δ →
    pr.interpret ι η = true →
    (∀ (i : Nat) (p : Pattern) (T F : Ty), ps[i]? = some p → Ts[i]? = some T → fs[i]? = some F →
      T = F ∧ F.Support (· ∈ q.formation.atoms) ∧
      MathMeaning cons ι ηΓ (F.subst τs []) (xs[start + i]?.join) ∧
      Pattern.ReflectBindMeaning q B cons ι η ηΓ τs p) →
    MathMeanings cons ι ηΓ (δ.map (·.subst τs [])) (bs.map fun b => b.1.bind (Term.interpret ι η))
  | _, [], [], Ts, _, _, _, hr, hδ, _, _ => by
      rw [Pattern.reflectMatchFields?] at hr
      simp only [Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨_, rfl⟩ := hr
      cases Ts with
      | nil =>
        simp only [List.map_nil, CheckPatterns.patTys, Option.some.injEq] at hδ
        subst hδ
        exact .nil
      | cons _ _ => simp [CheckPatterns.patTys] at hδ
  | _, [], _ :: _, _, _, _, _, hr, _, _, _ => by simp [Pattern.reflectMatchFields?] at hr
  | _, _ :: _, [], _, _, _, _, hr, _, _, _ => by simp [Pattern.reflectMatchFields?] at hr
  | start, F :: fs, p :: ps, Ts, _, _, _, hr, hδ, hpr, hch => by
      cases Ts with
      | nil => simp [CheckPatterns.patTys] at hδ
      | cons T Ts =>
        simp only [List.map_cons, CheckPatterns.patTys] at hδ
        obtain ⟨δp, hp, hδ⟩ := Option.bind_eq_some_iff.mp hδ
        obtain ⟨δs, hs, hδ⟩ := Option.bind_eq_some_iff.mp hδ
        simp only [pure, Option.some.injEq] at hδ
        subst hδ
        unfold Pattern.reflectMatchFields? at hr
        obtain ⟨⟨p1, b1⟩, h1, hr⟩ := Option.bind_eq_some_iff.mp hr
        obtain ⟨⟨p2, b2⟩, h2, hr⟩ := Option.map_eq_some_iff.mp hr
        simp only [Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        obtain ⟨hp1, hp2⟩ := reflectAnd_interpret hpr
        have ih := Pattern.reflectMatchFields?_meaning hst (start + 1) fs ps Ts h2 hs hp2
          (fun i p' T' F' e1 e2 e3 => by
            have := hch (i + 1) p' T' F' (by simpa using e1) (by simpa using e2) (by simpa using e3)
            rwa [show start + (i + 1) = start + 1 + i by omega] at this)
        rw [List.map_append, List.map_append]
        refine MathMeanings.append' ?_ ih
        obtain ⟨hTF, hFs, hFm, hpm⟩ := hch 0 p T F rfl rfl rfl
        subst hTF
        simp only [Nat.add_zero] at hFm
        first
          | (split at h1
             · simp only [Option.some.injEq, Prod.mk.injEq] at h1
               obtain ⟨_, rfl⟩ := h1
               rw [show CheckPatterns.patTy q.formation q.D.core Pattern.wild.toCore T = some [] from rfl] at hp
               cases hp
               exact .nil
             · obtain ⟨v, hv, hpv⟩ := Option.bind_eq_some_iff.mp h1
               exact hpm T δp v p1 b1 hFs hp hpv hp1 (Pattern.fieldTerm_meaning hst hFm hv))
          | (obtain ⟨v, hv, hpv⟩ := Option.bind_eq_some_iff.mp h1
             exact hpm T δp v p1 b1 hFs hp hpv hp1 (Pattern.fieldTerm_meaning hst hFm hv))

/-- 照合する値が型の意味を満たし、篩を外した型が data の型なら、値は構成子の観測である。構成子の判定の項が真なら、
その構成子は判定の構成子である。 -/
theorem Pattern.constructorIs_value {cons : ConName → Option ConDecl} {ι : SymbolModel} {η ηΓ : ObservationEnvModel}
    {t : Ty} {τs : List Ty} {st : Term} {c : ConName} {d : DataName} {us : List Ty}
    (hstrip : t.stripTopRefinements = .data d us)
    (hm : MathMeaning cons ι ηΓ (t.subst τs []) (st.interpret ι η))
    (hc : (Pred.constructorIs st c).interpret ι η = true) :
    ∃ xs, st.interpret ι η = some (.dataValue c xs) := by
  obtain ⟨c', _, fs', heq, _, _, _⟩ := MathMeaning.data_cases (MathMeaning.subst_strip_data t hstrip hm)
  simp only [Pred.interpret, Pred.atomValue, observeAs, heq, Observation.sort, ↓reduceIte,
    decide_eq_true_eq] at hc
  subst hc
  exact ⟨fs', heq⟩

/-- 構成子のパターンの束縛の値の意味（子の言明を帰納法の仮定に取る形）。 -/
theorem Pattern.reflectBindMeaning_con_of_children {cons : ConName → Option ConDecl} {ι : SymbolModel}
    {η ηΓ : ObservationEnvModel} {q : Check.Input} {B : ReflectBodyEnv} {τs : List Ty}
    (hcons : cons = q.D.core.cons) (hDp : ReflectPatternDeclsAgree q B) (hqs : q.formation.Sound q.D.core)
    (hrows : ∀ c cd, q.D.core.cons c = some cd → ∀ f ∈ cd.args, f.RowsIn (· < 0))
    (x : Option DataName) (c : ConName) (ps : List Pattern)
    (ih : ∀ p ∈ ps, Pattern.ReflectBindMeaning q B cons ι η ηΓ τs p) :
    Pattern.ReflectBindMeaning q B cons ι η ηΓ τs (.con x c ps) := by
  intro t δ s m bs ht hδ hr hm hmean
  unfold CheckPatterns.surfacePatTy at hδ
  rw [Pattern.toCore_con] at hδ
  obtain ⟨_, _, cd, hcore, hcd, _, _, hwf, hpts⟩ := CheckPatterns.patTy_con_some_wf hδ
  rw [Pattern.reflectMatch?] at hr
  obtain ⟨st, hst0, hr1⟩ := Option.bind_eq_some_iff.mp hr
  subst hst0
  clear hr
  obtain ⟨⟨d', fs⟩, hfs, hr⟩ := Option.bind_eq_some_iff.mp hr1
  obtain ⟨⟨p0, bs0⟩, hrf, hr⟩ := Option.map_eq_some_iff.mp hr
  simp only [Prod.mk.injEq] at hr
  obtain ⟨rfl, rfl⟩ := hr
  obtain ⟨hci, hp0⟩ := reflectAnd_interpret hm
  obtain ⟨us, _, hstrip, _, _, _, _⟩ := ReflectBodyEnv.conFields?_some hfs
  obtain ⟨xs, hst⟩ := Pattern.constructorIs_value hstrip hmean hci
  rw [Option.bind_some, hst] at hmean
  refine Pattern.reflectMatchFields?_meaning (q := q) hst 0 fs ps _ hrf hpts hp0 ?_
  intro i p T F hp hT hF
  have hcore0 := hcore
  rw [← Ty.shiftV_zero t 0] at hcore0
  obtain ⟨hTF, hsF⟩ := Pattern.reflect_con_field hDp hqs ht hcore0 hcd hwf hfs hT hF
  rw [Ty.shiftV_zero] at hTF
  refine ⟨hTF, hsF, ?_, ih p (List.mem_of_getElem? hp)⟩
  simp only [Nat.zero_add]
  refine Pattern.conField_meaning hcons hDp hqs hrows ht ?_ hfs hF hmean
  intro cd' hcd'
  rw [hcd] at hcd'
  cases hcd'
  exact hwf

/-- 子のパターンの列の型付けの束縛型の意味: 子ごとの束縛型の列が値の列 `R i` で意味を満たせば、連結した列も、`R` を
順に連結した値の列で意味を満たす。 -/
theorem CheckPatterns.patTys_meanings {qf : CheckFormation.Input} {P : Refinement.Program}
    {cons : ConName → Option ConDecl} {ι : SymbolModel} {ηΓ : ObservationEnvModel} {τs : List Ty} :
    (qs : List Pat) → (Ts : List Ty) → {δ : List Ty} → (R : Nat → List (Option Observation)) →
    CheckPatterns.patTys qf P qs Ts = some δ →
    (∀ i qi Ti δi, qs[i]? = some qi → Ts[i]? = some Ti → CheckPatterns.patTy qf P qi Ti = some δi →
      MathMeanings cons ι ηΓ (δi.map (·.subst τs [])) (R i)) →
    MathMeanings cons ι ηΓ (δ.map (·.subst τs [])) ((List.range qs.length).flatMap R)
  | [], [], δ, R, h, _ => by
      simp only [CheckPatterns.patTys, Option.some.injEq] at h
      subst δ
      exact .nil
  | [], _ :: _, _, _, h, _ => by simp [CheckPatterns.patTys] at h
  | _ :: _, [], _, _, h, _ => by simp [CheckPatterns.patTys] at h
  | p :: ps, T :: Ts, δ, R, h, hR => by
      simp only [CheckPatterns.patTys] at h
      obtain ⟨δp, hp, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨δs, hs, h⟩ := Option.bind_eq_some_iff.mp h
      simp only [pure, Option.some.injEq] at h
      subst δ
      have ih := CheckPatterns.patTys_meanings ps Ts (fun i => R (i + 1)) hs
        (fun i qi Ti δi h1 h2 h3 => hR (i + 1) qi Ti δi (by simpa using h1) (by simpa using h2) h3)
      rw [List.map_append, List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
      exact MathMeanings.append' (hR 0 p T δp rfl rfl hp) ih

/-- record のパターンの書いた欄の写しの、束縛の値の意味のための分解: 組ごとに、子のパターンとその位置の欄の型が引け、
子が `_` なら束縛は空で、そうでなければ子はその位置の欄の項で写され、子の照合の条件は全体の条件が真なら真である。 -/
theorem Pattern.reflectMatchRecord?_meaningSpec {B : ReflectBodyEnv} {s : Term} {d : DataName} {c : ConName}
    {fs : List Ty} {ι : SymbolModel} {η : ObservationEnvModel} :
    (positions : List Nat) → (args : List Pattern) → {p : Pred} → {rbs : List (Nat × List (Option Term × Ty))} →
    Pattern.reflectMatchRecord? B s d c fs positions args = some (p, rbs) → p.interpret ι η = true →
      ∀ (k i : Nat) (b : List (Option Term × Ty)), rbs[k]? = some (i, b) →
        ∃ (q : Pattern) (F : Ty), args[k]? = some q ∧ fs[i]? = some F ∧
          ((q = .wild ∧ b = []) ∨ ∃ (t : Option Term) (pk : Pred), reflectFieldTerm? d c i F (some s) = some t ∧
            q.reflectMatch? B t F = some (pk, b) ∧ pk.interpret ι η = true)
  | [], [], p, rbs, h, _ => by
      rw [Pattern.reflectMatchRecord?] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      simp
  | [], _ :: _, _, _, h, _ => by simp [Pattern.reflectMatchRecord?] at h
  | _ :: _, [], _, _, h, _ => by simp [Pattern.reflectMatchRecord?] at h
  | j :: js, q :: qs, p, rbs, h, hp => by
      rw [Pattern.reflectMatchRecord?] at h
      obtain ⟨F, hF, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨p1, b1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨p2, b2⟩, h2, h⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hp1, hp2⟩ := reflectAnd_interpret hp
      have ih3 := Pattern.reflectMatchRecord?_meaningSpec js qs h2 hp2
      intro k i b hk
      cases k with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hk
          obtain ⟨rfl, rfl⟩ := hk
          refine ⟨q, F, rfl, hF, ?_⟩
          split at h1
          · simp only [Option.some.injEq, Prod.mk.injEq] at h1
            exact .inl ⟨rfl, h1.2.symm⟩
          · obtain ⟨t, ht, hq⟩ := Option.bind_eq_some_iff.mp h1
            exact .inr ⟨t, p1, ht, hq, hp1⟩
      | succ k =>
          simp only [List.getElem?_cons_succ] at hk ⊢
          exact ih3 k i b hk

/-- record のパターンの束縛の値の意味（子の言明を帰納法の仮定に取る形）。 -/
theorem Pattern.reflectBindMeaning_record_of_children {cons : ConName → Option ConDecl} {ι : SymbolModel}
    {η ηΓ : ObservationEnvModel} {q : Check.Input} {B : ReflectBodyEnv} {τs : List Ty}
    (hcons : cons = q.D.core.cons) (hDp : ReflectPatternDeclsAgree q B) (hqs : q.formation.Sound q.D.core)
    (hrows : ∀ c cd, q.D.core.cons c = some cd → ∀ f ∈ cd.args, f.RowsIn (· < 0))
    (c : ConName) (n : Nat) (positions : List Nat) (ps : List Pattern)
    (ih : ∀ p ∈ ps, Pattern.ReflectBindMeaning q B cons ι η ηΓ τs p) :
    Pattern.ReflectBindMeaning q B cons ι η ηΓ τs (.record c n positions ps) := by
  intro t δ s m bs ht hδ hr hm hmean
  have hr0 := hr
  rw [Pattern.reflectMatch?] at hr
  obtain ⟨st, hst0, hr1⟩ := Option.bind_eq_some_iff.mp hr
  subst hst0
  clear hr
  obtain ⟨⟨d', fs⟩, hfs, hr2⟩ := Option.bind_eq_some_iff.mp hr1
  try dsimp only at hr2
  split at hr2
  · obtain ⟨⟨p, rbs⟩, hrec, he⟩ := Option.map_eq_some_iff.mp hr2
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, -⟩ := he
    obtain ⟨st', d'', fs', p', rbs', hst', hfs', _, hpos, hrec', hbs⟩ := Pattern.reflectMatch?_record_bindings hr0
    cases hst'
    rw [hfs] at hfs'
    simp only [Option.some.injEq, Prod.mk.injEq] at hfs'
    obtain ⟨rfl, rfl⟩ := hfs'
    rw [hrec] at hrec'
    simp only [Option.some.injEq, Prod.mk.injEq] at hrec'
    obtain ⟨rfl, rfl⟩ := hrec'
    obtain ⟨hci, hp⟩ := reflectAnd_interpret hm
    obtain ⟨us, _, hstrip, _, _, _, _⟩ := ReflectBodyEnv.conFields?_some hfs
    obtain ⟨xs, hst⟩ := Pattern.constructorIs_value hstrip hmean hci
    rw [Option.bind_some, hst] at hmean
    obtain ⟨hkeys, _, _⟩ := Pattern.reflectMatchRecord?_spec positions ps hrec
    have hkids := Pattern.reflectMatchRecord?_meaningSpec positions ps hrec hp
    have hnd : (rbs.map Prod.fst).Nodup := hkeys ▸ hpos.2.2.1
    have hperm := List.mergeSort_perm rbs (fun x y => decide (x.1 ≤ y.1))
    generalize rbs.mergeSort (fun x y => decide (x.1 ≤ y.1)) = L at hbs hperm
    have hndL : (L.map Prod.fst).Nodup := (hperm.map Prod.fst).nodup_iff.mpr hnd
    unfold CheckPatterns.surfacePatTy at hδ
    rw [Pattern.toCore_record] at hδ
    obtain ⟨_, us0, cd, hcore, hcd, _, _, hwf, hpts⟩ := CheckPatterns.patTy_con_some_wf hδ
    have hcore0 := hcore
    rw [← Ty.shiftV_zero t 0] at hcore0
    let R : Nat → List (Option Observation) := fun i =>
      ((((L.find? fun y => y.1 == i).map (·.2)).getD []).map fun b => b.1.bind (Term.interpret ι η))
    have hfield : ∀ i qi Ti δi,
        (recordFields n positions (ps.map Pattern.toCore) .wild)[i]? = some qi →
        (cd.args.map (CheckFormation.substTy q.formation us0 []))[i]? = some Ti →
        CheckPatterns.patTy q.formation q.D.core qi Ti = some δi →
        MathMeanings cons ι ηΓ (δi.map (·.subst τs [])) (R i) := by
      intro i qi Ti δi hqi hTi hδi
      have hi : i < n := by
        have := (List.getElem?_eq_some_iff.mp hqi).1
        simpa [recordFields_length] using this
      by_cases hmem : i ∈ positions
      · obtain ⟨k, hk, hki⟩ := List.getElem_of_mem hmem
        have hw := hpos.toCore_written hk
        rw [hki, hqi] at hw
        have hkr : k < rbs.length := by have := congrArg List.length hkeys; simp at this; omega
        have hrk : rbs[k]? = some (i, rbs[k].2) := by
          have hfst : rbs[k].1 = i := by
            have := congrArg (·[k]?) hkeys
            simp [hkr, hk, hki] at this
            exact this
          simp [hkr, ← hfst]
        obtain ⟨q', F, hq, hF, hcase⟩ := hkids k i rbs[k].2 hrk
        have hqi' : qi = q'.toCore := by
          rw [hq] at hw
          simpa using hw
        subst hqi'
        have hmemL : (i, rbs[k].2) ∈ L := hperm.mem_iff.mpr (List.mem_of_getElem? hrk)
        have hfind := find?_key_of_mem hndL hmemL
        have hR : R i = rbs[k].2.map fun b => b.1.bind (Term.interpret ι η) := by
          simp only [R]
          rw [hfind]
          rfl
        rw [hR]
        obtain ⟨hTF, hsF⟩ := Pattern.reflect_con_field hDp hqs ht hcore0 hcd hwf hfs hTi hF
        rw [Ty.shiftV_zero] at hTF
        subst hTF
        rcases hcase with ⟨rfl, hb⟩ | ⟨tv, pk, htv, hqm, hpk⟩
        · rw [show CheckPatterns.patTy q.formation q.D.core Pattern.wild.toCore Ti = some [] from rfl] at hδi
          cases hδi
          rw [hb]
          exact .nil
        · have hFm := Pattern.conField_meaning (i := i) hcons hDp hqs hrows ht
            (fun cd' hcd' => by rw [hcd] at hcd'; cases hcd'; exact hwf) hfs hF hmean
          exact ih q' (List.mem_of_getElem? hq) Ti δi tv pk rbs[k].2 hsF hδi hqm hpk
            (Pattern.fieldTerm_meaning hst hFm htv)
      · have hw := RecordPatPositionsOk.toCore_unwritten (ps := ps) hi hmem
        rw [hqi] at hw
        cases hw
        rw [CheckPatterns.patTy_wild] at hδi
        cases hδi
        have hnone : (L.find? fun y => y.1 == i) = none := by
          apply find?_key_none
          intro y hy he
          have hy' : y ∈ rbs := hperm.mem_iff.mp hy
          exact hmem (he ▸ hkeys ▸ List.mem_map_of_mem hy')
        simp only [R, hnone]
        exact .nil
    have hms := CheckPatterns.patTys_meanings (cons := cons) (ι := ι) (ηΓ := ηΓ) (τs := τs) _ _ R hpts hfield
    rw [recordFields_length] at hms
    rw [hbs, List.map_flatMap]
    exact hms
  · cases hr2

/-- 篩を外した型がリストの型なら、型引数を代入した型の意味は、要素の型に代入したリストの型の意味を含む。 -/
theorem MathMeaning.subst_strip_list {cons : ConName → Option ConDecl} {ι : SymbolModel} {η : ObservationEnvModel}
    {ts : List Ty} {o : Option Observation} {e : Ty} (t : Ty)
    (h : t.stripTopRefinements = .list e) (hm : MathMeaning cons ι η (t.subst ts []) o) :
    MathMeaning cons ι η (.list (e.subst ts [])) o := by
  cases t <;> try (simp [Ty.stripTopRefinements] at h; done)
  · simp only [Ty.stripTopRefinements, Ty.list.injEq] at h
    subst h
    rwa [Ty.subst_list] at hm
  · rename_i a p
    simp only [Ty.stripTopRefinements] at h
    exact MathMeaning.subst_strip_list a h (MathMeaning.subst_refined_iff.mp hm).1

/-- リストの要素の項の値の意味: 照合する値の項の解釈がリストの観測で、位置の項の解釈が範囲の内の整数なら、要素の項
（`reflectElemValue?`）の解釈は、その位置の要素の観測である（要素の型の意味が観測の sort を定める）。 -/
theorem Pattern.elemValue_meaning {cons : ConName → Option ConDecl} {ι : SymbolModel} {η ηΓ : ObservationEnvModel}
    {e : Ty} {τs : List Ty} {s k : Term} {rd : Option (DataName × ErasedTyList)} {xs : List (Option Observation)}
    {i : Int} {v : Option Term} (hs : s.interpret ι η = some (.listValue xs)) (hk : k.interpret ι η = some (.integer i))
    (hi : 0 ≤ i ∧ i < (xs.length : Int)) (hall : ∀ x ∈ xs, MathMeaning cons ι ηΓ (e.subst τs []) x)
    (hv : reflectElemValue? e s k rd = some v) :
    MathMeaning cons ι ηΓ (e.subst τs []) (v.bind (Term.interpret ι η)) := by
  have hlt : i.toNat < xs.length := by omega
  have hx : xs[i.toNat]? = some xs[i.toNat] := List.getElem?_eq_getElem hlt
  have hmx : MathMeaning cons ι ηΓ (e.subst τs []) xs[i.toNat] := hall _ (List.getElem_mem hlt)
  unfold reflectElemValue? at hv
  revert hv
  cases hsl : e.erase.reflectSlot with
  | fixed so =>
    intro hv; cases hv
    simp only [Option.bind_some]
    rw [Term.interpret_listAtTerm, hs, hk, Observation.alignTo_some_list, Observation.alignTo_some_integer]
    rw [ErasedTy.reflectSlot_erase, Ty.reflectSlot_fixed_iff] at hsl
    obtain ⟨ob, hob, hso⟩ := hmx.subst_observed hsl
    simp only [LogicBuiltin.evalListAt, hi, and_self, ↓reduceIte, hx, Option.join_some, hob,
      Observation.alignTo, hso]
    rw [← hob]
    exact hmx
  | unobserved =>
    intro hv; cases hv
    simp only [Option.bind_some]
    rw [listAtUnobservedTerm_interpret hs hk hi, hx, Option.join_some]
    exact hmx
  | tvar _ => intro hv; cases hv

/-- リストの要素の列の束縛の値の意味: 要素の項の値が要素の型の意味を満たし、子のパターンが
`Pattern.ReflectBindMeaning` を満たせば、連結した束縛の値の列も束縛の型の列の意味を満たす。 -/
theorem Pattern.reflectMatchElems?_meaning {cons : ConName → Option ConDecl} {ι : SymbolModel}
    {η ηΓ : ObservationEnvModel} {q : Check.Input} {B : ReflectBodyEnv} {τs : List Ty}
    {e : Ty} {atK : Nat → Option (Option Term)} (hse : e.Support (· ∈ q.formation.atoms)) :
    (start : Nat) → (ps : List Pattern) → {pr : Pred} → {bs : List (Option Term × Ty)} → {δ : List Ty} →
    Pattern.reflectMatchElems? B e atK start ps = some (pr, bs) →
    CheckPatterns.patTys q.formation q.D.core (ps.map Pattern.toCore) (List.replicate ps.length e) = some δ →
    pr.interpret ι η = true →
    (∀ j v, start ≤ j → j < start + ps.length → atK j = some v →
      MathMeaning cons ι ηΓ (e.subst τs []) (v.bind (Term.interpret ι η))) →
    (∀ p ∈ ps, Pattern.ReflectBindMeaning q B cons ι η ηΓ τs p) →
    MathMeanings cons ι ηΓ (δ.map (·.subst τs [])) (bs.map fun b => b.1.bind (Term.interpret ι η))
  | _, [], _, _, _, hr, hδ, _, _, _ => by
      rw [Pattern.reflectMatchElems?] at hr
      simp only [Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨_, rfl⟩ := hr
      simp only [List.map_nil, List.length_nil, List.replicate_zero, CheckPatterns.patTys,
        Option.some.injEq] at hδ
      subst hδ
      exact .nil
  | start, p :: ps, _, _, _, hr, hδ, hpr, hat, hch => by
      simp only [List.map_cons, List.length_cons, List.replicate_succ, CheckPatterns.patTys] at hδ
      obtain ⟨δp, hp, hδ⟩ := Option.bind_eq_some_iff.mp hδ
      obtain ⟨δs, hs, hδ⟩ := Option.bind_eq_some_iff.mp hδ
      simp only [pure, Option.some.injEq] at hδ
      subst hδ
      unfold Pattern.reflectMatchElems? at hr
      obtain ⟨⟨p1, b1⟩, h1, hr⟩ := Option.bind_eq_some_iff.mp hr
      obtain ⟨⟨p2, b2⟩, h2, hr⟩ := Option.map_eq_some_iff.mp hr
      simp only [Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      obtain ⟨hp1, hp2⟩ := reflectAnd_interpret hpr
      have ih := Pattern.reflectMatchElems?_meaning hse (start + 1) ps h2 hs hp2
        (fun j v h1 h2 h3 => hat j v (by omega) (by simp only [List.length_cons]; omega) h3)
        (fun p' hm => hch p' (List.mem_cons_of_mem _ hm))
      rw [List.map_append, List.map_append]
      refine MathMeanings.append' ?_ ih
      have hpm := hch p List.mem_cons_self
      first
        | (split at h1
           · simp only [Option.some.injEq, Prod.mk.injEq] at h1
             obtain ⟨_, rfl⟩ := h1
             rw [show CheckPatterns.patTy q.formation q.D.core Pattern.wild.toCore e = some [] from rfl] at hp
             cases hp
             exact .nil
           · obtain ⟨v, hv, hpv⟩ := Option.bind_eq_some_iff.mp h1
             exact hpm e δp v p1 b1 hse hp hpv hp1
               (hat start v (Nat.le_refl _) (by simp only [List.length_cons]; omega) hv))
        | (obtain ⟨v, hv, hpv⟩ := Option.bind_eq_some_iff.mp h1
           exact hpm e δp v p1 b1 hse hp hpv hp1
             (hat start v (Nat.le_refl _) (by simp only [List.length_cons]; omega) hv))

/-- リストのパターンの束縛の値の意味（子の言明を帰納法の仮定に取る形）: 長さの条件が要素の位置を範囲の内に置き、
残りの束縛は範囲の内の部分の列である。 -/
theorem Pattern.reflectBindMeaning_list_of_children {cons : ConName → Option ConDecl} {ι : SymbolModel}
    {η ηΓ : ObservationEnvModel} {q : Check.Input} {B : ReflectBodyEnv} {τs : List Ty}
    (before : List Pattern) (rest : Option ListRest) (after : List Pattern)
    (ihb : ∀ p ∈ before, Pattern.ReflectBindMeaning q B cons ι η ηΓ τs p)
    (iha : ∀ p ∈ after, Pattern.ReflectBindMeaning q B cons ι η ηΓ τs p) :
    Pattern.ReflectBindMeaning q B cons ι η ηΓ τs (.list before rest after) := by
  intro t δ s m bs ht hδ hr hm hmean
  unfold CheckPatterns.surfacePatTy at hδ
  rw [Pattern.toCore_list] at hδ
  obtain ⟨t', δb, δa, hcore, hb, ha, rfl⟩ := CheckPatterns.patTy_list_some hδ
  simp only [List.length_map] at hb ha
  rw [Pattern.reflectMatch?] at hr
  obtain ⟨s0, hs0, hr1⟩ := Option.bind_eq_some_iff.mp hr
  subst hs0
  clear hr
  split at hr1
  · next e hstrip =>
    obtain ⟨⟨p1, b1⟩, h1, hr2⟩ := Option.bind_eq_some_iff.mp hr1
    obtain ⟨⟨p2, b2⟩, h2, hr3⟩ := Option.map_eq_some_iff.mp hr2
    simp only [Prod.mk.injEq] at hr3
    obtain ⟨rfl, rfl⟩ := hr3
    have hte : t' = e := by
      rw [Ty.core_eq_stripTopRefinements, hstrip] at hcore
      simp only [Ty.list.injEq] at hcore
      exact hcore.symm
    subst hte
    have hse : t'.Support (· ∈ q.formation.atoms) := by
      have := (Ty.support_core_iff _ t).mpr ht
      rw [Ty.core_eq_stripTopRefinements, hstrip] at this
      simpa only [Ty.Support] using this
    rw [Option.bind_some] at hmean
    obtain ⟨xs, hxs, hall⟩ := (MathMeaning.subst_strip_list t hstrip hmean).list_elems
    obtain ⟨hlen, hp12⟩ := reflectAnd_interpret hm
    obtain ⟨hp1, hp2⟩ := reflectAnd_interpret hp12
    have hlenv : (Term.measure .listLength s0).interpret ι η = some (.integer xs.length) := by
      simp [Term.interpret, hxs, Observation.measure]
    have hlen' : before.length + after.length ≤ xs.length := by
      cases rest with
      | none =>
        simp only [Pred.interpret, Pred.atomValue, integerAs, observeAs, hlenv, Term.interpret_integer,
          Observation.sort, ↓reduceIte, decide_eq_true_eq] at hlen
        omega
      | some _ =>
        simp only [Pred.interpret, Pred.atomValue, integerAs, observeAs, hlenv, Term.interpret_integer,
          Observation.sort, ↓reduceIte, decide_eq_true_eq] at hlen
        omega
    have hB := Pattern.reflectMatchElems?_meaning (q := q) (τs := τs) (ηΓ := ηΓ) hse 0 before h1 hb hp1
      (fun j v _ hj hv => Pattern.elemValue_meaning hxs (Term.interpret_integer ι η j) (by omega) hall hv) ihb
    have hA := Pattern.reflectMatchElems?_meaning (q := q) (τs := τs) (ηΓ := ηΓ) hse 0 after h2 ha hp2
      (fun j v _ hj hv => Pattern.elemValue_meaning hxs (Term.interpret_patternLength hxs _) (by omega) hall hv) iha
    simp only [List.map_append]
    refine MathMeanings.append' (MathMeanings.append' hB ?_) hA
    cases rest with
    | none => exact .nil
    | some r =>
      cases r with
      | skip => exact .nil
      | bind =>
        refine .cons ?_ .nil
        simp only [Option.bind_some]
        rw [Ty.normWith_eq_norm _ _ (by simpa only [Ty.Support] using hse), MathMeaning.norm_subst_iff,
          Ty.subst_list]
        rw [Term.interpret_listSliceTerm, hxs, Term.interpret_patternLength hxs, Term.interpret_integer,
          Observation.alignTo_some_list, Observation.alignTo_some_integer, Observation.alignTo_some_integer]
        have hin : (0 : Int) ≤ (before.length : Int) ∧ (before.length : Int) ≤ (xs.length : Int) + -(after.length : Int) ∧
            (xs.length : Int) + -(after.length : Int) ≤ (xs.length : Int) := by omega
        simp only [LogicBuiltin.eval, hin, and_self, ↓reduceIte, Observation.alignTo_some_list]
        exact MathMeaning.list_drop_take (MathMeaning.list_mk hall) _ _
  · cases hr1

/-- パターンの束縛の値の意味は、全てのパターンについて成り立つ: `_`・変数・定数・範囲は直接に、構成子・record・
リストは子の言明から示す。 -/
theorem Pattern.reflectBindMeaning_all {cons : ConName → Option ConDecl} {ι : SymbolModel}
    {η ηΓ : ObservationEnvModel} {q : Check.Input} {B : ReflectBodyEnv} {τs : List Ty}
    (hcons : cons = q.D.core.cons) (hDp : ReflectPatternDeclsAgree q B) (hqs : q.formation.Sound q.D.core)
    (hrows : ∀ c cd, q.D.core.cons c = some cd → ∀ f ∈ cd.args, f.RowsIn (· < 0)) :
    (pat : Pattern) → Pattern.ReflectBindMeaning q B cons ι η ηΓ τs pat
  | .wild => Pattern.reflectBindMeaning_wild q B cons ι η ηΓ τs
  | .var => Pattern.reflectBindMeaning_var q B cons ι η ηΓ τs
  | .con x c ps => Pattern.reflectBindMeaning_con_of_children hcons hDp hqs hrows x c ps
      fun p _ => Pattern.reflectBindMeaning_all hcons hDp hqs hrows p
  | .record c n positions ps => Pattern.reflectBindMeaning_record_of_children hcons hDp hqs hrows c n positions ps
      fun p _ => Pattern.reflectBindMeaning_all hcons hDp hqs hrows p
  | .list before rest after => Pattern.reflectBindMeaning_list_of_children before rest after
      (fun p _ => Pattern.reflectBindMeaning_all hcons hDp hqs hrows p)
      (fun p _ => Pattern.reflectBindMeaning_all hcons hDp hqs hrows p)
  | .unit => Pattern.reflectBindMeaning_leaf q B cons ι η ηΓ τs _ (.inl rfl)
  | .integer _ => Pattern.reflectBindMeaning_leaf q B cons ι η ηΓ τs _ (.inr (.inl ⟨_, rfl⟩))
  | .negInt _ => Pattern.reflectBindMeaning_leaf q B cons ι η ηΓ τs _ (.inr (.inr (.inl ⟨_, rfl⟩)))
  | .boolean _ => Pattern.reflectBindMeaning_leaf q B cons ι η ηΓ τs _ (.inr (.inr (.inr (.inl ⟨_, rfl⟩))))
  | .character _ =>
      Pattern.reflectBindMeaning_leaf q B cons ι η ηΓ τs _ (.inr (.inr (.inr (.inr (.inl ⟨_, rfl⟩)))))
  | .string _ =>
      Pattern.reflectBindMeaning_leaf q B cons ι η ηΓ τs _ (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, rfl⟩))))))
  | .range _ _ =>
      Pattern.reflectBindMeaning_leaf q B cons ι η ηΓ τs _ (.inr (.inr (.inr (.inr (.inr (.inr ⟨_, _, rfl⟩))))))
termination_by pat => sizeOf pat
decreasing_by
  all_goals
    simp_wf
    first
      | (have := List.sizeOf_lt_of_mem ‹_ ∈ ps›; omega)
      | (have := List.sizeOf_lt_of_mem ‹_ ∈ before›; omega)
      | (have := List.sizeOf_lt_of_mem ‹_ ∈ after›; omega)

end Benitoite.Release.Refinement.Surface
