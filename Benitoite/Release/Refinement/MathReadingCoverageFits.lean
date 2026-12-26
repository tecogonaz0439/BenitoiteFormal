import Benitoite.Release.Refinement.MathReadingCoverageAgree

/-!
# 照合の一致の前提をパターンの型付けと宣言の対応から得る

`MathReadingCoverageAgree.lean` の `reflectMatch_covered_of_copy` は、パターンの型付けの補助の述語（`PatternFits`）と
写しの宣言の一致（`ReflectFieldsAgree`）を前提に置く。ここでは、二つを処理系の検査が確かめる判断から得る。

- パターンの型付けの分解（`PatTy.peel_con`・`peel_list`・`peel_const`・`peel_range`）: 型付けの変換（正規形の等しい型
  への置き換え）と篩を外し、規則の形を取り出す。
- `PatternFits.of_patTy`: 型付け（`PatTy`）が通る `Pattern.Plain` のパターンは型に合う。`Pattern.Plain` は、整数の
  定数と整数の範囲を含まず、record のパターンの位置が正しい（`RecordPatPositionsOk`）パターンである。整数のパターンは
  前からある `reflectMatch_integer_covered` が扱う。
- `reflectMatch_covered_of_typing`: 網羅の判定、照合する型が有限化の原子の上にあること、選択肢の型付け
  （`CheckPatterns.surfacePatTy`）、パターンの宣言の対応（`ReflectPatternDeclsAgree`）から、照合の条件が真になる選択肢を
  得る。
- `Arms.reflectCases?_ok`: `match` の腕の列の写しが作れれば、全ての選択肢のパターンの写しが作れる（`hok`）。
  `Arms.reflectMatch_covered_of_typing` は、網羅の判定を整数のパターンも guard も持たない選択肢のパターン
  （`Arms.reflectPlainPatterns`）で受け、`hok` を腕の列の写しから得る。
-/

namespace Benitoite.Release.Refinement
namespace ShapeCov
open _root_.Benitoite.Release.Refinement.Surface

theorem Ty.norm_core_refined (a : Ty) (φ : Pred) : (Ty.refined a φ).norm.core = a.norm.core := by
  rw [Ty.core_norm, Ty.core_norm]; rfl

/-- 構成子のパターンの型付けの分解（変換と篩を外す）。 -/
theorem PatTy.peel_con {P : Program} {cp : Pat} {a : Ty} {δ : List Ty} (h : PatTy P cp a δ) :
    ∀ {c : ConName} {cps : List Pat}, cp = .con c cps →
      ∃ cd ts δ', a.norm.core = .data cd.data (Ty.normTys ts) ∧ P.cons c = some cd ∧
        PatTys P cps (cd.args.map (Ty.subst ts [])) δ' :=
  match h with
  | .P_Wild | .P_Var | .P_Const _ | .P_RangeInt | .P_RangeChar | .P_List _ _ _ => fun he => by cases he
  | .P_Convert hn h' => fun he => by
    obtain ⟨cd, ts, δ', h1, h2, h3⟩ := PatTy.peel_con h' he
    exact ⟨cd, ts, δ', by rw [← hn]; exact h1, h2, h3⟩
  | .P_Refined h' => fun he => by
    obtain ⟨cd, ts, δ', h1, h2, h3⟩ := PatTy.peel_con h' he
    exact ⟨cd, ts, δ', by rw [Ty.norm_core_refined]; exact h1, h2, h3⟩
  | .P_Con hc _ _ hs => fun he => by
    cases he
    exact ⟨_, _, _, rfl, hc, hs⟩
termination_by structural h

/-- リストのパターンの型付けの分解。 -/
theorem PatTy.peel_list {P : Program} {cp : Pat} {a : Ty} {δ : List Ty} (h : PatTy P cp a δ) :
    ∀ {cb : List Pat} {rest : Option ListRest} {ca : List Pat}, cp = .list cb rest ca →
      ∃ e δb δa, a.norm.core = .list e.norm ∧ PatTys P cb (List.replicate cb.length e) δb ∧
        PatTys P ca (List.replicate ca.length e) δa :=
  match h with
  | .P_Wild | .P_Var | .P_Const _ | .P_RangeInt | .P_RangeChar | .P_Con _ _ _ _ => fun he => by cases he
  | .P_Convert hn h' => fun he => by
    obtain ⟨e, δb, δa, h1, h2, h3⟩ := PatTy.peel_list h' he
    exact ⟨e, δb, δa, by rw [← hn]; exact h1, h2, h3⟩
  | .P_Refined h' => fun he => by
    obtain ⟨e, δb, δa, h1, h2, h3⟩ := PatTy.peel_list h' he
    exact ⟨e, δb, δa, by rw [Ty.norm_core_refined]; exact h1, h2, h3⟩
  | .P_List hb ha _ => fun he => by
    cases he
    exact ⟨_, _, _, rfl, hb, ha⟩
termination_by structural h

/-- 定数のパターンの型付けの分解。 -/
theorem PatTy.peel_const {P : Program} {cp : Pat} {a : Ty} {δ : List Ty} (h : PatTy P cp a δ) :
    ∀ {k : Benitoite.Release.Const}, cp = .const k → a.norm.core = (embedConst k).type.norm.core :=
  match h with
  | .P_Wild | .P_Var | .P_RangeInt | .P_RangeChar | .P_Con _ _ _ _ | .P_List _ _ _ => fun he => by cases he
  | .P_Convert hn h' => fun he => by rw [← hn]; exact PatTy.peel_const h' he
  | .P_Refined h' => fun he => by rw [Ty.norm_core_refined]; exact PatTy.peel_const h' he
  | .P_Const _ => fun he => by cases he; rfl
termination_by structural h

/-- 範囲のパターンの型付けの分解: 文字の範囲なら型は文字。 -/
theorem PatTy.peel_range {P : Program} {cp : Pat} {a : Ty} {δ : List Ty} (h : PatTy P cp a δ) :
    ∀ {l : Char} {hi : Benitoite.Release.Const}, cp = .range (.character l) hi →
      a.norm.core = .base .character ∧ ∃ u, hi = .character u :=
  match h with
  | .P_Wild | .P_Var | .P_Const _ | .P_Con _ _ _ _ | .P_List _ _ _ => fun he => by cases he
  | .P_RangeInt => fun he => by cases he
  | .P_Convert hn h' => fun he => by rw [← hn]; exact PatTy.peel_range h' he
  | .P_Refined h' => fun he => by rw [Ty.norm_core_refined]; exact PatTy.peel_range h' he
  | .P_RangeChar => fun he => by cases he; exact ⟨rfl, _, rfl⟩
termination_by structural h

/-- 型付けの列の位置の分解。 -/
theorem PatTys.get {P : Program} : {cps : List Pat} → {as δ : List Ty} → PatTys P cps as δ →
    ∀ {i : Nat} {cp : Pat}, cps[i]? = some cp → ∃ a δ', as[i]? = some a ∧ PatTy P cp a δ'
  | [], _, _, _, _, _, hi => by simp at hi
  | _ :: _, _, _, .cons h1 _, 0, _, hi => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; exact ⟨_, _, rfl, h1⟩
  | _ :: _, _, _, .cons _ h2, i + 1, _, hi => by
    simp only [List.getElem?_cons_succ] at hi ⊢; exact PatTys.get h2 hi

theorem Const.legacy_eq_character {k : Refinement.Const} {u : Char} (h : k.legacy = .character u) :
    k = .character u := by
  cases k <;> simp [Refinement.Const.legacy] at h ⊢ <;> exact h

mutual
  /-- 照合の一致が扱う形のパターン: 整数の定数と整数の範囲を含まず、record のパターンの位置が正しい（数の一致・
  空でない・重複しない・範囲の中。型付けの規則の `Pattern.Valid` と同じ条件）。 -/
  def Pattern.Plain : Pattern → Prop
    | .integer _ | .negInt _ => False
    | .range lo _ => ∃ l, lo = .character l
    | .con _ _ ps => Pattern.PlainList ps
    | .record _ n positions ps => RecordPatPositionsOk n positions ps.length ∧ Pattern.PlainList ps
    | .list before _ after => Pattern.PlainList before ∧ Pattern.PlainList after
    | .wild | .var | .unit | .boolean _ | .character _ | .string _ => True
  def Pattern.PlainList : List Pattern → Prop
    | [] => True
    | p :: ps => Pattern.Plain p ∧ Pattern.PlainList ps
end

mutual
  /-- パターンの型付けから照合の一致の型付けへ: 型付けが通る `Pattern.Plain` のパターンは、型に合う。 -/
  theorem PatternFits.of_patTy {P : Program} {cons : ConName → Option ConDecl} (hc : ∀ c, cons c = P.cons c) :
      (p : Pattern) → Pattern.Plain p → ∀ {a : Ty} {δ : List Ty}, PatTy P p.toCore a δ → PatternFits cons a p
    | .wild, _, _, _, _ | .var, _, _, _, _ => trivial
    | .integer _, hn, _, _, _ | .negInt _, hn, _, _, _ => hn.elim
    | .unit, _, _, _, h => by
      have := PatTy.peel_const h rfl
      simp only [PatternFits]; rw [this]; rfl
    | .boolean _, _, _, _, h => by
      have := PatTy.peel_const h rfl
      simp only [PatternFits]; rw [this]; rfl
    | .character _, _, _, _, h => by
      have := PatTy.peel_const h rfl
      simp only [PatternFits]; rw [this]; rfl
    | .string _, _, _, _, h => by
      have := PatTy.peel_const h rfl
      simp only [PatternFits]; rw [this]; rfl
    | .range lo hi, hn, _, _, h => by
      obtain ⟨l, rfl⟩ := hn
      obtain ⟨hk, u, hu⟩ := PatTy.peel_range h rfl
      simp only [PatternFits]
      exact ⟨by rw [hk]; rfl, ⟨l, rfl⟩, ⟨u, Const.legacy_eq_character hu⟩⟩
    | .con _ c ps, hn, _, _, h => by
      obtain ⟨cd, ts, δ', h1, h2, h3⟩ := PatTy.peel_con h rfl
      simp only [PatternFits]
      refine ⟨cd.data, Ty.normTys ts, cd, h1, by rw [hc]; exact h2, ?_⟩
      have h3' : PatTys P (Pattern.toCoreList ps) (cd.args.map (Ty.subst (Ty.normTys ts) [])) δ' := by
        rw [List.map_congr_left fun A _ => Ty.subst_norm_images A ts]; exact h3
      exact PatternsFit.of_patTys hc ps hn h3'
    | .record c n positions ps, hn, _, _, h => by
      obtain ⟨⟨hpl, _, hnd, hlt⟩, hn'⟩ := hn
      obtain ⟨cd, ts, δ', h1, h2, h3⟩ := PatTy.peel_con h rfl
      simp only [PatternFits]
      refine ⟨cd.data, Ty.normTys ts, cd, h1, by rw [hc]; exact h2, ?_⟩
      have h3' : PatTys P (recordFields n positions (Pattern.toCoreList ps) .wild)
          (cd.args.map (Ty.subst (Ty.normTys ts) [])) δ' := by
        rw [List.map_congr_left fun A _ => Ty.subst_norm_images A ts]; exact h3
      have hlen : (Pattern.toCoreList ps).length = positions.length := by
        rw [Pattern.toCoreList_eq_map, List.length_map, hpl]
      refine PatternsFitAt.of_patTys hc positions ps hn' ?_ hpl
      intro j k q hk hq
      obtain ⟨hj, hk'⟩ := List.getElem?_eq_some_iff.mp hk
      have hja : j < (Pattern.toCoreList ps).length := by rw [hlen]; exact hj
      have hr := recordFields_getElem_written (n := n) Pat.wild hnd hlen hlt hj
      rw [hk'] at hr
      have hqc : (Pattern.toCoreList ps)[j]? = some q.toCore := by
        rw [Pattern.toCoreList_eq_map, List.getElem?_map, hq]; rfl
      rw [List.getElem?_eq_getElem hja] at hqc
      exact PatTys.get h3' (by rw [hr]; exact hqc)
    | .list before rest after, hn, _, _, h => by
      obtain ⟨e, δb, δa, h1, h2, h3⟩ := PatTy.peel_list h rfl
      simp only [PatternFits]
      have hb : (Pattern.toCoreList before).length = before.length := by
        rw [Pattern.toCoreList_eq_map, List.length_map]
      have ha : (Pattern.toCoreList after).length = after.length := by
        rw [Pattern.toCoreList_eq_map, List.length_map]
      rw [hb] at h2
      rw [ha] at h3
      exact ⟨e.norm, h1, PatternsFitEach.of_norm_eq (Ty.norm_idem e).symm before
        (PatternsFitEach.of_patTys hc before hn.1 h2),
        PatternsFitEach.of_norm_eq (Ty.norm_idem e).symm after (PatternsFitEach.of_patTys hc after hn.2 h3)⟩
  theorem PatternsFit.of_patTys {P : Program} {cons : ConName → Option ConDecl} (hc : ∀ c, cons c = P.cons c) :
      (ps : List Pattern) → Pattern.PlainList ps → ∀ {as δ : List Ty}, PatTys P (Pattern.toCoreList ps) as δ →
        PatternsFit cons as ps
    | [], _, _, _, h => by cases h; trivial
    | p :: ps, hn, _, _, h => by
      cases h with
      | cons h1 h2 => exact ⟨PatternFits.of_patTy hc p hn.1 h1, PatternsFit.of_patTys hc ps hn.2 h2⟩
  theorem PatternsFitEach.of_patTys {P : Program} {cons : ConName → Option ConDecl} (hc : ∀ c, cons c = P.cons c) :
      (ps : List Pattern) → Pattern.PlainList ps → ∀ {e : Ty} {δ : List Ty},
        PatTys P (Pattern.toCoreList ps) (List.replicate ps.length e) δ → PatternsFitEach cons e ps
    | [], _, _, _, _ => trivial
    | p :: ps, hn, e, _, h => by
      simp only [Pattern.toCoreList, List.length_cons, List.replicate_succ] at h
      cases h with
      | cons h1 h2 => exact ⟨PatternFits.of_patTy hc p hn.1 h1, PatternsFitEach.of_patTys hc ps hn.2 h2⟩
  theorem PatternsFitAt.of_patTys {P : Program} {cons : ConName → Option ConDecl} (hc : ∀ c, cons c = P.cons c) :
      (ks : List Nat) → (ps : List Pattern) → Pattern.PlainList ps → ∀ {fs : List Ty},
        (∀ (j k : Nat) (q : Pattern), ks[j]? = some k → ps[j]? = some q →
          ∃ a δ', fs[k]? = some a ∧ PatTy P q.toCore a δ') →
        ks.length = ps.length → PatternsFitAt cons fs ks ps
    | [], [], _, _, _, _ => trivial
    | [], _ :: _, _, _, _, hl => by simp at hl
    | _ :: _, [], _, _, _, hl => by simp at hl
    | k :: ks, q :: qs, hn, _, H, hl => by
      obtain ⟨a, δ', ha, hq⟩ := H 0 k q rfl rfl
      exact ⟨⟨a, ha, PatternFits.of_patTy hc q hn.1 hq⟩, PatternsFitAt.of_patTys hc ks qs hn.2
        (fun j k' q' h1 h2 => H (j + 1) k' q' (by simpa using h1) (by simpa using h2)) (by simpa using hl)⟩
end

section Covered

variable {ι : SymbolModel} {η : ObservationEnvModel}

/-- 網羅の判定と型付けから観測の側の照合へ: 網羅の判定が通り、照合する値の項の解釈が数学の意味を満たし、照合する型が
有限化の原子の上にあり、全ての選択肢のパターンが `Pattern.Plain` で型付けが通り写しが作れれば、照合の条件が真になる
選択肢がある。パターンの型付けの前提（`PatternFits`）と写しの宣言の一致（`ReflectFieldsAgree`）を、型付け
（`CheckPatterns.surfacePatTy`）とパターンの宣言の対応（`ReflectPatternDeclsAgree`）から得る。 -/
theorem reflectMatch_covered_of_typing {q : Check.Input} {view : CoverageView} {a : Ty} {ps : List Pattern}
    (hqs : q.formation.Sound q.D.core) (hex : Check.exhaustive q view a (ps.map Pattern.toCore) = true)
    {B : ReflectBodyEnv} (hD : ReflectPatternDeclsAgree q B) {s : Term}
    (hsa : a.Support (· ∈ q.formation.atoms)) {ι' : SymbolModel} {η' : ObservationEnvModel}
    (hm : MathMeaning q.D.core.cons ι' η' a (s.interpret ι η))
    (hty : ∀ p ∈ ps, ∃ δ, CheckPatterns.surfacePatTy q.formation q.D p a = some δ) (hpl : ∀ p ∈ ps, Pattern.Plain p)
    (hok : ∀ p ∈ ps, ∃ g bs, p.reflectMatch? B (some s) a = some (g, bs)) :
    ∃ p ∈ ps, ∃ g bs, p.reflectMatch? B (some s) a = some (g, bs) ∧ g.interpret ι η = true := by
  refine reflectMatch_covered_of_copy hqs.ctors hex (fun _ => rfl) (ReflectFieldsAgree.of_decls hD hqs)
    (by rw [hD.atoms]; exact hsa) hm ?_ hok
  intro p hp
  obtain ⟨δ, hδ⟩ := hty p hp
  exact PatternFits.of_patTy (fun _ => rfl) p (hpl p hp) (CheckPatterns.surfacePatTy_sound hqs hsa hδ)

end Covered

/-- 腕の列の全ての選択肢のパターン（guard のある腕を含む）。 -/
def Arms.altPatterns : Arms → List Pattern
  | .nil => []
  | .cons alts _ _ rest => alts.map (·.pat) ++ Arms.altPatterns rest

/-- 選択肢の照合の写しが作れれば、各々の選択肢のパターンの写しが作れる。 -/
theorem reflectAlternatives?_ok {B : ReflectBodyEnv} {s : Option Term} {a : Ty} {alts : List Alternative}
    {r : Pred × List (Option Term × Ty)} (h : reflectAlternatives? B s a alts = some r) :
    ∀ alt ∈ alts, ∃ g bs, alt.pat.reflectMatch? B s a = some (g, bs) := by
  unfold reflectAlternatives? at h
  split at h
  · intro alt' hm
    simp only [List.mem_singleton] at hm
    subst hm
    exact ⟨r.1, r.2, h⟩
  · obtain ⟨rs, hrs, _⟩ := Option.bind_eq_some_iff.mp h
    intro alt hm
    obtain ⟨y, _, hy⟩ := mapM_some_of_mem hrs alt hm
    exact ⟨y.1, y.2, hy⟩

/-- 変数を束縛する選択肢の選ぶ条件の写しが作れれば、各々の選択肢のパターンの写しが作れる。 -/
theorem reflectAltSelections?_ok {B : ReflectBodyEnv} {s : Option Term} {a : Ty} {alts : List Alternative}
    {sel : List (Pred × List (Option Term × Ty))} (h : reflectAltSelections? B s a alts = some sel) :
    ∀ alt ∈ alts, ∃ g bs, alt.pat.reflectMatch? B s a = some (g, bs) := by
  unfold reflectAltSelections? at h
  obtain ⟨ms, hms, _⟩ := Option.map_eq_some_iff.mp h
  intro alt hm
  obtain ⟨y, _, hy⟩ := mapM_some_of_mem hms alt hm
  obtain ⟨⟨p, bs⟩, hpb, _⟩ := Option.bind_eq_some_iff.mp hy
  exact ⟨p, bs, hpb⟩

/-- 腕の列の写しが作れれば、全ての選択肢のパターンの写しが作れる（`reflectMatch_covered_of_typing` の `hok`）。 -/
theorem Arms.reflectCases?_ok {B : ReflectBodyEnv} {s : Option Term} {a : Ty} :
    (arms : Arms) → ∀ {E : ReflectTermEnv} {path : List Pred} {excl : Pred} {g : Check.Guide} {o : ReflectSlotOut},
      arms.reflectCases? B E path s a excl g = some o →
      ∀ p ∈ Arms.altPatterns arms, ∃ g bs, p.reflectMatch? B s a = some (g, bs)
  | .nil, _, _, _, _, _, _ => by simp [Arms.altPatterns]
  | .cons alts none body rest, E, path, excl, g, o, h => by
    unfold Arms.reflectCases? at h
    obtain ⟨gs, _, h⟩ := Option.bind_eq_some_iff.mp h
    have hall : (∀ alt ∈ alts, ∃ g bs, alt.pat.reflectMatch? B s a = some (g, bs)) ∧
        ∃ E' path' excl' g' o', rest.reflectCases? B E' path' s a excl' g' = some o' := by
      split at h
      · next c bs hr =>
        obtain ⟨ob, _, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨orest, hrest, _⟩ := Option.map_eq_some_iff.mp h
        exact ⟨reflectAlternatives?_ok hr, _, _, _, _, _, hrest⟩
      · obtain ⟨sel, hsel, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨rs, _, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨orest, hrest, _⟩ := Option.map_eq_some_iff.mp h
        exact ⟨reflectAltSelections?_ok hsel, _, _, _, _, _, hrest⟩
    obtain ⟨hal, _, _, _, _, _, hrest⟩ := hall
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨alt, halt, rfl⟩ := List.mem_map.mp hp
      exact hal alt halt
    · exact Arms.reflectCases?_ok rest hrest p hp
  | .cons alts (some ge) body rest, E, path, excl, g, o, h => by
    unfold Arms.reflectCases? at h
    obtain ⟨gs, _, h⟩ := Option.bind_eq_some_iff.mp h
    have hall : (∀ alt ∈ alts, ∃ g bs, alt.pat.reflectMatch? B s a = some (g, bs)) ∧
        ∃ E' path' excl' g' o', rest.reflectCases? B E' path' s a excl' g' = some o' := by
      split at h
      · next c bs hr =>
        obtain ⟨og, _, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨pg, _, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨ob, _, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨orest, hrest, _⟩ := Option.map_eq_some_iff.mp h
        exact ⟨reflectAlternatives?_ok hr, _, _, _, _, _, hrest⟩
      · obtain ⟨sel, hsel, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨rs, _, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨orest, hrest, _⟩ := Option.map_eq_some_iff.mp h
        exact ⟨reflectAltSelections?_ok hsel, _, _, _, _, _, hrest⟩
    obtain ⟨hal, _, _, _, _, _, hrest⟩ := hall
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨alt, halt, rfl⟩ := List.mem_map.mp hp
      exact hal alt halt
    · exact Arms.reflectCases?_ok rest hrest p hp

/-- 整数のパターンも guard も持たない選択肢のパターンは、全ての選択肢のパターンの中にある。 -/
theorem Arms.reflectPlainPatterns_sub : (arms : Arms) → ∀ p ∈ arms.reflectPlainPatterns, p ∈ Arms.altPatterns arms
  | .nil, _, hp => by simp [Arms.reflectPlainPatterns] at hp
  | .cons alts none _ rest, p, hp => by
    simp only [Arms.reflectPlainPatterns, List.mem_append, List.mem_filter] at hp
    simp only [Arms.altPatterns, List.mem_append]
    rcases hp with hp | hp
    · exact .inl hp.1
    · exact .inr (Arms.reflectPlainPatterns_sub rest p hp)
  | .cons _ (some _) _ rest, p, hp => by
    simp only [Arms.reflectPlainPatterns] at hp
    simp only [Arms.altPatterns, List.mem_append]
    exact .inr (Arms.reflectPlainPatterns_sub rest p hp)

section ArmsCovered

variable {ι : SymbolModel} {η : ObservationEnvModel}

/-- `match` の腕の列の写しが作れれば、`reflectMatch_covered_of_typing` の `hok` は満たされる: 網羅の判定が整数の
パターンも guard も持たない選択肢のパターン（`Arms.reflectPlainPatterns`。`Arms.reflectMatchCovered` が網羅を求める列）
で通れば、その中に照合の条件が真になる選択肢がある。 -/
theorem Arms.reflectMatch_covered_of_typing {q : Check.Input} {view : CoverageView} {a : Ty} {arms : Arms}
    (hqs : q.formation.Sound q.D.core) {B : ReflectBodyEnv} (hD : ReflectPatternDeclsAgree q B) {s : Term}
    {E : ReflectTermEnv} {path : List Pred} {excl : Pred} {g : Check.Guide} {o : ReflectSlotOut}
    (harms : arms.reflectCases? B E path (some s) a excl g = some o)
    (hex : Check.exhaustive q view a (arms.reflectPlainPatterns.map Pattern.toCore) = true)
    (hsa : a.Support (· ∈ q.formation.atoms)) {ι' : SymbolModel} {η' : ObservationEnvModel}
    (hm : MathMeaning q.D.core.cons ι' η' a (s.interpret ι η))
    (hty : ∀ p ∈ arms.reflectPlainPatterns, ∃ δ, CheckPatterns.surfacePatTy q.formation q.D p a = some δ)
    (hpl : ∀ p ∈ arms.reflectPlainPatterns, Pattern.Plain p) :
    ∃ p ∈ arms.reflectPlainPatterns, ∃ g bs, p.reflectMatch? B (some s) a = some (g, bs) ∧ g.interpret ι η = true :=
  ShapeCov.reflectMatch_covered_of_typing hqs hex hD hsa hm hty hpl
    (fun p hp => Arms.reflectCases?_ok arms harms p (Arms.reflectPlainPatterns_sub arms p hp))

end ArmsCovered

end ShapeCov
end Benitoite.Release.Refinement
