import Benitoite.Release.Refinement.MathReadingCoverageFits

/-!
# 照合の一致の型付けの前提を `match` の腕の列の型付けから得る

`MathReadingCoverageFits.lean` の `Arms.reflectMatch_covered_of_typing` は、選択肢のパターンが `Pattern.Plain` で
型付けが通ることを前提に置く。ここでは、二つを処理系の型付けの規則（`HasArmsQ`）から得る。

- `Pattern.plain_of_valid`: 型付け（`PatTy`）が通り、妥当（`Pattern.Valid`）で、整数のパターンを持たない
  （`Pattern.reflectHasInteger = false`）パターンは `Pattern.Plain` である。範囲のパターンの両端は整数か文字で
  （`PatTy.peel_range_ends`）、整数でなければ文字である。
- `Arms.plain_of_hasArms`: 腕の列の型付けから、整数のパターンも guard も持たない選択肢のパターン
  （`Arms.reflectPlainPatterns`）は `Pattern.Plain` で、照合する型で型付けが通る。型付けの規則の `Alternative.Valid` と
  `AltsTy` を読む。
- `Arms.reflectMatch_covered_of_hasArms`: 腕の列の型付けと写しと網羅の判定から、照合の条件が真になる選択肢を得る。
-/

namespace Benitoite.Release.Refinement
namespace ShapeCov
open _root_.Benitoite.Release.Refinement.Surface

/-- 範囲のパターンの型付けの分解: 両端は整数か文字。 -/
theorem PatTy.peel_range_ends {P : Program} {cp : Pat} {a : Ty} {δ : List Ty} (h : PatTy P cp a δ) :
    ∀ {lo hi : Benitoite.Release.Const}, cp = .range lo hi →
      (∃ x y, lo = .integer x ∧ hi = .integer y) ∨ ∃ x y, lo = .character x ∧ hi = .character y :=
  match h with
  | .P_Wild | .P_Var | .P_Const _ | .P_Con _ _ _ _ | .P_List _ _ _ => fun he => by cases he
  | .P_RangeInt => fun he => by cases he; exact .inl ⟨_, _, rfl, rfl⟩
  | .P_RangeChar => fun he => by cases he; exact .inr ⟨_, _, rfl, rfl⟩
  | .P_Convert _ h' => fun he => PatTy.peel_range_ends h' he
  | .P_Refined h' => fun he => PatTy.peel_range_ends h' he
termination_by structural h

theorem Const.legacy_eq_integer {k : Refinement.Const} {x : Integer64Value} (h : k.legacy = .integer x) :
    k = .integer x := by
  cases k <;> simp [Refinement.Const.legacy] at h ⊢ <;> exact h

mutual
  /-- 型付けが通り妥当で整数のパターンを持たないパターンは `Pattern.Plain` である。 -/
  theorem Pattern.plain_of_valid {P : Program} :
      (p : Pattern) → p.Valid → p.reflectHasInteger = false → ∀ {a : Ty} {δ : List Ty}, PatTy P p.toCore a δ →
        Pattern.Plain p
    | .wild, _, _, _, _, _ | .var, _, _, _, _, _ | .unit, _, _, _, _, _ | .boolean _, _, _, _, _, _
    | .character _, _, _, _, _, _ | .string _, _, _, _, _, _ => trivial
    | .integer _, _, hi, _, _, _ | .negInt _, _, hi, _, _, _ => by simp [Pattern.reflectHasInteger] at hi
    | .range lo hi, _, hn, _, _, h => by
      simp only [Pattern.reflectHasInteger] at hn
      rcases PatTy.peel_range_ends h rfl with ⟨x, _, hx, _⟩ | ⟨x, _, hx, _⟩
      · rw [Const.legacy_eq_integer hx] at hn; simp [Const.reflectInteger] at hn
      · exact ⟨x, Const.legacy_eq_character hx⟩
    | .con _ c ps, hv, hn, _, _, h => by
      obtain ⟨cd, ts, δ', _, _, h3⟩ := PatTy.peel_con h rfl
      simp only [Pattern.reflectHasInteger] at hn
      simp only [Pattern.Valid] at hv
      exact Pattern.plainList_of_valid ps hv hn h3
    | .record c n positions ps, hv, hn, _, _, h => by
      obtain ⟨cd, ts, δ', _, _, h3⟩ := PatTy.peel_con h rfl
      simp only [Pattern.reflectHasInteger] at hn
      simp only [Pattern.Valid] at hv
      obtain ⟨hpos, hvl⟩ := hv
      obtain ⟨hpl, _, hnd, hlt⟩ := hpos
      refine ⟨⟨hpl, by assumption, hnd, hlt⟩, Pattern.plainList_of_valid_at (P := P) ps hvl hn ?_⟩
      intro j q hq
      have hlen : (Pattern.toCoreList ps).length = positions.length := by
        rw [Pattern.toCoreList_eq_map, List.length_map, hpl]
      have hj : j < positions.length := by rw [hpl]; exact (List.getElem?_eq_some_iff.mp hq).1
      have hja : j < (Pattern.toCoreList ps).length := by rw [hlen]; exact hj
      have hr := recordFields_getElem_written (n := n) Pat.wild hnd hlen hlt hj
      have hqc : (Pattern.toCoreList ps)[j]? = some q.toCore := by
        rw [Pattern.toCoreList_eq_map, List.getElem?_map, hq]; rfl
      rw [List.getElem?_eq_getElem hja] at hqc
      obtain ⟨a', δ'', _, hq'⟩ := PatTys.get (cp := q.toCore) h3 (by rw [hr]; exact hqc)
      exact ⟨a', δ'', hq'⟩
    | .list before rest after, hv, hn, _, _, h => by
      obtain ⟨e, δb, δa, _, h2, h3⟩ := PatTy.peel_list h rfl
      simp only [Pattern.reflectHasInteger, Bool.or_eq_false_iff] at hn
      simp only [Pattern.Valid] at hv
      exact ⟨Pattern.plainList_of_valid before hv.1 hn.1 h2, Pattern.plainList_of_valid after hv.2.1 hn.2 h3⟩
  theorem Pattern.plainList_of_valid {P : Program} :
      (ps : List Pattern) → Pattern.ValidList ps → Pattern.reflectHasIntegerList ps = false →
        ∀ {as δ : List Ty}, PatTys P (Pattern.toCoreList ps) as δ → Pattern.PlainList ps
    | [], _, _, _, _, _ => trivial
    | p :: ps, hv, hn, _, _, h => by
      simp only [Pattern.reflectHasIntegerList, Bool.or_eq_false_iff] at hn
      cases h with
      | cons h1 h2 => exact ⟨Pattern.plain_of_valid p hv.1 hn.1 h1, Pattern.plainList_of_valid ps hv.2 hn.2 h2⟩
  /-- 位置ごとの型付けを持つ子の列の版（record のパターンの書いた欄）。 -/
  theorem Pattern.plainList_of_valid_at {P : Program} :
      (ps : List Pattern) → Pattern.ValidList ps → Pattern.reflectHasIntegerList ps = false →
        (∀ (j : Nat) (q : Pattern), ps[j]? = some q → ∃ a δ, PatTy P q.toCore a δ) → Pattern.PlainList ps
    | [], _, _, _ => trivial
    | p :: ps, hv, hn, H => by
      simp only [Pattern.reflectHasIntegerList, Bool.or_eq_false_iff] at hn
      obtain ⟨a, δ, hp⟩ := H 0 p rfl
      exact ⟨Pattern.plain_of_valid p hv.1 hn.1 hp,
        Pattern.plainList_of_valid_at ps hv.2 hn.2 (fun j q hq => H (j + 1) q (by simpa using hq))⟩
end

/-- 腕の列の型付けから: 整数のパターンも guard も持たない選択肢のパターン（`Arms.reflectPlainPatterns`）は
`Pattern.Plain` で、照合する型で型付けが通る。 -/
theorem Arms.plain_of_hasArms {D : Declarations} {Bt : Builtins} {opPrim : OpPrim} {Q : NoFailCtx} :
    (arms : Arms) → ∀ {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {pos : Position}
      {a b : Ty} {ε : Eff}, HasArmsQ D Bt opPrim Q Δ C Γ Φ R pos arms a b ε →
      ∀ p ∈ arms.reflectPlainPatterns, Pattern.Plain p ∧ ∃ δ, PatTy D.core p.toCore a δ
  | .nil, _, _, _, _, _, _, _, _, _, _, p, hp => by simp [Arms.reflectPlainPatterns] at hp
  | .cons alts none body rest, _, _, _, _, _, _, _, _, _, h, p, hp => by
    cases h with
    | plain hv halts _ _ _ _ hrest =>
      simp only [Arms.reflectPlainPatterns, List.mem_append, List.mem_filter] at hp
      rcases hp with ⟨hp, hn⟩ | hp
      · obtain ⟨alt, halt, rfl⟩ := List.mem_map.mp hp
        obtain ⟨γ, hγ, _⟩ := halts.2.2.2 alt.toCore (List.mem_map_of_mem halt)
        have hn' : alt.pat.reflectHasInteger = false := by simpa using hn
        exact ⟨Pattern.plain_of_valid alt.pat (hv alt halt) hn' hγ, γ, hγ⟩
      · exact Arms.plain_of_hasArms rest hrest p hp
  | .cons alts (some g) body rest, _, _, _, _, _, _, _, _, _, h, p, hp => by
    cases h with
    | guarded _ _ _ _ _ _ _ _ hrest =>
      simp only [Arms.reflectPlainPatterns] at hp
      exact Arms.plain_of_hasArms rest hrest p hp

section HasArmsCovered

variable {ι : SymbolModel} {η : ObservationEnvModel}

/-- `match` の腕の列の型付けと写しから: 網羅の判定が整数のパターンも guard も持たない選択肢のパターンで通り、照合する
値の項の解釈が数学の意味を満たし、照合する型が有限化の原子の上にあれば、その中に照合の条件が真になる選択肢がある。
`Arms.reflectMatch_covered_of_typing` の型付けの前提（`hty`・`hpl`）を、腕の列の型付け `HasArmsQ` から得る。 -/
theorem Arms.reflectMatch_covered_of_hasArms {q : Check.Input} {view : CoverageView} {Bt : Builtins}
    {opPrim : OpPrim} {Qn : NoFailCtx} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {pos : Position} {a b : Ty} {ε : Eff} {arms : Arms}
    (hqs : q.formation.Sound q.D.core) {B : ReflectBodyEnv} (hD : ReflectPatternDeclsAgree q B) {s : Term}
    {E : ReflectTermEnv} {path : List Pred} {excl : Pred} {g : Check.Guide} {o : ReflectSlotOut}
    (hT : HasArmsQ q.D Bt opPrim Qn Δ C Γ Φ R pos arms a b ε)
    (harms : arms.reflectCases? B E path (some s) a excl g = some o)
    (hex : Check.exhaustive q view a (arms.reflectPlainPatterns.map Pattern.toCore) = true)
    (hsa : a.Support (· ∈ q.formation.atoms)) {ι' : SymbolModel} {η' : ObservationEnvModel}
    (hm : MathMeaning q.D.core.cons ι' η' a (s.interpret ι η)) :
    ∃ p ∈ arms.reflectPlainPatterns, ∃ g bs, p.reflectMatch? B (some s) a = some (g, bs) ∧ g.interpret ι η = true := by
  refine reflectMatch_covered_of_copy hqs.ctors hex (fun _ => rfl) (ReflectFieldsAgree.of_decls hD hqs)
    (by rw [hD.atoms]; exact hsa) hm ?_
    (fun p hp => Arms.reflectCases?_ok arms harms p (Arms.reflectPlainPatterns_sub arms p hp))
  intro p hp
  obtain ⟨hpl, δ, hδ⟩ := Arms.plain_of_hasArms arms hT p (by simpa using hp)
  exact PatternFits.of_patTy (fun _ => rfl) p hpl hδ

end HasArmsCovered

/-- 整数のパターンを持たない腕の列では、検査器の網羅の判定が読む guard の無い選択肢のパターンの列（`Arms.unguardedPatterns`）は、
`Arms.reflectPlainPatterns` の写しである。検査器の `match` の検査が通れば、`Arms.reflectMatch_covered_of_hasArms` の網羅の
前提（`hex`）が得られる。 -/
theorem Arms.unguardedPatterns_of_noInteger : (arms : Arms) → arms.reflectIntegerScrutinee = false →
    arms.unguardedPatterns = arms.reflectPlainPatterns.map Pattern.toCore
  | .nil, _ => rfl
  | .cons alts none _ rest, h => by
    simp only [Arms.reflectIntegerScrutinee, Bool.or_eq_false_iff, List.any_eq_false] at h
    simp only [Arms.unguardedPatterns, Arms.reflectPlainPatterns, List.map_append,
      Arms.unguardedPatterns_of_noInteger rest h.2, Alternative.toCoreList, List.map_map]
    congr 1
    rw [List.filter_eq_self.mpr (by simpa using h.1)]
    simp [Function.comp_def, Alternative.toCore]
  | .cons alts (some _) _ rest, h => by
    simp only [Arms.reflectIntegerScrutinee, Bool.or_eq_false_iff] at h
    exact Arms.unguardedPatterns_of_noInteger rest h.2

end ShapeCov
end Benitoite.Release.Refinement
