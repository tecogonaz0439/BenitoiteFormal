import Benitoite.Release.Refinement.MathReadingClaimsHolds
import Benitoite.Release.Refinement.MathReadingClaimInstReads
import Benitoite.Release.Refinement.MathReadingCertificates
import Benitoite.Release.Refinement.MathReadingCallResult
import Benitoite.Release.Refinement.ContextClaims

/-!
# 型引数を代入した主張の成り立ち

多相の関数の本体は型変数を含む文脈で検査し、意味は閉じた型引数 `ts` を代入した型で読む
（`ObservationEnvModel.MathCtxSubst`）。範囲の型の主張の成り立ちも、主張の型に `ts` を代入して読む
（`ClaimsHoldAtSubst`）。文脈の型の意味を満たす環境では、文脈の主張の列の主張は成り立つ
（`ClaimsHoldAtSubst.of_mathCtxSubst`）。型引数が無ければ、代入の無い主張の成り立ち `ClaimsHoldAt` に戻る
（`ClaimsHoldAtSubst.nil_iff`。`Ty.subst` は正規化を通すので、定義では等しくなく、意味の同値で戻る）。

導出の範囲の主張の型の像の意味の読み替え（`Ty.ClaimInst.meaning_iff_of_reads`）にも、閉じた型引数を代入した版を置く
（`Ty.ClaimInst.subst_meaning_iff_of_reads`）。忘れた型は、型引数を代入した後も同じ意味を持つ
（`MathMeaning.rawBind_mathSkel`）。
-/
namespace Benitoite.Release.Refinement

/-! ## 型引数を代入した主張の成り立ち -/

/-- 記号の意味 `ι` と環境 `η` での、型引数 `ts` を代入した範囲 `A` の型の主張の成り立ち: 主張 `(t, a)` の項 `t` の値は、
型 `a` に `ts` を代入した型の数学の意味を満たす。 -/
def ClaimsHoldAtSubst (cons : ConName → Option ConDecl) (ι : SymbolModel) (ts : List Ty) (η : ObservationEnvModel)
    (A : ResultScope) : Prop :=
  ∀ t a, (t, a) ∈ A.typed → MathMeaning cons ι η (a.subst ts []) (t.interpret ι η)

/-- 空の範囲の主張は成り立つ。 -/
theorem ClaimsHoldAtSubst.empty (cons : ConName → Option ConDecl) (ι : SymbolModel) (ts : List Ty)
    (η : ObservationEnvModel) : ClaimsHoldAtSubst cons ι ts η .empty := by
  intro t a hm
  cases hm

theorem typeEnvAt_zero_nil : typeEnvAt 0 [] [] = renEnv id := by
  change SubstEnv.mk _ _ _ _ = SubstEnv.mk _ _ _ _
  congr 1 <;> funext i <;> simp [typeEnvAt, renEnv]

/-- 型引数の無い代入をした型の意味は、もとの型の意味である。 -/
theorem MathMeaning.subst_nil_iff {cons ι η} (a : Ty) (o : Option Observation) :
    MathMeaning cons ι η (a.subst [] []) o ↔ MathMeaning cons ι η a o := by
  rw [MathMeaning.subst_iff_rawBind, typeEnvAt_zero_nil, Ty.rawBind_id]

/-- 型引数が無ければ、代入した主張の成り立ちは、代入の無い主張の成り立ちである。 -/
theorem ClaimsHoldAtSubst.nil_iff {cons ι η} {A : ResultScope} :
    ClaimsHoldAtSubst cons ι [] η A ↔ ClaimsHoldAt cons ι η A := by
  unfold ClaimsHoldAtSubst ClaimsHoldAt
  simp only [MathMeaning.subst_nil_iff]

/-- 文脈の主張の列の主張は、文脈の型のある位置の変数の主張である。 -/
theorem Ctx.mem_claimsFrom {t : Term} {a : Ty} :
    (k : Nat) → (Γ : Ctx) → (t, a) ∈ Ctx.claimsFrom k Γ → ∃ i, t = .var (k + i) ∧ Γ[i]? = some (some a)
  | _, [], h => by simp [Ctx.claimsFrom] at h
  | k, some b :: Γ, h => by
    simp only [Ctx.claimsFrom, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · exact ⟨0, rfl, rfl⟩
    · obtain ⟨i, rfl, hi⟩ := Ctx.mem_claimsFrom (k + 1) Γ h
      exact ⟨i + 1, by congr 1; omega, hi⟩
  | k, none :: Γ, h => by
    simp only [Ctx.claimsFrom] at h
    obtain ⟨i, rfl, hi⟩ := Ctx.mem_claimsFrom (k + 1) Γ h
    exact ⟨i + 1, by congr 1; omega, hi⟩

/-- 型引数を代入した文脈の型の意味を満たす環境では、文脈の主張の列を持つ範囲の主張は成り立つ。 -/
theorem ClaimsHoldAtSubst.of_mathCtxSubst {cons ι ts η} {Γ : Ctx}
    (h : ObservationEnvModel.MathCtxSubst cons ι ts η Γ) (xs : List FunName) (r : Option (List FunName × Term)) :
    ClaimsHoldAtSubst cons ι ts η ⟨xs, r, Γ.claims⟩ := by
  intro t a hm
  obtain ⟨i, rfl, hi⟩ := Ctx.mem_claimsFrom 0 Γ hm
  have hv : (Term.var (0 + i)).interpret ι η = η i := by simp [Term.interpret]
  rw [hv]
  exact h.2 i a hi

/-! ## 型引数を代入した主張の型の像の意味 -/

mutual
  /-- 値を恒等に保つ代入の環境で、忘れた型と、もとの型を生で代入した二つの型の意味は同値である。 -/
  theorem MathMeaning.rawBind_mathSkel {cons ι η} (hread : ConsFieldsReadable cons) {n : Nat} {θ : SubstEnv}
      (hv : θ.values = (fun i => some (.var i))) :
      (a : Ty) → MathMeaning.EqUpTo cons ι η n (a.rawBind θ) (a.mathSkel.rawBind θ)
    | .tvar _ | .base _ | .bytes | .ctor _ | .pathBases | .scopePattern _ => by
      simp only [Ty.mathSkel]; exact fun _ _ => Iff.rfl
    | .tapp i as => by
      simp only [Ty.mathSkel, Ty.rawBind]
      exact MathMeaning.rawApply_congr hread (MathMeaning.rawBindTys_mathSkel hread hv as) _
    | .refined b p => by
      simp only [Ty.mathSkel, Ty.rawBind]
      exact (MathMeaning.rawBind_mathSkel hread hv b).refined _
    | .list b => by
      simp only [Ty.mathSkel, Ty.rawBind]
      exact (MathMeaning.rawBind_mathSkel hread hv b).list
    | .data d as => by
      simp only [Ty.mathSkel, Ty.rawBind]
      exact MathMeaning.EqUpTo.data_of_congr hread (fun m _ => MathMeaning.subst_congr hread m)
        (MathMeaning.rawBindTys_mathSkel hread hv as)
    | .opaque _ _ | .scoped _ _ _ | .fn _ _ _ _ | .reference _ | .lazy _ | .cont _ _ _ | .map _ _ | .set _
    | .dict _ _ | .dependentFn _ | .external _ _ =>
      MathMeaning.EqUpTo.of_sort (by simp [Ty.mathSkel, Ty.rawBind, Ty.sort?])
        (by simp [Ty.rawBind, Ty.sort?]) (by simp [Ty.rawBind, Ty.sort?])
        (by simp [Ty.rawBind, Ty.refinementPredicates])
        (by simp [Ty.mathSkel, Ty.rawBind, Ty.refinementPredicates])
  theorem MathMeaning.rawBindTys_mathSkel {cons ι η} (hread : ConsFieldsReadable cons) {n : Nat} {θ : SubstEnv}
      (hv : θ.values = (fun i => some (.var i))) :
      (as : List Ty) → MathMeaning.ListEqUpTo cons ι η n (rawBindTys θ as) (rawBindTys θ (Ty.mathSkelTys as))
    | [] => ⟨rfl, fun i A B hA _ => by simp [rawBindTys] at hA⟩
    | a :: as => by
      simp only [Ty.mathSkelTys, rawBindTys]
      exact MathMeaning.ListEqUpTo.cons (MathMeaning.rawBind_mathSkel hread hv a)
        (MathMeaning.rawBindTys_mathSkel hread hv as)
end

/-- 検査の範囲の主張の型 `a` の読む位置の篩の述語が、合成の置換 `ν` で値の定まる変数だけを読めば、閉じた型引数 `ts` を
代入した導出の範囲の主張の型 `b` の意味は、`ts` を代入した `a` を `ν` の像の環境で読む意味である。 -/
theorem Ty.ClaimInst.subst_meaning_iff_of_reads {cons ι η} (hread : ConsFieldsReadable cons) {ts : List Ty}
    (hts : ∀ t ∈ ts, t.WF 0 0 0) {ν : ObservationEnv} {a b : Ty} (h : Ty.ClaimInst ν a b)
    (ha : a.ReadPredsAtT (fun _ q => q.ReadVarsIn (fun i => (upValues ν i).isSome = true)))
    (o : Option Observation) :
    MathMeaning cons ι η (b.subst ts []) o ↔ MathMeaning cons ι (ν.imageModel ι η) (a.subst ts []) o := by
  have hid : (typeEnvAt 0 ts []).values = (fun i => some (.var i)) := rfl
  have hagree : a.mathSkel.ReadPredsAtT (BindPredsAgree cons ι η (predBind (upValues ν))
      (predBind (upValues ν.fillNone)) (typeEnvAt 0 ts []) (typeEnvAt 0 ts [])) := by
    refine Ty.ReadPredsAtT.mono (fun b q hq o' _ => ?_) a.mathSkel (Ty.readPredsAtT_mathSkel a ha)
    have hq' : q.ReadVarsIn (fun i => (upValues ν.fillNone i).isSome = true) :=
      Pred.readVarsIn_all (upValues_isSome (ObservationEnv.fillNone_isSome ν)) q
    rw [Pred.interpret_bind hq, Pred.interpret_bind hq', ObservationEnv.imageModel_upValues_withSelf,
      ObservationEnv.imageModel_upValues_withSelf, ObservationEnv.imageModel_fillNone]
  have hsame := MathMeaning.rawBind_same_iff hread (Pred.mapsConjuncts_predBind _) (Pred.mapsConjuncts_predBind _)
    hid a.mathSkel hagree o
  rw [MathMeaning.subst_iff_rawBind b ts o, MathMeaning.subst_iff_rawBind a ts o,
    MathMeaning.rawBind_mathSkel (n := Observation.optSizeOpt o) hread hid b o (Nat.le_refl _),
    MathMeaning.rawBind_mathSkel (n := Observation.optSizeOpt o) hread hid a o (Nat.le_refl _),
    h.mathSkel_eq, Ty.mathSkel_rawSubstV_eq_mapPreds ν a, hsame, ← Ty.mathSkel_rawSubstV_eq_mapPreds ν.fillNone a,
    ← MathMeaning.subst_iff_rawBind (a.mathSkel.rawSubstV ν.fillNone) ts o,
    MathMeaning.subst_rawSubstV_iff hts (ObservationEnv.fillNone_isSome ν) a.mathSkel o,
    ObservationEnv.imageModel_fillNone, MathMeaning.subst_iff_rawBind a.mathSkel ts o]

/-- 表 `S₀` の上の検査が真なら、`S₀` から sort を保つ合成の置換 `ν` の下で、閉じた型引数を代入した導出の範囲の主張の型の
意味は、型引数を代入した検査の範囲の主張の型を `ν` の像の環境で読む意味である。 -/
theorem Ty.ClaimInst.subst_meaning_iff_of_check {cons ι η} (hread : ConsFieldsReadable cons) {ts : List Ty}
    (hts : ∀ t ∈ ts, t.WF 0 0 0) {ν : ObservationEnv} {S₀ S : List SortSlot} (hν : ν.SortPreserving S₀ S)
    {a b : Ty} (h : Ty.ClaimInst ν a b) (ha : a.readVarsObserved? S₀ = true) (o : Option Observation) :
    MathMeaning cons ι η (b.subst ts []) o ↔ MathMeaning cons ι (ν.imageModel ι η) (a.subst ts []) o :=
  h.subst_meaning_iff_of_reads hread hts (Ty.readPredsAtT_of_check hν a ha) o

end Benitoite.Release.Refinement
