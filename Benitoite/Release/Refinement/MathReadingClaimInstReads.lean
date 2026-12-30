import Benitoite.Release.Refinement.MathReadingClaimInst
import Benitoite.Release.Refinement.MathReadingReadVarsCheck

/-!
# 読む変数で値の定まる置換での主張の型の意味

`Ty.ClaimInst.meaning_iff_of_total` は、合成の値の置換 `ν` が全ての変数で値を持つことを求める。ここでは、主張の型の読む
位置（篩・リストの要素・data の型引数・型変数の適用の引数）の篩の述語が読む変数で `ν` が値を持てば足りることを示す
（`Ty.ClaimInst.meaning_iff_of_reads`）。

証明は、`ν` の値の無い変数を、どの記号の意味と環境でも値を持たない項 `Term.emptyListAt` で埋めた全域の置換
`ν.fillNone` に移す。二つの置換の像の環境は同じで、読む位置の篩の述語の写しはどちらでも同じに読まれる
（`MathMeaning.rawBind_same_iff`）ので、全域の場合に帰着する。

前提を与える計算できる検査 `Ty.readVarsObserved? S₀`（読む位置の篩の述語の読む外の変数が、表 `S₀` の観測を持つ位置に
ある）を置き、検査が真なら `S₀` から sort を保つ置換の下で前提が成り立つことを示す（`Ty.readPredsAtT_of_check`）。
-/
namespace Benitoite.Release.Refinement

/-! ## 値を持たない項で埋めた全域の置換 -/

/-- どの記号の意味と環境でも値を持たない項（引数の無いリストの要素の取り出し）。 -/
def Term.emptyListAt : Term := .app (.builtin .listAt) ⟨[], .unobserved, none, []⟩ []

@[simp] theorem Term.interpret_emptyListAt (ι : SymbolModel) (η : ObservationEnvModel) :
    Term.emptyListAt.interpret ι η = none := by
  simp [Term.emptyListAt, Term.interpret, symArgs, SymbolModel.applyRef, LogicBuiltin.evalListAt, SortSlot.resolve,
    Observation.alignTo]

/-- 値の無い変数を `Term.emptyListAt` で埋めた置換。 -/
def ObservationEnv.fillNone (ν : ObservationEnv) : ObservationEnv :=
  fun i => some ((ν i).getD Term.emptyListAt)

theorem ObservationEnv.fillNone_isSome (ν : ObservationEnv) : ∀ i, (ν.fillNone i).isSome = true :=
  fun _ => rfl

theorem ObservationEnv.imageModel_fillNone (ι : SymbolModel) (η : ObservationEnvModel) (ν : ObservationEnv) :
    ν.fillNone.imageModel ι η = ν.imageModel ι η := by
  funext i
  simp only [ObservationEnv.imageModel, ObservationEnv.fillNone]
  cases ν i <;> simp

theorem Pred.mapsConjuncts_predBind (ν : ObservationEnv) : Pred.MapsConjuncts (predBind ν) :=
  fun p => Pred.conjuncts_predBind ν p

/-! ## 忘れた型の上の値の代入と読む位置 -/

mutual
  /-- 忘れた型の上では、値の生の代入は篩の述語の写しである（値を束縛する型の子は忘れた型に残らない）。 -/
  theorem Ty.mathSkel_rawSubstV_eq_mapPreds (ν : ObservationEnv) :
      (a : Ty) → a.mathSkel.rawSubstV ν = a.mathSkel.mapPreds (predBind (upValues ν))
    | .refined b p => by
      simp only [Ty.mathSkel, Ty.rawSubstV, Ty.mapPreds, Ty.mathSkel_rawSubstV_eq_mapPreds ν b]
    | .list b => by simp only [Ty.mathSkel, Ty.rawSubstV, Ty.mapPreds, Ty.mathSkel_rawSubstV_eq_mapPreds ν b]
    | .data d as => by
      simp only [Ty.mathSkel, Ty.rawSubstV, Ty.mapPreds, Ty.mathSkelTys_rawSubstV_eq_mapPreds ν as]
    | .tapp i as => by
      simp only [Ty.mathSkel, Ty.rawSubstV, Ty.mapPreds, Ty.mathSkelTys_rawSubstV_eq_mapPreds ν as]
    | .base _ | .bytes | .ctor _ | .pathBases | .scopePattern _ | .opaque _ _ | .scoped _ _ _ | .tvar _ => by
      simp only [Ty.mathSkel, Ty.rawSubstV, Ty.mapPreds]
    | .fn _ _ _ _ | .cont _ _ _ | .dependentFn _ | .reference _ | .lazy _ | .map _ _ | .set _ | .dict _ _
    | .external _ _ => by
      simp [Ty.mathSkel, Ty.rawSubstV, Ty.mapPreds, Tel.rawSubstV, Tel.mapPreds, Eff.rawSubstV, Eff.mapPreds,
        Ty.effSkel, Ty.mapPredsTys, substVTys]
  theorem Ty.mathSkelTys_rawSubstV_eq_mapPreds (ν : ObservationEnv) :
      (as : List Ty) → substVTys ν (Ty.mathSkelTys as) = Ty.mapPredsTys (predBind (upValues ν)) (Ty.mathSkelTys as)
    | [] => rfl
    | a :: as => by
      simp only [Ty.mathSkelTys, substVTys, Ty.mapPredsTys, Ty.mathSkel_rawSubstV_eq_mapPreds ν a,
        Ty.mathSkelTys_rawSubstV_eq_mapPreds ν as]
end

mutual
  /-- 型を読まない条件の読む位置は、忘れた型でも同じである。 -/
  theorem Ty.readPredsAtT_mathSkel {Q : Pred → Prop} :
      (a : Ty) → a.ReadPredsAtT (fun _ q => Q q) → a.mathSkel.ReadPredsAtT (fun _ q => Q q)
    | .refined b _, h => ⟨Ty.readPredsAtT_mathSkel b h.1, h.2⟩
    | .list b, h => Ty.readPredsAtT_mathSkel b h
    | .data _ as, h => Ty.readPredsAtListT_mathSkel as h
    | .tapp _ as, h => Ty.readPredsAtListT_mathSkel as h
    | .base _, _ | .bytes, _ | .ctor _, _ | .pathBases, _ | .scopePattern _, _ | .opaque _ _, _ | .scoped _ _ _, _
    | .tvar _, _ | .fn _ _ _ _, _ | .cont _ _ _, _ | .dependentFn _, _ | .reference _, _ | .lazy _, _
    | .map _ _, _ | .set _, _ | .dict _ _, _ | .external _ _, _ => by simp [Ty.mathSkel, Ty.ReadPredsAtT]
  theorem Ty.readPredsAtListT_mathSkel {Q : Pred → Prop} :
      (as : List Ty) → Ty.ReadPredsAtListT (fun _ q => Q q) as →
        Ty.ReadPredsAtListT (fun _ q => Q q) (Ty.mathSkelTys as)
    | [], _ => trivial
    | a :: as, h => ⟨Ty.readPredsAtT_mathSkel a h.1, Ty.readPredsAtListT_mathSkel as h.2⟩
end

/-! ## 意味の読み替え -/

/-- 読む位置の篩の述語が値の定まる変数だけを読めば、忘れた型への値の生の代入の意味は、置換の像の環境での意味である。 -/
theorem MathMeaning.rawSubstV_iff_of_reads {cons ι η} (hread : ConsFieldsReadable cons) {ν : ObservationEnv}
    {a : Ty} (ha : a.ReadPredsAtT (fun _ q => q.ReadVarsIn (fun i => (upValues ν i).isSome = true)))
    (o : Option Observation) :
    MathMeaning cons ι η (a.mathSkel.rawSubstV ν) o ↔ MathMeaning cons ι (ν.imageModel ι η) a o := by
  have hid : (renEnv id).values = (fun i => some (.var i)) := rfl
  have e₁ : a.mathSkel.rawSubstV ν = (a.mathSkel.mapPreds (predBind (upValues ν))).rawBind (renEnv id) := by
    rw [Ty.rawBind_id, Ty.mathSkel_rawSubstV_eq_mapPreds]
  have e₂ : a.mathSkel.rawSubstV ν.fillNone =
      (a.mathSkel.mapPreds (predBind (upValues ν.fillNone))).rawBind (renEnv id) := by
    rw [Ty.rawBind_id, Ty.mathSkel_rawSubstV_eq_mapPreds]
  have hagree : a.mathSkel.ReadPredsAtT
      (BindPredsAgree cons ι η (predBind (upValues ν)) (predBind (upValues ν.fillNone)) (renEnv id) (renEnv id)) := by
    refine Ty.ReadPredsAtT.mono (fun b q hq o' _ => ?_) a.mathSkel (Ty.readPredsAtT_mathSkel a ha)
    have hq' : q.ReadVarsIn (fun i => (upValues ν.fillNone i).isSome = true) :=
      Pred.readVarsIn_all (upValues_isSome (ObservationEnv.fillNone_isSome ν)) q
    rw [Pred.interpret_bind hq, Pred.interpret_bind hq', ObservationEnv.imageModel_upValues_withSelf,
      ObservationEnv.imageModel_upValues_withSelf, ObservationEnv.imageModel_fillNone]
  have hsame := MathMeaning.rawBind_same_iff hread (Pred.mapsConjuncts_predBind _) (Pred.mapsConjuncts_predBind _)
    hid a.mathSkel hagree o
  rw [e₁, hsame, ← e₂, MathMeaning.rawSubstV_iff (ObservationEnv.fillNone_isSome ν),
    ObservationEnv.imageModel_fillNone,
    ← MathMeaning.mathSkel_eq (n := Observation.optSizeOpt o) hread a o (Nat.le_refl _)]

/-- 検査の範囲の主張の型 `a` の読む位置の篩の述語が、合成の置換 `ν` で値の定まる変数だけを読めば、導出の範囲の主張の型
`b` の意味は、`a` を `ν` の像の環境で読む意味である。 -/
theorem Ty.ClaimInst.meaning_iff_of_reads {cons ι η} (hread : ConsFieldsReadable cons) {ν : ObservationEnv}
    {a b : Ty} (h : Ty.ClaimInst ν a b)
    (ha : a.ReadPredsAtT (fun _ q => q.ReadVarsIn (fun i => (upValues ν i).isSome = true)))
    (o : Option Observation) :
    MathMeaning cons ι η b o ↔ MathMeaning cons ι (ν.imageModel ι η) a o := by
  rw [MathMeaning.mathSkel_eq (n := Observation.optSizeOpt o) hread b o (Nat.le_refl _), h.mathSkel_eq]
  exact MathMeaning.rawSubstV_iff_of_reads hread ha o

/-! ## 計算できる検査 -/

/-- 篩の述語の検査: 読む変数 `0` は自己の変数、`i + 1` は表 `S₀` の観測を持つ位置 `i` にある。 -/
def Pred.readVarsObservedUnder? (S₀ : List SortSlot) (q : Pred) : Bool :=
  q.readVarsIn? (fun i => match i with
    | 0 => true
    | i + 1 => SortSlot.observedAt? S₀ i)

mutual
  /-- 型の読む位置の篩の述語の連言が全て `Pred.readVarsObservedUnder? S₀` を満たす。 -/
  def Ty.readVarsObserved? (S₀ : List SortSlot) : Ty → Bool
    | .refined a p => Ty.readVarsObserved? S₀ a && p.conjuncts.all (Pred.readVarsObservedUnder? S₀)
    | .list a => Ty.readVarsObserved? S₀ a
    | .data _ as => Ty.readVarsObservedTys? S₀ as
    | .tapp _ as => Ty.readVarsObservedTys? S₀ as
    | _ => true
  def Ty.readVarsObservedTys? (S₀ : List SortSlot) : List Ty → Bool
    | [] => true
    | a :: as => Ty.readVarsObserved? S₀ a && Ty.readVarsObservedTys? S₀ as
end

theorem Pred.readVarsIn_upValues_of_check {ν : ObservationEnv} {S₀ S : List SortSlot} (hν : ν.SortPreserving S₀ S)
    {q : Pred} (h : q.readVarsObservedUnder? S₀ = true) : q.ReadVarsIn (fun i => (upValues ν i).isSome = true) :=
  Pred.readVarsIn_mono (fun i hi => by
    cases i with
    | zero => rfl
    | succ i =>
      have hi' : SortSlot.observedAt? S₀ i = true := hi
      obtain ⟨σ, hσ, hne⟩ := SortSlot.observedAt_of_check hi'
      obtain ⟨u, hu, _⟩ := hν i σ hσ hne
      simp [upValues, hu]) q (Pred.readVarsIn_of_check q h)

mutual
  /-- 橋渡し: 表 `S₀` の上の検査が真なら、`S₀` から sort を保つ置換の下で、読む位置の篩の述語の読む変数は値を持つ。 -/
  theorem Ty.readPredsAtT_of_check {ν : ObservationEnv} {S₀ S : List SortSlot} (hν : ν.SortPreserving S₀ S) :
      (a : Ty) → a.readVarsObserved? S₀ = true →
        a.ReadPredsAtT (fun _ q => q.ReadVarsIn (fun i => (upValues ν i).isSome = true))
    | .refined a p, h => by
      simp only [Ty.readVarsObserved?, Bool.and_eq_true, List.all_eq_true] at h
      exact ⟨Ty.readPredsAtT_of_check hν a h.1, fun q hq => Pred.readVarsIn_upValues_of_check hν (h.2 q hq)⟩
    | .list a, h => Ty.readPredsAtT_of_check hν a (by simpa only [Ty.readVarsObserved?] using h)
    | .data _ as, h => Ty.readPredsAtListT_of_check hν as (by simpa only [Ty.readVarsObserved?] using h)
    | .tapp _ as, h => Ty.readPredsAtListT_of_check hν as (by simpa only [Ty.readVarsObserved?] using h)
    | .base _, _ | .bytes, _ | .ctor _, _ | .pathBases, _ | .scopePattern _, _ | .opaque _ _, _ | .scoped _ _ _, _
    | .tvar _, _ | .fn _ _ _ _, _ | .cont _ _ _, _ | .dependentFn _, _ | .reference _, _ | .lazy _, _
    | .map _ _, _ | .set _, _ | .dict _ _, _ | .external _ _, _ => trivial
  theorem Ty.readPredsAtListT_of_check {ν : ObservationEnv} {S₀ S : List SortSlot} (hν : ν.SortPreserving S₀ S) :
      (as : List Ty) → Ty.readVarsObservedTys? S₀ as = true →
        Ty.ReadPredsAtListT (fun _ q => q.ReadVarsIn (fun i => (upValues ν i).isSome = true)) as
    | [], _ => trivial
    | a :: as, h => by
      simp only [Ty.readVarsObservedTys?, Bool.and_eq_true] at h
      exact ⟨Ty.readPredsAtT_of_check hν a h.1, Ty.readPredsAtListT_of_check hν as h.2⟩
end

/-- 表 `S₀` の上の検査が真なら、`S₀` から sort を保つ合成の置換 `ν` の下で、導出の範囲の主張の型の意味は、検査の範囲の
主張の型を `ν` の像の環境で読む意味である。 -/
theorem Ty.ClaimInst.meaning_iff_of_check {cons ι η} (hread : ConsFieldsReadable cons) {ν : ObservationEnv}
    {S₀ S : List SortSlot} (hν : ν.SortPreserving S₀ S) {a b : Ty} (h : Ty.ClaimInst ν a b)
    (ha : a.readVarsObserved? S₀ = true) (o : Option Observation) :
    MathMeaning cons ι η b o ↔ MathMeaning cons ι (ν.imageModel ι η) a o :=
  h.meaning_iff_of_reads hread (Ty.readPredsAtT_of_check hν a ha) o

end Benitoite.Release.Refinement
