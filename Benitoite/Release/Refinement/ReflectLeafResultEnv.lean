import Benitoite.Release.Refinement.ReflectLeafUnfoldSound
import Benitoite.Release.Refinement.MathReadingCloseSigs
import Benitoite.Release.Refinement.MathReadingClaimsHoldsSubst
import Benitoite.Release.Refinement.MathReadingTypeArgsClose

/-!
# 葉 `appResult`・`appResultRec` の環境の材料

結果の篩の葉は、範囲の主張から適用の引数の意味を作り、表の行の結果の篩の成り立ちを読む。そのための補題を置く。

- 検査の範囲の主張の移し（`ClaimsHoldAtSubst.of_linked`）: 導出の範囲の主張が成り立てば、検査の範囲の主張は、置換の
  像の値の環境で、型引数を代入した型の意味を満たす。主張の項と型の読む変数は、検査の表の観測の位置にあることを求める。
  項の版の読み替え `Term.interpret_bind_of_check` を `Pred.interpret_bind_of_check` に並べて置く。
- 値の変数を持たない型を局所の値の置換で閉じた型は、置換に依らない（`Ty.closeValues_of_wf_zero`）。そこで、値の無い
  置換で閉じた型も、もとの型と同じ意味を持つ（`MathMeaning.closeValues_none_iff`）。呼ばれる側の型引数の証人の列は、
  閉じた型引数を値の無い置換で閉じた列である。
- 証人の列（`ReflectLeaf.witnesses`）: 葉の型引数を外の閉じた型引数で閉じ（`ErasedTy.closeWith`）、値の無い置換で閉じた
  列。具体化した署名の型引数の sort の列は、外の型引数の割当の下で証人の列の sort の列に等しい
  （`ReflectLeaf.resolvedTypeArgs_witnesses`）。証人の列は、篩の署名を閉じても閉じた型の列で、通常の型の列である
  （`ReflectLeaf.witnesses_facts`）。
-/
namespace Benitoite.Release.Refinement

/-! ## 検査の範囲の主張の移し -/
/-- 表 `S₀` の上の検査が真なら、`S₀` から sort を保つ置換で写した項の解釈は、像の値の環境での元の項の解釈である。 -/
theorem Term.interpret_bind_of_check {ι : SymbolModel} {η : ObservationEnvModel} {ν : ObservationEnv}
    {S₀ S : List SortSlot} (hν : ν.SortPreserving S₀ S) {t : Term}
    (h : t.readVarsIn? (SortSlot.observedAt? S₀) = true) :
    (termBind ν t).interpret ι η = t.interpret ι (ν.imageModel ι η) := by
  refine Term.interpret_bind (Term.readVarsIn_mono (fun i hi => ?_) t (Term.readVarsIn_of_check t h))
  obtain ⟨σ, hσ, hne⟩ := SortSlot.observedAt_of_check hi
  obtain ⟨u, hu, _⟩ := hν i σ hσ hne
  simp [hu]

/-- 検査の範囲の主張の移し: 導出の範囲の主張が成り立てば、検査の範囲の主張 `(u, a)` は、置換の像の値の環境で、型引数を
代入した型の意味を満たす（主張の項と型の読む変数が検査の表の観測の位置にあるとき）。 -/
theorem ClaimsHoldAtSubst.of_linked {cons : ConName → Option ConDecl} (hread : ConsFieldsReadable cons)
    {ι : SymbolModel} {ts : List Ty} (hts : ∀ t ∈ ts, t.WF 0 0 0) {η : ObservationEnvModel}
    {A₀ A : ResultScope} {ν : ObservationEnv} (hA : A₀.Linked ν A) {S₀ S : List SortSlot}
    (hν : ν.SortPreserving S₀ S) (hcl : ClaimsHoldAtSubst cons ι ts η A) {u : Term} {a : Ty}
    (hm : (u, a) ∈ A₀.typed) (hu : u.readVarsIn? (SortSlot.observedAt? S₀) = true)
    (ha : a.readVarsObserved? S₀ = true) :
    MathMeaning cons ι (ν.imageModel ι η) (a.subst ts []) (u.interpret ι (ν.imageModel ι η)) := by
  obtain ⟨b, hb, hmb⟩ := hA.2.2 u a hm
  have h := hcl _ _ hmb
  rw [Term.interpret_bind_of_check hν hu] at h
  exact (hb.subst_meaning_iff_of_check hread hts hν ha _).mp h

/-! ## 値の無い置換で閉じた型 -/

/-- 自己だけを読む述語は、自己の束縛の下の置換に依らない。 -/
theorem Pred.bind_upValues_wf_one {p : Pred} (h : p.WF 1) (ν ν' : ObservationEnv) :
    predBind (upValues ν) p = predBind (upValues ν') p :=
  Pred.bind_congr (Pred.varsIn_mono h fun i hi => by
    have : i = 0 := by omega
    subst this; rfl)

mutual
  /-- 値の変数を持たない型を閉じた型は、置換に依らない。 -/
  theorem Ty.closeValues_of_wf_zero {nr nt : Nat} (ν ν' : ObservationEnv) :
      (a : Ty) → a.WF nr nt 0 → a.closeValues ν = a.closeValues ν'
    | .refined a _, h => by
      simp only [Ty.closeValues]
      rw [Ty.closeValues_of_wf_zero ν ν' a h.1, Pred.bind_upValues_wf_one h.2.1 ν ν']
    | .list a, h => by
      simp only [Ty.closeValues, Ty.WF] at h ⊢; rw [Ty.closeValues_of_wf_zero ν ν' a h]
    | .data _ as, h => by
      simp only [Ty.closeValues, Ty.WF] at h ⊢; rw [Ty.closeValuesList_of_wf_zero ν ν' as h]
    | .base _, _ | .opaque .., _ | .fn .., _ | .tvar _, _ | .reference _, _ | .lazy _, _ | .cont .., _ | .map .., _
    | .set _, _ | .bytes, _ | .dict .., _ | .tapp .., _ | .ctor _, _ | .dependentFn _, _ | .external .., _
    | .scoped .., _ | .pathBases, _ | .scopePattern _, _ => by simp only [Ty.closeValues]
  theorem Ty.closeValuesList_of_wf_zero {nr nt : Nat} (ν ν' : ObservationEnv) :
      (as : List Ty) → Ty.WFList nr nt 0 as → Ty.closeValuesList ν as = Ty.closeValuesList ν' as
    | [], _ => rfl
    | a :: as, h => by
      simp only [Ty.closeValuesList]
      rw [Ty.closeValues_of_wf_zero ν ν' a h.1, Ty.closeValuesList_of_wf_zero ν ν' as h.2]
end

/-- 値の変数を持たない型は、局所の値を持たない置換で閉じても同じ意味を持つ。 -/
theorem MathMeaning.closeValues_none_iff {cons : ConName → Option ConDecl} {ι : SymbolModel}
    {η : ObservationEnvModel} (hread : ConsFieldsReadable cons) (hpar : ∀ τs os, ι.apply (.param 0) τs os = none)
    {nr nt : Nat} {a : Ty} (ha : a.WF nr nt 0) (o : Option Observation) :
    MathMeaning cons ι η (a.closeValues (fun _ => none)) o ↔ MathMeaning cons ι η a o := by
  rw [Ty.closeValues_of_wf_zero (fun _ => none) η.closeEnv a ha]
  exact (MathMeaning.closeValues_iff hread hpar a o).symm

/-! ## 呼ばれる側の型引数の証人の列 -/

/-- 呼ばれる側の型引数の証人の列: 葉の型引数を外の閉じた型引数で閉じ、局所の値の無い置換で閉じた列。 -/
noncomputable def ReflectLeaf.witnesses (outer : List Ty) (ts : List ErasedTy) : List Ty :=
  ts.map fun e => (e.closeWith outer).closeValues (fun _ => none)

/-- 行の署名の型引数が型パラメータの番号の列なら、葉の型引数で具体化した署名の型引数の sort の列は、外の型引数の割当の
下で、証人の列の sort の列に等しい。 -/
theorem ReflectLeaf.resolvedTypeArgs_witnesses {d : LogicDef} {ts : List ErasedTy} (hl : ts.length = d.tparams)
    (hst : d.sig.typeArgs = (List.range d.tparams).map SortSlot.tvar) (ι : SymbolModel) (outer : List Ty) :
    (d.sig.substTypeAt 0 ts).resolvedTypeArgs (ι.withTypeArgs (Ty.typeArgSorts outer)) =
      Ty.typeArgSorts (ReflectLeaf.witnesses outer ts) := by
  apply List.ext_getElem?
  intro j
  simp only [SymbolSig.resolvedTypeArgs, SymbolSig.substTypeAt, hst, ReflectLeaf.witnesses, Ty.typeArgSorts,
    List.map_map, List.getElem?_map]
  by_cases hj : j < d.tparams
  · have hj' : j < ts.length := hl ▸ hj
    simp only [List.getElem?_range, hj, Option.map_some, Function.comp, List.getElem?_eq_getElem hj',
      SortSlot.substTypeAt, SortSlot.mapTVar, ErasedTy.typeEnvAt_zero_of_lt hj', Ty.sort?_closeValues,
      ErasedTy.sort?_closeWith ι]
    rfl
  · have hj' : ¬ j < ts.length := hl ▸ hj
    simp [hj, List.getElem?_eq_none (Nat.le_of_not_lt hj')]

/-- 証人の列は長さが葉の型引数の数で、篩の署名を閉じても閉じた型の列で、通常の型の列である。 -/
theorem ReflectLeaf.witnesses_facts {outer : List Ty} (houter : ∀ t ∈ outer, t.WF 0 0 0) (ts : List ErasedTy)
    (ι : SymbolModel) :
    (ReflectLeaf.witnesses outer ts).length = ts.length ∧
      (∀ t ∈ (ReflectLeaf.witnesses outer ts).map (Ty.closeSigs ι), t.WF 0 0 0) ∧
      ∀ t ∈ ReflectLeaf.witnesses outer ts, t.Ordinary := by
  refine ⟨by simp [ReflectLeaf.witnesses], ?_, ?_⟩
  · intro t ht
    simp only [ReflectLeaf.witnesses, List.map_map, List.mem_map, Function.comp] at ht
    obtain ⟨e, -, rfl⟩ := ht
    exact Ty.closeSigs_closeValues_wf ι
      (Ty.closeValues_wf (fun _ _ h => by cases h) _ (ErasedTy.closeWith_wf houter e))
  · intro t ht
    simp only [ReflectLeaf.witnesses, List.mem_map] at ht
    obtain ⟨e, -, rfl⟩ := ht
    exact Ty.closeValues_ordinary _ _

end Benitoite.Release.Refinement
