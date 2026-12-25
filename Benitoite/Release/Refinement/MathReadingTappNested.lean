import Benitoite.Release.Refinement.MathReadingTappMeaning
import Benitoite.Release.Refinement.MathReadingTVarsBelow

/-!
# 入れ子の呼出しの結果の形を、読む位置の型変数の適用を許す条件で述べる

`ScopeHoldsAt.nested_substWithSigs_gen` などの入れ子の呼出しの結果の形は、読む位置の条件を `Ty.ReadPredsAt` で述べる。
その条件は読む位置の型変数の適用（`Ty.tapp`）を偽とするので、行の型に `F[Integer{v | 0 <= v}]` のような適用があると
当たらない。ここでは同じ形を `Ty.ReadPredsAtT`（`tapp` の枝を引数の列の条件にした形）で述べ直す。意味の同値は
`MathMeaning.substWithSigs_iff_T` を使う。前の言明は変えない。

- `Ty.readPredsAtT_substSigs`: 当てる前の型の篩が署名の型変数を持たなければ、読む位置の全ての連言（`tapp` の引数の中を
  含む）に当てた連言も持たない（`Ty.readPredsAt_substSigs` の `ReadPredsAtT` の版）。
- `ScopeHoldsAt.nested_substWithSigs_gen_T`・`_outer_gen_T`・`_gen_of_preds_T`・`_outer_gen_of_wellFormed_T`・
  `_outer_gen_of_tableOk_T`: 入れ子の呼出しの結果の形を、実入口の表の検査まで `ReadPredsAtT` で述べた形。行の型の読む
  位置の型変数の適用の kind の条件（値の kind だけの型引数）は要らない。

どれも型付けの規則・論理の導出・主な定理にはつないでいない。
-/
namespace Benitoite.Release.Refinement

mutual
  /-- 署名を当てた型の篩が署名の型変数を持たなければ、読む位置の全ての連言に当てた連言も持たない（読む位置の型変数の
  適用の引数を含む）。 -/
  theorem Ty.readPredsAtT_substSigs {c : Nat} {es : List ErasedTy} {Q : Ty → Pred → Prop} :
      (a : Ty) → (a.substSigs c es).PredsNoTVar → a.ReadPredsAtT Q →
        a.ReadPredsAtT (fun b q => (q.substTypeAt c es).AllSigs SymbolSig.NoTVar ∧ Q b q)
    | .refined a p, hp, h => by
        rw [Ty.substSigs_refined] at hp
        refine ⟨Ty.readPredsAtT_substSigs a hp.1 h.1, fun q hq => ⟨?_, h.2 q hq⟩⟩
        refine Pred.allSigs_conjuncts _ hp.2 _ ?_
        rw [Pred.mapsConjuncts_substTypeAt c es p]
        exact List.mem_map_of_mem hq
    | .list a, hp, h => Ty.readPredsAtT_substSigs (c := c) (es := es) a hp h
    | .data _ as, hp, h => Ty.readPredsAtListT_substSigs (c := c) (es := es) as hp h
    | .tapp _ as, hp, h => Ty.readPredsAtListT_substSigs (c := c) (es := es) as hp h
    | .base _, _, _ | .opaque _ _, _, _ | .fn _ _ _ _, _, _ | .tvar _, _, _ | .reference _, _, _ | .lazy _, _, _
    | .cont _ _ _, _, _ | .map _ _, _, _ | .set _, _, _ | .bytes, _, _ | .dict _ _, _, _ | .ctor _, _, _
    | .dependentFn _, _, _ | .external _ _, _, _ | .scoped _ _ _, _, _ | .pathBases, _, _ | .scopePattern _, _, _ =>
        trivial
  theorem Ty.readPredsAtListT_substSigs {c : Nat} {es : List ErasedTy} {Q : Ty → Pred → Prop} :
      (as : List Ty) → Ty.PredsNoTVarList (Ty.mapPredsTys (Pred.substTypeAt c es) as) → Ty.ReadPredsAtListT Q as →
        Ty.ReadPredsAtListT (fun b q => (q.substTypeAt c es).AllSigs SymbolSig.NoTVar ∧ Q b q) as
    | [], _, _ => trivial
    | a :: as, hp, h => ⟨Ty.readPredsAtT_substSigs a hp.1 h.1, Ty.readPredsAtListT_substSigs as hp.2 h.2⟩
end

/-- `MathMeaning.substWithSigs_iff_of_preds` の `ReadPredsAtT` の版。 -/
theorem MathMeaning.substWithSigs_iff_of_preds_T {cons} (hcons : ConsFieldsNoTVar cons)
    (hread : ConsFieldsReadable cons) {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {a : Ty}
    {o : Option Observation}
    (hpa : (a.substSigs 0 (ts.map Ty.erase)).PredsNoTVar) (hts : ∀ t ∈ ts, t.AllPredsNoTVar)
    (ha : a.ReadPredsAtT (SubstWithSigsArgsAligned cons ι η ts)) :
    MathMeaning cons (ι.withTypeArgs (Ty.typeArgSorts ts)) η (a.subst ts []) o ↔
      MathMeaning cons ι η (a.substWithSigs ts) o :=
  MathMeaning.substWithSigs_iff_T hcons hread
    (Ty.allPredsNoTVar_subst (Ty.allPredsNoTVar_of_predsNoTVar hpa) hts)
    (Ty.ReadPredsAtT.mono (fun _ _ h => h) a (Ty.readPredsAtT_substSigs a hpa ha))

/-! ## 入れ子の呼出しの結果 -/

/-- `ScopeHoldsAt.nested_substWithSigs_gen` の `ReadPredsAtT` の版。 -/
theorem ScopeHoldsAt.nested_substWithSigs_gen_T {cons L ι η A g d ts os} (hcons : ConsFieldsNoTVar cons)
    (hread : ConsFieldsReadable cons)
    (hA : ScopeHoldsAt cons L ι η A) (hg : g ∈ A.allowed)
    (hd : L.lookup g = some d) (hl : ts.length = d.tparams) (hw : ∀ t ∈ ts, t.WF 0 0 0)
    (ho : ∀ t ∈ ts, t.Ordinary)
    (hGr : (d.ret.substWithSigs ts).AllPredsNoTVar)
    (hret : d.ret.ReadPredsAtT (SubstWithSigsAligned cons ι (ObservationEnvModel.ofArgs os) ts))
    (ha : MathArgs cons (ι.withTypeArgs (Ty.typeArgSorts ts)) (d.params.map (·.subst ts [])) os)
    (hr : ∀ p ∈ d.argumentRefinements,
      p.interpret (ι.withTypeArgs (Ty.typeArgSorts ts)) (ObservationEnvModel.ofArgs os) = true) :
    MathMeaning cons ι (ObservationEnvModel.ofArgs os) (d.ret.substWithSigs ts)
      (ι.apply (.defined g) (Ty.typeArgSorts ts) os) :=
  (MathMeaning.substWithSigs_iff_T hcons hread hGr hret).mp (ScopeHoldsAt.nested hA hg hd hl hw ho ha hr)

/-- `ScopeHoldsAt.nested_substWithSigs_outer_gen` の `ReadPredsAtT` の版。 -/
theorem ScopeHoldsAt.nested_substWithSigs_outer_gen_T {cons L ι η A g d ts os} (hcons : ConsFieldsNoTVar cons)
    (hread : ConsFieldsReadable cons)
    (hA : ScopeHoldsAt cons L ι η A) (hg : g ∈ A.allowed)
    (hd : L.lookup g = some d) (hl : ts.length = d.tparams) (hw : ∀ t ∈ ts, t.WF 0 0 0)
    (ho : ∀ t ∈ ts, t.Ordinary)
    (hGr : (d.ret.substWithSigs ts).AllPredsNoTVar)
    (hret : d.ret.ReadPredsAtT (SubstWithSigsAligned cons ι (ObservationEnvModel.ofArgs os) ts))
    (hps : ∀ (i : Nat) (p : Ty), d.params[i]? = some p → (p.substWithSigs ts).AllPredsNoTVar ∧
      p.ReadPredsAtT (SubstWithSigsAligned cons ι (ObservationEnvModel.ofArgs (os.take i)) ts))
    (ha : MathArgs cons ι (d.params.map (Ty.substWithSigs ts)) os)
    (hrc : ∀ p ∈ d.argumentRefinements, (p.substTypeAt 0 (ts.map Ty.erase)).AllSigs SymbolSig.NoTVar)
    (hra : ∀ p ∈ d.argumentRefinements, p.TVarArgsAligned 0 (ts.map Ty.erase) (ι.withTypeArgs (Ty.typeArgSorts ts))
      (ObservationEnvModel.ofArgs os))
    (hr : ∀ p ∈ d.argumentRefinements,
      (p.substTypeAt 0 (ts.map Ty.erase)).interpret ι (ObservationEnvModel.ofArgs os) = true) :
    MathMeaning cons ι (ObservationEnvModel.ofArgs os) (d.ret.substWithSigs ts)
      (ι.apply (.defined g) (Ty.typeArgSorts ts) os) := by
  refine ScopeHoldsAt.nested_substWithSigs_gen_T hcons hread hA hg hd hl hw ho hGr hret ?_
    (fun p hp => Pred.inner_of_substTypeAt (hrc p hp) (hra p hp) (hr p hp))
  refine ⟨by simpa using ha.1, fun i a o hai hoi => ?_⟩
  rw [List.getElem?_map] at hai
  cases hpi : d.params[i]? with
  | none => rw [hpi] at hai; cases hai
  | some p =>
    rw [hpi] at hai
    simp only [Option.map_some, Option.some.injEq] at hai
    subst hai
    obtain ⟨h1, h2⟩ := hps i p hpi
    have hm := ha.2 i (p.substWithSigs ts) o (by rw [List.getElem?_map, hpi]; rfl) hoi
    exact (MathMeaning.substWithSigs_iff_T hcons hread h1 h2).mpr hm

/-- `ScopeHoldsAt.nested_substWithSigs_gen_of_preds` の `ReadPredsAtT` の版。構成子の表の条件を宣言の検査から得て、
結果の型の族の条件と位置の条件の前半を当てる前の結果の型の篩の条件から得る。 -/
theorem ScopeHoldsAt.nested_substWithSigs_gen_of_preds_T {q : Surface.CheckFormation.Input} {P : Program}
    {dataNames : List DataName} {ctorNames : List ConName} {L ι η A g d ts os}
    (hc : Surface.CheckVariance.CtorsComplete P ctorNames)
    (hv : Surface.CheckVariance.check q P dataNames ctorNames = true)
    (hA : ScopeHoldsAt P.cons L ι η A) (hg : g ∈ A.allowed)
    (hd : L.lookup g = some d) (hl : ts.length = d.tparams) (hw : ∀ t ∈ ts, t.WF 0 0 0)
    (ho : ∀ t ∈ ts, t.Ordinary) (hts : ∀ t ∈ ts, t.AllPredsNoTVar)
    (hpr : (d.ret.substSigs 0 (ts.map Ty.erase)).PredsNoTVar)
    (hret : d.ret.ReadPredsAtT (SubstWithSigsArgsAligned P.cons ι (ObservationEnvModel.ofArgs os) ts))
    (ha : MathArgs P.cons (ι.withTypeArgs (Ty.typeArgSorts ts)) (d.params.map (·.subst ts [])) os)
    (hr : ∀ p ∈ d.argumentRefinements,
      p.interpret (ι.withTypeArgs (Ty.typeArgSorts ts)) (ObservationEnvModel.ofArgs os) = true) :
    MathMeaning P.cons ι (ObservationEnvModel.ofArgs os) (d.ret.substWithSigs ts)
      (ι.apply (.defined g) (Ty.typeArgSorts ts) os) :=
  (MathMeaning.substWithSigs_iff_of_preds_T (ConsFieldsNoTVar.of_check hc hv) (ConsFieldsReadable.of_check hc hv)
    hpr hts hret).mp (ScopeHoldsAt.nested hA hg hd hl hw ho ha hr)

/-- `ScopeHoldsAt.nested_substWithSigs_outer_gen_of_wellFormed` の `ReadPredsAtT` の版。引数の篩の番号の条件を
定義の表の構文の整形式から得る。 -/
theorem ScopeHoldsAt.nested_substWithSigs_outer_gen_of_wellFormed_T {cons L ι η A g d ts os}
    (hL : Surface.LogicDefs.reflectWellFormedOk L = true) (hcons : ConsFieldsNoTVar cons)
    (hread : ConsFieldsReadable cons)
    (hA : ScopeHoldsAt cons L ι η A) (hg : g ∈ A.allowed)
    (hd : L.lookup g = some d) (hl : ts.length = d.tparams) (hw : ∀ t ∈ ts, t.WF 0 0 0)
    (ho : ∀ t ∈ ts, t.Ordinary)
    (hGr : (d.ret.substWithSigs ts).AllPredsNoTVar)
    (hret : d.ret.ReadPredsAtT (SubstWithSigsAligned cons ι (ObservationEnvModel.ofArgs os) ts))
    (hps : ∀ (i : Nat) (p : Ty), d.params[i]? = some p → (p.substWithSigs ts).AllPredsNoTVar ∧
      p.ReadPredsAtT (SubstWithSigsAligned cons ι (ObservationEnvModel.ofArgs (os.take i)) ts))
    (ha : MathArgs cons ι (d.params.map (Ty.substWithSigs ts)) os)
    (hra : ∀ p ∈ d.argumentRefinements, p.TVarArgsAligned 0 (ts.map Ty.erase) (ι.withTypeArgs (Ty.typeArgSorts ts))
      (ObservationEnvModel.ofArgs os))
    (hr : ∀ p ∈ d.argumentRefinements,
      (p.substTypeAt 0 (ts.map Ty.erase)).interpret ι (ObservationEnvModel.ofArgs os) = true) :
    MathMeaning cons ι (ObservationEnvModel.ofArgs os) (d.ret.substWithSigs ts)
      (ι.apply (.defined g) (Ty.typeArgSorts ts) os) :=
  ScopeHoldsAt.nested_substWithSigs_outer_gen_T hcons hread hA hg hd hl hw ho hGr hret hps ha
    (fun p hp => Pred.allSigs_noTVar_substTypeAt hw
      (by rw [hl]; exact Surface.LogicDefs.argumentRefinements_tvarsBelow_of_lookup hL hd p hp)) hra hr

/-- `ScopeHoldsAt.nested_substWithSigs_outer_gen_of_tableOk` の `ReadPredsAtT` の版（実入口の表の検査から呼ぶ形）。 -/
theorem ScopeHoldsAt.nested_substWithSigs_outer_gen_of_tableOk_T {q : Surface.Check.Input} {p : Surface.Program}
    {cons ι η A g d ts os}
    (hT : p.reflectTableOk q = true) (hcons : ConsFieldsNoTVar cons)
    (hread : ConsFieldsReadable cons)
    (hA : ScopeHoldsAt cons (p.reflectDefs q) ι η A) (hg : g ∈ A.allowed)
    (hd : (p.reflectDefs q).lookup g = some d) (hl : ts.length = d.tparams) (hw : ∀ t ∈ ts, t.WF 0 0 0)
    (ho : ∀ t ∈ ts, t.Ordinary)
    (hGr : (d.ret.substWithSigs ts).AllPredsNoTVar)
    (hret : d.ret.ReadPredsAtT (SubstWithSigsAligned cons ι (ObservationEnvModel.ofArgs os) ts))
    (hps : ∀ (i : Nat) (p : Ty), d.params[i]? = some p → (p.substWithSigs ts).AllPredsNoTVar ∧
      p.ReadPredsAtT (SubstWithSigsAligned cons ι (ObservationEnvModel.ofArgs (os.take i)) ts))
    (ha : MathArgs cons ι (d.params.map (Ty.substWithSigs ts)) os)
    (hra : ∀ p ∈ d.argumentRefinements, p.TVarArgsAligned 0 (ts.map Ty.erase) (ι.withTypeArgs (Ty.typeArgSorts ts))
      (ObservationEnvModel.ofArgs os))
    (hr : ∀ p ∈ d.argumentRefinements,
      (p.substTypeAt 0 (ts.map Ty.erase)).interpret ι (ObservationEnvModel.ofArgs os) = true) :
    MathMeaning cons ι (ObservationEnvModel.ofArgs os) (d.ret.substWithSigs ts)
      (ι.apply (.defined g) (Ty.typeArgSorts ts) os) :=
  ScopeHoldsAt.nested_substWithSigs_outer_gen_of_wellFormed_T (Bool.and_eq_true_iff.mp hT).2 hcons hread hA hg hd hl
    hw ho hGr hret hps ha hra hr

/-- 前の条件の形は、新しい形の系である（前の言明は変えていない）。 -/
example {cons L ι η A g d ts os} (hcons : ConsFieldsNoTVar cons) (hread : ConsFieldsReadable cons)
    (hA : ScopeHoldsAt cons L ι η A) (hg : g ∈ A.allowed)
    (hd : L.lookup g = some d) (hl : ts.length = d.tparams) (hw : ∀ t ∈ ts, t.WF 0 0 0)
    (ho : ∀ t ∈ ts, t.Ordinary)
    (hGr : (d.ret.substWithSigs ts).AllPredsNoTVar)
    (hret : d.ret.ReadPredsAt (SubstWithSigsAligned cons ι (ObservationEnvModel.ofArgs os) ts))
    (ha : MathArgs cons (ι.withTypeArgs (Ty.typeArgSorts ts)) (d.params.map (·.subst ts [])) os)
    (hr : ∀ p ∈ d.argumentRefinements,
      p.interpret (ι.withTypeArgs (Ty.typeArgSorts ts)) (ObservationEnvModel.ofArgs os) = true) :
    MathMeaning cons ι (ObservationEnvModel.ofArgs os) (d.ret.substWithSigs ts)
      (ι.apply (.defined g) (Ty.typeArgSorts ts) os) :=
  ScopeHoldsAt.nested_substWithSigs_gen_T hcons hread hA hg hd hl hw ho hGr (Ty.ReadPredsAt.toT _ hret) ha hr

end Benitoite.Release.Refinement
