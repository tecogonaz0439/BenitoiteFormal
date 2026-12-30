import Benitoite.Release.Refinement.MathReadingFuelCalls

/-!
# 停止と結果の篩の同時の帰納（試行）

燃料つきの評価器 `LogicDefs.evalFuel` と標準のモデル `LogicDefs.standardModel` のまま、適用の順位（成分の番号と
measure の燃料の上限の辞書式の組）の整礎の帰納で、前提を満たす適用について、ある燃料で評価器が値を返すこと（停止）と、
標準の値が結果の条件を満たすことを同時に示す（`LogicDefs.terminates_and_post`）。入れ子の再帰 `f(f(n - 1))` や、
束縛してから別の関数に渡す形では、外の呼出しの前提に内の呼出しの結果の条件が要るので、二つを分けずに帰納する。

一つの関数の帰納の一歩（`step`）は、順位の小さい適用の停止と結果の条件を仮定して、評価の guard の呼出しが燃料を持ち
guard が真であること（`LogicDef.GuardCallsOk`。評価器は guard を節より先に読む）と、節の列の呼出しが燃料を持つこと
（`LogicDefs.ClausesCallsOk`）と、標準のモデルで読む節の値が結果の条件を満たすことを示す。短絡で読まない枝の呼出しは
求めない（`Pred.CallsOk`）。

順位は `LogicDefs.fuelRank`（成分の番号と、標準のモデルに型引数の割当を置いて読む measure の `fuelBound`）で、前の成分
の関数の呼出しと、同じ成分で停止の義務の意味（`LogicDef.MeasureDecreasesBetween`）を満たす呼出しで順位が下がる。

結果の条件を結果の篩の行の成り立ち（`LogicDefs.ResultHoldsAt`）にした形（`LogicDefs.resultsHold_of_steps`）では、一歩の
前提は、型引数の列の適格さ・引数の数学の意味（`MathArgs`）・引数の篩で、結論は全ての関数の結果の篩の行の成り立ちと、
前提を満たす適用の停止と定義の式（`LogicDefs.standardModel_defining_of_steps`）である。一歩の中で本体の健全性の補題を
当てるための範囲の成り立ち（`ScopeHoldsAt.of_fuelRank`）も置く。一歩そのもの（停止の義務の証明書と本体の数学の読みの
導出から一歩を得ること）は、まだ示していない。どれも型付けの規則・論理の導出・主な定理にはつないでいない。
-/
namespace Benitoite.Release.Refinement

/-! ## 順位と帰納 -/

/-- 辞書式の順序（成分の番号、燃料の上限）。 -/
def RankLt (a b : Nat × Nat) : Prop := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

/-- 停止と結果の条件の同時の帰納（抽象の形）: 前提 `Pre` を満たす適用の関数は表にあり、一つの関数の帰納の一歩が、順位の小さい
前提を満たす適用の停止と結果の条件から、節の列の呼出しの燃料と節の値の結果の条件を与えるなら、前提を満たす全ての
適用は停止し、標準の値は結果の条件を満たす。 -/
theorem LogicDefs.terminates_and_post {L : LogicDefs}
    (Pre : FunName → List (Option «Sort») → List (Option Observation) → Prop)
    (Post : FunName → List (Option «Sort») → List (Option Observation) → Option Observation → Prop)
    (rank : FunName → List (Option «Sort») → List (Option Observation) → Nat × Nat)
    (hlook : ∀ f τs os, Pre f τs os → ∃ d, L.lookup f = some d)
    (step : ∀ f τs os d, L.lookup f = some d → Pre f τs os →
      (∀ g τs' os', RankLt (rank g τs' os') (rank f τs os) → Pre g τs' os' →
        (∃ N o, L.evalFuel N g τs' os' = some o) ∧ Post g τs' os' (L.standard g τs' os')) →
      d.GuardCallsOk L.evalFuel (L.standardModel.withTypeArgs τs) (ObservationEnvModel.ofArgs os) ∧
        LogicDefs.ClausesCallsOk L.evalFuel (L.standardModel.withTypeArgs τs) (ObservationEnvModel.ofArgs os)
          d.clauses ∧
        Post f τs os
          (LogicDefs.clausesValue (L.standardModel.withTypeArgs τs) (ObservationEnvModel.ofArgs os) d.clauses)) :
    ∀ f τs os, Pre f τs os → (∃ N o, L.evalFuel N f τs os = some o) ∧ Post f τs os (L.standard f τs os) := by
  have key : ∀ c k f τs os, rank f τs os = (c, k) → Pre f τs os →
      (∃ N o, L.evalFuel N f τs os = some o) ∧ Post f τs os (L.standard f τs os) := by
    intro c
    induction c using Nat.strongRecOn with
    | ind c ihc =>
      intro k
      induction k using Nat.strongRecOn with
      | ind k ihk =>
        intro f τs os hr hp
        obtain ⟨d, hd⟩ := hlook f τs os hp
        have IH : ∀ g τs' os', RankLt (rank g τs' os') (rank f τs os) → Pre g τs' os' →
            (∃ N o, L.evalFuel N g τs' os' = some o) ∧ Post g τs' os' (L.standard g τs' os') := by
          intro g τs' os' hlt hpg
          rw [hr] at hlt
          rcases hlt with h1 | ⟨h1, h2⟩
          · exact ihc _ h1 _ g τs' os' rfl hpg
          · exact ihk _ h2 g τs' os' (Prod.ext h1 rfl) hpg
        obtain ⟨hguard, hcalls, hpost⟩ := step f τs os d hd hp IH
        obtain ⟨N, hN⟩ := LogicDefs.evalFuel_exists_of_calls hd hguard hcalls
        exact ⟨⟨N, _, hN⟩, by rw [LogicDefs.standard_eq hN]; exact hpost⟩
  intro f τs os hp
  exact key _ _ f τs os rfl hp

/-- 適用の順位: 表の関数は（成分の番号、標準のモデルに型引数の割当を置いて読む measure の燃料の上限）、measure が値を
持たなければ燃料の上限は `fuelBound 0`。表に無い関数は `(0, 0)`。 -/
noncomputable def LogicDefs.fuelRank (L : LogicDefs) (f : FunName) (τs : List (Option «Sort»))
    (os : List (Option Observation)) : Nat × Nat :=
  match L.lookup f with
  | some d => (d.component, fuelBound ((d.measureAt (L.standardModel.withTypeArgs τs) os).getD 0))
  | none => (0, 0)

/-- 前の成分の関数の適用は、順位が下がる。 -/
theorem LogicDefs.fuelRank_lt_of_component {L : LogicDefs} {f g : FunName} {d dg : LogicDef}
    {τs τs' : List (Option «Sort»)} {os os' : List (Option Observation)} (hf : L.lookup f = some d)
    (hg : L.lookup g = some dg) (hc : dg.component < d.component) :
    RankLt (L.fuelRank g τs' os') (L.fuelRank f τs os) := by
  unfold LogicDefs.fuelRank
  rw [hf, hg]
  exact Or.inl hc

/-- 同じ成分の関数の適用で、停止の義務の意味（呼ぶ側と呼ばれる側の measure を、それぞれの型引数の割当を置いた標準の
モデルで読む）が成り立てば、順位が下がる。 -/
theorem LogicDefs.fuelRank_lt_of_decreases {L : LogicDefs} {f g : FunName} {d dg : LogicDef}
    {τs τs' : List (Option «Sort»)} {os os' : List (Option Observation)} (hf : L.lookup f = some d)
    (hg : L.lookup g = some dg) (hc : dg.component = d.component)
    (h : d.MeasureDecreasesBetween dg (L.standardModel.withTypeArgs τs) (L.standardModel.withTypeArgs τs') os os') :
    RankLt (L.fuelRank g τs' os') (L.fuelRank f τs os) := by
  obtain ⟨k, n, hk, hn, hlt⟩ := LogicDef.MeasureDecreasesBetween.fuelBound_lt h
  unfold LogicDefs.fuelRank
  simp only [hf, hg, hk, hn, Option.getD_some]
  exact Or.inr ⟨hc, hlt⟩

/-! ## 結果の篩の行の成り立ちの形 -/

/-- 結果の篩の行の前提: 関数は表にあり、型引数の列は適格で、引数は代入した引数の型の数学の意味と引数の篩を満たす。 -/
def LogicDefs.ArgsPre (cons : ConName → Option ConDecl) (L : LogicDefs) (ι : SymbolModel) (f : FunName)
    (ts : List Ty) (os : List (Option Observation)) : Prop :=
  ∃ d, L.lookup f = some d ∧ ts.length = d.tparams ∧ (∀ t ∈ ts, t.WF 0 0 0) ∧ (∀ t ∈ ts, t.Ordinary) ∧
    MathArgs cons (ι.withTypeArgs (Ty.typeArgSorts ts)) (d.params.map (·.subst ts [])) os ∧
    (∀ p ∈ d.argumentRefinements,
      p.interpret (ι.withTypeArgs (Ty.typeArgSorts ts)) (ObservationEnvModel.ofArgs os) = true)

/-- 結果の篩の行の帰納の一歩: 順位の小さい適用の停止と結果の篩の行の成り立ちを仮定し、前提を満たす適用の節の列の呼出しが
燃料を持ち、標準のモデルで読む節の値が代入した結果の型の数学の意味を満たす。 -/
def LogicDefs.ResultStep (cons : ConName → Option ConDecl) (L : LogicDefs) : Prop :=
  ∀ f ts os d, L.lookup f = some d → ts.length = d.tparams → (∀ t ∈ ts, t.WF 0 0 0) → (∀ t ∈ ts, t.Ordinary) →
    MathArgs cons (L.standardModel.withTypeArgs (Ty.typeArgSorts ts)) (d.params.map (·.subst ts [])) os →
    (∀ p ∈ d.argumentRefinements,
      p.interpret (L.standardModel.withTypeArgs (Ty.typeArgSorts ts)) (ObservationEnvModel.ofArgs os) = true) →
    (∀ g ts' os', RankLt (L.fuelRank g (Ty.typeArgSorts ts') os') (L.fuelRank f (Ty.typeArgSorts ts) os) →
      (L.ArgsPre cons L.standardModel g ts' os' → ∃ N o, L.evalFuel N g (Ty.typeArgSorts ts') os' = some o) ∧
        L.ResultHoldsAt cons L.standardModel g ts' os') →
    d.GuardCallsOk L.evalFuel (L.standardModel.withTypeArgs (Ty.typeArgSorts ts)) (ObservationEnvModel.ofArgs os) ∧
      LogicDefs.ClausesCallsOk L.evalFuel (L.standardModel.withTypeArgs (Ty.typeArgSorts ts))
        (ObservationEnvModel.ofArgs os) d.clauses ∧
      MathMeaning cons (L.standardModel.withTypeArgs (Ty.typeArgSorts ts)) (ObservationEnvModel.ofArgs os)
        (d.ret.subst ts [])
        (LogicDefs.clausesValue (L.standardModel.withTypeArgs (Ty.typeArgSorts ts)) (ObservationEnvModel.ofArgs os)
          d.clauses)

/-- 帰納の一歩が成り立てば、全ての関数の結果の篩の行は標準のモデルで成り立ち、前提を満たす適用は停止する。 -/
theorem LogicDefs.resultsHold_of_steps {cons : ConName → Option ConDecl} {L : LogicDefs}
    (step : L.ResultStep cons) :
    ∀ f ts os, (L.ArgsPre cons L.standardModel f ts os → ∃ N o, L.evalFuel N f (Ty.typeArgSorts ts) os = some o) ∧
      L.ResultHoldsAt cons L.standardModel f ts os := by
  let Pre : FunName → List (Option «Sort») → List (Option Observation) → Prop := fun f τs os =>
    ∃ ts, τs = Ty.typeArgSorts ts ∧ L.ArgsPre cons L.standardModel f ts os
  let Post : FunName → List (Option «Sort») → List (Option Observation) → Option Observation → Prop :=
    fun f τs os v => ∀ ts d, τs = Ty.typeArgSorts ts → L.lookup f = some d → ts.length = d.tparams →
      (∀ t ∈ ts, t.WF 0 0 0) → (∀ t ∈ ts, t.Ordinary) →
      MathArgs cons (L.standardModel.withTypeArgs (Ty.typeArgSorts ts)) (d.params.map (·.subst ts [])) os →
      (∀ p ∈ d.argumentRefinements,
        p.interpret (L.standardModel.withTypeArgs (Ty.typeArgSorts ts)) (ObservationEnvModel.ofArgs os) = true) →
      MathMeaning cons (L.standardModel.withTypeArgs (Ty.typeArgSorts ts)) (ObservationEnvModel.ofArgs os)
        (d.ret.subst ts []) v
  -- 抽象の帰納の結論から、結果の篩の行の成り立ちを読む。
  have toHolds : ∀ g ts' os', (Pre g (Ty.typeArgSorts ts') os' →
      (∃ N o, L.evalFuel N g (Ty.typeArgSorts ts') os' = some o) ∧
        Post g (Ty.typeArgSorts ts') os' (L.standard g (Ty.typeArgSorts ts') os')) →
      (L.ArgsPre cons L.standardModel g ts' os' → ∃ N o, L.evalFuel N g (Ty.typeArgSorts ts') os' = some o) ∧
        L.ResultHoldsAt cons L.standardModel g ts' os' := by
    intro g ts' os' h
    refine ⟨fun hp => (h ⟨ts', rfl, hp⟩).1, ?_⟩
    intro d hd hl hw ho ha hr
    exact (h ⟨ts', rfl, d, hd, hl, hw, ho, ha, hr⟩).2 ts' d rfl hd hl hw ho ha hr
  have main := LogicDefs.terminates_and_post (L := L) Pre Post L.fuelRank
    (fun f τs os ⟨_, _, d, hd, _⟩ => ⟨d, hd⟩)
    (by
      intro f τs os d hd hp IH
      obtain ⟨ts₀, rfl, d₀, hd₀, hl₀, hw₀, ho₀, ha₀, hr₀⟩ := hp
      rw [hd] at hd₀
      cases hd₀
      have IH' : ∀ g ts' os', RankLt (L.fuelRank g (Ty.typeArgSorts ts') os')
          (L.fuelRank f (Ty.typeArgSorts ts₀) os) →
          (L.ArgsPre cons L.standardModel g ts' os' → ∃ N o, L.evalFuel N g (Ty.typeArgSorts ts') os' = some o) ∧
            L.ResultHoldsAt cons L.standardModel g ts' os' :=
        fun g ts' os' hlt => toHolds g ts' os' (IH g _ os' hlt)
      have hs₀ := step f ts₀ os d hd hl₀ hw₀ ho₀ ha₀ hr₀ IH'
      refine ⟨hs₀.1, hs₀.2.1, ?_⟩
      intro ts d' hτ hd' hl hw ho ha hr
      rw [hd] at hd'
      cases hd'
      have IH'' : ∀ g ts' os', RankLt (L.fuelRank g (Ty.typeArgSorts ts') os')
          (L.fuelRank f (Ty.typeArgSorts ts) os) →
          (L.ArgsPre cons L.standardModel g ts' os' → ∃ N o, L.evalFuel N g (Ty.typeArgSorts ts') os' = some o) ∧
            L.ResultHoldsAt cons L.standardModel g ts' os' := by
        rw [← hτ]; exact IH'
      have hs := (step f ts os d hd hl hw ho ha hr IH'').2.2
      rw [← hτ] at hs ⊢
      exact hs)
  intro f ts os
  exact toHolds f ts os (main f _ os)

/-- 帰納の一歩が成り立てば、前提を満たす適用で、標準のモデルの適用の値は、標準のモデルに型引数の割当を置いて読む節の値である
（定義の式の停止の版）。評価の guard が真であることは、一歩の結論から読む。 -/
theorem LogicDefs.standardModel_defining_of_steps {cons : ConName → Option ConDecl} {L : LogicDefs}
    (step : L.ResultStep cons) {f : FunName} {ts : List Ty} {os : List (Option Observation)} {d : LogicDef}
    (hd : L.lookup f = some d) (hp : L.ArgsPre cons L.standardModel f ts os) :
    L.standardModel.apply (.defined f) (Ty.typeArgSorts ts) os =
      LogicDefs.clausesValue (L.standardModel.withTypeArgs (Ty.typeArgSorts ts)) (ObservationEnvModel.ofArgs os)
        d.clauses := by
  obtain ⟨d', hd', hl, hw, ho, ha, hr⟩ := hp
  rw [hd] at hd'
  cases hd'
  have hg := (step f ts os d hd hl hw ho ha hr (fun g ts' os' _ => LogicDefs.resultsHold_of_steps step g ts' os')).1
  exact LogicDefs.standardModel_defining hd hg.2
    ((LogicDefs.resultsHold_of_steps step f ts os).1 ⟨d, hd, hl, hw, ho, ha, hr⟩)

/-- 全ての関数と適用で結果の篩の行が成り立てば、どの範囲も成り立つ。 -/
theorem ScopeHoldsAt.of_resultsHold {cons : ConName → Option ConDecl} {L : LogicDefs} {ι : SymbolModel}
    (h : ∀ f ts os, L.ResultHoldsAt cons ι f ts os) (η : ObservationEnvModel) (A : ResultScope) :
    ScopeHoldsAt cons L ι η A :=
  ⟨fun f _ ts os => h f ts os, fun _ _ _ g _ _ _ ts os _ _ _ _ _ _ => h g ts os⟩

/-- 帰納の一歩が成り立てば、標準のモデルで、どの範囲も成り立つ。 -/
theorem ScopeHoldsAt.standard_of_steps {cons : ConName → Option ConDecl} {L : LogicDefs}
    (step : L.ResultStep cons) (η : ObservationEnvModel) (A : ResultScope) :
    ScopeHoldsAt cons L L.standardModel η A :=
  ScopeHoldsAt.of_resultsHold (fun f ts os => (LogicDefs.resultsHold_of_steps step f ts os).2) η A

/-- 帰納の一歩の中の範囲の成り立ち: 関数 `f` の本体の範囲 `A` の使える関数が前の成分の関数で、`A.recursion` の関数が同じ成分の
関数で、measure の項の値が `f` の measure の値なら、順位の小さい適用の結果の篩の行の成り立ちから、標準のモデルに `f` の
型引数の割当を置いた記号の意味と引数の環境で、範囲が成り立つ。 -/
theorem ScopeHoldsAt.of_fuelRank {cons : ConName → Option ConDecl} {L : LogicDefs} {f : FunName} {d : LogicDef}
    {ts : List Ty} {os : List (Option Observation)} {A : ResultScope} (hd : L.lookup f = some d)
    (IH : ∀ g ts' os', RankLt (L.fuelRank g (Ty.typeArgSorts ts') os') (L.fuelRank f (Ty.typeArgSorts ts) os) →
      L.ResultHoldsAt cons L.standardModel g ts' os')
    (hallowed : ∀ g ∈ A.allowed, ∀ dg, L.lookup g = some dg → dg.component < d.component)
    (hrec : ∀ fs m, A.recursion = some (fs, m) →
      (∀ g ∈ fs, ∀ dg, L.lookup g = some dg → dg.component = d.component) ∧
      ∀ n, m.interpret (L.standardModel.withTypeArgs (Ty.typeArgSorts ts)) (ObservationEnvModel.ofArgs os) =
          some (.integer n) → d.measureAt (L.standardModel.withTypeArgs (Ty.typeArgSorts ts)) os = some n) :
    ScopeHoldsAt cons L (L.standardModel.withTypeArgs (Ty.typeArgSorts ts)) (ObservationEnvModel.ofArgs os) A := by
  refine ⟨?_, ?_⟩
  · intro g hg ts' os' dg hdg
    exact IH g ts' os' (LogicDefs.fuelRank_lt_of_component hd hdg (hallowed g hg dg hdg)) dg hdg
  · intro fs m hm g hg dg hdg ts' os' k n hk hn h0 hlt
    obtain ⟨hc, hmn⟩ := hrec fs m hm
    have hdec : d.MeasureDecreasesBetween dg (L.standardModel.withTypeArgs (Ty.typeArgSorts ts))
        (L.standardModel.withTypeArgs (Ty.typeArgSorts ts')) os os' :=
      ⟨k, n, hk, hmn n hn, h0, hlt⟩
    exact IH g ts' os' (LogicDefs.fuelRank_lt_of_decreases hd hdg (hc g hg dg hdg) hdec)

/-! ## 例: 一つの成分の自己再帰 -/

namespace TerminatesExample

/-- 整数の一つの引数の署名。 -/
def intSig : SymbolSig :=
  { arguments := [.fixed .integer], result := .fixed .integer, resultData := none, typeArgs := [] }

/-- `cd(n) = if n <= 0 then 0 else cd(n - 1)`（`decreases n`）。 -/
def cdRow : LogicDef :=
  { sig := intSig, tparams := 0, params := [.base .integer], ret := .base .integer, argumentRefinements := [],
    evalGuard := .truth, resultRefinement := .truth,
    clauses := [{ guard := .le (.var 0) (.integer 0), result := .integer 0 },
      { guard := .not (.le (.var 0) (.integer 0)),
        result := .app (.defined "cd") intSig [some (.add (.var 0) (.integer (-1)))] }],
    component := 0, measure := .metric (.var 0), obligations := [] }

def table : LogicDefs := [("cd", cdRow)]

theorem measureAt_cd (ι : SymbolModel) (n : Int) : cdRow.measureAt ι [some (.integer n)] = some n := rfl

theorem fuelRank_cd (τs : List (Option «Sort»)) (n : Int) :
    table.fuelRank "cd" τs [some (.integer n)] = (0, fuelBound n) := rfl

/-- 全ての整数の引数で、`cd` は停止する（結果の条件は置かない）。 -/
theorem cd_terminates (τs : List (Option «Sort»)) (n : Int) :
    ∃ N o, table.evalFuel N "cd" τs [some (.integer n)] = some o := by
  have main := LogicDefs.terminates_and_post (L := table)
    (fun f _ os => f = "cd" ∧ ∃ n : Int, os = [some (.integer n)]) (fun _ _ _ _ => True) table.fuelRank
    (fun f _ _ ⟨hf, _⟩ => ⟨cdRow, by subst hf; rfl⟩)
    (by
      intro f τs os d hd ⟨hf, m, hm⟩ IH
      subst hf hm
      have hd' : d = cdRow := by simp only [table, List.lookup] at hd; exact (Option.some.inj hd).symm
      subst hd'
      refine ⟨LogicDef.guardCallsOk_of_truth rfl, ?_, trivial⟩
      have hv : integerAs (table.standardModel.withTypeArgs τs) (ObservationEnvModel.ofArgs [some (.integer m)])
          (.var 0) = m := rfl
      have h0 : integerAs (table.standardModel.withTypeArgs τs) (ObservationEnvModel.ofArgs [some (.integer m)])
          (.integer 0) = 0 := rfl
      have hgv : (Pred.le (.var 0) (.integer 0)).interpret (table.standardModel.withTypeArgs τs)
          (ObservationEnvModel.ofArgs [some (.integer m)]) = decide (m ≤ 0) := by
        show decide (integerAs _ _ (.var 0) ≤ integerAs _ _ (.integer 0)) = _
        rw [hv, h0]
      have hc1 : (Pred.le (.var 0) (.integer 0)).CallsOk table.evalFuel (table.standardModel.withTypeArgs τs)
          (ObservationEnvModel.ofArgs [some (.integer m)]) := by
        simp only [Pred.CallsOk, Pred.atomCallsOk, Term.CallsOk, and_self]
      simp only [cdRow, LogicDefs.ClausesCallsOk]
      refine ⟨hc1, ?_⟩
      rw [hgv]
      by_cases hle : m ≤ 0
      · simp only [hle, decide_true, ↓reduceIte, Term.CallsOk]
      · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hg2 : (Pred.not (.le (.var 0) (.integer 0))).interpret (table.standardModel.withTypeArgs τs)
            (ObservationEnvModel.ofArgs [some (.integer m)]) = true := by
          show (!(Pred.le (.var 0) (.integer 0)).interpret _ _) = true
          rw [hgv]
          simp [hle]
        have hc2 : (Pred.not (.le (.var 0) (.integer 0))).CallsOk table.evalFuel
            (table.standardModel.withTypeArgs τs) (ObservationEnvModel.ofArgs [some (.integer m)]) := by
          simp only [Pred.CallsOk]
          exact hc1
        refine ⟨hc2, ?_⟩
        simp only [hg2, ↓reduceIte]
        have hargs : symArgs (table.standardModel.withTypeArgs τs) (ObservationEnvModel.ofArgs [some (.integer m)])
            intSig.arguments [some (.add (.var 0) (.integer (-1)))] = [some (.integer (m + -1))] := by
          first
          | rfl
          | simp [symArgs, intSig, Term.interpret, ObservationEnvModel.ofArgs, Observation.integerD,
              SortSlot.viewSort, Observation.alignTo, Observation.sort]
        have hlt : RankLt (table.fuelRank "cd" (intSig.resolvedTypeArgs (table.standardModel.withTypeArgs τs))
            [some (.integer (m + -1))]) (table.fuelRank "cd" τs [some (.integer m)]) := by
          rw [fuelRank_cd, fuelRank_cd]
          exact Or.inr ⟨rfl, fuelBound_lt (by omega) (by omega)⟩
        obtain ⟨⟨N, o, hN⟩, _⟩ := IH "cd" _ _ hlt ⟨rfl, m + -1, rfl⟩
        simp only [Term.CallsOk, Term.SlotsCallsOk, and_self, true_and, hargs]
        exact ⟨N, by rw [hN]; rfl⟩)
  exact (main "cd" τs [some (.integer n)] ⟨rfl, n, rfl⟩).1

/-- 入れ子の再帰 `nz(n) = if n <= 0 then 0 else nz(nz(n - 1))`（`decreases n`）。外の呼出しの引数 `nz(n - 1)` の
measure が `n` より小さいことは、内の呼出しの結果が 0 であること（結果の条件）から出る。 -/
def nzRow : LogicDef :=
  { sig := intSig, tparams := 0, params := [.base .integer], ret := .base .integer, argumentRefinements := [],
    evalGuard := .truth, resultRefinement := .truth,
    clauses := [{ guard := .le (.var 0) (.integer 0), result := .integer 0 },
      { guard := .not (.le (.var 0) (.integer 0)),
        result := .app (.defined "nz") intSig
          [some (.app (.defined "nz") intSig [some (.add (.var 0) (.integer (-1)))])] }],
    component := 0, measure := .metric (.var 0), obligations := [] }

def nzTable : LogicDefs := [("nz", nzRow)]

theorem fuelRank_nz (τs : List (Option «Sort»)) (n : Int) :
    nzTable.fuelRank "nz" τs [some (.integer n)] = (0, fuelBound n) := rfl

/-- 全ての整数の引数で、`nz` は停止し、標準の値は 0 である（停止と結果の条件を同時に帰納する）。 -/
theorem nz_terminates (τs : List (Option «Sort»)) (n : Int) :
    (∃ N o, nzTable.evalFuel N "nz" τs [some (.integer n)] = some o) ∧
      nzTable.standard "nz" τs [some (.integer n)] = some (.integer 0) := by
  have main := LogicDefs.terminates_and_post (L := nzTable)
    (fun f _ os => f = "nz" ∧ ∃ n : Int, os = [some (.integer n)]) (fun _ _ _ v => v = some (.integer 0))
    nzTable.fuelRank
    (fun f _ _ ⟨hf, _⟩ => ⟨nzRow, by subst hf; rfl⟩)
    (by
      intro f τs os d hd ⟨hf, m, hm⟩ IH
      subst hf hm
      have hd' : d = nzRow := by simp only [nzTable, List.lookup] at hd; exact (Option.some.inj hd).symm
      subst hd'
      refine ⟨LogicDef.guardCallsOk_of_truth rfl, ?_⟩
      have hv : integerAs (nzTable.standardModel.withTypeArgs τs) (ObservationEnvModel.ofArgs [some (.integer m)])
          (.var 0) = m := rfl
      have h0 : integerAs (nzTable.standardModel.withTypeArgs τs) (ObservationEnvModel.ofArgs [some (.integer m)])
          (.integer 0) = 0 := rfl
      have hgv : (Pred.le (.var 0) (.integer 0)).interpret (nzTable.standardModel.withTypeArgs τs)
          (ObservationEnvModel.ofArgs [some (.integer m)]) = decide (m ≤ 0) := by
        show decide (integerAs _ _ (.var 0) ≤ integerAs _ _ (.integer 0)) = _
        rw [hv, h0]
      have hc1 : (Pred.le (.var 0) (.integer 0)).CallsOk nzTable.evalFuel (nzTable.standardModel.withTypeArgs τs)
          (ObservationEnvModel.ofArgs [some (.integer m)]) := by
        simp only [Pred.CallsOk, Pred.atomCallsOk, Term.CallsOk, and_self]
      by_cases hle : m ≤ 0
      · have hgt : (Pred.le (.var 0) (.integer 0)).interpret (nzTable.standardModel.withTypeArgs τs)
            (ObservationEnvModel.ofArgs [some (.integer m)]) = true := by
          rw [hgv]; simp [hle]
        refine ⟨?_, ?_⟩
        · simp only [nzRow, LogicDefs.ClausesCallsOk]
          refine ⟨hc1, ?_⟩
          simp only [hgt, ↓reduceIte, Term.CallsOk]
        · simp only [nzRow, LogicDefs.clausesValue, hgt, ↓reduceIte]
          rfl
      · have hgf : (Pred.le (.var 0) (.integer 0)).interpret (nzTable.standardModel.withTypeArgs τs)
            (ObservationEnvModel.ofArgs [some (.integer m)]) = false := by
          rw [hgv]; simp [hle]
        have hg2 : (Pred.not (.le (.var 0) (.integer 0))).interpret (nzTable.standardModel.withTypeArgs τs)
            (ObservationEnvModel.ofArgs [some (.integer m)]) = true := by
          show (!(Pred.le (.var 0) (.integer 0)).interpret _ _) = true
          rw [hgf]; rfl
        have hc2 : (Pred.not (.le (.var 0) (.integer 0))).CallsOk nzTable.evalFuel
            (nzTable.standardModel.withTypeArgs τs) (ObservationEnvModel.ofArgs [some (.integer m)]) := by
          simp only [Pred.CallsOk]
          exact hc1
        have hargs : symArgs (nzTable.standardModel.withTypeArgs τs) (ObservationEnvModel.ofArgs [some (.integer m)])
            intSig.arguments [some (.add (.var 0) (.integer (-1)))] = [some (.integer (m + -1))] := by
          first
          | rfl
          | simp [symArgs, intSig, Term.interpret, ObservationEnvModel.ofArgs, Observation.integerD,
              SortSlot.viewSort, Observation.alignTo, Observation.sort]
        -- 内の呼出し nz(n - 1): 順位が下がるので、停止し、値は 0（結果の条件）。
        have hlt₁ : RankLt (nzTable.fuelRank "nz" (intSig.resolvedTypeArgs (nzTable.standardModel.withTypeArgs τs))
            [some (.integer (m + -1))]) (nzTable.fuelRank "nz" τs [some (.integer m)]) := by
          rw [fuelRank_nz, fuelRank_nz]
          exact Or.inr ⟨rfl, fuelBound_lt (by omega) (by omega)⟩
        obtain ⟨⟨N₁, o₁, hN₁⟩, hpost₁⟩ := IH "nz" _ _ hlt₁ ⟨rfl, m + -1, rfl⟩
        let inner : Term := .app (.defined "nz") intSig [some (.add (.var 0) (.integer (-1)))]
        have hinner : inner.interpret (nzTable.standardModel.withTypeArgs τs)
            (ObservationEnvModel.ofArgs [some (.integer m)]) = some (.integer 0) := by
          show Observation.alignTo (intSig.result.resolve (nzTable.standardModel.withTypeArgs τs))
            (nzTable.standard "nz" (intSig.resolvedTypeArgs (nzTable.standardModel.withTypeArgs τs))
              (symArgs (nzTable.standardModel.withTypeArgs τs) (ObservationEnvModel.ofArgs [some (.integer m)])
                intSig.arguments [some (.add (.var 0) (.integer (-1)))])) = _
          rw [hargs, hpost₁]
          rfl
        have hargs₂ : symArgs (nzTable.standardModel.withTypeArgs τs) (ObservationEnvModel.ofArgs [some (.integer m)])
            intSig.arguments [some inner] = [some (.integer 0)] := by
          show [Observation.alignTo (some .integer) (inner.interpret _ _)] = _
          rw [hinner]
          rfl
        -- 外の呼出し nz(nz(n - 1)) = nz(0): 内の結果の条件から、measure 0 は n より小さい。
        have hlt₂ : RankLt (nzTable.fuelRank "nz" (intSig.resolvedTypeArgs (nzTable.standardModel.withTypeArgs τs))
            [some (.integer 0)]) (nzTable.fuelRank "nz" τs [some (.integer m)]) := by
          rw [fuelRank_nz, fuelRank_nz]
          exact Or.inr ⟨rfl, fuelBound_lt (by omega) (by omega)⟩
        obtain ⟨⟨N₂, o₂, hN₂⟩, hpost₂⟩ := IH "nz" _ _ hlt₂ ⟨rfl, 0, rfl⟩
        refine ⟨?_, ?_⟩
        · simp only [nzRow, LogicDefs.ClausesCallsOk]
          refine ⟨hc1, ?_⟩
          simp only [hgf, Bool.false_eq_true, ↓reduceIte]
          refine ⟨hc2, ?_⟩
          simp only [hg2, ↓reduceIte]
          simp only [Term.CallsOk, Term.SlotsCallsOk, and_self, true_and, and_true]
          refine ⟨⟨N₁, ?_⟩, ?_⟩
          · rw [hargs, hN₁]; rfl
          · show ∃ N, (nzTable.evalFuel N "nz" _ (symArgs _ _ intSig.arguments [some inner])).isSome = true
            rw [hargs₂]
            exact ⟨N₂, by rw [hN₂]; rfl⟩
        · simp only [nzRow, LogicDefs.clausesValue, hgf, hg2, Bool.false_eq_true, ↓reduceIte]
          show Observation.alignTo (intSig.result.resolve (nzTable.standardModel.withTypeArgs τs))
            (nzTable.standard "nz" (intSig.resolvedTypeArgs (nzTable.standardModel.withTypeArgs τs))
              (symArgs (nzTable.standardModel.withTypeArgs τs) (ObservationEnvModel.ofArgs [some (.integer m)])
                intSig.arguments [some inner])) = _
          rw [hargs₂, hpost₂]
          rfl)
  exact main "nz" τs [some (.integer n)] ⟨rfl, n, rfl⟩

/-! ### `dataSize` の measure の自己再帰 -/

/-- 値 `Node(Node(…Node(Leaf)…))`（`Node` が `k` 個）。 -/
def chain : Nat → Observation
  | 0 => .dataValue "Leaf" []
  | k + 1 => .dataValue "Node" [some (chain k)]

theorem chain_sort : ∀ k, (chain k).sort = .data
  | 0 => rfl
  | _ + 1 => rfl

theorem chain_size : ∀ k, (chain k).dataSize = k + 1
  | 0 => by decide
  | k + 1 => by
    have hn : ("Node" == "") = false := by decide
    have h : (chain (k + 1)).dataSize = 1 + ((chain k).dataSize + 0) := by
      show (if ("Node" == "") = true then 0 else 1 + ((chain k).dataSize + Observation.dataSizeSlots [])) = _
      rw [hn]
      rfl
    rw [h, chain_size k]
    omega

/-- 欄の参照 `Node.0`（data の欄）。 -/
def nodeRef : FieldRef := { owner := "T", constructor := "Node", position := 0, result := .data }

/-- data の一つの引数の署名。 -/
def dataSig : SymbolSig :=
  { arguments := [.fixed .data], result := .fixed .integer, resultData := none, typeArgs := [] }

/-- `dep(t) = match t: Leaf → 0; Node(c) → dep(c)`（既定の measure `dataSize`）。 -/
def depRow : LogicDef :=
  { sig := dataSig, tparams := 0, params := [.data "T" []], ret := .base .integer, argumentRefinements := [],
    evalGuard := .truth, resultRefinement := .truth,
    clauses := [{ guard := .constructorIs (.var 0) "Leaf", result := .integer 0 },
      { guard := .not (.constructorIs (.var 0) "Leaf"),
        result := .app (.defined "dep") dataSig [some (.field nodeRef (.var 0))] }],
    component := 0, measure := .dataSize 0, obligations := [] }

def depTable : LogicDefs := [("dep", depRow)]

theorem measureAt_dep (ι : SymbolModel) : ∀ k, depRow.measureAt ι [some (chain k)] = some ((chain k).dataSize : Int)
  | 0 => rfl
  | _ + 1 => rfl

theorem fuelRank_dep (τs : List (Option «Sort»)) (k : Nat) :
    depTable.fuelRank "dep" τs [some (chain k)] = (0, fuelBound ((k + 1 : Nat) : Int)) := by
  show (depRow.component, fuelBound ((depRow.measureAt _ [some (chain k)]).getD 0)) = _
  rw [measureAt_dep, chain_size]
  rfl

/-- `Node` を `k` 個重ねた全ての値で、`dep` は停止する。 -/
theorem dep_terminates (τs : List (Option «Sort»)) (k : Nat) :
    ∃ N o, depTable.evalFuel N "dep" τs [some (chain k)] = some o := by
  have main := LogicDefs.terminates_and_post (L := depTable)
    (fun f _ os => f = "dep" ∧ ∃ k : Nat, os = [some (chain k)]) (fun _ _ _ _ => True) depTable.fuelRank
    (fun f _ _ ⟨hf, _⟩ => ⟨depRow, by subst hf; rfl⟩)
    (by
      intro f τs os d hd ⟨hf, k, hk⟩ IH
      subst hf hk
      have hd' : d = depRow := by simp only [depTable, List.lookup] at hd; exact (Option.some.inj hd).symm
      subst hd'
      refine ⟨LogicDef.guardCallsOk_of_truth rfl, ?_, trivial⟩
      have hc1 : (Pred.constructorIs (.var 0) "Leaf").CallsOk depTable.evalFuel (depTable.standardModel.withTypeArgs τs)
          (ObservationEnvModel.ofArgs [some (chain k)]) := by
        simp only [Pred.CallsOk, Pred.atomCallsOk, Term.CallsOk]
      simp only [depRow, LogicDefs.ClausesCallsOk]
      refine ⟨hc1, ?_⟩
      cases k with
      | zero =>
        have hg : (Pred.constructorIs (.var 0) "Leaf").interpret (depTable.standardModel.withTypeArgs τs)
            (ObservationEnvModel.ofArgs [some (chain 0)]) = true := rfl
        simp only [hg, ↓reduceIte, Term.CallsOk]
      | succ k =>
        have hg : (Pred.constructorIs (.var 0) "Leaf").interpret (depTable.standardModel.withTypeArgs τs)
            (ObservationEnvModel.ofArgs [some (chain (k + 1))]) = false := rfl
        have hg2 : (Pred.not (.constructorIs (.var 0) "Leaf")).interpret (depTable.standardModel.withTypeArgs τs)
            (ObservationEnvModel.ofArgs [some (chain (k + 1))]) = true := by
          show (!(Pred.constructorIs (.var 0) "Leaf").interpret _ _) = true
          rw [hg]; rfl
        have hc2 : (Pred.not (.constructorIs (.var 0) "Leaf")).CallsOk depTable.evalFuel
            (depTable.standardModel.withTypeArgs τs) (ObservationEnvModel.ofArgs [some (chain (k + 1))]) := by
          simp only [Pred.CallsOk]
          exact hc1
        simp only [hg, Bool.false_eq_true, ↓reduceIte]
        refine ⟨hc2, ?_⟩
        simp only [hg2, ↓reduceIte]
        -- 欄の参照の値は内側の値 `chain k`。
        have hargs : symArgs (depTable.standardModel.withTypeArgs τs) (ObservationEnvModel.ofArgs [some (chain (k + 1))])
            dataSig.arguments [some (.field nodeRef (.var 0))] = [some (chain k)] := by
          show [Observation.alignTo (some .data) (projectPath [nodeRef] (some (chain (k + 1))))] = _
          have hs := chain_sort k
          simp [projectPath, chain, Observation.projectField, nodeRef, hs, Observation.alignTo]
        have hlt : RankLt (depTable.fuelRank "dep" (dataSig.resolvedTypeArgs (depTable.standardModel.withTypeArgs τs))
            [some (chain k)]) (depTable.fuelRank "dep" τs [some (chain (k + 1))]) := by
          rw [fuelRank_dep, fuelRank_dep]
          exact Or.inr ⟨rfl, fuelBound_lt (by omega) (by omega)⟩
        obtain ⟨⟨N, o, hN⟩, _⟩ := IH "dep" _ _ hlt ⟨rfl, k, rfl⟩
        simp only [Term.CallsOk, Term.SlotsCallsOk, and_self, true_and, hargs]
        exact ⟨N, by rw [hN]; rfl⟩)
  exact (main "dep" τs [some (chain k)] ⟨rfl, k, rfl⟩).1

/-! ### 前の成分の関数を `.metric` の measure の中で呼ぶ形 -/

/-- 前の成分の `g(n) = n`。 -/
def gRow : LogicDef :=
  { sig := intSig, tparams := 0, params := [.base .integer], ret := .base .integer, argumentRefinements := [],
    evalGuard := .truth, resultRefinement := .truth, clauses := [{ guard := .truth, result := .var 0 }],
    component := 0, measure := .metric (.integer 0), obligations := [] }

/-- 後の成分の `pc(n) = if n <= 0 then 0 else pc(n - 1)`（`decreases g(n)`）。 -/
def pcRow : LogicDef :=
  { cdRow with
    clauses := [{ guard := .le (.var 0) (.integer 0), result := .integer 0 },
      { guard := .not (.le (.var 0) (.integer 0)),
        result := .app (.defined "pc") intSig [some (.add (.var 0) (.integer (-1)))] }],
    component := 1, measure := .metric (.app (.defined "g") intSig [some (.var 0)]) }

def pcTable : LogicDefs := [("g", gRow), ("pc", pcRow)]

/-- `pc` の順位は、標準のモデルの `g(n)` の値から読む。 -/
theorem fuelRank_pc (τs : List (Option «Sort»)) (n : Int)
    (h : pcTable.standard "g" [] [some (.integer n)] = some (.integer n)) :
    pcTable.fuelRank "pc" τs [some (.integer n)] = (1, fuelBound n) := by
  have hm : pcRow.measureAt (pcTable.standardModel.withTypeArgs τs) [some (.integer n)] = some n := by
    have hi : (Term.app (.defined "g") intSig [some (.var 0)]).interpret (pcTable.standardModel.withTypeArgs τs)
        (ObservationEnvModel.ofArgs [some (.integer n)]) = some (.integer n) := by
      show Observation.alignTo (intSig.result.resolve _) (pcTable.standard "g" [] [some (.integer n)]) = _
      rw [h]
      rfl
    show (match (Term.app (.defined "g") intSig [some (.var 0)]).interpret _ _ with
      | some (.integer n) => some n
      | _ => none) = _
    rw [hi]
  show (pcRow.component, fuelBound ((pcRow.measureAt _ [some (.integer n)]).getD 0)) = _
  rw [hm]
  rfl

/-- 全ての整数の引数で、`pc` は停止する。`pc` の順位を読むのに、前の成分の `g` の結果の条件（値が引数に等しい）を
帰納の仮定から使う。 -/
theorem pc_terminates (τs : List (Option «Sort»)) (n : Int) :
    ∃ N o, pcTable.evalFuel N "pc" τs [some (.integer n)] = some o := by
  have main := LogicDefs.terminates_and_post (L := pcTable)
    (fun f τs os => (f = "g" ∧ τs = []) ∨ f = "pc" ∧ ∃ n : Int, os = [some (.integer n)])
    (fun f _ os v => f = "g" → ∀ n : Int, os = [some (.integer n)] → v = some (.integer n)) pcTable.fuelRank
    (fun f _ _ hp => by
      rcases hp with ⟨hf, _⟩ | ⟨hf, _⟩
      · exact ⟨gRow, by subst hf; rfl⟩
      · exact ⟨pcRow, by subst hf; rfl⟩)
    (by
      intro f τs os d hd hp IH
      rcases hp with ⟨hf, hτ⟩ | ⟨hf, m, hm⟩
      · subst hf hτ
        have hd' : d = gRow := by simp only [pcTable, List.lookup] at hd; exact (Option.some.inj hd).symm
        subst hd'
        refine ⟨LogicDef.guardCallsOk_of_truth rfl, ?_, ?_⟩
        · simp [gRow, LogicDefs.ClausesCallsOk, Pred.CallsOk, Pred.atomCallsOk, Term.CallsOk]
        · intro _ n hn
          subst hn
          rfl
      · subst hf hm
        have hd' : d = pcRow := by simp only [pcTable, List.lookup] at hd; exact (Option.some.inj hd).symm
        subst hd'
        refine ⟨LogicDef.guardCallsOk_of_truth rfl, ?_, by intro h; exact absurd h (by decide)⟩
        -- 前の成分の g の値（帰納の仮定）。
        have hgv : ∀ k : Int, pcTable.standard "g" [] [some (.integer k)] = some (.integer k) := by
          intro k
          have hlt : RankLt (pcTable.fuelRank "g" [] [some (.integer k)]) (pcTable.fuelRank "pc" τs [some (.integer m)]) :=
            LogicDefs.fuelRank_lt_of_component (d := pcRow) (dg := gRow) rfl rfl (by decide)
          exact (IH "g" [] _ hlt (Or.inl ⟨rfl, rfl⟩)).2 rfl k rfl
        have hv : integerAs (pcTable.standardModel.withTypeArgs τs) (ObservationEnvModel.ofArgs [some (.integer m)])
            (.var 0) = m := rfl
        have h0 : integerAs (pcTable.standardModel.withTypeArgs τs) (ObservationEnvModel.ofArgs [some (.integer m)])
            (.integer 0) = 0 := rfl
        have hle0 : (Pred.le (.var 0) (.integer 0)).interpret (pcTable.standardModel.withTypeArgs τs)
            (ObservationEnvModel.ofArgs [some (.integer m)]) = decide (m ≤ 0) := by
          show decide (integerAs _ _ (.var 0) ≤ integerAs _ _ (.integer 0)) = _
          rw [hv, h0]
        have hc1 : (Pred.le (.var 0) (.integer 0)).CallsOk pcTable.evalFuel (pcTable.standardModel.withTypeArgs τs)
            (ObservationEnvModel.ofArgs [some (.integer m)]) := by
          simp only [Pred.CallsOk, Pred.atomCallsOk, Term.CallsOk, and_self]
        simp only [pcRow, LogicDefs.ClausesCallsOk]
        refine ⟨hc1, ?_⟩
        rw [hle0]
        by_cases hle : m ≤ 0
        · simp only [hle, decide_true, ↓reduceIte, Term.CallsOk]
        · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hg2 : (Pred.not (.le (.var 0) (.integer 0))).interpret (pcTable.standardModel.withTypeArgs τs)
              (ObservationEnvModel.ofArgs [some (.integer m)]) = true := by
            show (!(Pred.le (.var 0) (.integer 0)).interpret _ _) = true
            rw [hle0]
            simp [hle]
          have hc2 : (Pred.not (.le (.var 0) (.integer 0))).CallsOk pcTable.evalFuel
              (pcTable.standardModel.withTypeArgs τs) (ObservationEnvModel.ofArgs [some (.integer m)]) := by
            simp only [Pred.CallsOk]
            exact hc1
          refine ⟨hc2, ?_⟩
          simp only [hg2, ↓reduceIte]
          have hargs : symArgs (pcTable.standardModel.withTypeArgs τs) (ObservationEnvModel.ofArgs [some (.integer m)])
              intSig.arguments [some (.add (.var 0) (.integer (-1)))] = [some (.integer (m + -1))] := rfl
          have hlt : RankLt (pcTable.fuelRank "pc" (intSig.resolvedTypeArgs (pcTable.standardModel.withTypeArgs τs))
              [some (.integer (m + -1))]) (pcTable.fuelRank "pc" τs [some (.integer m)]) := by
            rw [fuelRank_pc _ _ (hgv _), fuelRank_pc _ _ (hgv _)]
            exact Or.inr ⟨rfl, fuelBound_lt (by omega) (by omega)⟩
          obtain ⟨⟨N, o, hN⟩, _⟩ := IH "pc" _ _ hlt (Or.inr ⟨rfl, m + -1, rfl⟩)
          simp only [Term.CallsOk, Term.SlotsCallsOk, and_self, true_and, hargs]
          exact ⟨N, by rw [hN]; rfl⟩)
  exact (main "pc" τs [some (.integer n)] (Or.inr ⟨rfl, n, rfl⟩)).1

/-! ### 同じ成分の二つの関数の相互再帰 -/

/-- 整数の一つの引数で真偽値を返す署名。 -/
def boolSig : SymbolSig :=
  { arguments := [.fixed .integer], result := .fixed .boolean, resultData := none, typeArgs := [] }

/-- `ev(n) = if n <= 0 then true else od(n - 1)`、`od(n) = if n <= 0 then false else ev(n - 1)`（どちらも
`decreases n`、同じ成分）。 -/
def parityRow (other : FunName) (base : Bool) : LogicDef :=
  { sig := boolSig, tparams := 0, params := [.base .integer], ret := .base .boolean, argumentRefinements := [],
    evalGuard := .truth, resultRefinement := .truth,
    clauses := [{ guard := .le (.var 0) (.integer 0), result := .boolean base },
      { guard := .not (.le (.var 0) (.integer 0)),
        result := .app (.defined other) boolSig [some (.add (.var 0) (.integer (-1)))] }],
    component := 0, measure := .metric (.var 0), obligations := [] }

def parityTable : LogicDefs := [("ev", parityRow "od" true), ("od", parityRow "ev" false)]

theorem parity_lookup {f : FunName} {d : LogicDef} (h : parityTable.lookup f = some d) :
    (f = "ev" ∧ d = parityRow "od" true) ∨ (f = "od" ∧ d = parityRow "ev" false) := by
  by_cases he : f = "ev"
  · subst he
    exact Or.inl ⟨rfl, (Option.some.inj h).symm⟩
  · by_cases ho : f = "od"
    · subst ho
      exact Or.inr ⟨rfl, (Option.some.inj h).symm⟩
    · have hb : (f == "ev") = false := by simp [he]
      have hb' : (f == "od") = false := by simp [ho]
      simp [parityTable, List.lookup, hb, hb'] at h

theorem fuelRank_parity {f : FunName} {d : LogicDef} (h : parityTable.lookup f = some d) (other : FunName)
    (base : Bool) (hd : d = parityRow other base) (τs : List (Option «Sort»)) (n : Int) :
    parityTable.fuelRank f τs [some (.integer n)] = (0, fuelBound n) := by
  unfold LogicDefs.fuelRank
  rw [h, hd]
  rfl

/-- 全ての整数の引数で、相互再帰の `ev` と `od` は停止する。 -/
theorem parity_terminates (τs : List (Option «Sort»)) (n : Int) :
    (∃ N o, parityTable.evalFuel N "ev" τs [some (.integer n)] = some o) ∧
      ∃ N o, parityTable.evalFuel N "od" τs [some (.integer n)] = some o := by
  have main := LogicDefs.terminates_and_post (L := parityTable)
    (fun f _ os => (f = "ev" ∨ f = "od") ∧ ∃ n : Int, os = [some (.integer n)]) (fun _ _ _ _ => True)
    parityTable.fuelRank
    (fun f _ _ ⟨hf, _⟩ => by
      rcases hf with hf | hf
      · exact ⟨_, by subst hf; rfl⟩
      · exact ⟨_, by subst hf; rfl⟩)
    (by
      intro f τs os d hd ⟨_, m, hm⟩ IH
      subst hm
      refine ⟨LogicDef.guardCallsOk_of_truth (by rcases parity_lookup hd with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl), ?_, trivial⟩
      have hv : integerAs (parityTable.standardModel.withTypeArgs τs) (ObservationEnvModel.ofArgs [some (.integer m)])
          (.var 0) = m := rfl
      have h0 : integerAs (parityTable.standardModel.withTypeArgs τs) (ObservationEnvModel.ofArgs [some (.integer m)])
          (.integer 0) = 0 := rfl
      have hgv : (Pred.le (.var 0) (.integer 0)).interpret (parityTable.standardModel.withTypeArgs τs)
          (ObservationEnvModel.ofArgs [some (.integer m)]) = decide (m ≤ 0) := by
        show decide (integerAs _ _ (.var 0) ≤ integerAs _ _ (.integer 0)) = _
        rw [hv, h0]
      have hc1 : (Pred.le (.var 0) (.integer 0)).CallsOk parityTable.evalFuel
          (parityTable.standardModel.withTypeArgs τs) (ObservationEnvModel.ofArgs [some (.integer m)]) := by
        simp only [Pred.CallsOk, Pred.atomCallsOk, Term.CallsOk, and_self]
      have hargs : symArgs (parityTable.standardModel.withTypeArgs τs) (ObservationEnvModel.ofArgs [some (.integer m)])
          boolSig.arguments [some (.add (.var 0) (.integer (-1)))] = [some (.integer (m + -1))] := rfl
      -- 相手の関数の呼出し（同じ成分）。measure は n - 1 で、順位が下がる。
      have hcall : ∀ (other : FunName) (base' : Bool), (other = "ev" ∨ other = "od") →
          ∀ (other' : FunName), parityTable.lookup other = some (parityRow other' base') →
          ∀ (base : Bool), d = parityRow other base → ¬ m ≤ 0 →
          ∃ N, (parityTable.evalFuel N other (boolSig.resolvedTypeArgs (parityTable.standardModel.withTypeArgs τs))
            [some (.integer (m + -1))]).isSome = true := by
        intro other base' ho other' hlo base hd' hle
        have hlt : RankLt (parityTable.fuelRank other
            (boolSig.resolvedTypeArgs (parityTable.standardModel.withTypeArgs τs)) [some (.integer (m + -1))])
            (parityTable.fuelRank f τs [some (.integer m)]) := by
          rw [fuelRank_parity hlo _ _ rfl, fuelRank_parity hd other base hd']
          exact Or.inr ⟨rfl, fuelBound_lt (by omega) (by omega)⟩
        obtain ⟨⟨N, o, hN⟩, _⟩ := IH other _ _ hlt ⟨ho, m + -1, rfl⟩
        exact ⟨N, by rw [hN]; rfl⟩
      have body : ∀ (other : FunName) (base : Bool), d = parityRow other base →
          (∀ (hle : ¬ m ≤ 0), ∃ N, (parityTable.evalFuel N other
            (boolSig.resolvedTypeArgs (parityTable.standardModel.withTypeArgs τs))
            [some (.integer (m + -1))]).isSome = true) →
          LogicDefs.ClausesCallsOk parityTable.evalFuel (parityTable.standardModel.withTypeArgs τs)
            (ObservationEnvModel.ofArgs [some (.integer m)]) d.clauses := by
        intro other base hd' hother
        subst hd'
        simp only [parityRow, LogicDefs.ClausesCallsOk]
        refine ⟨hc1, ?_⟩
        rw [hgv]
        by_cases hle : m ≤ 0
        · simp only [hle, decide_true, ↓reduceIte, Term.CallsOk]
        · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hg2 : (Pred.not (.le (.var 0) (.integer 0))).interpret (parityTable.standardModel.withTypeArgs τs)
              (ObservationEnvModel.ofArgs [some (.integer m)]) = true := by
            show (!(Pred.le (.var 0) (.integer 0)).interpret _ _) = true
            rw [hgv]
            simp [hle]
          have hc2 : (Pred.not (.le (.var 0) (.integer 0))).CallsOk parityTable.evalFuel
              (parityTable.standardModel.withTypeArgs τs) (ObservationEnvModel.ofArgs [some (.integer m)]) := by
            simp only [Pred.CallsOk]
            exact hc1
          refine ⟨hc2, ?_⟩
          simp only [hg2, ↓reduceIte]
          simp only [Term.CallsOk, Term.SlotsCallsOk, and_self, true_and, hargs]
          exact hother hle
      rcases parity_lookup hd with ⟨rfl, hd'⟩ | ⟨rfl, hd'⟩
      · exact body "od" true hd' (fun hle => hcall "od" false (Or.inr rfl) "ev" rfl true hd' hle)
      · exact body "ev" false hd' (fun hle => hcall "ev" true (Or.inl rfl) "od" rfl false hd' hle))
  exact ⟨(main "ev" τs [some (.integer n)] ⟨Or.inl rfl, n, rfl⟩).1,
    (main "od" τs [some (.integer n)] ⟨Or.inr rfl, n, rfl⟩).1⟩

end TerminatesExample

end Benitoite.Release.Refinement
