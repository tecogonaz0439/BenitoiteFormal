import Benitoite.Release.Refinement.MathReadingCallArmPremises
import Benitoite.Release.Refinement.Surface.CheckAccept

/-! # 本体の帰納法の段

本体のブロックの言明（`Block.MathMeaningAtIn`）を本体の構文の帰納法で示すための、帰納法の不変条件と、構文の各形の段を置く。

不変条件（`Expr.MathInv`・`Block.MathInv`）は、式（ブロック）の有限支持（`Check.ExprSupport`・`Check.BlockSupport`）と文脈の
前提（`MathBodyCtx`）の下で、全ての入力・文脈・事実の列・結果の型・位置・写しの環境・経路・文脈の環境について、式（ブロック）の
言明が成り立つことである。文脈の前提は、数学の読み、データの移し、文脈と結果の型の有限支持、文脈の環境の読み、事実が真で
あること、局所の列の対応、局所の項の呼出しの条件、経路の条件が真であることと、入力と写しの環境についての条件 `Ok` である。
`Ok` は呼出しの腕が要る入力と写しの環境の条件（宣言の一致など）を入れる所で、ここの段は、局所を積んでも `Ok` が保たれる
こと（`hpush`）だけを使う。

不変条件は写しの断片の判定（`Expr.reflectOk`・`Block.reflectOk`。末尾の位置かどうかを位置から読む）も前提に置く。断片の
外の形（末尾でない位置の `return`、浮動小数点の割り算など）は、この前提で除く。腕の列の不変条件（`Arms.MathInv`）は、
文脈の事実を除外の条件の下で受けるので、文脈の前提の事実の列を空にし、照合する値の項の条件を加える。

各段は、子の不変条件から親の不変条件を得る。子の文脈の前提は、親の文脈の前提と、腕が子の言明を求める文脈で与える条件から
組む。束縛を足した文脈の有限支持は、`match` の照合する型の有限支持と、パターンの型付けの有限支持
（`CheckPatterns.altsTy_support`・`CheckPatterns.surfacePatTy_support`）から得る。 -/

namespace Benitoite.Release.Refinement.Surface

section
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}
  {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv} {rows : List Bool} {C : TypeCtx}
  {Rf : ReflectEnv} {Ok : Check.Input → ReflectTermEnv → Prop}

/-- 本体の帰納法の文脈の前提。 -/
structure MathBodyCtx (Ok : Check.Input → ReflectTermEnv → Prop) (cons : ConName → Option ConDecl)
    (ι : SymbolModel) (ts : List Ty) (η : ObservationEnvModel) (Q : CallCond) (q : Check.Input) (Γ : Ctx)
    (Φ : List Pred) (R : Option Ty) (E : ReflectTermEnv) (path : List Pred) (ηΓ : ObservationEnvModel) : Prop where
  ok : Ok q E
  reading : q.reading = .math
  transport : DataTransport cons ι q.D.core
  ctx : CheckFormation.CtxSupport q.formation.atoms Γ
  ret : ∀ r, R = some r → r.Support (· ∈ q.formation.atoms)
  subst : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ
  facts : ∀ x ∈ Φ, x.interpret ι ηΓ = true
  locals : E.MathLocals ι η ηΓ Γ
  calls : E.LocalsCallsAll ι η Q path
  path : ∀ x ∈ path, x.interpret ι η = true

/-- 式の不変条件。 -/
def Expr.MathInv (Obs : MetricObligation → Prop) (cons : ConName → Option ConDecl) (ι : SymbolModel) (ts : List Ty)
    (η : ObservationEnvModel) (Q : CallCond) (B : ReflectBodyEnv) (rows : List Bool) (C : TypeCtx)
    (Rf : ReflectEnv) (Ok : Check.Input → ReflectTermEnv → Prop) (e : Expr) : Prop :=
  ∀ (q : Check.Input) (Δ : BuilderCtx) (Γ : Ctx) (Φ : List Pred) (R : Option Ty) (p : Position) (E : ReflectTermEnv)
    (path : List Pred) (ηΓ : ObservationEnvModel), Check.ExprSupport q e → e.reflectOk Rf (p == .tail) = true →
    MathBodyCtx Ok cons ι ts η Q q Γ Φ R E path ηΓ →
    Expr.MathMeaningAtIn Obs cons ι ts η Q B e q rows Δ C Γ Φ R p E path ηΓ

/-- ブロックの不変条件。 -/
def Block.MathInv (Obs : MetricObligation → Prop) (cons : ConName → Option ConDecl) (ι : SymbolModel) (ts : List Ty)
    (η : ObservationEnvModel) (Q : CallCond) (B : ReflectBodyEnv) (rows : List Bool) (C : TypeCtx)
    (Rf : ReflectEnv) (Ok : Check.Input → ReflectTermEnv → Prop) (b : Block) : Prop :=
  ∀ (q : Check.Input) (Δ : BuilderCtx) (Γ : Ctx) (Φ : List Pred) (R : Option Ty) (p : Position) (E : ReflectTermEnv)
    (path : List Pred) (ηΓ : ObservationEnvModel), Check.BlockSupport q b → b.reflectOk Rf (p == .tail) = true →
    MathBodyCtx Ok cons ι ts η Q q Γ Φ R E path ηΓ →
    Block.MathMeaningAtIn Obs cons ι ts η Q B b q rows Δ C Γ Φ R p E path ηΓ

/-- 腕の列の不変条件。腕の列の言明は、文脈の事実を除外の条件の下で受ける（`Arms.MathMeaningAtIn`）ので、文脈の前提の
事実の列は空にする。照合する値の項は、文脈の環境の 0 番の値で、呼出しの条件を満たす。 -/
def Arms.MathInv (Obs : MetricObligation → Prop) (cons : ConName → Option ConDecl) (ι : SymbolModel) (ts : List Ty)
    (η : ObservationEnvModel) (Q : CallCond) (B : ReflectBodyEnv) (rows : List Bool) (C : TypeCtx)
    (Rf : ReflectEnv) (Ok : Check.Input → ReflectTermEnv → Prop) (arms : Arms) : Prop :=
  ∀ (q : Check.Input) (Δ : BuilderCtx) (Γ : Ctx) (Φ : List Pred) (R : Option Ty) (p : Position) (E : ReflectTermEnv)
    (path : List Pred) (s : Option Term) (ηΓ : ObservationEnvModel), Check.ArmsSupport q arms →
    arms.reflectOk Rf (p == .tail) = true → MathBodyCtx Ok cons ι ts η Q q Γ [] R E path ηΓ →
    (∀ st, s = some st → ηΓ 0 = st.interpret ι η) → (∀ t, s = some t → t.CallsAll Q) →
    Arms.MathMeaningAtIn Obs cons ι ts η Q B arms q rows Δ C Γ Φ R p E path s ηΓ

/-- 結果の型の有限支持は、値の変数をずらしても保たれる。 -/
theorem MathBodyCtx.retShiftV {s : List Atom} {R : Option Ty} (h : ∀ r, R = some r → r.Support (· ∈ s)) (k : Nat) :
    ∀ r, R.map (Ty.shiftV k 0) = some r → r.Support (· ∈ s) := by
  intro r hr
  obtain ⟨r0, hr0, rfl⟩ := Option.map_eq_some_iff.mp hr
  exact (Ty.support_shiftV_iff _ r0 k 0).mpr (h r0 hr0)

/-- 結果の型が無ければ、結果の型の有限支持の条件は自明である。 -/
theorem MathBodyCtx.retNone {s : List Atom} : ∀ r, (none : Option Ty) = some r → r.Support (· ∈ s) := fun _ h => nomatch h

/-- 事実の列と経路を替えた文脈の前提: 新しい事実と経路の条件が真なら、局所の項の呼出しの条件は、親の経路の条件が真である
ことから、新しい経路でも成り立つ。 -/
theorem MathBodyCtx.withFacts {q : Check.Input} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {E : ReflectTermEnv}
    {path : List Pred} {ηΓ : ObservationEnvModel} (k : MathBodyCtx Ok cons ι ts η Q q Γ Φ R E path ηΓ)
    {Φ' path₁ : List Pred} (hΦ' : ∀ x ∈ Φ', x.interpret ι ηΓ = true) (hp₁ : ∀ x ∈ path₁, x.interpret ι η = true) :
    MathBodyCtx Ok cons ι ts η Q q Γ Φ' R E path₁ ηΓ :=
  { k with facts := hΦ', calls := fun _ => k.calls k.path, path := hp₁ }

/-- 局所を一つ積んだ文脈の前提: 腕が積んだ文脈で与える条件（文脈の環境の読み・事実・局所の列の対応・呼出しの条件・経路）と、
積む型の有限支持と、局所を積んでも `Ok` が保たれることから組む。結果の型は値の変数を一つずらす。 -/
theorem MathBodyCtx.push {q : Check.Input} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {E : ReflectTermEnv}
    {path : List Pred} {ηΓ : ObservationEnvModel} (k : MathBodyCtx Ok cons ι ts η Q q Γ Φ R E path ηΓ)
    (hpush : ∀ q E te t, Ok q E → Ok q (E.push te t)) {t : Ty} (ht : t.Support (· ∈ q.formation.atoms))
    {te : Option Term} {path₁ : List Pred} {ηΓ' : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ' (Γ.extend t))
    (hΦ : ∀ x ∈ Φ.map Pred.lift, x.interpret ι ηΓ' = true) (hL : (E.push te t).MathLocals ι η ηΓ' (Γ.extend t))
    (hQ : (E.push te t).LocalsCallsAll ι η Q path₁) (hp : ∀ x ∈ path₁, x.interpret ι η = true) :
    MathBodyCtx Ok cons ι ts η Q q (Γ.extend t) (Φ.map Pred.lift) (R.map (Ty.shiftV 1 0)) (E.push te t) path₁ ηΓ' where
  ok := hpush q E te t k.ok
  reading := k.reading
  transport := k.transport
  ctx := CheckFormation.CtxSupport.extend k.ctx ht
  ret := by
    intro r hr
    obtain ⟨r0, hr0, rfl⟩ := Option.map_eq_some_iff.mp hr
    exact (Ty.support_shiftV_iff _ r0 1 0).mpr (k.ret r0 hr0)
  subst := hη
  facts := hΦ
  locals := hL
  calls := hQ
  path := hp

theorem position_other_beq_tail : (Position.other == Position.tail) = false := rfl

/-! ## 式の段 -/

/-- 局所の参照。 -/
theorem Expr.MathInv.local (i : Nat) : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.local i) :=
  fun _ _ _ _ _ _ _ _ _ _ _ k =>
    Expr.MathMeaningAtIn.local k.reading k.transport k.ctx k.subst k.facts k.locals k.calls k.path

/-- 定数の葉。 -/
theorem Expr.MathInv.leaf {e : Expr} (he : e.reflectLeaf = true) : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e :=
  fun _ _ _ _ _ _ _ _ _ _ _ k => Expr.MathMeaningAtIn.leaf he k.reading k.transport k.subst k.facts

/-- ブロックの式。 -/
theorem Expr.MathInv.block {b : Block} (ih : Block.MathInv Obs cons ι ts η Q B rows C Rf Ok b) : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.block b) :=
  fun q Δ Γ Φ R p E path ηΓ hs ho k =>
    Expr.MathMeaningAtIn.block k.reading k.transport k.subst k.facts (ih q Δ Γ Φ R p E path ηΓ hs ho k)

/-- `return`: 写しの断片の判定は末尾の位置だけを許す。 -/
theorem Expr.MathInv.returnE {t : Ty} {x : Expr} (ih : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok x) : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.returnE t x) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  simp only [Expr.reflectOk, Bool.and_eq_true] at ho
  cases p
  · exact Expr.MathMeaningAtIn.returnE k.reading k.transport k.subst k.facts k.ret
      (ih q Δ Γ Φ R .tail E path ηΓ hs.2 ho.2 k)
  · exact absurd ho.1 (by simp [position_other_beq_tail])

/-- 否定。 -/
theorem Expr.MathInv.not {x : Expr} (ih : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok x) : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.not x) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  simp only [Expr.reflectOk] at ho
  exact Expr.MathMeaningAtIn.not k.reading k.transport k.subst k.facts
    (ih q Δ Γ Φ R .other E path ηΓ hs ho k)

/-- 論理積。 -/
theorem Expr.MathInv.and {l r : Expr} (ihl : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok l) (ihr : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok r) : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.and l r) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  simp only [Expr.reflectOk, Bool.and_eq_true] at ho
  exact Expr.MathMeaningAtIn.and k.reading k.transport k.subst k.facts k.path
    (ihl q Δ Γ Φ R .other E path ηΓ hs.1 ho.1 k)
    (fun _ _ hΦ' hp₁ => ihr q Δ Γ _ R p E _ ηΓ hs.2 ho.2 (k.withFacts hΦ' hp₁))

/-- 論理和。 -/
theorem Expr.MathInv.or {l r : Expr} (ihl : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok l) (ihr : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok r) : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.or l r) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  simp only [Expr.reflectOk, Bool.and_eq_true] at ho
  exact Expr.MathMeaningAtIn.or k.reading k.transport k.subst k.facts k.path
    (ihl q Δ Γ Φ R .other E path ηΓ hs.1 ho.1 k)
    (fun _ _ hΦ' hp₁ => ihr q Δ Γ _ R p E _ ηΓ hs.2 ho.2 (k.withFacts hΦ' hp₁))

/-- 条件分岐。 -/
theorem Expr.MathInv.ite {c : Expr} {yes no : Block} (ihc : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok c) (ihy : Block.MathInv Obs cons ι ts η Q B rows C Rf Ok yes) (ihn : Block.MathInv Obs cons ι ts η Q B rows C Rf Ok no) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.ite c yes no) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  simp only [Expr.reflectOk, Bool.and_eq_true] at ho
  exact Expr.MathMeaningAtIn.ite k.reading k.transport k.subst k.facts k.path
    (ihc q Δ Γ Φ R .other E path ηΓ hs.1 ho.1.1 k)
    (fun _ _ hΦ' hp₁ => ihy q Δ Γ _ R p E _ ηΓ hs.2.1 ho.1.2 (k.withFacts hΦ' hp₁))
    (fun _ _ hΦ' hp₁ => ihn q Δ Γ _ R p E _ ηΓ hs.2.2 ho.2 (k.withFacts hΦ' hp₁))

/-- 続きの条件分岐。 -/
theorem Expr.MathInv.elseIf {c : Expr} {yes : Block} {no : Expr} (ihc : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok c) (ihy : Block.MathInv Obs cons ι ts η Q B rows C Rf Ok yes) (ihn : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok no) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.elseIf c yes no) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  simp only [Expr.reflectOk, Bool.and_eq_true] at ho
  exact Expr.MathMeaningAtIn.elseIf k.reading k.transport k.subst k.facts k.path
    (ihc q Δ Γ Φ R .other E path ηΓ hs.1 ho.1.1 k)
    (fun _ _ hΦ' hp₁ => ihy q Δ Γ _ R p E _ ηΓ hs.2.1 ho.1.2 (k.withFacts hΦ' hp₁))
    (fun _ _ hΦ' hp₁ => ihn q Δ Γ _ R p E _ ηΓ hs.2.2 ho.2 (k.withFacts hΦ' hp₁))

/-- 偽の枝の無い条件分岐。 -/
theorem Expr.MathInv.ifOnly {c : Expr} {yes : Block} (ihc : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok c) (ihy : Block.MathInv Obs cons ι ts η Q B rows C Rf Ok yes) : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.ifOnly c yes) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  simp only [Expr.reflectOk, Bool.and_eq_true] at ho
  exact Expr.MathMeaningAtIn.ifOnly k.reading k.transport k.subst k.facts k.path
    (ihc q Δ Γ Φ R .other E path ηΓ hs.1 ho.1 k)
    (fun _ _ hΦ' hp₁ => ihy q Δ Γ _ R p E _ ηΓ hs.2 ho.2 (k.withFacts hΦ' hp₁))

/-- 符号の反転。演算子の数学の読みの一致（`ReflectOpMathAgree`）は、`Ok` から読む。 -/
theorem Expr.MathInv.neg (hops : ∀ q E, Ok q E → ReflectOpMathAgree q) {t : Ty} {x : Expr} (ih : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok x) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.neg t x) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  simp only [Expr.reflectOk, Bool.and_eq_true] at ho
  exact Expr.MathMeaningAtIn.neg k.reading k.transport (hops q E k.ok) hs k.subst k.facts
    (ih q Δ Γ Φ R .other E path ηΓ hs.2 ho.2 k)

/-- 二項演算: 足し算・引き算・掛け算・整数の割り算と剰余・比較。浮動小数点の割り算は写しの断片の判定が外す。 -/
theorem Expr.MathInv.binary (hops : ∀ q E, Ok q E → ReflectOpMathAgree q) {op : BinOp} {t : Ty} {l r : Expr}
    (ihl : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok l) (ihr : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok r) : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.binary op t l r) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  simp only [Expr.reflectOk, Bool.and_eq_true] at ho
  have hl := ihl q Δ Γ Φ R .other E path ηΓ hs.2.1 ho.1.2 k
  have hr := ihr q Δ Γ Φ R .other E path ηΓ hs.2.2 ho.2 k
  cases op
  case add => exact Expr.MathMeaningAtIn.binary_addSub (.inl rfl) k.reading k.transport (hops q E k.ok) hs k.subst k.facts hl hr
  case sub => exact Expr.MathMeaningAtIn.binary_addSub (.inr rfl) k.reading k.transport (hops q E k.ok) hs k.subst k.facts hl hr
  case mul => exact Expr.MathMeaningAtIn.binary_mul k.reading k.transport (hops q E k.ok) hs k.subst k.facts hl hr
  case div => simp at ho
  case intDiv => exact Expr.MathMeaningAtIn.binary_divMod (.inl rfl) k.reading k.transport (hops q E k.ok) hs k.ctx k.subst k.facts hl
  case mod => exact Expr.MathMeaningAtIn.binary_divMod (.inr rfl) k.reading k.transport (hops q E k.ok) hs k.ctx k.subst k.facts hl
  all_goals exact Expr.MathMeaningAtIn.binary_cmp rfl k.reading k.transport (hops q E k.ok) hs k.subst k.facts hl hr

/-- 局所を全て隠した文脈の前提: 定数の式の本体は、局所を隠した文脈（`Γ.map fun _ => none`）と空の事実の列で検査する。
入力は証明の手数だけが替わり、`Ok` が保たれることを前提に置く。 -/
theorem MathBodyCtx.forConstant {q : Check.Input} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {E : ReflectTermEnv}
    {path : List Pred} {ηΓ : ObservationEnvModel} (k : MathBodyCtx Ok cons ι ts η Q q Γ Φ R E path ηΓ)
    (hconst : ∀ q E path₀, Ok q E → Ok (q.forConstant path₀) E) (path₀ : List Nat) :
    MathBodyCtx Ok cons ι ts η Q (q.forConstant path₀) (Γ.map fun _ => none) [] R E path ηΓ where
  ok := hconst q E path₀ k.ok
  reading := k.reading
  transport := k.transport
  ctx := fun i a h => by simp at h
  ret := k.ret
  subst := ⟨k.subst.1, fun i a h => by simp at h⟩
  facts := fun _ h => by simp at h
  locals := fun i a h => by simp at h
  calls := k.calls
  path := k.path

/-- 括弧の式。篩の導入の層の値の条件は、全ての式の欄の位置の値の条件（`Expr.fieldValueCases_all`）から得る。 -/
theorem Expr.MathInv.paren {x : Expr} (ih : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok x) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.paren x) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k path'
  refine Expr.reflectCases?_mathMeaning_of_peeled_locals k.reading k.transport k.subst k.facts
    (Expr.reflectReadsPeeled_paren B x) (Expr.fieldValueCases_all k.subst k.locals _).hval ?_
  intro g a ε o hp ha hg hc ho' hObs hcvr
  obtain ⟨gs, hgs, hx⟩ := Expr.reflectCases?_paren ho'
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
  · rw [hp] at hu
    subst hu
    rw [Check.checkExprAt.eq_def] at hc
    simp at hc
  · rw [hp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    match gs, hl with
    | [ge], _ =>
      have hge : ge.Support q.formation.atoms := by
        simp only [Check.Guide.Support, Check.GuidesSupport] at hg
        exact hg.2.1
      exact ih q Δ Γ Φ R p E path ηΓ hs ho k (Check.child path' 0) ge a ε o ha hge
        (Check.reflectChecker_paren (h := hh) (ge := ge) hc) hx hObs (by reflect_cov_child)

/-- 定数の式。 -/
theorem Expr.MathInv.constE (hconst : ∀ q E path₀, Ok q E → Ok (q.forConstant path₀) E) {t : Ty} {body : Expr}
    (ih : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok body) : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.constE t body) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  simp only [Expr.reflectOk] at ho
  exact Expr.MathMeaningAtIn.constE k.reading k.transport k.subst k.facts hs.1
    (fun path₀ => ih (q.forConstant path₀) [] _ [] R .other E path ηΓ hs.2 ho (k.forConstant hconst path₀))

/-! ## 式の列の前提 -/

/-- 式の列の有限支持は、列の各式の有限支持である。 -/
theorem Check.ExprsSupport.mem {q : Check.Input} : {es : Exprs} → Check.ExprsSupport q es →
    ∀ e ∈ es.reflectList, Check.ExprSupport q e
  | .nil, _, e, he => by simp [Exprs.reflectList] at he
  | .cons x rest, h, e, he => by
    simp only [Exprs.reflectList, List.mem_cons] at he
    rcases he with rfl | he
    · exact h.1
    · exact Check.ExprsSupport.mem h.2 e he

/-- 式の列の写しの断片の判定は、列の各式の判定（末尾でない位置）である。 -/
theorem Exprs.reflectOk_mem {Rf : ReflectEnv} : {es : Exprs} → es.reflectOk Rf = true →
    ∀ e ∈ es.reflectList, e.reflectOk Rf false = true
  | .nil, _, e, he => by simp [Exprs.reflectList] at he
  | .cons x rest, h, e, he => by
    simp only [Exprs.reflectOk, Bool.and_eq_true] at h
    simp only [Exprs.reflectList, List.mem_cons] at he
    rcases he with rfl | he
    · exact h.1
    · exact Exprs.reflectOk_mem h.2 e he

/-- 式の列の各式の不変条件から、列の各式の言明（末尾でない位置）を得る。 -/
theorem Expr.MathInv.mem_other {es : Exprs} (ih : ∀ e ∈ es.reflectList, Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) {q : Check.Input} {Δ : BuilderCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {E : ReflectTermEnv} {path : List Pred} {ηΓ : ObservationEnvModel}
    (hs : Check.ExprsSupport q es) (ho : es.reflectOk Rf = true) (k : MathBodyCtx Ok cons ι ts η Q q Γ Φ R E path ηΓ) :
    ∀ e ∈ es.reflectList, Expr.MathMeaningAtIn Obs cons ι ts η Q B e q rows Δ C Γ Φ R .other E path ηΓ :=
  fun e he => ih e he q Δ Γ Φ R .other E path ηΓ (Check.ExprsSupport.mem hs e he) (Exprs.reflectOk_mem ho e he) k

/-! ## 値を作る式の段

構成子の表の条件（`cons` が入力の構成子の表であることと、形成の入力の健全さ）は `Ok` から読む。欄の位置の値の条件は、全ての
式について成り立つ（`Expr.fieldValueCases_all`）。 -/

/-- 引数の無い構成子。 -/
theorem Expr.MathInv.nullCon (hcons : ∀ q E, Ok q E → cons = q.D.core.cons ∧ CheckFormation.Input.Sound q.formation q.D.core)
    {c : ConName} {us : List Ty} : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.nullCon c us) :=
  fun q _ _ _ _ _ E _ _ hs _ k =>
    Expr.MathMeaningAtIn.nullCon k.reading k.transport (hcons q E k.ok).1 hs k.subst k.facts

/-- 構成子の呼出し。 -/
theorem Expr.MathInv.conCall (hcons : ∀ q E, Ok q E → cons = q.D.core.cons ∧ CheckFormation.Input.Sound q.formation q.D.core)
    {c : ConName} {us : List Ty} {args : Exprs} (ih : ∀ e ∈ args.reflectList, Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.conCall c us args) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  simp only [Expr.reflectOk] at ho
  exact Expr.MathMeaningAtIn.conCall k.reading k.transport (hcons q E k.ok).1 (hcons q E k.ok).2 k.ctx hs k.subst k.facts
    (fun e _ => Expr.fieldValueCases_all k.subst k.locals e) (Expr.MathInv.mem_other ih hs.2 ho k)

/-- record の構成。 -/
theorem Expr.MathInv.record (hcons : ∀ q E, Ok q E → cons = q.D.core.cons ∧ CheckFormation.Input.Sound q.formation q.D.core)
    {c : ConName} {us : List Ty} {positions : List Nat} {args : Exprs} (ih : ∀ e ∈ args.reflectList, Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.record c us positions args) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  simp only [Expr.reflectOk] at ho
  exact Expr.MathMeaningAtIn.record k.reading k.transport (hcons q E k.ok).1 (hcons q E k.ok).2 k.ctx hs k.subst k.facts
    (fun e _ => Expr.fieldValueCases_all k.subst k.locals e) (Expr.MathInv.mem_other ih hs.2 ho k)

/-- リストのリテラル。 -/
theorem Expr.MathInv.list {a : Ty} {es : Exprs} (ih : ∀ e ∈ es.reflectList, Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.list a es) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  simp only [Expr.reflectOk] at ho
  exact Expr.MathMeaningAtIn.list k.reading k.transport k.ctx hs k.subst k.facts (Expr.MathInv.mem_other ih hs.2 ho k)

/-- record の更新の写しが読む構成子の表の前提（構成子の一意を求めない形）: 写しが構成子一つと読む data（`E.ctorsOf d = [c]`）
では、宣言の構成子 `c` の data は `d` で、写しの欄の型の列は宣言の欄の型の列で、欄の型は型変数の適用を頭に持たない。 -/
def ReflectTermEnv.RecordUpdateConAgree (cons : ConName → Option ConDecl) (E : ReflectTermEnv) : Prop :=
  ∀ c d m fields, E.conOf c = some (d, m, fields) → E.ctorsOf d = [c] →
    ∃ cd, cons c = some cd ∧ cd.data = d ∧ cd.args = fields ∧ ∀ f ∈ fields, f.NoTopApp

theorem ReflectTermEnv.RecordUpdateAgree.con {cons : ConName → Option ConDecl} {E : ReflectTermEnv}
    (h : E.RecordUpdateAgree cons) : E.RecordUpdateConAgree cons := fun c d m fields hc hd => by
  obtain ⟨cd, h1, h2, h3, h4, -⟩ := h c d m fields hc hd
  exact ⟨cd, h1, h2, h3, h4⟩

theorem ReflectTermEnv.RecordUpdateConAgree.push {cons : ConName → Option ConDecl} {E : ReflectTermEnv}
    (h : E.RecordUpdateConAgree cons) (t : Option Term) (a : Ty) : (E.push t a).RecordUpdateConAgree cons :=
  h

/-- 構成子の一意を一つの構成子 `c` について足すと、`c` の位置の record の更新の前提になる。 -/
theorem ReflectTermEnv.RecordUpdateConAgree.at {cons : ConName → Option ConDecl} {E : ReflectTermEnv} {q : Check.Input}
    {c : ConName} {cd : ConDecl} (h : E.RecordUpdateConAgree cons) (hcons : cons = q.D.core.cons)
    (huniq : ∀ c' cd', q.D.cons c' = some cd' → cd'.data = cd.data → c' = c) (hcd : cons c = some cd) :
    ∀ d m fields, E.conOf c = some (d, m, fields) → E.ctorsOf d = [c] →
      ∃ cd, cons c = some cd ∧ cd.data = d ∧ cd.args = fields ∧ (∀ f ∈ fields, f.NoTopApp) ∧
        ∀ c' cd', cons c' = some cd' → cd'.data = d → c' = c := by
  intro d m fields hc hd
  obtain ⟨cd', h1, h2, h3, h4⟩ := h c d m fields hc hd
  rw [hcd] at h1
  cases h1
  refine ⟨cd, hcd, h2, h3, h4, fun c' cd'' hc' hd' => huniq c' cd'' (by rw [hcons] at hc'; exact hc') ?_⟩
  rw [hd', h2]

/-- record の更新の写しの値の意味（一つの構成子 `c` について前提を置く形）: 写しの環境の構成子の表を `c` だけに絞った環境は
全ての構成子について前提を満たし、`c` の record の更新の写しは元の環境と同じである。 -/
theorem ReflectTermEnv.recordUpdate?_meaning_at {cons : ConName → Option ConDecl} {ι : SymbolModel}
    {η ηΓ : ObservationEnvModel} {ts : List Ty} {E : ReflectTermEnv} {c : ConName} {us : List Ty} {n : Nat}
    {positions : List Nat} {b : ReflectValue} {xs : List ReflectValue} {v : ReflectValue} {cd : ConDecl}
    (hag : ∀ d m fields, E.conOf c = some (d, m, fields) → E.ctorsOf d = [c] →
      ∃ cd, cons c = some cd ∧ cd.data = d ∧ cd.args = fields ∧ (∀ f ∈ fields, f.NoTopApp) ∧
        ∀ c' cd', cons c' = some cd' → cd'.data = d → c' = c)
    (hcd : cons c = some cd)
    (h : E.recordUpdate? c us n positions b xs = some v)
    (hb : MathMeaning cons ι ηΓ ((Ty.data cd.data us).subst ts []) (b.1.bind (Term.interpret ι η))) :
    v.2 ≠ ErasedTy.sort .boolean ∧ ∃ fs, b.1.bind (Term.interpret ι η) = some (.dataValue c fs) ∧
      ∃ slots, v.1 = some (.dataValue c slots) ∧
        interpretSlots ι η slots = recordUpdateFields n positions (xs.map fun x => x.1.bind (Term.interpret ι η)) fs := by
  let E' : ReflectTermEnv := { E with conOf := fun c' => if c' = c then E.conOf c' else none }
  have hE' : E'.conOf c = E.conOf c := by simp [E']
  have heq : E'.recordUpdate? c us n positions b xs = E.recordUpdate? c us n positions b xs := by
    have hcon : E'.con? c us = E.con? c us := by
      funext xs'
      unfold ReflectTermEnv.con?
      rw [hE']
      rfl
    unfold ReflectTermEnv.recordUpdate?
    rw [hE', hcon]
  have hag' : E'.RecordUpdateAgree cons := by
    intro c' d m fields hc' hct
    by_cases hcc : c' = c
    · subst hcc
      rw [hE'] at hc'
      exact hag d m fields hc' hct
    · have hn : E'.conOf c' = none := by simp [E', hcc]
      rw [hn] at hc'
      cases hc'
  exact ReflectTermEnv.recordUpdate?_meaning hag' hcd (heq ▸ h) hb

/-- record の更新の検査（`E_RecordUpdate`）が通れば、更新する構成子の data の宣言の構成子はその構成子だけである（網羅の判定）。 -/
theorem Check.checkExprAt_recordUpdate_singleCon {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {c : ConName} {us : List Ty} {n : Nat}
    {positions : List Nat} {base : Expr} {args : Exprs} {a : Ty} {ε : Eff} {hh : Check.Hints} {gb ga : Check.Guide}
    {cd : ConDecl} (hsound : CheckFormation.Input.Sound q.formation q.D.core)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.recordUpdate c us n positions base args) a ε
      (.node .E_RecordUpdate hh [gb, ga]) = true) (hcd : q.D.cons c = some cd) :
    ∀ c' cd', q.D.cons c' = some cd' → cd'.data = cd.data → c' = c := by
  rw [Check.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · rename_i cd0 hcd0
    rw [hcd] at hcd0
    cases hcd0
    split at hc
    · rename_i δ hδ
      simp only [Check.allChecks, Bool.and_eq_true, Bool.and_true, decide_eq_true_eq] at hc
      obtain ⟨-, -, -, -, -, -, -, -, hex, -⟩ := hc
      exact CheckPatterns.exhaustiveWithView_singleCon hsound.ctors hex
    · cases hc
  · cases hc

/-- record の更新の検査（`E_RecordUpdateRefined`）が通れば、更新する構成子の data の宣言の構成子はその構成子だけである。 -/
theorem Check.checkExprAt_recordUpdateRefined_singleCon {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx}
    {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {c : ConName}
    {us : List Ty} {n : Nat} {positions : List Nat} {base : Expr} {args : Exprs} {a : Ty} {ε : Eff} {hh : Check.Hints}
    {gb ga : Check.Guide} {cd : ConDecl} (hsound : CheckFormation.Input.Sound q.formation q.D.core)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.recordUpdate c us n positions base args) a ε
      (.node .E_RecordUpdateRefined hh [gb, ga]) = true) (hcd : q.D.cons c = some cd) :
    ∀ c' cd', q.D.cons c' = some cd' → cd'.data = cd.data → c' = c := by
  rw [Check.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · rename_i _ rd cd0 hrd hcd0
    rw [hcd] at hcd0
    cases hcd0
    split at hc
    · rename_i δ hδ
      simp only [Check.allChecks, Bool.and_eq_true, Bool.and_true, decide_eq_true_eq] at hc
      obtain ⟨-, -, -, -, -, -, -, -, hex, -, -⟩ := hc
      exact CheckPatterns.exhaustiveWithView_singleCon hsound.ctors hex
    · cases hc
  · cases hc

section
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}

set_option maxHeartbeats 4000000 in
/-- record の更新の言明（構成子の一意を写しの環境に求めない形）: 元の値の data の型の構成子が一つであることは、検査の網羅の判定
（`Check.checkExprAt_recordUpdate_singleCon`）から得る。ほかは `Expr.MathMeaningAtIn.recordUpdate` と同じく、元の値と書いた欄の式の言明から、
record の更新の式の言明を得る。写しの値は、書いた位置を書いた欄の値の項に、書かない位置を元の値の欄の読みにした構成子の
値の項であり（`ReflectTermEnv.recordUpdate?_meaning`）、その解釈は検査の型の意味を満たす
（`Check.checkExprAt_recordUpdate_math`・`Check.checkExprAt_recordUpdateRefined_math`）。 -/
theorem Expr.MathMeaningAtIn.recordUpdateCon {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {c : ConName} {us : List Ty} {n : Nat} {positions : List Nat}
    {base : Expr} {args : Exprs} {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx}
    {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : cons = q.D.core.cons)
    (hsound : CheckFormation.Input.Sound q.formation q.D.core)
    (hag : E.RecordUpdateConAgree cons)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ)
    (hes : Check.ExprSupport q (.recordUpdate c us n positions base args))
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ihb : Expr.MathMeaningAtIn Obs cons ι ts η Q B base q rows Δ C Γ Φ R .other E path ηΓ)
    (ih : ∀ e ∈ args.reflectList, Expr.MathMeaningAtIn Obs cons ι ts η Q B e q rows Δ C Γ Φ R .other E path ηΓ) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.recordUpdate c us n positions base args) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_recordUpdate B _ _ _ _ _ _)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  have hus : Ty.SupportList (· ∈ q.formation.atoms) us := hes.1
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨ob, hob, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨os, hos, hout⟩ := Option.bind_eq_some_iff.mp ho
  simp only [reflectOuts] at hout
  obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hout
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
  · rw [hgp] at hu
    subst hu
    rw [Check.checkExprAt.eq_def] at hc
    simp at hc
  · rw [hgp] at hn
    subst hn
    obtain ⟨gb, ga, rfl⟩ : ∃ gb ga, gs = [gb, ga] := by
      match gs, hl with
      | [gb, ga], _ => exact ⟨gb, ga, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    have hcov : Expr.reflectCoveredWith q base gb = true ∧ Exprs.reflectCoveredWith q args ga = true := by
      rcases hr' with rfl | rfl <;>
        simpa only [Expr.reflectCoveredWith, Bool.and_eq_true] using hcvr
    have hhs : hh.Support q.formation.atoms := by
      simp only [Check.Guide.Support] at hg
      exact hg.1
    have hgb : gb.Support q.formation.atoms := by
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      exact hg.2.1
    have hga : ga.Support q.formation.atoms := by
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      exact hg.2.2.1
    obtain ⟨cd, hcd, hcb, hty, hmean, huniq⟩ : ∃ cd, q.D.cons c = some cd ∧
        Check.checkExprAt q rows Δ C Γ Φ R .other (Check.child path' 0) base (Ty.data cd.data us) ε gb = true ∧
        Check.checkTypesAt q rows Δ C Γ Φ R (Check.child path' 1) args (hh.tys 0) ε ga = true ∧
        (∀ (fs os : List (Option Observation)) (ι' : SymbolModel) (η' : ObservationEnvModel) (xs : List (Option Term)),
          MathMeaning cons ι ηΓ ((Ty.data cd.data us).subst ts []) (some (.dataValue c fs)) →
          MathMeanings cons ι ηΓ ((hh.tys 0).map (·.subst ts [])) os →
          interpretSlots ι' η' xs = recordUpdateFields n positions os fs →
          MathMeaning cons ι ηΓ (a.subst ts []) ((Term.dataValue c xs).interpret ι' η')) ∧
        ∀ c' cd', q.D.cons c' = some cd' → cd'.data = cd.data → c' = c := by
      rcases hr' with rfl | rfl
      · obtain ⟨cd, h1, h2, h3, h4⟩ := Check.checkExprAt_recordUpdate_math hr hD hcons hsound hctx hhs hus ha hc hη hΦ
        exact ⟨cd, h1, h2, h3, h4, Check.checkExprAt_recordUpdate_singleCon hsound hc h1⟩
      · obtain ⟨cd, h1, h2, h3, h4⟩ := Check.checkExprAt_recordUpdateRefined_math hr hD hcons hsound hctx hhs hus ha hc
          hη hΦ
        exact ⟨cd, h1, h2, h3, h4, Check.checkExprAt_recordUpdateRefined_singleCon hsound hc h1⟩
    have hcd' : cons c = some cd := by rw [hcons]; exact hcd
    have hdts : (Ty.data cd.data us).Support (· ∈ q.formation.atoms) := by
      simp only [Ty.Support]
      exact hus
    simp only [reflectChild, List.getElem?_cons_zero, Option.getD_some, List.getElem?_cons_succ] at hob hos
    have hmb := ihb (Check.child path' 0) gb (Ty.data cd.data us) ε ob hdts hgb hcb hob
      (hObs.of_sub fun _ hm => List.mem_append_left _ hm) hcov.1
    have hall := Exprs.reflectCasesList?_types_mathMeaning args ih (Check.child path' 1) (hh.tys 0) ε ga os
      (Ty.SupportList.iff.mp (hhs.tys 0)) hga hty hos
      (fun o' ho' => hObs.of_sub fun _ hm => List.mem_append_right _ (List.mem_flatMap.mpr ⟨o', ho', hm⟩))
      hcov.2
    refine reflectCombine_meaning
      (Ms := MathMeaning cons ι ηΓ ((Ty.data cd.data us).subst ts []) ::
        (hh.tys 0).map fun a => MathMeaning cons ι ηΓ (a.subst ts []))
      (.cons hmb (ListForall₂.casesMeaning_map hall)) ?_ ?_ hcs
    · intro xs w hx hb
      rcases xs with _ | ⟨b, xs⟩
      · cases hb
      · exact ReflectTermEnv.recordUpdate?_callsAll (hx b (by simp)) (fun x hx' => hx x (by simp [hx'])) hb
    · intro xs w hx hb
      rcases xs with _ | ⟨b, xs⟩
      · cases hb
      cases hx with
      | cons hb0 hxs =>
      obtain ⟨hnb, fs, hfs, slots, hw, hsl⟩ := ReflectTermEnv.recordUpdate?_meaning_at (ReflectTermEnv.RecordUpdateConAgree.at hag hcons huniq hcd') hcd' hb
        (by exact hb0)
      have hms := MathMeanings.of_forall₂ hxs
      rw [hfs] at hb0
      refine ⟨?_, fun hbool => absurd (by simpa using hbool) hnb⟩
      rw [hw, Option.bind_some]
      exact hmean fs _ ι η slots hb0 hms hsl

end

/-- 写しの宣言の環境は、プログラムの構成子の表で record の更新の条件（構成子の一意を求めない形）を満たす: 変性の妥当性から、
構成子の欄の型は最上位の適用を持たない。 -/
theorem Program.reflectTermDecls_recordUpdateConAgree {p : Program} (hv : p.declarations.core.VarianceValid)
    (locals : List (Option Term × Ty)) : (p.reflectTermDecls locals).RecordUpdateConAgree p.cons := by
  intro c d m fields hcon _
  simp only [Program.reflectTermDecls] at hcon
  obtain ⟨cd, hcd, he⟩ := Option.map_eq_some_iff.mp hcon
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, -, rfl⟩ := he
  exact ⟨cd, hcd, rfl, rfl, varianceValid_cons_noTopApp hv hcd⟩

/-- 定義の写しの環境は、プログラムの構成子の表で record の更新の条件（構成子の一意を求めない形）を満たす。 -/
theorem Program.reflectTermEnv_recordUpdateConAgree {p : Program} (hv : p.declarations.core.VarianceValid) (d : Def) :
    (p.reflectTermEnv d).RecordUpdateConAgree p.cons :=
  Program.reflectTermDecls_recordUpdateConAgree hv (ReflectTermEnv.paramLocals d.params)

/-- record の更新。写しの環境の record の更新の一致（`ReflectTermEnv.RecordUpdateAgree`）は `Ok` から読む。 -/
theorem Expr.MathInv.recordUpdate
    (hcons : ∀ q E, Ok q E → cons = q.D.core.cons ∧ CheckFormation.Input.Sound q.formation q.D.core)
    (hru : ∀ q E, Ok q E → E.RecordUpdateAgree cons) {c : ConName} {us : List Ty} {n : Nat} {positions : List Nat}
    {base : Expr} {args : Exprs} (ihb : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok base) (ih : ∀ e ∈ args.reflectList, Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.recordUpdate c us n positions base args) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  simp only [Expr.reflectOk, Bool.and_eq_true] at ho
  exact Expr.MathMeaningAtIn.recordUpdate k.reading k.transport (hcons q E k.ok).1 (hcons q E k.ok).2 (hru q E k.ok) k.ctx
    hs k.subst k.facts (ihb q Δ Γ Φ R .other E path ηΓ hs.2.1 ho.1 k) (Expr.MathInv.mem_other ih hs.2.2 ho.2 k)

/-- record の更新（構成子の一意を写しの環境に求めない形）。写しの環境の record の更新の一致
（`ReflectTermEnv.RecordUpdateConAgree`）は `Ok` から読む。 -/
theorem Expr.MathInv.recordUpdateCon
    (hcons : ∀ q E, Ok q E → cons = q.D.core.cons ∧ CheckFormation.Input.Sound q.formation q.D.core)
    (hru : ∀ q E, Ok q E → E.RecordUpdateConAgree cons) {c : ConName} {us : List Ty} {n : Nat} {positions : List Nat}
    {base : Expr} {args : Exprs} (ihb : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok base) (ih : ∀ e ∈ args.reflectList, Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.recordUpdate c us n positions base args) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  simp only [Expr.reflectOk, Bool.and_eq_true] at ho
  exact Expr.MathMeaningAtIn.recordUpdateCon k.reading k.transport (hcons q E k.ok).1 (hcons q E k.ok).2 (hru q E k.ok) k.ctx
    hs k.subst k.facts (ihb q Δ Γ Φ R .other E path ηΓ hs.2.1 ho.1 k) (Expr.MathInv.mem_other ih hs.2.2 ho.2 k)

/-! ## 照合の段

構成子の表の条件と、写しの入力のパターンの宣言の一致（`ReflectPatternDeclsAgree`）は `Ok` から読む。 -/

/-- 局所を積んでも `Ok` が保たれれば、局所の列を積んでも保たれる。 -/
theorem MathBodyCtx.okPushAll (hpush : ∀ q E te t, Ok q E → Ok q (E.push te t)) {q : Check.Input} :
    ∀ {E : ReflectTermEnv} (bs : List (Option Term × Ty)), Ok q E → Ok q (E.pushAll bs)
  | _, [], h => h
  | _, (te, t) :: bs, h => MathBodyCtx.okPushAll hpush bs (hpush q _ te t h)

/-- 束縛の型の列を足した文脈の前提: 腕が束縛の文脈で与える条件と、束縛の型の列を足した文脈の有限支持から組む。 -/
theorem MathBodyCtx.pushAll {q : Check.Input} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {E : ReflectTermEnv}
    {path : List Pred} {ηΓ : ObservationEnvModel} (k : MathBodyCtx Ok cons ι ts η Q q Γ Φ R E path ηΓ)
    (hpush : ∀ q E te t, Ok q E → Ok q (E.push te t)) {δ : List Ty} {bs : List (Option Term × Ty)} {Φ' path₁ : List Pred}
    {ηΓ' : ObservationEnvModel} (hctx : CheckFormation.CtxSupport q.formation.atoms (bindParams Γ δ))
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ' (bindParams Γ δ)) (hΦ : ∀ x ∈ Φ', x.interpret ι ηΓ' = true)
    (hL : (E.pushAll bs).MathLocals ι η ηΓ' (bindParams Γ δ)) (hQ : (E.pushAll bs).LocalsCallsAll ι η Q path₁)
    (hp : ∀ x ∈ path₁, x.interpret ι η = true) :
    MathBodyCtx Ok cons ι ts η Q q (bindParams Γ δ) Φ' (R.map (Ty.shiftV δ.length 0)) (E.pushAll bs) path₁ ηΓ' where
  ok := MathBodyCtx.okPushAll hpush bs k.ok
  reading := k.reading
  transport := k.transport
  ctx := hctx
  ret := by
    intro r hr
    obtain ⟨r0, hr0, rfl⟩ := Option.map_eq_some_iff.mp hr
    exact (Ty.support_shiftV_iff _ r0 _ 0).mpr (k.ret r0 hr0)
  subst := hη
  facts := hΦ
  locals := hL
  calls := hQ
  path := hp

/-- `match` の式。型パラメータが値の kind であること（`hCv`）と、構成子の欄の型が読めること（`hread`）を置く。 -/
theorem Expr.MathInv.matchE
    (hcons : ∀ q E, Ok q E → cons = q.D.core.cons ∧ CheckFormation.Input.Sound q.formation q.D.core)
    (hDp : ∀ q E, Ok q E → ReflectPatternDeclsAgree q B) (hread : ConsFieldsReadable cons) (hCv : ∀ x ∈ C, x.kind = .value)
    (hpush : ∀ q E te t, Ok q E → Ok q (E.push te t)) {b : Ty} {s : Expr} {arms : Arms} (ihs : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok s)
    (iha : Arms.MathInv Obs cons ι ts η Q B rows C Rf Ok arms) : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.matchE b s arms) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  simp only [Expr.reflectOk, Bool.and_eq_true] at ho
  exact Expr.MathMeaningAtIn.matchE_ofCtx k.reading k.transport (hcons q E k.ok).1 hread (hcons q E k.ok).2
    (hDp q E k.ok) hs.1 hCv k.subst k.facts k.locals k.calls k.path (ihs q Δ Γ Φ R .other E path ηΓ hs.2.1 ho.1 k)
    (fun T path₁ st ηΓ' hT hη hL hQ hp hroot hsC =>
      iha q _ _ _ _ p _ _ _ _ hs.2.2 ho.2
        { ok := hpush q E st T k.ok, reading := k.reading, transport := k.transport,
          ctx := CheckFormation.CtxSupport.extend k.ctx hT,
          ret := MathBodyCtx.retShiftV k.ret 1,
          subst := hη, facts := fun _ h => by simp at h, locals := hL, calls := hQ, path := hp } hroot hsC)

/-- 空の腕の列。 -/
theorem Arms.MathInv.nil : Arms.MathInv Obs cons ι ts η Q B rows C Rf Ok .nil :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Arms.MathMeaningAtIn.nil

/-- guard の無い腕。 -/
theorem Arms.MathInv.consPlain
    (hcons : ∀ q E, Ok q E → cons = q.D.core.cons ∧ CheckFormation.Input.Sound q.formation q.D.core)
    (hDp : ∀ q E, Ok q E → ReflectPatternDeclsAgree q B) (hpush : ∀ q E te t, Ok q E → Ok q (E.push te t))
    {alts : List Alternative} {body : Block} {rest : Arms} (ihb : Block.MathInv Obs cons ι ts η Q B rows C Rf Ok body) (ihr : Arms.MathInv Obs cons ι ts η Q B rows C Rf Ok rest) :
    Arms.MathInv Obs cons ι ts η Q B rows C Rf Ok (.cons alts none body rest) := by
  intro q Δ Γ Φ R p E path s ηΓ hs ho k hroot hsC
  simp only [Arms.reflectOk, Bool.and_eq_true] at ho
  exact Arms.MathMeaningAtIn.consPlain (hcons q E k.ok).1 (hDp q E k.ok) (hcons q E k.ok).2 k.ctx k.subst k.locals
    k.calls k.path hroot hsC
    (fun _ _ _ _ hctx hη hΦ hL hQ hp => ihb q _ _ _ _ p _ _ _ hs.2.1 ho.1 (k.pushAll hpush hctx hη hΦ hL hQ hp))
    (fun _ => ihr q Δ Γ _ R p E path s ηΓ hs.2.2 ho.2 k hroot hsC)

/-- guard を持つ腕。guard は、継続を隠した文脈で、戻りの型を持たない末尾でない位置で検査する。 -/
theorem Arms.MathInv.consGuarded
    (hcons : ∀ q E, Ok q E → cons = q.D.core.cons ∧ CheckFormation.Input.Sound q.formation q.D.core)
    (hDp : ∀ q E, Ok q E → ReflectPatternDeclsAgree q B) (hpush : ∀ q E te t, Ok q E → Ok q (E.push te t))
    {alts : List Alternative} {guard : Expr} {body : Block} {rest : Arms} (ihg : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok guard) (ihb : Block.MathInv Obs cons ι ts η Q B rows C Rf Ok body)
    (ihr : Arms.MathInv Obs cons ι ts η Q B rows C Rf Ok rest) : Arms.MathInv Obs cons ι ts η Q B rows C Rf Ok (.cons alts (some guard) body rest) := by
  intro q Δ Γ Φ R p E path s ηΓ hs ho k hroot hsC
  simp only [Arms.reflectOk, Bool.and_eq_true] at ho
  exact Arms.MathMeaningAtIn.consGuarded (hcons q E k.ok).1 (hDp q E k.ok) (hcons q E k.ok).2 k.ctx k.subst k.locals
    k.calls k.path hroot hsC
    (fun _ _ _ _ hctx hη hΦ hL hQ hp =>
      ihg q _ _ _ none .other _ _ _ hs.1 ho.1.1
        { ok := MathBodyCtx.okPushAll hpush _ k.ok, reading := k.reading, transport := k.transport,
          ctx := CheckFormation.CtxSupport.hideConts hctx, ret := MathBodyCtx.retNone,
          subst := ObservationEnvModel.MathCtxSubst.hideConts hη, facts := hΦ,
          locals := ReflectTermEnv.MathLocals.hideConts hL, calls := hQ, path := hp })
    (fun _ _ _ _ hctx hη hΦ hL hQ hp => ihb q _ _ _ _ p _ _ _ hs.2.1 ho.1.2 (k.pushAll hpush hctx hη hΦ hL hQ hp))
    (fun _ => ihr q Δ Γ _ R p E path s ηΓ hs.2.2 ho.2 k hroot hsC)

/-! ## ブロックの段 -/

/-- 空のブロック。 -/
theorem Block.MathInv.empty : Block.MathInv Obs cons ι ts η Q B rows C Rf Ok .empty :=
  fun _ _ _ _ _ _ _ _ _ _ _ k => Block.MathMeaningAtIn.empty k.reading k.transport k.subst k.facts

/-- 最後の式。 -/
theorem Block.MathInv.last {e : Expr} (ih : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) : Block.MathInv Obs cons ι ts η Q B rows C Rf Ok (.last e) :=
  fun q Δ Γ Φ R p E path ηΓ hs ho k =>
    Block.MathMeaningAtIn.last k.reading k.transport k.subst k.facts (ih q Δ Γ Φ R p E path ηΓ hs ho k)

/-- 値を捨てる最後の式。 -/
theorem Block.MathInv.lastDiscard {e : Expr} (ih : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) : Block.MathInv Obs cons ι ts η Q B rows C Rf Ok (.lastDiscard e) :=
  fun q Δ Γ Φ R _ E path ηΓ hs ho k =>
    Block.MathMeaningAtIn.lastDiscard k.reading k.transport k.subst k.facts (ih q Δ Γ Φ R .other E path ηΓ hs ho k)

/-- 束縛で終わるブロック。 -/
theorem Block.MathInv.lastBind {bk : BindKind} {t : Ty} {e : Expr} (ih : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) : Block.MathInv Obs cons ι ts η Q B rows C Rf Ok (.lastBind bk t e) :=
  fun q Δ Γ Φ R _ E path ηΓ hs ho k =>
    Block.MathMeaningAtIn.lastBind k.reading k.transport k.subst k.facts hs.1 (ih q Δ Γ Φ R .other E path ηΓ hs.2 ho k)

/-- 値を捨てる式に続くブロック。 -/
theorem Block.MathInv.discard {e : Expr} {rest : Block} (ihr : Block.MathInv Obs cons ι ts η Q B rows C Rf Ok rest) : Block.MathInv Obs cons ι ts η Q B rows C Rf Ok (.discard e rest) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  simp only [Block.reflectOk, Bool.and_eq_true] at ho
  exact Block.MathMeaningAtIn.discard k.reading k.transport k.subst k.facts (ihr q Δ Γ Φ R p E path ηΓ hs.2 ho.2 k)

/-- 式の文に続くブロック。 -/
theorem Block.MathInv.seq {e : Expr} {rest : Block} (ihe : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) (ihr : Block.MathInv Obs cons ι ts η Q B rows C Rf Ok rest) : Block.MathInv Obs cons ι ts η Q B rows C Rf Ok (.seq e rest) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  simp only [Block.reflectOk, Bool.and_eq_true] at ho
  exact Block.MathMeaningAtIn.seq k.reading k.transport k.subst k.facts (ihe q Δ Γ Φ R .other E path ηΓ hs.1 ho.1 k)
    (fun _ hΦ' => ihr q Δ Γ _ R p E path ηΓ hs.2 ho.2 (k.withFacts hΦ' k.path))

/-- 束縛に続くブロック: 続きのブロックの不変条件を、局所を一つ積んだ文脈で当てる。 -/
theorem Block.MathInv.bind (hpush : ∀ q E te t, Ok q E → Ok q (E.push te t)) {bk : BindKind} {t : Ty} {e : Expr}
    {rest : Block} (ihe : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) (ihr : Block.MathInv Obs cons ι ts η Q B rows C Rf Ok rest) : Block.MathInv Obs cons ι ts η Q B rows C Rf Ok (.bind bk t e rest) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  simp only [Block.reflectOk, Bool.and_eq_true] at ho
  exact Block.MathMeaningAtIn.bind k.reading k.transport k.subst k.facts k.locals k.calls k.path hs.1
    (ihe q Δ Γ Φ R .other E path ηΓ hs.2.1 ho.1 k)
    (fun _ _ hη hΦ hL hQ hp => ihr q _ _ _ _ p _ _ _ hs.2.2 ho.2 (k.push hpush hs.1 hη hΦ hL hQ hp))


/-- パターンの束縛に続くブロック: 束縛の型の列の有限支持は、パターンの型付け（`CheckPatterns.surfacePatTy_support`）から得る。 -/
theorem Block.MathInv.bindPat
    (hcons : ∀ q E, Ok q E → cons = q.D.core.cons ∧ CheckFormation.Input.Sound q.formation q.D.core)
    (hDp : ∀ q E, Ok q E → ReflectPatternDeclsAgree q B) (hread : ConsFieldsReadable cons) (hCv : ∀ x ∈ C, x.kind = .value)
    (hpush : ∀ q E te t, Ok q E → Ok q (E.push te t)) {x : BindKind} {pat : Pattern} {t : Ty} {e : Expr}
    {rest : Block} (ihe : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) (ihr : Block.MathInv Obs cons ι ts η Q B rows C Rf Ok rest) : Block.MathInv Obs cons ι ts η Q B rows C Rf Ok (.bindPat x pat t e rest) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  simp only [Block.reflectOk, Bool.and_eq_true] at ho
  exact Block.MathMeaningAtIn.bindPat_ofCtx k.reading k.transport (hcons q E k.ok).1 hread (hcons q E k.ok).2
    (hDp q E k.ok) hs.1 hCv k.subst k.facts k.locals k.calls k.path (ihe q Δ Γ Φ R .other E path ηΓ hs.2.1 ho.1 k)
    (fun δ hδ _ _ hη hΦ hL hQ hp => ihr q _ _ _ _ p _ _ _ hs.2.2 ho.2
      (k.pushAll hpush (CheckFormation.CtxSupport.bindParams k.ctx (Ty.SupportList.iff.mp
        (CheckPatterns.surfacePatTy_support (hcons q E k.ok).2 hs.1 hδ))) hη hΦ hL hQ hp))

/-- パターンで終わるブロック。 -/
theorem Block.MathInv.lastPat
    (hcons : ∀ q E, Ok q E → cons = q.D.core.cons ∧ CheckFormation.Input.Sound q.formation q.D.core)
    (hDp : ∀ q E, Ok q E → ReflectPatternDeclsAgree q B) (hread : ConsFieldsReadable cons) (hCv : ∀ x ∈ C, x.kind = .value)
    {x : BindKind} {pat : Pattern} {t : Ty} {e : Expr} (ihe : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) : Block.MathInv Obs cons ι ts η Q B rows C Rf Ok (.lastPat x pat t e) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  simp only [Block.reflectOk] at ho
  exact Block.MathMeaningAtIn.lastPat_ofCtx k.reading k.transport (hcons q E k.ok).1 hread (hcons q E k.ok).2
    (hDp q E k.ok) hs.1 hCv k.subst k.facts (ihe q Δ Γ Φ R .other E path ηΓ hs.2 ho k)

end

/-! ## 一つの引数の呼出しの段

呼ばれる側の分類（判定の関数・幅を広げる変換・組込みの関数）と、それぞれの腕が置く入力の事実は仮定に置く。入力と写しの環境の
事実は `Ok` から読む。引数が値の引数（`Expr.argValueOf?`）を持つかで、値の腕と評価する腕に分ける。 -/

/-- 一つの引数の呼出しの式の引数の有限支持と写しの断片の判定。 -/
theorem Expr.call1_arg {q : Check.Input} {Rf : ReflectEnv} {f : FunName} {ts' : List Ty} {es : List Eff}
    {xs : List RangeIx} {labels : List (Option String)} {e : Expr} {tail : Bool}
    (hs : Check.ExprSupport q (.call (.funName f ts' es xs) labels [0] (.cons e .nil)))
    (ho : (Expr.call (.funName f ts' es xs) labels [0] (.cons e .nil)).reflectOk Rf tail = true) :
    Check.ExprSupport q e ∧ e.reflectOk Rf false = true := by
  refine ⟨Check.ExprsSupport.mem (Check.ExprSupport.callFunName_inputs hs).2.2.2 e (by simp [Exprs.reflectList]), ?_⟩
  simp only [Expr.reflectOk, Bool.and_eq_true] at ho
  exact Exprs.reflectOk_mem ho.2 e (by simp [Exprs.reflectList])

/-- 一つの引数の判定の関数の呼出し。 -/
theorem Expr.MathInv.callTester1 {Renv : ReflectEnv} (hagree : ∀ q E, Ok q E → ReflectInputsAgree q B E Renv)
    {f : FunName} {c : ConName} {ts' : List Ty} {es : List Eff} {xs : List RangeIx} {labels : List (Option String)}
    {e : Expr} (htest : B.testerOf f = some c) (ih : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.call (.funName f ts' es xs) labels [0] (.cons e .nil)) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  obtain ⟨hse, hoe⟩ := Expr.call1_arg hs ho
  cases hev : e.argValueOf? with
  | none =>
    exact Expr.MathMeaningAtIn.callTester1 k.reading k.transport (hagree q E k.ok) htest hev k.subst k.facts
      (ih q Δ Γ Φ R .other E path ηΓ hse hoe k)
  | some v =>
    exact Expr.MathMeaningAtIn.callTester1Value k.reading k.transport (hagree q E k.ok) htest hev k.subst k.facts
      k.locals k.calls k.path

/-- 一つの引数の幅を広げる変換の呼出し。 -/
theorem Expr.MathInv.callWiden1 {f : FunName} (hwd : ∀ q E, Ok q E → ∀ fd, q.D.funs f = some fd → reflectWidenDeclOk fd = true)
    (htest : B.testerOf f = none) (hsig : ∀ q E, Ok q E → E.sigOf f = none)
    (hacc : ∀ q E, Ok q E → E.accessorOf f = none) {ts' : List Ty} {es : List Eff} {xs : List RangeIx}
    {labels : List (Option String)} {e : Expr} (ih : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.call (.funName f ts' es xs) labels [0] (.cons e .nil)) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  obtain ⟨hse, hoe⟩ := Expr.call1_arg hs ho
  cases hev : e.argValueOf? with
  | none =>
    exact Expr.MathMeaningAtIn.callWiden1 k.reading k.transport (hwd q E k.ok) htest (hsig q E k.ok) (hacc q E k.ok)
      hev k.ctx k.subst k.facts (ih q Δ Γ Φ R .other E path ηΓ hse hoe k)
  | some v =>
    exact Expr.MathMeaningAtIn.callWiden1Value k.reading k.transport (hwd q E k.ok) htest (hsig q E k.ok)
      (hacc q E k.ok) hev k.subst k.facts k.locals k.calls k.path

/-- 一つの引数の組込みの関数の呼出し（結果の種が決まった関数）。 -/
theorem Expr.MathInv.callPrim1 (hpa : ∀ q E, Ok q E → ReflectPrimRetAgree q.B) {b : PrimName} {s : «Sort»}
    (hslot : reflectPrimResultSlot b = some (.fixed s)) (hlen : (reflectPrimParamSorts b).length = 1)
    {ts' : List Ty} {es : List Eff} {xs : List RangeIx} {labels : List (Option String)} {e : Expr}
    (ih : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.call (.primName b ts' es xs) labels [0] (.cons e .nil)) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  have hse : Check.ExprSupport q e := by
    simp only [Check.ExprSupport] at hs
    exact hs.2.1
  have hoe : e.reflectOk Rf false = true := by
    simp only [Expr.reflectOk, Bool.and_eq_true] at ho
    split at ho
    · simp only [Exprs.reflectOkExcept, Bool.and_eq_true, Bool.or_eq_true] at ho
      simpa using ho.2.1
    · simp only [Exprs.reflectOk, Bool.and_eq_true] at ho
      exact ho.2.1
  cases hev : e.argValueOf? with
  | none =>
    exact Expr.MathMeaningAtIn.callPrim1 k.reading k.transport (hpa q E k.ok) hslot hlen hev k.ctx k.subst k.facts
      (ih q Δ Γ Φ R .other E path ηΓ hse hoe k)
  | some v =>
    exact Expr.MathMeaningAtIn.callPrim1Value k.reading k.transport (hpa q E k.ok) hslot hlen hev k.subst k.facts
      k.locals k.calls k.path

/-- `String.charactersIn` の呼出し。値の引数を持たない引数があれば評価する腕、全ての引数が値の引数を持てば値の腕を取る。
写しの断片の判定（`reflectPrimArgsOk`）が引数の数を三つに決める。 -/
theorem Expr.MathInv.callCharactersIn (hpa : ∀ q E, Ok q E → ReflectPrimRetAgree q.B) {ts' : List Ty}
    {es : List Eff} {xs : List RangeIx} {labels : List (Option String)} {positions : List Nat} {args : Exprs}
    (ih : ∀ e ∈ args.reflectList, Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok
      (.call (.primName "String.charactersIn" ts' es xs) labels positions args) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  have hok : reflectPrimArgsOk "String.charactersIn" positions args.reflectList = true ∧
      args.reflectOk Rf = true := by
    simp only [Expr.reflectOk, Bool.and_eq_true] at ho
    exact ⟨ho.1.2, by simpa using ho.2⟩
  by_cases hmix : ∃ e ∈ args.reflectList, e.argValueOf? = none
  · exact Expr.MathMeaningAtIn.callCharactersInDirect k.reading k.transport (hpa q E k.ok) hmix k.subst k.facts
      k.calls k.path (fun e he _ => Expr.MathInv.mem_other ih hs.2 hok.2 k e he)
  · have hall : ∀ e ∈ args.reflectList, ∃ v, e.argValueOf? = some v := by
      intro e he
      cases hv : e.argValueOf? with
      | none => exact absurd ⟨e, he, hv⟩ hmix
      | some v => exact ⟨v, rfl⟩
    have hlen : args.reflectList.length = 3 := by
      have h1 := hok.1
      unfold reflectPrimArgsOk at h1
      simp only [beq_self_eq_true, ↓reduceIte] at h1
      split at h1
      · rename_i o ho3
        exact reflectArgsInOrder_args_length ho3
      · cases h1
    match args, hlen, hall with
    | .cons e1 (.cons e2 (.cons e3 .nil)), _, hall =>
      obtain ⟨v1, hv1⟩ := hall e1 (by simp [Exprs.reflectList])
      obtain ⟨v2, hv2⟩ := hall e2 (by simp [Exprs.reflectList])
      obtain ⟨v3, hv3⟩ := hall e3 (by simp [Exprs.reflectList])
      exact Expr.MathMeaningAtIn.callCharactersInValues k.reading k.transport (hpa q E k.ok) hv1 hv2 hv3 k.subst
        k.facts k.locals k.calls k.path

/-! ## パイプの段

左辺は末尾でない位置で読む。右辺の分類と腕が置く入力の事実は、一つの引数の呼出しと同じく仮定に置き、`Ok` から読む。 -/

/-- 右辺が判定の関数の名前のパイプ。 -/
theorem Expr.MathInv.pipeTester {Renv : ReflectEnv} (hagree : ∀ q E, Ok q E → ReflectInputsAgree q B E Renv)
    {f : FunName} {c : ConName} {ts' : List Ty} {es : List Eff} {xs : List RangeIx} {l : Expr}
    (htest : B.testerOf f = some c) (ih : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok l) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.pipe l (.funName f ts' es xs)) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  simp only [Expr.reflectOk, Bool.and_eq_true] at ho
  exact Expr.MathMeaningAtIn.pipeTester k.reading k.transport (hagree q E k.ok) htest k.subst k.facts
    (ih q Δ Γ Φ R .other E path ηΓ hs.1 ho.2 k)

/-- 右辺が幅を広げる変換の名前のパイプ。 -/
theorem Expr.MathInv.pipeWiden {f : FunName} (hwd : ∀ q E, Ok q E → ∀ fd, q.D.funs f = some fd → reflectWidenDeclOk fd = true)
    (htest : B.testerOf f = none) (hsig : ∀ q E, Ok q E → E.sigOf f = none)
    (hacc : ∀ q E, Ok q E → E.accessorOf f = none) {ts' : List Ty} {es : List Eff} {xs : List RangeIx} {l : Expr}
    (ih : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok l) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.pipe l (.funName f ts' es xs)) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  simp only [Expr.reflectOk, Bool.and_eq_true] at ho
  exact Expr.MathMeaningAtIn.pipeWiden k.reading k.transport (hwd q E k.ok) htest (hsig q E k.ok) (hacc q E k.ok)
    k.ctx k.subst k.facts (ih q Δ Γ Φ R .other E path ηΓ hs.1 ho.2 k)

/-- 右辺が結果の種が決まった組込みの関数の名前のパイプ。 -/
theorem Expr.MathInv.pipePrim (hpa : ∀ q E, Ok q E → ReflectPrimRetAgree q.B) {b : PrimName} {s : «Sort»}
    (hslot : reflectPrimResultSlot b = some (.fixed s)) (hlen : (reflectPrimParamSorts b).length = 1)
    {ts' : List Ty} {es : List Eff} {xs : List RangeIx} {l : Expr} (ih : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok l) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.pipe l (.primName b ts' es xs)) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  simp only [Expr.reflectOk, Bool.and_eq_true] at ho
  exact Expr.MathMeaningAtIn.pipePrim k.reading k.transport (hpa q E k.ok) hslot hlen k.ctx k.subst k.facts
    (ih q Δ Γ Φ R .other E path ηΓ hs.1 ho.2 k)

/-- 右辺が構成子の値のパイプ。 -/
theorem Expr.MathInv.pipeConValue (hcons : ∀ q E, Ok q E → cons = q.D.core.cons ∧ CheckFormation.Input.Sound q.formation q.D.core)
    {l : Expr} {c : ConName} {us : List Ty} {names : List String} {ps : List Ty}
    (ih : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok l) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.pipe l (.conValue c us names ps)) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  simp only [Expr.reflectOk] at ho
  exact Expr.MathMeaningAtIn.pipeConValue k.reading k.transport (hcons q E k.ok).1 (hcons q E k.ok).2 k.ctx hs k.subst
    k.facts (ih q Δ Γ Φ R .other E path ηΓ hs.1 ho k)

/-- 右辺が構成子の呼出しのパイプ。 -/
theorem Expr.MathInv.pipeConCall (hcons : ∀ q E, Ok q E → cons = q.D.core.cons ∧ CheckFormation.Input.Sound q.formation q.D.core)
    {l : Expr} {c : ConName} {us : List Ty} {args : Exprs} (ihl : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok l)
    (ih : ∀ e ∈ args.reflectList, Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.pipe l (.conCall c us args)) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  simp only [Expr.reflectOk, Bool.and_eq_true] at ho
  exact Expr.MathMeaningAtIn.pipeConCall k.reading k.transport (hcons q E k.ok).1 (hcons q E k.ok).2 k.ctx hs k.subst
    k.facts (ihl q Δ Γ Φ R .other E path ηΓ hs.1 ho.1 k) (Expr.MathInv.mem_other ih hs.2.2 ho.2 k)

/-- 右辺が引数の無い判定の関数の呼出しのパイプ。 -/
theorem Expr.MathInv.pipeCallTester {Renv : ReflectEnv} (hagree : ∀ q E, Ok q E → ReflectInputsAgree q B E Renv)
    {f : FunName} {c : ConName} {ts' : List Ty} {es : List Eff} {xs : List RangeIx} {l : Expr}
    {labels : List (Option String)} (htest : B.testerOf f = some c) (ih : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok l) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.pipe l (.call (.funName f ts' es xs) labels [] .nil)) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  simp only [Expr.reflectOk, Bool.and_eq_true] at ho
  exact Expr.MathMeaningAtIn.pipeCallTester k.reading k.transport (hagree q E k.ok) htest k.subst k.facts
    (ih q Δ Γ Φ R .other E path ηΓ hs.1 ho.1.2 k)

/-- 右辺が引数の無い幅を広げる変換の呼出しのパイプ。 -/
theorem Expr.MathInv.pipeCallWiden {f : FunName}
    (hwd : ∀ q E, Ok q E → ∀ fd, q.D.funs f = some fd → reflectWidenDeclOk fd = true)
    (htest : B.testerOf f = none) (hsig : ∀ q E, Ok q E → E.sigOf f = none)
    (hacc : ∀ q E, Ok q E → E.accessorOf f = none) {ts' : List Ty} {es : List Eff} {xs : List RangeIx} {l : Expr}
    {labels : List (Option String)} (ih : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok l) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.pipe l (.call (.funName f ts' es xs) labels [] .nil)) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  simp only [Expr.reflectOk, Bool.and_eq_true] at ho
  exact Expr.MathMeaningAtIn.pipeCallWiden k.reading k.transport (hwd q E k.ok) htest (hsig q E k.ok) (hacc q E k.ok)
    k.ctx k.subst k.facts (ih q Δ Γ Φ R .other E path ηΓ hs.1 ho.1.2 k)

/-- 右辺が引数の無い組込みの関数の呼出しのパイプ（結果の種が決まった関数）。 -/
theorem Expr.MathInv.pipeCallPrim (hpa : ∀ q E, Ok q E → ReflectPrimRetAgree q.B) {b : PrimName} {s : «Sort»}
    (hslot : reflectPrimResultSlot b = some (.fixed s)) (hlen : (reflectPrimParamSorts b).length = 1)
    {ts' : List Ty} {es : List Eff} {xs : List RangeIx} {l : Expr} {labels : List (Option String)}
    (ih : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok l) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.pipe l (.call (.primName b ts' es xs) labels [] .nil)) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  have hol : l.reflectOk Rf false = true := by
    simp only [Expr.reflectOk, Bool.and_eq_true] at ho
    exact ho.1.2
  exact Expr.MathMeaningAtIn.pipeCallPrim k.reading k.transport (hpa q E k.ok) hslot hlen k.ctx k.subst k.facts
    (ih q Δ Γ Φ R .other E path ηΓ hs.1 hol k)

/-- 右辺が `String.charactersIn` の呼出しのパイプ。 -/
theorem Expr.MathInv.pipeCallCharactersIn (hpa : ∀ q E, Ok q E → ReflectPrimRetAgree q.B) {ts' : List Ty}
    {es : List Eff} {xs : List RangeIx} {l : Expr} {labels : List (Option String)} {positions : List Nat} {args : Exprs}
    (ihl : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok l)
    (ih : ∀ e ∈ args.reflectList, Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok
      (.pipe l (.call (.primName "String.charactersIn" ts' es xs) labels positions args)) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  have ho' : (l.reflectOk Rf false = true) ∧ args.reflectOk Rf = true := by
    simp only [Expr.reflectOk, Bool.and_eq_true] at ho
    refine ⟨ho.1.2, ?_⟩
    simpa using ho.2
  exact Expr.MathMeaningAtIn.pipeCallCharactersIn k.reading k.transport (hpa q E k.ok) k.subst k.facts
    (ihl q Δ Γ Φ R .other E path ηΓ hs.1 ho'.1 k) (Expr.MathInv.mem_other ih hs.2.2 ho'.2 k)

/-! ## 閉じた経路の入口の前提の出どころ -/

/-- 網羅の判定の一覧の辿り: 一覧の `k` 番から辿る判定が通れば、一覧の `j` 番の名前の定義で `reflect` を持つものは、位置
`[0] ++ [k + j]` で網羅の判定に通る。 -/
theorem reflectCoverageNamed_get {q : Check.Input} {p : Program} :
    ∀ (ns : List FunName) (k j : Nat) {f : FunName} {d : Def}, reflectCoverageNamed q p ns k = true →
      ns[j]? = some f → p.defs f = some d → d.reflect.isSome = true →
      d.reflectCoverageOk {q with D := q.D.withView (p.functionViews f), proofSteps := q.functionSteps f}
        ([0] ++ [k + j]) = true
  | [], _, _, _, _, _, hj, _, _ => by simp at hj
  | n :: ns, k, 0, f, d, h, hj, hd, hr => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
    subst hj
    simp only [reflectCoverageNamed, hd, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    rcases h.1 with h1 | h1
    · rw [h1] at hr; cases hr
    · simpa using h1
  | n :: ns, k, j + 1, f, d, h, hj, hd, hr => by
    simp only [List.getElem?_cons_succ] at hj
    simp only [reflectCoverageNamed, Bool.and_eq_true] at h
    have h2 := reflectCoverageNamed_get ns (k + 1) j h.2 hj hd hr
    rwa [show k + 1 + j = k + (j + 1) by omega] at h2

/-- 表の行を持つ関数の定義は `reflect` を持ち、名前は `reflect` の関数の一覧にある。 -/
theorem Program.reflectDefsWith_reflect {formation : CheckFormation.Input} {guideOf : FunName → Option Check.Guide}
    {p : Program} {U : ReflectUniverse} {R : ReflectEnv} {choice : FunName → Option DefaultMeasureChoice}
    {f : FunName} {r : LogicDef} {d : Def} (hl : (p.reflectDefsWith formation guideOf U R choice).lookup f = some r)
    (hd : p.defs f = some d) : d.reflect.isSome = true ∧ p.reflectNames.contains f = true := by
  obtain ⟨-, hrow⟩ := Program.reflectDefsWith_lookup_component hl
  have hadm : p.reflectAdmitted U R choice f = true := by
    unfold Program.reflectDefRow? at hrow
    split at hrow
    · cases hrow
    · rename_i h; simpa using h
  unfold Program.reflectAdmitted at hadm
  rw [hd] at hadm
  simp only [Bool.and_eq_true] at hadm
  have hf := hadm.1.1.1.1
  unfold Program.isReflectFun Program.reflectFunKind at hf
  simp only [Bool.and_eq_true] at hf
  refine ⟨?_, hf.1⟩
  have h2 := hf.2
  simp only [Program.lookupFun, hd] at h2
  exact h2

/-- 閉じた経路の入口の前提の出どころ（プログラムの検査）: 準備が恒等で、プログラムの検査と網羅の判定が通り、入力が健全で、
一覧が完全で、定義の支持があれば、表の行を持ち、範囲の仮引数を持たず、本体が範囲の節を持たない関数の定義について、
本体の再検査が通り、名前の数が仮引数の数以上で、結果の型と案内が有限支持で、案内で写しが網羅される。再検査の入力は、
関数の写しの入力（`Program.reflectFunInput`）である。 -/
theorem Program.reflectEntry_of_checkProgram_at {q : Check.Input} {p : Program}
    (hid : CheckPreparation.prepare q p = ⟨q, p⟩) (hc : CheckTables.checkProgram q p = .ok ())
    (hq : q.Sound) (hn : CheckTables.NamesComplete q p)
    (hds : ∀ n d, p.defs n = some d → CheckDeclarations.DefSupport q d) (hcov : p.reflectCoverageOk q = true)
    {formation : CheckFormation.Input} {guideOf : FunName → Option Check.Guide} {U : ReflectUniverse}
    {R : ReflectEnv} {choice : FunName → Option DefaultMeasureChoice} {f : FunName} {r : LogicDef} {dd : Def}
    {g : Check.Guide} (hl : (p.reflectDefsWith formation guideOf U R choice).lookup f = some r)
    (hd : p.defs f = some dd) (hg : p.reflectGuideFor? q f = some g) (hk : dd.rangeParams = [])
    (hb : RangeClauseSource.block dd.body = false) :
    ∃ (path : List Nat), Def.ReflectRechecked (p.reflectFunInput q f) path dd g ∧
      dd.params.length ≤ dd.names.length ∧
      dd.ret.Support (· ∈ (CheckDeclarations.definitionInput (p.reflectFunInput q f) dd).formation.atoms) ∧
      g.Support (CheckDeclarations.definitionInput (p.reflectFunInput q f) dd).formation.atoms ∧
      dd.body.reflectCoveredWith (CheckDeclarations.definitionInput (p.reflectFunInput q f) dd) g = true := by
  obtain ⟨i, d', hi, hd', hgd⟩ := Program.reflectGuideFor?_eq hg
  rw [hid] at hi hd'
  rw [hd] at hd'
  cases hd'
  obtain ⟨g', hg', hr⟩ := Program.reflectGuideFor?_rechecked_of_identity hid hc hi hd hk hb
  rw [hg] at hg'
  cases hg'
  have hfi : p.reflectFunInput q f =
      { q with D := q.D.withView (p.functionViews f), proofSteps := q.functionSteps f } := by
    simp only [Program.reflectFunInput, hid]
  rw [hfi] at hgd
  obtain ⟨dd', hdd', hdict, hv⟩ := Program.reflectDefsWith_callee_def hl
  rw [hd] at hdd'
  cases hdd'
  have hfacts := Program.callArmFacts_of_checkProgram hid hc hq hn hds hd hdict hv
  have hret := (telBodyEnd_support _ [] [] (fun _ _ h => by simp at h) hfacts.1).2
  rw [telBodyEnd_signatureTel_nil _ _ _ _ _ hfacts.2.1] at hret
  obtain ⟨hrs, hnames⟩ := Program.reflectDefsWith_reflect hl hd
  have hcov' : reflectCoverageNamed q p q.defs 0 = true := by
    unfold Program.reflectCoverageOk at hcov
    have hne : p.reflectNames.isEmpty = false := by
      cases hrn : p.reflectNames with
      | nil => rw [hrn] at hnames; simp at hnames
      | cons _ _ => rfl
    simpa [hne, hid] using hcov
  have hidx : q.defs[i]? = some f := by
    obtain ⟨hlt, heq, -⟩ := List.idxOf?_eq_some_iff.mp hi
    rw [List.getElem?_eq_getElem hlt, heq]
  have hcd := reflectCoverageNamed_get q.defs 0 i hcov' hidx hd hrs
  rw [Nat.zero_add] at hcd
  have hgs := Program.reflectGuideFor?_support hg
  rw [hid] at hgs
  rw [hfi]
  exact ⟨_, hr, hfacts.2.1, hret, hgs, Def.reflectCoveredWith_of_guide hk hb hcd hgd⟩

/-- `Program.reflectEntry_of_checkProgram_at` の、再検査の入力を存在で包んだ形。 -/
theorem Program.reflectEntry_of_checkProgram {q : Check.Input} {p : Program}
    (hid : CheckPreparation.prepare q p = ⟨q, p⟩) (hc : CheckTables.checkProgram q p = .ok ())
    (hq : q.Sound) (hn : CheckTables.NamesComplete q p)
    (hds : ∀ n d, p.defs n = some d → CheckDeclarations.DefSupport q d) (hcov : p.reflectCoverageOk q = true)
    {formation : CheckFormation.Input} {guideOf : FunName → Option Check.Guide} {U : ReflectUniverse}
    {R : ReflectEnv} {choice : FunName → Option DefaultMeasureChoice} {f : FunName} {r : LogicDef} {dd : Def}
    {g : Check.Guide} (hl : (p.reflectDefsWith formation guideOf U R choice).lookup f = some r)
    (hd : p.defs f = some dd) (hg : p.reflectGuideFor? q f = some g) (hk : dd.rangeParams = [])
    (hb : RangeClauseSource.block dd.body = false) :
    ∃ (q' : Check.Input) (path : List Nat), Def.ReflectRechecked q' path dd g ∧
      dd.params.length ≤ dd.names.length ∧
      dd.ret.Support (· ∈ (CheckDeclarations.definitionInput q' dd).formation.atoms) ∧
      g.Support (CheckDeclarations.definitionInput q' dd).formation.atoms ∧
      dd.body.reflectCoveredWith (CheckDeclarations.definitionInput q' dd) g = true :=
  ⟨_, Program.reflectEntry_of_checkProgram_at hid hc hq hn hds hcov hl hd hg hk hb⟩

/-- 表の行を持つ関数の本体は、写しの断片の判定に末尾の位置で通る（行は宣言の受け入れ `Program.reflectAdmitted` の後に
作る）。本体の帰納法の入口の、写しの断片の前提である。 -/
theorem Program.reflectDefsWith_body_reflectOk {formation : CheckFormation.Input}
    {guideOf : FunName → Option Check.Guide} {p : Program} {U : ReflectUniverse} {R : ReflectEnv}
    {choice : FunName → Option DefaultMeasureChoice} {f : FunName} {r : LogicDef} {d : Def}
    (hl : (p.reflectDefsWith formation guideOf U R choice).lookup f = some r) (hd : p.defs f = some d) :
    d.body.reflectOk R true = true := by
  obtain ⟨-, hrow⟩ := Program.reflectDefsWith_lookup_component hl
  have hadm : p.reflectAdmitted U R choice f = true := by
    unfold Program.reflectDefRow? at hrow
    split at hrow
    · cases hrow
    · rename_i h; simpa using h
  exact (Program.reflectAdmitted_def_ok hadm hd).2.2

/-- 閉じた経路の入口の前提 `hentry`（`Program.reflectDefsWith_bodyMeaning_of_entry`）の出どころ: 準備が恒等で、プログラムの
検査と網羅の判定が通り、入力が健全で、一覧が完全で、定義の支持があり、表の行を持つ全ての関数が範囲の仮引数と範囲の節を
持たなければ、プログラムの写しの表（`Program.reflectDefs`）で `hentry` が成り立つ。範囲の仮引数か範囲の節を持つ関数は
開いた経路で再検査する。 -/
theorem Program.reflectDefs_entry_of_checkProgram {q : Check.Input} {p : Program}
    (hid : CheckPreparation.prepare q p = ⟨q, p⟩) (hc : CheckTables.checkProgram q p = .ok ())
    (hq : q.Sound) (hn : CheckTables.NamesComplete q p)
    (hds : ∀ n d, p.defs n = some d → CheckDeclarations.DefSupport q d) (hcov : p.reflectCoverageOk q = true)
    (hclosed : ∀ f r dd, (p.reflectDefs q).lookup f = some r → p.defs f = some dd →
      dd.rangeParams = [] ∧ RangeClauseSource.block dd.body = false) :
    ∀ f r dd g, (p.reflectDefs q).lookup f = some r → p.defs f = some dd → p.reflectGuideFor? q f = some g →
      ∃ (q' : Check.Input) (path : List Nat), Def.ReflectRechecked q' path dd g ∧
        dd.params.length ≤ dd.names.length ∧
        dd.ret.Support (· ∈ (CheckDeclarations.definitionInput q' dd).formation.atoms) ∧
        g.Support (CheckDeclarations.definitionInput q' dd).formation.atoms ∧
        dd.body.reflectCoveredWith (CheckDeclarations.definitionInput q' dd) g = true :=
  fun _ _ _ _ hl hd hg =>
    Program.reflectEntry_of_checkProgram hid hc hq hn hds hcov hl hd hg (hclosed _ _ _ hl hd).1 (hclosed _ _ _ hl hd).2

/-- 本体の意味の閉じた経路（プログラムの検査から入口を出す形）: `Program.reflectDefsWith_bodyMeaning_of_entry` の入口の前提
`hentry` を、プログラムの検査と網羅の判定から出す（`Program.reflectDefs_entry_of_checkProgram`）。ブロックの言明 `hblock` は
仮定のまま残す。 -/
theorem Program.reflectDefs_bodyMeaning_of_checkProgram {q : Check.Input} {p : Program}
    {cons : ConName → Option ConDecl} (hread : ConsFieldsReadable cons)
    (hid : CheckPreparation.prepare q p = ⟨q, p⟩) (hc : CheckTables.checkProgram q p = .ok ())
    (hq : q.Sound) (hn : CheckTables.NamesComplete q p)
    (hds : ∀ n d, p.defs n = some d → CheckDeclarations.DefSupport q d) (hcov : p.reflectCoverageOk q = true)
    (hclosed : ∀ f r dd, (p.reflectDefs q).lookup f = some r → p.defs f = some dd →
      dd.rangeParams = [] ∧ RangeClauseSource.block dd.body = false)
    (hblock : ∀ f ts os r dd g q' path, (p.reflectDefs q).lookup f = some r →
      p.defs f = some dd → p.reflectGuideFor? q f = some g → Def.ReflectRechecked q' path dd g →
      ts.length = r.tparams → (∀ t ∈ ts, t.WF 0 0 0) → (∀ t ∈ ts, t.Ordinary) →
      MathArgs cons ((p.reflectDefs q).standardModel.withTypeArgs (Ty.typeArgSorts ts))
        (r.params.map (·.subst ts [])) os →
      (∀ x ∈ r.argumentRefinements,
        x.interpret ((p.reflectDefs q).standardModel.withTypeArgs (Ty.typeArgSorts ts))
          (ObservationEnvModel.ofArgs os) = true) →
      (∀ g' ts' os', RankLt ((p.reflectDefs q).fuelRank g' (Ty.typeArgSorts ts') os')
          ((p.reflectDefs q).fuelRank f (Ty.typeArgSorts ts) os) →
        ((p.reflectDefs q).ArgsPre cons (p.reflectDefs q).standardModel g' ts' os' →
          ∃ N o, (p.reflectDefs q).evalFuel N g' (Ty.typeArgSorts ts') os' = some o) ∧
        (p.reflectDefs q).ResultHoldsAt cons (p.reflectDefs q).standardModel g' ts' os') →
      ObservationEnvModel.MathCtxSubst cons
        ((p.reflectDefs q).standardModel.withTypeArgs (Ty.typeArgSorts ts)) ts
        (ObservationEnvModel.ofArgs os) (dd.params.foldl Ctx.extend []) →
      (p.reflectTermEnv dd).MathLocals
        ((p.reflectDefs q).standardModel.withTypeArgs (Ty.typeArgSorts ts))
        (ObservationEnvModel.ofArgs os) (ObservationEnvModel.ofArgs os) (dd.params.foldl Ctx.extend []) →
      Block.MathMeaningAtIn (fun ob => ob.eraseRanges ∈ r.obligations) cons
        ((p.reflectDefs q).standardModel.withTypeArgs (Ty.typeArgSorts ts)) ts
        (ObservationEnvModel.ofArgs os)
        (fun g' s a =>
          (p.reflectDefs q).CallArgsPre cons
            ((p.reflectDefs q).standardModel.withTypeArgs (Ty.typeArgSorts ts))
            (ObservationEnvModel.ofArgs os) g' s a ∧
          (p.reflectDefs q).CallCovered r
            ((p.reflectDefs q).standardModel.withTypeArgs (Ty.typeArgSorts ts))
            (ObservationEnvModel.ofArgs os) g' s a)
        (p.reflectBodyEnv q.formation (.ofInput q) f) dd.body (CheckDeclarations.definitionInput q' dd)
        (CheckAdmissible.telQ dd.neffs dd.toFunDecl.tel) [] dd.tparams (dd.params.foldl Ctx.extend []) [] (some dd.ret)
        .tail (p.reflectTermEnv dd) [] (ObservationEnvModel.ofArgs os)) :
    (p.reflectDefs q).BodyMeaning cons :=
  Program.reflectDefsWith_bodyMeaning_of_entry hread
    (Program.reflectDefs_entry_of_checkProgram hid hc hq hn hds hcov hclosed) hblock

/-! ## 欄の参照の値の腕（値の形を限らない版） -/

/-- `Check.checkExprAt_callAccessorValue_math` の、値を局所の変数か定数に限らない版: 値の項を持つ値の形
（`Val.TermForm`。構成子の値とリストの値を含む）で、値に現れる型が有限支持を持てば、値の検査の意味
（`CheckArguments.arg_termForm_math`）から同じ結論を得る。 -/
theorem Check.checkExprAt_callAccessorValue_math_termForm {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {f : FunName} {ts' : List Ty} {es : List Eff} {xs : List RangeIx}
    {labels : List (Option String)} {e : Expr} {a : Ty} {ε : Eff} {hh : Check.Hints} {gs : List Check.Guide}
    {c : ConName} {cd : ConDecl} {k : Nat} {cs : List ConName} {fa : Ty} {v : Val} {u : Term}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (ha : a.Support (· ∈ q.formation.atoms)) (hhs : hh.Support q.formation.atoms)
    (hfd : q.D.funs f = some (accessorDecl c cd k cs))
    (hsc : ∀ c' cd', cons c' = some cd' → cd'.data = cd.data → c' = c) (hcd : cons c = some cd)
    (hk : cd.args[k]? = some fa) (hw : fa.WF 0 cd.ntys 0) (hrw : fa.RowsIn (· < 0)) (hna : fa.NoTopApp)
    (hR : (accessorRet c cd k cs).Support (· ∈ q.formation.atoms))
    (hts' : ∀ t ∈ ts', t.Support (· ∈ q.formation.atoms)) (hlen : ts'.length = cd.ntys)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.call (.funName f ts' es xs) labels [0] (.cons e .nil)) a ε
      (.node .E_CallDirectValues hh gs) = true)
    (hcv : callValues? (.funName f ts' es xs) (.cons e .nil) = some [v])
    (hcq : cons = q.D.core.cons) (hfs : ∀ c cd, q.D.cons c = some cd → Ty.SupportList (· ∈ q.formation.atoms) cd.args)
    (hvT : v.TermForm) (hvS : CheckArguments.ValueSupport q.formation.atoms v) (hu : v.toTerm? = some u)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    (∀ so, fa.reflectSlot.instTypes ts' = .fixed so →
      MathMeaning cons ι ηΓ (a.subst ts []) (projectPath [⟨cd.data, c, k, so⟩] (u.interpret ι ηΓ))) ∧
    (fa.reflectSlot.instTypes ts' = .unobserved →
      MathMeaning cons ι ηΓ (a.subst ts []) (LogicBuiltin.evalFieldProj c k [u.interpret ι ηΓ])) := by
  obtain ⟨-, t, ds, vs, hhd, hcv', hvt, hsub⟩ := Check.checkExprAt_callDirectValues_vals hc
  rw [hcv] at hcv'
  cases hcv'
  unfold Check.head at hhd
  obtain ⟨rfl, rfl, rfl⟩ := CheckArguments.head_funName_accessor hfd hhd
  have hvals : DictEv.toValList [] ++ recordFields [0].length [0] [v] (.const .unit) = [v] := by
    simp [DictEv.toValList, recordFields, fieldAt]
  rw [hvals] at hvt
  unfold Check.valsTel at hvt
  obtain ⟨n, a0, rest, bb, g, c1, a', e', path'', hT, hgs, harg, hcs, hbind, heq⟩ :=
    CheckArguments.valsTel_one_args hvt
  have hat : funRetTyAt q.formation (accessorDecl c cd k cs) [] ts' [] 0 v = some a' := by
    simp only [funRetTyAt, Tel.shiftV_zero, hT, hbind]
  have ha' := funRetTyAt_accessor_value hR hts' (by simp) hat
  have ha0 := accessor_paramTy0 hts' hlen hT
  have ha0s : a0.Support (· ∈ q.formation.atoms) := by
    rw [ha0]
    simp only [Ty.Support]
    refine Ty.SupportList.iff.mpr ?_
    intro t ht
    obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp ht
    exact Ty.norm_support _ (hts' t0 ht0)
  -- 値の項の観測は、具体化した data の型の意味を満たす
  have hm2 : MathMeaning cons ι ηΓ (a0.subst ts []) (u.interpret ι ηΓ) := by
    have hga : CheckArguments.ElemGuidesSupport q.formation.atoms (hh.args 0) := by
      unfold Check.Hints.args
      cases h0 : hh.arguments[0]? with
      | none => simp [CheckArguments.ElemGuidesSupport]
      | some gs0 => exact hhs.arguments gs0 (List.mem_of_getElem? h0)
    rw [hgs] at hga
    simp only [CheckArguments.ElemGuidesSupport, CheckArguments.ElemGuide.Support] at hga
    obtain ⟨⟨hbb, hg, hc1⟩, -⟩ := hga
    simp only [hr] at hcs
    have hm1 : MathMeaning cons ι ηΓ (bb.subst ts []) (u.interpret ι ηΓ) := by
      have h := CheckArguments.arg_termForm_math (cons := cons) (ts := ts) hr hD hcq hfs hctx hctx hη hη
        (fun i => by simp [shiftIndex]) hΦ g _ v bb hvT hvS hbb hg harg
      rwa [hu, Option.bind_some] at h
    exact LeCertificate.checkAs_math_transfer_subst hD hbb ha0s hc1 hcs hη hΦ _ hm1
  rw [ha0, Ty.subst_data_map] at hm2
  have he : (ts'.map Ty.norm).map (·.subst ts []) = ts'.map (·.subst ts []) := by
    simp only [List.map_map]
    apply List.map_congr_left
    intro t _
    simp only [Function.comp_apply, Ty.subst_norm_source]
  rw [he] at hm2
  have hsa : a'.Support (· ∈ q.formation.atoms) := by
    rw [ha']
    exact Ty.norm_support _ (Ty.rawBind_support _ _ _ _ (Ty.rawBind_support _ _ _ _ hR
      (SupportTransport.up (typeEnvAt_support_of_imp 0 ts' [] hts' (by simp) (fun _ h => h))))
      (SupportTransport.argumentsEnv _ v))
  have hty' : a' = hh.ty 0 := (CheckCompare.rawTyEq_spec hsa (hhs.ty 0)).mp heq
  simp only [Check.subtype, hr] at hsub
  have hfin : ∀ x, MathMeaning cons ι ηΓ (a'.subst ts []) x → MathMeaning cons ι ηΓ (a.subst ts []) x := by
    intro x hx
    rw [hty'] at hx
    exact LeCertificate.checkAs_math_transfer_subst hD (hhs.ty 0) ha (hhs.le 0) hsub hη hΦ _ hx
  refine ⟨fun so hfix => ?_, fun hun => ?_⟩
  · have hso : accessorObserved cd k cs = true → so = accessorSort cd k := by
      intro hob
      have hs := accessorObserved_sort hob
      simp only [accessorBase, hk, Option.getD_some, Ty.sort?_shiftV] at hs
      rw [(Ty.reflectSlot_fixed_iff fa).mpr hs] at hfix
      simpa [SortSlot.instTypes, SortSlot.mapTVar] using hfix.symm
    have hval := MathMeaning.accessorValue (cs := cs) (as := ts') hsc hcd hk hw hrw hlen
      (accessor_field_sort0 hna hfix) hso hu hm2
    rw [← ha'] at hval
    exact hfin _ hval
  · have hval := MathMeaning.accessorValue_unobserved (cs := cs) (as := ts') hsc hcd hk hw hrw hlen
      (accessorObserved_of_unobserved hk hun) hu hm2
    rw [← ha'] at hval
    exact hfin _ hval


set_option maxHeartbeats 4000000 in
/-- 一つの値の引数の欄の参照の関数の呼出しの、値を局所の変数か定数に限らない版（`Expr.MathMeaningAtIn.callAccessor1Value` の
前提 `hvv` を、引数の式の有限支持と、引数の位置の値が値の項を持つ値の形であること（`Expr.argValueOf_termForm`）に替えた形）。 -/
theorem Expr.MathMeaningAtIn.callAccessor1ValueAll {Obs : MetricObligation → Prop} {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {η : ObservationEnvModel} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {Renv : ReflectEnv} {path : List Pred} {f : FunName} {ts' : List Ty}
    {es : List Eff} {xs : List RangeIx} {labels : List (Option String)} {e : Expr} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    {r : FieldRef} {dn : DataName} {n : Nat} {fa : Ty}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : cons = q.D.core.cons)
    (hagree : ReflectInputsAgree q B E Renv) (hsingle : E.AccessorSingleCon cons)
    (hacc : E.accessorOf f = some (r, dn, n, fa))
    (hdecl : ∀ c cd k cs, q.D.funs f = some (accessorDecl c cd k cs) → q.D.cons c = some cd → cd.args[k]? = some fa →
      fa.WF 0 cd.ntys 0 ∧ fa.RowsIn (· < 0) ∧ (accessorRet c cd k cs).Support (· ∈ q.formation.atoms))
    (hts' : ∀ t ∈ ts', t.Support (· ∈ q.formation.atoms))
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ)
    (hfs : ∀ c cd, q.D.cons c = some cd → Ty.SupportList (· ∈ q.formation.atoms) cd.args)
    (hes : Check.ExprSupport q e) {v : Val} (hev : e.argValueOf? = some v)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hL : E.MathLocals ι η ηΓ Γ) (hQ : E.LocalsCallsAll ι η Q path) (hp : ∀ x ∈ path, x.interpret ι η = true) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.call (.funName f ts' es xs) labels [0] (.cons e .nil)) q rows Δ C Γ Φ R p E
      path ηΓ := by
  obtain ⟨hsig, htest, hwid, hna, c, cd, k, cs, hcd, hfd, hk, hcd', hsc, rfl, rfl, rfl⟩ :=
    ReflectInputsAgree.accessor_setup hcons hagree hsingle hacc
  obtain ⟨hw, hrw, hR⟩ := hdecl c cd k cs hfd hcd hk
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_call B _ labels _ _)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨os, hos, hout⟩ := Option.bind_eq_some_iff.mp ho
  have hpl : reflectArgPlans (.funName f ts' es xs) [0] (Exprs.cons e .nil).reflectList = [.translate] := by
    simp [reflectArgPlans, Exprs.reflectList]
  rw [hpl] at hos
  have hcv : callValues? (.funName f ts' es xs) (.cons e .nil) = some [v] := by
    simp [callValues?, directCallee, Exprs.values?, Exprs.argPlan, hev, planValues?]
  rcases reflectCallGuide?_cases hgs with hd | ⟨_, hv', rfl⟩ | ⟨ts0, effs, rs, hh, hf, hpc, rfl⟩ |
      ⟨ts0, effs, rs, hh, gt, hf, hpc, rfl⟩
  · rcases Check.Guide.reflectChildren_eq_some hd with hu | ⟨r', hh, hr', hn, hl⟩
    · rw [hgp] at hu
      subst hu
      rw [Check.checkExprAt.eq_def] at hc
      simp at hc
    · rw [hgp] at hn
      subst hn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl
      · have hnone := Check.checkExprAt_callDirect_callValues_none hc
        rw [hcv] at hnone
        cases hnone
      · rw [Check.checkExprAt_call_external (.inl rfl) (.inl ⟨_, _, _, _, rfl⟩)] at hc
        cases hc
  · obtain ⟨gs0, hgs0⟩ := Option.isSome_iff_exists.mp hv'
    rcases Check.Guide.reflectChildren_eq_some hgs0 with hu | ⟨r', hh, hr', hn, hl⟩
    · rw [hgp] at hu
      subst hu
      rw [Check.checkExprAt.eq_def] at hc
      simp at hc
    · rw [hgp] at hn
      subst hn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl
      · have hhs : hh.Support q.formation.atoms := by
          simp only [Check.Guide.Support] at hg
          exact hg.1
        have hc0 := hc
        obtain ⟨-, t, ds, vs, hhd, hcv', hvt, -⟩ := Check.checkExprAt_callDirectValues_vals hc
        rw [hcv] at hcv'
        cases hcv'
        unfold Check.head at hhd
        obtain ⟨rfl, rfl, rfl⟩ := CheckArguments.head_funName_accessor hfd hhd
        have hvals : DictEv.toValList [] ++ recordFields [0].length [0] [v] (.const .unit) = [v] := by
          simp [DictEv.toValList, recordFields, fieldAt]
        rw [hvals] at hvt
        unfold Check.valsTel at hvt
        obtain ⟨n, a0, rest, bb, g', c', a', e', path'', hT, -, harg, -, hbind, heq⟩ :=
          CheckArguments.valsTel_one_args hvt
        have hfv := Expr.fieldValueOf_eq_of_argValueOf e hev
        obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (Expr.fieldValueOf_toTerm_isSome e hfv)
        have hlv : v.LocalsIn Γ := CheckArguments.arg_localsIn0 g' _ v bb harg
        unfold Exprs.reflectCasesList? at hos
        simp only [hev, Option.isSome_some, Bool.and_self, ↓reduceIte, ReflectArgPlan.headOf] at hos
        obtain ⟨o1, ho1, hos⟩ := Option.bind_eq_some_iff.mp hos
        obtain ⟨os', hos', rfl⟩ := Option.map_eq_some_iff.mp hos
        have hnil : os' = [] := by
          unfold Exprs.reflectCasesList? at hos'
          obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hos'
          rfl
        subst hnil
        unfold reflectTermOut? at ho1
        obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp ho1
        have hxi : x.1.bind (Term.interpret ι η) = u.interpret ι ηΓ := by
          rw [Expr.reflectValue?_argValue_interpret hL hev hx hlv, hu, Option.bind_some]
        have hme : ReflectCasesMeaning ι η Q (· = u.interpret ι ηΓ) (reflectTermCases .truth x) := by
          refine ⟨reflectTermCases_callsAll (by simp [Pred.CallsAll, Pred.atomCallsAll])
            (fun _ t ht => Expr.reflectValue?_callsAll_of_fieldValue (hQ hp) e
              (Expr.fieldValueOf_isSome_of_argValueOf e (by simp [hev])) x hx t ht), ?_⟩
          have hmt := reflectTermCases_meaning (ι := ι) (η := η) (M := (· = u.interpret ι ηΓ)) (g := .truth) (x := x)
            (fun _ => ⟨hxi, fun hb t ht =>
              Expr.reflectValue?_fieldValue_boolean hη hL e hfv hx hlv (by simpa using hb) t ht⟩)
          exact ⟨hmt.1 rfl, hmt.2⟩
        simp only [reflectCallOut?, reflectOuts, htest, hsig, List.map_cons, List.map_nil] at hout
        obtain ⟨cs', hcs, rfl⟩ := Option.map_eq_some_iff.mp hout
        refine reflectCombine_meaning (Ms := [(· = u.interpret ι ηΓ)]) (.cons hme .nil)
          (fun xs v hxs hv => ReflectTermEnv.funCall?_callsAll_of_sigOf_none hsig hxs hv) ?_ hcs
        intro xs' w hx' hfw
        obtain ⟨b, bty, res, v', -, rfl, hlen, hres, hv', rfl⟩ :=
          ReflectTermEnv.accessor?_some hacc (ReflectTermEnv.funCall?_accessor hsig hwid hfw)
        have hfin := Check.checkExprAt_callAccessorValue_math_termForm (cs := cs) (ts := ts) hr hD ha hhs hfd hsc hcd' hk hw hrw
          hna hR hts' hlen hctx hc0 hcv hcons hfs (Expr.argValueOf_termForm hev) (Check.source_argValue_support hes hev) hu hη hΦ
        simp only [accessorRef] at hv'
        cases hx' with
        | cons hx1 _ =>
        have hmo : b.interpret ι η = u.interpret ι ηΓ := by simpa using hx1
        exact reflectFieldValue?_accessor_combine hres (fun so hfix => by rw [hmo]; exact hfin.1 so hfix)
          (fun hun => by rw [hmo]; exact hfin.2 hun) hv'
      · rw [Check.checkExprAt_call_external (.inr rfl) (.inl ⟨_, _, _, _, rfl⟩)] at hc
        cases hc
  · cases hf
  · cases hf


section
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}
  {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv} {rows : List Bool} {C : TypeCtx}
  {Rf : ReflectEnv} {Ok : Check.Input → ReflectTermEnv → Prop}

/-! ## 欄の参照の段

欄の参照の表の行（`E.accessorOf f`）、単一の構成子の条件、宣言の条件、入力の宣言の対応、構成子の表の条件は `Ok` から読む。 -/

/-- 欄の参照の段の入力の事実。 -/
structure AccessorFacts (cons : ConName → Option ConDecl) (B : ReflectBodyEnv) (Renv : ReflectEnv) (f : FunName)
    (r : FieldRef) (dn : DataName) (n : Nat) (fa : Ty) (q : Check.Input) (E : ReflectTermEnv) : Prop where
  hcons : cons = q.D.core.cons
  sound : CheckFormation.Input.Sound q.formation q.D.core
  agree : ReflectInputsAgree q B E Renv
  single : E.AccessorSingleCon cons
  acc : E.accessorOf f = some (r, dn, n, fa)
  decl : ∀ c cd k cs, q.D.funs f = some (accessorDecl c cd k cs) → q.D.cons c = some cd → cd.args[k]? = some fa →
    fa.WF 0 cd.ntys 0 ∧ fa.RowsIn (· < 0) ∧ (accessorRet c cd k cs).Support (· ∈ q.formation.atoms)

/-- 一つの引数の欄の参照の関数の呼出し。引数が値の引数を持てば値の腕（値の形を限らない版）、持たなければ評価する腕を取る。 -/
theorem Expr.MathInv.callAccessor1 {Renv : ReflectEnv} {f : FunName} {r : FieldRef} {dn : DataName} {n : Nat}
    {fa : Ty} (hfacts : ∀ q E, Ok q E → AccessorFacts cons B Renv f r dn n fa q E) {ts' : List Ty} {es : List Eff}
    {xs : List RangeIx} {labels : List (Option String)} {e : Expr}
    (ih : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.call (.funName f ts' es xs) labels [0] (.cons e .nil)) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  obtain ⟨hse, hoe⟩ := Expr.call1_arg hs ho
  have F := hfacts q E k.ok
  have hts' : ∀ t ∈ ts', t.Support (· ∈ q.formation.atoms) :=
    Ty.SupportList.iff.mp (Check.ExprSupport.callFunName_inputs hs).1
  cases hev : e.argValueOf? with
  | none =>
    exact Expr.MathMeaningAtIn.callAccessor1 k.reading k.transport F.hcons F.agree F.single F.acc F.decl hts' k.ctx
      hev k.subst k.facts (ih q Δ Γ Φ R .other E path ηΓ hse hoe k)
  | some v =>
    exact Expr.MathMeaningAtIn.callAccessor1ValueAll k.reading k.transport F.hcons F.agree F.single F.acc F.decl hts'
      k.ctx (fun c cd hcd => F.sound.fields c cd hcd) hse hev k.subst k.facts k.locals k.calls k.path

/-- 右辺が欄の参照の関数の名前のパイプ。 -/
theorem Expr.MathInv.pipeAccessor {Renv : ReflectEnv} {f : FunName} {r : FieldRef} {dn : DataName} {n : Nat}
    {fa : Ty} (hfacts : ∀ q E, Ok q E → AccessorFacts cons B Renv f r dn n fa q E) {ts' : List Ty} {es : List Eff}
    {xs : List RangeIx} {l : Expr} (ih : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok l) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.pipe l (.funName f ts' es xs)) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  have F := hfacts q E k.ok
  simp only [Expr.reflectOk, Bool.and_eq_true] at ho
  have hts' : ∀ t ∈ ts', t.Support (· ∈ q.formation.atoms) := Ty.SupportList.iff.mp hs.2.1
  exact Expr.MathMeaningAtIn.pipeAccessor k.reading k.transport F.hcons F.agree F.single F.acc F.decl hts' k.ctx
    k.subst k.facts (ih q Δ Γ Φ R .other E path ηΓ hs.1 ho.2 k)

/-- 右辺が引数の無い欄の参照の関数の呼出しのパイプ。 -/
theorem Expr.MathInv.pipeCallAccessor {Renv : ReflectEnv} {f : FunName} {r : FieldRef} {dn : DataName} {n : Nat}
    {fa : Ty} (hfacts : ∀ q E, Ok q E → AccessorFacts cons B Renv f r dn n fa q E) {ts' : List Ty} {es : List Eff}
    {xs : List RangeIx} {l : Expr} {labels : List (Option String)} (ih : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok l) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.pipe l (.call (.funName f ts' es xs) labels [] .nil)) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  have F := hfacts q E k.ok
  simp only [Expr.reflectOk, Bool.and_eq_true] at ho
  have hts' : ∀ t ∈ ts', t.Support (· ∈ q.formation.atoms) :=
    Ty.SupportList.iff.mp (Check.ExprSupport.callFunName_inputs hs.2).1
  exact Expr.MathMeaningAtIn.pipeCallAccessor k.reading k.transport F.hcons F.agree F.single F.acc F.decl hts' k.ctx
    k.subst k.facts (ih q Δ Γ Φ R .other E path ηΓ hs.1 ho.1.2 k)

end

section
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}
  {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv} {rows : List Bool} {C : TypeCtx}
  {Rf : ReflectEnv} {Ok : Check.Input → ReflectTermEnv → Prop}

/-! ## 全体の一致の段

写しの断片の判定はパターンの位置（仮引数の位置 1）の引数の判定を省く（`Exprs.reflectOkExcept`）が、パターンの位置の引数は
パターンの定数（`reflectPrimArgsOk`）なので、写しの計画は定数の文字列の項に置き、写さない。写す引数はパターンの位置に無く、
断片の判定に通る。 -/

/-- 全体の一致の二つの引数の呼出しで、写しの断片の判定が通れば、写す（`.translate`）計画の引数は写しの断片の判定に通る。 -/
theorem matches_translate_reflectOk {Rf : ReflectEnv} {ts' : List Ty} {es : List Eff} {xs : List RangeIx}
    {positions : List Nat} {e1 e2 : Expr}
    (hpa : reflectPrimArgsOk "String.matches" positions [e1, e2] = true)
    (hok : Exprs.reflectOkExcept Rf 1 (.cons e1 (.cons e2 .nil)) positions = true) :
    (ReflectArgPlan.headOf (reflectArgPlans (.primName "String.matches" ts' es xs) positions [e1, e2]) = .translate →
      e1.reflectOk Rf false = true) ∧
    (ReflectArgPlan.headOf (reflectArgPlans (.primName "String.matches" ts' es xs) positions [e1, e2]).tail =
      .translate → e2.reflectOk Rf false = true) := by
  have hpos : positions = [0, 1] ∨ positions = [1, 0] := by
    have h1 := hpa
    unfold reflectPrimArgsOk at h1
    simp only [show ("String.matches" == "String.charactersIn") = false from rfl, Bool.false_eq_true, ↓reduceIte,
      beq_self_eq_true] at h1
    split at h1
    · rename_i o ho
      exact reflectArgsInOrder_two_positions ho
    · cases h1
  rcases hpos with rfl | rfl
  · have hp2 : e2.reflectPatternConstant?.isSome = true := by
      simpa [reflectPrimArgsOk, reflectArgsInOrder, List.range, List.range.loop, List.idxOf?, List.findIdx?,
        List.findIdx?.go] using hpa
    obtain ⟨str, hs⟩ := Option.isSome_iff_exists.mp hp2
    refine ⟨fun _ => by simpa [Exprs.reflectOkExcept] using hok, fun h => ?_⟩
    simp [reflectArgPlans, ReflectArgPlan.headOf, hs] at h
  · have hp1 : e1.reflectPatternConstant?.isSome = true := by
      simpa [reflectPrimArgsOk, reflectArgsInOrder, List.range, List.range.loop, List.idxOf?, List.findIdx?,
        List.findIdx?.go] using hpa
    obtain ⟨str, hs⟩ := Option.isSome_iff_exists.mp hp1
    refine ⟨fun h => ?_, fun _ => by simpa [Exprs.reflectOkExcept] using hok⟩
    simp [reflectArgPlans, ReflectArgPlan.headOf, hs] at h

/-- 全体の一致の呼出し。どちらかの引数が値の引数を持たなければ評価する腕、両方が持てば値の腕を取る。 -/
theorem Expr.MathInv.callMatches (hpa : ∀ q E, Ok q E → ReflectPrimRetAgree q.B)
    (hstr : ∀ q E, Ok q E → ReflectStrAddInputsAgree q) {ts' : List Ty} {es : List Eff} {xs : List RangeIx}
    {labels : List (Option String)} {positions : List Nat} {e1 e2 : Expr}
    (ih1 : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e1) (ih2 : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e2) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok
      (.call (.primName "String.matches" ts' es xs) labels positions (.cons e1 (.cons e2 .nil))) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  have hok : reflectPrimArgsOk "String.matches" positions [e1, e2] = true ∧
      Exprs.reflectOkExcept Rf 1 (.cons e1 (.cons e2 .nil)) positions = true := by
    simp only [Expr.reflectOk, Bool.and_eq_true] at ho
    exact ⟨ho.1.2, by simpa using ho.2⟩
  obtain ⟨ht1, ht2⟩ := matches_translate_reflectOk (ts' := ts') (es := es) (xs := xs) hok.1 hok.2
  have hse : Check.ExprsSupport q (.cons e1 (.cons e2 .nil)) := hs.2
  have hs1 : Check.ExprSupport q e1 := hse.1
  have hs2 : Check.ExprSupport q e2 := hse.2.1
  cases hev1 : e1.argValueOf? with
  | none =>
    exact Expr.MathMeaningAtIn.callMatchesDirect k.reading k.transport (hpa q E k.ok) (hstr q E k.ok) k.ctx hs
      (.inl hev1) k.subst k.facts k.locals k.calls k.path
      (fun _ hp => ih1 q Δ Γ Φ R .other E path ηΓ hs1 (ht1 hp) k)
      (fun _ hp => ih2 q Δ Γ Φ R .other E path ηΓ hs2 (ht2 hp) k)
  | some v1 =>
    cases hev2 : e2.argValueOf? with
    | none =>
      exact Expr.MathMeaningAtIn.callMatchesDirect k.reading k.transport (hpa q E k.ok) (hstr q E k.ok) k.ctx hs
        (.inr hev2) k.subst k.facts k.locals k.calls k.path
        (fun _ hp => ih1 q Δ Γ Φ R .other E path ηΓ hs1 (ht1 hp) k)
        (fun _ hp => ih2 q Δ Γ Φ R .other E path ηΓ hs2 (ht2 hp) k)
    | some v2 =>
      exact Expr.MathMeaningAtIn.callMatchesValues k.reading k.transport (hpa q E k.ok) hev1 hev2 k.subst k.facts
        k.locals k.calls k.path

/-- 右辺が全体の一致の呼出しのパイプ。写しの断片の判定が、引数の位置を `[1]`（パターンの位置）に決めるので、引数は
パターンの定数で、写す計画を持たない。 -/
theorem Expr.MathInv.pipeCallMatches (hpa : ∀ q E, Ok q E → ReflectPrimRetAgree q.B)
    (hstr : ∀ q E, Ok q E → ReflectStrAddInputsAgree q) {ts' : List Ty} {es : List Eff} {xs : List RangeIx}
    {l : Expr} {labels : List (Option String)} {positions : List Nat} {e2 : Expr}
    (ihl : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok l) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok
      (.pipe l (.call (.primName "String.matches" ts' es xs) labels positions (.cons e2 .nil))) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  have hok : reflectPrimArgsOk "String.matches" (0 :: positions) [l, e2] = true ∧ l.reflectOk Rf false = true := by
    simp only [Expr.reflectOk, Bool.and_eq_true] at ho
    exact ⟨ho.1.1.2, ho.1.2⟩
  have hpos : positions = [1] := by
    have h1 := hok.1
    unfold reflectPrimArgsOk at h1
    simp only [show ("String.matches" == "String.charactersIn") = false from rfl, Bool.false_eq_true, ↓reduceIte,
      beq_self_eq_true] at h1
    split at h1
    · rename_i o ho
      rcases reflectArgsInOrder_two_positions ho with h | h
      · simpa using h
      · simp at h
    · cases h1
  subst hpos
  have hp2 : e2.reflectPatternConstant?.isSome = true := by
    simpa [reflectPrimArgsOk, reflectArgsInOrder, List.range, List.range.loop, List.idxOf?, List.findIdx?,
      List.findIdx?.go] using hok.1
  obtain ⟨str, hstr2⟩ := Option.isSome_iff_exists.mp hp2
  have hse : Check.ExprsSupport q (.cons e2 .nil) := hs.2.2
  exact Expr.MathMeaningAtIn.pipeCallMatches k.reading k.transport (hpa q E k.ok) (hstr q E k.ok) k.ctx hse.1
    k.subst k.facts (ihl q Δ Γ Φ R .other E path ηΓ hs.1 hok.2 k)
    (fun h => by simp [reflectArgPlans, ReflectArgPlan.headOf, hstr2] at h)

end

/-! ### 値の引数の局所の参照を呼出しの検査から出す段 -/

/-- 全値の直接の呼出しの検査（`E_CallDirectValues`）から、値の引数の局所の参照が呼ぶ側の文脈で見えること。 -/
theorem Check.checkExprAt_callDirectValues_localsIn {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx}
    {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {f : Expr}
    {labels : List (Option String)} {positions : List Nat} {args : Exprs} {a : Ty} {ε : Eff} {h : Check.Hints}
    {gs : List Check.Guide}
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.call f labels positions args) a ε
      (.node .E_CallDirectValues h gs) = true) :
    ∀ e ∈ args.reflectList, ∀ v, e.argValueOf? = some v → v.LocalsIn Γ := by
  rw [Check.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · rename_i f' labels' positions' args' heq
    simp only [Expr.call.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    split at hc
    · rename_i t ds vs hh hv
      simp only [Bool.and_eq_true, Check.allChecks, Bool.and_true, decide_eq_true_eq] at hc
      obtain ⟨hcount, hok, hvt, -⟩ := hc
      have hperm := hok.2.2.2.1
      simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append] at hperm
      have hpl := hperm.length_eq
      simp only [List.length_range] at hpl
      rw [← hpl] at hperm
      obtain ⟨_, -, hvals⟩ := callValues_eq_some hv
      have hav := (planValues?_argValues_zero _ hvals).2
      intro x hx v hxv
      have hm := mem_argValues_of_argValue 0 args x hx v hxv
      rw [hav] at hm
      have hid : (fun x : Nat => x + 0) = id := funext fun _ => rfl
      rw [hid, Val.rename_identity] at hm
      have hm' : v ∈ DictEv.toValList ds ++ recordFields positions.length positions vs (.const .unit) :=
        List.mem_append_right _ (mem_recordFields_of_mem hperm hcount hm)
      unfold Check.valsTel at hvt
      exact CheckArguments.valsTel_localsIn0 _ _ _ _ _ _ hvt v hm'
    · cases hc
  · cases hc

/-- `@reflect` の関数（宣言のある関数）の呼出しの言明は、値の引数の局所の参照が呼ぶ側の文脈で見えることを仮定して
示せばよい: その事実は、呼出しの写しが成功する案内（直接の呼出しの規則）の検査の成功から出る。 -/
theorem Expr.MathMeaningAtIn.of_callLocals {Obs : MetricObligation → Prop} {cons : ConName → Option ConDecl}
    {ι : SymbolModel} {ts : List Ty} {η : ObservationEnvModel} {Q : CallCond} {B : ReflectBodyEnv} {E : ReflectTermEnv}
    {path : List Pred} {f : FunName} {ts' : List Ty} {es : List Eff} {xs : List RangeIx}
    {labels : List (Option String)} {positions : List Nat} {args : Exprs} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {fd : FunDecl}
    {ηΓ : ObservationEnvModel}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hfd : q.D.funs f = some fd)
    (H : (∀ e ∈ args.reflectList, ∀ v, e.argValueOf? = some v → v.LocalsIn Γ) →
      Expr.MathMeaningAtIn Obs cons ι ts η Q B (.call (.funName f ts' es xs) labels positions args) q rows Δ C Γ Φ R p
        E path ηΓ) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.call (.funName f ts' es xs) labels positions args) q rows Δ C Γ Φ R p
      E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_call B _ labels _ _)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  have hlv : ∀ e ∈ args.reflectList, ∀ v, e.argValueOf? = some v → v.LocalsIn Γ := by
    have ho' := ho
    unfold Expr.reflectCases? at ho'
    obtain ⟨gs, hgs, -⟩ := Option.bind_eq_some_iff.mp ho'
    rcases reflectCallGuide?_cases hgs with hdg | ⟨-, hsome, -⟩ | ⟨_, _, _, _, hf', -, -⟩ |
        ⟨_, _, _, _, _, hf', -, -⟩
    · rcases Check.Guide.reflectChildren_eq_some hdg with hu | ⟨r, hh, hr', hn, -⟩
      · rw [hgp] at hu
        subst hu
        rw [Check.checkExprAt.eq_def] at hc
        simp at hc
      · rw [hgp] at hn
        subst hn
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
        rcases hr' with rfl | rfl
        · obtain ⟨ga, -, rfl, -⟩ := Check.checkExprAt_callDirect_effs hfd hc
          exact Check.checkExprAt_callDirect_localsIn hc
        · rw [Check.checkExprAt_call_external (.inl rfl) (.inl ⟨_, _, _, _, rfl⟩)] at hc
          cases hc
    · obtain ⟨cs0, hcs0⟩ := Option.isSome_iff_exists.mp hsome
      rcases Check.Guide.reflectChildren_eq_some hcs0 with hu | ⟨r, hh, hr', hn, -⟩
      · rw [hgp] at hu
        subst hu
        rw [Check.checkExprAt.eq_def] at hc
        simp at hc
      · rw [hgp] at hn
        subst hn
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
        rcases hr' with rfl | rfl
        · exact Check.checkExprAt_callDirectValues_localsIn hc
        · rw [Check.checkExprAt_call_external (.inr rfl) (.inl ⟨_, _, _, _, rfl⟩)] at hc
          cases hc
    · cases hf'
    · cases hf'
  exact H hlv path' g a ε o ha hg hc ho hObs hcvr

/-! ## 書いた型引数の整形式を呼出しの検査から出す段 -/

/-- 表の行の型パラメータの数は、定義の型パラメータの数である。 -/
theorem Program.reflectDefsWith_tparams_length {formation : CheckFormation.Input}
    {guideOf : FunName → Option Check.Guide} {prog : Program} {U : ReflectUniverse} {R : ReflectEnv}
    {choice : FunName → Option DefaultMeasureChoice} {f : FunName} {r : LogicDef}
    (hl : (prog.reflectDefsWith formation guideOf U R choice).lookup f = some r) {dd : Def}
    (hd : prog.defs f = some dd) : r.tparams = dd.tparams.length := by
  obtain ⟨-, hrow⟩ := Program.reflectDefsWith_lookup_component hl
  unfold Program.reflectDefRow? at hrow
  split at hrow
  · cases hrow
  · rw [hd, Option.bind_some] at hrow
    obtain ⟨sig, -, hrow⟩ := Option.bind_eq_some_iff.mp hrow
    obtain ⟨m, -, hrow⟩ := Option.bind_eq_some_iff.mp hrow
    obtain ⟨g, -, hrow⟩ := Option.bind_eq_some_iff.mp hrow
    obtain ⟨o, -, rfl⟩ := Option.map_eq_some_iff.mp hrow
    rfl

/-- 名前付き関数の頭（辞書を持たない形）の検査の成功: 書いた型引数は型の注釈の検査に通る。 -/
theorem CheckArguments.head_funName_annotations {q : CheckFormation.Input} {D : Declarations} {B : Builtins}
    {sat : SatDec} {admits : AdmitsDec} {admitsR : RangeAdmitsDec} {caller : List Bool} {C : TypeCtx} {Γ : Ctx}
    {path : List Nat} {f : FunName} {ts : List Ty} {es : List Eff} {xs : List RangeIx} {g : HeadGuide} {t : Tel}
    {ds : List DictEv} {fd : FunDecl} (hf : D.funs f = some fd)
    (h : CheckArguments.head q D B sat admits admitsR caller C Γ path (.funName f ts es xs) g = some (t, ds)) :
    CheckFormation.annotations q D.core C Γ (path ++ [0]) ts = true := by
  cases g <;> simp only [CheckArguments.head, reduceCtorEq] at h
  cases hrs : closedRanges xs with
  | none => simp [hrs] at h
  | some rs =>
    simp only [hrs, hf, Option.bind_eq_bind, Option.bind_some] at h
    have h2 : (if (_ : Bool) = true then some ((_ : Tel), ([] : List DictEv)) else none) = some (t, ds) := h
    split at h2
    · next hok =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨-, -, -, -, -, hsig⟩ := hok
      simp only [CheckFormation.signatureInstance, Bool.and_eq_true] at hsig
      exact hsig.1.2.1
    · cases h2

/-- 型の注釈の列の検査に通る型は、範囲の変数を持たず、型変数と値の変数は文脈の中を指す（`CheckFormation.wfTy`）。 -/
theorem CheckFormation.annotations_wfTy {q : CheckFormation.Input} {P : Refinement.Program} {C : TypeCtx} {Γ : Ctx} :
    (path : List Nat) → (as : List Ty) → CheckFormation.annotations q P C Γ path as = true →
    ∀ a ∈ as, CheckFormation.wfTy q 0 C.length Γ.length a = true
  | _, [], _, a, ha => by cases ha
  | path, b :: as, h, a, ha => by
    simp only [CheckFormation.annotations, CheckFormation.annotation, Bool.and_eq_true] at h
    rcases List.mem_cons.mp ha with rfl | ha
    · exact h.1.1
    · exact CheckFormation.annotations_wfTy _ as h.2 a ha

/-- 名前付き関数の頭の検査の成功から、書いた型引数の整形式（範囲の変数なし、呼ぶ側の型パラメータと文脈の中）を得る。 -/
theorem Check.head_funName_typeArgsWF {q : Check.Input} {rows : List Bool} {C : TypeCtx} {Γ : Ctx} {path : List Nat}
    {f : FunName} {ts' : List Ty} {es : List Eff} {xs : List RangeIx} {h : Check.Hints} {i : Nat} {t : Tel}
    {ds : List DictEv} {fd : FunDecl} (hfd : q.D.funs f = some fd)
    (has : Ty.SupportList (· ∈ q.formation.atoms) ts')
    (hhd : Check.head q rows C Γ path (.funName f ts' es xs) h i = some (t, ds)) :
    ∀ a ∈ ts', a.WF 0 C.length Γ.length := by
  unfold Check.head at hhd
  have hann := CheckArguments.head_funName_annotations hfd hhd
  intro a ha
  exact CheckFormation.wfTy_sound (Ty.SupportList.iff.mp has a ha) (CheckFormation.annotations_wfTy _ _ hann a ha)

/-- 書いた型引数が呼ぶ側の型パラメータの下で整形式で、型パラメータに当てる型が閉じていれば、当てて範囲の変数を消した型も
整形式である（型変数を持たない）。 -/
theorem typeArgs_subst_eraseRanges_wf {ts ts' : List Ty} {nt nv : Nat} (hts : ∀ t ∈ ts, t.WF 0 0 0)
    (hto : ∀ t ∈ ts, t.Ordinary) (hl : nt ≤ ts.length) (hw : ∀ a ∈ ts', a.WF 0 nt nv) :
    ∀ a ∈ ts', ((a.subst ts []).eraseRanges).WF 0 0 nv := by
  intro a ha
  have hs : (a.subst ts []).WF 0 0 nv :=
    Ty.subst_wf ts [] (fun t ht => (hts t ht).weaken (Nat.le_refl 0) (Nat.zero_le nv))
      (by intro e he; cases he) hto a ((hw a ha).weaken hl (Nat.le_refl nv))
  exact Ty.wf_eraseRanges _ hs

/-- 呼出しの写しが成功する案内は、直接の呼出しの規則（`E_CallDirect`・`E_CallDirectValues`）の節点である（案内を剥いだ後）。 -/
theorem Check.call_funName_directGuide {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred} {f : FunName}
    {ts' : List Ty} {es : List Eff} {xs : List RangeIx} {labels : List (Option String)} {positions : List Nat}
    {args : Exprs} {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred}
    {R : Option Ty} {p : Position} {path' : List Nat} {a : Ty} {ε : Eff} {g : Check.Guide} {o : ReflectSlotOut}
    (hgp : g.reflectPeel = g)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path' (.call (.funName f ts' es xs) labels positions args) a ε g = true)
    (ho : (Expr.call (.funName f ts' es xs) labels positions args).reflectCases? B E path g = some o) :
    (∃ hh gs, g = .node .E_CallDirect hh gs) ∨ (∃ hh gs, g = .node .E_CallDirectValues hh gs) := by
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, -⟩ := Option.bind_eq_some_iff.mp ho
  rcases reflectCallGuide?_cases hgs with hdg | ⟨-, hsome, -⟩ | ⟨_, _, _, _, hf', -, -⟩ |
      ⟨_, _, _, _, _, hf', -, -⟩
  · rcases Check.Guide.reflectChildren_eq_some hdg with hu | ⟨r, hh, hr', hn, -⟩
    · rw [hgp] at hu
      subst hu
      rw [Check.checkExprAt.eq_def] at hc
      simp at hc
    · rw [hgp] at hn
      subst hn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl
      · exact .inl ⟨hh, _, rfl⟩
      · rw [Check.checkExprAt_call_external (.inl rfl) (.inl ⟨_, _, _, _, rfl⟩)] at hc
        cases hc
  · obtain ⟨cs0, hcs0⟩ := Option.isSome_iff_exists.mp hsome
    rcases Check.Guide.reflectChildren_eq_some hcs0 with hu | ⟨r, hh, hr', hn, -⟩
    · rw [hgp] at hu
      subst hu
      rw [Check.checkExprAt.eq_def] at hc
      simp at hc
    · rw [hgp] at hn
      subst hn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl
      · exact .inr ⟨hh, _, rfl⟩
      · rw [Check.checkExprAt_call_external (.inr rfl) (.inl ⟨_, _, _, _, rfl⟩)] at hc
        cases hc
  · cases hf'
  · cases hf'

/-- 宣言のある関数の呼出しの言明は、値の引数の局所の参照が文脈の中を指すことと、書いた型引数を当てて範囲の変数を消した型が
整形式であること（値の変数は文脈の長さの下）を仮定して示せばよい。どちらも直接の呼出しの規則の検査から出る。 -/
theorem Expr.MathMeaningAtIn.of_callChecked {Obs : MetricObligation → Prop} {cons : ConName → Option ConDecl}
    {ι : SymbolModel} {ts : List Ty} {η : ObservationEnvModel} {Q : CallCond} {B : ReflectBodyEnv} {E : ReflectTermEnv}
    {path : List Pred} {f : FunName} {ts' : List Ty} {es : List Eff} {xs : List RangeIx}
    {labels : List (Option String)} {positions : List Nat} {args : Exprs} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {fd : FunDecl}
    {ηΓ : ObservationEnvModel}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hfd : q.D.funs f = some fd) (hts : ∀ t ∈ ts, t.WF 0 0 0) (hto : ∀ t ∈ ts, t.Ordinary)
    (hCl : C.length ≤ ts.length) (has : Ty.SupportList (· ∈ q.formation.atoms) ts')
    (H : (∀ e ∈ args.reflectList, ∀ v, e.argValueOf? = some v → v.LocalsIn Γ) →
      (∀ a ∈ ts', ((a.subst ts []).eraseRanges).WF 0 0 Γ.length) →
      Expr.MathMeaningAtIn Obs cons ι ts η Q B (.call (.funName f ts' es xs) labels positions args) q rows Δ C Γ Φ R p
        E path ηΓ) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.call (.funName f ts' es xs) labels positions args) q rows Δ C Γ Φ R p
      E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_call B _ labels _ _)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  rcases Check.call_funName_directGuide hgp hc ho with ⟨hh, gs, rfl⟩ | ⟨hh, gs, rfl⟩
  · obtain ⟨ga, t, ds, rfl, hhd, -⟩ := Check.checkExprAt_callDirect_vals hc
    exact H (Check.checkExprAt_callDirect_localsIn hc)
      (typeArgs_subst_eraseRanges_wf hts hto hCl (Check.head_funName_typeArgsWF hfd has hhd)) path' _ a ε o ha hg hc
      ho hObs hcvr
  · obtain ⟨-, t, ds, vs, hhd, -⟩ := Check.checkExprAt_callDirectValues_vals hc
    exact H (Check.checkExprAt_callDirectValues_localsIn hc)
      (typeArgs_subst_eraseRanges_wf hts hto hCl (Check.head_funName_typeArgsWF hfd has hhd)) path' _ a ε o ha hg hc
      ho hObs hcvr

/-- 右辺が宣言のある関数の名前のパイプの言明は、書いた型引数を当てて範囲の変数を消した型が整形式であることを仮定して
示せばよい（`E_PipeApplyDirect` の検査から出る）。 -/
theorem Expr.MathMeaningAtIn.of_pipeChecked {Obs : MetricObligation → Prop} {cons : ConName → Option ConDecl}
    {ι : SymbolModel} {ts : List Ty} {η : ObservationEnvModel} {Q : CallCond} {B : ReflectBodyEnv} {E : ReflectTermEnv}
    {path : List Pred} {f : FunName} {ts' : List Ty} {es : List Eff} {xs : List RangeIx} {l : Expr}
    {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {fd : FunDecl}
    {ηΓ : ObservationEnvModel}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hfd : q.D.funs f = some fd) (hts : ∀ t ∈ ts, t.WF 0 0 0) (hto : ∀ t ∈ ts, t.Ordinary)
    (hCl : C.length ≤ ts.length) (has : Ty.SupportList (· ∈ q.formation.atoms) ts')
    (H : (∀ a ∈ ts', ((a.subst ts []).eraseRanges).WF 0 0 Γ.length) →
      Expr.MathMeaningAtIn Obs cons ι ts η Q B (.pipe l (.funName f ts' es xs)) q rows Δ C Γ Φ R p E path ηΓ) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.pipe l (.funName f ts' es xs)) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_pipe B _ _)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  have ho' := ho
  unfold Expr.reflectCases? at ho'
  obtain ⟨gs, hgs, -⟩ := Option.bind_eq_some_iff.mp ho'
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, -⟩
  · rw [hgp] at hu
    subst hu
    rw [Check.checkExprAt.eq_def] at hc
    simp at hc
  · rw [hgp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    obtain ⟨gl, t, ds, rfl, hhd, -⟩ := Check.checkExprAt_pipeApplyDirect_vals hc
    exact H (typeArgs_subst_eraseRanges_wf hts hto hCl (Check.head_funName_typeArgsWF hfd has hhd)) path' _ a ε o
      ha hg hc ho hObs hcvr

/-- 右辺が宣言のある関数の呼出しのパイプの言明は、書いた型引数を当てて範囲の変数を消した型が整形式であることを仮定して
示せばよい（`E_PipeCallDirect` の検査から出る）。 -/
theorem Expr.MathMeaningAtIn.of_pipeCallChecked {Obs : MetricObligation → Prop} {cons : ConName → Option ConDecl}
    {ι : SymbolModel} {ts : List Ty} {η : ObservationEnvModel} {Q : CallCond} {B : ReflectBodyEnv} {E : ReflectTermEnv}
    {path : List Pred} {f : FunName} {ts' : List Ty} {es : List Eff} {xs : List RangeIx} {l : Expr}
    {labels : List (Option String)} {positions : List Nat} {args : Exprs} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {fd : FunDecl}
    {ηΓ : ObservationEnvModel}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hfd : q.D.funs f = some fd) (hts : ∀ t ∈ ts, t.WF 0 0 0) (hto : ∀ t ∈ ts, t.Ordinary)
    (hCl : C.length ≤ ts.length) (has : Ty.SupportList (· ∈ q.formation.atoms) ts')
    (H : (∀ a ∈ ts', ((a.subst ts []).eraseRanges).WF 0 0 Γ.length) →
      Expr.MathMeaningAtIn Obs cons ι ts η Q B (.pipe l (.call (.funName f ts' es xs) labels positions args)) q rows Δ
        C Γ Φ R p E path ηΓ) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.pipe l (.call (.funName f ts' es xs) labels positions args)) q rows Δ C
      Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_pipe B _ _)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  have ho' := ho
  unfold Expr.reflectCases? at ho'
  obtain ⟨gs, hgs, -⟩ := Option.bind_eq_some_iff.mp ho'
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, -⟩
  · rw [hgp] at hu
    subst hu
    rw [Check.checkExprAt.eq_def] at hc
    simp at hc
  · rw [hgp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    obtain ⟨gl, ga, t, ds, rfl, hhd, -⟩ := Check.checkExprAt_pipeCallDirect_vals hc
    exact H (typeArgs_subst_eraseRanges_wf hts hto hCl (Check.head_funName_typeArgsWF hfd has hhd)) path' _ a ε o
      ha hg hc ho hObs hcvr

section
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {cons : ConName → Option ConDecl}
  {rows : List Bool} {C : TypeCtx} {Rf : ReflectEnv} {Ok : Check.Input → ReflectTermEnv → Prop}

/-! ## `@reflect` の関数の呼出しの段

`@reflect` の関数（同じ成分の関数を含む）の呼出しの段。値の引数の局所の参照が呼ぶ側の文脈で見えることと、書いた型引数を
当てて範囲の変数を消した型の整形式は、呼出しの検査から出す（`Expr.MathMeaningAtIn.of_callChecked`・
`Expr.MathMeaningAtIn.of_pipeChecked`・`Expr.MathMeaningAtIn.of_pipeCallChecked`）。呼ばれる側の宣言の事実と、入力と
写しの環境の事実は `Ok` から読む。呼ばれる側が本体の使う関数の集まりに在ること（`huse`）は段の仮定に置く。 -/

/-- `@reflect` の関数の呼出しの腕が入力と写しの環境に求める事実。 -/
structure ReflectCallFacts (cons : ConName → Option ConDecl) (prog : Program) (formation' : CheckFormation.Input)
    (U : ReflectUniverse) (fB f : FunName) (Renv : ReflectEnv) (q : Check.Input) (E : ReflectTermEnv) : Prop where
  hcons : cons = q.D.core.cons
  consFacts : ConsFieldsReadable q.D.core.cons ∧ ConsFieldsNoTVar q.D.core.cons ∧
    ∀ ι, DataTransport q.D.core.cons ι q.D.core
  agree : ReflectInputsAgree q (prog.reflectBodyEnv formation' U fB) E Renv
  sound : q.Sound
  sigEnv : E.sigOf = prog.reflectCallSig
  sig : ∃ sig, E.sigOf f = some sig
  decl : ∃ fd, q.D.funs f = some fd ∧ fd.dictParams = [] ∧ fd.params.length ≤ fd.names.length ∧
    (Ty.dependentFn (signatureTel fd.names fd.params fd.ret fd.eff)).WF fd.rangeParams.length fd.tparams.length 0 ∧
    (signatureTel fd.names fd.params fd.ret fd.eff).RowsIn (· < fd.neffs) ∧
    (∀ a ∈ fd.params, a.ReadPredsAt (fun _ _ => True)) ∧ fd.ret.ReadPredsAt (fun _ _ => True) ∧
    fd.ret.WF fd.rangeParams.length fd.tparams.length fd.params.length

/-- `@reflect` の関数の呼出し（`f(x, …)` の形）。 -/
theorem Expr.MathInv.callReflect {formation formation' : CheckFormation.Input}
    {guideOf : FunName → Option Check.Guide} {prog : Program} {U : ReflectUniverse} {Rd : ReflectEnv}
    {choice : FunName → Option DefaultMeasureChoice} {L : LogicDefs} (hLt : L = prog.reflectDefsWith formation guideOf U Rd choice)
    {fB : FunName} {dB : LogicDef} {dd : Def} (hdB : L.lookup fB = some dB) (hdd : prog.defs fB = some dd)
    (hdec : L.ObligationsDecrease cons) (hev : L.EvalGuardOk)
    {tsB : List Ty} {osB : List (Option Observation)} (hlB : tsB.length = dB.tparams)
    (hwB : ∀ t ∈ tsB, t.WF 0 0 0) (hoB : ∀ t ∈ tsB, t.Ordinary)
    (hargsB : MathArgs cons (L.standardModel.withTypeArgs (Ty.typeArgSorts tsB)) (dB.params.map (·.subst tsB [])) osB)
    (hrefsB : ∀ p ∈ dB.argumentRefinements,
      p.interpret (L.standardModel.withTypeArgs (Ty.typeArgSorts tsB)) (ObservationEnvModel.ofArgs osB) = true)
    (IH : ∀ g ts' os', RankLt (L.fuelRank g (Ty.typeArgSorts ts') os') (L.fuelRank fB (Ty.typeArgSorts tsB) osB) →
      (L.ArgsPre cons L.standardModel g ts' os' → ∃ N o, L.evalFuel N g (Ty.typeArgSorts ts') os' = some o) ∧
        L.ResultHoldsAt cons L.standardModel g ts' os')
    (hι : ι = L.standardModel.withTypeArgs (Ty.typeArgSorts tsB)) (hη0 : η = ObservationEnvModel.ofArgs osB)
    (hts : ts = tsB) (hCd : C = dd.tparams) (hpar : ∀ τs os, ι.apply (.param 0) τs os = none)
    (hwf : LogicDefs.reflectWellFormedOk L = true) (hap : ι.apply = L.standardModel.apply)
    {Renv : ReflectEnv} {f : FunName} {ts' : List Ty} {es : List Eff} {xs : List RangeIx}
    {labels : List (Option String)} {positions : List Nat} {args : Exprs} {d : LogicDef} (hd : L.lookup f = some d)
    (huse : f ∈ dd.body.reflectUses.funs)
    (hfacts : ∀ q E, Ok q E → ReflectCallFacts cons prog formation' U fB f Renv q E)
    (ih : ∀ e ∈ args.reflectList, Expr.MathInv (fun ob => ob.eraseRanges ∈ dB.obligations) cons ι ts η
      (fun g s a => L.CallArgsPre cons ι η g s a ∧ L.CallCovered dB ι η g s a) (prog.reflectBodyEnv formation' U fB)
      rows C Rf Ok e) :
    Expr.MathInv (fun ob => ob.eraseRanges ∈ dB.obligations) cons ι ts η
      (fun g s a => L.CallArgsPre cons ι η g s a ∧ L.CallCovered dB ι η g s a) (prog.reflectBodyEnv formation' U fB)
      rows C Rf Ok (.call (.funName f ts' es xs) labels positions args) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  have F := hfacts q E k.ok
  obtain ⟨fd, hfd, hfx⟩ := F.decl
  obtain ⟨sig, hsig⟩ := F.sig
  have hCl : C.length ≤ ts.length :=
    Nat.le_of_eq (by rw [hCd, hts, hlB, Program.reflectDefsWith_tparams_length (by rw [← hLt]; exact hdB) hdd])
  have hwT : ∀ t ∈ ts, t.WF 0 0 0 := by rw [hts]; exact hwB
  have hoT : ∀ t ∈ ts, t.Ordinary := by rw [hts]; exact hoB
  have hargs := (Check.ExprSupport.callFunName_inputs hs).2.2.2
  simp only [Expr.reflectOk, Bool.and_eq_true] at ho
  refine Expr.MathMeaningAtIn.of_callChecked k.reading k.transport k.subst k.facts hfd hwT hoT hCl
    (Check.ExprSupport.callFunName_inputs hs).1 (fun hlv hasw => ?_)
  exact Expr.MathMeaningAtIn.callReflect_inBody_ofFacts hLt hdB hdd hdec hev hlB hwB hoB hargsB hrefsB IH hι hη0
    F.sigEnv huse k.reading F.consFacts hpar F.agree k.ctx hfd F.sound hs hfx hasw k.subst k.facts k.locals k.calls
    k.path F.hcons hlv (fun e he _ => Expr.MathInv.mem_other ih hargs ho.2 k e he) hsig hwf hd hap hts hCd

/-- 右辺が `@reflect` の関数の名前のパイプ（`l |> f` の形）。 -/
theorem Expr.MathInv.pipeReflect {formation formation' : CheckFormation.Input}
    {guideOf : FunName → Option Check.Guide} {prog : Program} {U : ReflectUniverse} {Rd : ReflectEnv}
    {choice : FunName → Option DefaultMeasureChoice} {L : LogicDefs} (hLt : L = prog.reflectDefsWith formation guideOf U Rd choice)
    {fB : FunName} {dB : LogicDef} {dd : Def} (hdB : L.lookup fB = some dB) (hdd : prog.defs fB = some dd)
    (hdec : L.ObligationsDecrease cons) (hev : L.EvalGuardOk)
    {tsB : List Ty} {osB : List (Option Observation)} (hlB : tsB.length = dB.tparams)
    (hwB : ∀ t ∈ tsB, t.WF 0 0 0) (hoB : ∀ t ∈ tsB, t.Ordinary)
    (hargsB : MathArgs cons (L.standardModel.withTypeArgs (Ty.typeArgSorts tsB)) (dB.params.map (·.subst tsB [])) osB)
    (hrefsB : ∀ p ∈ dB.argumentRefinements,
      p.interpret (L.standardModel.withTypeArgs (Ty.typeArgSorts tsB)) (ObservationEnvModel.ofArgs osB) = true)
    (IH : ∀ g ts' os', RankLt (L.fuelRank g (Ty.typeArgSorts ts') os') (L.fuelRank fB (Ty.typeArgSorts tsB) osB) →
      (L.ArgsPre cons L.standardModel g ts' os' → ∃ N o, L.evalFuel N g (Ty.typeArgSorts ts') os' = some o) ∧
        L.ResultHoldsAt cons L.standardModel g ts' os')
    (hι : ι = L.standardModel.withTypeArgs (Ty.typeArgSorts tsB)) (hη0 : η = ObservationEnvModel.ofArgs osB)
    (hts : ts = tsB) (hCd : C = dd.tparams) (hpar : ∀ τs os, ι.apply (.param 0) τs os = none)
    (hwf : LogicDefs.reflectWellFormedOk L = true) (hap : ι.apply = L.standardModel.apply)
    {Renv : ReflectEnv} {f : FunName} {ts' : List Ty} {es : List Eff} {xs : List RangeIx} {l : Expr} {d : LogicDef}
    (hd : L.lookup f = some d) (huse : f ∈ dd.body.reflectUses.funs)
    (hfacts : ∀ q E, Ok q E → ReflectCallFacts cons prog formation' U fB f Renv q E)
    (ihl : Expr.MathInv (fun ob => ob.eraseRanges ∈ dB.obligations) cons ι ts η
      (fun g s a => L.CallArgsPre cons ι η g s a ∧ L.CallCovered dB ι η g s a) (prog.reflectBodyEnv formation' U fB)
      rows C Rf Ok l) :
    Expr.MathInv (fun ob => ob.eraseRanges ∈ dB.obligations) cons ι ts η
      (fun g s a => L.CallArgsPre cons ι η g s a ∧ L.CallCovered dB ι η g s a) (prog.reflectBodyEnv formation' U fB)
      rows C Rf Ok (.pipe l (.funName f ts' es xs)) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  have F := hfacts q E k.ok
  obtain ⟨fd, hfd, hfx⟩ := F.decl
  obtain ⟨sig, hsig⟩ := F.sig
  have hCl : C.length ≤ ts.length :=
    Nat.le_of_eq (by rw [hCd, hts, hlB, Program.reflectDefsWith_tparams_length (by rw [← hLt]; exact hdB) hdd])
  have hwT : ∀ t ∈ ts, t.WF 0 0 0 := by rw [hts]; exact hwB
  have hoT : ∀ t ∈ ts, t.Ordinary := by rw [hts]; exact hoB
  simp only [Expr.reflectOk, Bool.and_eq_true] at ho
  refine Expr.MathMeaningAtIn.of_pipeChecked k.reading k.transport k.subst k.facts hfd hwT hoT hCl hs.2.1
    (fun hasw => ?_)
  exact Expr.MathMeaningAtIn.pipeReflect_inBody_ofFacts hLt hdB hdd hdec hev hlB hwB hoB hargsB hrefsB IH hι hη0
    F.sigEnv huse k.reading F.consFacts hpar F.agree k.ctx hfd F.sound hs hfx hasw k.subst k.facts k.calls k.path
    F.hcons (ihl q Δ Γ Φ R .other E path ηΓ hs.1 ho.2 k) hsig hwf hd hap hts hCd

/-- 右辺が `@reflect` の関数の呼出しのパイプ（`l |> f(x, …)` の形）。 -/
theorem Expr.MathInv.pipeCallReflect {formation formation' : CheckFormation.Input}
    {guideOf : FunName → Option Check.Guide} {prog : Program} {U : ReflectUniverse} {Rd : ReflectEnv}
    {choice : FunName → Option DefaultMeasureChoice} {L : LogicDefs} (hLt : L = prog.reflectDefsWith formation guideOf U Rd choice)
    {fB : FunName} {dB : LogicDef} {dd : Def} (hdB : L.lookup fB = some dB) (hdd : prog.defs fB = some dd)
    (hdec : L.ObligationsDecrease cons) (hev : L.EvalGuardOk)
    {tsB : List Ty} {osB : List (Option Observation)} (hlB : tsB.length = dB.tparams)
    (hwB : ∀ t ∈ tsB, t.WF 0 0 0) (hoB : ∀ t ∈ tsB, t.Ordinary)
    (hargsB : MathArgs cons (L.standardModel.withTypeArgs (Ty.typeArgSorts tsB)) (dB.params.map (·.subst tsB [])) osB)
    (hrefsB : ∀ p ∈ dB.argumentRefinements,
      p.interpret (L.standardModel.withTypeArgs (Ty.typeArgSorts tsB)) (ObservationEnvModel.ofArgs osB) = true)
    (IH : ∀ g ts' os', RankLt (L.fuelRank g (Ty.typeArgSorts ts') os') (L.fuelRank fB (Ty.typeArgSorts tsB) osB) →
      (L.ArgsPre cons L.standardModel g ts' os' → ∃ N o, L.evalFuel N g (Ty.typeArgSorts ts') os' = some o) ∧
        L.ResultHoldsAt cons L.standardModel g ts' os')
    (hι : ι = L.standardModel.withTypeArgs (Ty.typeArgSorts tsB)) (hη0 : η = ObservationEnvModel.ofArgs osB)
    (hts : ts = tsB) (hCd : C = dd.tparams) (hpar : ∀ τs os, ι.apply (.param 0) τs os = none)
    (hwf : LogicDefs.reflectWellFormedOk L = true) (hap : ι.apply = L.standardModel.apply)
    {Renv : ReflectEnv} {f : FunName} {ts' : List Ty} {es : List Eff} {xs : List RangeIx} {l : Expr}
    {labels : List (Option String)} {positions : List Nat} {args : Exprs} {d : LogicDef}
    (hd : L.lookup f = some d) (huse : f ∈ dd.body.reflectUses.funs)
    (hfacts : ∀ q E, Ok q E → ReflectCallFacts cons prog formation' U fB f Renv q E)
    (ihl : Expr.MathInv (fun ob => ob.eraseRanges ∈ dB.obligations) cons ι ts η
      (fun g s a => L.CallArgsPre cons ι η g s a ∧ L.CallCovered dB ι η g s a) (prog.reflectBodyEnv formation' U fB)
      rows C Rf Ok l)
    (ih : ∀ e ∈ args.reflectList, Expr.MathInv (fun ob => ob.eraseRanges ∈ dB.obligations) cons ι ts η
      (fun g s a => L.CallArgsPre cons ι η g s a ∧ L.CallCovered dB ι η g s a) (prog.reflectBodyEnv formation' U fB)
      rows C Rf Ok e) :
    Expr.MathInv (fun ob => ob.eraseRanges ∈ dB.obligations) cons ι ts η
      (fun g s a => L.CallArgsPre cons ι η g s a ∧ L.CallCovered dB ι η g s a) (prog.reflectBodyEnv formation' U fB)
      rows C Rf Ok (.pipe l (.call (.funName f ts' es xs) labels positions args)) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  have F := hfacts q E k.ok
  obtain ⟨fd, hfd, hfx⟩ := F.decl
  obtain ⟨sig, hsig⟩ := F.sig
  have hCl : C.length ≤ ts.length :=
    Nat.le_of_eq (by rw [hCd, hts, hlB, Program.reflectDefsWith_tparams_length (by rw [← hLt]; exact hdB) hdd])
  have hwT : ∀ t ∈ ts, t.WF 0 0 0 := by rw [hts]; exact hwB
  have hoT : ∀ t ∈ ts, t.Ordinary := by rw [hts]; exact hoB
  have ho' : (l.reflectOk Rf false = true) ∧ args.reflectOk Rf = true := by
    simp only [Expr.reflectOk, Bool.and_eq_true] at ho
    refine ⟨ho.1.2, ?_⟩
    simpa using ho.2
  refine Expr.MathMeaningAtIn.of_pipeCallChecked k.reading k.transport k.subst k.facts hfd hwT hoT hCl
    (Check.ExprSupport.callFunName_inputs hs.2).1 (fun hasw => ?_)
  exact Expr.MathMeaningAtIn.pipeCallReflect_inBody_ofFacts hLt hdB hdd hdec hev hlB hwB hoB hargsB hrefsB IH hι
    hη0 F.sigEnv huse k.reading F.consFacts hpar F.agree k.ctx hfd F.sound hs hfx hasw k.subst k.facts k.calls k.path
    F.hcons (ihl q Δ Γ Φ R .other E path ηΓ hs.1 ho'.1 k)
    (Expr.MathInv.mem_other ih (Check.ExprSupport.callFunName_inputs hs.2).2.2.2 ho'.2 k) hsig hwf hd hap hts hCd

end

section
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}
  {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv} {rows : List Bool} {C : TypeCtx}
  {Rf : ReflectEnv} {Ok : Check.Input → ReflectTermEnv → Prop}

/-! ## 呼出しの位置の列を呼ばれる側の仮引数の数で決める段 -/

theorem telBinders_normWith (s : List Atom) : (t : Tel) → telBinders (Tel.normWith s t) = telBinders t
  | .done _ _ => by simp [Tel.normWith, telBinders]
  | .param _ _ t => by simp [Tel.normWith, telBinders, telBinders_normWith s t]

theorem telBinders_instTel (q : CheckFormation.Input) (t : Tel) (ts : List Ty) (es : List Eff) :
    telBinders (CheckFormation.instTel q t ts es) = telBinders t := by
  unfold CheckFormation.instTel
  rw [telBinders_normWith, telBinders_rawBind]

theorem telBinders_functionRangeTel (q : CheckFormation.Input) (rs : List RangeExpr) (t : Tel) :
    telBinders (CheckArguments.functionRangeTel q rs t) = telBinders t := by
  cases rs with
  | nil => rfl
  | cons r rs =>
    simp only [CheckArguments.functionRangeTel, CheckFormation.instRangeTel]
    rw [telBinders_normWith, telBinders_rawBind]

/-- 名前付き関数の頭（辞書を持たない形）の検査の成功: 頭の依存列の束縛の数は宣言の仮引数の数で、辞書の証拠は無い。 -/
theorem CheckArguments.head_funName_arity {q : CheckFormation.Input} {D : Declarations} {B : Builtins}
    {sat : SatDec} {admits : AdmitsDec} {admitsR : RangeAdmitsDec} {caller : List Bool} {C : TypeCtx} {Γ : Ctx}
    {path : List Nat} {f : FunName} {ts : List Ty} {es : List Eff} {xs : List RangeIx} {g : HeadGuide} {t : Tel}
    {ds : List DictEv} {fd : FunDecl} (hf : D.funs f = some fd)
    (h : CheckArguments.head q D B sat admits admitsR caller C Γ path (.funName f ts es xs) g = some (t, ds)) :
    ds = [] ∧ telBinders t = fd.params.length := by
  cases g <;> simp only [CheckArguments.head, reduceCtorEq] at h
  cases hrs : closedRanges xs with
  | none => simp [hrs] at h
  | some rs =>
    simp only [hrs, hf, Option.bind_eq_bind, Option.bind_some] at h
    have h2 : (if (_ : Bool) = true then some ((_ : Tel), ([] : List DictEv)) else none) = some (t, ds) := h
    split at h2
    · next hok =>
      cases h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨-, hdict, hnw, -, -, -⟩ := hok
      refine ⟨rfl, ?_⟩
      rw [telBinders_instTel, telBinders_functionRangeTel, FunDecl.tel_of_dictParams_nil hdict]
      have hl : fd.names.length = fd.params.length := by
        simpa [NamesWF, FunDecl.coreNames, FunDecl.coreParams, FunDecl.dictTys, internalNames, hdict] using hnw.1
      exact telBinders_signatureTel _ _ _ _ hl
    · cases h2

/-- 直接の呼出しの検査（`E_CallDirect`）が通れば、位置の列は宣言の仮引数の位置の並べ替えで、引数の数は位置の数である。 -/
theorem Check.checkExprAt_callDirect_shape {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {f : FunName} {ts' : List Ty}
    {es : List Eff} {xs : List RangeIx} {labels : List (Option String)} {positions : List Nat} {args : Exprs}
    {a : Ty} {ε : Eff} {hh : Check.Hints} {gs : List Check.Guide} {fd : FunDecl}
    (hfd : q.D.funs f = some fd)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.call (.funName f ts' es xs) labels positions args) a ε
      (.node .E_CallDirect hh gs) = true) :
    positions.Perm (List.range fd.params.length) ∧ args.length = positions.length := by
  rw [Check.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · rename_i f' labels' positions' args' ga' heq
    simp only [Expr.call.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    split at hc
    · rename_i t ds hhd
      simp only [Check.allChecks, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨_, hlen⟩, hok, -⟩ := hc
      unfold Check.head at hhd
      obtain ⟨rfl, hb⟩ := CheckArguments.head_funName_arity hfd hhd
      have hperm := hok.2.2.2.1
      simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.length_nil, Nat.sub_zero, hb] at hperm
      exact ⟨hperm, hlen⟩
    · cases hc
  · cases hc

/-- 全値の直接の呼出しの検査（`E_CallDirectValues`）が通れば、位置の列は宣言の仮引数の位置の並べ替えで、引数の数は位置の数
である。 -/
theorem Check.checkExprAt_callDirectValues_shape {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx}
    {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {f : FunName}
    {ts' : List Ty} {es : List Eff} {xs : List RangeIx} {labels : List (Option String)} {positions : List Nat}
    {args : Exprs} {a : Ty} {ε : Eff} {hh : Check.Hints} {gs : List Check.Guide} {fd : FunDecl}
    (hfd : q.D.funs f = some fd)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.call (.funName f ts' es xs) labels positions args) a ε
      (.node .E_CallDirectValues hh gs) = true) :
    positions.Perm (List.range fd.params.length) ∧ args.length = positions.length := by
  rw [Check.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · rename_i f' labels' positions' args' heq
    simp only [Expr.call.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    split at hc
    · rename_i t ds vs hhd hv
      simp only [Bool.and_eq_true, Check.allChecks, decide_eq_true_eq] at hc
      obtain ⟨hcount, hok, -⟩ := hc
      unfold Check.head at hhd
      obtain ⟨rfl, hb⟩ := CheckArguments.head_funName_arity hfd hhd
      have hperm := hok.2.2.2.1
      simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.length_nil, Nat.sub_zero, hb] at hperm
      obtain ⟨_, -, hvals⟩ := callValues_eq_some hv
      have hav := (planValues?_argValues_zero _ hvals).2
      refine ⟨hperm, ?_⟩
      rw [← hcount, ← hav, argValues_argPlan_length]
    · cases hc
  · cases hc

/-- 宣言の仮引数が一つの関数の呼出しの言明は、一つの引数を位置 0 に置く形の言明から出る（位置の列と引数の数は呼出しの検査が
決める）。 -/
theorem Expr.MathMeaningAtIn.of_callArity1 {Obs : MetricObligation → Prop} {cons : ConName → Option ConDecl}
    {ι : SymbolModel} {ts : List Ty} {η : ObservationEnvModel} {Q : CallCond} {B : ReflectBodyEnv} {E : ReflectTermEnv}
    {path : List Pred} {f : FunName} {ts' : List Ty} {es : List Eff} {xs : List RangeIx}
    {labels : List (Option String)} {positions : List Nat} {args : Exprs} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {fd : FunDecl}
    {ηΓ : ObservationEnvModel}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hfd : q.D.funs f = some fd) (hone : fd.params.length = 1)
    (H : ∀ e, positions = [0] → args = .cons e .nil →
      Expr.MathMeaningAtIn Obs cons ι ts η Q B (.call (.funName f ts' es xs) labels [0] (.cons e .nil)) q rows Δ C Γ Φ
        R p E path ηΓ) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.call (.funName f ts' es xs) labels positions args) q rows Δ C Γ Φ R p
      E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_call B _ labels _ _)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  have hshape : positions.Perm (List.range fd.params.length) ∧ args.length = positions.length := by
    rcases Check.call_funName_directGuide hgp hc ho with ⟨hh, gs, rfl⟩ | ⟨hh, gs, rfl⟩
    · exact Check.checkExprAt_callDirect_shape hfd hc
    · exact Check.checkExprAt_callDirectValues_shape hfd hc
  obtain ⟨hperm, hlen⟩ := hshape
  rw [hone] at hperm
  have hp0 : positions = [0] := List.perm_singleton.mp hperm
  subst hp0
  cases args with
  | nil => simp [Exprs.length] at hlen
  | cons e rest =>
    cases rest with
    | cons _ _ => simp [Exprs.length] at hlen
    | nil => exact H e rfl rfl path' g a ε o ha hg hc ho hObs hcvr

/-! ## 仮引数が一つの組込みの関数の呼出しの位置の列 -/

/-- 組込みの関数の頭の検査の成功: 頭の依存列の束縛の数は署名の仮引数の数で、辞書の証拠は無い。 -/
theorem CheckArguments.head_primName_arity {q : CheckFormation.Input} {D : Declarations} {B : Builtins}
    {sat : SatDec} {admits : AdmitsDec} {admitsR : RangeAdmitsDec} {caller : List Bool} {C : TypeCtx} {Γ : Ctx}
    {path : List Nat} {b : PrimName} {ts : List Ty} {es : List Eff} {xs : List RangeIx} {g : HeadGuide} {t : Tel}
    {ds : List DictEv}
    (h : CheckArguments.head q D B sat admits admitsR caller C Γ path (.primName b ts es xs) g = some (t, ds)) :
    ds = [] ∧ ∃ sg, B.sig b = some sg ∧ telBinders t = sg.params.length := by
  cases g <;> simp only [CheckArguments.head, reduceCtorEq] at h
  cases hrs : closedRanges xs with
  | none => simp [hrs] at h
  | some rs =>
    cases hsg : B.sig b with
    | none => simp [hrs, hsg] at h
    | some sg =>
      simp only [hrs, hsg, Option.bind_eq_bind, Option.bind_some] at h
      have h2 : (if (_ : Bool) = true then some ((_ : Tel), ([] : List DictEv)) else none) = some (t, ds) := h
      split at h2
      · next hok =>
        cases h2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        obtain ⟨-, hnw, -⟩ := hok
        refine ⟨rfl, sg, rfl, ?_⟩
        rw [telBinders_instTel]
        simp only [CheckFormation.instRangeTel]
        rw [telBinders_normWith, telBinders_rawBind]
        exact telBinders_signatureTel _ _ _ _ hnw.1
      · cases h2

/-- 直接の呼出しの検査（`E_CallDirect`）が組込みの関数で通れば、位置の列は組込みの関数の署名の仮引数の位置の並べ替えで、引数の数は位置の数である。 -/
theorem Check.checkExprAt_callDirect_shapePrim {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {b : PrimName} {ts' : List Ty}
    {es : List Eff} {xs : List RangeIx} {labels : List (Option String)} {positions : List Nat} {args : Exprs}
    {a : Ty} {ε : Eff} {hh : Check.Hints} {gs : List Check.Guide} {sg : PrimSig}
    (hsg : q.B.sig b = some sg)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.call (.primName b ts' es xs) labels positions args) a ε
      (.node .E_CallDirect hh gs) = true) :
    positions.Perm (List.range sg.params.length) ∧ args.length = positions.length := by
  rw [Check.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · rename_i f' labels' positions' args' ga' heq
    simp only [Expr.call.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    split at hc
    · rename_i t ds hhd
      simp only [Check.allChecks, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨_, hlen⟩, hok, -⟩ := hc
      unfold Check.head at hhd
      obtain ⟨rfl, sg', hsg', hb⟩ := CheckArguments.head_primName_arity hhd
      rw [hsg] at hsg'
      cases hsg'
      have hperm := hok.2.2.2.1
      simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.length_nil, Nat.sub_zero, hb] at hperm
      exact ⟨hperm, hlen⟩
    · cases hc
  · cases hc

/-- 全値の直接の呼出しの検査（`E_CallDirectValues`）が組込みの関数で通れば、位置の列は組込みの関数の署名の仮引数の位置の並べ替えで、引数の数は位置の数
である。 -/
theorem Check.checkExprAt_callDirectValues_shapePrim {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx}
    {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {b : PrimName}
    {ts' : List Ty} {es : List Eff} {xs : List RangeIx} {labels : List (Option String)} {positions : List Nat}
    {args : Exprs} {a : Ty} {ε : Eff} {hh : Check.Hints} {gs : List Check.Guide} {sg : PrimSig}
    (hsg : q.B.sig b = some sg)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.call (.primName b ts' es xs) labels positions args) a ε
      (.node .E_CallDirectValues hh gs) = true) :
    positions.Perm (List.range sg.params.length) ∧ args.length = positions.length := by
  rw [Check.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · rename_i f' labels' positions' args' heq
    simp only [Expr.call.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    split at hc
    · rename_i t ds vs hhd hv
      simp only [Bool.and_eq_true, Check.allChecks, decide_eq_true_eq] at hc
      obtain ⟨hcount, hok, -⟩ := hc
      unfold Check.head at hhd
      obtain ⟨rfl, sg', hsg', hb⟩ := CheckArguments.head_primName_arity hhd
      rw [hsg] at hsg'
      cases hsg'
      have hperm := hok.2.2.2.1
      simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.length_nil, Nat.sub_zero, hb] at hperm
      obtain ⟨_, -, hvals⟩ := callValues_eq_some hv
      have hav := (planValues?_argValues_zero _ hvals).2
      refine ⟨hperm, ?_⟩
      rw [← hcount, ← hav, argValues_argPlan_length]
    · cases hc
  · cases hc


/-- `String.charactersIn` でない組込みの関数の呼出しの写しが成功する案内は、直接の呼出しの規則の節点である。 -/
theorem Check.call_primName_directGuide {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred} {b : PrimName}
    {ts' : List Ty} {es : List Eff} {xs : List RangeIx} {labels : List (Option String)} {positions : List Nat}
    {args : Exprs} {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred}
    {R : Option Ty} {p : Position} {path' : List Nat} {a : Ty} {ε : Eff} {g : Check.Guide} {o : ReflectSlotOut}
    (hb : b ≠ "String.charactersIn") (hgp : g.reflectPeel = g)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path' (.call (.primName b ts' es xs) labels positions args) a ε g = true)
    (ho : (Expr.call (.primName b ts' es xs) labels positions args).reflectCases? B E path g = some o) :
    (∃ hh gs, g = .node .E_CallDirect hh gs) ∨ (∃ hh gs, g = .node .E_CallDirectValues hh gs) := by
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, -⟩ := Option.bind_eq_some_iff.mp ho
  rcases reflectCallGuide?_cases hgs with hdg | ⟨-, hsome, -⟩ | ⟨_, _, _, _, hf', -, -⟩ |
      ⟨_, _, _, _, _, hf', -, -⟩
  · rcases Check.Guide.reflectChildren_eq_some hdg with hu | ⟨r, hh, hr', hn, -⟩
    · rw [hgp] at hu
      subst hu
      rw [Check.checkExprAt.eq_def] at hc
      simp at hc
    · rw [hgp] at hn
      subst hn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl
      · exact .inl ⟨hh, _, rfl⟩
      · rw [Check.checkExprAt_call_external (.inl rfl) (.inr ⟨_, _, _, _, rfl⟩)] at hc
        cases hc
  · obtain ⟨cs0, hcs0⟩ := Option.isSome_iff_exists.mp hsome
    rcases Check.Guide.reflectChildren_eq_some hcs0 with hu | ⟨r, hh, hr', hn, -⟩
    · rw [hgp] at hu
      subst hu
      rw [Check.checkExprAt.eq_def] at hc
      simp at hc
    · rw [hgp] at hn
      subst hn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl
      · exact .inr ⟨hh, _, rfl⟩
      · rw [Check.checkExprAt_call_external (.inr rfl) (.inr ⟨_, _, _, _, rfl⟩)] at hc
        cases hc
  · simp only [Expr.primName.injEq] at hf'
    exact absurd hf'.1 hb
  · simp only [Expr.primName.injEq] at hf'
    exact absurd hf'.1 hb

/-- 仮引数が一つの組込みの関数（`String.charactersIn` でない）の呼出しの言明は、一つの引数を位置 0 に置く形の言明から出る。 -/
theorem Expr.MathMeaningAtIn.of_callPrimArity1 {Obs : MetricObligation → Prop} {cons : ConName → Option ConDecl}
    {ι : SymbolModel} {ts : List Ty} {η : ObservationEnvModel} {Q : CallCond} {B : ReflectBodyEnv} {E : ReflectTermEnv}
    {path : List Pred} {b : PrimName} {ts' : List Ty} {es : List Eff} {xs : List RangeIx}
    {labels : List (Option String)} {positions : List Nat} {args : Exprs} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {sg : PrimSig}
    {ηΓ : ObservationEnvModel}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hb : b ≠ "String.charactersIn") (hsg : q.B.sig b = some sg) (hone : sg.params.length = 1)
    (H : ∀ e, positions = [0] → args = .cons e .nil →
      Expr.MathMeaningAtIn Obs cons ι ts η Q B (.call (.primName b ts' es xs) labels [0] (.cons e .nil)) q rows Δ C Γ Φ
        R p E path ηΓ) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.call (.primName b ts' es xs) labels positions args) q rows Δ C Γ Φ R p
      E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_call B _ labels _ _)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  have hshape : positions.Perm (List.range sg.params.length) ∧ args.length = positions.length := by
    rcases Check.call_primName_directGuide hb hgp hc ho with ⟨hh, gs, rfl⟩ | ⟨hh, gs, rfl⟩
    · exact Check.checkExprAt_callDirect_shapePrim hsg hc
    · exact Check.checkExprAt_callDirectValues_shapePrim hsg hc
  obtain ⟨hperm, hlen⟩ := hshape
  rw [hone] at hperm
  have hp0 : positions = [0] := List.perm_singleton.mp hperm
  subst hp0
  cases args with
  | nil => simp [Exprs.length] at hlen
  | cons e rest =>
    cases rest with
    | cons _ _ => simp [Exprs.length] at hlen
    | nil => exact H e rfl rfl path' g a ε o ha hg hc ho hObs hcvr

/-! ## 子の場合の直積の長さ

呼ばれる側の仮引数の数と違う数の引数を写すと節点の項が作れないこと（写しが失敗する場合）を述べるための、直積の補題。 -/

/-- 子の場合の直積の各組は、子の数だけの値を持つ。 -/
theorem reflectProduct_length : (children : List (List ReflectSlotCase)) →
    ∀ x ∈ reflectProduct children, x.2.length = children.length
  | [], x, hx => by simp [reflectProduct] at hx; subst hx; rfl
  | cs :: rest, x, hx => by
    simp only [reflectProduct, List.mem_flatMap, List.mem_map] at hx
    obtain ⟨⟨g, t, a⟩, -, ⟨g', xs⟩, hm, rfl⟩ := hx
    simp [reflectProduct_length rest _ hm]

/-- 子の場合の列が全て空でなければ、直積も空でない。 -/
theorem reflectProduct_ne_nil : (children : List (List ReflectSlotCase)) → (∀ c ∈ children, c ≠ []) →
    reflectProduct children ≠ []
  | [], _ => by simp [reflectProduct]
  | cs :: rest, h => by
    obtain ⟨⟨g, t, a⟩, cs', rfl⟩ := List.exists_cons_of_ne_nil (h cs (by simp))
    obtain ⟨⟨g', xs⟩, rest', hr⟩ := List.exists_cons_of_ne_nil
      (reflectProduct_ne_nil rest (fun c hc => h c (by simp [hc])))
    simp [reflectProduct, hr]

/-- 直積の組の数の値から述語を作れなければ（直積が空でないとき）、節点の述語の写しは失敗する。 -/
theorem reflectCombinePred_none_of_length {children : List (List ReflectSlotCase)}
    {build : List ReflectValue → Option Pred} (hne : ∀ c ∈ children, c ≠ [])
    (hb : ∀ xs : List ReflectValue, xs.length = children.length → build xs = none) :
    reflectCombinePred children build = none := by
  unfold reflectCombinePred
  obtain ⟨x, rest, hx⟩ := List.exists_cons_of_ne_nil (reflectProduct_ne_nil children hne)
  have hl := reflectProduct_length children x (by simp [hx])
  rw [hx]
  simp [List.mapM_cons, hb x.2 hl]

/-- 直積の組の数の値から項を作れなければ（直積が空でないとき）、節点の項の写しは失敗する。 -/
theorem reflectCombine_none_of_length {children : List (List ReflectSlotCase)}
    {build : List ReflectValue → Option ReflectValue} (hne : ∀ c ∈ children, c ≠ [])
    (hb : ∀ xs : List ReflectValue, xs.length = children.length → build xs = none) :
    reflectCombine children build = none := by
  unfold reflectCombine reflectCombineProd
  obtain ⟨x, rest, hx⟩ := List.exists_cons_of_ne_nil (reflectProduct_ne_nil children hne)
  have hl := reflectProduct_length children x (by simp [hx])
  rw [hx]
  simp [List.mapM_cons, hb x.2 hl]

/-- 場合の言明が成り立つ場合の列は空でない。 -/
theorem ReflectCasesMeaning.ne_nil {ι : SymbolModel} {η : ObservationEnvModel} {Q : CallCond}
    {M : Option Observation → Prop} {cs : List ReflectSlotCase} (h : ReflectCasesMeaning ι η Q M cs) : cs ≠ [] := by
  obtain ⟨-, ⟨c, hc, -⟩, -⟩ := h
  rintro rfl
  cases hc

/-- 判定の関数の呼出しの写しは、子が一つでなければ（子の場合の列が全て空でないとき）失敗する。 -/
theorem reflectCallOut?_tester_none_of_length {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred}
    {fn : FunName} {c : ConName} {ts' : List Ty} {es : List Eff} {xs : List RangeIx} {positions : List Nat}
    {srcs : List Expr} {os : List ReflectSlotOut} (ht : B.testerOf fn = some c) (hs : E.sigOf fn = none)
    (hne : ∀ o ∈ os, o.cases ≠ []) (hlen : os.length ≠ 1) :
    reflectCallOut? B E path (.funName fn ts' es xs) positions srcs os = none := by
  unfold reflectCallOut?
  simp only [reflectOuts, ht, hs]
  rw [reflectCombinePred_none_of_length (by simpa using hne)]
  · rfl
  · intro vs hvs
    simp only [List.length_map] at hvs
    match vs, hvs with
    | [], _ => rfl
    | [_], h => exact absurd h.symm hlen
    | (a, _) :: _ :: _, _ => cases a <;> rfl

/-- 観測の列への写しは長さを保つ。 -/
theorem reflectValues_observed_length : (vs : List ReflectValue) → ∀ {ys : List (Term × ErasedTy)},
    vs.mapM ReflectValue.observed? = some ys → ys.length = vs.length
  | [], ys, h => by simp at h; subst h; rfl
  | v :: vs, ys, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨y, -, ys', hys', rfl⟩ := h
    simp [reflectValues_observed_length vs hys']

/-- 名前の呼出しの項は、`@reflect` の署名の無い名前では、値が一つでなければ作れない。 -/
theorem ReflectTermEnv.funCall?_none_of_length {E : ReflectTermEnv} {fn : FunName} {ts' : List Ty}
    {positions : List Nat} {vs : List ReflectValue} (hs : E.sigOf fn = none) (hl : vs.length ≠ 1) :
    E.funCall? fn ts' positions vs = none := by
  have hc : E.call? fn ts' positions vs = none := by simp [ReflectTermEnv.call?, hs]
  have ha : E.accessor? fn ts' positions vs = none := by
    unfold ReflectTermEnv.accessor?
    split
    · rename_i hv
      exact absurd (by simp) hl
    · rfl
  have hw : ∀ ys : List (Term × ErasedTy), ys.length ≠ 1 → reflectWidenTerm? positions ys = none := by
    intro ys hy
    unfold reflectWidenTerm?
    split
    · exact absurd rfl hy
    · rfl
  unfold ReflectTermEnv.funCall?
  rw [hc, ha]
  simp only
  split
  · cases hm : vs.mapM ReflectValue.observed? with
    | none => rfl
    | some ys =>
      simp only [Option.bind_some, hw ys (by rw [reflectValues_observed_length vs hm]; exact hl), Option.map_none]
  · rfl

/-- 欄の参照と幅を広げる変換の呼出しの写しは、子が一つでなければ（子の場合の列が全て空でないとき）失敗する。 -/
theorem reflectCallOut?_funCall_none_of_length {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred}
    {fn : FunName} {ts' : List Ty} {es : List Eff} {xs : List RangeIx} {positions : List Nat}
    {srcs : List Expr} {os : List ReflectSlotOut} (ht : B.testerOf fn = none) (hs : E.sigOf fn = none)
    (hne : ∀ o ∈ os, o.cases ≠ []) (hlen : os.length ≠ 1) :
    reflectCallOut? B E path (.funName fn ts' es xs) positions srcs os = none := by
  unfold reflectCallOut?
  simp only [reflectOuts, ht, hs]
  rw [reflectCombine_none_of_length (by simpa using hne)]
  · rfl
  · intro vs hvs
    simp only [List.length_map] at hvs
    exact ReflectTermEnv.funCall?_none_of_length hs (by rw [hvs]; exact hlen)

/-- `String.matches` でない組込みの関数の項は、値が一つでなければ作れない。 -/
theorem ReflectTermEnv.primCallObserved?_none_of_length {E : ReflectTermEnv} {b : PrimName} {ts' : List Ty}
    {positions : List Nat} {srcs : List Expr} {ys : List (Term × ErasedTy)} (hm : b ≠ "String.matches")
    (hl : ys.length ≠ 1) : E.primCallObserved? b ts' positions srcs ys = none := by
  have hw : reflectWidenTerm? positions ys = none := by
    unfold reflectWidenTerm?
    split
    · exact absurd rfl hl
    · rfl
  have hmeas : reflectMeasureTerm? b ts' positions ys = none := by
    unfold reflectMeasureTerm?
    split
    · exact absurd rfl hl
    · rfl
  have hmb : (b == "String.matches") = false := by simpa using hm
  unfold ReflectTermEnv.primCallObserved?
  split
  · rfl
  split
  · split
    · exact hw
    · rfl
  rw [hmb]
  simp only [Bool.false_eq_true, ↓reduceIte]
  split
  · split
    · rename_i hp
      exact absurd rfl hl
    · rfl
  · exact hmeas

/-- `String.charactersIn` と `String.matches` でない組込みの関数の呼出しの写しは、子が一つでなければ（子の場合の列が
全て空でないとき）失敗する。 -/
theorem reflectCallOut?_prim_none_of_length {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred}
    {b : PrimName} {ts' : List Ty} {es : List Eff} {xs : List RangeIx} {positions : List Nat}
    {srcs : List Expr} {os : List ReflectSlotOut} (hci : b ≠ "String.charactersIn") (hm : b ≠ "String.matches")
    (hne : ∀ o ∈ os, o.cases ≠ []) (hlen : os.length ≠ 1) :
    reflectCallOut? B E path (.primName b ts' es xs) positions srcs os = none := by
  have hcb : (b == "String.charactersIn") = false := by simpa using hci
  unfold reflectCallOut?
  simp only [reflectOuts, hcb, Bool.false_eq_true, ↓reduceIte]
  rw [reflectCombine_none_of_length (by simpa using hne)]
  · rfl
  · intro vs hvs
    simp only [List.length_map] at hvs
    unfold ReflectTermEnv.primCall?
    cases hmv : vs.mapM ReflectValue.observed? with
    | none => rfl
    | some ys =>
      simp only [Option.bind_some]
      rw [ReflectTermEnv.primCallObserved?_none_of_length hm
        (by rw [reflectValues_observed_length vs hmv, hvs]; exact hlen)]
      rfl

/-! ## パイプの呼出しの位置の列を呼ばれる側の仮引数の数で決める段 -/

/-- 右辺が呼出しのパイプの検査（`E_PipeCallDirect`）の、位置の列の条件。 -/
theorem Check.checkExprAt_pipeCallDirect_callOk {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx}
    {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {l f : Expr}
    {labels : List (Option String)} {positions : List Nat} {args : Exprs} {a : Ty} {ε : Eff} {h : Check.Hints}
    {gs : List Check.Guide}
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.pipe l (.call f labels positions args)) a ε
      (.node .E_PipeCallDirect h gs) = true) :
    ∃ t ds, Check.head q rows C Γ path f h 0 = some (t, ds) ∧
      CallOk (List.drop ds.length t.names) (telBinders t - ds.length) true labels positions := by
  rw [Check.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · rename_i l' f' labels' positions' args' gl ga heq
    simp only [Expr.pipe.injEq, Expr.call.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := heq
    split at hc
    · rename_i t ds hh
      simp only [Bool.and_eq_true, Check.allChecks, decide_eq_true_eq] at hc
      exact ⟨t, ds, hh, hc.1⟩
    · cases hc
  · cases hc

/-- 仮引数が一つの関数を右辺の呼出しに置くパイプでは、検査が位置の列を空に決める。 -/
theorem callOk_pipe_one {names : List String} {labels : List (Option String)} {positions : List Nat}
    (h : CallOk names 1 true labels positions) : positions = [] := by
  have hperm := h.2.2.2.1
  simp only [↓reduceIte, List.singleton_append] at hperm
  have := hperm.length_eq
  simp only [List.length_cons, List.length_range] at this
  exact List.eq_nil_of_length_eq_zero (by omega)

/-- 仮引数が一つの名前の関数を右辺の呼出しに置くパイプの言明は、位置の列が空の形の言明から出る。 -/
theorem Expr.MathMeaningAtIn.of_pipeCallArity1 {Obs : MetricObligation → Prop} {cons : ConName → Option ConDecl}
    {ι : SymbolModel} {ts : List Ty} {η : ObservationEnvModel} {Q : CallCond} {B : ReflectBodyEnv} {E : ReflectTermEnv}
    {path : List Pred} {f : FunName} {ts' : List Ty} {es : List Eff} {xs : List RangeIx} {l : Expr}
    {labels : List (Option String)} {positions : List Nat} {args : Exprs} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {fd : FunDecl}
    {ηΓ : ObservationEnvModel}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hfd : q.D.funs f = some fd) (hone : fd.params.length = 1)
    (H : positions = [] →
      Expr.MathMeaningAtIn Obs cons ι ts η Q B (.pipe l (.call (.funName f ts' es xs) labels [] args)) q rows Δ C Γ Φ
        R p E path ηΓ) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.pipe l (.call (.funName f ts' es xs) labels positions args)) q rows Δ C
      Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_pipe B _ _)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  have ho' := ho
  unfold Expr.reflectCases? at ho'
  obtain ⟨gs, hgs, -⟩ := Option.bind_eq_some_iff.mp ho'
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, -⟩
  · rw [hgp] at hu
    subst hu
    rw [Check.checkExprAt.eq_def] at hc
    simp at hc
  · rw [hgp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    obtain ⟨t, ds, hhd, hok⟩ := Check.checkExprAt_pipeCallDirect_callOk hc
    unfold Check.head at hhd
    obtain ⟨rfl, hb⟩ := CheckArguments.head_funName_arity hfd hhd
    simp only [List.length_nil, Nat.sub_zero, hb, hone] at hok
    have hp := callOk_pipe_one hok
    subst hp
    exact H rfl path' _ a ε o ha hg hc ho hObs hcvr

/-- 仮引数が一つの組込みの関数を右辺の呼出しに置くパイプの言明は、位置の列が空の形の言明から出る。 -/
theorem Expr.MathMeaningAtIn.of_pipeCallPrimArity1 {Obs : MetricObligation → Prop} {cons : ConName → Option ConDecl}
    {ι : SymbolModel} {ts : List Ty} {η : ObservationEnvModel} {Q : CallCond} {B : ReflectBodyEnv} {E : ReflectTermEnv}
    {path : List Pred} {b : PrimName} {ts' : List Ty} {es : List Eff} {xs : List RangeIx} {l : Expr}
    {labels : List (Option String)} {positions : List Nat} {args : Exprs} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {sg : PrimSig}
    {ηΓ : ObservationEnvModel}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hsg : q.B.sig b = some sg) (hone : sg.params.length = 1)
    (H : positions = [] →
      Expr.MathMeaningAtIn Obs cons ι ts η Q B (.pipe l (.call (.primName b ts' es xs) labels [] args)) q rows Δ C Γ Φ
        R p E path ηΓ) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.pipe l (.call (.primName b ts' es xs) labels positions args)) q rows Δ C
      Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_pipe B _ _)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  have ho' := ho
  unfold Expr.reflectCases? at ho'
  obtain ⟨gs, hgs, -⟩ := Option.bind_eq_some_iff.mp ho'
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, -⟩
  · rw [hgp] at hu
    subst hu
    rw [Check.checkExprAt.eq_def] at hc
    simp at hc
  · rw [hgp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    obtain ⟨t, ds, hhd, hok⟩ := Check.checkExprAt_pipeCallDirect_callOk hc
    unfold Check.head at hhd
    obtain ⟨rfl, sg', hsg', hb⟩ := CheckArguments.head_primName_arity hhd
    rw [hsg] at hsg'
    cases hsg'
    simp only [List.length_nil, Nat.sub_zero, hb, hone] at hok
    have hp := callOk_pipe_one hok
    subst hp
    exact H rfl path' _ a ε o ha hg hc ho hObs hcvr

/-! ## 仮引数が一つの関数の呼出しの段（位置の列と引数の数を限らない形）

判定の関数・欄の参照・幅を広げる変換の宣言は仮引数を一つ持つので、呼出しの検査が位置の列を `[0]` に、引数を一つに決める
（`Expr.MathMeaningAtIn.of_callArity1`）。この形の段は、一つの引数の形の段から出る。 -/

/-- 形の判定を通る幅を広げる変換の宣言は、仮引数を一つ持つ。 -/
theorem reflectWidenDeclOk_params_length {d : FunDecl} (h : reflectWidenDeclOk d = true) : d.params.length = 1 := by
  simp only [reflectWidenDeclOk, Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 := h.1
  unfold FunDecl.coreParams FunDecl.dictTys at h1
  cases hd : d.dictParams with
  | cons p ps => simp [hd, Ty.sort?] at h1
  | nil =>
    rw [hd] at h1
    have := congrArg List.length h1
    simpa using this

/-- 判定の関数の呼出し。 -/
theorem Expr.MathInv.callTester {Renv : ReflectEnv} (hagree : ∀ q E, Ok q E → ReflectInputsAgree q B E Renv)
    {f : FunName} {c : ConName} {ts' : List Ty} {es : List Eff} {xs : List RangeIx} {labels : List (Option String)}
    {positions : List Nat} {args : Exprs} (htest : B.testerOf f = some c)
    (ih : ∀ e ∈ args.reflectList, Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.call (.funName f ts' es xs) labels positions args) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  obtain ⟨-, cd, -, hfd⟩ := (hagree q E k.ok).testers f c htest
  refine Expr.MathMeaningAtIn.of_callArity1 k.reading k.transport k.subst k.facts hfd rfl (fun e hp ha => ?_)
  subst hp ha
  exact Expr.MathInv.callTester1 hagree htest (ih e (by simp [Exprs.reflectList])) q Δ Γ Φ R p E path ηΓ hs ho k

/-- 欄の参照の関数の呼出し。 -/
theorem Expr.MathInv.callAccessor {Renv : ReflectEnv} {f : FunName} {r : FieldRef} {dn : DataName} {n : Nat}
    {fa : Ty} (hfacts : ∀ q E, Ok q E → AccessorFacts cons B Renv f r dn n fa q E) {ts' : List Ty} {es : List Eff}
    {xs : List RangeIx} {labels : List (Option String)} {positions : List Nat} {args : Exprs}
    (ih : ∀ e ∈ args.reflectList, Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.call (.funName f ts' es xs) labels positions args) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  have F := hfacts q E k.ok
  obtain ⟨-, -, c, cd, kk, cs, -, hfd, -⟩ := F.agree.accessors f r dn n fa F.acc
  refine Expr.MathMeaningAtIn.of_callArity1 k.reading k.transport k.subst k.facts hfd rfl (fun e hp ha => ?_)
  subst hp ha
  exact Expr.MathInv.callAccessor1 hfacts (ih e (by simp [Exprs.reflectList])) q Δ Γ Φ R p E path ηΓ hs ho k

/-- 幅を広げる変換の呼出し。 -/
theorem Expr.MathInv.callWiden {f : FunName}
    (hwd : ∀ q E, Ok q E → ∀ fd, q.D.funs f = some fd → reflectWidenDeclOk fd = true)
    (hdecl : ∀ q E, Ok q E → ∃ fd, q.D.funs f = some fd)
    (htest : B.testerOf f = none) (hsig : ∀ q E, Ok q E → E.sigOf f = none)
    (hacc : ∀ q E, Ok q E → E.accessorOf f = none) {ts' : List Ty} {es : List Eff} {xs : List RangeIx}
    {labels : List (Option String)} {positions : List Nat} {args : Exprs}
    (ih : ∀ e ∈ args.reflectList, Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.call (.funName f ts' es xs) labels positions args) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  obtain ⟨fd, hfd⟩ := hdecl q E k.ok
  refine Expr.MathMeaningAtIn.of_callArity1 k.reading k.transport k.subst k.facts hfd
    (reflectWidenDeclOk_params_length (hwd q E k.ok fd hfd)) (fun e hp ha => ?_)
  subst hp ha
  exact Expr.MathInv.callWiden1 hwd htest hsig hacc (ih e (by simp [Exprs.reflectList])) q Δ Γ Φ R p E path ηΓ hs ho k

/-! ## 組込みの関数の呼出しの段（位置の列と引数の数を限らない形） -/

/-- 写しの断片の判定は、`String.matches` の呼出しの引数の数を二つに決める。 -/
theorem reflectPrimArgsOk_matches_length {positions : List Nat} {srcs : List Expr}
    (h : reflectPrimArgsOk "String.matches" positions srcs = true) : srcs.length = 2 := by
  have h1 : ("String.matches" == "String.charactersIn") = false := by decide
  have h2 : ("String.matches" == "String.matches") = true := by decide
  unfold reflectPrimArgsOk at h
  simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at h
  cases hr : reflectArgsInOrder 2 positions srcs with
  | none => simp [hr] at h
  | some l => exact (reflectArgsInOrder_perm hr).2.1

/-- 写しの扱う組込みの関数のうち `String.charactersIn` と `String.matches` でないものは、結果の種が決まり、仮引数の種は
一つである。 -/
theorem reflectPrimNames_one {b : PrimName} (hb : b ∈ reflectPrimNames) (hci : b ≠ "String.charactersIn")
    (hm : b ≠ "String.matches") :
    (∃ s, reflectPrimResultSlot b = some (.fixed s)) ∧ (reflectPrimParamSorts b).length = 1 := by
  simp only [reflectPrimNames, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hci
    | exact absurd rfl hm
    | exact ⟨⟨_, rfl⟩, by decide⟩

/-- 仮引数が一つの組込みの関数の呼出し（`String.charactersIn` でない、結果の種が決まった関数）。 -/
theorem Expr.MathInv.callPrim (hpa : ∀ q E, Ok q E → ReflectPrimRetAgree q.B) {b : PrimName} {s : «Sort»}
    (hpsig : ∀ q E, Ok q E → ∃ sg, q.B.sig b = some sg)
    (hslot : reflectPrimResultSlot b = some (.fixed s)) (hlen : (reflectPrimParamSorts b).length = 1)
    (hb : b ≠ "String.charactersIn") {ts' : List Ty} {es : List Eff} {xs : List RangeIx}
    {labels : List (Option String)} {positions : List Nat} {args : Exprs}
    (ih : ∀ e ∈ args.reflectList, Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.call (.primName b ts' es xs) labels positions args) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  obtain ⟨sg, hsg⟩ := hpsig q E k.ok
  have hok := hpa q E k.ok b _ sg hslot hsg
  have hone : sg.params.length = 1 := by
    simp only [reflectPrimRetOk, hslot, Bool.and_eq_true, decide_eq_true_eq] at hok
    have := congrArg List.length hok.1
    simpa [hlen] using this
  refine Expr.MathMeaningAtIn.of_callPrimArity1 k.reading k.transport k.subst k.facts hb hsg hone
    (fun e hp ha => ?_)
  subst hp ha
  exact Expr.MathInv.callPrim1 hpa hslot hlen (ih e (by simp [Exprs.reflectList])) q Δ Γ Φ R p E path ηΓ hs ho k

/-- 組込みの関数の呼出し: 呼ぶ組込みの関数で段を選ぶ。写しの扱わない関数は、写しの断片の判定が通らない。 -/
theorem Expr.MathInv.callPrimName (hpa : ∀ q E, Ok q E → ReflectPrimRetAgree q.B)
    (hstr : ∀ q E, Ok q E → ReflectStrAddInputsAgree q)
    (hpsig : ∀ q E, Ok q E → ∀ b ∈ reflectPrimNames, ∃ sg, q.B.sig b = some sg) {b : PrimName} {ts' : List Ty}
    {es : List Eff} {xs : List RangeIx} {labels : List (Option String)} {positions : List Nat} {args : Exprs}
    (ih : ∀ e ∈ args.reflectList, Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.call (.primName b ts' es xs) labels positions args) := by
  by_cases hci : b = "String.charactersIn"
  · subst hci
    exact Expr.MathInv.callCharactersIn hpa ih
  by_cases hm : b = "String.matches"
  · subst hm
    intro q Δ Γ Φ R p E path ηΓ hs ho k
    have ho' := ho
    simp only [Expr.reflectOk, Bool.and_eq_true] at ho'
    have hl := reflectPrimArgsOk_matches_length ho'.1.2
    rcases args with _ | ⟨e1, _ | ⟨e2, _ | ⟨e3, rest⟩⟩⟩
    · simp [Exprs.reflectList] at hl
    · simp [Exprs.reflectList] at hl
    · exact Expr.MathInv.callMatches hpa hstr (ih e1 (by simp [Exprs.reflectList]))
        (ih e2 (by simp [Exprs.reflectList])) q Δ Γ Φ R p E path ηΓ hs ho k
    · simp [Exprs.reflectList] at hl
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  have ho' := ho
  simp only [Expr.reflectOk, Bool.and_eq_true] at ho'
  have hmem : b ∈ reflectPrimNames := by simpa using ho'.1.1
  obtain ⟨⟨s, hslot⟩, hlen⟩ := reflectPrimNames_one hmem hci hm
  exact Expr.MathInv.callPrim hpa (fun q E h => hpsig q E h b hmem) hslot hlen hci ih q Δ Γ Φ R p E path ηΓ hs ho k

/-! ## 全ての段を束ねる帰納法

本体の構文の帰納法で、写しの断片の判定に通る全ての式・ブロック・腕の列の不変条件を得る。呼出しとパイプの節点の段は、
呼ばれる側の分類で段を選ぶ所なので仮定（`MathStepHyps.call`・`MathStepHyps.pipe`）に置き、ほかの節点は上の段を使う。
呼出しの節点には、節点の式の使う関数の集まり（`Expr.reflectUses`）が `S` に含まれることを渡す。帰納法は、式の使う関数の
集まりが `S` に含まれる式について組み、子の集まりが親の集まりに含まれることを運ぶ（本体の式について `S` を本体の使う
関数の集まりにすれば、呼出しの節点の関数は本体の使う関数である）。断片の外の節点は、写しの断片の判定が通らないので
自明である。 -/

theorem ReflectUses.funs_append (a b : ReflectUses) : (a ++ b).funs = a.funs ++ b.funs := rfl

/-- 式の列の式の使う関数は、列の使う関数に含まれる。 -/
theorem Exprs.reflectUses_mem : (es : Exprs) → ∀ e ∈ es.reflectList, e.reflectUses.funs ⊆ es.reflectUses.funs
  | .nil, e, he => by simp [Exprs.reflectList] at he
  | .cons e' rest, e, he => by
    simp only [Exprs.reflectList, List.mem_cons] at he
    rcases he with rfl | he
    · intro x hx
      simp [Exprs.reflectUses, ReflectUses.funs_append, hx]
    · intro x hx
      have := Exprs.reflectUses_mem rest e he hx
      simp [Exprs.reflectUses, ReflectUses.funs_append, this]

/-- 写しの断片の判定に通らない式の不変条件は自明である。 -/
theorem Expr.MathInv.ofNotOk {e : Expr} (h : ∀ tail, e.reflectOk Rf tail = false) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e := by
  intro q Δ Γ Φ R p E path ηΓ hs ho
  rw [h] at ho
  cases ho

/-- 写しの断片の判定に通らないブロックの不変条件は自明である。 -/
theorem Block.MathInv.ofNotOk {b : Block} (h : ∀ tail, b.reflectOk Rf tail = false) :
    Block.MathInv Obs cons ι ts η Q B rows C Rf Ok b := by
  intro q Δ Γ Φ R p E path ηΓ hs ho
  rw [h] at ho
  cases ho

/-- 全ての段を束ねる帰納法の仮定: 段が `Ok` から読む事実と、呼出しとパイプの節点の段。 -/
structure MathStepHyps (Obs : MetricObligation → Prop) (cons : ConName → Option ConDecl) (ι : SymbolModel)
    (ts : List Ty) (η : ObservationEnvModel) (Q : CallCond) (B : ReflectBodyEnv) (rows : List Bool) (C : TypeCtx)
    (Rf : ReflectEnv) (Ok : Check.Input → ReflectTermEnv → Prop) (S : List FunName) : Prop where
  ops : ∀ q E, Ok q E → ReflectOpMathAgree q
  const : ∀ q E path₀, Ok q E → Ok (q.forConstant path₀) E
  consFacts : ∀ q E, Ok q E → cons = q.D.core.cons ∧ CheckFormation.Input.Sound q.formation q.D.core
  recordUpdate : ∀ q E, Ok q E → E.RecordUpdateConAgree cons
  patterns : ∀ q E, Ok q E → ReflectPatternDeclsAgree q B
  read : ConsFieldsReadable cons
  ctxValue : ∀ x ∈ C, x.kind = .value
  push : ∀ q E te t, Ok q E → Ok q (E.push te t)
  call : ∀ f labels positions args, (Expr.call f labels positions args).reflectUses.funs ⊆ S →
    (∀ e ∈ args.reflectList, Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) →
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.call f labels positions args)
  pipe : ∀ l rhs, (Expr.pipe l rhs).reflectUses.funs ⊆ S → Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok l →
    (∀ f labels positions args, rhs = .call f labels positions args →
      ∀ e ∈ args.reflectList, Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) →
    (∀ c us args, rhs = .conCall c us args → ∀ e ∈ args.reflectList, Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) →
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.pipe l rhs)

/-- 呼出しの節点の段を、呼ばれる側で選ぶ: 名前の関数は `S` の関数のうち写しの環境が分類する関数ごとの段、組込みの関数は
組込みの段を使う。分類されない名前の関数とほかの呼ばれる側は、写しの断片の判定が通らない。 -/
theorem MathStepHyps.call_of_funs {S : List FunName}
    (hfun : ∀ f ∈ S, (Rf.reflect f || Rf.accessor f || Rf.tester f || Rf.widening f) = true →
      ∀ (ts' : List Ty) (es : List Eff) (xs : List RangeIx) (labels : List (Option String))
      (positions : List Nat) (args : Exprs), (∀ e ∈ args.reflectList, Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) →
      Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.call (.funName f ts' es xs) labels positions args))
    (hpa : ∀ q E, Ok q E → ReflectPrimRetAgree q.B) (hstr : ∀ q E, Ok q E → ReflectStrAddInputsAgree q)
    (hpsig : ∀ q E, Ok q E → ∀ b ∈ reflectPrimNames, ∃ sg, q.B.sig b = some sg) :
    ∀ f labels positions args, (Expr.call f labels positions args).reflectUses.funs ⊆ S →
      (∀ e ∈ args.reflectList, Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) →
      Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.call f labels positions args) := by
  intro f labels positions args hS ih
  cases f
  case funName g ts' es xs =>
    cases hk : (Rf.reflect g || Rf.accessor g || Rf.tester g || Rf.widening g)
    · exact Expr.MathInv.ofNotOk (fun tail => by simp only [Expr.reflectOk, hk, Bool.false_and])
    · exact hfun g (hS (by simp [Expr.reflectUses, ReflectUses.funs_append])) hk ts' es xs labels positions args ih
  case primName b ts' es xs => exact Expr.MathInv.callPrimName hpa hstr hpsig ih
  all_goals exact Expr.MathInv.ofNotOk (fun tail => rfl)

/-- 写しの断片の判定は、右辺が名前の組込みのパイプで、`String.charactersIn` と `String.matches` を受けない（左辺の一つの
引数では仮引数の数に足りない）。 -/
theorem reflectPrimArgsOk_one_of_two {b : PrimName} {l : Expr} (h : reflectPrimArgsOk b [0] [l] = true) :
    b ≠ "String.charactersIn" ∧ b ≠ "String.matches" := by
  constructor
  · rintro rfl
    simp only [reflectPrimArgsOk, beq_self_eq_true, ↓reduceIte] at h
    cases hr : reflectArgsInOrder 3 [0] [l] with
    | none => simp [hr] at h
    | some o => simpa using (reflectArgsInOrder_perm hr).1
  · rintro rfl
    have h1 : ("String.matches" == "String.charactersIn") = false := by decide
    simp only [reflectPrimArgsOk, h1, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at h
    cases hr : reflectArgsInOrder 2 [0] [l] with
    | none => simp [hr] at h
    | some o => simpa using (reflectArgsInOrder_perm hr).1

/-- 写しの断片の判定は、右辺が `String.matches` の呼出しのパイプの残りの引数を一つに決める。 -/
theorem reflectPrimArgsOk_pipeMatches_length {positions : List Nat} {l : Expr} {srcs : List Expr}
    (h : reflectPrimArgsOk "String.matches" (0 :: positions) (l :: srcs) = true) : srcs.length = 1 := by
  have := reflectPrimArgsOk_matches_length h
  simpa using this

/-- パイプの節点の段を、右辺で選ぶ: 名前の関数は `S` の関数のうち写しの環境が分類する関数ごとの段、組込みの関数は組込みの
段、構成子は構成子の段を使う。仮引数が一つの組込みの関数の呼出しの右辺は、関数ごとの段を仮定に置く。ほかの右辺は写しの
断片の判定が通らない。 -/
theorem MathStepHyps.pipe_of_funs {S : List FunName}
    (hname : ∀ f ∈ S, (Rf.reflect f || Rf.accessor f || Rf.tester f || Rf.widening f) = true →
      ∀ (ts' : List Ty) (es : List Eff) (xs : List RangeIx) (l : Expr), Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok l →
      Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.pipe l (.funName f ts' es xs)))
    (hcall : ∀ f ∈ S, (Rf.reflect f || Rf.accessor f || Rf.tester f || Rf.widening f) = true →
      ∀ (ts' : List Ty) (es : List Eff) (xs : List RangeIx) (labels : List (Option String)) (positions : List Nat)
        (args : Exprs) (l : Expr), Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok l →
      (∀ e ∈ args.reflectList, Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) →
      Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.pipe l (.call (.funName f ts' es xs) labels positions args)))
    (hprimCall : ∀ b, b ∈ reflectPrimNames → b ≠ "String.charactersIn" → b ≠ "String.matches" →
      ∀ (ts' : List Ty) (es : List Eff) (xs : List RangeIx) (labels : List (Option String)) (positions : List Nat)
        (args : Exprs) (l : Expr), Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok l →
      (∀ e ∈ args.reflectList, Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) →
      Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.pipe l (.call (.primName b ts' es xs) labels positions args)))
    (hpa : ∀ q E, Ok q E → ReflectPrimRetAgree q.B) (hstr : ∀ q E, Ok q E → ReflectStrAddInputsAgree q)
    (hcons : ∀ q E, Ok q E → cons = q.D.core.cons ∧ CheckFormation.Input.Sound q.formation q.D.core) :
    ∀ l rhs, (Expr.pipe l rhs).reflectUses.funs ⊆ S → Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok l →
      (∀ f labels positions args, rhs = .call f labels positions args →
        ∀ e ∈ args.reflectList, Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) →
      (∀ c us args, rhs = .conCall c us args → ∀ e ∈ args.reflectList, Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) →
      Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.pipe l rhs) := by
  intro l rhs hS ihl ihc ihk
  cases rhs
  case funName f ts' es xs =>
    cases hk : (Rf.reflect f || Rf.accessor f || Rf.tester f || Rf.widening f)
    · exact Expr.MathInv.ofNotOk (fun tail => by simp only [Expr.reflectOk, hk, Bool.false_and])
    · exact hname f (hS (by simp [Expr.reflectUses, ReflectUses.funs_append])) hk ts' es xs l ihl
  case primName b ts' es xs =>
    intro q Δ Γ Φ R p E path ηΓ hs ho k
    have ho' := ho
    simp only [Expr.reflectOk, Bool.and_eq_true] at ho'
    have hmem : b ∈ reflectPrimNames := by simpa using ho'.1.1
    obtain ⟨hci, hm⟩ := reflectPrimArgsOk_one_of_two ho'.1.2
    obtain ⟨⟨s, hslot⟩, hlen⟩ := reflectPrimNames_one hmem hci hm
    exact Expr.MathInv.pipePrim hpa hslot hlen ihl q Δ Γ Φ R p E path ηΓ hs ho k
  case call f labels positions args =>
    have ih := ihc f labels positions args rfl
    cases f
    case funName g ts' es xs =>
      cases hk : (Rf.reflect g || Rf.accessor g || Rf.tester g || Rf.widening g)
      · exact Expr.MathInv.ofNotOk (fun tail => by simp only [Expr.reflectOk, hk, Bool.false_and])
      · exact hcall g (hS (by simp [Expr.reflectUses, ReflectUses.funs_append])) hk ts' es xs labels positions args l
          ihl ih
    case primName b ts' es xs =>
      by_cases hci : b = "String.charactersIn"
      · subst hci
        exact Expr.MathInv.pipeCallCharactersIn hpa ihl ih
      by_cases hm : b = "String.matches"
      · subst hm
        intro q Δ Γ Φ R p E path ηΓ hs ho k
        have ho' := ho
        simp only [Expr.reflectOk, Bool.and_eq_true] at ho'
        have hl := reflectPrimArgsOk_pipeMatches_length ho'.1.1.2
        rcases args with _ | ⟨e2, _ | ⟨e3, rest⟩⟩
        · simp [Exprs.reflectList] at hl
        · exact Expr.MathInv.pipeCallMatches hpa hstr ihl q Δ Γ Φ R p E path ηΓ hs ho k
        · simp [Exprs.reflectList] at hl
      intro q Δ Γ Φ R p E path ηΓ hs ho k
      have ho' := ho
      simp only [Expr.reflectOk, Bool.and_eq_true] at ho'
      have hmem : b ∈ reflectPrimNames := by simpa using ho'.1.1.1
      exact hprimCall b hmem hci hm ts' es xs labels positions args l ihl ih q Δ Γ Φ R p E path ηΓ hs ho k
    all_goals exact Expr.MathInv.ofNotOk (fun tail => rfl)
  case conCall c us args => exact Expr.MathInv.pipeConCall hcons ihl (ihk c us args rfl)
  case conValue c us names ps => exact Expr.MathInv.pipeConValue hcons ihl
  all_goals exact Expr.MathInv.ofNotOk (fun tail => rfl)

/-! ## 表の検査が与える、呼ばれる `@reflect` の関数の行

実入口の表の検査（`Program.reflectTableOk`）は、`reflectNames` の全ての関数に表の行が
在ることを求める。本体の写しは `@reflect` の関数の呼出しを宣言の型（`Program.reflectCallSig`）で項にするので、呼ばれる側の
行が在ることはこの検査から出す（別の成分の関数の行が作れないプログラムは、型付けと宣言の検査に通っても、表の検査で断る）。 -/

/-- 表の検査に通れば、`reflectNames` の関数は表の行を持つ。 -/
theorem Program.reflectDefs_lookup_of_tableOk {q : Check.Input} {p : Program} {f : FunName}
    (h : p.reflectTableOk q = true) (hf : f ∈ p.reflectNames) : ∃ r, (p.reflectDefs q).lookup f = some r := by
  simp only [Program.reflectTableOk, Bool.and_eq_true, List.all_eq_true] at h
  exact Option.isSome_iff_exists.mp (h.1 f hf)

/-- 表の検査に通れば、`@reflect` の宣言の型を持つ関数は表の行を持つ。 -/
theorem Program.reflectDefs_lookup_of_callSig {q : Check.Input} {p : Program} {f : FunName} {sig : ReflectCallSig}
    (h : p.reflectTableOk q = true) (hs : p.reflectCallSig f = some sig) : ∃ r, (p.reflectDefs q).lookup f = some r := by
  refine Program.reflectDefs_lookup_of_tableOk h ?_
  unfold Program.reflectCallSig at hs
  split at hs
  · split at hs
    · rename_i hr
      simp only [Program.isReflectFun, Bool.and_eq_true, List.contains_iff_mem] at hr
      exact hr.1
    · cases hs
  · cases hs

/-! ## 右辺の呼出しの写しが失敗するパイプ

右辺の呼出しの節点の写しが、子の場合の列が全て空でなく子の数が左辺と残りの引数の数の和のときに失敗すれば、パイプの言明は
自明に成り立つ（写しが成功する案内が無い）。子の場合の列が空でないことは、左辺と各引数の言明から出す。 -/

theorem ListForall₂.exists_of_mem_left {α β : Type} {R : α → β → Prop} :
    {xs : List α} → {ys : List β} → ListForall₂ R xs ys → ∀ x ∈ xs, ∃ y, R x y
  | [], _, .nil, _, hx => by cases hx
  | _ :: _, _ :: _, .cons hr hrest, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, hr⟩
    · exact ListForall₂.exists_of_mem_left hrest x hx

/-- 右辺の呼出しの節点の写しが失敗する形のパイプの言明。呼ばれる側は `String.matches` でない。 -/
theorem Expr.MathMeaningAtIn.pipeCall_of_outNone {Obs : MetricObligation → Prop} {cons : ConName → Option ConDecl}
    {ι : SymbolModel} {ts : List Ty} {η : ObservationEnvModel} {Q : CallCond} {B : ReflectBodyEnv} {E : ReflectTermEnv}
    {path : List Pred} {f l : Expr} {labels : List (Option String)} {positions : List Nat} {args : Exprs}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {ηΓ : ObservationEnvModel}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hnm : ∀ b ts' es xs, f = .primName b ts' es xs → b ≠ "String.matches")
    (hnone : ∀ os : List ReflectSlotOut, (∀ o ∈ os, o.cases ≠ []) → os.length = args.reflectList.length + 1 →
      reflectCallOut? B E path f (0 :: positions) (l :: args.reflectList) os = none)
    (ihl : Expr.MathMeaningAtIn Obs cons ι ts η Q B l q rows Δ C Γ Φ R .other E path ηΓ)
    (ih : ∀ e ∈ args.reflectList, Expr.MathMeaningAtIn Obs cons ι ts η Q B e q rows Δ C Γ Φ R .other E path ηΓ) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.pipe l (.call f labels positions args)) q rows Δ C Γ Φ R p E path ηΓ := by
  have hpl : ∀ (ps : List Nat) (ss : List Expr), reflectArgPlans f ps ss = ss.map fun _ => .translate := by
    intro ps ss
    unfold reflectArgPlans
    split
    · rename_i b _ _ _
      have hb : (b == "String.matches") = false := by simpa using hnm b _ _ _ rfl
      simp [hb]
    · rfl
  have hsk : ∀ (ps : List Nat) (ss : List Expr), ∀ b ∈ reflectPatternSkips f ps ss, b = false := by
    intro ps ss b hb
    unfold reflectPatternSkips at hb
    split at hb
    · rename_i b' _ _ _
      have hb' : (b' == "String.matches") = false := by simpa using hnm b' _ _ _ rfl
      simp only [hb', Bool.false_eq_true, ↓reduceIte, List.mem_map] at hb
      obtain ⟨_, -, rfl⟩ := hb
      rfl
    · simp only [List.mem_map] at hb
      obtain ⟨_, -, rfl⟩ := hb
      rfl
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_pipe B _ _)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨ol, hol, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨os, hos, hout⟩ := Option.bind_eq_some_iff.mp ho
  rw [hpl, Exprs.reflectCasesList?_translate_plans args _ (fun pl hpl' => by
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp hpl'
    rfl)] at hos
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, -⟩
  · rw [hgp] at hu
    subst hu
    rw [Check.checkExprAt.eq_def] at hc
    simp at hc
  · rw [hgp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    have hhs : hh.Support q.formation.atoms := by
      simp only [Check.Guide.Support] at hg
      exact hg.1
    obtain ⟨gl, ga, t, ds, rfl, -, hcl, hty, -, -⟩ := Check.checkExprAt_pipeCallDirect_vals hc
    have hcov2 : Expr.reflectCoveredWith q l gl = true ∧ Exprs.reflectCoveredWith q args ga = true := by
      simp only [Expr.reflectCoveredWith, Bool.and_eq_true] at hcvr
      rwa [Exprs.reflectCoveredSkip_of_false args _ ga (hsk _ _)] at hcvr
    have hgl : gl.Support q.formation.atoms := by
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      exact hg.2.1
    have hga : ga.Support q.formation.atoms := by
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      exact hg.2.2.1
    simp only [reflectChild, List.getElem?_cons_zero, Option.getD_some, List.getElem?_cons_succ] at hol hos
    have hml := ihl (Check.child path' 0) gl (hh.ty 0) ε ol (hhs.ty 0) hgl hcl hol
      (hObs.of_sub (reflectCallOut?_obligations_sub hout ol (by simp))) hcov2.1
    have htys : ∀ a ∈ hh.tys 0, a.Support (· ∈ q.formation.atoms) := Ty.SupportList.iff.mp (hhs.tys 0)
    have hall := Exprs.reflectCasesList?_types_mathMeaning args ih (Check.child path' 1) (hh.tys 0) ε ga os
      htys hga hty hos (fun o' ho' => hObs.of_sub (reflectCallOut?_obligations_sub hout o' (by simp [ho'])))
      hcov2.2
    have hne : ∀ o' ∈ ol :: os, o'.cases ≠ [] := by
      intro o' ho'
      rcases List.mem_cons.mp ho' with rfl | ho'
      · exact hml.ne_nil
      · obtain ⟨_, hm⟩ := ListForall₂.exists_of_mem_left hall o' ho'
        exact hm.ne_nil
    have hlen : (ol :: os).length = args.reflectList.length + 1 := by
      simp [Exprs.reflectCasesList?_length args [] ga os hos]
    rw [hnone (ol :: os) hne hlen] at hout
    cases hout

/-! ## 仮引数が一つの関数を右辺の呼出しに置くパイプの段（位置の列と残りの引数を限らない形）

検査が位置の列を空に決め（`Expr.MathMeaningAtIn.of_pipeCallArity1`・`of_pipeCallPrimArity1`）、残りの引数が空なら既存の
段を使い、空でなければ右辺の呼出しの写しが失敗する（`Expr.MathMeaningAtIn.pipeCall_of_outNone`）。 -/

/-- 右辺が判定の関数の呼出しのパイプ。 -/
theorem Expr.MathInv.pipeCallTesterAny {Renv : ReflectEnv} (hagree : ∀ q E, Ok q E → ReflectInputsAgree q B E Renv)
    {f : FunName} {c : ConName} {ts' : List Ty} {es : List Eff} {xs : List RangeIx} {l : Expr}
    {labels : List (Option String)} {positions : List Nat} {args : Exprs} (htest : B.testerOf f = some c)
    (ihl : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok l)
    (ih : ∀ e ∈ args.reflectList, Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.pipe l (.call (.funName f ts' es xs) labels positions args)) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  obtain ⟨hsig, cd, -, hfd⟩ := (hagree q E k.ok).testers f c htest
  have ho' := ho
  simp only [Expr.reflectOk, Bool.and_eq_true] at ho'
  have hargs := Expr.MathInv.mem_other (Δ := Δ) ih hs.2.2 ho'.2 k
  have hl := ihl q Δ Γ Φ R .other E path ηΓ hs.1 ho'.1.2 k
  refine Expr.MathMeaningAtIn.of_pipeCallArity1 k.reading k.transport k.subst k.facts hfd rfl (fun hp => ?_)
  subst hp
  cases args with
  | nil => exact Expr.MathInv.pipeCallTester hagree htest ihl q Δ Γ Φ R p E path ηΓ hs ho k
  | cons e rest =>
    exact Expr.MathMeaningAtIn.pipeCall_of_outNone k.reading k.transport k.subst k.facts
      (fun _ _ _ _ h => by cases h)
      (fun os hne hlen => reflectCallOut?_tester_none_of_length htest hsig hne
        (by rw [hlen]; simp [Exprs.reflectList])) hl hargs

/-- 右辺が欄の参照の関数の呼出しのパイプ。 -/
theorem Expr.MathInv.pipeCallAccessorAny {Renv : ReflectEnv} {f : FunName} {r : FieldRef} {dn : DataName} {n : Nat}
    {fa : Ty} (hfacts : ∀ q E, Ok q E → AccessorFacts cons B Renv f r dn n fa q E) {ts' : List Ty} {es : List Eff}
    {xs : List RangeIx} {l : Expr} {labels : List (Option String)} {positions : List Nat} {args : Exprs}
    (ihl : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok l)
    (ih : ∀ e ∈ args.reflectList, Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.pipe l (.call (.funName f ts' es xs) labels positions args)) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  have F := hfacts q E k.ok
  obtain ⟨hsig, htest, c, cd, kk, cs, -, hfd, -⟩ := F.agree.accessors f r dn n fa F.acc
  have ho' := ho
  simp only [Expr.reflectOk, Bool.and_eq_true] at ho'
  have hargs := Expr.MathInv.mem_other (Δ := Δ) ih hs.2.2 ho'.2 k
  have hl := ihl q Δ Γ Φ R .other E path ηΓ hs.1 ho'.1.2 k
  refine Expr.MathMeaningAtIn.of_pipeCallArity1 k.reading k.transport k.subst k.facts hfd rfl (fun hp => ?_)
  subst hp
  cases args with
  | nil => exact Expr.MathInv.pipeCallAccessor hfacts ihl q Δ Γ Φ R p E path ηΓ hs ho k
  | cons e rest =>
    exact Expr.MathMeaningAtIn.pipeCall_of_outNone k.reading k.transport k.subst k.facts
      (fun _ _ _ _ h => by cases h)
      (fun os hne hlen => reflectCallOut?_funCall_none_of_length htest hsig hne
        (by rw [hlen]; simp [Exprs.reflectList])) hl hargs

/-- 右辺が幅を広げる変換の呼出しのパイプ。 -/
theorem Expr.MathInv.pipeCallWidenAny {f : FunName}
    (hwd : ∀ q E, Ok q E → ∀ fd, q.D.funs f = some fd → reflectWidenDeclOk fd = true)
    (hdecl : ∀ q E, Ok q E → ∃ fd, q.D.funs f = some fd)
    (htest : B.testerOf f = none) (hsig : ∀ q E, Ok q E → E.sigOf f = none)
    (hacc : ∀ q E, Ok q E → E.accessorOf f = none) {ts' : List Ty} {es : List Eff} {xs : List RangeIx} {l : Expr}
    {labels : List (Option String)} {positions : List Nat} {args : Exprs}
    (ihl : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok l)
    (ih : ∀ e ∈ args.reflectList, Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.pipe l (.call (.funName f ts' es xs) labels positions args)) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  obtain ⟨fd, hfd⟩ := hdecl q E k.ok
  have ho' := ho
  simp only [Expr.reflectOk, Bool.and_eq_true] at ho'
  have hargs := Expr.MathInv.mem_other (Δ := Δ) ih hs.2.2 ho'.2 k
  have hl := ihl q Δ Γ Φ R .other E path ηΓ hs.1 ho'.1.2 k
  refine Expr.MathMeaningAtIn.of_pipeCallArity1 k.reading k.transport k.subst k.facts hfd
    (reflectWidenDeclOk_params_length (hwd q E k.ok fd hfd)) (fun hp => ?_)
  subst hp
  cases args with
  | nil => exact Expr.MathInv.pipeCallWiden hwd htest hsig hacc ihl q Δ Γ Φ R p E path ηΓ hs ho k
  | cons e rest =>
    exact Expr.MathMeaningAtIn.pipeCall_of_outNone k.reading k.transport k.subst k.facts
      (fun _ _ _ _ h => by cases h)
      (fun os hne hlen => reflectCallOut?_funCall_none_of_length htest (hsig q E k.ok) hne
        (by rw [hlen]; simp [Exprs.reflectList])) hl hargs

/-- 右辺が仮引数が一つの組込みの関数（`String.charactersIn` と `String.matches` でない）の呼出しのパイプ。 -/
theorem Expr.MathInv.pipeCallPrimAny (hpa : ∀ q E, Ok q E → ReflectPrimRetAgree q.B) {b : PrimName} {s : «Sort»}
    (hpsig : ∀ q E, Ok q E → ∃ sg, q.B.sig b = some sg)
    (hslot : reflectPrimResultSlot b = some (.fixed s)) (hlen : (reflectPrimParamSorts b).length = 1)
    (hci : b ≠ "String.charactersIn") (hm : b ≠ "String.matches") {ts' : List Ty} {es : List Eff} {xs : List RangeIx}
    {l : Expr} {labels : List (Option String)} {positions : List Nat} {args : Exprs}
    (ihl : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok l)
    (ih : ∀ e ∈ args.reflectList, Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.pipe l (.call (.primName b ts' es xs) labels positions args)) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  obtain ⟨sg, hsg⟩ := hpsig q E k.ok
  have hok := hpa q E k.ok b _ sg hslot hsg
  have hone : sg.params.length = 1 := by
    simp only [reflectPrimRetOk, hslot, Bool.and_eq_true, decide_eq_true_eq] at hok
    have := congrArg List.length hok.1
    simpa [hlen] using this
  have hmb : (b == "String.matches") = false := by simpa using hm
  have ho' := ho
  simp only [Expr.reflectOk, Bool.and_eq_true, hmb, Bool.false_eq_true, ↓reduceIte] at ho'
  have hargs := Expr.MathInv.mem_other (Δ := Δ) ih hs.2.2 ho'.2 k
  have hl := ihl q Δ Γ Φ R .other E path ηΓ hs.1 ho'.1.2 k
  refine Expr.MathMeaningAtIn.of_pipeCallPrimArity1 k.reading k.transport k.subst k.facts hsg hone (fun hp => ?_)
  subst hp
  cases args with
  | nil => exact Expr.MathInv.pipeCallPrim hpa hslot hlen ihl q Δ Γ Φ R p E path ηΓ hs ho k
  | cons e rest =>
    exact Expr.MathMeaningAtIn.pipeCall_of_outNone k.reading k.transport k.subst k.facts
      (fun _ _ _ _ h => by cases h; exact hm)
      (fun os hne hlen => reflectCallOut?_prim_none_of_length hci hm hne
        (by rw [hlen]; simp [Exprs.reflectList])) hl hargs

/-- パイプの節点の段を右辺で選ぶ段（仮引数が一つの組込みの関数を右辺の呼出しに置く形も、組込みの段で済ます）。 -/
theorem MathStepHyps.pipe_of_funs_prims {S : List FunName}
    (hname : ∀ f ∈ S, (Rf.reflect f || Rf.accessor f || Rf.tester f || Rf.widening f) = true →
      ∀ (ts' : List Ty) (es : List Eff) (xs : List RangeIx) (l : Expr), Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok l →
      Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.pipe l (.funName f ts' es xs)))
    (hcall : ∀ f ∈ S, (Rf.reflect f || Rf.accessor f || Rf.tester f || Rf.widening f) = true →
      ∀ (ts' : List Ty) (es : List Eff) (xs : List RangeIx) (labels : List (Option String)) (positions : List Nat)
        (args : Exprs) (l : Expr), Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok l →
      (∀ e ∈ args.reflectList, Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) →
      Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.pipe l (.call (.funName f ts' es xs) labels positions args)))
    (hpa : ∀ q E, Ok q E → ReflectPrimRetAgree q.B) (hstr : ∀ q E, Ok q E → ReflectStrAddInputsAgree q)
    (hcons : ∀ q E, Ok q E → cons = q.D.core.cons ∧ CheckFormation.Input.Sound q.formation q.D.core)
    (hpsig : ∀ q E, Ok q E → ∀ b ∈ reflectPrimNames, ∃ sg, q.B.sig b = some sg) :
    ∀ l rhs, (Expr.pipe l rhs).reflectUses.funs ⊆ S → Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok l →
      (∀ f labels positions args, rhs = .call f labels positions args →
        ∀ e ∈ args.reflectList, Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) →
      (∀ c us args, rhs = .conCall c us args → ∀ e ∈ args.reflectList, Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) →
      Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.pipe l rhs) :=
  MathStepHyps.pipe_of_funs hname hcall
    (fun b hmem hci hm _ _ _ _ _ _ _ ihl ih => by
      obtain ⟨⟨s, hslot⟩, hlen⟩ := reflectPrimNames_one hmem hci hm
      exact Expr.MathInv.pipeCallPrimAny hpa (fun q E h => hpsig q E h b hmem) hslot hlen hci hm ihl ih)
    hpa hstr hcons

/-! ## 関数ごとの分類の事実から段を組む

写しの環境が分類する名前の関数（判定の関数、欄の参照、幅を広げる変換、`@reflect` の関数）ごとに、段が読む事実を
`MathFunClass` に置き、呼出し・右辺が名前のパイプ・右辺が呼出しのパイプの三つの段を出す。`@reflect` の関数は、三つの段
（`Expr.MathInv.callReflect`・`pipeReflect`・`pipeCallReflect` が出す形）をそのまま事実に置く。 -/

/-- 名前の関数の分類の事実。 -/
inductive MathFunClass (Obs : MetricObligation → Prop) (cons : ConName → Option ConDecl) (ι : SymbolModel)
    (ts : List Ty) (η : ObservationEnvModel) (Q : CallCond) (B : ReflectBodyEnv) (rows : List Bool) (C : TypeCtx)
    (Rf : ReflectEnv) (Ok : Check.Input → ReflectTermEnv → Prop) (f : FunName) : Prop where
  | tester (Renv : ReflectEnv) (c : ConName) (htest : B.testerOf f = some c)
      (hagree : ∀ q E, Ok q E → ReflectInputsAgree q B E Renv)
  | accessor (Renv : ReflectEnv) (r : FieldRef) (dn : DataName) (n : Nat) (fa : Ty)
      (hfacts : ∀ q E, Ok q E → AccessorFacts cons B Renv f r dn n fa q E)
  | widen (hwd : ∀ q E, Ok q E → ∀ fd, q.D.funs f = some fd → reflectWidenDeclOk fd = true)
      (hdecl : ∀ q E, Ok q E → ∃ fd, q.D.funs f = some fd)
      (htest : B.testerOf f = none) (hsig : ∀ q E, Ok q E → E.sigOf f = none)
      (hacc : ∀ q E, Ok q E → E.accessorOf f = none)
  | reflect
      (hcall : ∀ (ts' : List Ty) (es : List Eff) (xs : List RangeIx) (labels : List (Option String))
        (positions : List Nat) (args : Exprs), (∀ e ∈ args.reflectList, Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) →
        Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.call (.funName f ts' es xs) labels positions args))
      (hpipe : ∀ (ts' : List Ty) (es : List Eff) (xs : List RangeIx) (l : Expr),
        Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok l →
        Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.pipe l (.funName f ts' es xs)))
      (hpipeCall : ∀ (ts' : List Ty) (es : List Eff) (xs : List RangeIx) (labels : List (Option String))
        (positions : List Nat) (args : Exprs) (l : Expr), Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok l →
        (∀ e ∈ args.reflectList, Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) →
        Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.pipe l (.call (.funName f ts' es xs) labels positions args)))

/-- 分類の事実から、呼出しの段。 -/
theorem MathFunClass.call {f : FunName} (h : MathFunClass Obs cons ι ts η Q B rows C Rf Ok f)
    (ts' : List Ty) (es : List Eff) (xs : List RangeIx) (labels : List (Option String)) (positions : List Nat)
    (args : Exprs) (ih : ∀ e ∈ args.reflectList, Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.call (.funName f ts' es xs) labels positions args) := by
  cases h with
  | tester Renv c htest hagree => exact Expr.MathInv.callTester hagree htest ih
  | accessor Renv r dn n fa hfacts => exact Expr.MathInv.callAccessor hfacts ih
  | widen hwd hdecl htest hsig hacc => exact Expr.MathInv.callWiden hwd hdecl htest hsig hacc ih
  | reflect hcall _ _ => exact hcall ts' es xs labels positions args ih

/-- 分類の事実から、右辺が名前のパイプの段。 -/
theorem MathFunClass.pipe {f : FunName} (h : MathFunClass Obs cons ι ts η Q B rows C Rf Ok f)
    (ts' : List Ty) (es : List Eff) (xs : List RangeIx) (l : Expr)
    (ihl : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok l) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.pipe l (.funName f ts' es xs)) := by
  cases h with
  | tester Renv c htest hagree => exact Expr.MathInv.pipeTester hagree htest ihl
  | accessor Renv r dn n fa hfacts => exact Expr.MathInv.pipeAccessor hfacts ihl
  | widen hwd _ htest hsig hacc => exact Expr.MathInv.pipeWiden hwd htest hsig hacc ihl
  | reflect _ hpipe _ => exact hpipe ts' es xs l ihl

/-- 分類の事実から、右辺が呼出しのパイプの段。 -/
theorem MathFunClass.pipeCall {f : FunName} (h : MathFunClass Obs cons ι ts η Q B rows C Rf Ok f)
    (ts' : List Ty) (es : List Eff) (xs : List RangeIx) (labels : List (Option String)) (positions : List Nat)
    (args : Exprs) (l : Expr) (ihl : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok l)
    (ih : ∀ e ∈ args.reflectList, Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.pipe l (.call (.funName f ts' es xs) labels positions args)) := by
  cases h with
  | tester Renv c htest hagree => exact Expr.MathInv.pipeCallTesterAny hagree htest ihl ih
  | accessor Renv r dn n fa hfacts => exact Expr.MathInv.pipeCallAccessorAny hfacts ihl ih
  | widen hwd hdecl htest hsig hacc => exact Expr.MathInv.pipeCallWidenAny hwd hdecl htest hsig hacc ihl ih
  | reflect _ _ hpipeCall => exact hpipeCall ts' es xs labels positions args l ihl ih

/-- 帰納法の前提を、段が `Ok` から読む事実と、分類される `S` の関数ごとの分類の事実から組む。 -/
theorem MathStepHyps.ofClasses {S : List FunName}
    (ops : ∀ q E, Ok q E → ReflectOpMathAgree q)
    (const : ∀ q E path₀, Ok q E → Ok (q.forConstant path₀) E)
    (consFacts : ∀ q E, Ok q E → cons = q.D.core.cons ∧ CheckFormation.Input.Sound q.formation q.D.core)
    (recordUpdate : ∀ q E, Ok q E → E.RecordUpdateConAgree cons)
    (patterns : ∀ q E, Ok q E → ReflectPatternDeclsAgree q B)
    (read : ConsFieldsReadable cons) (ctxValue : ∀ x ∈ C, x.kind = .value)
    (push : ∀ q E te t, Ok q E → Ok q (E.push te t))
    (hpa : ∀ q E, Ok q E → ReflectPrimRetAgree q.B) (hstr : ∀ q E, Ok q E → ReflectStrAddInputsAgree q)
    (hpsig : ∀ q E, Ok q E → ∀ b ∈ reflectPrimNames, ∃ sg, q.B.sig b = some sg)
    (hcls : ∀ f ∈ S, (Rf.reflect f || Rf.accessor f || Rf.tester f || Rf.widening f) = true →
      MathFunClass Obs cons ι ts η Q B rows C Rf Ok f) :
    MathStepHyps Obs cons ι ts η Q B rows C Rf Ok S where
  ops := ops
  const := const
  consFacts := consFacts
  recordUpdate := recordUpdate
  patterns := patterns
  read := read
  ctxValue := ctxValue
  push := push
  call := MathStepHyps.call_of_funs (fun f hf hk => (hcls f hf hk).call) hpa hstr hpsig
  pipe := MathStepHyps.pipe_of_funs_prims (fun f hf hk => (hcls f hf hk).pipe)
    (fun f hf hk => (hcls f hf hk).pipeCall) hpa hstr consFacts hpsig

/-! ## 入口の入力と環境から作る `Ok`

段の前提 `Ok` は、定数の式の入力（`Check.Input.forConstant`）と局所の束縛（`ReflectTermEnv.push`）で閉じる必要がある。
入口の入力 `q₀` に定数の式の入力を何度か当て、入口の環境 `E₀` の局所の列だけを替えたものを `MathFrame q₀ E₀` とする。
定数の式の入力は証明の上限だけを替え、局所の列は宣言の表を読む事実に現れないので、入口の事実は `MathFrame` の全体に移る。 -/

/-- 入口の入力と環境から、定数の式の入力と局所の列の差し替えで届く入力と環境。 -/
def MathFrame (q₀ : Check.Input) (E₀ : ReflectTermEnv) (q : Check.Input) (E : ReflectTermEnv) : Prop :=
  ∃ (ps : List (List Nat)) (ls : List (Option Term × Ty)),
    q = ps.foldl Check.Input.forConstant q₀ ∧ E = { E₀ with locals := ls }

theorem MathFrame.refl (q₀ : Check.Input) (E₀ : ReflectTermEnv) : MathFrame q₀ E₀ q₀ E₀ :=
  ⟨[], E₀.locals, rfl, rfl⟩

theorem MathFrame.const {q₀ : Check.Input} {E₀ : ReflectTermEnv} {q : Check.Input} {E : ReflectTermEnv}
    (h : MathFrame q₀ E₀ q E) (path : List Nat) : MathFrame q₀ E₀ (q.forConstant path) E := by
  obtain ⟨ps, ls, rfl, rfl⟩ := h
  exact ⟨ps ++ [path], ls, by rw [List.foldl_append]; rfl, rfl⟩

theorem MathFrame.push {q₀ : Check.Input} {E₀ : ReflectTermEnv} {q : Check.Input} {E : ReflectTermEnv}
    (h : MathFrame q₀ E₀ q E) (te : Option Term) (t : Ty) : MathFrame q₀ E₀ q (E.push te t) := by
  obtain ⟨ps, ls, rfl, rfl⟩ := h
  exact ⟨ps, (te, t) :: ls, rfl, rfl⟩

/-- 入口で局所の列を限らずに成り立ち、定数の式の入力で保たれる事実は、`MathFrame` の全体で成り立つ。 -/
theorem MathFrame.induct {q₀ : Check.Input} {E₀ : ReflectTermEnv} (P : Check.Input → ReflectTermEnv → Prop)
    (h0 : ∀ ls, P q₀ { E₀ with locals := ls }) (hc : ∀ q E path, P q E → P (q.forConstant path) E)
    {q : Check.Input} {E : ReflectTermEnv} (h : MathFrame q₀ E₀ q E) : P q E := by
  obtain ⟨ps, ls, rfl, rfl⟩ := h
  induction ps generalizing q₀ with
  | nil => exact h0 ls
  | cons p ps ih => exact ih (q₀ := q₀.forConstant p) (fun ls' => hc _ _ p (h0 ls'))

/-- 局所の列を替えても、写しの入力の対応は保たれる（対応は局所の列を読まない）。 -/
theorem ReflectInputsAgree.withLocals {q : Check.Input} {B : ReflectBodyEnv} {E : ReflectTermEnv} {Renv : ReflectEnv}
    (h : ReflectInputsAgree q B E Renv) (ls : List (Option Term × Ty)) :
    ReflectInputsAgree q B { E with locals := ls } Renv :=
  ⟨⟨h.decls.sigs, h.decls.cons, h.decls.bodyCons⟩, h.patterns, h.testers, h.accessors, h.widenings, h.prims, h.ops,
    h.noTopApp⟩

/-- `@reflect` の関数の呼出しの事実は、入口で成り立てば `MathFrame` の全体で成り立つ。 -/
theorem ReflectCallFacts.ofFrame {cons : ConName → Option ConDecl} {prog : Program} {formation' : CheckFormation.Input}
    {U : ReflectUniverse} {fB f : FunName} {Renv : ReflectEnv} {q₀ : Check.Input} {E₀ : ReflectTermEnv}
    (h0 : ReflectCallFacts cons prog formation' U fB f Renv q₀ E₀) :
    ∀ q E, MathFrame q₀ E₀ q E → ReflectCallFacts cons prog formation' U fB f Renv q E :=
  fun _ _ h => MathFrame.induct (ReflectCallFacts cons prog formation' U fB f Renv)
    (fun ls => ⟨h0.hcons, h0.consFacts, h0.agree.withLocals ls, h0.sound, h0.sigEnv, h0.sig, h0.decl⟩)
    (fun _ _ path h => ⟨h.hcons, h.consFacts, h.agree.forConstant path, Check.Input.forConstant_sound h.sound path,
      h.sigEnv, h.sig, h.decl⟩) h

/-- 欄の参照の関数の事実は、入口で成り立てば `MathFrame` の全体で成り立つ。 -/
theorem AccessorFacts.ofFrame {cons : ConName → Option ConDecl} {B : ReflectBodyEnv} {Renv : ReflectEnv} {f : FunName}
    {r : FieldRef} {dn : DataName} {n : Nat} {fa : Ty} {q₀ : Check.Input} {E₀ : ReflectTermEnv}
    (h0 : AccessorFacts cons B Renv f r dn n fa q₀ E₀) :
    ∀ q E, MathFrame q₀ E₀ q E → AccessorFacts cons B Renv f r dn n fa q E :=
  fun _ _ h => MathFrame.induct (AccessorFacts cons B Renv f r dn n fa)
    (fun ls => ⟨h0.hcons, h0.sound, h0.agree.withLocals ls, h0.single, h0.acc, h0.decl⟩)
    (fun _ _ path h => ⟨h.hcons, h.sound, h.agree.forConstant path, h.single, h.acc, h.decl⟩) h

/-- 写しの入力の対応は、入口で成り立てば `MathFrame` の全体で成り立つ。 -/
theorem ReflectInputsAgree.ofFrame {B : ReflectBodyEnv} {Renv : ReflectEnv} {q₀ : Check.Input} {E₀ : ReflectTermEnv}
    (h0 : ReflectInputsAgree q₀ B E₀ Renv) : ∀ q E, MathFrame q₀ E₀ q E → ReflectInputsAgree q B E Renv :=
  fun _ _ h => MathFrame.induct (fun q E => ReflectInputsAgree q B E Renv) (fun ls => h0.withLocals ls)
    (fun _ _ path h => h.forConstant path) h

/-- 入力だけを読み、定数の式の入力で保たれる事実は、入口で成り立てば `MathFrame` の全体で成り立つ。 -/
theorem MathFrame.input {q₀ : Check.Input} {E₀ : ReflectTermEnv} (P : Check.Input → Prop) (h0 : P q₀)
    (hc : ∀ q path, P q → P (q.forConstant path)) : ∀ q E, MathFrame q₀ E₀ q E → P q :=
  fun _ _ h => MathFrame.induct (fun q _ => P q) (fun _ => h0) (fun q _ path h => hc q path h) h

/-- 環境の宣言の表だけを読む事実（局所の列を読まない）は、入口で成り立てば `MathFrame` の全体で成り立つ。 -/
theorem MathFrame.env {q₀ : Check.Input} {E₀ : ReflectTermEnv} (P : ReflectTermEnv → Prop)
    (h0 : ∀ ls, P { E₀ with locals := ls }) : ∀ q E, MathFrame q₀ E₀ q E → P E :=
  fun _ _ h => MathFrame.induct (fun _ E => P E) h0 (fun _ _ _ h => h) h

/-- 帰納法の前提を、`Ok` を `MathFrame q₀ E₀` に取り、入口の入力と環境の事実と関数ごとの分類の事実から組む。 -/
theorem MathStepHyps.ofFrame {S : List FunName} {q₀ : Check.Input} {E₀ : ReflectTermEnv}
    (ops : ReflectOpMathAgree q₀)
    (consFacts : cons = q₀.D.core.cons ∧ CheckFormation.Input.Sound q₀.formation q₀.D.core)
    (recordUpdate : E₀.RecordUpdateConAgree cons) (patterns : ReflectPatternDeclsAgree q₀ B)
    (read : ConsFieldsReadable cons) (ctxValue : ∀ x ∈ C, x.kind = .value)
    (hpa : ReflectPrimRetAgree q₀.B) (hstr : ReflectStrAddInputsAgree q₀)
    (hpsig : ∀ b ∈ reflectPrimNames, ∃ sg, q₀.B.sig b = some sg)
    (hcls : ∀ f ∈ S, (Rf.reflect f || Rf.accessor f || Rf.tester f || Rf.widening f) = true →
      MathFunClass Obs cons ι ts η Q B rows C Rf (MathFrame q₀ E₀) f) :
    MathStepHyps Obs cons ι ts η Q B rows C Rf (MathFrame q₀ E₀) S :=
  MathStepHyps.ofClasses (MathFrame.input _ ops (fun _ _ h => h)) (fun _ _ path h => h.const path)
    (MathFrame.input _ consFacts (fun _ _ h => h)) (MathFrame.env _ (fun _ => recordUpdate))
    (MathFrame.input _ patterns (fun _ _ h => ⟨h.cons, h.atoms, h.ctors, h.fields⟩)) read ctxValue
    (fun _ _ te t h => h.push te t) (MathFrame.input _ hpa (fun _ _ h => h))
    (MathFrame.input _ hstr (fun _ path h => h.forConstant path)) (MathFrame.input _ hpsig (fun _ _ h => h)) hcls

/-- 帰納法の前提の入口の事実の出どころ（プログラムの検査と入力の対応の前提）: `Ok` を本体の入口の `MathFrame` に取り、
演算子・構成子の表・record の更新・パターンの宣言・組込みの表の事実を、入力 `q` の前提から入口の入力へ移す。残る前提は、
関数ごとの分類の事実だけである。 -/
theorem MathStepHyps.ofFrame_checkProgram {q : Check.Input} {p : Program}
    (hid : CheckPreparation.prepare q p = ⟨q, p⟩) (hq : q.Sound) (hcons0 : cons = q.D.core.cons)
    (hcp : cons = p.cons) (hread : ConsFieldsReadable cons) (hv : p.declarations.core.VarianceValid)
    (hctors : ∀ c cd, p.cons c = some cd → c ∈ p.dataConstructors cd.data)
    (hcons : q.D.cons = p.cons)
    (hlook : ∀ g x, p.lookupFun Def.toFunDecl (@accessorDecl) testerDecl g = some x → q.D.funs g = some x)
    (hwiden : ∀ g, g ∈ reflectWideningNames → p.reflectFunKind g = none →
      ∀ d' : FunDecl, q.D.funs g = some d' → d'.ret.reflectSlot = .fixed .integer)
    (hprim : ReflectPrimInputsAgree q) (hops : ReflectOpInputsAgree q)
    (hkinds : (∀ g d', p.defs g = some d' → p.isReflectFun g = true → d'.ret.NoTopApp) ∧
      ∀ c cd, p.cons c = some cd → ∀ a ∈ cd.args, a.NoTopApp)
    (hopr : ReflectOpRetInputsAgree q) (hpr : ReflectPrimRetInputsAgree q) (hstr : ReflectStrAddInputsAgree q)
    (hpsig : ∀ b ∈ reflectPrimNames, ∃ sg, q.B.sig b = some sg)
    {formation : CheckFormation.Input} {guideOf : FunName → Option Check.Guide} {U : ReflectUniverse}
    {R : ReflectEnv} {choice : FunName → Option DefaultMeasureChoice} {f : FunName} {r : LogicDef} {dd : Def}
    (hl : (p.reflectDefsWith formation guideOf U R choice).lookup f = some r) (hd : p.defs f = some dd)
    {S : List FunName}
    (hcls : ∀ g ∈ S, (Rf.reflect g || Rf.accessor g || Rf.tester g || Rf.widening g) = true →
      MathFunClass Obs cons ι ts η Q (p.reflectBodyEnv q.formation (.ofInput q) f) rows dd.tparams Rf
        (MathFrame (CheckDeclarations.definitionInput (p.reflectFunInput q f) dd) (p.reflectTermEnv dd)) g) :
    MathStepHyps Obs cons ι ts η Q (p.reflectBodyEnv q.formation (.ofInput q) f) rows dd.tparams Rf
      (MathFrame (CheckDeclarations.definitionInput (p.reflectFunInput q f) dd) (p.reflectTermEnv dd)) S := by
  have hfi : p.reflectFunInput q f =
      { q with D := q.D.withView (p.functionViews f), proofSteps := q.functionSteps f } := by
    simp only [Program.reflectFunInput, hid]
  have hagree := ReflectInputsAgree.of_program_reflectFunInput (U := .ofInput q) (f := f) (d := dd) hcons hlook hwiden
    hprim hops hkinds
  have hru : (p.reflectTermEnv dd).RecordUpdateConAgree cons := by
    rw [hcp]; exact (Program.reflectTermEnv_recordUpdateAgree hv hctors dd).con
  have hopq : ReflectOpRetInputsAgree (CheckDeclarations.definitionInput (p.reflectFunInput q f) dd) := by
    rw [hfi]; exact hopr
  have hcf : cons = (CheckDeclarations.definitionInput (p.reflectFunInput q f) dd).D.core.cons ∧
      CheckFormation.Input.Sound (CheckDeclarations.definitionInput (p.reflectFunInput q f) dd).formation
        (CheckDeclarations.definitionInput (p.reflectFunInput q f) dd).D.core := by
    rw [hfi]; exact ⟨hcons0, hq.formation.ctors, hq.formation.fields⟩
  have hprq : ReflectPrimRetAgree (CheckDeclarations.definitionInput (p.reflectFunInput q f) dd).B := by
    rw [hfi]; exact hpr
  have hstq : ReflectStrAddInputsAgree (CheckDeclarations.definitionInput (p.reflectFunInput q f) dd) := by
    rw [hfi]; exact hstr
  have hpsq : ∀ b ∈ reflectPrimNames,
      ∃ sg, (CheckDeclarations.definitionInput (p.reflectFunInput q f) dd).B.sig b = some sg := by
    rw [hfi]; exact hpsig
  exact MathStepHyps.ofFrame (ReflectOpRetInputsAgree.math hopq) hcf hru hagree.patterns hread
    (Program.reflectDefsWith_tparams_value hl hd) hprq hstq hpsq hcls

/-- 段の前提の組の出どころ（data の型の構成子の一覧の完全を前提に置かない形）: record の更新の構成子の一意は検査の網羅の判定
から読むので、写しの環境には構成子の一意を求めない。ほかは `MathStepHyps.ofFrame_checkProgram` と同じ。 -/
theorem MathStepHyps.ofFrame_checkProgram_all {q : Check.Input} {p : Program}
    (hid : CheckPreparation.prepare q p = ⟨q, p⟩) (hq : q.Sound) (hcons0 : cons = q.D.core.cons)
    (hcp : cons = p.cons) (hread : ConsFieldsReadable cons) (hv : p.declarations.core.VarianceValid)
    (hcons : q.D.cons = p.cons)
    (hlook : ∀ g x, p.lookupFun Def.toFunDecl (@accessorDecl) testerDecl g = some x → q.D.funs g = some x)
    (hwiden : ∀ g, g ∈ reflectWideningNames → p.reflectFunKind g = none →
      ∀ d' : FunDecl, q.D.funs g = some d' → d'.ret.reflectSlot = .fixed .integer)
    (hprim : ReflectPrimInputsAgree q) (hops : ReflectOpInputsAgree q)
    (hkinds : (∀ g d', p.defs g = some d' → p.isReflectFun g = true → d'.ret.NoTopApp) ∧
      ∀ c cd, p.cons c = some cd → ∀ a ∈ cd.args, a.NoTopApp)
    (hopr : ReflectOpRetInputsAgree q) (hpr : ReflectPrimRetInputsAgree q) (hstr : ReflectStrAddInputsAgree q)
    (hpsig : ∀ b ∈ reflectPrimNames, ∃ sg, q.B.sig b = some sg)
    {formation : CheckFormation.Input} {guideOf : FunName → Option Check.Guide} {U : ReflectUniverse}
    {R : ReflectEnv} {choice : FunName → Option DefaultMeasureChoice} {f : FunName} {r : LogicDef} {dd : Def}
    (hl : (p.reflectDefsWith formation guideOf U R choice).lookup f = some r) (hd : p.defs f = some dd)
    {S : List FunName}
    (hcls : ∀ g ∈ S, (Rf.reflect g || Rf.accessor g || Rf.tester g || Rf.widening g) = true →
      MathFunClass Obs cons ι ts η Q (p.reflectBodyEnv q.formation (.ofInput q) f) rows dd.tparams Rf
        (MathFrame (CheckDeclarations.definitionInput (p.reflectFunInput q f) dd) (p.reflectTermEnv dd)) g) :
    MathStepHyps Obs cons ι ts η Q (p.reflectBodyEnv q.formation (.ofInput q) f) rows dd.tparams Rf
      (MathFrame (CheckDeclarations.definitionInput (p.reflectFunInput q f) dd) (p.reflectTermEnv dd)) S := by
  have hfi : p.reflectFunInput q f =
      { q with D := q.D.withView (p.functionViews f), proofSteps := q.functionSteps f } := by
    simp only [Program.reflectFunInput, hid]
  have hagree := ReflectInputsAgree.of_program_reflectFunInput (U := .ofInput q) (f := f) (d := dd) hcons hlook hwiden
    hprim hops hkinds
  have hru : (p.reflectTermEnv dd).RecordUpdateConAgree cons := by
    rw [hcp]; exact Program.reflectTermEnv_recordUpdateConAgree hv dd
  have hopq : ReflectOpRetInputsAgree (CheckDeclarations.definitionInput (p.reflectFunInput q f) dd) := by
    rw [hfi]; exact hopr
  have hcf : cons = (CheckDeclarations.definitionInput (p.reflectFunInput q f) dd).D.core.cons ∧
      CheckFormation.Input.Sound (CheckDeclarations.definitionInput (p.reflectFunInput q f) dd).formation
        (CheckDeclarations.definitionInput (p.reflectFunInput q f) dd).D.core := by
    rw [hfi]; exact ⟨hcons0, hq.formation.ctors, hq.formation.fields⟩
  have hprq : ReflectPrimRetAgree (CheckDeclarations.definitionInput (p.reflectFunInput q f) dd).B := by
    rw [hfi]; exact hpr
  have hstq : ReflectStrAddInputsAgree (CheckDeclarations.definitionInput (p.reflectFunInput q f) dd) := by
    rw [hfi]; exact hstr
  have hpsq : ∀ b ∈ reflectPrimNames,
      ∃ sg, (CheckDeclarations.definitionInput (p.reflectFunInput q f) dd).B.sig b = some sg := by
    rw [hfi]; exact hpsig
  exact MathStepHyps.ofFrame (ReflectOpRetInputsAgree.math hopq) hcf hru hagree.patterns hread
    (Program.reflectDefsWith_tparams_value hl hd) hprq hstq hpsq hcls

/-- 入口の `MathFrame` を `Ok` に取る形: 写しの環境が判定の関数とする関数は、入力の対応の前提から、分類の事実を持つ。 -/
theorem MathFunClass.ofTester_checkProgram {q : Check.Input} {p : Program} (hcons : q.D.cons = p.cons)
    (hlook : ∀ g x, p.lookupFun Def.toFunDecl (@accessorDecl) testerDecl g = some x → q.D.funs g = some x)
    (hwiden : ∀ g, g ∈ reflectWideningNames → p.reflectFunKind g = none →
      ∀ d' : FunDecl, q.D.funs g = some d' → d'.ret.reflectSlot = .fixed .integer)
    (hprim : ReflectPrimInputsAgree q) (hops : ReflectOpInputsAgree q)
    (hkinds : (∀ g d', p.defs g = some d' → p.isReflectFun g = true → d'.ret.NoTopApp) ∧
      ∀ c cd, p.cons c = some cd → ∀ a ∈ cd.args, a.NoTopApp)
    {fB : FunName} {dd : Def} {f : FunName} {c : ConName}
    (htest : (p.reflectBodyEnv q.formation (.ofInput q) fB).testerOf f = some c) :
    MathFunClass Obs cons ι ts η Q (p.reflectBodyEnv q.formation (.ofInput q) fB) rows C Rf
      (MathFrame (CheckDeclarations.definitionInput (p.reflectFunInput q fB) dd) (p.reflectTermEnv dd)) f :=
  .tester _ c htest (ReflectInputsAgree.ofFrame (ReflectInputsAgree.of_program_reflectFunInput (U := .ofInput q)
    (f := fB) (d := dd) hcons hlook hwiden hprim hops hkinds))

/-- 入口の `MathFrame` を `Ok` に取る形: 写しの環境が幅を広げる変換とする関数は、入力の宣言の表の宣言が在って
`reflectWidenDeclOk` に通れば、分類の事実を持つ。 -/
theorem MathFunClass.ofWidening_checkProgram {q : Check.Input} {p : Program} {fB : FunName} {dd : Def} {g : FunName}
    (hw : (ReflectEnv.ofProgramWithWidening p).widening g = true)
    (hwdq : ∀ fd, q.D.funs g = some fd → reflectWidenDeclOk fd = true) (hdeclq : ∃ fd, q.D.funs g = some fd) :
    MathFunClass Obs cons ι ts η Q (p.reflectBodyEnv q.formation (.ofInput q) fB) rows C Rf
      (MathFrame (CheckDeclarations.definitionInput (p.reflectFunInput q fB) dd) (p.reflectTermEnv dd)) g := by
  have hk : p.reflectFunKind g = none := by
    simp only [ReflectEnv.ofProgramWithWidening, ReflectEnv.ofProgram, List.contains_iff_mem, List.mem_filter] at hw
    exact Option.isNone_iff_eq_none.mp hw.2
  obtain ⟨hsig, hacc, htest⟩ := Program.reflectFunKind_none hk
  obtain ⟨hfuns, -⟩ := Program.reflectFunInput_decls q p fB dd
  exact .widen
    (MathFrame.input (fun q' => ∀ fd, q'.D.funs g = some fd → reflectWidenDeclOk fd = true)
      (by rw [hfuns]; exact hwdq) (fun _ _ h => h))
    (MathFrame.input (fun q' => ∃ fd, q'.D.funs g = some fd) (by rw [hfuns]; exact hdeclq) (fun _ _ h => h))
    (htest _ _ _) (MathFrame.env (fun E => E.sigOf g = none) (fun _ => hsig))
    (MathFrame.env (fun E => E.accessorOf g = none) (fun _ => hacc))

/-- 入口の `MathFrame` を `Ok` に取る形: 写しの環境の欄の参照の関数は、整形式のプログラムで、欄の型の整形式と結果の型の
有限支持を入力の宣言について持てば、分類の事実を持つ。 -/
theorem MathFunClass.ofAccessor_checkProgram {q : Check.Input} {p : Program}
    (hid : CheckPreparation.prepare q p = ⟨q, p⟩) (hq : q.Sound) (hcons0 : cons = q.D.core.cons)
    (hcp : cons = p.cons) (hwf : p.WellFormed) (hcons : q.D.cons = p.cons)
    (hlook : ∀ g x, p.lookupFun Def.toFunDecl (@accessorDecl) testerDecl g = some x → q.D.funs g = some x)
    (hwiden : ∀ g, g ∈ reflectWideningNames → p.reflectFunKind g = none →
      ∀ d' : FunDecl, q.D.funs g = some d' → d'.ret.reflectSlot = .fixed .integer)
    (hprim : ReflectPrimInputsAgree q) (hops : ReflectOpInputsAgree q)
    (hkinds : (∀ g d', p.defs g = some d' → p.isReflectFun g = true → d'.ret.NoTopApp) ∧
      ∀ c cd, p.cons c = some cd → ∀ a ∈ cd.args, a.NoTopApp)
    {fB : FunName} {dd : Def} {g : FunName} {r : FieldRef} {dn : DataName} {n : Nat} {fa : Ty}
    (hao : p.reflectAccessorOf g = some (r, dn, n, fa))
    (hdeclq : ∀ c cd k cs, q.D.funs g = some (accessorDecl c cd k cs) → q.D.cons c = some cd → cd.args[k]? = some fa →
      fa.WF 0 cd.ntys 0 ∧ fa.RowsIn (· < 0) ∧ (accessorRet c cd k cs).Support (· ∈ q.formation.atoms)) :
    MathFunClass Obs cons ι ts η Q (p.reflectBodyEnv q.formation (.ofInput q) fB) rows C Rf
      (MathFrame (CheckDeclarations.definitionInput (p.reflectFunInput q fB) dd) (p.reflectTermEnv dd)) g := by
  have hfi : p.reflectFunInput q fB =
      { q with D := q.D.withView (p.functionViews fB), proofSteps := q.functionSteps fB } := by
    simp only [Program.reflectFunInput, hid]
  have hagree := ReflectInputsAgree.of_program_reflectFunInput (U := .ofInput q) (f := fB) (d := dd) hcons hlook hwiden
    hprim hops hkinds
  have hcf : cons = (CheckDeclarations.definitionInput (p.reflectFunInput q fB) dd).D.core.cons ∧
      CheckFormation.Input.Sound (CheckDeclarations.definitionInput (p.reflectFunInput q fB) dd).formation
        (CheckDeclarations.definitionInput (p.reflectFunInput q fB) dd).D.core := by
    rw [hfi]; exact ⟨hcons0, hq.formation.ctors, hq.formation.fields⟩
  have hdq : ∀ c cd k cs,
      (CheckDeclarations.definitionInput (p.reflectFunInput q fB) dd).D.funs g = some (accessorDecl c cd k cs) →
      (CheckDeclarations.definitionInput (p.reflectFunInput q fB) dd).D.cons c = some cd → cd.args[k]? = some fa →
      fa.WF 0 cd.ntys 0 ∧ fa.RowsIn (· < 0) ∧
        (accessorRet c cd k cs).Support (· ∈ (CheckDeclarations.definitionInput (p.reflectFunInput q fB) dd).formation.atoms) := by
    rw [hfi]; exact hdeclq
  have hsingle : (p.reflectTermEnv dd).AccessorSingleCon cons := by
    rw [hcp]; exact Program.reflectTermEnv_accessorSingleCon hwf dd
  exact .accessor _ r dn n fa (AccessorFacts.ofFrame ⟨hcf.1, hcf.2, hagree, hsingle, hao, hdq⟩)

/-! ## `@reflect` の関数の呼出しの事実の出どころ（プログラムの検査）

本体の入口の入力（関数の写しの入力の定義の入力）と環境（`Program.reflectTermEnv`）で、本体の使う `@reflect` の関数の
呼出しの事実を、プログラムの検査・表の検査と、写しの入力の対応の前提（`ReflectInputsAgree.of_program_reflectFunInput` の
前提）から出す。呼ばれる側の表の行は、表の検査から出す。 -/

/-- 入口の入力と環境での `@reflect` の関数の呼出しの事実。 -/
theorem ReflectCallFacts.of_checkProgram {q : Check.Input} {p : Program} {cons : ConName → Option ConDecl}
    (hid : CheckPreparation.prepare q p = ⟨q, p⟩) (hc : CheckTables.checkProgram q p = .ok ())
    (hq : q.Sound) (hn : CheckTables.NamesComplete q p)
    (hds : ∀ n d, p.defs n = some d → CheckDeclarations.DefSupport q d)
    (hext : CheckTables.Extends q.D p.declarations) (htab : p.reflectTableOk q = true)
    (hcons0 : cons = q.D.core.cons) (hcons : q.D.cons = p.cons)
    (hlook : ∀ g x, p.lookupFun Def.toFunDecl (@accessorDecl) testerDecl g = some x → q.D.funs g = some x)
    (hwiden : ∀ g, g ∈ reflectWideningNames → p.reflectFunKind g = none →
      ∀ d' : FunDecl, q.D.funs g = some d' → d'.ret.reflectSlot = .fixed .integer)
    (hprim : ReflectPrimInputsAgree q) (hops : ReflectOpInputsAgree q)
    (hkinds : (∀ g d', p.defs g = some d' → p.isReflectFun g = true → d'.ret.NoTopApp) ∧
      ∀ c cd, p.cons c = some cd → ∀ a ∈ cd.args, a.NoTopApp)
    {fB f : FunName} {dd df : Def} (hfd : p.defs f = some df) (hrf : p.isReflectFun f = true) :
    ReflectCallFacts cons p q.formation (.ofInput q) fB f (ReflectEnv.ofProgramWithWidening p)
      (CheckDeclarations.definitionInput (p.reflectFunInput q fB) dd) (p.reflectTermEnv dd) := by
  have hfi : p.reflectFunInput q fB =
      { q with D := q.D.withView (p.functionViews fB), proofSteps := q.functionSteps fB } := by
    simp only [Program.reflectFunInput, hid]
  have hsig : p.reflectCallSig f = some { ntys := df.tparams.length, params := df.params, ret := df.ret } := by
    simp [Program.reflectCallSig, hfd, hrf]
  obtain ⟨r, hl⟩ := Program.reflectDefs_lookup_of_callSig htab hsig
  have hfq : q.D.funs f = some df.toFunDecl := hext.1 f df.toFunDecl (Program.declarations_funs_of_defs hfd)
  have hcf := Program.calleeFacts_of_checkProgram hid hc hq hn hds hext hl hfq
  have hagree := ReflectInputsAgree.of_program_reflectFunInput (U := .ofInput q) (f := fB) (d := dd) hcons hlook hwiden
    hprim hops hkinds
  have hcfs := Program.consFacts_of_checkProgram hid hc hq hn
  have hsnd := (hq.withView (p.functionViews fB)).withProofSteps (q.functionSteps fB)
  obtain ⟨hfuns, -⟩ := Program.reflectFunInput_decls q p fB dd
  refine ⟨?_, ?_, hagree, ?_, rfl, ⟨_, hsig⟩, ⟨df.toFunDecl, by rw [hfuns]; exact hfq, hcf⟩⟩
  · rw [hfi]; exact hcons0
  · rw [hfi]; exact hcfs
  · rw [hfi]
    exact ⟨⟨hsnd.formation.ctors, hsnd.formation.fields⟩, hsnd.tables, hsnd.sat, hsnd.admits, hsnd.ranges, hsnd.operators⟩

/-- 関数の名前の頭の検査が通れば、宣言の表に関数の宣言がある。 -/
theorem CheckArguments.head_funName_decl {q : CheckFormation.Input} {D : Declarations} {B : Builtins}
    {sat : SatDec} {admits : AdmitsDec} {admitsR : RangeAdmitsDec} {caller : List Bool} {C : TypeCtx} {Γ : Ctx}
    {path : List Nat} {f : FunName} {ts : List Ty} {es : List Eff} {xs : List RangeIx} {g : HeadGuide} {t : Tel}
    {ds : List DictEv}
    (h : CheckArguments.head q D B sat admits admitsR caller C Γ path (.funName f ts es xs) g = some (t, ds)) :
    ∃ fd, D.funs f = some fd := by
  cases g <;> simp only [CheckArguments.head, reduceCtorEq] at h
  cases hrs : closedRanges xs with
  | none => simp [hrs] at h
  | some rs =>
    cases hf : D.funs f with
    | none => simp [hrs, hf] at h
    | some fd => exact ⟨fd, rfl⟩

/-- 直接の呼出しの検査（`E_CallDirect`）が通れば、呼ぶ関数の宣言がある。 -/
theorem Check.checkExprAt_callDirect_decl {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {f : FunName} {ts' : List Ty}
    {es : List Eff} {xs : List RangeIx} {labels : List (Option String)} {positions : List Nat} {args : Exprs}
    {a : Ty} {ε : Eff} {hh : Check.Hints} {gs : List Check.Guide}
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.call (.funName f ts' es xs) labels positions args) a ε
      (.node .E_CallDirect hh gs) = true) :
    ∃ fd, q.D.funs f = some fd := by
  rw [Check.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · rename_i f' labels' positions' args' ga' heq
    simp only [Expr.call.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    split at hc
    · rename_i t ds hhd
      unfold Check.head at hhd
      exact CheckArguments.head_funName_decl hhd
    · cases hc
  · cases hc

/-- 全値の直接の呼出しの検査（`E_CallDirectValues`）が通れば、呼ぶ関数の宣言がある。 -/
theorem Check.checkExprAt_callDirectValues_decl {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx}
    {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {f : FunName}
    {ts' : List Ty} {es : List Eff} {xs : List RangeIx} {labels : List (Option String)} {positions : List Nat}
    {args : Exprs} {a : Ty} {ε : Eff} {hh : Check.Hints} {gs : List Check.Guide}
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.call (.funName f ts' es xs) labels positions args) a ε
      (.node .E_CallDirectValues hh gs) = true) :
    ∃ fd, q.D.funs f = some fd := by
  rw [Check.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · rename_i f' labels' positions' args' heq
    simp only [Expr.call.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    split at hc
    · rename_i t ds vs hhd hv
      unfold Check.head at hhd
      exact CheckArguments.head_funName_decl hhd
    · cases hc
  · cases hc

/-- 宣言の仮引数が一つの関数の呼出しの言明（宣言の在ることを前提に置かない形）: 呼出しの検査が通れば宣言があるので、宣言の
無い入力では言明は空に成り立つ。 -/
theorem Expr.MathMeaningAtIn.of_callArity1_any {Obs : MetricObligation → Prop} {cons : ConName → Option ConDecl}
    {ι : SymbolModel} {ts : List Ty} {η : ObservationEnvModel} {Q : CallCond} {B : ReflectBodyEnv} {E : ReflectTermEnv}
    {path : List Pred} {f : FunName} {ts' : List Ty} {es : List Eff} {xs : List RangeIx}
    {labels : List (Option String)} {positions : List Nat} {args : Exprs} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    {ηΓ : ObservationEnvModel}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hone : ∀ fd, q.D.funs f = some fd → fd.params.length = 1)
    (H : ∀ e, positions = [0] → args = .cons e .nil →
      Expr.MathMeaningAtIn Obs cons ι ts η Q B (.call (.funName f ts' es xs) labels [0] (.cons e .nil)) q rows Δ C Γ Φ
        R p E path ηΓ) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.call (.funName f ts' es xs) labels positions args) q rows Δ C Γ Φ R p
      E path ηΓ := by
  cases hfd : q.D.funs f with
  | some fd => exact Expr.MathMeaningAtIn.of_callArity1 hr hD hη hΦ hfd (hone fd hfd) H
  | none =>
    intro path'
    refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_call B _ labels _ _)
      (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
    intro g a ε o hgp ha hg hc ho hObs hcvr
    exfalso
    obtain ⟨fd, h⟩ : ∃ fd, q.D.funs f = some fd := by
      rcases Check.call_funName_directGuide hgp hc ho with ⟨hh, gs, rfl⟩ | ⟨hh, gs, rfl⟩
      · exact Check.checkExprAt_callDirect_decl hc
      · exact Check.checkExprAt_callDirectValues_decl hc
    rw [hfd] at h
    cases h

/-- 右辺が仮引数が一つの関数の呼出しのパイプの言明（宣言の在ることを前提に置かない形）。 -/
theorem Expr.MathMeaningAtIn.of_pipeCallArity1_any {Obs : MetricObligation → Prop} {cons : ConName → Option ConDecl}
    {ι : SymbolModel} {ts : List Ty} {η : ObservationEnvModel} {Q : CallCond} {B : ReflectBodyEnv} {E : ReflectTermEnv}
    {path : List Pred} {f : FunName} {ts' : List Ty} {es : List Eff} {xs : List RangeIx} {l : Expr}
    {labels : List (Option String)} {positions : List Nat} {args : Exprs} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    {ηΓ : ObservationEnvModel}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hone : ∀ fd, q.D.funs f = some fd → fd.params.length = 1)
    (H : positions = [] →
      Expr.MathMeaningAtIn Obs cons ι ts η Q B (.pipe l (.call (.funName f ts' es xs) labels [] args)) q rows Δ C Γ Φ
        R p E path ηΓ) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.pipe l (.call (.funName f ts' es xs) labels positions args)) q rows Δ C
      Γ Φ R p E path ηΓ := by
  cases hfd : q.D.funs f with
  | some fd => exact Expr.MathMeaningAtIn.of_pipeCallArity1 hr hD hη hΦ hfd (hone fd hfd) H
  | none =>
    intro path'
    refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_pipe B _ _)
      (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
    intro g a ε o hgp ha hg hc ho hObs hcvr
    exfalso
    have ho' := ho
    unfold Expr.reflectCases? at ho'
    obtain ⟨gs, hgs, -⟩ := Option.bind_eq_some_iff.mp ho'
    rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, -⟩
    · rw [hgp] at hu
      subst hu
      rw [Check.checkExprAt.eq_def] at hc
      simp at hc
    · rw [hgp] at hn
      subst hn
      simp only [List.mem_singleton] at hr'
      subst hr'
      obtain ⟨t, ds, hhd, -⟩ := Check.checkExprAt_pipeCallDirect_callOk hc
      unfold Check.head at hhd
      obtain ⟨fd, h⟩ := CheckArguments.head_funName_decl hhd
      rw [hfd] at h
      cases h

section
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}
  {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv} {rows : List Bool} {C : TypeCtx}
  {Rf : ReflectEnv} {Ok : Check.Input → ReflectTermEnv → Prop}

/-- 幅を広げる変換の呼出し（宣言の在ることを前提に置かない形）。 -/
theorem Expr.MathInv.callWidenAll {f : FunName}
    (hwd : ∀ q E, Ok q E → ∀ fd, q.D.funs f = some fd → reflectWidenDeclOk fd = true)
    (htest : B.testerOf f = none) (hsig : ∀ q E, Ok q E → E.sigOf f = none)
    (hacc : ∀ q E, Ok q E → E.accessorOf f = none) {ts' : List Ty} {es : List Eff} {xs : List RangeIx}
    {labels : List (Option String)} {positions : List Nat} {args : Exprs}
    (ih : ∀ e ∈ args.reflectList, Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.call (.funName f ts' es xs) labels positions args) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  refine Expr.MathMeaningAtIn.of_callArity1_any k.reading k.transport k.subst k.facts
    (fun fd hfd => reflectWidenDeclOk_params_length (hwd q E k.ok fd hfd)) (fun e hp ha => ?_)
  subst hp ha
  exact Expr.MathInv.callWiden1 hwd htest hsig hacc (ih e (by simp [Exprs.reflectList])) q Δ Γ Φ R p E path ηΓ hs ho k

/-- 右辺が幅を広げる変換の呼出しのパイプ（宣言の在ることを前提に置かない形）。 -/
theorem Expr.MathInv.pipeCallWidenAll {f : FunName}
    (hwd : ∀ q E, Ok q E → ∀ fd, q.D.funs f = some fd → reflectWidenDeclOk fd = true)
    (htest : B.testerOf f = none) (hsig : ∀ q E, Ok q E → E.sigOf f = none)
    (hacc : ∀ q E, Ok q E → E.accessorOf f = none) {ts' : List Ty} {es : List Eff} {xs : List RangeIx} {l : Expr}
    {labels : List (Option String)} {positions : List Nat} {args : Exprs}
    (ihl : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok l)
    (ih : ∀ e ∈ args.reflectList, Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.pipe l (.call (.funName f ts' es xs) labels positions args)) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  have ho' := ho
  simp only [Expr.reflectOk, Bool.and_eq_true] at ho'
  have hargs := Expr.MathInv.mem_other (Δ := Δ) ih hs.2.2 ho'.2 k
  have hl := ihl q Δ Γ Φ R .other E path ηΓ hs.1 ho'.1.2 k
  refine Expr.MathMeaningAtIn.of_pipeCallArity1_any k.reading k.transport k.subst k.facts
    (fun fd hfd => reflectWidenDeclOk_params_length (hwd q E k.ok fd hfd)) (fun hp => ?_)
  subst hp
  cases args with
  | nil => exact Expr.MathInv.pipeCallWiden hwd htest hsig hacc ihl q Δ Γ Φ R p E path ηΓ hs ho k
  | cons e rest =>
    exact Expr.MathMeaningAtIn.pipeCall_of_outNone k.reading k.transport k.subst k.facts
      (fun _ _ _ _ h => by cases h)
      (fun os hne hlen => reflectCallOut?_funCall_none_of_length htest (hsig q E k.ok) hne
        (by rw [hlen]; simp [Exprs.reflectList])) hl hargs

/-- 幅を広げる変換の分類の事実（宣言の在ることを前提に置かない形）: 三つの段を `reflect` の形の事実に置く。 -/
theorem MathFunClass.ofWidenAll {f : FunName}
    (hwd : ∀ q E, Ok q E → ∀ fd, q.D.funs f = some fd → reflectWidenDeclOk fd = true)
    (htest : B.testerOf f = none) (hsig : ∀ q E, Ok q E → E.sigOf f = none)
    (hacc : ∀ q E, Ok q E → E.accessorOf f = none) :
    MathFunClass Obs cons ι ts η Q B rows C Rf Ok f :=
  .reflect (fun _ _ _ _ _ _ ih => Expr.MathInv.callWidenAll hwd htest hsig hacc ih)
    (fun _ _ _ _ ihl => Expr.MathInv.pipeWiden hwd htest hsig hacc ihl)
    (fun _ _ _ _ _ _ _ ihl ih => Expr.MathInv.pipeCallWidenAll hwd htest hsig hacc ihl ih)

/-- 入口の `MathFrame` を `Ok` に取る形（宣言の在ることを前提に置かない形）: 写しの環境が幅を広げる変換とする関数は、
入力の宣言の表の宣言が `reflectWidenDeclOk` に通れば、分類の事実を持つ。 -/
theorem MathFunClass.ofWidening_checkProgram_all {q : Check.Input} {p : Program} {fB : FunName} {dd : Def}
    {g : FunName} (hw : (ReflectEnv.ofProgramWithWidening p).widening g = true)
    (hwdq : ∀ fd, q.D.funs g = some fd → reflectWidenDeclOk fd = true) :
    MathFunClass Obs cons ι ts η Q (p.reflectBodyEnv q.formation (.ofInput q) fB) rows C Rf
      (MathFrame (CheckDeclarations.definitionInput (p.reflectFunInput q fB) dd) (p.reflectTermEnv dd)) g := by
  have hk : p.reflectFunKind g = none := by
    simp only [ReflectEnv.ofProgramWithWidening, ReflectEnv.ofProgram, List.contains_iff_mem, List.mem_filter] at hw
    exact Option.isNone_iff_eq_none.mp hw.2
  obtain ⟨hsig, hacc, htest⟩ := Program.reflectFunKind_none hk
  obtain ⟨hfuns, -⟩ := Program.reflectFunInput_decls q p fB dd
  exact MathFunClass.ofWidenAll
    (MathFrame.input (fun q' => ∀ fd, q'.D.funs g = some fd → reflectWidenDeclOk fd = true)
      (by rw [hfuns]; exact hwdq) (fun _ _ h => h))
    (htest _ _ _) (MathFrame.env (fun E => E.sigOf g = none) (fun _ => hsig))
    (MathFrame.env (fun E => E.accessorOf g = none) (fun _ => hacc))

end

section
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {cons : ConName → Option ConDecl}
  {rows : List Bool} {C : TypeCtx} {Rf : ReflectEnv} {Ok : Check.Input → ReflectTermEnv → Prop}

/-! ## `@reflect` の関数の分類の事実

本体の使う `@reflect` の関数は、表の行を持てば、三つの段（`Expr.MathInv.callReflect`・`pipeReflect`・`pipeCallReflect`）で
分類の事実を持つ。表の行は、実入口の表の検査から出す（`Program.reflectDefs_lookup_of_callSig`）。 -/

/-- 表の行を持つ `@reflect` の関数の分類の事実。 -/
theorem MathFunClass.ofReflect {formation formation' : CheckFormation.Input}
    {guideOf : FunName → Option Check.Guide} {prog : Program} {U : ReflectUniverse} {Rd : ReflectEnv}
    {choice : FunName → Option DefaultMeasureChoice} {L : LogicDefs} (hLt : L = prog.reflectDefsWith formation guideOf U Rd choice)
    {fB : FunName} {dB : LogicDef} {dd : Def} (hdB : L.lookup fB = some dB) (hdd : prog.defs fB = some dd)
    (hdec : L.ObligationsDecrease cons) (hev : L.EvalGuardOk)
    {tsB : List Ty} {osB : List (Option Observation)} (hlB : tsB.length = dB.tparams)
    (hwB : ∀ t ∈ tsB, t.WF 0 0 0) (hoB : ∀ t ∈ tsB, t.Ordinary)
    (hargsB : MathArgs cons (L.standardModel.withTypeArgs (Ty.typeArgSorts tsB)) (dB.params.map (·.subst tsB [])) osB)
    (hrefsB : ∀ p ∈ dB.argumentRefinements,
      p.interpret (L.standardModel.withTypeArgs (Ty.typeArgSorts tsB)) (ObservationEnvModel.ofArgs osB) = true)
    (IH : ∀ g ts' os', RankLt (L.fuelRank g (Ty.typeArgSorts ts') os') (L.fuelRank fB (Ty.typeArgSorts tsB) osB) →
      (L.ArgsPre cons L.standardModel g ts' os' → ∃ N o, L.evalFuel N g (Ty.typeArgSorts ts') os' = some o) ∧
        L.ResultHoldsAt cons L.standardModel g ts' os')
    (hι : ι = L.standardModel.withTypeArgs (Ty.typeArgSorts tsB)) (hη0 : η = ObservationEnvModel.ofArgs osB)
    (hts : ts = tsB) (hCd : C = dd.tparams) (hpar : ∀ τs os, ι.apply (.param 0) τs os = none)
    (hwf : LogicDefs.reflectWellFormedOk L = true) (hap : ι.apply = L.standardModel.apply)
    {Renv : ReflectEnv} {f : FunName} {d : LogicDef} (hd : L.lookup f = some d)
    (huse : f ∈ dd.body.reflectUses.funs)
    (hfacts : ∀ q E, Ok q E → ReflectCallFacts cons prog formation' U fB f Renv q E) :
    MathFunClass (fun ob => ob.eraseRanges ∈ dB.obligations) cons ι ts η
      (fun g s a => L.CallArgsPre cons ι η g s a ∧ L.CallCovered dB ι η g s a) (prog.reflectBodyEnv formation' U fB)
      rows C Rf Ok f :=
  .reflect
    (fun _ _ _ _ _ _ ih => Expr.MathInv.callReflect hLt hdB hdd hdec hev hlB hwB hoB hargsB hrefsB IH hι hη0 hts hCd
      hpar hwf hap hd huse hfacts ih)
    (fun _ _ _ _ ihl => Expr.MathInv.pipeReflect hLt hdB hdd hdec hev hlB hwB hoB hargsB hrefsB IH hι hη0 hts hCd
      hpar hwf hap hd huse hfacts ihl)
    (fun _ _ _ _ _ _ _ ihl ih => Expr.MathInv.pipeCallReflect hLt hdB hdd hdec hev hlB hwB hoB hargsB hrefsB IH hι
      hη0 hts hCd hpar hwf hap hd huse hfacts ihl ih)

/-- 実入口の表を使う形: 表の検査に通れば、本体の使う `@reflect` の関数（写しの環境が宣言の型を持つ関数）は、表の行を
持ち、分類の事実を持つ。呼ばれる側が別の成分の関数でも、行は表の検査から出る。 -/
theorem MathFunClass.ofReflectTable {q₀ : Check.Input} {prog : Program} {formation' : CheckFormation.Input}
    {L : LogicDefs} (hLt : L = prog.reflectDefs q₀) (htab : prog.reflectTableOk q₀ = true)
    {fB : FunName} {dB : LogicDef} {dd : Def} (hdB : L.lookup fB = some dB) (hdd : prog.defs fB = some dd)
    (hdec : L.ObligationsDecrease cons) (hev : L.EvalGuardOk)
    {tsB : List Ty} {osB : List (Option Observation)} (hlB : tsB.length = dB.tparams)
    (hwB : ∀ t ∈ tsB, t.WF 0 0 0) (hoB : ∀ t ∈ tsB, t.Ordinary)
    (hargsB : MathArgs cons (L.standardModel.withTypeArgs (Ty.typeArgSorts tsB)) (dB.params.map (·.subst tsB [])) osB)
    (hrefsB : ∀ p ∈ dB.argumentRefinements,
      p.interpret (L.standardModel.withTypeArgs (Ty.typeArgSorts tsB)) (ObservationEnvModel.ofArgs osB) = true)
    (IH : ∀ g ts' os', RankLt (L.fuelRank g (Ty.typeArgSorts ts') os') (L.fuelRank fB (Ty.typeArgSorts tsB) osB) →
      (L.ArgsPre cons L.standardModel g ts' os' → ∃ N o, L.evalFuel N g (Ty.typeArgSorts ts') os' = some o) ∧
        L.ResultHoldsAt cons L.standardModel g ts' os')
    (hι : ι = L.standardModel.withTypeArgs (Ty.typeArgSorts tsB)) (hη0 : η = ObservationEnvModel.ofArgs osB)
    (hts : ts = tsB) (hCd : C = dd.tparams) (hpar : ∀ τs os, ι.apply (.param 0) τs os = none)
    (hap : ι.apply = L.standardModel.apply)
    {Renv : ReflectEnv} {f : FunName} (huse : f ∈ dd.body.reflectUses.funs) (q : Check.Input) (E : ReflectTermEnv)
    (hok : Ok q E) (hfacts : ∀ q E, Ok q E → ReflectCallFacts cons prog formation' (.ofInput q₀) fB f Renv q E) :
    MathFunClass (fun ob => ob.eraseRanges ∈ dB.obligations) cons ι ts η
      (fun g s a => L.CallArgsPre cons ι η g s a ∧ L.CallCovered dB ι η g s a) (prog.reflectBodyEnv formation' (.ofInput q₀) fB)
      rows C Rf Ok f := by
  have F := hfacts q E hok
  obtain ⟨sig, hsig⟩ := F.sig
  rw [F.sigEnv] at hsig
  obtain ⟨d, hd⟩ := Program.reflectDefs_lookup_of_callSig htab hsig
  rw [← hLt] at hd
  have hwf : LogicDefs.reflectWellFormedOk L = true := by
    rw [hLt]
    simp only [Program.reflectTableOk, Bool.and_eq_true] at htab
    exact htab.2
  exact MathFunClass.ofReflect hLt hdB hdd hdec hev hlB hwB hoB hargsB hrefsB IH hι hη0 hts hCd hpar hwf hap hd huse
    hfacts


/-- 入口の `MathFrame` を `Ok` に取る形: 本体の使う `@reflect` の関数は、プログラムの検査と表の検査から、分類の事実を持つ。 -/
theorem MathFunClass.ofReflect_checkProgram {q : Check.Input} {p : Program}
    (hid : CheckPreparation.prepare q p = ⟨q, p⟩) (hc : CheckTables.checkProgram q p = .ok ())
    (hq : q.Sound) (hn : CheckTables.NamesComplete q p)
    (hds : ∀ n d, p.defs n = some d → CheckDeclarations.DefSupport q d)
    (hext : CheckTables.Extends q.D p.declarations) (htab : p.reflectTableOk q = true)
    (hcons0 : cons = q.D.core.cons) (hcons : q.D.cons = p.cons)
    (hlook : ∀ g x, p.lookupFun Def.toFunDecl (@accessorDecl) testerDecl g = some x → q.D.funs g = some x)
    (hwiden : ∀ g, g ∈ reflectWideningNames → p.reflectFunKind g = none →
      ∀ d' : FunDecl, q.D.funs g = some d' → d'.ret.reflectSlot = .fixed .integer)
    (hprim : ReflectPrimInputsAgree q) (hops : ReflectOpInputsAgree q)
    (hkinds : (∀ g d', p.defs g = some d' → p.isReflectFun g = true → d'.ret.NoTopApp) ∧
      ∀ c cd, p.cons c = some cd → ∀ a ∈ cd.args, a.NoTopApp)
    {fB : FunName} {dB : LogicDef} {dd : Def} (hdB : (p.reflectDefs q).lookup fB = some dB)
    (hdd : p.defs fB = some dd)
    (hdec : (p.reflectDefs q).ObligationsDecrease cons) (hev : (p.reflectDefs q).EvalGuardOk)
    {tsB : List Ty} {osB : List (Option Observation)} (hlB : tsB.length = dB.tparams)
    (hwB : ∀ t ∈ tsB, t.WF 0 0 0) (hoB : ∀ t ∈ tsB, t.Ordinary)
    (hargsB : MathArgs cons ((p.reflectDefs q).standardModel.withTypeArgs (Ty.typeArgSorts tsB))
      (dB.params.map (·.subst tsB [])) osB)
    (hrefsB : ∀ x ∈ dB.argumentRefinements,
      x.interpret ((p.reflectDefs q).standardModel.withTypeArgs (Ty.typeArgSorts tsB))
        (ObservationEnvModel.ofArgs osB) = true)
    (IH : ∀ g ts' os', RankLt ((p.reflectDefs q).fuelRank g (Ty.typeArgSorts ts') os')
        ((p.reflectDefs q).fuelRank fB (Ty.typeArgSorts tsB) osB) →
      ((p.reflectDefs q).ArgsPre cons (p.reflectDefs q).standardModel g ts' os' →
        ∃ N o, (p.reflectDefs q).evalFuel N g (Ty.typeArgSorts ts') os' = some o) ∧
        (p.reflectDefs q).ResultHoldsAt cons (p.reflectDefs q).standardModel g ts' os')
    (hι : ι = (p.reflectDefs q).standardModel.withTypeArgs (Ty.typeArgSorts tsB))
    (hη0 : η = ObservationEnvModel.ofArgs osB) (hts : ts = tsB) (hCd : C = dd.tparams)
    (hpar : ∀ τs os, ι.apply (.param 0) τs os = none) (hap : ι.apply = (p.reflectDefs q).standardModel.apply)
    {f : FunName} {df : Def} (hfd : p.defs f = some df) (hrf : p.isReflectFun f = true)
    (huse : f ∈ dd.body.reflectUses.funs) :
    MathFunClass (fun ob => ob.eraseRanges ∈ dB.obligations) cons ι ts η
      (fun g s a => (p.reflectDefs q).CallArgsPre cons ι η g s a ∧ (p.reflectDefs q).CallCovered dB ι η g s a)
      (p.reflectBodyEnv q.formation (.ofInput q) fB) rows C Rf
      (MathFrame (CheckDeclarations.definitionInput (p.reflectFunInput q fB) dd) (p.reflectTermEnv dd)) f :=
  MathFunClass.ofReflectTable rfl htab hdB hdd hdec hev hlB hwB hoB hargsB hrefsB IH hι hη0 hts hCd hpar hap huse _ _
    (MathFrame.refl _ _)
    (ReflectCallFacts.ofFrame (ReflectCallFacts.of_checkProgram (fB := fB) (dd := dd) hid hc hq hn hds hext htab hcons0
      hcons hlook hwiden hprim hops hkinds hfd hrf))


/-- `@reflect` の関数は通常の定義を持つ。 -/
theorem Program.defs_of_isReflectFun {p : Program} {f : FunName} (h : p.isReflectFun f = true) :
    ∃ df, p.defs f = some df := by
  cases hd : p.defs f with
  | some df => exact ⟨df, rfl⟩
  | none =>
    exfalso
    simp only [Program.isReflectFun, Bool.and_eq_true, Program.reflectFunKind, Program.lookupFun, hd] at h
    obtain ⟨-, h⟩ := h
    revert h
    cases p.accessors f with
    | some ck =>
      cases p.cons ck.1 <;> simp
    | none =>
      cases p.testers f with
      | none => simp
      | some c => cases p.cons c <;> simp

/-- 判定の関数（`Program.isReflectTester`）は、本体の写しの環境で判定の関数である。 -/
theorem Program.reflectBodyEnv_testerOf_of_isReflectTester {formation : CheckFormation.Input} {p : Program}
    {U : ReflectUniverse} {fB f : FunName} (h : p.isReflectTester f = true) :
    ∃ c, (p.reflectBodyEnv formation U fB).testerOf f = some c := by
  simp only [Program.isReflectTester, Program.reflectFunKind, Program.lookupFun] at h
  simp only [Program.reflectBodyEnv]
  revert h
  cases p.defs f with
  | some _ => simp
  | none =>
    cases p.accessors f with
    | some ck => cases p.cons ck.1 <;> simp
    | none =>
      cases ht : p.testers f with
      | none => simp
      | some c => cases hc : p.cons c <;> simp [hc]

/-- 本体の使う関数の分類の事実の選び: 写しの環境 `ReflectEnv.ofProgramWithWidening p` の分類で、`@reflect` の関数は
`MathFunClass.ofReflect_checkProgram`、判定の関数は `MathFunClass.ofTester_checkProgram` で分類の事実を持つ。残る前提は、
幅を広げる変換は、入力の宣言の表の宣言が在って `reflectWidenDeclOk` に通れば
`MathFunClass.ofWidening_checkProgram` で、欄の参照は、写しの環境の欄の参照の表が値を持ち、欄の型の整形式と結果の型の
有限支持を入力の宣言について持てば `MathFunClass.ofAccessor_checkProgram` で分類の事実を持つ。 -/
theorem MathFunClass.ofProgram_checkProgram {q : Check.Input} {p : Program}
    (hid : CheckPreparation.prepare q p = ⟨q, p⟩) (hc : CheckTables.checkProgram q p = .ok ())
    (hq : q.Sound) (hn : CheckTables.NamesComplete q p)
    (hds : ∀ n d, p.defs n = some d → CheckDeclarations.DefSupport q d)
    (hext : CheckTables.Extends q.D p.declarations) (htab : p.reflectTableOk q = true)
    (hcons0 : cons = q.D.core.cons) (hcons : q.D.cons = p.cons)
    (hlook : ∀ g x, p.lookupFun Def.toFunDecl (@accessorDecl) testerDecl g = some x → q.D.funs g = some x)
    (hwiden : ∀ g, g ∈ reflectWideningNames → p.reflectFunKind g = none →
      ∀ d' : FunDecl, q.D.funs g = some d' → d'.ret.reflectSlot = .fixed .integer)
    (hprim : ReflectPrimInputsAgree q) (hops : ReflectOpInputsAgree q)
    (hkinds : (∀ g d', p.defs g = some d' → p.isReflectFun g = true → d'.ret.NoTopApp) ∧
      ∀ c cd, p.cons c = some cd → ∀ a ∈ cd.args, a.NoTopApp)
    {fB : FunName} {dB : LogicDef} {dd : Def} (hdB : (p.reflectDefs q).lookup fB = some dB)
    (hdd : p.defs fB = some dd)
    (hdec : (p.reflectDefs q).ObligationsDecrease cons) (hev : (p.reflectDefs q).EvalGuardOk)
    {tsB : List Ty} {osB : List (Option Observation)} (hlB : tsB.length = dB.tparams)
    (hwB : ∀ t ∈ tsB, t.WF 0 0 0) (hoB : ∀ t ∈ tsB, t.Ordinary)
    (hargsB : MathArgs cons ((p.reflectDefs q).standardModel.withTypeArgs (Ty.typeArgSorts tsB))
      (dB.params.map (·.subst tsB [])) osB)
    (hrefsB : ∀ x ∈ dB.argumentRefinements,
      x.interpret ((p.reflectDefs q).standardModel.withTypeArgs (Ty.typeArgSorts tsB))
        (ObservationEnvModel.ofArgs osB) = true)
    (IH : ∀ g ts' os', RankLt ((p.reflectDefs q).fuelRank g (Ty.typeArgSorts ts') os')
        ((p.reflectDefs q).fuelRank fB (Ty.typeArgSorts tsB) osB) →
      ((p.reflectDefs q).ArgsPre cons (p.reflectDefs q).standardModel g ts' os' →
        ∃ N o, (p.reflectDefs q).evalFuel N g (Ty.typeArgSorts ts') os' = some o) ∧
        (p.reflectDefs q).ResultHoldsAt cons (p.reflectDefs q).standardModel g ts' os')
    (hι : ι = (p.reflectDefs q).standardModel.withTypeArgs (Ty.typeArgSorts tsB))
    (hη0 : η = ObservationEnvModel.ofArgs osB) (hts : ts = tsB) (hCd : C = dd.tparams)
    (hpar : ∀ τs os, ι.apply (.param 0) τs os = none) (hap : ι.apply = (p.reflectDefs q).standardModel.apply)
    (hwdq : ∀ g, (ReflectEnv.ofProgramWithWidening p).widening g = true →
      ∀ fd, q.D.funs g = some fd → reflectWidenDeclOk fd = true)
    (hdeclw : ∀ g, (ReflectEnv.ofProgramWithWidening p).widening g = true → ∃ fd, q.D.funs g = some fd)
    (hcp : cons = p.cons) (hwf : p.WellFormed)
    (haoq : ∀ g, (ReflectEnv.ofProgramWithWidening p).accessor g = true →
      ∃ r dn n fa, p.reflectAccessorOf g = some (r, dn, n, fa))
    (hdeclq : ∀ g r dn n fa, p.reflectAccessorOf g = some (r, dn, n, fa) →
      ∀ c cd k cs, q.D.funs g = some (accessorDecl c cd k cs) → q.D.cons c = some cd → cd.args[k]? = some fa →
        fa.WF 0 cd.ntys 0 ∧ fa.RowsIn (· < 0) ∧ (accessorRet c cd k cs).Support (· ∈ q.formation.atoms)) :
    ∀ g ∈ dd.body.reflectUses.funs,
      ((ReflectEnv.ofProgramWithWidening p).reflect g || (ReflectEnv.ofProgramWithWidening p).accessor g ||
        (ReflectEnv.ofProgramWithWidening p).tester g || (ReflectEnv.ofProgramWithWidening p).widening g) = true →
      MathFunClass (fun ob => ob.eraseRanges ∈ dB.obligations) cons ι ts η
        (fun g s a => (p.reflectDefs q).CallArgsPre cons ι η g s a ∧ (p.reflectDefs q).CallCovered dB ι η g s a)
        (p.reflectBodyEnv q.formation (.ofInput q) fB) rows C (ReflectEnv.ofProgramWithWidening p)
        (MathFrame (CheckDeclarations.definitionInput (p.reflectFunInput q fB) dd) (p.reflectTermEnv dd)) g := by
  intro g hg hk
  cases hr : p.isReflectFun g with
  | true =>
    obtain ⟨df, hfd⟩ := Program.defs_of_isReflectFun hr
    exact MathFunClass.ofReflect_checkProgram hid hc hq hn hds hext htab hcons0 hcons hlook hwiden hprim hops hkinds
      hdB hdd hdec hev hlB hwB hoB hargsB hrefsB IH hι hη0 hts hCd hpar hap hfd hr hg
  | false =>
    cases ht : p.isReflectTester g with
    | true =>
      obtain ⟨c, htc⟩ := Program.reflectBodyEnv_testerOf_of_isReflectTester (formation := q.formation)
        (U := .ofInput q) (fB := fB) ht
      exact MathFunClass.ofTester_checkProgram hcons hlook hwiden hprim hops hkinds htc
    | false =>
      have hr' : (ReflectEnv.ofProgramWithWidening p).reflect g = false := hr
      have ht' : (ReflectEnv.ofProgramWithWidening p).tester g = false := ht
      cases ha : (ReflectEnv.ofProgramWithWidening p).accessor g with
      | true =>
        obtain ⟨r, dn, n, fa, hao⟩ := haoq g ha
        exact MathFunClass.ofAccessor_checkProgram hid hq hcons0 hcp hwf hcons hlook hwiden hprim hops hkinds hao
          (hdeclq g r dn n fa hao)
      | false =>
        have hw : (ReflectEnv.ofProgramWithWidening p).widening g = true := by simpa [hr', ht', ha] using hk
        exact MathFunClass.ofWidening_checkProgram hw (hwdq g hw) (hdeclw g hw)


/-- 本体の使う関数の分類の事実の選び（幅を広げる変換の宣言の在ることを前提に置かない形）: 幅を広げる変換は、入力の
宣言の表の宣言が `reflectWidenDeclOk` に通れば `MathFunClass.ofWidening_checkProgram_all` で分類の事実を持つ。ほかは
`MathFunClass.ofProgram_checkProgram` と同じ。 -/
theorem MathFunClass.ofProgram_checkProgram_all {q : Check.Input} {p : Program}
    (hid : CheckPreparation.prepare q p = ⟨q, p⟩) (hc : CheckTables.checkProgram q p = .ok ())
    (hq : q.Sound) (hn : CheckTables.NamesComplete q p)
    (hds : ∀ n d, p.defs n = some d → CheckDeclarations.DefSupport q d)
    (hext : CheckTables.Extends q.D p.declarations) (htab : p.reflectTableOk q = true)
    (hcons0 : cons = q.D.core.cons) (hcons : q.D.cons = p.cons)
    (hlook : ∀ g x, p.lookupFun Def.toFunDecl (@accessorDecl) testerDecl g = some x → q.D.funs g = some x)
    (hwiden : ∀ g, g ∈ reflectWideningNames → p.reflectFunKind g = none →
      ∀ d' : FunDecl, q.D.funs g = some d' → d'.ret.reflectSlot = .fixed .integer)
    (hprim : ReflectPrimInputsAgree q) (hops : ReflectOpInputsAgree q)
    (hkinds : (∀ g d', p.defs g = some d' → p.isReflectFun g = true → d'.ret.NoTopApp) ∧
      ∀ c cd, p.cons c = some cd → ∀ a ∈ cd.args, a.NoTopApp)
    {fB : FunName} {dB : LogicDef} {dd : Def} (hdB : (p.reflectDefs q).lookup fB = some dB)
    (hdd : p.defs fB = some dd)
    (hdec : (p.reflectDefs q).ObligationsDecrease cons) (hev : (p.reflectDefs q).EvalGuardOk)
    {tsB : List Ty} {osB : List (Option Observation)} (hlB : tsB.length = dB.tparams)
    (hwB : ∀ t ∈ tsB, t.WF 0 0 0) (hoB : ∀ t ∈ tsB, t.Ordinary)
    (hargsB : MathArgs cons ((p.reflectDefs q).standardModel.withTypeArgs (Ty.typeArgSorts tsB))
      (dB.params.map (·.subst tsB [])) osB)
    (hrefsB : ∀ x ∈ dB.argumentRefinements,
      x.interpret ((p.reflectDefs q).standardModel.withTypeArgs (Ty.typeArgSorts tsB))
        (ObservationEnvModel.ofArgs osB) = true)
    (IH : ∀ g ts' os', RankLt ((p.reflectDefs q).fuelRank g (Ty.typeArgSorts ts') os')
        ((p.reflectDefs q).fuelRank fB (Ty.typeArgSorts tsB) osB) →
      ((p.reflectDefs q).ArgsPre cons (p.reflectDefs q).standardModel g ts' os' →
        ∃ N o, (p.reflectDefs q).evalFuel N g (Ty.typeArgSorts ts') os' = some o) ∧
        (p.reflectDefs q).ResultHoldsAt cons (p.reflectDefs q).standardModel g ts' os')
    (hι : ι = (p.reflectDefs q).standardModel.withTypeArgs (Ty.typeArgSorts tsB))
    (hη0 : η = ObservationEnvModel.ofArgs osB) (hts : ts = tsB) (hCd : C = dd.tparams)
    (hpar : ∀ τs os, ι.apply (.param 0) τs os = none) (hap : ι.apply = (p.reflectDefs q).standardModel.apply)
    (hwdq : ∀ g, (ReflectEnv.ofProgramWithWidening p).widening g = true →
      ∀ fd, q.D.funs g = some fd → reflectWidenDeclOk fd = true)
    (hcp : cons = p.cons) (hwf : p.WellFormed)
    (haoq : ∀ g, (ReflectEnv.ofProgramWithWidening p).accessor g = true →
      ∃ r dn n fa, p.reflectAccessorOf g = some (r, dn, n, fa))
    (hdeclq : ∀ g r dn n fa, p.reflectAccessorOf g = some (r, dn, n, fa) →
      ∀ c cd k cs, q.D.funs g = some (accessorDecl c cd k cs) → q.D.cons c = some cd → cd.args[k]? = some fa →
        fa.WF 0 cd.ntys 0 ∧ fa.RowsIn (· < 0) ∧ (accessorRet c cd k cs).Support (· ∈ q.formation.atoms)) :
    ∀ g ∈ dd.body.reflectUses.funs,
      ((ReflectEnv.ofProgramWithWidening p).reflect g || (ReflectEnv.ofProgramWithWidening p).accessor g ||
        (ReflectEnv.ofProgramWithWidening p).tester g || (ReflectEnv.ofProgramWithWidening p).widening g) = true →
      MathFunClass (fun ob => ob.eraseRanges ∈ dB.obligations) cons ι ts η
        (fun g s a => (p.reflectDefs q).CallArgsPre cons ι η g s a ∧ (p.reflectDefs q).CallCovered dB ι η g s a)
        (p.reflectBodyEnv q.formation (.ofInput q) fB) rows C (ReflectEnv.ofProgramWithWidening p)
        (MathFrame (CheckDeclarations.definitionInput (p.reflectFunInput q fB) dd) (p.reflectTermEnv dd)) g := by
  intro g hg hk
  cases hr : p.isReflectFun g with
  | true =>
    obtain ⟨df, hfd⟩ := Program.defs_of_isReflectFun hr
    exact MathFunClass.ofReflect_checkProgram hid hc hq hn hds hext htab hcons0 hcons hlook hwiden hprim hops hkinds
      hdB hdd hdec hev hlB hwB hoB hargsB hrefsB IH hι hη0 hts hCd hpar hap hfd hr hg
  | false =>
    cases ht : p.isReflectTester g with
    | true =>
      obtain ⟨c, htc⟩ := Program.reflectBodyEnv_testerOf_of_isReflectTester (formation := q.formation)
        (U := .ofInput q) (fB := fB) ht
      exact MathFunClass.ofTester_checkProgram hcons hlook hwiden hprim hops hkinds htc
    | false =>
      have hr' : (ReflectEnv.ofProgramWithWidening p).reflect g = false := hr
      have ht' : (ReflectEnv.ofProgramWithWidening p).tester g = false := ht
      cases ha : (ReflectEnv.ofProgramWithWidening p).accessor g with
      | true =>
        obtain ⟨r, dn, n, fa, hao⟩ := haoq g ha
        exact MathFunClass.ofAccessor_checkProgram hid hq hcons0 hcp hwf hcons hlook hwiden hprim hops hkinds hao
          (hdeclq g r dn n fa hao)
      | false =>
        have hw : (ReflectEnv.ofProgramWithWidening p).widening g = true := by simpa [hr', ht', ha] using hk
        exact MathFunClass.ofWidening_checkProgram_all hw (hwdq g hw)
end

mutual
  /-- 使う関数の集まりが `S` に含まれる全ての式の不変条件。 -/
  theorem Expr.mathInv_of_steps {S : List FunName} (H : MathStepHyps Obs cons ι ts η Q B rows C Rf Ok S) (e : Expr) :
      e.reflectUses.funs ⊆ S → Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e := by
    cases e <;> intro hS
    case «local» i => exact Expr.MathInv.local i
    case paren x =>
      exact Expr.MathInv.paren (Expr.mathInv_of_steps H x (fun y hy => hS (by simpa [Expr.reflectUses] using hy)))
    case block b =>
      exact Expr.MathInv.block (Block.mathInv_of_steps H b (fun y hy => hS (by simpa [Expr.reflectUses] using hy)))
    case constE t body =>
      exact Expr.MathInv.constE H.const
        (Expr.mathInv_of_steps H body (fun y hy => hS (by simp [Expr.reflectUses, ReflectUses.funs_append, hy])))
    case nullCon c us => exact Expr.MathInv.nullCon H.consFacts
    case conCall c us args =>
      exact Expr.MathInv.conCall H.consFacts fun e he =>
        have := Exprs.sizeOf_lt_of_mem_reflectList args e he
        Expr.mathInv_of_steps H e (fun y hy => hS (by
          simp [Expr.reflectUses, ReflectUses.funs_append, Exprs.reflectUses_mem args e he hy]))
    case record c us positions args =>
      exact Expr.MathInv.record H.consFacts fun e he =>
        have := Exprs.sizeOf_lt_of_mem_reflectList args e he
        Expr.mathInv_of_steps H e (fun y hy => hS (by
          simp [Expr.reflectUses, ReflectUses.funs_append, Exprs.reflectUses_mem args e he hy]))
    case recordUpdate c us n positions base args =>
      exact Expr.MathInv.recordUpdateCon H.consFacts H.recordUpdate
        (Expr.mathInv_of_steps H base (fun y hy => hS (by simp [Expr.reflectUses, ReflectUses.funs_append, hy])))
        fun e he =>
          have := Exprs.sizeOf_lt_of_mem_reflectList args e he
          Expr.mathInv_of_steps H e (fun y hy => hS (by
            simp [Expr.reflectUses, ReflectUses.funs_append, Exprs.reflectUses_mem args e he hy]))
    case list a es =>
      exact Expr.MathInv.list fun e he =>
        have := Exprs.sizeOf_lt_of_mem_reflectList es e he
        Expr.mathInv_of_steps H e (fun y hy => hS (by
          simp [Expr.reflectUses, ReflectUses.funs_append, Exprs.reflectUses_mem es e he hy]))
    case call f labels positions args =>
      exact H.call f labels positions args hS fun e he =>
        have := Exprs.sizeOf_lt_of_mem_reflectList args e he
        Expr.mathInv_of_steps H e (fun y hy => hS (by
          simp [Expr.reflectUses, ReflectUses.funs_append, Exprs.reflectUses_mem args e he hy]))
    case pipe l rhs =>
      refine H.pipe l rhs hS
        (Expr.mathInv_of_steps H l (fun y hy => hS (by simp [Expr.reflectUses, ReflectUses.funs_append, hy]))) ?_ ?_
      · intro f labels positions args hr e he
        have := Exprs.sizeOf_lt_of_mem_reflectList args e he
        have hlt : sizeOf args < sizeOf rhs := by
          subst hr
          simp only [Expr.call.sizeOf_spec]
          omega
        exact Expr.mathInv_of_steps H e (fun y hy => hS (by
          simp [Expr.reflectUses, ReflectUses.funs_append, hr, Exprs.reflectUses_mem args e he hy]))
      · intro c us args hr e he
        have := Exprs.sizeOf_lt_of_mem_reflectList args e he
        have hlt : sizeOf args < sizeOf rhs := by
          subst hr
          simp only [Expr.conCall.sizeOf_spec]
          omega
        exact Expr.mathInv_of_steps H e (fun y hy => hS (by
          simp [Expr.reflectUses, ReflectUses.funs_append, hr, Exprs.reflectUses_mem args e he hy]))
    case binary op t l r =>
      exact Expr.MathInv.binary H.ops
        (Expr.mathInv_of_steps H l (fun y hy => hS (by simp [Expr.reflectUses, ReflectUses.funs_append, hy])))
        (Expr.mathInv_of_steps H r (fun y hy => hS (by simp [Expr.reflectUses, ReflectUses.funs_append, hy])))
    case neg t x =>
      exact Expr.MathInv.neg H.ops
        (Expr.mathInv_of_steps H x (fun y hy => hS (by simp [Expr.reflectUses, ReflectUses.funs_append, hy])))
    case «not» x =>
      exact Expr.MathInv.not (Expr.mathInv_of_steps H x (fun y hy => hS (by simpa [Expr.reflectUses] using hy)))
    case «and» l r =>
      exact Expr.MathInv.and
        (Expr.mathInv_of_steps H l (fun y hy => hS (by simp [Expr.reflectUses, ReflectUses.funs_append, hy])))
        (Expr.mathInv_of_steps H r (fun y hy => hS (by simp [Expr.reflectUses, ReflectUses.funs_append, hy])))
    case «or» l r =>
      exact Expr.MathInv.or
        (Expr.mathInv_of_steps H l (fun y hy => hS (by simp [Expr.reflectUses, ReflectUses.funs_append, hy])))
        (Expr.mathInv_of_steps H r (fun y hy => hS (by simp [Expr.reflectUses, ReflectUses.funs_append, hy])))
    case ite c yes no =>
      exact Expr.MathInv.ite
        (Expr.mathInv_of_steps H c (fun y hy => hS (by simp [Expr.reflectUses, ReflectUses.funs_append, hy])))
        (Block.mathInv_of_steps H yes (fun y hy => hS (by simp [Expr.reflectUses, ReflectUses.funs_append, hy])))
        (Block.mathInv_of_steps H no (fun y hy => hS (by simp [Expr.reflectUses, ReflectUses.funs_append, hy])))
    case elseIf c yes no =>
      exact Expr.MathInv.elseIf
        (Expr.mathInv_of_steps H c (fun y hy => hS (by simp [Expr.reflectUses, ReflectUses.funs_append, hy])))
        (Block.mathInv_of_steps H yes (fun y hy => hS (by simp [Expr.reflectUses, ReflectUses.funs_append, hy])))
        (Expr.mathInv_of_steps H no (fun y hy => hS (by simp [Expr.reflectUses, ReflectUses.funs_append, hy])))
    case ifOnly c yes =>
      exact Expr.MathInv.ifOnly
        (Expr.mathInv_of_steps H c (fun y hy => hS (by simp [Expr.reflectUses, ReflectUses.funs_append, hy])))
        (Block.mathInv_of_steps H yes (fun y hy => hS (by simp [Expr.reflectUses, ReflectUses.funs_append, hy])))
    case matchE b s arms =>
      exact Expr.MathInv.matchE H.consFacts H.patterns H.read H.ctxValue H.push
        (Expr.mathInv_of_steps H s (fun y hy => hS (by simp [Expr.reflectUses, ReflectUses.funs_append, hy])))
        (Arms.mathInv_of_steps H arms (fun y hy => hS (by simp [Expr.reflectUses, ReflectUses.funs_append, hy])))
    case returnE t x =>
      exact Expr.MathInv.returnE
        (Expr.mathInv_of_steps H x (fun y hy => hS (by simp [Expr.reflectUses, ReflectUses.funs_append, hy])))
    all_goals first
      | exact Expr.MathInv.leaf rfl
      | exact Expr.MathInv.ofNotOk (fun _ => by simp [Expr.reflectOk])
  termination_by sizeOf e
  decreasing_by
    all_goals simp_wf
    all_goals omega

  /-- 使う関数の集まりが `S` に含まれる全てのブロックの不変条件。 -/
  theorem Block.mathInv_of_steps {S : List FunName} (H : MathStepHyps Obs cons ι ts η Q B rows C Rf Ok S) (b : Block) :
      b.reflectUses.funs ⊆ S → Block.MathInv Obs cons ι ts η Q B rows C Rf Ok b := by
    cases b <;> intro hS
    case builderBind k rest => exact Block.MathInv.ofNotOk (fun _ => by simp [Block.reflectOk])
    case empty => exact Block.MathInv.empty
    case last e =>
      exact Block.MathInv.last (Expr.mathInv_of_steps H e (fun y hy => hS (by simpa [Block.reflectUses] using hy)))
    case lastDiscard e =>
      exact Block.MathInv.lastDiscard
        (Expr.mathInv_of_steps H e (fun y hy => hS (by simpa [Block.reflectUses] using hy)))
    case lastBind bk t e =>
      exact Block.MathInv.lastBind
        (Expr.mathInv_of_steps H e (fun y hy => hS (by simp [Block.reflectUses, ReflectUses.funs_append, hy])))
    case bind bk t e rest =>
      exact Block.MathInv.bind H.push
        (Expr.mathInv_of_steps H e (fun y hy => hS (by simp [Block.reflectUses, ReflectUses.funs_append, hy])))
        (Block.mathInv_of_steps H rest (fun y hy => hS (by simp [Block.reflectUses, ReflectUses.funs_append, hy])))
    case discard e rest =>
      exact Block.MathInv.discard
        (Block.mathInv_of_steps H rest (fun y hy => hS (by simp [Block.reflectUses, ReflectUses.funs_append, hy])))
    case seq e rest =>
      exact Block.MathInv.seq
        (Expr.mathInv_of_steps H e (fun y hy => hS (by simp [Block.reflectUses, ReflectUses.funs_append, hy])))
        (Block.mathInv_of_steps H rest (fun y hy => hS (by simp [Block.reflectUses, ReflectUses.funs_append, hy])))
    case lastPat x pat t e =>
      exact Block.MathInv.lastPat H.consFacts H.patterns H.read H.ctxValue
        (Expr.mathInv_of_steps H e (fun y hy => hS (by simp [Block.reflectUses, ReflectUses.funs_append, hy])))
    case bindPat x pat t e rest =>
      exact Block.MathInv.bindPat H.consFacts H.patterns H.read H.ctxValue H.push
        (Expr.mathInv_of_steps H e (fun y hy => hS (by simp [Block.reflectUses, ReflectUses.funs_append, hy])))
        (Block.mathInv_of_steps H rest (fun y hy => hS (by simp [Block.reflectUses, ReflectUses.funs_append, hy])))
  termination_by sizeOf b
  decreasing_by
    all_goals simp_wf
    all_goals omega

  /-- 使う関数の集まりが `S` に含まれる全ての腕の列の不変条件。 -/
  theorem Arms.mathInv_of_steps {S : List FunName} (H : MathStepHyps Obs cons ι ts η Q B rows C Rf Ok S) (arms : Arms) :
      arms.reflectUses.funs ⊆ S → Arms.MathInv Obs cons ι ts η Q B rows C Rf Ok arms := by
    cases arms <;> intro hS
    case nil => exact Arms.MathInv.nil
    case cons alts guard body rest =>
      cases guard
      case none =>
        exact Arms.MathInv.consPlain H.consFacts H.patterns H.push
          (Block.mathInv_of_steps H body (fun y hy => hS (by simp [Arms.reflectUses, ReflectUses.funs_append, hy])))
          (Arms.mathInv_of_steps H rest (fun y hy => hS (by simp [Arms.reflectUses, ReflectUses.funs_append, hy])))
      case some g =>
        exact Arms.MathInv.consGuarded H.consFacts H.patterns H.push
          (Expr.mathInv_of_steps H g (fun y hy => hS (by simp [Arms.reflectUses, ReflectUses.funs_append, hy])))
          (Block.mathInv_of_steps H body (fun y hy => hS (by simp [Arms.reflectUses, ReflectUses.funs_append, hy])))
          (Arms.mathInv_of_steps H rest (fun y hy => hS (by simp [Arms.reflectUses, ReflectUses.funs_append, hy])))
  termination_by sizeOf arms
  decreasing_by
    all_goals simp_wf
    all_goals omega
end

/-! ## 入口の文脈で段からブロックの言明を出す

本体の入口の文脈（仮引数の型を順に足した文脈、事実の列と経路は空、末尾の位置、局所の環境は `Program.reflectTermEnv`）で、
帰納法の前提（`MathStepHyps`）と、`Ok` が入口の入力と環境で成り立つことから、本体のブロックの言明を出す。局所の環境の
呼出しの条件は `Program.reflectTermEnv_localsCallsAll` が与える。 -/

/-- 入口の文脈の本体のブロックの言明（段から）。 -/
theorem Block.mathMeaning_entry_of_steps {S : List FunName} (H : MathStepHyps Obs cons ι ts η Q B rows C Rf Ok S)
    {b : Block} (hS : b.reflectUses.funs ⊆ S) {q : Check.Input} {Δ : BuilderCtx} {Γ : Ctx} {R : Option Ty}
    {E : ReflectTermEnv} {ηΓ : ObservationEnvModel} (hs : Check.BlockSupport q b) (ho : b.reflectOk Rf true = true)
    (hok : Ok q E) (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) (hret : ∀ r, R = some r → r.Support (· ∈ q.formation.atoms))
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hL : E.MathLocals ι η ηΓ Γ)
    (hcalls : E.LocalsCallsAll ι η Q []) :
    Block.MathMeaningAtIn Obs cons ι ts η Q B b q rows Δ C Γ [] R .tail E [] ηΓ :=
  Block.mathInv_of_steps H b hS q Δ Γ [] R .tail E [] ηΓ hs (by simpa using ho)
    ⟨hok, hr, hD, hctx, hret, hη, by simp, hL, hcalls, by simp⟩

end


/-- `Program.reflectDefsWith_bodyMeaning_of_entry` の、入口の前提が再検査の入力について述語 `P` を添え、ブロックの言明が
`P` を満たす入力でだけ求められる形。`P` を真にすれば元の形になる。 -/
theorem Program.reflectDefsWith_bodyMeaning_of_entryAt {formation : CheckFormation.Input}
    {guideOf : FunName → Option Check.Guide} {p : Program} {U : ReflectUniverse} {R : ReflectEnv}
    {choice : FunName → Option DefaultMeasureChoice} {cons : ConName → Option ConDecl}
    {P : FunName → Check.Input → Prop} (hread : ConsFieldsReadable cons)
    (hentry : ∀ f r dd g, (p.reflectDefsWith formation guideOf U R choice).lookup f = some r → p.defs f = some dd →
      guideOf f = some g → ∃ (q : Check.Input) (path : List Nat), P f q ∧ Def.ReflectRechecked q path dd g ∧
        dd.params.length ≤ dd.names.length ∧
        dd.ret.Support (· ∈ (CheckDeclarations.definitionInput q dd).formation.atoms) ∧
        g.Support (CheckDeclarations.definitionInput q dd).formation.atoms ∧
        dd.body.reflectCoveredWith (CheckDeclarations.definitionInput q dd) g = true)
    (hblock : ∀ f ts os r dd g q path, (p.reflectDefsWith formation guideOf U R choice).lookup f = some r →
      p.defs f = some dd → guideOf f = some g → P f q → Def.ReflectRechecked q path dd g →
      ts.length = r.tparams → (∀ t ∈ ts, t.WF 0 0 0) → (∀ t ∈ ts, t.Ordinary) →
      MathArgs cons ((p.reflectDefsWith formation guideOf U R choice).standardModel.withTypeArgs (Ty.typeArgSorts ts))
        (r.params.map (·.subst ts [])) os →
      (∀ x ∈ r.argumentRefinements,
        x.interpret ((p.reflectDefsWith formation guideOf U R choice).standardModel.withTypeArgs (Ty.typeArgSorts ts))
          (ObservationEnvModel.ofArgs os) = true) →
      (∀ g' ts' os', RankLt ((p.reflectDefsWith formation guideOf U R choice).fuelRank g' (Ty.typeArgSorts ts') os')
          ((p.reflectDefsWith formation guideOf U R choice).fuelRank f (Ty.typeArgSorts ts) os) →
        ((p.reflectDefsWith formation guideOf U R choice).ArgsPre cons
            (p.reflectDefsWith formation guideOf U R choice).standardModel g' ts' os' →
          ∃ N o, (p.reflectDefsWith formation guideOf U R choice).evalFuel N g' (Ty.typeArgSorts ts') os' = some o) ∧
        (p.reflectDefsWith formation guideOf U R choice).ResultHoldsAt cons
          (p.reflectDefsWith formation guideOf U R choice).standardModel g' ts' os') →
      ObservationEnvModel.MathCtxSubst cons
        ((p.reflectDefsWith formation guideOf U R choice).standardModel.withTypeArgs (Ty.typeArgSorts ts)) ts
        (ObservationEnvModel.ofArgs os) (dd.params.foldl Ctx.extend []) →
      (p.reflectTermEnv dd).MathLocals
        ((p.reflectDefsWith formation guideOf U R choice).standardModel.withTypeArgs (Ty.typeArgSorts ts))
        (ObservationEnvModel.ofArgs os) (ObservationEnvModel.ofArgs os) (dd.params.foldl Ctx.extend []) →
      Block.MathMeaningAtIn (fun ob => ob.eraseRanges ∈ r.obligations) cons
        ((p.reflectDefsWith formation guideOf U R choice).standardModel.withTypeArgs (Ty.typeArgSorts ts)) ts
        (ObservationEnvModel.ofArgs os)
        (fun g' s a =>
          (p.reflectDefsWith formation guideOf U R choice).CallArgsPre cons
            ((p.reflectDefsWith formation guideOf U R choice).standardModel.withTypeArgs (Ty.typeArgSorts ts))
            (ObservationEnvModel.ofArgs os) g' s a ∧
          (p.reflectDefsWith formation guideOf U R choice).CallCovered r
            ((p.reflectDefsWith formation guideOf U R choice).standardModel.withTypeArgs (Ty.typeArgSorts ts))
            (ObservationEnvModel.ofArgs os) g' s a)
        (p.reflectBodyEnv formation U f) dd.body (CheckDeclarations.definitionInput q dd)
        (CheckAdmissible.telQ dd.neffs dd.toFunDecl.tel) [] dd.tparams (dd.params.foldl Ctx.extend []) [] (some dd.ret) .tail
        (p.reflectTermEnv dd) [] (ObservationEnvModel.ofArgs os)) :
    (p.reflectDefsWith formation guideOf U R choice).BodyMeaning cons := by
  apply Program.reflectDefsWith_bodyMeaning_of_cases
  intro f ts os r hl hlen hw ho hargs hrefs IH dd g o hd hg hoc
  obtain ⟨q, path, hP, hre, hnl, hsr, hsg, hcov⟩ := hentry f r dd g hl hd hg
  obtain ⟨-, hrow⟩ := Program.reflectDefsWith_lookup_component hl
  obtain ⟨dd', g', o', out, hd', hg', hoc', hobs, -, hob⟩ := Program.reflectDefRow?_body hrow
  rw [hd] at hd'
  cases hd'
  rw [hg] at hg'
  cases hg'
  rw [hoc] at hoc'
  cases hoc'
  obtain ⟨d0, -, -, hd0, -, -, -, hpr, hrr, -⟩ := Program.reflectDefRow?_types hrow
  rw [hd] at hd0
  cases hd0
  obtain ⟨hdict, hobsd⟩ := Program.reflectDefRow?_signature hrow hd
  have hη := ObservationEnvModel.MathCtxSubst.ofArgs_eraseRanges hread hw (ps := dd.params)
    (by rw [← hpr]; exact hargs)
  have hL := Program.reflectTermEnv_mathLocals p dd hobsd
    ((p.reflectDefsWith formation guideOf U R choice).standardModel.withTypeArgs (Ty.typeArgSorts ts))
    (ObservationEnvModel.ofArgs os)
  have hB := hblock f ts os r dd g q path hl hd hg hP hre hlen hw ho hargs hrefs IH hη hL
  have hm := hB (path ++ [1]) g dd.ret dd.eff o hsr hsg (Def.ReflectRechecked.checkBlockAt_foldl hdict hnl hre) hoc
    (fun ob hob' => by
      rw [hob, ReflectSlotOut.observed?_obligations hobs]
      exact List.mem_map.mpr ⟨ob, hob', rfl⟩)
    hcov
  rw [hrr]
  exact (hm.mono_calls (fun _ _ _ h => h.1)).mono (fun v h => (MathMeaning.subst_eraseRanges_iff hread _ _ _).mpr h)

/-- 本体の意味の閉じた経路（段から）: ブロックの言明を、表の各行で、関数の写しの入力（`Program.reflectFunInput`）での
入口の入力と環境で成り立つ `Ok` と使う関数の集まり `S` について帰納法の前提（`MathStepHyps`）が成り立ち、本体の
使う関数が `S` に含まれ、入口の入力が数学の読みで、構成子の運びと文脈・結果の型・本体の有限支持を持つことに置き換える。
入口の前提は `Program.reflectEntry_of_checkProgram_at` から、写しの断片の判定は表の行から（`Program.reflectDefsWith_body_reflectOk`）、文脈の代入と局所の環境の意味は入口の前提から、
局所の環境の呼出しの条件は `Program.reflectTermEnv_localsCallsAll` から出す。 -/
theorem Program.reflectDefs_bodyMeaning_of_steps {q : Check.Input} {p : Program}
    {cons : ConName → Option ConDecl} (hread : ConsFieldsReadable cons)
    (hid : CheckPreparation.prepare q p = ⟨q, p⟩) (hc : CheckTables.checkProgram q p = .ok ())
    (hq : q.Sound) (hn : CheckTables.NamesComplete q p)
    (hds : ∀ n d, p.defs n = some d → CheckDeclarations.DefSupport q d) (hcov : p.reflectCoverageOk q = true)
    (hclosed : ∀ f r dd, (p.reflectDefs q).lookup f = some r → p.defs f = some dd →
      dd.rangeParams = [] ∧ RangeClauseSource.block dd.body = false)
    (hsteps : ∀ f ts os r dd g path, (p.reflectDefs q).lookup f = some r →
      p.defs f = some dd → p.reflectGuideFor? q f = some g → Def.ReflectRechecked (p.reflectFunInput q f) path dd g →
      ts.length = r.tparams → (∀ t ∈ ts, t.WF 0 0 0) → (∀ t ∈ ts, t.Ordinary) →
      MathArgs cons ((p.reflectDefs q).standardModel.withTypeArgs (Ty.typeArgSorts ts))
        (r.params.map (·.subst ts [])) os →
      (∀ x ∈ r.argumentRefinements,
        x.interpret ((p.reflectDefs q).standardModel.withTypeArgs (Ty.typeArgSorts ts))
          (ObservationEnvModel.ofArgs os) = true) →
      (∀ g' ts' os', RankLt ((p.reflectDefs q).fuelRank g' (Ty.typeArgSorts ts') os')
          ((p.reflectDefs q).fuelRank f (Ty.typeArgSorts ts) os) →
        ((p.reflectDefs q).ArgsPre cons (p.reflectDefs q).standardModel g' ts' os' →
          ∃ N o, (p.reflectDefs q).evalFuel N g' (Ty.typeArgSorts ts') os' = some o) ∧
        (p.reflectDefs q).ResultHoldsAt cons (p.reflectDefs q).standardModel g' ts' os') →
      ∃ (Ok : Check.Input → ReflectTermEnv → Prop) (S : List FunName),
        MathStepHyps (fun ob => ob.eraseRanges ∈ r.obligations) cons
          ((p.reflectDefs q).standardModel.withTypeArgs (Ty.typeArgSorts ts)) ts (ObservationEnvModel.ofArgs os)
          (fun g' s a =>
            (p.reflectDefs q).CallArgsPre cons
              ((p.reflectDefs q).standardModel.withTypeArgs (Ty.typeArgSorts ts))
              (ObservationEnvModel.ofArgs os) g' s a ∧
            (p.reflectDefs q).CallCovered r
              ((p.reflectDefs q).standardModel.withTypeArgs (Ty.typeArgSorts ts))
              (ObservationEnvModel.ofArgs os) g' s a)
          (p.reflectBodyEnv q.formation (.ofInput q) f) (CheckAdmissible.telQ dd.neffs dd.toFunDecl.tel) dd.tparams
          (.ofProgramWithWidening p) Ok S ∧
        dd.body.reflectUses.funs ⊆ S ∧ Ok (CheckDeclarations.definitionInput (p.reflectFunInput q f) dd) (p.reflectTermEnv dd) ∧
        (CheckDeclarations.definitionInput (p.reflectFunInput q f) dd).reading = .math ∧
        DataTransport cons ((p.reflectDefs q).standardModel.withTypeArgs (Ty.typeArgSorts ts))
          (CheckDeclarations.definitionInput (p.reflectFunInput q f) dd).D.core ∧
        CheckFormation.CtxSupport (CheckDeclarations.definitionInput (p.reflectFunInput q f) dd).formation.atoms
          (dd.params.foldl Ctx.extend []) ∧
        dd.ret.Support (· ∈ (CheckDeclarations.definitionInput (p.reflectFunInput q f) dd).formation.atoms) ∧
        Check.BlockSupport (CheckDeclarations.definitionInput (p.reflectFunInput q f) dd) dd.body) :
    (p.reflectDefs q).BodyMeaning cons :=
  Program.reflectDefsWith_bodyMeaning_of_entryAt (P := fun f q' => q' = p.reflectFunInput q f) hread
    (fun f r dd g hl hd hg => by
      obtain ⟨path, h⟩ := Program.reflectEntry_of_checkProgram_at hid hc hq hn hds hcov hl hd hg
        (hclosed _ _ _ hl hd).1 (hclosed _ _ _ hl hd).2
      exact ⟨_, path, rfl, h⟩)
    (fun f ts os r dd g q' path hl hd hg hP hre hlen hw ho hargs hrefs IH hη hL => by
      subst hP
      obtain ⟨Ok, S, H, hS, hok, hr, hD, hctx, hret, hs⟩ :=
        hsteps f ts os r dd g path hl hd hg hre hlen hw ho hargs hrefs IH
      exact Block.mathMeaning_entry_of_steps H hS hs (Program.reflectDefsWith_body_reflectOk hl hd) hok hr hD hctx
        (fun _ h => by cases h; exact hret) hη hL (Program.reflectTermEnv_localsCallsAll _ _ _ _ _ _))

/-- 本体の入口の入力の事実の出どころ（プログラムの検査）: 表の行を持つ関数の、関数の写しの入力の定義の入力は、数学の読みで、
構成子の運びを持ち、仮引数の型を順に足した文脈と本体が有限支持を持つ。 -/
theorem Program.reflectEntryInput_of_checkProgram {q : Check.Input} {p : Program} {cons : ConName → Option ConDecl}
    (hid : CheckPreparation.prepare q p = ⟨q, p⟩) (hc : CheckTables.checkProgram q p = .ok ())
    (hq : q.Sound) (hn : CheckTables.NamesComplete q p)
    (hds : ∀ n d, p.defs n = some d → CheckDeclarations.DefSupport q d) (hcons0 : cons = q.D.core.cons)
    {formation : CheckFormation.Input} {guideOf : FunName → Option Check.Guide} {U : ReflectUniverse}
    {R : ReflectEnv} {choice : FunName → Option DefaultMeasureChoice} {f : FunName} {r : LogicDef} {dd : Def}
    (hl : (p.reflectDefsWith formation guideOf U R choice).lookup f = some r) (hd : p.defs f = some dd)
    (ι : SymbolModel) :
    (CheckDeclarations.definitionInput (p.reflectFunInput q f) dd).reading = .math ∧
      DataTransport cons ι (CheckDeclarations.definitionInput (p.reflectFunInput q f) dd).D.core ∧
      CheckFormation.CtxSupport (CheckDeclarations.definitionInput (p.reflectFunInput q f) dd).formation.atoms
        (dd.params.foldl Ctx.extend []) ∧
      Check.BlockSupport (CheckDeclarations.definitionInput (p.reflectFunInput q f) dd) dd.body := by
  have hfi : p.reflectFunInput q f =
      { q with D := q.D.withView (p.functionViews f), proofSteps := q.functionSteps f } := by
    simp only [Program.reflectFunInput, hid]
  obtain ⟨dd', hdd', hdict, hv⟩ := Program.reflectDefsWith_callee_def hl
  rw [hd] at hdd'
  cases hdd'
  have hfacts := Program.callArmFacts_of_checkProgram hid hc hq hn hds hd hdict hv
  have hctx := (telBodyEnd_support _ [] [] (fun _ _ h => by simp at h) hfacts.1).1
  rw [telBodyEnd_signatureTel_nil _ _ _ _ _ hfacts.2.1] at hctx
  obtain ⟨hrs, -⟩ := Program.reflectDefsWith_reflect hl hd
  have hcf := Program.consFacts_of_checkProgram hid hc hq hn
  have hbs := (hds f dd hd).body
  rw [hfi, hcons0]
  refine ⟨?_, hcf.2.2 ι, hctx, ?_⟩
  · simp [CheckDeclarations.definitionInput, Check.defReading, hrs]
  · exact CheckDeclarations.definitionInput_blockSupport.mpr hbs

/-- 本体の意味の閉じた経路（入口の `MathFrame` から）: `Program.reflectDefs_bodyMeaning_of_steps` の `Ok` を入口の
`MathFrame` に取り、入口の入力の事実（`Program.reflectEntryInput_of_checkProgram`）と結果の型の有限支持
（`Program.reflectEntry_of_checkProgram_at`）をプログラムの検査から出す。残る前提は、表の各行の帰納法の前提と、本体の使う
関数が `S` に含まれることだけである。 -/
theorem Program.reflectDefs_bodyMeaning_of_frame {q : Check.Input} {p : Program}
    {cons : ConName → Option ConDecl} (hread : ConsFieldsReadable cons) (hcons0 : cons = q.D.core.cons)
    (hid : CheckPreparation.prepare q p = ⟨q, p⟩) (hc : CheckTables.checkProgram q p = .ok ())
    (hq : q.Sound) (hn : CheckTables.NamesComplete q p)
    (hds : ∀ n d, p.defs n = some d → CheckDeclarations.DefSupport q d) (hcov : p.reflectCoverageOk q = true)
    (hclosed : ∀ f r dd, (p.reflectDefs q).lookup f = some r → p.defs f = some dd →
      dd.rangeParams = [] ∧ RangeClauseSource.block dd.body = false)
    (hsteps : ∀ f ts os r dd g path, (p.reflectDefs q).lookup f = some r →
      p.defs f = some dd → p.reflectGuideFor? q f = some g → Def.ReflectRechecked (p.reflectFunInput q f) path dd g →
      ts.length = r.tparams → (∀ t ∈ ts, t.WF 0 0 0) → (∀ t ∈ ts, t.Ordinary) →
      MathArgs cons ((p.reflectDefs q).standardModel.withTypeArgs (Ty.typeArgSorts ts))
        (r.params.map (·.subst ts [])) os →
      (∀ x ∈ r.argumentRefinements,
        x.interpret ((p.reflectDefs q).standardModel.withTypeArgs (Ty.typeArgSorts ts))
          (ObservationEnvModel.ofArgs os) = true) →
      (∀ g' ts' os', RankLt ((p.reflectDefs q).fuelRank g' (Ty.typeArgSorts ts') os')
          ((p.reflectDefs q).fuelRank f (Ty.typeArgSorts ts) os) →
        ((p.reflectDefs q).ArgsPre cons (p.reflectDefs q).standardModel g' ts' os' →
          ∃ N o, (p.reflectDefs q).evalFuel N g' (Ty.typeArgSorts ts') os' = some o) ∧
        (p.reflectDefs q).ResultHoldsAt cons (p.reflectDefs q).standardModel g' ts' os') →
      ∃ (S : List FunName),
        MathStepHyps (fun ob => ob.eraseRanges ∈ r.obligations) cons
          ((p.reflectDefs q).standardModel.withTypeArgs (Ty.typeArgSorts ts)) ts (ObservationEnvModel.ofArgs os)
          (fun g' s a =>
            (p.reflectDefs q).CallArgsPre cons
              ((p.reflectDefs q).standardModel.withTypeArgs (Ty.typeArgSorts ts))
              (ObservationEnvModel.ofArgs os) g' s a ∧
            (p.reflectDefs q).CallCovered r
              ((p.reflectDefs q).standardModel.withTypeArgs (Ty.typeArgSorts ts))
              (ObservationEnvModel.ofArgs os) g' s a)
          (p.reflectBodyEnv q.formation (.ofInput q) f) (CheckAdmissible.telQ dd.neffs dd.toFunDecl.tel) dd.tparams
          (.ofProgramWithWidening p)
          (MathFrame (CheckDeclarations.definitionInput (p.reflectFunInput q f) dd) (p.reflectTermEnv dd)) S ∧
        dd.body.reflectUses.funs ⊆ S) :
    (p.reflectDefs q).BodyMeaning cons :=
  Program.reflectDefs_bodyMeaning_of_steps hread hid hc hq hn hds hcov hclosed
    (fun f ts os r dd g path hl hd hg hre hlen hw ho hargs hrefs IH => by
      obtain ⟨S, H, hS⟩ := hsteps f ts os r dd g path hl hd hg hre hlen hw ho hargs hrefs IH
      obtain ⟨hr, hD, hctx, hbs⟩ := Program.reflectEntryInput_of_checkProgram hid hc hq hn hds hcons0 hl hd
        ((p.reflectDefs q).standardModel.withTypeArgs (Ty.typeArgSorts ts))
      obtain ⟨-, -, -, hret, -⟩ := Program.reflectEntry_of_checkProgram_at hid hc hq hn hds hcov hl hd hg
        (hclosed _ _ _ hl hd).1 (hclosed _ _ _ hl hd).2
      exact ⟨_, S, H, hS, MathFrame.refl _ _, hr, hD, hctx, hret, hbs⟩)

/-- 本体の意味の閉じた経路（プログラムの検査から）: `Program.reflectDefs_bodyMeaning_of_frame` の帰納法の前提を、
`MathStepHyps.ofFrame_checkProgram` と `MathFunClass.ofProgram_checkProgram` で、プログラムの検査・表の検査・入力の対応の
前提から組む。残る前提は、表の行の事実（停止の義務の減少と評価の見張り）、記号のモデルの二つの事実、幅を広げる変換の
入力の宣言の事実、欄の参照の表が値を持つことと欄の宣言の事実である。 -/
theorem Program.reflectDefs_bodyMeaning_of_program {q : Check.Input} {p : Program}
    {cons : ConName → Option ConDecl} (hread : ConsFieldsReadable cons) (hcons0 : cons = q.D.core.cons)
    (hcp : cons = p.cons)
    (hid : CheckPreparation.prepare q p = ⟨q, p⟩) (hc : CheckTables.checkProgram q p = .ok ())
    (hq : q.Sound) (hn : CheckTables.NamesComplete q p)
    (hds : ∀ n d, p.defs n = some d → CheckDeclarations.DefSupport q d) (hcov : p.reflectCoverageOk q = true)
    (hclosed : ∀ f r dd, (p.reflectDefs q).lookup f = some r → p.defs f = some dd →
      dd.rangeParams = [] ∧ RangeClauseSource.block dd.body = false)
    (hext : CheckTables.Extends q.D p.declarations) (htab : p.reflectTableOk q = true)
    (hv : p.declarations.core.VarianceValid)
    (hctors : ∀ c cd, p.cons c = some cd → c ∈ p.dataConstructors cd.data)
    (hcons : q.D.cons = p.cons)
    (hlook : ∀ g x, p.lookupFun Def.toFunDecl (@accessorDecl) testerDecl g = some x → q.D.funs g = some x)
    (hwiden : ∀ g, g ∈ reflectWideningNames → p.reflectFunKind g = none →
      ∀ d' : FunDecl, q.D.funs g = some d' → d'.ret.reflectSlot = .fixed .integer)
    (hprim : ReflectPrimInputsAgree q) (hops : ReflectOpInputsAgree q)
    (hkinds : (∀ g d', p.defs g = some d' → p.isReflectFun g = true → d'.ret.NoTopApp) ∧
      ∀ c cd, p.cons c = some cd → ∀ a ∈ cd.args, a.NoTopApp)
    (hopr : ReflectOpRetInputsAgree q) (hpr : ReflectPrimRetInputsAgree q) (hstr : ReflectStrAddInputsAgree q)
    (hpsig : ∀ b ∈ reflectPrimNames, ∃ sg, q.B.sig b = some sg)
    (hdec : (p.reflectDefs q).ObligationsDecrease cons) (hev : (p.reflectDefs q).EvalGuardOk)
    (hpar : ∀ (ts : List Ty) τs os,
      ((p.reflectDefs q).standardModel.withTypeArgs (Ty.typeArgSorts ts)).apply (.param 0) τs os = none)
    (hap : ∀ ts : List Ty,
      ((p.reflectDefs q).standardModel.withTypeArgs (Ty.typeArgSorts ts)).apply = (p.reflectDefs q).standardModel.apply)
    (hwdq : ∀ g, (ReflectEnv.ofProgramWithWidening p).widening g = true →
      ∀ fd, q.D.funs g = some fd → reflectWidenDeclOk fd = true)
    (hdeclw : ∀ g, (ReflectEnv.ofProgramWithWidening p).widening g = true → ∃ fd, q.D.funs g = some fd)
    (hwf : p.WellFormed)
    (haoq : ∀ g, (ReflectEnv.ofProgramWithWidening p).accessor g = true →
      ∃ r dn n fa, p.reflectAccessorOf g = some (r, dn, n, fa))
    (hdeclq : ∀ g r dn n fa, p.reflectAccessorOf g = some (r, dn, n, fa) →
      ∀ c cd k cs, q.D.funs g = some (accessorDecl c cd k cs) → q.D.cons c = some cd → cd.args[k]? = some fa →
        fa.WF 0 cd.ntys 0 ∧ fa.RowsIn (· < 0) ∧ (accessorRet c cd k cs).Support (· ∈ q.formation.atoms)) :
    (p.reflectDefs q).BodyMeaning cons :=
  Program.reflectDefs_bodyMeaning_of_frame hread hcons0 hid hc hq hn hds hcov hclosed
    (fun _ ts _ _ _ _ _ hl hd _ _ hlen hw ho hargs hrefs IH =>
      ⟨_, MathStepHyps.ofFrame_checkProgram hid hq hcons0 hcp hread hv hctors hcons hlook hwiden hprim hops hkinds hopr
        hpr hstr hpsig hl hd
        (MathFunClass.ofProgram_checkProgram hid hc hq hn hds hext htab hcons0 hcons hlook hwiden hprim hops hkinds hl hd
          hdec hev hlen hw ho hargs hrefs IH rfl rfl rfl rfl (hpar ts) (hap ts)
          hwdq hdeclw hcp hwf haoq hdeclq),
        fun _ h => h⟩)

/-- 写しの環境が欄の参照と読む名前は、欄の参照の写しの事実を持つ: 構文の整形式（`Program.WellFormed`）の欄の参照の条件は、
欄のパターンが欄を一つ束縛することを求めるので、欄の番号は構成子の欄の数より小さい。 -/
theorem Program.reflectAccessorOf_of_accessor {p : Program} (hwf : p.WellFormed) {g : FunName}
    (hg : (ReflectEnv.ofProgramWithWidening p).accessor g = true) :
    ∃ r dn n fa, p.reflectAccessorOf g = some (r, dn, n, fa) := by
  have hg' : p.isReflectAccessor g = true := hg
  unfold Program.isReflectAccessor Program.reflectFunKind Program.lookupFun at hg'
  cases hd : p.defs g with
  | some _ => simp [hd] at hg'
  | none =>
    cases ha : p.accessors g with
    | none => cases ht : p.testers g <;> simp [hd, ha, ht] at hg'
    | some ck =>
      obtain ⟨c, k⟩ := ck
      cases hc : p.cons c with
      | none => simp [hd, ha, hc] at hg'
      | some cd =>
        have hok := hwf.accessors g c k ha hd cd hc
        have hk : k < cd.args.length := by
          refine Classical.byContradiction fun hk => ?_
          obtain ⟨field, hpt, -⟩ := hok.2.2.2.2
          have hl := MatchFacts.PatTy.binders_length hpt
          have hb : (accessorPattern c cd.args.length k).binders = 0 := by
            simp only [accessorPattern, Pat.binders]
            apply bindersList_wilds
            intro q hq
            obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
            have hik : i ≠ k := by have := List.mem_range.mp hi; omega
            simp [hik]
          rw [hb] at hl
          simp at hl
        exact ⟨accessorRef c cd k, cd.data, cd.ntys, cd.args[k], by
          simp [Program.reflectAccessorOf, hd, ha, hc, List.getElem?_eq_getElem hk]⟩

/-- 欄の参照の宣言の事実の出どころ: 構文の整形式から欄の型は閉じていて行の変数を持たず、入力の健全から宣言の結果の型は
入力の原子で支持される。 -/
theorem Program.accessorDeclFacts_of_wellFormed {q : Check.Input} {p : Program} (hq : q.Sound)
    (hext : CheckTables.Extends q.D p.declarations) (hwf : p.WellFormed) :
    ∀ g (r : FieldRef) (dn : DataName) (n : Nat) (fa : Ty), p.reflectAccessorOf g = some (r, dn, n, fa) →
      ∀ c cd k cs, q.D.funs g = some (accessorDecl c cd k cs) → q.D.cons c = some cd → cd.args[k]? = some fa →
        fa.WF 0 cd.ntys 0 ∧ fa.RowsIn (· < 0) ∧ (accessorRet c cd k cs).Support (· ∈ q.formation.atoms) := by
  intro g _ _ _ fa _ c cd k cs hfd hcd hk
  have hcd' : p.declarations.core.cons c = some cd := by
    rw [← hext.2.2.1]; exact hcd
  obtain ⟨-, hsc⟩ := hwf.types.cons c cd hcd'
  obtain ⟨⟨hw, hrows, -⟩, -, -⟩ := hsc fa (List.mem_of_getElem? hk)
  exact ⟨hw, hrows, (hq.tables.funs g _ hfd).2.1⟩


/-- 変性の妥当性の出どころ（プログラムの検査）: 準備が恒等で、プログラムの検査が成功し、入力が健全で、一覧が完全で、入力の
宣言の表が利用者の宣言を広げれば、プログラムの型の宣言は変性の妥当性を満たす。 -/
theorem Program.varianceValid_of_checkProgram {q : Check.Input} {p : Program}
    (hid : CheckPreparation.prepare q p = ⟨q, p⟩) (hc : CheckTables.checkProgram q p = .ok ())
    (hq : q.Sound) (hn : CheckTables.NamesComplete q p) (hext : CheckTables.Extends q.D p.declarations) :
    p.declarations.core.VarianceValid := by
  have hv := CheckVariance.check_sound hq.formation hn.dataNames hn.ctorNames (Program.checkProgram_parts hid hc).1
  rw [hext.2.2.1] at hv
  exact hv

/-- 入力の宣言の表が利用者の宣言を広げれば、構成子の表は同じである。 -/
theorem CheckTables.Extends.cons_eq {q : Check.Input} {p : Program} (hext : CheckTables.Extends q.D p.declarations) :
    q.D.cons = p.cons :=
  congrArg Refinement.Program.cons hext.2.2.1

/-- 幅を広げる変換の宣言の形の出どころ: 入力の宣言の表が核のプログラム `P` で実現され（`Declarations.Realizes`）、`P` が
標準の合成プログラムを含めば（`StandardModel.Includes`）、幅を広げる変換の名前の宣言は標準の本体の署名を持ち、形の判定
`reflectWidenDeclOk` に通る。 -/
theorem reflectWidenDeclOk_of_realizes {q : Check.Input} {P : Refinement.Program}
    {externals : List (ExternalKey × ExternalDecl)} (hR : q.D.Realizes P) (hI : StandardModel.Includes externals P) :
    ∀ g, g ∈ reflectWideningNames → ∀ fd, q.D.funs g = some fd → reflectWidenDeclOk fd = true := by
  intro g hg fd hfd
  simp only [reflectWideningNames, List.mem_singleton] at hg
  subst hg
  obtain ⟨d, hd, -, -, -, hp, hr, -⟩ := hR.funs _ fd hfd
  have hstd := hI.extends_.defs _ _ (StandardModel.body_lookup externals .b068)
  have hkey : StandardModel.Body.b068.key = StandardAliasBodies.API.UnsignedInteger8_toInteger.name := rfl
  rw [hkey, hd] at hstd
  cases hstd
  unfold reflectWidenDeclOk
  rw [← hp, ← hr]
  decide

/-- 完成した表は、合成表に署名を持つ名前に、合成表の署名と許容の欄だけが違う署名を置く。 -/
theorem StandardModel.complete_sig_of_base {L : StandardModel.NameLists} (hL : L.WF) {P : Refinement.Program}
    (T : StandardModel.DataTable P) (A : StandardModel.AssumedTable) {b : PrimName} {s : PrimSig}
    (hb : StandardModel.baseBuiltins.sig b = some s) :
    ∃ f, (StandardModel.complete L T A).sig b = some {s with admits := f} := by
  have hc : b ∈ L.composed := hL.composedAll b (by rw [hb]; rfl)
  have hb' : (StandardModel.primitive b).map StandardModel.Primitive.signature = some s := hb
  obtain ⟨row, hrow, hs⟩ := Option.map_eq_some_iff.mp hb'
  have hsig : (StandardModel.complete L T A).sig b = some (row.signatureWith T.sat) := by
    simp only [StandardModel.complete, ExternalModel.builtins, StandardModel.completeBase, hc, ite_true,
      StandardModel.DataTable.base, StandardModel.baseBuiltinsFor, hrow, Option.map_some]
  rw [hsig, StandardModel.Primitive.signatureWith_eq, hs]
  exact ⟨_, rfl⟩

/-- 写しの扱う組込みの名前は、標準の表に署名を持つ。 -/
theorem reflectPrim_base_sig {b : PrimName} {slot : SortSlot} (hslot : reflectPrimResultSlot b = some slot) :
    ∃ s, StandardModel.baseBuiltins.sig b = some s ∧ reflectPrimRetOk b s = true ∧ s.ret.reflectSlot = slot := by
  have hm := ScopeSignatures.lookup_mem hslot
  have hr := standard_reflectPrimRet (StandardModel.program []) (b, slot) hm
  have ht := standard_reflectPrimResultSlots (StandardModel.program []) (b, slot) hm
  change (StandardModel.baseBuiltins.sig b).map (reflectPrimRetOk b) = some true at hr
  change (StandardModel.baseBuiltins.sig b).map (fun s => s.ret.reflectSlot) = some slot at ht
  obtain ⟨s, hs, hok⟩ := Option.map_eq_some_iff.mp hr
  rw [hs] at ht
  exact ⟨s, hs, hok, Option.some.inj ht⟩

/-- 完成した表の、写しの扱う組込みの署名の結果の sort。 -/
theorem ReflectPrimTableAgree.complete {L : StandardModel.NameLists} (hL : L.WF) {P : Refinement.Program}
    (T : StandardModel.DataTable P) (A : StandardModel.AssumedTable) :
    ReflectPrimTableAgree (StandardModel.complete L T A) := by
  intro b slot sg hslot hsg
  obtain ⟨s, hs, _, hret⟩ := reflectPrim_base_sig hslot
  obtain ⟨f, hf⟩ := StandardModel.complete_sig_of_base hL T A hs
  rw [hf] at hsg
  cases hsg
  exact hret

/-- 完成した表の、写しの扱う組込みの署名は判定を通る。 -/
theorem ReflectPrimRetAgree.complete {L : StandardModel.NameLists} (hL : L.WF) {P : Refinement.Program}
    (T : StandardModel.DataTable P) (A : StandardModel.AssumedTable) :
    ReflectPrimRetAgree (StandardModel.complete L T A) := by
  intro b slot sg hslot hsg
  obtain ⟨s, hs, hok, _⟩ := reflectPrim_base_sig hslot
  obtain ⟨f, hf⟩ := StandardModel.complete_sig_of_base hL T A hs
  rw [hf] at hsg
  cases hsg
  exact hok

/-- 完成した表は、写しの扱う組込みの名前の全てに署名を持つ。 -/
theorem StandardModel.complete_reflectPrim_sig {L : StandardModel.NameLists} (hL : L.WF) {P : Refinement.Program}
    (T : StandardModel.DataTable P) (A : StandardModel.AssumedTable) :
    ∀ b ∈ reflectPrimNames, ∃ sg, (StandardModel.complete L T A).sig b = some sg := by
  intro b hb
  have hall : ∀ b ∈ reflectPrimNames, (reflectPrimResultSlot b).isSome = true := by decide
  obtain ⟨slot, hslot⟩ := Option.isSome_iff_exists.mp (hall b hb)
  obtain ⟨s, hs, _, _⟩ := reflectPrim_base_sig hslot
  obtain ⟨f, hf⟩ := StandardModel.complete_sig_of_base hL T A hs
  exact ⟨_, hf⟩

/-- 本体の意味の実入口の形（組込みの表と演算子の表の対応を前提に置く形）: 実入口 `CheckAccept.checkProgramAccepted` が
成功し、準備が恒等で、型付けの健全の前提、写しの環境と型付けの入力の対応の前提（組込みの表の対応 `hprim`・`hpr`・`hpsig`、
演算子の表の対応 `hops`・`hopr`・`hstr`）、構文の整形式、停止の義務の意味、入力の宣言の表の実現と標準の合成プログラムの
包含と、残りの前提（範囲を持たない閉じた本体）を満たせば、実入口の定義の表は本体の意味を満たす。対応の前提は、型付けの
安全の実入口の定理（`CheckAccept.checkProgramAccepted_reflectDefs_safe` の `hprim`・`hops`）と同じ形で、正規名の入口の
準備が照らした事実（`prepareCanonical_reflectPrim` などの準備の補題）から出る。 -/
theorem Program.reflectDefs_bodyMeaning_of_accepted_agree {q : Check.Input} {A : CheckAccept.AcceptInput} {p : Program}
    (h : CheckAccept.checkProgramAccepted q A p = .ok ())
    (hid : CheckPreparation.prepare q p = ⟨q, p⟩)
    (hq : q.Sound) (hn : CheckTables.NamesComplete q p)
    (hds : ∀ n d, p.defs n = some d → CheckDeclarations.DefSupport q d)
    (hclosed : ∀ f r dd, (p.reflectDefs q).lookup f = some r → p.defs f = some dd →
      dd.rangeParams = [] ∧ RangeClauseSource.block dd.body = false)
    (hext : CheckTables.Extends q.D p.declarations)
    (hlook : ∀ g x, p.lookupFun Def.toFunDecl (@accessorDecl) testerDecl g = some x → q.D.funs g = some x)
    (hwiden : ∀ g, g ∈ reflectWideningNames → p.reflectFunKind g = none →
      ∀ d' : FunDecl, q.D.funs g = some d' → d'.ret.reflectSlot = .fixed .integer)
    (hprim : ReflectPrimInputsAgree q) (hpr : ReflectPrimRetInputsAgree q)
    (hpsig : ∀ b ∈ reflectPrimNames, ∃ sg, q.B.sig b = some sg)
    (hops : ReflectOpInputsAgree q) (hopr : ReflectOpRetInputsAgree q) (hstr : ReflectStrAddInputsAgree q)
    (hdec : (p.reflectDefs q).ObligationsDecrease p.cons)
    {P : Refinement.Program} {externals : List (ExternalKey × ExternalDecl)} (hR : q.D.Realizes P)
    (hI : StandardModel.Includes externals P)
    (hwf : p.WellFormed) :
    (p.reflectDefs q).BodyMeaning p.cons := by
  have hc := (CheckAccept.checkProgramAccepted_ok h).1
  have hcons := hext.cons_eq
  have hcons0 : p.cons = q.D.core.cons := hcons.symm
  have hread : ConsFieldsReadable p.cons := by
    rw [hcons0]; exact (Program.consFacts_of_checkProgram hid hc hq hn).1
  have hv := Program.varianceValid_of_checkProgram hid hc hq hn hext
  have hkinds :=
    Program.reflectKinds_of_checkProgram hc hn.ctorNames hcons (CheckAccept.checkProgramAccepted_reflect_entry h)
  have hwdq : ∀ g, (ReflectEnv.ofProgramWithWidening p).widening g = true →
      ∀ fd, q.D.funs g = some fd → reflectWidenDeclOk fd = true := by
    intro g hw
    simp only [ReflectEnv.ofProgramWithWidening, ReflectEnv.ofProgram, List.contains_iff_mem, List.mem_filter] at hw
    exact reflectWidenDeclOk_of_realizes hR hI g hw.1
  exact Program.reflectDefs_bodyMeaning_of_frame hread hcons0 hid hc hq hn hds
    (Bool.and_eq_true_iff.mp (CheckAccept.checkProgramAccepted_reflect_entry h)).2 hclosed
    (fun _ ts _ _ _ _ _ hl hd _ _ hlen hw ho hargs hrefs IH =>
      ⟨_, MathStepHyps.ofFrame_checkProgram_all hid hq hcons0 rfl hread hv hcons hlook hwiden hprim hops hkinds hopr
        hpr hstr hpsig hl hd
        (MathFunClass.ofProgram_checkProgram_all hid hc hq hn hds hext (CheckAccept.checkProgramAccepted_reflect_table h)
          hcons0 hcons hlook hwiden hprim hops hkinds hl hd hdec (Program.reflectDefs_evalGuardOk q p) hlen hw ho hargs
          hrefs IH rfl rfl rfl rfl (fun _ _ => rfl) rfl hwdq rfl hwf
          (fun _ hg => Program.reflectAccessorOf_of_accessor hwf hg) (Program.accessorDeclFacts_of_wellFormed hq hext hwf)),
        fun _ h => h⟩)

/-- 本体の意味の実入口の形: 実入口 `CheckAccept.checkProgramAccepted` が成功し、準備が恒等で、型付けの健全の前提
（入力の健全、一覧の完全、定義の支持、宣言の表の広げ）、写しの環境と型付けの入力の対応の前提、構文の整形式、停止の義務の
意味、入力の宣言の表の実現と標準の合成プログラムの包含（`Declarations.Realizes`・`StandardModel.Includes`）、入力の組込みの
表が標準の完成表であること（`StandardModel.complete`）と、残りの前提
（範囲を持たない閉じた本体）を満たせば、実入口の定義の表は本体の意味を満たす。プログラムの検査、網羅の検査、表の検査は実入口
の成功から、変性の妥当性と構成子の表の一致は検査と宣言の表の広げから、結果の型と構成子の欄の型が最上位の適用を持たない
ことは検査から、評価の guard の条件は行の作り方から、欄の参照の事実は構文の整形式と入力の健全から、幅を広げる変換の宣言の
形は実現と包含から、写しの扱う組込みの署名の在ることと形は完成表から出る。幅を広げる変換の宣言の在ることと、data の型の構成子の一覧の完全は前提に置かない（呼出しの検査が
通れば宣言があり、record の更新の構成子の一意は検査の網羅の判定から出る）。 -/
theorem Program.reflectDefs_bodyMeaning_of_accepted {q : Check.Input} {A : CheckAccept.AcceptInput} {p : Program}
    (h : CheckAccept.checkProgramAccepted q A p = .ok ())
    (hid : CheckPreparation.prepare q p = ⟨q, p⟩)
    (hq : q.Sound) (hn : CheckTables.NamesComplete q p)
    (hds : ∀ n d, p.defs n = some d → CheckDeclarations.DefSupport q d)
    (hclosed : ∀ f r dd, (p.reflectDefs q).lookup f = some r → p.defs f = some dd →
      dd.rangeParams = [] ∧ RangeClauseSource.block dd.body = false)
    (hext : CheckTables.Extends q.D p.declarations)
    (hlook : ∀ g x, p.lookupFun Def.toFunDecl (@accessorDecl) testerDecl g = some x → q.D.funs g = some x)
    (hwiden : ∀ g, g ∈ reflectWideningNames → p.reflectFunKind g = none →
      ∀ d' : FunDecl, q.D.funs g = some d' → d'.ret.reflectSlot = .fixed .integer)
    (hops : ReflectOpInputsAgree q) (hopr : ReflectOpRetInputsAgree q) (hstr : ReflectStrAddInputsAgree q)
    (hdec : (p.reflectDefs q).ObligationsDecrease p.cons)
    {P : Refinement.Program} {externals : List (ExternalKey × ExternalDecl)} (hR : q.D.Realizes P)
    (hI : StandardModel.Includes externals P)
    {L : StandardModel.NameLists} (hL : L.WF) {P' : Refinement.Program} (T : StandardModel.DataTable P')
    {A' : StandardModel.AssumedTable} (hB : q.B = StandardModel.complete L T A')
    (hwf : p.WellFormed) :
    (p.reflectDefs q).BodyMeaning p.cons := by
  have hprim : ReflectPrimInputsAgree q := by
    show ReflectPrimTableAgree q.B
    rw [hB]; exact ReflectPrimTableAgree.complete hL T A'
  have hpr : ReflectPrimRetInputsAgree q := by
    show ReflectPrimRetAgree q.B
    rw [hB]; exact ReflectPrimRetAgree.complete hL T A'
  have hpsig : ∀ b ∈ reflectPrimNames, ∃ sg, q.B.sig b = some sg := by
    rw [hB]; exact StandardModel.complete_reflectPrim_sig hL T A'
  exact Program.reflectDefs_bodyMeaning_of_accepted_agree h hid hq hn hds hclosed hext hlook hwiden hprim hpr hpsig
    hops hopr hstr hdec hR hI hwf

/-! ### 検査器について抽象した数学の読みの言明

式・ブロック・腕の列の言明（`Expr.MathMeaningAtIn`・`Block.MathMeaningAtIn`・`Arms.MathMeaningAtIn`）は閉じた経路の
検査器の成功を前提に置く。ここでは同じ言明を検査器の組 `ReflectChecker` について置き（`…MathMeaningAtInK`）、閉じた
経路の検査器の場合が元の言明と同じであることを示す。規則の段は、検査器が満たす規則ごとの数学の読みの事実の組を受け取る。
ここでは層の規則（`E_Refine`・`E_Sub`）の組（`ReflectChecker.MathLayerSpec`）を置き、閉じた経路と開いた経路の
検査器が満たすことを示し、層を外す段と括弧の段を検査器について示す。分解の事実のうち型の位置の組（`ReflectChecker.Spec`）
が既に述べるもの（層の取り違え、案内の無い節点、括弧）は、その組から受け取る。 -/

/-- 検査器の組 `K` についての式の言明。 -/
def Expr.MathMeaningAtInK (K : ReflectChecker) (Obs : MetricObligation → Prop) (cons : ConName → Option ConDecl)
    (ι : SymbolModel) (ts : List Ty) (η : ObservationEnvModel) (Q : CallCond)
    (B : ReflectBodyEnv) (e : Expr) (q : Check.Input) (rows : List Bool) (Δ : BuilderCtx) (C : TypeCtx) (Γ : Ctx)
    (Φ : List Pred) (R : Option Ty) (p : Position) (E : ReflectTermEnv) (path : List Pred)
    (ηΓ : ObservationEnvModel) : Prop :=
  ∀ (path' : List Nat) (g : Check.Guide) (a : Ty) (ε : Eff) (o : ReflectSlotOut), a.Support (· ∈ q.formation.atoms) →
    g.Support q.formation.atoms → K.checkExprAt q rows Δ C Γ Φ R p path' e a ε g = true →
    e.reflectCases? B E path g = some o → o.ObligationsAll Obs → e.reflectCoveredWith q g = true →
    ReflectCasesMeaning ι η Q (MathMeaning cons ι ηΓ (a.subst ts [])) o.cases

/-- 検査器の組 `K` についてのブロックの言明。 -/
def Block.MathMeaningAtInK (K : ReflectChecker) (Obs : MetricObligation → Prop) (cons : ConName → Option ConDecl)
    (ι : SymbolModel) (ts : List Ty) (η : ObservationEnvModel) (Q : CallCond)
    (B : ReflectBodyEnv) (b : Block) (q : Check.Input) (rows : List Bool) (Δ : BuilderCtx) (C : TypeCtx) (Γ : Ctx)
    (Φ : List Pred) (R : Option Ty) (p : Position) (E : ReflectTermEnv) (path : List Pred)
    (ηΓ : ObservationEnvModel) : Prop :=
  ∀ (path' : List Nat) (g : Check.Guide) (a : Ty) (ε : Eff) (o : ReflectSlotOut), a.Support (· ∈ q.formation.atoms) →
    g.Support q.formation.atoms → K.checkBlockAt q rows Δ C Γ Φ R p path' b a ε g = true →
    b.reflectCases? B E path g = some o → o.ObligationsAll Obs → b.reflectCoveredWith q g = true →
    ReflectCasesMeaning ι η Q (MathMeaning cons ι ηΓ (a.subst ts [])) o.cases

/-- 検査器の組 `K` についての腕の列の言明。 -/
def Arms.MathMeaningAtInK (K : ReflectChecker) (Obs : MetricObligation → Prop) (cons : ConName → Option ConDecl)
    (ι : SymbolModel) (ts : List Ty) (η : ObservationEnvModel) (Q : CallCond) (B : ReflectBodyEnv) (arms : Arms)
    (q : Check.Input) (rows : List Bool) (Δ : BuilderCtx) (C : TypeCtx) (Γ : Ctx) (Φ : List Pred) (R : Option Ty)
    (p : Position) (E : ReflectTermEnv) (path : List Pred) (s : Option Term) (ηΓ : ObservationEnvModel) : Prop :=
  ∀ (path' : List Nat) (g : Check.Guide) (sr b : Ty) (ε : Eff) (excl : Pred) (o : ReflectSlotOut),
    sr.Support (· ∈ q.formation.atoms) → b.Support (· ∈ q.formation.atoms) → g.Support q.formation.atoms →
    K.checkArmsAt q rows Δ C Γ Φ R p path' arms (sr.shiftV 1 0) b ε g = true →
    arms.reflectCases? B E path s sr excl g = some o → o.ObligationsAll Obs → arms.reflectCoveredWith q g = true →
    excl.CallsAll ι η Q → (excl.interpret ι η = true → ∀ x ∈ Φ, x.interpret ι ηΓ = true) →
    MathMeaning cons ι ηΓ ((sr.shiftV 1 0).subst ts []) (s.bind (Term.interpret ι η)) →
    ReflectCasesCallsAll ι η Q o.cases ∧
    (excl.interpret ι η = true →
      (∃ pat ∈ arms.reflectPlainPatterns, ∃ m bs, pat.reflectMatch? B s sr = some (m, bs) ∧ m.interpret ι η = true) →
      ∃ c ∈ o.cases, c.1.interpret ι η = true) ∧
    ∀ c ∈ o.cases, c.1.interpret ι η = true → MathMeaning cons ι ηΓ (b.subst ts []) (c.2.1.bind (Term.interpret ι η))

/-- 閉じた経路の検査器についての式の言明は、元の言明である。 -/
theorem Expr.mathMeaningAtIn_iff_K {Obs : MetricObligation → Prop} {cons : ConName → Option ConDecl}
    {ι : SymbolModel} {ts : List Ty} {η : ObservationEnvModel} {Q : CallCond} {B : ReflectBodyEnv} {e : Expr}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {E : ReflectTermEnv} {path : List Pred} {ηΓ : ObservationEnvModel} :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B e q rows Δ C Γ Φ R p E path ηΓ ↔
      Expr.MathMeaningAtInK Check.reflectChecker Obs cons ι ts η Q B e q rows Δ C Γ Φ R p E path ηΓ :=
  Iff.rfl

/-- 閉じた経路の検査器についてのブロックの言明は、元の言明である。 -/
theorem Block.mathMeaningAtIn_iff_K {Obs : MetricObligation → Prop} {cons : ConName → Option ConDecl}
    {ι : SymbolModel} {ts : List Ty} {η : ObservationEnvModel} {Q : CallCond} {B : ReflectBodyEnv} {b : Block}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {E : ReflectTermEnv} {path : List Pred} {ηΓ : ObservationEnvModel} :
    Block.MathMeaningAtIn Obs cons ι ts η Q B b q rows Δ C Γ Φ R p E path ηΓ ↔
      Block.MathMeaningAtInK Check.reflectChecker Obs cons ι ts η Q B b q rows Δ C Γ Φ R p E path ηΓ :=
  Iff.rfl

/-- 閉じた経路の検査器についての腕の列の言明は、元の言明である。 -/
theorem Arms.mathMeaningAtIn_iff_K {Obs : MetricObligation → Prop} {cons : ConName → Option ConDecl}
    {ι : SymbolModel} {ts : List Ty} {η : ObservationEnvModel} {Q : CallCond} {B : ReflectBodyEnv} {arms : Arms}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {E : ReflectTermEnv} {path : List Pred} {s : Option Term} {ηΓ : ObservationEnvModel} :
    Arms.MathMeaningAtIn Obs cons ι ts η Q B arms q rows Δ C Γ Φ R p E path s ηΓ ↔
      Arms.MathMeaningAtInK Check.reflectChecker Obs cons ι ts η Q B arms q rows Δ C Γ Φ R p E path s ηΓ :=
  Iff.rfl

/-- 層の規則の数学の読みの事実: 篩の導入の層（`E_Refine`）の成功は、式が値の項を持ち、検査の型が子の型の篩で、子は
基の型で検査され、篩の証明が自己をその項に開いた篩を示すことである。包摂の層（`E_Sub`）の成功は、子が案内の型と効果で
検査され、部分型の判定が通ることである。ブロックの包摂の層（`B_Sub`）も同じである（層の取り違えで検査が通らないことは、
型の位置の組の `ReflectChecker.LayerMismatchSpec` が述べる）。 -/
structure ReflectChecker.MathLayerSpec (K : ReflectChecker) : Prop where
  refine : ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred}
    {R : Option Ty} {p : Position} {path : List Nat} {e : Expr} {a : Ty} {ε : Eff} {h : Check.Hints} {g' : Check.Guide},
    a.Support (· ∈ q.formation.atoms) → h.Support q.formation.atoms →
    K.checkExprAt q rows Δ C Γ Φ R p path e a ε (.node .E_Refine h [g']) = true →
    ∃ v t, e.valueOf? = some v ∧ v.toTerm? = some t ∧ a = .refined (h.ty 0) (h.pred 0) ∧
      K.checkExprAt q rows Δ C Γ Φ R p path e (h.ty 0) ε g' = true ∧
      (h.proof 0).checkAt Γ q.proofSteps (Γ.factsWith q.reading ++ Φ) ((h.pred 0).open t) = true
  sub : ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred}
    {R : Option Ty} {p : Position} {path : List Nat} {e : Expr} {a : Ty} {ε : Eff} {h : Check.Hints} {g' : Check.Guide},
    K.checkExprAt q rows Δ C Γ Φ R p path e a ε (.node .E_Sub h [g']) = true →
    K.checkExprAt q rows Δ C Γ Φ R p path e (h.ty 0) (h.eff 0) g' = true ∧ Check.subtype q Γ Φ h 0 (h.ty 0) a = true
  blockSub : ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred}
    {R : Option Ty} {p : Position} {path : List Nat} {b : Block} {a : Ty} {ε : Eff} {h : Check.Hints} {g' : Check.Guide},
    K.checkBlockAt q rows Δ C Γ Φ R p path b a ε (.node .B_Sub h [g']) = true →
    K.checkBlockAt q rows Δ C Γ Φ R p path b (h.ty 0) (h.eff 0) g' = true ∧ Check.subtype q Γ Φ h 0 (h.ty 0) a = true

/-- 閉じた経路の検査器は、層の規則の数学の読みの事実を満たす。 -/
theorem Check.reflectChecker_mathLayerSpec : Check.reflectChecker.MathLayerSpec where
  refine := by
    intro q rows Δ C Γ Φ R p path e a ε h g' ha hh hc
    change Check.checkExprAt q rows Δ C Γ Φ R p path e a ε (.node .E_Refine h [g']) = true at hc
    change ∃ v t, e.valueOf? = some v ∧ v.toTerm? = some t ∧ a = .refined (h.ty 0) (h.pred 0) ∧
      Check.checkExprAt q rows Δ C Γ Φ R p path e (h.ty 0) ε g' = true ∧ _
    rw [Check.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true, Check.allChecks] at hc
    obtain ⟨_, hc⟩ := hc
    split at hc
    · rename_i v hv
      split at hc
      · rename_i t s ht hs
        simp only [Bool.and_eq_true] at hc
        have heq := (CheckCompare.rawTyEq_spec
          (show (Ty.refined (h.ty 0) (h.pred 0)).Support (· ∈ q.formation.atoms) from hh.ty 0) ha).mp hc.1
        exact ⟨v, t, hv, ht, heq.symm, hc.2.1, hc.2.2.2.1⟩
      · simp at hc
    · simp at hc
  sub := by
    intro q rows Δ C Γ Φ R p path e a ε h g' hc
    change Check.checkExprAt q rows Δ C Γ Φ R p path e a ε (.node .E_Sub h [g']) = true at hc
    rw [Check.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true, Check.allChecks] at hc
    exact ⟨hc.2.1, hc.2.2.1⟩
  blockSub := by
    intro q rows Δ C Γ Φ R p path b a ε h g' hc
    change Check.checkBlockAt q rows Δ C Γ Φ R p path b a ε (.node .B_Sub h [g']) = true at hc
    rw [Check.checkBlockAt.eq_def] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨_, hc⟩ := hc
    simp only [Check.allChecks, Bool.and_eq_true] at hc
    exact ⟨hc.1, hc.2.1⟩

/-- 開いた経路の検査器は、層の規則の数学の読みの事実を満たす。 -/
theorem CheckOpen.reflectChecker_mathLayerSpec : CheckOpen.reflectChecker.MathLayerSpec where
  refine := by
    intro q rows Δ C Γ Φ R p path e a ε h g' ha hh hc
    change CheckOpen.checkExprAt q rows Δ C Γ Φ R p path e a ε (.node .E_Refine h [g']) = true at hc
    change ∃ v t, e.valueOf? = some v ∧ v.toTerm? = some t ∧ a = .refined (h.ty 0) (h.pred 0) ∧
      CheckOpen.checkExprAt q rows Δ C Γ Φ R p path e (h.ty 0) ε g' = true ∧ _
    rw [CheckOpen.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true, Check.allChecks] at hc
    obtain ⟨_, hc⟩ := hc
    split at hc
    · rename_i v hv
      split at hc
      · rename_i t s ht hs
        simp only [Bool.and_eq_true] at hc
        have heq := (CheckCompare.rawTyEq_spec
          (show (Ty.refined (h.ty 0) (h.pred 0)).Support (· ∈ q.formation.atoms) from hh.ty 0) ha).mp hc.1
        exact ⟨v, t, hv, ht, heq.symm, hc.2.1, hc.2.2.2.1⟩
      · simp at hc
    · simp at hc
  sub := by
    intro q rows Δ C Γ Φ R p path e a ε h g' hc
    change CheckOpen.checkExprAt q rows Δ C Γ Φ R p path e a ε (.node .E_Sub h [g']) = true at hc
    rw [CheckOpen.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true, Check.allChecks] at hc
    exact ⟨hc.2.1, hc.2.2.1⟩
  blockSub := by
    intro q rows Δ C Γ Φ R p path b a ε h g' hc
    change CheckOpen.checkBlockAt q rows Δ C Γ Φ R p path b a ε (.node .B_Sub h [g']) = true at hc
    rw [CheckOpen.checkBlockAt.eq_def] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨_, hc⟩ := hc
    simp only [Check.allChecks, Bool.and_eq_true] at hc
    exact ⟨hc.1, hc.2.1⟩

/-- 層の規則の事実を満たす検査器では、式の写しの場合の列の意味は、層を外した案内（`g.reflectPeel = g`）について成り立てば、
全ての案内について成り立つ（`Expr.reflectCases?_mathMeaning_of_peeled` の検査器の版）。 -/
theorem Expr.reflectCases?_mathMeaning_of_peeledK {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty}
    {Obs : MetricObligation → Prop} {cons : ConName → Option ConDecl} {Q : CallCond}
    {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred} {e : Expr} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path' : List Nat}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hread : Expr.ReflectReadsPeeled B e)
    (hval : ∀ v t g o, e.valueOf? = some v → v.toTerm? = some t → e.reflectCases? B E path g = some o →
      ∀ c ∈ o.cases, c.1.interpret ι η = true → c.2.1.bind (Term.interpret ι η) = t.interpret ι ηΓ)
    (hnode : ∀ (g : Check.Guide) (a : Ty) (ε : Eff) (o : ReflectSlotOut), g.reflectPeel = g →
      a.Support (· ∈ q.formation.atoms) → g.Support q.formation.atoms →
      K.checkExprAt q rows Δ C Γ Φ R p path' e a ε g = true → e.reflectCases? B E path g = some o →
      o.ObligationsAll Obs → e.reflectCoveredWith q g = true →
      ReflectCasesMeaning ι η Q (MathMeaning cons ι ηΓ (a.subst ts [])) o.cases) :
    (g : Check.Guide) → (a : Ty) → (ε : Eff) → (o : ReflectSlotOut) → a.Support (· ∈ q.formation.atoms) →
    g.Support q.formation.atoms → K.checkExprAt q rows Δ C Γ Φ R p path' e a ε g = true →
    e.reflectCases? B E path g = some o → o.ObligationsAll Obs → e.reflectCoveredWith q g = true →
    ReflectCasesMeaning ι η Q (MathMeaning cons ι ηΓ (a.subst ts [])) o.cases
  | g, a, ε, o, ha, hg, hc, ho, hObs, hcvr => by
    rcases Check.Guide.reflectPeel_cases g with he | ⟨r, h, g', hr', hgeq, he⟩
    · exact hnode g a ε o he ha hg hc ho hObs hcvr
    · have ho' : e.reflectCases? B E path g' = some o := by
        rw [hread, he, ← hread] at ho
        exact ho
      rw [hgeq] at hc hg hcvr
      have hsup : h.Support q.formation.atoms ∧ g'.Support q.formation.atoms := by
        simp only [Check.Guide.Support, Check.GuidesSupport] at hg
        exact ⟨hg.1, hg.2.1⟩
      obtain ⟨hh, hg'⟩ := hsup
      rcases hr' with rfl | rfl | rfl
      · obtain ⟨v, t, hv, ht, rfl, hc', hpf⟩ := hK.refine ha hh hc
        have ih := Expr.reflectCases?_mathMeaning_of_peeledK hK hS hr hD hη hΦ hread hval hnode g' (h.ty 0) ε o
          (hh.ty 0) hg' hc' ho' hObs (by rwa [Expr.reflectCoveredWith_refine] at hcvr)
        rw [hr] at hpf
        have hgoal := LogicCertificate.checkAt_math_holds_subst hpf hη hΦ
        rw [Pred.interpret_open] at hgoal
        have hv' := hval v t _ o hv ht ho
        refine ⟨ih.1, ih.2.1, fun c hc' hgc => ?_⟩
        rw [hv' c hc' hgc]
        refine MathMeaning.subst_refined_iff.mpr ⟨?_, (Pred.interpret_conjuncts _ _).mp hgoal⟩
        rw [← hv' c hc' hgc]
        exact ih.2.2 c hc' hgc
      · obtain ⟨hc', hs⟩ := hK.sub hc
        simp only [Check.subtype, hr] at hs
        have htr := LeCertificate.checkAs_math_transfer_subst hD (hh.ty 0) ha (hh.le 0) hs hη hΦ
        exact (Expr.reflectCases?_mathMeaning_of_peeledK hK hS hr hD hη hΦ hread hval hnode g' (h.ty 0) (h.eff 0) o
          (hh.ty 0) hg' hc' ho' hObs (by rwa [Expr.reflectCoveredWith_sub] at hcvr)).mono htr
      · rw [hS.layer_mismatch.1] at hc
        cases hc
termination_by g => sizeOf g
decreasing_by
  all_goals simp_wf
  all_goals subst hgeq
  all_goals (try simp)
  all_goals (try omega)

/-- 閉じた経路の検査器の場合: 層を外す段は元の段（`Expr.reflectCases?_mathMeaning_of_peeled`）の言明を与える。 -/
example {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty}
    {Obs : MetricObligation → Prop} {cons : ConName → Option ConDecl} {Q : CallCond}
    {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred} {e : Expr} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path' : List Nat}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hread : Expr.ReflectReadsPeeled B e)
    (hval : ∀ v t g o, e.valueOf? = some v → v.toTerm? = some t → e.reflectCases? B E path g = some o →
      ∀ c ∈ o.cases, c.1.interpret ι η = true → c.2.1.bind (Term.interpret ι η) = t.interpret ι ηΓ)
    (hnode : ∀ (g : Check.Guide) (a : Ty) (ε : Eff) (o : ReflectSlotOut), g.reflectPeel = g →
      a.Support (· ∈ q.formation.atoms) → g.Support q.formation.atoms →
      Check.checkExprAt q rows Δ C Γ Φ R p path' e a ε g = true → e.reflectCases? B E path g = some o →
      o.ObligationsAll Obs → e.reflectCoveredWith q g = true →
      ReflectCasesMeaning ι η Q (MathMeaning cons ι ηΓ (a.subst ts [])) o.cases)
    (g : Check.Guide) (a : Ty) (ε : Eff) (o : ReflectSlotOut) (ha : a.Support (· ∈ q.formation.atoms))
    (hg : g.Support q.formation.atoms) (hc : Check.checkExprAt q rows Δ C Γ Φ R p path' e a ε g = true)
    (ho : e.reflectCases? B E path g = some o) (hObs : o.ObligationsAll Obs) (hcvr : e.reflectCoveredWith q g = true) :
    ReflectCasesMeaning ι η Q (MathMeaning cons ι ηΓ (a.subst ts [])) o.cases :=
  Expr.reflectCases?_mathMeaning_of_peeledK Check.reflectChecker_mathLayerSpec Check.reflectChecker_coreSpec hr hD hη hΦ hread hval hnode g a ε o
    ha hg hc ho hObs hcvr

/-- 括弧の式（検査器の版）: 子の式の言明から、括弧の式の言明を得る（`Expr.MathMeaningAtIn.paren` の検査器の版）。 -/
theorem Expr.MathMeaningAtInK.paren {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty}
    {Obs : MetricObligation → Prop} {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {x : Expr} {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx}
    {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} (hr : q.reading = .math)
    (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hval : ∀ v t g o, (Expr.paren x).valueOf? = some v → v.toTerm? = some t →
      (Expr.paren x).reflectCases? B E path g = some o →
      ∀ c ∈ o.cases, c.1.interpret ι η = true → c.2.1.bind (Term.interpret ι η) = t.interpret ι ηΓ)
    (ih : Expr.MathMeaningAtInK K Obs cons ι ts η Q B x q rows Δ C Γ Φ R p E path ηΓ) :
    Expr.MathMeaningAtInK K Obs cons ι ts η Q B (.paren x) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeledK hK hS hr hD hη hΦ (Expr.reflectReadsPeeled_paren B x) hval ?_
  intro g a ε o hp ha hg hc ho hObs hcvr
  obtain ⟨gs, hgs, hx⟩ := Expr.reflectCases?_paren ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
  · rw [hp] at hu
    subst hu
    rw [hS.unknown.1] at hc
    cases hc
  · rw [hp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    match gs, hl with
    | [ge], _ =>
      have hg' : ge.Support q.formation.atoms := by
        simp only [Check.Guide.Support, Check.GuidesSupport] at hg
        exact hg.2.1
      exact ih (Check.child path' 0) ge a ε o ha hg' (hS.paren_inv (h := hh) (ge := ge) hc) hx hObs
        (by reflect_cov_child)

/-- 開いた経路の検査器でも、括弧の段は成り立つ。 -/
example {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty}
    {Obs : MetricObligation → Prop} {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {x : Expr} {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx}
    {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} (hr : q.reading = .math)
    (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hval : ∀ v t g o, (Expr.paren x).valueOf? = some v → v.toTerm? = some t →
      (Expr.paren x).reflectCases? B E path g = some o →
      ∀ c ∈ o.cases, c.1.interpret ι η = true → c.2.1.bind (Term.interpret ι η) = t.interpret ι ηΓ)
    (ih : Expr.MathMeaningAtInK CheckOpen.reflectChecker Obs cons ι ts η Q B x q rows Δ C Γ Φ R p E path ηΓ) :
    Expr.MathMeaningAtInK CheckOpen.reflectChecker Obs cons ι ts η Q B (.paren x) q rows Δ C Γ Φ R p E path ηΓ :=
  Expr.MathMeaningAtInK.paren CheckOpen.reflectChecker_mathLayerSpec CheckOpen.reflectChecker_coreSpec hr hD hη hΦ
    hval ih

/-- 局所の参照の式の数学の読みの検査が通れば、局所の環境のその位置の値は検査の型の数学の意味を満たす
（`Check.checkExprAt_local_mathValue` の検査器の版）。 -/
theorem ReflectChecker.local_mathValue {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    (hl : K.LeafSpec) {ι : SymbolModel} {ts : List Ty}
    {cons : ConName → Option ConDecl} {i : Nat} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    {path' : List Nat} (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    (g : Check.Guide) → (a : Ty) → (ε : Eff) → a.Support (· ∈ q.formation.atoms) →
    g.Support q.formation.atoms → K.checkExprAt q rows Δ C Γ Φ R p path' (.local i) a ε g = true →
    (∃ t, Γ[i]? = some (some t)) ∧ MathMeaning cons ι ηΓ (a.subst ts []) (ηΓ i)
  | g, a, ε, ha, hg, hc => by
    rcases Check.Guide.reflectPeel_cases g with he | ⟨r, h, g', hr', hgeq, he⟩
    · obtain ⟨t, ht, rfl⟩ := hl.local_inv hctx ha he hc
      exact ⟨⟨t, ht⟩, hη.2 i t ht⟩
    · rw [hgeq] at hc hg
      have hsup : h.Support q.formation.atoms ∧ g'.Support q.formation.atoms := by
        simp only [Check.Guide.Support, Check.GuidesSupport] at hg
        exact ⟨hg.1, hg.2.1⟩
      obtain ⟨hh, hg'⟩ := hsup
      rcases hr' with rfl | rfl | rfl
      · obtain ⟨v, t, hv, ht, rfl, hc', hpf⟩ := hK.refine ha hh hc
        have hv' : v = .var i := by simpa [Expr.valueOf?] using hv.symm
        subst hv'
        have ht' : t = .var i := by simpa [Val.toTerm?] using ht.symm
        subst ht'
        have ih := ReflectChecker.local_mathValue hK hS hl hr hD hctx hη hΦ g' (h.ty 0) ε (hh.ty 0) hg' hc'
        rw [hr] at hpf
        have hgoal := LogicCertificate.checkAt_math_holds_subst hpf hη hΦ
        rw [Pred.interpret_open_var] at hgoal
        exact ⟨ih.1, MathMeaning.subst_refined_iff.mpr ⟨ih.2, (Pred.interpret_conjuncts _ _).mp hgoal⟩⟩
      · obtain ⟨hc', hs⟩ := hK.sub hc
        simp only [Check.subtype, hr] at hs
        have htr := LeCertificate.checkAs_math_transfer_subst hD (hh.ty 0) ha (hh.le 0) hs hη hΦ
        have ih := ReflectChecker.local_mathValue hK hS hl hr hD hctx hη hΦ g' (h.ty 0) (h.eff 0) (hh.ty 0) hg' hc'
        exact ⟨ih.1, htr _ ih.2⟩
      · rw [hS.layer_mismatch.1] at hc
        cases hc
termination_by g => sizeOf g
decreasing_by
  all_goals simp_wf
  all_goals subst hgeq
  all_goals (try simp)
  all_goals (try omega)

/-- 局所の参照の式（検査器の版）: 局所の環境の対応から、式の言明を得る（`Expr.MathMeaningAtIn.local` の検査器の版）。 -/
theorem Expr.MathMeaningAtInK.local {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    (hl : K.LeafSpec) {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}
    {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {i : Nat} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hL : E.MathLocals ι η ηΓ Γ) (hQ : E.LocalsCallsAll ι η Q path) (hp : ∀ x ∈ path, x.interpret ι η = true) :
    Expr.MathMeaningAtInK K Obs cons ι ts η Q B (.local i) q rows Δ C Γ Φ R p E path ηΓ := by
  intro _ g a ε o ha hg hc ho _ _
  obtain ⟨⟨t, ht⟩, hm⟩ := ReflectChecker.local_mathValue hK hS hl hr hD hctx hη hΦ g a ε ha hg hc
  exact (Expr.reflectCases?_local_value hη hL hQ hp ht ho).mono fun v hv => hv ▸ hm

/-- 開いた経路の検査器でも、局所の参照の段は成り立つ。 -/
example {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}
    {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {i : Nat} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hL : E.MathLocals ι η ηΓ Γ) (hQ : E.LocalsCallsAll ι η Q path) (hp : ∀ x ∈ path, x.interpret ι η = true) :
    Expr.MathMeaningAtInK CheckOpen.reflectChecker Obs cons ι ts η Q B (.local i) q rows Δ C Γ Φ R p E path ηΓ :=
  Expr.MathMeaningAtInK.local CheckOpen.reflectChecker_mathLayerSpec CheckOpen.reflectChecker_coreSpec
    CheckOpen.reflectChecker_leafSpec hr hD hctx hη hΦ hL hQ hp

/-- 層の規則の事実を満たす検査器では、ブロックの写しの場合の列の意味は、層を外した案内で成り立てば全ての案内で成り立つ
（`Block.reflectCases?_mathMeaning_of_peeled` の検査器の版）。 -/
theorem Block.reflectCases?_mathMeaning_of_peeledK {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}
    {cons : ConName → Option ConDecl} {Q : CallCond}
    {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred} {b : Block} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path' : List Nat}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hread : Block.ReflectReadsPeeled B b)
    (hnode : ∀ (g : Check.Guide) (a : Ty) (ε : Eff) (o : ReflectSlotOut), g.reflectPeel = g →
      a.Support (· ∈ q.formation.atoms) → g.Support q.formation.atoms →
      K.checkBlockAt q rows Δ C Γ Φ R p path' b a ε g = true → b.reflectCases? B E path g = some o →
      o.ObligationsAll Obs → b.reflectCoveredWith q g = true →
      ReflectCasesMeaning ι η Q (MathMeaning cons ι ηΓ (a.subst ts [])) o.cases) :
    (g : Check.Guide) → (a : Ty) → (ε : Eff) → (o : ReflectSlotOut) → a.Support (· ∈ q.formation.atoms) →
    g.Support q.formation.atoms → K.checkBlockAt q rows Δ C Γ Φ R p path' b a ε g = true →
    b.reflectCases? B E path g = some o → o.ObligationsAll Obs → b.reflectCoveredWith q g = true →
    ReflectCasesMeaning ι η Q (MathMeaning cons ι ηΓ (a.subst ts [])) o.cases
  | g, a, ε, o, ha, hg, hc, ho, hObs, hcvr => by
    rcases Check.Guide.reflectPeel_cases g with he | ⟨r, h, g', hr', hgeq, he⟩
    · exact hnode g a ε o he ha hg hc ho hObs hcvr
    · have ho' : b.reflectCases? B E path g' = some o := by
        rw [hread, he, ← hread] at ho
        exact ho
      rw [hgeq] at hc hg hcvr
      have hsup : h.Support q.formation.atoms ∧ g'.Support q.formation.atoms := by
        simp only [Check.Guide.Support, Check.GuidesSupport] at hg
        exact ⟨hg.1, hg.2.1⟩
      obtain ⟨hh, hg'⟩ := hsup
      rcases hr' with rfl | rfl | rfl
      · rw [hS.layer_mismatch.2.2] at hc
        cases hc
      · rw [hS.layer_mismatch.2.1] at hc
        cases hc
      · obtain ⟨hc', hs⟩ := hK.blockSub hc
        simp only [Check.subtype, hr] at hs
        have htr := LeCertificate.checkAs_math_transfer_subst hD (hh.ty 0) ha (hh.le 0) hs hη hΦ
        exact (Block.reflectCases?_mathMeaning_of_peeledK hK hS hr hD hη hΦ hread hnode g' (h.ty 0) (h.eff 0) o
          (hh.ty 0) hg' hc' ho' hObs (by rwa [Block.reflectCoveredWith_sub] at hcvr)).mono htr
termination_by g => sizeOf g
decreasing_by
  all_goals simp_wf
  all_goals subst hgeq
  all_goals (try simp)
  all_goals (try omega)

/-- ブロックの最後の式（検査器の版）: 式の言明から、ブロックの言明を得る（`Block.MathMeaningAtIn.last` の検査器の版）。 -/
theorem Block.MathMeaningAtInK.last {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}
    {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {e : Expr} {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx}
    {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} (hr : q.reading = .math)
    (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ih : Expr.MathMeaningAtInK K Obs cons ι ts η Q B e q rows Δ C Γ Φ R p E path ηΓ) :
    Block.MathMeaningAtInK K Obs cons ι ts η Q B (.last e) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Block.reflectCases?_mathMeaning_of_peeledK hK hS hr hD hη hΦ (Block.reflectReadsPeeled_last B e) ?_
  intro g a ε o hp ha hg hc ho hObs hcvr
  unfold Block.reflectCases? at ho
  obtain ⟨gs, hgs, hx⟩ := Option.bind_eq_some_iff.mp ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
  · rw [hp] at hu
    subst hu
    rw [hS.unknown.2] at hc
    cases hc
  · rw [hp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    match gs, hl with
    | [ge], _ =>
      have hg' : ge.Support q.formation.atoms := by
        simp only [Check.Guide.Support, Check.GuidesSupport] at hg
        exact hg.2.1
      exact ih (Check.child path' 0) ge a ε o ha hg' (hS.last_inv (h := hh) (ge := ge) hc) hx hObs
        (by reflect_cov_child)

/-- 式のブロック（検査器の版）: ブロックの言明から、式の言明を得る（`Expr.MathMeaningAtIn.block` の検査器の版）。 -/
theorem Expr.MathMeaningAtInK.block {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}
    {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {b : Block} {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx}
    {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} (hr : q.reading = .math)
    (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ih : Block.MathMeaningAtInK K Obs cons ι ts η Q B b q rows Δ C Γ Φ R p E path ηΓ) :
    Expr.MathMeaningAtInK K Obs cons ι ts η Q B (.block b) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeledK hK hS hr hD hη hΦ (Expr.reflectReadsPeeled_block B b)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hp ha hg hc ho hObs hcvr
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, hx⟩ := Option.bind_eq_some_iff.mp ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
  · rw [hp] at hu
    subst hu
    rw [hS.unknown.1] at hc
    cases hc
  · rw [hp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    match gs, hl with
    | [gb], _ =>
      have hg' : gb.Support q.formation.atoms := by
        simp only [Check.Guide.Support, Check.GuidesSupport] at hg
        exact hg.2.1
      exact ih (Check.child path' 0) gb a ε o ha hg' (hS.blockE_inv (h := hh) (gb := gb) hc) hx hObs
        (by reflect_cov_child)

/-- 否定（検査器の版）: 子の式の言明から、式の言明を得る（`Expr.MathMeaningAtIn.not` の検査器の版）。 -/
theorem Expr.MathMeaningAtInK.not {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    (hC : K.ControlSpec) {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}
    {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {x : Expr} {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx}
    {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} (hr : q.reading = .math)
    (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ih : Expr.MathMeaningAtInK K Obs cons ι ts η Q B x q rows Δ C Γ Φ R .other E path ηΓ) :
    Expr.MathMeaningAtInK K Obs cons ι ts η Q B (.not x) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeledK hK hS hr hD hη hΦ (Expr.reflectReadsPeeled_not B x)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hp ha hg hc ho hObs hcvr
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨ox, hox, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨px, hpx, rfl⟩ := Option.map_eq_some_iff.mp ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
  · rw [hp] at hu
    subst hu
    rw [hS.unknown.1] at hc
    cases hc
  · rw [hp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    match gs, hl with
    | [ge], _ =>
      obtain ⟨hba, hcx⟩ := hC.not_inv (p := p) (hh := hh) (ge := ge) hc
      have hs : hh.Support q.formation.atoms ∧ ge.Support q.formation.atoms := by
        simp only [Check.Guide.Support, Check.GuidesSupport] at hg
        exact ⟨hg.1, hg.2.1⟩
      have hba := (CheckCompare.rawTyEq_spec (by simp [Ty.Support]) ha).mp hba
      subst hba
      have hm := ih (Check.child path' 0) ge (hh.ty 0) ε ox (hs.1.ty 0) hs.2 hcx hox
        (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
      exact reflectNotCases_meaning hm hpx (MathMeaning.boolean_value _)

/-- 戻る式（検査器の版）: 末尾の位置で、子の式の言明から、式の言明を得る（`Expr.MathMeaningAtIn.returnE` の検査器の版）。 -/
theorem Expr.MathMeaningAtInK.returnE {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    (hC : K.ControlSpec) {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}
    {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {t : Ty} {x : Expr} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} (hr : q.reading = .math)
    (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hR : ∀ r, R = some r → r.Support (· ∈ q.formation.atoms))
    (ih : Expr.MathMeaningAtInK K Obs cons ι ts η Q B x q rows Δ C Γ Φ R .tail E path ηΓ) :
    Expr.MathMeaningAtInK K Obs cons ι ts η Q B (.returnE t x) q rows Δ C Γ Φ R .tail E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeledK hK hS hr hD hη hΦ (Expr.reflectReadsPeeled_returnE B t x)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hp ha hg hc ho hObs hcvr
  obtain ⟨gs, hgs, hx⟩ := Expr.reflectCases?_returnE ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
  · rw [hp] at hu
    subst hu
    rw [hS.unknown.1] at hc
    cases hc
  · rw [hp] at hn
    subst hn
    match gs, hl with
    | [ge], _ =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      obtain ⟨r', rfl, hra, hcx⟩ := hC.return_inv hr' hc
      have hra := (CheckCompare.rawTyEq_spec (hR r' rfl) ha).mp hra
      subst hra
      have hg' : ge.Support q.formation.atoms := by
        simp only [Check.Guide.Support, Check.GuidesSupport] at hg
        exact hg.2.1
      exact ih (Check.child path' 0) ge r' ε o ha hg' hcx hx hObs
        (by rcases hr' with rfl | rfl <;> reflect_cov_child)

/-- 真偽値の文字の式の数学の読みの検査が通れば、真偽値の観測は検査の型の数学の意味を満たす
（`Check.checkExprAt_boolLit_mathValue` の検査器の版）。 -/
theorem ReflectChecker.boolLit_mathValue {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    (hl : K.LeafSpec) {ι : SymbolModel} {ts : List Ty}
    {cons : ConName → Option ConDecl} {b : Bool} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    {path' : List Nat} (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    (g : Check.Guide) → (a : Ty) → (ε : Eff) → a.Support (· ∈ q.formation.atoms) →
    g.Support q.formation.atoms →
    K.checkExprAt q rows Δ C Γ Φ R p path' (.literal (.boolean b)) a ε g = true →
    MathMeaning cons ι ηΓ (a.subst ts []) (some (.boolean b))
  | g, a, ε, ha, hg, hc => by
    rcases Check.Guide.reflectPeel_cases g with he | ⟨r, h, g', hr', hgeq, he⟩
    · rw [hl.boolLit_inv ha he hc]
      exact MathMeaning.boolean_value b
    · rw [hgeq] at hc hg
      have hsup : h.Support q.formation.atoms ∧ g'.Support q.formation.atoms := by
        simp only [Check.Guide.Support, Check.GuidesSupport] at hg
        exact ⟨hg.1, hg.2.1⟩
      obtain ⟨hh, hg'⟩ := hsup
      rcases hr' with rfl | rfl | rfl
      · obtain ⟨v, t, hv, ht, rfl, hc', hpf⟩ := hK.refine ha hh hc
        have hv' : v = .const (.boolean b) := by simpa [Expr.valueOf?, Literal.toConst] using hv.symm
        subst hv'
        have ht' : t = .boolean b := by simpa [Val.toTerm?] using ht.symm
        subst ht'
        have ih := ReflectChecker.boolLit_mathValue hK hS hl hr hD hη hΦ g' (h.ty 0) ε (hh.ty 0) hg' hc'
        rw [hr] at hpf
        have hgoal := LogicCertificate.checkAt_math_holds_subst hpf hη hΦ
        rw [Pred.interpret_open] at hgoal
        simp only [Term.interpret] at hgoal
        exact MathMeaning.subst_refined_iff.mpr ⟨ih, (Pred.interpret_conjuncts _ _).mp hgoal⟩
      · obtain ⟨hc', hs⟩ := hK.sub hc
        simp only [Check.subtype, hr] at hs
        have htr := LeCertificate.checkAs_math_transfer_subst hD (hh.ty 0) ha (hh.le 0) hs hη hΦ
        exact htr _ (ReflectChecker.boolLit_mathValue hK hS hl hr hD hη hΦ g' (h.ty 0) (h.eff 0) (hh.ty 0) hg' hc')
      · rw [hS.layer_mismatch.1] at hc
        cases hc
termination_by g => sizeOf g
decreasing_by
  all_goals simp_wf
  all_goals subst hgeq
  all_goals (try simp)
  all_goals (try omega)

private theorem guideSupport_single_ctlK {s : List Atom} {r : Check.Rule} {h : Check.Hints} {g' : Check.Guide}
    (hs : (Check.Guide.node r h [g']).Support s) : h.Support s ∧ g'.Support s := by
  simp only [Check.Guide.Support, Check.GuidesSupport] at hs
  exact ⟨hs.1, hs.2.1⟩

private theorem guideSupport_single_ctlPK {s : List Atom} {r : Check.Rule} {h : Check.Hints} {g' : Check.Guide}
    (hs : (Check.Guide.node r h [g']).Support s) : g'.Support s := by
  simp only [Check.Guide.Support, Check.GuidesSupport] at hs
  exact hs.2.1

private theorem guideSupport_hints_ctlK {s : List Atom} {r : Check.Rule} {h : Check.Hints} {g' : Check.Guide}
    (hs : (Check.Guide.node r h [g']).Support s) : h.Support s := by
  simp only [Check.Guide.Support, Check.GuidesSupport] at hs
  exact hs.1

private theorem guideSupport_pair_bindK {s : List Atom} {r : Check.Rule} {h : Check.Hints} {g1 g2 : Check.Guide}
    (hs : (Check.Guide.node r h [g1, g2]).Support s) : h.Support s ∧ g1.Support s ∧ g2.Support s := by
  simp only [Check.Guide.Support, Check.GuidesSupport] at hs
  exact ⟨hs.1, hs.2.1, hs.2.2.1⟩

/-- 定数の式（`E_Const`）: 局所を全て隠した文脈と事実の無い前提で検査した本体の言明から、式の言明を得る。検査の型は注釈の
型であり、写しの場合の列は本体の列である（`Expr.MathMeaningAtIn.constE` の検査器の版）。 -/
theorem Expr.MathMeaningAtInK.constE {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    (hC : K.ControlSpec) {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}
    {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {t : Ty} {body : Expr} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ht : t.Support (· ∈ q.formation.atoms))
    (ihb : ∀ path₀ : List Nat, Expr.MathMeaningAtInK K Obs cons ι ts η Q B body (q.forConstant path₀) rows [] C
      (Γ.map fun _ => none) [] R .other E path ηΓ) :
    Expr.MathMeaningAtInK K Obs cons ι ts η Q B (.constE t body) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeledK hK hS hr hD hη hΦ (Expr.reflectReadsPeeled_constE B t body)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨ob, hob, ho⟩ := Option.bind_eq_some_iff.mp ho
  split at ho
  · cases ho
    rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
    · rw [hgp] at hu
      subst hu
      rw [hS.unknown.1] at hc
      cases hc
    · rw [hgp] at hn
      subst hn
      simp only [List.mem_singleton] at hr'
      subst hr'
      match gs, hl with
      | [gb], _ =>
        obtain ⟨hta, hcb⟩ := hC.const_inv (Δ := Δ) (Φ := Φ) (p := p) (hh := hh) (gb := gb) hc
        have hta := (CheckCompare.rawTyEq_spec ht ha).mp hta
        subst hta
        exact ihb path' (Check.child path' 0) gb t Eff.empty o ht (guideSupport_single_ctlPK hg) hcb hob hObs
          (by rw [Expr.reflectCoveredWith_forConstant]; reflect_cov_child)
  · cases ho

/-- 束縛（`B_Bind`）: 束縛する式の言明と、束縛する値の場合ごとの続きの言明から、ブロックの言明を得る。続きは、型を足した
文脈・値の項を自己に置いた局所の環境・積んだ局所の列・場合の guard を足した経路で読む。続きの意味は、自己を置いた環境の
持ち上げた型の意味であり、`MathMeaning.unshift_withSelf` でもとの環境の型の意味へ戻す（`Block.MathMeaningAtIn.bind` の検査器の版）。 -/
theorem Block.MathMeaningAtInK.bind {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    (hBk : K.BlockSpec) {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}
    {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {k : BindKind} {t : Ty} {e : Expr} {rest : Block} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hL : E.MathLocals ι η ηΓ Γ) (hQ : E.LocalsCallsAll ι η Q path) (hp : ∀ x ∈ path, x.interpret ι η = true)
    (ht : t.Support (· ∈ q.formation.atoms))
    (ihe : Expr.MathMeaningAtInK K Obs cons ι ts η Q B e q rows Δ C Γ Φ R .other E path ηΓ)
    (ihr : ∀ (te : Option Term) (path₁ : List Pred),
      ObservationEnvModel.MathCtxSubst cons ι ts (ηΓ.withSelf (te.bind (Term.interpret ι η))) (Γ.extend t) →
      (∀ x ∈ Φ.map Pred.lift, x.interpret ι (ηΓ.withSelf (te.bind (Term.interpret ι η))) = true) →
      (E.push te t).MathLocals ι η (ηΓ.withSelf (te.bind (Term.interpret ι η))) (Γ.extend t) →
      (E.push te t).LocalsCallsAll ι η Q path₁ → (∀ x ∈ path₁, x.interpret ι η = true) →
      Block.MathMeaningAtInK K Obs cons ι ts η Q B rest q rows (localExtend 1 Δ) C (Γ.extend t) (Φ.map Pred.lift)
        (R.map (Ty.shiftV 1 0)) p (E.push te t) path₁ (ηΓ.withSelf (te.bind (Term.interpret ι η)))) :
    Block.MathMeaningAtInK K Obs cons ι ts η Q B (.bind k t e rest) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Block.reflectCases?_mathMeaning_of_peeledK hK hS hr hD hη hΦ (Block.reflectReadsPeeled_bind B k t e rest) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  unfold Block.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨oe, hoe, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨rs, hrs, rfl⟩ := Option.map_eq_some_iff.mp ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
  · rw [hgp] at hu
    subst hu
    rw [hS.unknown.2] at hc
    cases hc
  · rw [hgp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    match gs, hl with
    | [ge, gr], _ =>
      obtain ⟨hce, hcr⟩ := hBk.bind_inv (n := k) (hh := hh) (ge := ge) (gr := gr) hc
      obtain ⟨_, hge, hgr⟩ := guideSupport_pair_bindK hg
      have hme := ihe (Check.child path' 0) ge t ε oe ht hge hce hoe (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
      refine reflectGuardedMapM_meaning
        (F := fun c => rest.reflectCases? B (E.push c.2.1 t) (reflectPathWith path c.1) gr) hrs hme.2.1 ?_
      intro c hcm
      refine ⟨(hme.1 c hcm).1, fun o' ho' hcg => ?_⟩
      have hmv := hme.2.2 c hcm hcg
      have hm := ihr c.2.1 (reflectPathWith path c.1) (hη.extend hmv)
        (fun x hx => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
          rw [Pred.interpret_lift_withSelf]
          exact hΦ y hy)
        (hL.push c.2.1 t) (hQ.push (fun hg t' ht' => (hme.1 c hcm).2 hg t' ht'))
        (reflectPathWith_of_interpret hp hcg) (Check.child path' 1) gr (a.shiftV 1 0) (ε.shiftV 1 0) o'
        ((Ty.support_shiftV_iff _ _ _ _).mpr ha) hgr hcr ho'
        (hObs.of_sub fun _ hm => List.mem_append_right _ (reflectGuardedMapM_obligations_of_mem hrs hcm ho' hm)) (by reflect_cov_child)
      exact hm.mono fun v hv => MathMeaning.unshift_withSelf_subst hη.1 hv

/-- 値を捨てる文（`B_Discard`）: 捨てる式が写せ、続きの言明があれば、ブロックの言明を得る（場合の列は続きの列）（`Block.MathMeaningAtIn.discard` の検査器の版）。 -/
theorem Block.MathMeaningAtInK.discard {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    (hBk : K.BlockSpec) {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}
    {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {e : Expr} {rest : Block} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ihr : Block.MathMeaningAtInK K Obs cons ι ts η Q B rest q rows Δ C Γ Φ R p E path ηΓ) :
    Block.MathMeaningAtInK K Obs cons ι ts η Q B (.discard e rest) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Block.reflectCases?_mathMeaning_of_peeledK hK hS hr hD hη hΦ (Block.reflectReadsPeeled_discard B e rest) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  unfold Block.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨oe, hoe, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨orr, hor, rfl⟩ := Option.map_eq_some_iff.mp ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
  · rw [hgp] at hu
    subst hu
    rw [hS.unknown.2] at hc
    cases hc
  · rw [hgp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    match gs, hl with
    | [ge, gr], _ =>
      obtain ⟨_, hcr⟩ := hBk.discard_inv (e := e) (hh := hh) (ge := ge) (gr := gr) hc
      obtain ⟨_, _, hgr⟩ := guideSupport_pair_bindK hg
      exact ihr (Check.child path' 1) gr a ε orr ha hgr hcr hor (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)

/-- 空のブロック（`B_Empty`）: 検査の型は unit であり、場合の列は unit の値の一つの場合である（`Block.MathMeaningAtIn.empty` の検査器の版）。 -/
theorem Block.MathMeaningAtInK.empty {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    (hBk : K.BlockSpec) {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}
    {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    Block.MathMeaningAtInK K Obs cons ι ts η Q B .empty q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Block.reflectCases?_mathMeaning_of_peeledK hK hS hr hD hη hΦ (Block.reflectReadsPeeled_empty B) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  unfold Block.reflectCases? at ho
  obtain ⟨gs, hgs, rfl⟩ := Option.map_eq_some_iff.mp ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
  · rw [hgp] at hu
    subst hu
    rw [hS.unknown.2] at hc
    cases hc
  · rw [hgp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    match gs, hl with
    | [], _ =>
      have hua := (CheckCompare.rawTyEq_spec (by simp [Ty.Support]) ha).mp
        (hBk.empty_inv (Δ := Δ) (C := C) (Γ := Γ) (Φ := Φ) (R := R) (p := p) (path := path') (hh := hh) hc)
      subst hua
      refine ⟨fun c hc => ?_, ⟨_, List.mem_singleton_self _, rfl⟩, fun c hc _ => ?_⟩
      · simp only [List.mem_singleton] at hc
        subst hc
        exact ⟨trivial, fun _ t ht => by simp only [Option.some.injEq] at ht; subst ht; simp [Term.CallsAll]⟩
      · simp only [List.mem_singleton] at hc
        subst hc
        simpa [Term.interpret] using (MathMeaning.unit_value (cons := cons) (ι := ι) (ts := ts) (ηΓ := ηΓ))

/-- 束縛で終わるブロック（`B_LastBind`）: 束縛する式の言明から、ブロックの言明を得る（検査の型は unit）（`Block.MathMeaningAtIn.lastBind` の検査器の版）。 -/
theorem Block.MathMeaningAtInK.lastBind {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    (hBk : K.BlockSpec) {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}
    {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {k : BindKind} {t : Ty} {e : Expr} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ht : t.Support (· ∈ q.formation.atoms))
    (ihe : Expr.MathMeaningAtInK K Obs cons ι ts η Q B e q rows Δ C Γ Φ R .other E path ηΓ) :
    Block.MathMeaningAtInK K Obs cons ι ts η Q B (.lastBind k t e) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Block.reflectCases?_mathMeaning_of_peeledK hK hS hr hD hη hΦ (Block.reflectReadsPeeled_lastBind B k t e) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  unfold Block.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨oe, hoe, rfl⟩ := Option.map_eq_some_iff.mp ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
  · rw [hgp] at hu
    subst hu
    rw [hS.unknown.2] at hc
    cases hc
  · rw [hgp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    match gs, hl with
    | [ge], _ =>
      obtain ⟨hua, hce⟩ := hBk.lastBind_inv (Δ := Δ) (C := C) (Γ := Γ) (Φ := Φ) (R := R) (n := k) (p := p) (hh := hh) (ge := ge) hc
      have hua := (CheckCompare.rawTyEq_spec (by simp [Ty.Support]) ha).mp hua
      subst hua
      exact reflectUnitCases_meaning (ihe (Check.child path' 0) ge t ε oe ht (guideSupport_single_ctlPK hg) hce hoe
        (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child))

/-- 値を捨てて終わるブロック（`B_LastDiscard`）: 捨てる式の言明から、ブロックの言明を得る（検査の型は unit）（`Block.MathMeaningAtIn.lastDiscard` の検査器の版）。 -/
theorem Block.MathMeaningAtInK.lastDiscard {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    (hBk : K.BlockSpec) {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}
    {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {e : Expr} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ihe : Expr.MathMeaningAtInK K Obs cons ι ts η Q B e q rows Δ C Γ Φ R .other E path ηΓ) :
    Block.MathMeaningAtInK K Obs cons ι ts η Q B (.lastDiscard e) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Block.reflectCases?_mathMeaning_of_peeledK hK hS hr hD hη hΦ (Block.reflectReadsPeeled_lastDiscard B e) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  unfold Block.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨oe, hoe, rfl⟩ := Option.map_eq_some_iff.mp ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
  · rw [hgp] at hu
    subst hu
    rw [hS.unknown.2] at hc
    cases hc
  · rw [hgp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    match gs, hl with
    | [ge], _ =>
      obtain ⟨hua, hce⟩ := hBk.lastDiscard_inv (Δ := Δ) (C := C) (Γ := Γ) (Φ := Φ) (R := R) (e := e) (p := p) (hh := hh) (ge := ge) hc
      have hua := (CheckCompare.rawTyEq_spec (by simp [Ty.Support]) ha).mp hua
      subst hua
      have hs := guideSupport_single_ctlPK hg
      exact reflectUnitCases_meaning (ihe (Check.child path' 0) ge (hh.ty 0) ε oe ((guideSupport_hints_ctlK hg).ty 0) hs hce hoe
        (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child))

/-- 条件分岐の規則の数学の読みの事実: 条件分岐（`E_If`）の成功は、二つの枝の事実が、条件の真偽を足した文脈の事実から
導かれることを含む。続きの条件分岐（`E_ElseIf`）と一つの枝の条件分岐（`E_IfOnly`・`E_IfOnlyFacts`）は、検査の成功の
各項（子の検査、事実の導出、検査の型の比べ）である。 -/
structure ReflectChecker.MathCondSpec (K : ReflectChecker) : Prop where
  ite : ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred}
    {R : Option Ty} {p : Position} {path : List Nat} {c : Expr} {yes no : Block} {a : Ty} {ε : Eff} {hh : Check.Hints}
    {gc gy gn : Check.Guide},
    K.checkExprAt q rows Δ C Γ Φ R p path (.ite c yes no) a ε (.node .E_If hh [gc, gy, gn]) = true →
    Check.factsEntailedAt (Γ.extend (hh.ty 0)) q.proofSteps
        ((Γ.extend (hh.ty 0)).factsWith q.reading ++ boolCond (.var 0) true :: Φ.map Pred.lift)
        ((hh.factsAt 0).map (Pred.shiftV 1 0)) (hh.proofsAt 0) = true ∧
      Check.factsEntailedAt (Γ.extend (hh.ty 0)) q.proofSteps
        ((Γ.extend (hh.ty 0)).factsWith q.reading ++ boolCond (.var 0) false :: Φ.map Pred.lift)
        ((hh.factsAt 1).map (Pred.shiftV 1 0)) (hh.proofsAt 1) = true
  elseIf : ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred}
    {R : Option Ty} {p : Position} {path : List Nat} {c : Expr} {yes : Block} {no : Expr} {a : Ty} {ε : Eff} {hh : Check.Hints}
    {gc gy gn : Check.Guide},
    K.checkExprAt q rows Δ C Γ Φ R p path (.elseIf c yes no) a ε (.node .E_ElseIf hh [gc, gy, gn]) = true →
    K.checkExprAt q rows Δ C Γ Φ R .other (Check.child path 0) c (hh.ty 0) ε gc = true ∧
      Check.factsEntailedAt (Γ.extend (hh.ty 0)) q.proofSteps
        ((Γ.extend (hh.ty 0)).factsWith q.reading ++ boolCond (.var 0) true :: Φ.map Pred.lift)
        ((hh.factsAt 0).map (Pred.shiftV 1 0)) (hh.proofsAt 0) = true ∧
      Check.factsEntailedAt (Γ.extend (hh.ty 0)) q.proofSteps
        ((Γ.extend (hh.ty 0)).factsWith q.reading ++ boolCond (.var 0) false :: Φ.map Pred.lift)
        ((hh.factsAt 1).map (Pred.shiftV 1 0)) (hh.proofsAt 1) = true ∧
      K.checkBlockAt q rows Δ C Γ (hh.factsAt 0) R p (Check.child path 1) yes a ε gy = true ∧
      K.checkExprAt q rows Δ C Γ (hh.factsAt 1) R p (Check.child path 2) no a ε gn = true
  ifOnly : ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred}
    {R : Option Ty} {p : Position} {path : List Nat} {c : Expr} {yes : Block} {a : Ty} {ε : Eff} {hh : Check.Hints} {gc gy : Check.Guide},
    K.checkExprAt q rows Δ C Γ Φ R p path (.ifOnly c yes) a ε (.node .E_IfOnly hh [gc, gy]) = true →
    CheckCompare.rawTyEq q.formation.atoms (.base .unit) a = true ∧
      K.checkExprAt q rows Δ C Γ Φ R .other (Check.child path 0) c (hh.ty 0) ε gc = true ∧
      Check.factsEntailedAt (Γ.extend (hh.ty 0)) q.proofSteps
        ((Γ.extend (hh.ty 0)).factsWith q.reading ++ boolCond (.var 0) true :: Φ.map Pred.lift)
        ((hh.factsAt 0).map (Pred.shiftV 1 0)) (hh.proofsAt 0) = true ∧
      K.checkBlockAt q rows Δ C Γ (hh.factsAt 0) R p (Check.child path 1) yes (.base .unit) ε gy = true
  ifOnlyFacts : ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred}
    {R : Option Ty} {p : Position} {path : List Nat} {c : Expr} {yes : Block} {a : Ty} {ε : Eff} {hh : Check.Hints} {gc gy : Check.Guide},
    K.checkExprAt q rows Δ C Γ Φ R p path (.ifOnly c yes) a ε (.node .E_IfOnlyFacts hh [gc, gy]) = true →
    CheckCompare.rawTyEq q.formation.atoms (Ty.refined (.base .unit) ((hh.pred 0).shiftV 1 0)) a = true ∧
      K.checkExprAt q rows Δ C Γ Φ R .other (Check.child path 0) c (hh.ty 0) ε gc = true ∧
      Check.factsEntailedAt (Γ.extend (hh.ty 0)) q.proofSteps
        ((Γ.extend (hh.ty 0)).factsWith q.reading ++ boolCond (.var 0) true :: Φ.map Pred.lift)
        ((hh.factsAt 0).map (Pred.shiftV 1 0)) (hh.proofsAt 0) = true ∧
      Check.factsEntailedAt (Γ.extend (hh.ty 0)) q.proofSteps
        ((Γ.extend (hh.ty 0)).factsWith q.reading ++ boolCond (.var 0) false :: Φ.map Pred.lift)
        ((hh.factsAt 1).map (Pred.shiftV 1 0)) (hh.proofsAt 1) = true ∧
      Check.factsEntailedAt Γ q.proofSteps (Γ.factsWith q.reading ++ hh.factsAt 1) [hh.pred 0] (hh.proofsAt 2) = true ∧
      K.checkBlockAt q rows Δ C Γ (hh.factsAt 0) R p (Check.child path 1) yes
        (Ty.refined (.base .unit) ((hh.pred 0).shiftV 1 0)) ε gy = true

/-- 閉じた経路の検査器は、条件分岐の規則の数学の読みの事実を満たす。 -/
theorem Check.reflectChecker_mathCondSpec : Check.reflectChecker.MathCondSpec where
  ite := by
    intro q rows Δ C Γ Φ R p path c yes no a ε hh gc gy gn hc
    change Check.checkExprAt q rows Δ C Γ Φ R p path (.ite c yes no) a ε (.node .E_If hh [gc, gy, gn]) = true at hc
    rw [Check.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true, Check.allChecks] at hc
    exact ⟨hc.2.2.2.2.1, hc.2.2.2.2.2.1⟩
  elseIf := by
    intro q rows Δ C Γ Φ R p path c yes no a ε hh gc gy gn hc
    change Check.checkExprAt q rows Δ C Γ Φ R p path (.elseIf c yes no) a ε (.node .E_ElseIf hh [gc, gy, gn]) = true at hc
    rw [Check.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true, Check.allChecks] at hc
    obtain ⟨_, hcc, _, _, hfy, hfn, hyc, hnc, _⟩ := hc
    exact ⟨hcc, hfy, hfn, hyc, hnc⟩
  ifOnly := by
    intro q rows Δ C Γ Φ R p path c yes a ε hh gc gy hc
    change Check.checkExprAt q rows Δ C Γ Φ R p path (.ifOnly c yes) a ε (.node .E_IfOnly hh [gc, gy]) = true at hc
    rw [Check.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true, Check.allChecks] at hc
    obtain ⟨_, hua, hcc, _, _, hfy, hyc, _⟩ := hc
    exact ⟨hua, hcc, hfy, hyc⟩
  ifOnlyFacts := by
    intro q rows Δ C Γ Φ R p path c yes a ε hh gc gy hc
    change Check.checkExprAt q rows Δ C Γ Φ R p path (.ifOnly c yes) a ε (.node .E_IfOnlyFacts hh [gc, gy]) = true at hc
    rw [Check.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true, Check.allChecks] at hc
    obtain ⟨_, hba, hcc, _, _, hfy, hfn, hfu, _, hyc, _⟩ := hc
    exact ⟨hba, hcc, hfy, hfn, hfu, hyc⟩

/-- 開いた経路の検査器は、条件分岐の規則の数学の読みの事実を満たす。 -/
theorem CheckOpen.reflectChecker_mathCondSpec : CheckOpen.reflectChecker.MathCondSpec where
  ite := by
    intro q rows Δ C Γ Φ R p path c yes no a ε hh gc gy gn hc
    change CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.ite c yes no) a ε (.node .E_If hh [gc, gy, gn]) = true at hc
    rw [CheckOpen.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true, Check.allChecks] at hc
    exact ⟨hc.2.2.2.2.1, hc.2.2.2.2.2.1⟩
  elseIf := by
    intro q rows Δ C Γ Φ R p path c yes no a ε hh gc gy gn hc
    change CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.elseIf c yes no) a ε (.node .E_ElseIf hh [gc, gy, gn]) = true at hc
    rw [CheckOpen.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true, Check.allChecks] at hc
    obtain ⟨_, hcc, _, _, hfy, hfn, hyc, hnc, _⟩ := hc
    exact ⟨hcc, hfy, hfn, hyc, hnc⟩
  ifOnly := by
    intro q rows Δ C Γ Φ R p path c yes a ε hh gc gy hc
    change CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.ifOnly c yes) a ε (.node .E_IfOnly hh [gc, gy]) = true at hc
    rw [CheckOpen.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true, Check.allChecks] at hc
    obtain ⟨_, hua, hcc, _, _, hfy, hyc, _⟩ := hc
    exact ⟨hua, hcc, hfy, hyc⟩
  ifOnlyFacts := by
    intro q rows Δ C Γ Φ R p path c yes a ε hh gc gy hc
    change CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.ifOnly c yes) a ε (.node .E_IfOnlyFacts hh [gc, gy]) = true at hc
    rw [CheckOpen.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true, Check.allChecks] at hc
    obtain ⟨_, hba, hcc, _, _, hfy, hfn, hfu, _, hyc, _⟩ := hc
    exact ⟨hba, hcc, hfy, hfn, hfu, hyc⟩

/-- 条件分岐（`E_If`）: 条件の式の言明と、事実が成り立つ全ての文脈と、条件が全て真の全ての経路での二つの枝のブロックの言明から、式の言明を得る。
枝の事実は、条件の写しの意味と、検査器が真の条件（偽の条件）の下で検査した事実の導出から得る（`cond_true_facts`・`cond_false_facts`）（`Expr.MathMeaningAtIn.ite` の検査器の版）。 -/
theorem Expr.MathMeaningAtInK.ite {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    (hC : K.ControlSpec) (hM : K.MathCondSpec) {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty}
    {Obs : MetricObligation → Prop} {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {c : Expr} {yes no : Block} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hpa : ∀ x ∈ path, x.interpret ι η = true)
    (ihc : Expr.MathMeaningAtInK K Obs cons ι ts η Q B c q rows Δ C Γ Φ R .other E path ηΓ)
    (ihy : ∀ (Φ' : List Pred) (path₁ : List Pred), (∀ x ∈ Φ', x.interpret ι ηΓ = true) →
      (∀ x ∈ path₁, x.interpret ι η = true) →
      Block.MathMeaningAtInK K Obs cons ι ts η Q B yes q rows Δ C Γ Φ' R p E path₁ ηΓ)
    (ihn : ∀ (Φ' : List Pred) (path₁ : List Pred), (∀ x ∈ Φ', x.interpret ι ηΓ = true) →
      (∀ x ∈ path₁, x.interpret ι η = true) →
      Block.MathMeaningAtInK K Obs cons ι ts η Q B no q rows Δ C Γ Φ' R p E path₁ ηΓ) :
    Expr.MathMeaningAtInK K Obs cons ι ts η Q B (.ite c yes no) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeledK hK hS hr hD hη hΦ (Expr.reflectReadsPeeled_ite B c yes no)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hp ha hg hc ho hObs hcvr
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨oc, hoc, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨pc, hpc, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨oy, hoy, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨on, hon, rfl⟩ := Option.map_eq_some_iff.mp ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
  · rw [hp] at hu
    subst hu
    rw [hS.unknown.1] at hc
    cases hc
  · rw [hp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    match gs, hl with
    | [gc, gy, gn], _ =>
      obtain ⟨hfy, hfn⟩ := hM.ite (hh := hh) (gc := gc) (gy := gy) (gn := gn) hc
      rw [hr] at hfy hfn
      obtain ⟨hcc, hyc, hnc⟩ := hC.ite_inv (hh := hh) (gc := gc) (gy := gy) (gn := gn) hc
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      obtain ⟨hhs, hgc, hgy, hgn, _⟩ := hg
      have hmc := ihc (Check.child path' 0) gc (hh.ty 0) ε oc (hhs.ty 0) hgc hcc hoc (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
      have hyF := cond_true_facts hmc hpc hη hΦ hfy
      have hnF := cond_false_facts hmc hpc hη hΦ hfn
      exact reflectIte_meaning hmc.1 hpc
        (fun hpt => ihy _ _ (hyF hpt) (reflectPathWith_of_interpret hpa hpt) (Check.child path' 1) gy a ε oy ha
          hgy hyc hoy (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child))
        (fun hnt => ihn _ _ (hnF hnt) (reflectPathWith_of_interpret hpa hnt) (Check.child path' 2) gn a ε on ha
          hgn hnc hon (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child))

/-- 続きの条件分岐（`E_ElseIf`）: 条件の式の言明と、事実が成り立つ全ての文脈と、条件が全て真の全ての経路での真の枝のブロックと偽の枝の式の言明
から、式の言明を得る（`Expr.MathMeaningAtIn.ite` と同じ形）（`Expr.MathMeaningAtIn.elseIf` の検査器の版）。 -/
theorem Expr.MathMeaningAtInK.elseIf {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    (hM : K.MathCondSpec) {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty}
    {Obs : MetricObligation → Prop} {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {c : Expr} {yes : Block} {no : Expr} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hpa : ∀ x ∈ path, x.interpret ι η = true)
    (ihc : Expr.MathMeaningAtInK K Obs cons ι ts η Q B c q rows Δ C Γ Φ R .other E path ηΓ)
    (ihy : ∀ (Φ' : List Pred) (path₁ : List Pred), (∀ x ∈ Φ', x.interpret ι ηΓ = true) →
      (∀ x ∈ path₁, x.interpret ι η = true) →
      Block.MathMeaningAtInK K Obs cons ι ts η Q B yes q rows Δ C Γ Φ' R p E path₁ ηΓ)
    (ihn : ∀ (Φ' : List Pred) (path₁ : List Pred), (∀ x ∈ Φ', x.interpret ι ηΓ = true) →
      (∀ x ∈ path₁, x.interpret ι η = true) →
      Expr.MathMeaningAtInK K Obs cons ι ts η Q B no q rows Δ C Γ Φ' R p E path₁ ηΓ) :
    Expr.MathMeaningAtInK K Obs cons ι ts η Q B (.elseIf c yes no) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeledK hK hS hr hD hη hΦ (Expr.reflectReadsPeeled_elseIf B c yes no)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨oc, hoc, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨pc, hpc, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨oy, hoy, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨on, hon, rfl⟩ := Option.map_eq_some_iff.mp ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
  · rw [hgp] at hu
    subst hu
    rw [hS.unknown.1] at hc
    cases hc
  · rw [hgp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    match gs, hl with
    | [gc, gy, gn], _ =>
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      obtain ⟨hhs, hgc, hgy, hgn, _⟩ := hg
      obtain ⟨hcc, hfy, hfn, hyc, hnc⟩ := hM.elseIf (hh := hh) (gc := gc) (gy := gy) (gn := gn) hc
      rw [hr] at hfy hfn
      have hmc := ihc (Check.child path' 0) gc (hh.ty 0) ε oc (hhs.ty 0) hgc hcc hoc (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
      exact reflectIte_meaning hmc.1 hpc
        (fun hpt => ihy _ _ (cond_true_facts hmc hpc hη hΦ hfy hpt) (reflectPathWith_of_interpret hpa hpt)
          (Check.child path' 1) gy a ε oy ha hgy hyc hoy (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child))
        (fun hnt => ihn _ _ (cond_false_facts hmc hpc hη hΦ hfn hnt) (reflectPathWith_of_interpret hpa hnt)
          (Check.child path' 2) gn a ε on ha hgn hnc hon (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child))

/-- 一つの枝の条件分岐（`E_IfOnly`・`E_IfOnlyFacts`）: 条件の式の言明と、事実が成り立つ全ての文脈と、条件が全て真の全ての経路での枝のブロックの
言明から、式の言明を得る。検査の型は unit か、偽の条件の事実から導いた述語の篩を付けた unit である（`Expr.MathMeaningAtIn.ifOnly` の検査器の版）。 -/
theorem Expr.MathMeaningAtInK.ifOnly {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    (hM : K.MathCondSpec) {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty}
    {Obs : MetricObligation → Prop} {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {c : Expr} {yes : Block} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hpa : ∀ x ∈ path, x.interpret ι η = true)
    (ihc : Expr.MathMeaningAtInK K Obs cons ι ts η Q B c q rows Δ C Γ Φ R .other E path ηΓ)
    (ihy : ∀ (Φ' : List Pred) (path₁ : List Pred), (∀ x ∈ Φ', x.interpret ι ηΓ = true) →
      (∀ x ∈ path₁, x.interpret ι η = true) →
      Block.MathMeaningAtInK K Obs cons ι ts η Q B yes q rows Δ C Γ Φ' R p E path₁ ηΓ) :
    Expr.MathMeaningAtInK K Obs cons ι ts η Q B (.ifOnly c yes) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeledK hK hS hr hD hη hΦ (Expr.reflectReadsPeeled_ifOnly B c yes)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨oc, hoc, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨pc, hpc, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨oy, hoy, rfl⟩ := Option.map_eq_some_iff.mp ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
  · rw [hgp] at hu
    subst hu
    rw [hS.unknown.1] at hc
    cases hc
  · rw [hgp] at hn
    subst hn
    match gs, hl with
    | [gc, gy], _ =>
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      obtain ⟨hhs, hgc, hgy, _⟩ := hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl
      · obtain ⟨hua, hcc, hfy, hyc⟩ := hM.ifOnly (hh := hh) (gc := gc) (gy := gy) hc
        rw [hr] at hfy
        have hua := (CheckCompare.rawTyEq_spec (by simp [Ty.Support]) ha).mp hua
        subst hua
        have hmc := ihc (Check.child path' 0) gc (hh.ty 0) ε oc (hhs.ty 0) hgc hcc hoc (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
        exact reflectIfOnly_meaning hmc.1 hpc
          (fun hpt => ihy _ _ (cond_true_facts hmc hpc hη hΦ hfy hpt) (reflectPathWith_of_interpret hpa hpt)
            (Check.child path' 1) gy _ ε oy ha hgy hyc hoy (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child))
          (fun _ => MathMeaning.unit_value)
      · obtain ⟨hba, hcc, hfy, hfn, hfu, hyc⟩ := hM.ifOnlyFacts (hh := hh) (gc := gc) (gy := gy) hc
        rw [hr] at hfy hfn hfu
        have hba := (CheckCompare.rawTyEq_spec (by simp [Ty.Support]) ha).mp hba
        subst hba
        have hmc := ihc (Check.child path' 0) gc (hh.ty 0) ε oc (hhs.ty 0) hgc hcc hoc (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
        refine reflectIfOnly_meaning hmc.1 hpc
          (fun hpt => ihy _ _ (cond_true_facts hmc hpc hη hΦ hfy hpt) (reflectPathWith_of_interpret hpa hpt)
            (Check.child path' 1) gy _ ε oy ha hgy hyc hoy (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child))
          (fun hnt => ?_)
        have hfnF := cond_false_facts hmc hpc hη hΦ hfn hnt
        have hu0 := Check.factsEntailedAt_math_holds hfu hη hfnF (hh.pred 0) List.mem_cons_self
        refine MathMeaning.subst_refined_iff.mpr ⟨MathMeaning.unit_value, (Pred.interpret_conjuncts _ _).mp ?_⟩
        rw [Pred.interpret_shiftV_one_withSelf]
        exact hu0

/-- 文の列の規則の数学の読みの事実: 文の列（`B_Seq`）の成功は、続きが同じ事実で検査されることを含み、事実を足す文の列
（`B_SeqFacts`）の成功は、先の式が事実の述語の篩を付けた unit で検査され、続きがその述語を足した事実で検査されることを
含む。 -/
structure ReflectChecker.MathSeqSpec (K : ReflectChecker) : Prop where
  seq : ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred}
    {R : Option Ty} {p : Position} {path : List Nat} {e : Expr} {rest : Block} {a : Ty} {ε : Eff} {hh : Check.Hints}
    {ge gr : Check.Guide},
    K.checkBlockAt q rows Δ C Γ Φ R p path (.seq e rest) a ε (.node .B_Seq hh [ge, gr]) = true →
    K.checkBlockAt q rows Δ C Γ Φ R p (Check.child path 1) rest a ε gr = true
  seqFacts : ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred}
    {R : Option Ty} {p : Position} {path : List Nat} {e : Expr} {rest : Block} {a : Ty} {ε : Eff} {hh : Check.Hints}
    {ge gr : Check.Guide},
    K.checkBlockAt q rows Δ C Γ Φ R p path (.seq e rest) a ε (.node .B_SeqFacts hh [ge, gr]) = true →
    K.checkExprAt q rows Δ C Γ Φ R .other (Check.child path 0) e (.refined (.base .unit) ((hh.pred 0).shiftV 1 0)) ε ge
        = true ∧
      K.checkBlockAt q rows Δ C Γ (Φ ++ [hh.pred 0]) R p (Check.child path 1) rest a ε gr = true

/-- 閉じた経路の検査器は、文の列の規則の数学の読みの事実を満たす。 -/
theorem Check.reflectChecker_mathSeqSpec : Check.reflectChecker.MathSeqSpec where
  seq := by
    intro q rows Δ C Γ Φ R p path e rest a ε hh ge gr hc
    change Check.checkBlockAt q rows Δ C Γ Φ R p path (.seq e rest) a ε (.node .B_Seq hh [ge, gr]) = true at hc
    rw [Check.checkBlockAt.eq_def] at hc
    simp only [Bool.and_eq_true, Check.allChecks] at hc
    obtain ⟨_, _, _, hcr, _⟩ := hc
    exact hcr
  seqFacts := by
    intro q rows Δ C Γ Φ R p path e rest a ε hh ge gr hc
    change Check.checkBlockAt q rows Δ C Γ Φ R p path (.seq e rest) a ε (.node .B_SeqFacts hh [ge, gr]) = true at hc
    rw [Check.checkBlockAt.eq_def] at hc
    simp only [Bool.and_eq_true, Check.allChecks] at hc
    obtain ⟨_, hce, _, hcr, _⟩ := hc
    exact ⟨hce, hcr⟩

/-- 開いた経路の検査器は、文の列の規則の数学の読みの事実を満たす。 -/
theorem CheckOpen.reflectChecker_mathSeqSpec : CheckOpen.reflectChecker.MathSeqSpec where
  seq := by
    intro q rows Δ C Γ Φ R p path e rest a ε hh ge gr hc
    change CheckOpen.checkBlockAt q rows Δ C Γ Φ R p path (.seq e rest) a ε (.node .B_Seq hh [ge, gr]) = true at hc
    rw [CheckOpen.checkBlockAt.eq_def] at hc
    simp only [Bool.and_eq_true, Check.allChecks] at hc
    obtain ⟨_, _, _, hcr, _⟩ := hc
    exact hcr
  seqFacts := by
    intro q rows Δ C Γ Φ R p path e rest a ε hh ge gr hc
    change CheckOpen.checkBlockAt q rows Δ C Γ Φ R p path (.seq e rest) a ε (.node .B_SeqFacts hh [ge, gr]) = true at hc
    rw [CheckOpen.checkBlockAt.eq_def] at hc
    simp only [Bool.and_eq_true, Check.allChecks] at hc
    obtain ⟨_, hce, _, hcr, _⟩ := hc
    exact ⟨hce, hcr⟩

/-- 文の列（`B_Seq`・`B_SeqFacts`）: 先の式の言明と、事実が成り立つ全ての事実の列での続きの言明から、ブロックの言明を得る。
`B_SeqFacts` では、先の式は事実の述語の篩を付けた unit で検査され、続きはその述語を足した事実で検査される。述語は、先の式の
guard が真の場合の値の篩から局所の環境で成り立つ（`Block.MathMeaningAtIn.seq` の検査器の版）。 -/
theorem Block.MathMeaningAtInK.seq {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    (hM : K.MathSeqSpec) {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty}
    {Obs : MetricObligation → Prop} {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {e : Expr} {rest : Block} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ihe : Expr.MathMeaningAtInK K Obs cons ι ts η Q B e q rows Δ C Γ Φ R .other E path ηΓ)
    (ihr : ∀ Φ' : List Pred, (∀ x ∈ Φ', x.interpret ι ηΓ = true) →
      Block.MathMeaningAtInK K Obs cons ι ts η Q B rest q rows Δ C Γ Φ' R p E path ηΓ) :
    Block.MathMeaningAtInK K Obs cons ι ts η Q B (.seq e rest) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Block.reflectCases?_mathMeaning_of_peeledK hK hS hr hD hη hΦ (Block.reflectReadsPeeled_seq B e rest) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  unfold Block.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨oe, hoe, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨orr, hor, rfl⟩ := Option.map_eq_some_iff.mp ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
  · rw [hgp] at hu
    subst hu
    rw [hS.unknown.2] at hc
    cases hc
  · rw [hgp] at hn
    subst hn
    match gs, hl with
    | [ge, gr], _ =>
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      obtain ⟨hhs, hge, hgr, _⟩ := hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl
      · have hcr := hM.seq (hh := hh) (ge := ge) (gr := gr) hc
        exact ihr Φ hΦ (Check.child path' 1) gr a ε orr ha hgr hcr hor (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
      · obtain ⟨hce, hcr⟩ := hM.seqFacts (hh := hh) (ge := ge) (gr := gr) hc
        have hme := ihe (Check.child path' 0) ge _ ε oe (by simp [Ty.Support]) hge hce hoe (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
        obtain ⟨c, hcm, hcg⟩ := hme.2.1
        have hm := MathMeaning.subst_refined_iff.mp (hme.2.2 c hcm hcg)
        have hpred : (hh.pred 0).interpret ι ηΓ = true := by
          have h1 := (Pred.interpret_conjuncts _ _).mpr hm.2
          rwa [Pred.interpret_shiftV_one_withSelf] at h1
        refine ihr _ (fun x hx => ?_) (Check.child path' 1) gr a ε orr ha hgr hcr hor (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
        rcases List.mem_append.mp hx with hx | hx
        · exact hΦ x hx
        · simp only [List.mem_singleton] at hx
          subst hx
          exact hpred

/-- 短絡の演算の規則の数学の読みの事実: 短絡の連言（`E_And`）と選言（`E_Or`）の成功の各項（子の検査、右の式の事実の導出、
検査の型の比べ）。案内の子が二つの形と三つの形（右の式と偽の文字・真の文字を検査の型で検査する形）がある。 -/
structure ReflectChecker.MathShortSpec (K : ReflectChecker) : Prop where
  and2 : ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred}
    {R : Option Ty} {p : Position} {path : List Nat} {l r : Expr} {a : Ty} {ε : Eff} {hh : Check.Hints} {gl gr : Check.Guide},
    K.checkExprAt q rows Δ C Γ Φ R p path (.and l r) a ε (.node .E_And hh [gl, gr]) = true →
    CheckCompare.rawTyEq q.formation.atoms (.base .boolean) a = true ∧
      K.checkExprAt q rows Δ C Γ Φ R .other (Check.child path 0) l (hh.ty 0) ε gl = true ∧
      Check.factsEntailedAt (Γ.extend (hh.ty 0)) q.proofSteps
        ((Γ.extend (hh.ty 0)).factsWith q.reading ++ boolCond (.var 0) true :: Φ.map Pred.lift)
        ((hh.factsAt 0).map (Pred.shiftV 1 0)) (hh.proofsAt 0) = true ∧
      K.checkExprAt q rows Δ C Γ (hh.factsAt 0) R p (Check.child path 1) r (.base .boolean) ε gr = true
  and3 : ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred}
    {R : Option Ty} {p : Position} {path : List Nat} {l r : Expr} {a : Ty} {ε : Eff} {hh : Check.Hints} {gl gr gf : Check.Guide},
    K.checkExprAt q rows Δ C Γ Φ R p path (.and l r) a ε (.node .E_And hh [gl, gr, gf]) = true →
    K.checkExprAt q rows Δ C Γ Φ R .other (Check.child path 0) l (hh.ty 0) ε gl = true ∧
      Check.factsEntailedAt (Γ.extend (hh.ty 0)) q.proofSteps
        ((Γ.extend (hh.ty 0)).factsWith q.reading ++ boolCond (.var 0) true :: Φ.map Pred.lift)
        ((hh.factsAt 0).map (Pred.shiftV 1 0)) (hh.proofsAt 0) = true ∧
      K.checkExprAt q rows Δ C Γ (hh.factsAt 0) R p (Check.child path 1) r a ε gr = true ∧
      K.checkExprAt q rows Δ C Γ Φ R p (Check.child path 2) (.literal (.boolean false)) a ε gf = true
  or2 : ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred}
    {R : Option Ty} {p : Position} {path : List Nat} {l r : Expr} {a : Ty} {ε : Eff} {hh : Check.Hints} {gl gr : Check.Guide},
    K.checkExprAt q rows Δ C Γ Φ R p path (.or l r) a ε (.node .E_Or hh [gl, gr]) = true →
    CheckCompare.rawTyEq q.formation.atoms (.base .boolean) a = true ∧
      K.checkExprAt q rows Δ C Γ Φ R .other (Check.child path 0) l (hh.ty 0) ε gl = true ∧
      Check.factsEntailedAt (Γ.extend (hh.ty 0)) q.proofSteps
        ((Γ.extend (hh.ty 0)).factsWith q.reading ++ boolCond (.var 0) false :: Φ.map Pred.lift)
        ((hh.factsAt 0).map (Pred.shiftV 1 0)) (hh.proofsAt 0) = true ∧
      K.checkExprAt q rows Δ C Γ (hh.factsAt 0) R p (Check.child path 1) r (.base .boolean) ε gr = true
  or3 : ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred}
    {R : Option Ty} {p : Position} {path : List Nat} {l r : Expr} {a : Ty} {ε : Eff} {hh : Check.Hints} {gl gr gt : Check.Guide},
    K.checkExprAt q rows Δ C Γ Φ R p path (.or l r) a ε (.node .E_Or hh [gl, gr, gt]) = true →
    K.checkExprAt q rows Δ C Γ Φ R .other (Check.child path 0) l (hh.ty 0) ε gl = true ∧
      Check.factsEntailedAt (Γ.extend (hh.ty 0)) q.proofSteps
        ((Γ.extend (hh.ty 0)).factsWith q.reading ++ boolCond (.var 0) false :: Φ.map Pred.lift)
        ((hh.factsAt 0).map (Pred.shiftV 1 0)) (hh.proofsAt 0) = true ∧
      K.checkExprAt q rows Δ C Γ (hh.factsAt 0) R p (Check.child path 1) r a ε gr = true ∧
      K.checkExprAt q rows Δ C Γ Φ R p (Check.child path 2) (.literal (.boolean true)) a ε gt = true

/-- 閉じた経路の検査器は、短絡の演算の規則の数学の読みの事実を満たす。 -/
theorem Check.reflectChecker_mathShortSpec : Check.reflectChecker.MathShortSpec where
  and2 := by
    intro q rows Δ C Γ Φ R p path l r a ε hh gl gr hc
    change Check.checkExprAt q rows Δ C Γ Φ R p path (.and l r) a ε (.node .E_And hh [gl, gr]) = true at hc
    rw [Check.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true, Check.allChecks] at hc
    obtain ⟨_, hba, hcl, _, _, hfy, hcr, _⟩ := hc
    exact ⟨hba, hcl, hfy, hcr⟩
  and3 := by
    intro q rows Δ C Γ Φ R p path l r a ε hh gl gr gf hc
    change Check.checkExprAt q rows Δ C Γ Φ R p path (.and l r) a ε (.node .E_And hh [gl, gr, gf]) = true at hc
    rw [Check.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true, Check.allChecks] at hc
    obtain ⟨_, hcl, _, _, hfy, hcr, hcf, _⟩ := hc
    exact ⟨hcl, hfy, hcr, hcf⟩
  or2 := by
    intro q rows Δ C Γ Φ R p path l r a ε hh gl gr hc
    change Check.checkExprAt q rows Δ C Γ Φ R p path (.or l r) a ε (.node .E_Or hh [gl, gr]) = true at hc
    rw [Check.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true, Check.allChecks] at hc
    obtain ⟨_, hba, hcl, _, _, hfn, hcr, _⟩ := hc
    exact ⟨hba, hcl, hfn, hcr⟩
  or3 := by
    intro q rows Δ C Γ Φ R p path l r a ε hh gl gr gt hc
    change Check.checkExprAt q rows Δ C Γ Φ R p path (.or l r) a ε (.node .E_Or hh [gl, gr, gt]) = true at hc
    rw [Check.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true, Check.allChecks] at hc
    obtain ⟨_, hcl, _, _, hfn, hcr, hct, _⟩ := hc
    exact ⟨hcl, hfn, hcr, hct⟩

/-- 開いた経路の検査器は、短絡の演算の規則の数学の読みの事実を満たす。 -/
theorem CheckOpen.reflectChecker_mathShortSpec : CheckOpen.reflectChecker.MathShortSpec where
  and2 := by
    intro q rows Δ C Γ Φ R p path l r a ε hh gl gr hc
    change CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.and l r) a ε (.node .E_And hh [gl, gr]) = true at hc
    rw [CheckOpen.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true, Check.allChecks] at hc
    obtain ⟨_, hba, hcl, _, _, hfy, hcr, _⟩ := hc
    exact ⟨hba, hcl, hfy, hcr⟩
  and3 := by
    intro q rows Δ C Γ Φ R p path l r a ε hh gl gr gf hc
    change CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.and l r) a ε (.node .E_And hh [gl, gr, gf]) = true at hc
    rw [CheckOpen.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true, Check.allChecks] at hc
    obtain ⟨_, hcl, _, _, hfy, hcr, hcf, _⟩ := hc
    exact ⟨hcl, hfy, hcr, hcf⟩
  or2 := by
    intro q rows Δ C Γ Φ R p path l r a ε hh gl gr hc
    change CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.or l r) a ε (.node .E_Or hh [gl, gr]) = true at hc
    rw [CheckOpen.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true, Check.allChecks] at hc
    obtain ⟨_, hba, hcl, _, _, hfn, hcr, _⟩ := hc
    exact ⟨hba, hcl, hfn, hcr⟩
  or3 := by
    intro q rows Δ C Γ Φ R p path l r a ε hh gl gr gt hc
    change CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.or l r) a ε (.node .E_Or hh [gl, gr, gt]) = true at hc
    rw [CheckOpen.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true, Check.allChecks] at hc
    obtain ⟨_, hcl, _, _, hfn, hcr, hct, _⟩ := hc
    exact ⟨hcl, hfn, hcr, hct⟩

/-- 短絡の連言（`E_And`）: 左の式の言明と、事実が成り立つ全ての文脈と、条件が全て真の全ての経路での右の式の言明から、式の言明を得る。案内の子が
二つの形では検査の型は真偽値である。三つの形では、右の式と偽の文字が検査の型で検査され、連言の値が偽の場合は偽の文字の
検査（`Check.checkExprAt_boolLit_mathValue`）から、真の場合は右の場合の列の真の場合から意味を得る（`Expr.MathMeaningAtIn.and` の検査器の版）。 -/
theorem Expr.MathMeaningAtInK.and {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    (hl0 : K.LeafSpec) (hM : K.MathShortSpec) {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty}
    {Obs : MetricObligation → Prop} {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {l r : Expr} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hpa : ∀ x ∈ path, x.interpret ι η = true)
    (ihl : Expr.MathMeaningAtInK K Obs cons ι ts η Q B l q rows Δ C Γ Φ R .other E path ηΓ)
    (ihr : ∀ (Φ' : List Pred) (path₁ : List Pred), (∀ x ∈ Φ', x.interpret ι ηΓ = true) →
      (∀ x ∈ path₁, x.interpret ι η = true) →
      Expr.MathMeaningAtInK K Obs cons ι ts η Q B r q rows Δ C Γ Φ' R p E path₁ ηΓ) :
    Expr.MathMeaningAtInK K Obs cons ι ts η Q B (.and l r) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeledK hK hS hr hD hη hΦ (Expr.reflectReadsPeeled_and B l r)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hp ha hg hc ho hObs hcvr
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨ol, hol, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨pl, hpl, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨orr, hor, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨pr, hpr, rfl⟩ := Option.map_eq_some_iff.mp ho
  have hgs' : ∃ n, g.reflectChildren [.E_And] n = some gs := by
    cases h2 : g.reflectChildren [.E_And] 2 with
    | none => rw [h2] at hgs; exact ⟨3, by simpa using hgs⟩
    | some gs2 =>
      rw [h2] at hgs
      simp only [Option.orElse_some, Option.some.injEq] at hgs
      subst hgs
      exact ⟨2, h2⟩
  obtain ⟨n, hgs⟩ := hgs'
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨rl, hh, hr', hn, hl⟩
  · rw [hp] at hu
    subst hu
    rw [hS.unknown.1] at hc
    cases hc
  · rw [hp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    match gs, hl with
    | [gl, gr], _ =>
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      obtain ⟨hhs, hgl, hgr, _⟩ := hg
      obtain ⟨hba, hcl, hfy, hcr⟩ := hM.and2 (hh := hh) (gl := gl) (gr := gr) hc
      rw [hr] at hfy
      have hba := (CheckCompare.rawTyEq_spec (by simp [Ty.Support]) ha).mp hba
      subst hba
      have hml := ihl (Check.child path' 0) gl (hh.ty 0) ε ol (hhs.ty 0) hgl hcl hol
        (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
      have hmr := fun hpt => ihr _ _ (cond_true_facts hml hpl hη hΦ hfy hpt)
        (reflectPathWith_of_interpret hpa hpt) (Check.child path' 1) gr
        (.base .boolean) ε orr (by simp [Ty.Support]) hgr hcr hor (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
      exact reflectPredCases_truth_meaning (reflectAndCases_callsAll hml.1 hpl (fun h => (hmr h).1) hpr)
        (MathMeaning.boolean_value _)
    | [gl, gr, gf], _ =>
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      obtain ⟨hhs, hgl, hgr, hgf, _⟩ := hg
      obtain ⟨hcl, hfy, hcr, hcf⟩ := hM.and3 (hh := hh) (gl := gl) (gr := gr) (gf := gf) hc
      rw [hr] at hfy
      have hml := ihl (Check.child path' 0) gl (hh.ty 0) ε ol (hhs.ty 0) hgl hcl hol
        (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
      have hmr := fun hpt => ihr _ _ (cond_true_facts hml hpl hη hΦ hfy hpt)
        (reflectPathWith_of_interpret hpa hpt) (Check.child path' 1) gr
        a ε orr ha hgr hcr hor (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
      have hfalse := ReflectChecker.boolLit_mathValue hK hS hl0 hr hD hη hΦ gf a ε ha hgf hcf
      refine reflectPredCases_truth_meaning (reflectAndCases_callsAll hml.1 hpl (fun h => (hmr h).1) hpr) ?_
      simp only [Pred.interpret]
      cases hpt : pl.interpret ι η
      · simpa using hfalse
      · cases hpr' : pr.interpret ι η
        · simpa using hfalse
        · obtain ⟨c, hcm, hcg, hcv⟩ := (reflectCasesPred?_interpret hpr).mp hpr'
          have hm := (hmr hpt).2.2 c hcm hcg
          rw [hcv] at hm
          simpa using hm

/-- 真偽値の文字の式の検査が通れば、検査の型の sort は真偽値である（`Check.checkExprAt_boolLit_sort` の検査器の版）。 -/
theorem ReflectChecker.boolLit_sort {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    (hl : K.LeafSpec) {b : Bool} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    {path' : List Nat} :
    (g : Check.Guide) → (a : Ty) → (ε : Eff) → a.Support (· ∈ q.formation.atoms) →
    g.Support q.formation.atoms →
    K.checkExprAt q rows Δ C Γ Φ R p path' (.literal (.boolean b)) a ε g = true →
    a.sort? = some .boolean
  | g, a, ε, ha, hg, hc => by
    rcases Check.Guide.reflectPeel_cases g with he | ⟨r, h, g', hr', hgeq, he⟩
    · rw [hl.boolLit_inv ha he hc]
      rfl
    · rw [hgeq] at hc hg
      have hsup : h.Support q.formation.atoms ∧ g'.Support q.formation.atoms := by
        simp only [Check.Guide.Support, Check.GuidesSupport] at hg
        exact ⟨hg.1, hg.2.1⟩
      obtain ⟨hh, hg'⟩ := hsup
      rcases hr' with rfl | rfl | rfl
      · obtain ⟨_, _, _, _, rfl, hc', _⟩ := hK.refine ha hh hc
        exact ReflectChecker.boolLit_sort hK hS hl g' (h.ty 0) ε (hh.ty 0) hg' hc'
      · obtain ⟨hc', hs⟩ := hK.sub hc
        simp only [Check.subtype] at hs
        have hle := CheckSubtyping.LeCertificate.checkAs_sound (hh.ty 0) ha (hh.le 0) hs
        exact hle.sort_target (ReflectChecker.boolLit_sort hK hS hl g' (h.ty 0) (h.eff 0) (hh.ty 0) hg' hc')
          (fun k => by simp)
      · rw [hS.layer_mismatch.1] at hc
        cases hc
termination_by g => sizeOf g
decreasing_by
  all_goals simp_wf
  all_goals subst hgeq
  all_goals (try simp)
  all_goals (try omega)

/-- 短絡の選言（`E_Or`）: 左の式の言明と、事実が成り立つ全ての文脈と、条件が全て真の全ての経路での右の式の言明から、式の言明を得る。案内の子が
二つの形では検査の型は真偽値である。三つの形では、右の式と真の文字が検査の型で検査され、選言の値が真の場合は真の文字の
検査から、偽の場合は右の場合の列の guard が真の場合の値から意味を得る。その値が偽であることは、検査の型の sort が真偽値で
あること（`Check.checkExprAt_boolLit_sort`）から出る（`Expr.MathMeaningAtIn.or` の検査器の版）。 -/
theorem Expr.MathMeaningAtInK.or {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    (hl0 : K.LeafSpec) (hM : K.MathShortSpec) {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty}
    {Obs : MetricObligation → Prop} {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {l r : Expr} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hpa : ∀ x ∈ path, x.interpret ι η = true)
    (ihl : Expr.MathMeaningAtInK K Obs cons ι ts η Q B l q rows Δ C Γ Φ R .other E path ηΓ)
    (ihr : ∀ (Φ' : List Pred) (path₁ : List Pred), (∀ x ∈ Φ', x.interpret ι ηΓ = true) →
      (∀ x ∈ path₁, x.interpret ι η = true) →
      Expr.MathMeaningAtInK K Obs cons ι ts η Q B r q rows Δ C Γ Φ' R p E path₁ ηΓ) :
    Expr.MathMeaningAtInK K Obs cons ι ts η Q B (.or l r) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeledK hK hS hr hD hη hΦ (Expr.reflectReadsPeeled_or B l r)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hp ha hg hc ho hObs hcvr
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨ol, hol, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨pl, hpl, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨orr, hor, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨pr, hpr, rfl⟩ := Option.map_eq_some_iff.mp ho
  have hgs' : ∃ n, g.reflectChildren [.E_Or] n = some gs := by
    cases h2 : g.reflectChildren [.E_Or] 2 with
    | none => rw [h2] at hgs; exact ⟨3, by simpa using hgs⟩
    | some gs2 =>
      rw [h2] at hgs
      simp only [Option.orElse_some, Option.some.injEq] at hgs
      subst hgs
      exact ⟨2, h2⟩
  obtain ⟨n, hgs⟩ := hgs'
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨rl, hh, hr', hn, hl⟩
  · rw [hp] at hu
    subst hu
    rw [hS.unknown.1] at hc
    cases hc
  · rw [hp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    match gs, hl with
    | [gl, gr], _ =>
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      obtain ⟨hhs, hgl, hgr, _⟩ := hg
      obtain ⟨hba, hcl, hfn, hcr⟩ := hM.or2 (hh := hh) (gl := gl) (gr := gr) hc
      rw [hr] at hfn
      have hba := (CheckCompare.rawTyEq_spec (by simp [Ty.Support]) ha).mp hba
      subst hba
      have hml := ihl (Check.child path' 0) gl (hh.ty 0) ε ol (hhs.ty 0) hgl hcl hol
        (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
      have hmr := fun hnt => ihr _ _ (cond_false_facts hml hpl hη hΦ hfn hnt)
        (reflectPathWith_of_interpret hpa hnt) (Check.child path' 1) gr
        (.base .boolean) ε orr (by simp [Ty.Support]) hgr hcr hor (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
      exact reflectPredCases_truth_meaning (reflectOrCases_callsAll hml.1 hpl (fun h => (hmr h).1) hpr)
        (MathMeaning.boolean_value _)
    | [gl, gr, gt], _ =>
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      obtain ⟨hhs, hgl, hgr, hgt, _⟩ := hg
      obtain ⟨hcl, hfn, hcr, hct⟩ := hM.or3 (hh := hh) (gl := gl) (gr := gr) (gt := gt) hc
      rw [hr] at hfn
      have hml := ihl (Check.child path' 0) gl (hh.ty 0) ε ol (hhs.ty 0) hgl hcl hol
        (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
      have hmr := fun hnt => ihr _ _ (cond_false_facts hml hpl hη hΦ hfn hnt)
        (reflectPathWith_of_interpret hpa hnt) (Check.child path' 1) gr
        a ε orr ha hgr hcr hor (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
      have htrue := ReflectChecker.boolLit_mathValue hK hS hl0 hr hD hη hΦ gt a ε ha hgt hct
      have hsort := ReflectChecker.boolLit_sort hK hS hl0 gt a ε ha hgt hct
      refine reflectPredCases_truth_meaning (reflectOrCases_callsAll hml.1 hpl (fun h => (hmr h).1) hpr) ?_
      simp only [Pred.interpret]
      cases hpt : pl.interpret ι η
      · have hnt : (reflectNot pl).interpret ι η = true := by rw [reflectNot_interpret, hpt]; rfl
        cases hpr' : pr.interpret ι η
        · obtain ⟨c, hcm, hcg⟩ := (hmr hnt).2.1
          have hm := (hmr hnt).2.2 c hcm hcg
          have hne : c.2.1.bind (Term.interpret ι η) ≠ some (.boolean true) := by
            intro he
            have := (reflectCasesPred?_interpret hpr).mpr ⟨c, hcm, hcg, he⟩
            rw [hpr'] at this
            cases this
          obtain ⟨b, hb⟩ := MathMeaning.subst_boolean hsort hm
          rw [hb] at hm hne
          cases b
          · simpa using hm
          · exact absurd rfl hne
        · simpa using htrue
      · simpa using htrue

/-- 定数の葉の数学の読みの事実: 層を外した案内で定数の葉を検査に通せば、検査の型は葉の型である。 -/
def ReflectChecker.MathLeafSpec (K : ReflectChecker) : Prop :=
  ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {e : Expr} {a : Ty} {ε : Eff} {g : Check.Guide},
    e.reflectLeaf = true → g.reflectPeel = g → a.Support (· ∈ q.formation.atoms) →
    K.checkExprAt q rows Δ C Γ Φ R p path e a ε g = true → a = Expr.reflectLeafTy e

/-- 閉じた経路の検査器は、定数の葉の数学の読みの事実を満たす。 -/
theorem Check.reflectChecker_mathLeafSpec : Check.reflectChecker.MathLeafSpec :=
  fun hleaf hp ha hc => Check.checkExprAt_leaf_peeled_ty hleaf hp ha hc

set_option hygiene false in
local macro "leaf_ty_open_tac" : tactic => `(tactic| (
  cases g with
  | unknown => rw [CheckOpen.checkExprAt.eq_def] at hc; simp at hc
  | failure _ => rw [CheckOpen.checkExprAt.eq_def] at hc; simp at hc
  | node r hh cs =>
    rw [CheckOpen.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨_, hc'⟩ := hc
    cases r
    all_goals first | (simp at hc'; done) | (simp [dictValueSig] at hc'; done) | skip
    all_goals first
      | (match cs with
          | [] =>
            simp only [Bool.and_eq_true, Check.resultEq] at hc'
            first
              | exact ((CheckCompare.rawTyEq_spec (by first | exact Literal.toConst_type_support _ _ | simp [Ty.Support]) ha).mp hc'.1).symm
              | exact ((CheckCompare.rawTyEq_spec (by first | exact Literal.toConst_type_support _ _ | simp [Ty.Support]) ha).mp hc'.2.1).symm
          | _ :: _ => simp at hc')
      | (match cs with
          | [g'] =>
            exfalso
            simp only [Check.Guide.reflectPeel] at hp
            have h1 := Check.Guide.reflectPeel_sizeOf g'
            rw [hp] at h1
            simp only [Check.Guide.node.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec] at h1
            omega
          | [] => simp at hc'
          | _ :: _ :: _ => simp at hc')))

private theorem CheckOpen.checkExprAt_literal_peeled_ty {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {l : Literal} {a : Ty} {ε : Eff}
    {g : Check.Guide} (hp : g.reflectPeel = g) (ha : a.Support (· ∈ q.formation.atoms))
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.literal l) a ε g = true) : a = Expr.reflectLeafTy (.literal l) := by
  leaf_ty_open_tac

private theorem CheckOpen.checkExprAt_negInt_peeled_ty {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {n : _} {a : Ty} {ε : Eff}
    {g : Check.Guide} (hp : g.reflectPeel = g) (ha : a.Support (· ∈ q.formation.atoms))
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.negInt n) a ε g = true) : a = Expr.reflectLeafTy (.negInt n) := by
  leaf_ty_open_tac

private theorem CheckOpen.checkExprAt_negFloat_peeled_ty {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {n : _} {a : Ty} {ε : Eff}
    {g : Check.Guide} (hp : g.reflectPeel = g) (ha : a.Support (· ∈ q.formation.atoms))
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.negFloat n) a ε g = true) : a = Expr.reflectLeafTy (.negFloat n) := by
  leaf_ty_open_tac

private theorem CheckOpen.checkExprAt_negDecimal_peeled_ty {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {n m : _} {a : Ty} {ε : Eff}
    {g : Check.Guide} (hp : g.reflectPeel = g) (ha : a.Support (· ∈ q.formation.atoms))
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.negDecimal n m) a ε g = true) : a = Expr.reflectLeafTy (.negDecimal n m) := by
  leaf_ty_open_tac

private theorem CheckOpen.checkExprAt_negInteger8_peeled_ty {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {n : _} {a : Ty} {ε : Eff}
    {g : Check.Guide} (hp : g.reflectPeel = g) (ha : a.Support (· ∈ q.formation.atoms))
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.negInteger8 n) a ε g = true) : a = Expr.reflectLeafTy (.negInteger8 n) := by
  leaf_ty_open_tac

private theorem CheckOpen.checkExprAt_negInteger16_peeled_ty {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {n : _} {a : Ty} {ε : Eff}
    {g : Check.Guide} (hp : g.reflectPeel = g) (ha : a.Support (· ∈ q.formation.atoms))
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.negInteger16 n) a ε g = true) : a = Expr.reflectLeafTy (.negInteger16 n) := by
  leaf_ty_open_tac

private theorem CheckOpen.checkExprAt_negInteger32_peeled_ty {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {n : _} {a : Ty} {ε : Eff}
    {g : Check.Guide} (hp : g.reflectPeel = g) (ha : a.Support (· ∈ q.formation.atoms))
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.negInteger32 n) a ε g = true) : a = Expr.reflectLeafTy (.negInteger32 n) := by
  leaf_ty_open_tac

private theorem CheckOpen.checkExprAt_negFloat32_peeled_ty {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {n : _} {a : Ty} {ε : Eff}
    {g : Check.Guide} (hp : g.reflectPeel = g) (ha : a.Support (· ∈ q.formation.atoms))
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.negFloat32 n) a ε g = true) : a = Expr.reflectLeafTy (.negFloat32 n) := by
  leaf_ty_open_tac

private theorem CheckOpen.checkExprAt_unit_peeled_ty {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat}  {a : Ty} {ε : Eff}
    {g : Check.Guide} (hp : g.reflectPeel = g) (ha : a.Support (· ∈ q.formation.atoms))
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.unit) a ε g = true) : a = Expr.reflectLeafTy (.unit) := by
  leaf_ty_open_tac

/-- 開いた経路の検査器は、定数の葉の数学の読みの事実を満たす。 -/
theorem CheckOpen.reflectChecker_mathLeafSpec : CheckOpen.reflectChecker.MathLeafSpec := by
  intro q rows Δ C Γ Φ R p path e a ε g hleaf hp ha hc
  change CheckOpen.checkExprAt q rows Δ C Γ Φ R p path e a ε g = true at hc
  cases e <;> (try (simp [Expr.reflectLeaf] at hleaf; done))
  · exact CheckOpen.checkExprAt_literal_peeled_ty hp ha hc
  · exact CheckOpen.checkExprAt_negInt_peeled_ty hp ha hc
  · exact CheckOpen.checkExprAt_negFloat_peeled_ty hp ha hc
  · exact CheckOpen.checkExprAt_negDecimal_peeled_ty hp ha hc
  · exact CheckOpen.checkExprAt_negInteger8_peeled_ty hp ha hc
  · exact CheckOpen.checkExprAt_negInteger16_peeled_ty hp ha hc
  · exact CheckOpen.checkExprAt_negInteger32_peeled_ty hp ha hc
  · exact CheckOpen.checkExprAt_negFloat32_peeled_ty hp ha hc
  · exact CheckOpen.checkExprAt_unit_peeled_ty hp ha hc

/-- 定数の葉の式の検査が通れば、葉の値の項の解釈は検査の型の数学の意味を満たす（`Check.checkExprAt_leaf_mathValue` の
検査器の版）。 -/
theorem ReflectChecker.leaf_mathValue {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    (hl : K.MathLeafSpec) {ι : SymbolModel} {ts : List Ty}
    {cons : ConName → Option ConDecl} {e : Expr} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    {path' : List Nat} (hleaf : e.reflectLeaf = true) (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    {t : Term} (ht : e.valueOf?.bind Val.toTerm? = some t) :
    (g : Check.Guide) → (a : Ty) → (ε : Eff) → a.Support (· ∈ q.formation.atoms) →
    g.Support q.formation.atoms → K.checkExprAt q rows Δ C Γ Φ R p path' e a ε g = true →
    MathMeaning cons ι ηΓ (a.subst ts []) (t.interpret ι ηΓ)
  | g, a, ε, ha, hg, hc => by
    rcases Check.Guide.reflectPeel_cases g with he | ⟨r, h, g', hr', hgeq, he⟩
    · rw [hl hleaf he ha hc]
      rw [Expr.reflectLeafTy_subst]
      exact Expr.leaf_mathValue hleaf ht
    · rw [hgeq] at hc hg
      have hsup : h.Support q.formation.atoms ∧ g'.Support q.formation.atoms := by
        simp only [Check.Guide.Support, Check.GuidesSupport] at hg
        exact ⟨hg.1, hg.2.1⟩
      obtain ⟨hh, hg'⟩ := hsup
      rcases hr' with rfl | rfl | rfl
      · obtain ⟨v, t', hv, ht', rfl, hc', hpf⟩ := hK.refine ha hh hc
        have htt : t' = t := by
          have h2 : e.valueOf?.bind Val.toTerm? = some t' := by simp [hv, ht']
          rw [ht] at h2
          exact (Option.some.inj h2).symm
        subst htt
        have ih := ReflectChecker.leaf_mathValue hK hS hl hleaf hr hD hη hΦ ht g' (h.ty 0) ε (hh.ty 0) hg' hc'
        rw [hr] at hpf
        have hgoal := LogicCertificate.checkAt_math_holds_subst hpf hη hΦ
        rw [Pred.interpret_open] at hgoal
        exact MathMeaning.subst_refined_iff.mpr ⟨ih, (Pred.interpret_conjuncts _ _).mp hgoal⟩
      · obtain ⟨hc', hs⟩ := hK.sub hc
        simp only [Check.subtype, hr] at hs
        have htr := LeCertificate.checkAs_math_transfer_subst hD (hh.ty 0) ha (hh.le 0) hs hη hΦ
        exact htr _ (ReflectChecker.leaf_mathValue hK hS hl hleaf hr hD hη hΦ ht g' (h.ty 0) (h.eff 0) (hh.ty 0) hg' hc')
      · rw [hS.layer_mismatch.1] at hc
        cases hc
termination_by g => sizeOf g
decreasing_by
  all_goals simp_wf
  all_goals subst hgeq
  all_goals (try simp)
  all_goals (try omega)

/-- 定数の葉の式（文字・負の数の文字・`()`）: 検査が通り写しが作れれば、場合の列は検査の型の数学の意味を満たす（`Expr.MathMeaningAtIn.leaf` の検査器の版）。 -/
theorem Expr.MathMeaningAtInK.leaf {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    (hl : K.MathLeafSpec) {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty}
    {Obs : MetricObligation → Prop} {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {e : Expr} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (he : e.reflectLeaf = true) (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    Expr.MathMeaningAtInK K Obs cons ι ts η Q B e q rows Δ C Γ Φ R p E path ηΓ := by
  intro path' g a ε o ha hg hc ho _ _
  rw [Expr.reflectCases?_leaf he] at ho
  have hcalls := reflectTermOut?_leaf_callsAll (ι := ι) (η := η) (Q := Q) he ho
  unfold reflectTermOut? at ho
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp ho
  obtain ⟨t, hx1, ht, hb, henv⟩ := Expr.reflectValue?_leaf_term he hx
  have hm := ReflectChecker.leaf_mathValue hK hS hl he hr hD hη hΦ ht g a ε ha hg hc
  have hbool : (x.2 == ErasedTy.sort .boolean) = true → ∀ u, x.1 = some u →
      ∃ b, u.interpret ι η = some (.boolean b) := by
    intro hb' u hu
    rw [hx1] at hu
    cases hu
    obtain ⟨b, rfl⟩ := hb (by simpa using hb')
    exact ⟨b, rfl⟩
  have h := reflectTermCases_meaning (ι := ι) (η := η) (M := MathMeaning cons ι ηΓ (a.subst ts [])) (g := .truth) (x := x)
    (fun _ => ⟨by rw [hx1, Option.bind_some, henv ι η ηΓ]; exact hm, hbool⟩)
  exact ⟨hcalls, h.1 rfl, h.2⟩

/-- 引数の無い構成子の数学の読みの事実: 層を外した案内で引数の無い構成子を検査に通せば、構成子は宣言の表にあり、検査の型は
その data の型で、欄は無い。 -/
def ReflectChecker.MathNullConSpec (K : ReflectChecker) : Prop :=
  ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {c : ConName} {us : List Ty} {a : Ty} {ε : Eff} {g : Check.Guide},
    g.reflectPeel = g → a.Support (· ∈ q.formation.atoms) → Ty.SupportList (· ∈ q.formation.atoms) us →
    K.checkExprAt q rows Δ C Γ Φ R p path (.nullCon c us) a ε g = true →
    ∃ cd, q.D.cons c = some cd ∧ a = .data cd.data us ∧ us.length = cd.ntys ∧ cd.args = []

/-- 閉じた経路の検査器は、引数の無い構成子の数学の読みの事実を満たす。 -/
theorem Check.reflectChecker_mathNullConSpec : Check.reflectChecker.MathNullConSpec :=
  fun hp ha hus hc => Check.checkExprAt_nullCon_peeled_data hp ha hus hc

/-- 開いた経路の検査器は、引数の無い構成子の数学の読みの事実を満たす。 -/
theorem CheckOpen.reflectChecker_mathNullConSpec : CheckOpen.reflectChecker.MathNullConSpec := by
  intro q rows Δ C Γ Φ R p path c us a ε g hp ha hus hc
  change CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.nullCon c us) a ε g = true at hc
  cases g with
  | unknown => rw [CheckOpen.checkExprAt.eq_def] at hc; simp at hc
  | failure _ => rw [CheckOpen.checkExprAt.eq_def] at hc; simp at hc
  | node r hh cs =>
    rw [CheckOpen.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨_, hc'⟩ := hc
    cases r
    all_goals first | (simp at hc'; done) | (simp [dictValueSig] at hc'; done) | skip
    all_goals first
      | (match cs with
          | [] =>
            simp only at hc'
            split at hc'
            · rename_i cd hcd
              simp only [Check.allChecks, Bool.and_eq_true, Check.resultEq, decide_eq_true_eq] at hc'
              exact ⟨cd, hcd, ((CheckCompare.rawTyEq_spec (by simpa [Ty.Support] using hus) ha).mp hc'.1.1).symm,
                hc'.2.1.1, hc'.2.1.2⟩
            · simp at hc'
          | _ :: _ => simp at hc')
      | (match cs with
          | [g'] =>
            exfalso
            simp only [Check.Guide.reflectPeel] at hp
            have h1 := Check.Guide.reflectPeel_sizeOf g'
            rw [hp] at h1
            simp only [Check.Guide.node.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec] at h1
            omega
          | [] => simp at hc'
          | _ :: _ :: _ => simp at hc')

/-- 引数の無い構成子の式の検査が通れば、引数の無い構成子の値は、型引数を代入した検査の型の数学の意味を満たす
（`Check.checkExprAt_nullCon_mathValue` の検査器の版）。 -/
theorem ReflectChecker.nullCon_mathValue {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    (hN : K.MathNullConSpec) {ι : SymbolModel} {ts : List Ty}
    {cons : ConName → Option ConDecl} {c : ConName} {us : List Ty}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path' : List Nat} (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (hcons : cons = q.D.core.cons) (hus : Ty.SupportList (· ∈ q.formation.atoms) us)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    (g : Check.Guide) → (a : Ty) → (ε : Eff) → a.Support (· ∈ q.formation.atoms) →
    g.Support q.formation.atoms → K.checkExprAt q rows Δ C Γ Φ R p path' (.nullCon c us) a ε g = true →
    MathMeaning cons ι ηΓ (a.subst ts []) (some (.dataValue c []))
  | g, a, ε, ha, hg, hc => by
    rcases Check.Guide.reflectPeel_cases g with he | ⟨r, h, g', hr', hgeq, he⟩
    · obtain ⟨cd, hcd, rfl, hn, hargs⟩ := hN he ha hus hc
      rw [Ty.subst_data_map]
      have := MathMeaning.dataValue_interpret (cons := cons) (ι := ι) (η := ηΓ) (ts := us.map (·.subst ts [])) (xs := [])
        ι ηΓ (by rw [hcons]; exact hcd) rfl (by rw [List.length_map]; exact hn.symm) (by simp [hargs])
        (by simp [hargs, interpretSlots]; exact .nil)
      simpa [Term.interpret, interpretSlots] using this
    · rw [hgeq] at hc hg
      have hsup : h.Support q.formation.atoms ∧ g'.Support q.formation.atoms := by
        simp only [Check.Guide.Support, Check.GuidesSupport] at hg
        exact ⟨hg.1, hg.2.1⟩
      obtain ⟨hh, hg'⟩ := hsup
      rcases hr' with rfl | rfl | rfl
      · obtain ⟨v, t, hv, ht, rfl, hc', hpf⟩ := hK.refine ha hh hc
        have hv' : v = .con c us [] := by simpa [Expr.valueOf?] using hv.symm
        subst hv'
        have ht' : t = .dataValue c [] := by simpa [Val.toTerm?, Val.toTermSlots] using ht.symm
        subst ht'
        have ih := ReflectChecker.nullCon_mathValue hK hS hN hr hD hcons hus hη hΦ g' (h.ty 0) ε (hh.ty 0) hg' hc'
        rw [hr] at hpf
        have hgoal := LogicCertificate.checkAt_math_holds_subst hpf hη hΦ
        rw [Pred.interpret_open] at hgoal
        simp only [Term.interpret, interpretSlots] at hgoal
        exact MathMeaning.subst_refined_iff.mpr ⟨ih, (Pred.interpret_conjuncts _ _).mp hgoal⟩
      · obtain ⟨hc', hs⟩ := hK.sub hc
        simp only [Check.subtype, hr] at hs
        have htr := LeCertificate.checkAs_math_transfer_subst hD (hh.ty 0) ha (hh.le 0) hs hη hΦ
        exact htr _ (ReflectChecker.nullCon_mathValue hK hS hN hr hD hcons hus hη hΦ g' (h.ty 0) (h.eff 0) (hh.ty 0) hg' hc')
      · rw [hS.layer_mismatch.1] at hc
        cases hc
termination_by g => sizeOf g
decreasing_by
  all_goals simp_wf
  all_goals subst hgeq
  all_goals (try simp)
  all_goals (try omega)

/-- 引数の無い構成子（`E_NullCon`）: 検査が通り写しが作れれば、場合の列は、型引数を代入した検査の型の数学の意味を満たす。
構成子の表を入力の宣言の表に取り（`hcons`）、型引数の支持（`Check.ExprSupport`。写しの型付けの言明と同じ前提）を置く（`Expr.MathMeaningAtIn.nullCon` の検査器の版）。 -/
theorem Expr.MathMeaningAtInK.nullCon {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    (hN : K.MathNullConSpec) {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty}
    {Obs : MetricObligation → Prop} {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {c : ConName} {us : List Ty} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : cons = q.D.core.cons)
    (hes : Check.ExprSupport q (.nullCon c us))
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    Expr.MathMeaningAtInK K Obs cons ι ts η Q B (.nullCon c us) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path' g a ε o ha hg hc ho _ _
  have hm := ReflectChecker.nullCon_mathValue hK hS hN hr hD hcons hes hη hΦ g a ε ha hg hc
  simp only [Expr.reflectCases?] at ho
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp ho
  unfold ReflectTermEnv.con? at hx
  obtain ⟨⟨d, n, fields⟩, hcf, hx⟩ := Option.bind_eq_some_iff.mp hx
  dsimp only at hx
  split at hx
  · obtain ⟨want, _, hx⟩ := Option.bind_eq_some_iff.mp hx
    split at hx
    · cases hx
      have h := reflectTermCases_meaning (ι := ι) (η := η) (M := MathMeaning cons ι ηΓ (a.subst ts [])) (g := .truth)
        (x := (some (.dataValue c []), .data d (.ofList (us.map Ty.erase))))
        (fun _ => ⟨by simpa [Term.interpret, interpretSlots] using hm, fun hb => by simp at hb⟩)
      have hcalls : ReflectCasesCallsAll ι η Q
          (reflectTermCases .truth (some (.dataValue c []), .data d (.ofList (us.map Ty.erase)))) :=
        reflectTermCases_callsAll (by simp [Pred.CallsAll, Pred.atomCallsAll]) (fun _ u hu => by
          simp only [Option.some.injEq] at hu
          subst hu
          simp [Term.CallsAll, Term.SlotsCallsAll])
      exact ⟨hcalls, h.1 rfl, h.2⟩
    · cases hx
  · cases hx

/-- パターンの束縛の規則の数学の読みの事実: パターンで終わるブロック（`B_LastPat`）とパターンの束縛（`B_BindPat`）の成功は、
パターンの束縛の型の列があること、パターンの妥当、網羅の判定、子の検査を含む。 -/
structure ReflectChecker.MathPatSpec (K : ReflectChecker) : Prop where
  lastPat : ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred}
    {R : Option Ty} {p : Position} {path : List Nat} {x : BindKind} {pat : Pattern} {t : Ty} {e : Expr} {a : Ty} {ε : Eff} {hh : Check.Hints} {ge : Check.Guide},
    K.checkBlockAt q rows Δ C Γ Φ R p path (.lastPat x pat t e) a ε (.node .B_LastPat hh [ge]) = true →
    ∃ δ, CheckPatterns.surfacePatTy q.formation q.D pat t = some δ ∧
      CheckCompare.rawTyEq q.formation.atoms (.base .unit) a = true ∧ pat.Valid ∧
      Check.exhaustive q q.D.view t [pat.toCore] = true ∧
      K.checkExprAt q rows Δ C Γ Φ R .other (Check.child path 0) e t ε ge = true
  bindPat : ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred}
    {R : Option Ty} {p : Position} {path : List Nat} {x : BindKind} {pat : Pattern} {t : Ty} {e : Expr} {rest : Block} {a : Ty} {ε : Eff} {hh : Check.Hints} {ge gr : Check.Guide},
    K.checkBlockAt q rows Δ C Γ Φ R p path (.bindPat x pat t e rest) a ε (.node .B_BindPat hh [ge, gr]) = true →
    ∃ δ, CheckPatterns.surfacePatTy q.formation q.D pat t = some δ ∧ pat.Valid ∧
      Check.exhaustive q q.D.view t [pat.toCore] = true ∧
      K.checkExprAt q rows Δ C Γ Φ R .other (Check.child path 0) e t ε ge = true ∧
      K.checkBlockAt q rows (localExtend δ.length Δ) C (bindParams Γ δ) (liftMany δ.length Φ)
        (R.map (Ty.shiftV δ.length 0)) p (Check.child path 1) rest (a.shiftV δ.length 0) (ε.shiftV δ.length 0) gr = true

/-- 閉じた経路の検査器は、パターンの束縛の規則の数学の読みの事実を満たす。 -/
theorem Check.reflectChecker_mathPatSpec : Check.reflectChecker.MathPatSpec where
  lastPat := by
    intro q rows Δ C Γ Φ R p path x pat t e a ε hh ge hc
    change Check.checkBlockAt q rows Δ C Γ Φ R p path (.lastPat x pat t e) a ε (.node .B_LastPat hh [ge]) = true at hc
    rw [Check.checkBlockAt.eq_def] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨_, hc⟩ := hc
    cases hδ : CheckPatterns.surfacePatTy q.formation q.D pat t with
    | none => simp [hδ] at hc
    | some δ =>
      simp only [hδ, Check.allChecks, Bool.and_eq_true, Bool.and_true, decide_eq_true_eq] at hc
      obtain ⟨hua, ⟨-, hvalid, -⟩, hex, -, hce⟩ := hc
      exact ⟨δ, rfl, hua, hvalid, hex, hce⟩
  bindPat := by
    intro q rows Δ C Γ Φ R p path x pat t e rest a ε hh ge gr hc
    change Check.checkBlockAt q rows Δ C Γ Φ R p path (.bindPat x pat t e rest) a ε (.node .B_BindPat hh [ge, gr]) = true at hc
    rw [Check.checkBlockAt.eq_def] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨_, hc⟩ := hc
    cases hδ : CheckPatterns.surfacePatTy q.formation q.D pat t with
    | none => simp [hδ] at hc
    | some δ =>
      simp only [hδ, Check.allChecks, Bool.and_eq_true, Bool.and_true, decide_eq_true_eq] at hc
      obtain ⟨⟨-, hvalid, -⟩, hex, -, hce, hcr, -⟩ := hc
      exact ⟨δ, rfl, hvalid, hex, hce, hcr⟩

/-- 開いた経路の検査器は、パターンの束縛の規則の数学の読みの事実を満たす。 -/
theorem CheckOpen.reflectChecker_mathPatSpec : CheckOpen.reflectChecker.MathPatSpec where
  lastPat := by
    intro q rows Δ C Γ Φ R p path x pat t e a ε hh ge hc
    change CheckOpen.checkBlockAt q rows Δ C Γ Φ R p path (.lastPat x pat t e) a ε (.node .B_LastPat hh [ge]) = true at hc
    rw [CheckOpen.checkBlockAt.eq_def] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨_, hc⟩ := hc
    cases hδ : CheckPatterns.surfacePatTy q.formation q.D pat t with
    | none => simp [hδ] at hc
    | some δ =>
      simp only [hδ, Check.allChecks, Bool.and_eq_true, Bool.and_true, decide_eq_true_eq] at hc
      obtain ⟨hua, ⟨-, hvalid, -⟩, hex, -, hce⟩ := hc
      exact ⟨δ, rfl, hua, hvalid, hex, hce⟩
  bindPat := by
    intro q rows Δ C Γ Φ R p path x pat t e rest a ε hh ge gr hc
    change CheckOpen.checkBlockAt q rows Δ C Γ Φ R p path (.bindPat x pat t e rest) a ε (.node .B_BindPat hh [ge, gr]) = true at hc
    rw [CheckOpen.checkBlockAt.eq_def] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨_, hc⟩ := hc
    cases hδ : CheckPatterns.surfacePatTy q.formation q.D pat t with
    | none => simp [hδ] at hc
    | some δ =>
      simp only [hδ, Check.allChecks, Bool.and_eq_true, Bool.and_true, decide_eq_true_eq] at hc
      obtain ⟨⟨-, hvalid, -⟩, hex, -, hce, hcr, -⟩ := hc
      exact ⟨δ, rfl, hvalid, hex, hce, hcr⟩

set_option maxHeartbeats 2000000 in
open ShapeCov in
/-- パターンで終わるブロック（`B_LastPat`）: 照合する式の言明から、ブロックの言明を得る（検査の型は unit）。場合の列は、
照合する式の場合ごとに、その guard と照合の条件の連言を guard とする unit の値の場合である。網羅は、検査の網羅の判定と
パターンの型付けから得る（`ShapeCov.reflectMatch_covered_of_typing`）。照合する式の型の意味は型引数を代入した型で読むので、
注釈の型の意味へは `MathMeaning.openTypeArgs` で移る。写しの網羅の判定（`Pattern.reflectBindingCovered`）は、言明の網羅の前提から取り出す（`Block.MathMeaningAtIn.lastPat` の検査器の版）。 -/
theorem Block.MathMeaningAtInK.lastPat {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    (hM : K.MathPatSpec) {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty}
    {Obs : MetricObligation → Prop} {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {x : BindKind} {pat : Pattern} {t : Ty} {e : Expr} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : cons = q.D.core.cons)
    (hread : ConsFieldsReadable cons) (hqs : q.formation.Sound q.D.core) (hDp : ReflectPatternDeclsAgree q B)
    (ht : t.Support (· ∈ q.formation.atoms)) (htR : t.ReadPredsAt (fun _ _ => True)) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ihe : Expr.MathMeaningAtInK K Obs cons ι ts η Q B e q rows Δ C Γ Φ R .other E path ηΓ) :
    Block.MathMeaningAtInK K Obs cons ι ts η Q B (.lastPat x pat t e) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Block.reflectCases?_mathMeaning_of_peeledK hK hS hr hD hη hΦ (Block.reflectReadsPeeled_lastPat B x pat t e) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  unfold Block.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨oe, hoe, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
  · rw [hgp] at hu
    subst hu
    rw [hS.unknown.2] at hc
    cases hc
  · rw [hgp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    match gs, hl with
    | [ge], _ =>
      have hcov : pat.reflectBindingCovered q t = true := by
        simp only [Block.reflectCoveredWith, Bool.and_eq_true] at hcvr
        exact hcvr.1
      obtain ⟨δ, hδ, hua, hvalid, hex, hce⟩ := hM.lastPat (hh := hh) (ge := ge) hc
      have hua := (CheckCompare.rawTyEq_spec (by simp [Ty.Support]) ha).mp hua
      subst hua
      have hs : ge.Support q.formation.atoms := by
        simp only [Check.Guide.Support, Check.GuidesSupport] at hg
        exact hg.2.1
      have hm := ihe (Check.child path' 0) ge t ε oe ht hs hce (by simpa [reflectChild] using hoe)
        (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
      refine ⟨fun c hc' => ?_, ?_, fun c hc' _ => ?_⟩
      · obtain ⟨⟨gc, te, ty⟩, hcm, he⟩ := reflectMapM_mem hcs c hc'
        dsimp only at he
        obtain ⟨⟨m, bs⟩, hmm, rfl⟩ := Option.map_eq_some_iff.mp he
        have hcC := hm.1 (gc, te, ty) hcm
        exact ⟨reflectAnd_callsAll hcC.1 (fun hg' => (Pattern.reflectMatch?_callsAll (ι := ι) (η := η) _ pat te t (m, bs)
          (hcC.2 hg') hmm).1), fun _ t' ht' => by cases ht'; simp [Term.CallsAll]⟩
      · obtain ⟨⟨gc, te, ty⟩, hc0m, hgt⟩ := hm.2.1
        obtain ⟨c, hcm, he⟩ := mapM_some_of_mem hcs _ hc0m
        dsimp only at he
        obtain ⟨⟨m, bs⟩, hmm, rfl⟩ := Option.map_eq_some_iff.mp he
        refine ⟨_, hcm, reflectAnd_interpret_of hgt ?_⟩
        exact Pattern.reflectMatch?_single_covered hcons hread hqs hDp ht htR hcov hvalid hδ hex hmm
          (hm.2.2 (gc, te, ty) hc0m hgt)
      · obtain ⟨_, -, he⟩ := reflectMapM_mem hcs c hc'
        dsimp only at he
        obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp he
        simpa [Term.interpret] using (MathMeaning.unit_value (cons := cons) (ι := ι) (ts := ts) (ηΓ := ηΓ))

set_option maxHeartbeats 4000000 in
open ShapeCov in
/-- パターンの束縛（`B_BindPat`）: 束縛する式の言明と、照合の条件が真の場合ごとの続きの言明から、ブロックの言明を得る。
続きは、パターンの束縛の型の列 `δ` を足した文脈・束縛の値の項の解釈を前に置いた環境・束縛を積んだ局所の列・場合の guard
と照合の条件を足した経路で読む。束縛の値が束縛の型の意味を満たすことは `Pattern.reflectBindMeaning_all` から得る
（宣言の欄の型の効果の行は問わない）。網羅は
`Pattern.reflectMatch?_single_covered` から得る。写しの網羅の判定は、言明の網羅の前提から取り出す（`Block.MathMeaningAtIn.bindPat` の検査器の版）。 -/
theorem Block.MathMeaningAtInK.bindPat {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    (hM : K.MathPatSpec) {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty}
    {Obs : MetricObligation → Prop} {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {x : BindKind} {pat : Pattern} {t : Ty} {e : Expr} {rest : Block}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : cons = q.D.core.cons)
    (hread : ConsFieldsReadable cons) (hqs : q.formation.Sound q.D.core) (hDp : ReflectPatternDeclsAgree q B)
    (ht : t.Support (· ∈ q.formation.atoms)) (htR : t.ReadPredsAt (fun _ _ => True)) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hL : E.MathLocals ι η ηΓ Γ) (hQ : E.LocalsCallsAll ι η Q path) (hp : ∀ x ∈ path, x.interpret ι η = true)
    (ihe : Expr.MathMeaningAtInK K Obs cons ι ts η Q B e q rows Δ C Γ Φ R .other E path ηΓ)
    (ihr : ∀ δ, CheckPatterns.surfacePatTy q.formation q.D pat t = some δ →
      ∀ (bs : List (Option Term × Ty)) (path₁ : List Pred),
      ObservationEnvModel.MathCtxSubst cons ι ts (ηΓ.bindArgs (bs.map fun b => b.1.bind (Term.interpret ι η)))
        (bindParams Γ δ) →
      (∀ x ∈ liftMany δ.length Φ, x.interpret ι (ηΓ.bindArgs (bs.map fun b => b.1.bind (Term.interpret ι η))) = true) →
      (E.pushAll bs).MathLocals ι η (ηΓ.bindArgs (bs.map fun b => b.1.bind (Term.interpret ι η))) (bindParams Γ δ) →
      (E.pushAll bs).LocalsCallsAll ι η Q path₁ → (∀ x ∈ path₁, x.interpret ι η = true) →
      Block.MathMeaningAtInK K Obs cons ι ts η Q B rest q rows (localExtend δ.length Δ) C (bindParams Γ δ)
        (liftMany δ.length Φ) (R.map (Ty.shiftV δ.length 0)) p (E.pushAll bs) path₁
        (ηΓ.bindArgs (bs.map fun b => b.1.bind (Term.interpret ι η)))) :
    Block.MathMeaningAtInK K Obs cons ι ts η Q B (.bindPat x pat t e rest) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Block.reflectCases?_mathMeaning_of_peeledK hK hS hr hD hη hΦ (Block.reflectReadsPeeled_bindPat B x pat t e rest) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  unfold Block.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨oe, hoe, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨rs, hrs, rfl⟩ := Option.map_eq_some_iff.mp ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
  · rw [hgp] at hu
    subst hu
    rw [hS.unknown.2] at hc
    cases hc
  · rw [hgp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    match gs, hl with
    | [ge, gr], _ =>
      have hcov : pat.reflectBindingCovered q t = true := by
        simp only [Block.reflectCoveredWith, Bool.and_eq_true] at hcvr
        exact hcvr.1.1
      obtain ⟨δ, hδ, hvalid, hex, hce, hcr⟩ := hM.bindPat (hh := hh) (ge := ge) (gr := gr) hc
      have hge : ge.Support q.formation.atoms := by
        simp only [Check.Guide.Support, Check.GuidesSupport] at hg
        exact hg.2.1
      have hgr : gr.Support q.formation.atoms := by
        simp only [Check.Guide.Support, Check.GuidesSupport] at hg
        exact hg.2.2.1
      have hme := ihe (Check.child path' 0) ge t ε oe ht hge hce (by simpa [reflectChild] using hoe)
        (hObs.of_sub (fun _ hm => List.mem_append_left _ hm)) (by reflect_cov_child)
      -- 一つの場合の続き: 照合の条件まで含めた guard が真なら、続きの場合の列は意味を満たす。
      have hstep : ∀ c ∈ oe.cases, ∀ m bs o', pat.reflectMatch? B c.2.1 t = some (m, bs) →
          rest.reflectCases? B (E.pushAll bs) (reflectPathWith path (reflectAnd c.1 m)) (reflectChild [ge, gr] 1) = some o' →
          o'.obligations ⊆ rs.flatMap Prod.snd →
          (reflectAnd c.1 m).interpret ι η = true →
          ReflectCasesMeaning ι η Q (MathMeaning cons ι ηΓ (a.subst ts [])) o'.cases := by
        intro c hcm m bs o' hmm ho' hsub hh
        have hgc := (reflectAnd_interpret hh).1
        have hmt := (reflectAnd_interpret hh).2
        have hval := hme.2.2 c hcm hgc
        have hms := Pattern.reflectBindMeaning_all (ι := ι) (η := η) (ηΓ := ηΓ) (τs := ts) hcons hDp hqs
          pat t δ c.2.1 m bs ht hδ hmm hmt hval
        have hlen : (bs.map fun b => b.1.bind (Term.interpret ι η)).length = δ.length := by
          simpa using (MathMeanings.length_eq hms)
        have hsl := Pattern.reflectBindSlots_here hDp hqs ht hδ hmm
        have hmC := Pattern.reflectMatch?_callsAll (ι := ι) (η := η) (Q := Q) B pat c.2.1 t (m, bs)
          ((hme.1 c hcm).2 hgc) hmm
        have hm := ihr δ hδ bs (reflectPathWith path (reflectAnd c.1 m)) (ObservationEnvModel.MathCtxSubst.bindParams hη hms)
          (by rw [← hlen]; exact liftMany_interpret_bindArgs hΦ _)
          (hL.pushAll hsl) (ReflectTermEnv.LocalsCallsAll.pushAll bs hQ.extend (fun _ b hb u hu => hmC.2 b hb u hu))
          (reflectPathWith_of_interpret hp hh) (Check.child path' 1) gr (a.shiftV δ.length 0) (ε.shiftV δ.length 0) o'
          ((Ty.support_shiftV_iff _ _ _ _).mpr ha) hgr hcr (by simpa [reflectChild] using ho')
          (hObs.of_sub fun _ hm' => List.mem_append_right _ (hsub hm')) (by reflect_cov_child)
        refine hm.mono fun v hv => ?_
        rw [Ty.subst, substAt_shiftV_closed hη.1 (by simp) a 0 δ.length, ← hlen] at hv
        exact MathMeaning.unshift_bindArgs _ hv
      refine ⟨?_, ?_, ?_⟩
      · apply ReflectCasesCallsAll.flatMap
        intro r hr
        obtain ⟨c, hcm, he⟩ := reflectMapM_mem hrs r hr
        obtain ⟨⟨m, bs⟩, hmm, he⟩ := Option.bind_eq_some_iff.mp he
        obtain ⟨o', ho', rfl⟩ := Option.map_eq_some_iff.mp he
        have hcC := hme.1 c hcm
        have hmC := fun hg' => Pattern.reflectMatch?_callsAll (ι := ι) (η := η) (Q := Q) B pat c.2.1 t (m, bs)
          (hcC.2 hg') hmm
        exact reflectLive_callsAll (guarded_callsAll (reflectAnd_callsAll hcC.1 (fun hg' => (hmC hg').1))
          (fun hh => (hstep c hcm m bs o' hmm ho'
            (fun _ hm' => List.mem_flatMap.mpr ⟨_, hr, hm'⟩) hh).1))
      · obtain ⟨c, hcm, hgc⟩ := hme.2.1
        obtain ⟨r, hr, he⟩ := mapM_some_of_mem hrs c hcm
        obtain ⟨⟨m, bs⟩, hmm, he⟩ := Option.bind_eq_some_iff.mp he
        obtain ⟨o', ho', rfl⟩ := Option.map_eq_some_iff.mp he
        have hmt := Pattern.reflectMatch?_single_covered hcons hread hqs hDp ht htR hcov hvalid hδ hex hmm
          (hme.2.2 c hcm hgc)
        have hh := reflectAnd_interpret_of hgc hmt
        obtain ⟨c', hc', hg'⟩ := (hstep c hcm m bs o' hmm ho'
          (fun _ hm' => List.mem_flatMap.mpr ⟨_, hr, hm'⟩) hh).2.1
        exact ⟨ReflectSlotCase.guarded (reflectAnd c.1 m) c', List.mem_flatMap.mpr ⟨_, hr,
          reflectLive_mem_of_interpret (List.mem_map_of_mem hc') (reflectAnd_interpret_of hh hg')⟩,
          reflectAnd_interpret_of hh hg'⟩
      · intro c' hc' hg'
        obtain ⟨r, hr, hc'r⟩ := List.mem_flatMap.mp hc'
        obtain ⟨c, hcm, he⟩ := reflectMapM_mem hrs r hr
        obtain ⟨⟨m, bs⟩, hmm, he⟩ := Option.bind_eq_some_iff.mp he
        obtain ⟨o', ho', rfl⟩ := Option.map_eq_some_iff.mp he
        obtain ⟨c0, hc0, rfl, hh, hc0g⟩ := guarded_interpret (reflectLive_mem hc'r) hg'
        exact (hstep c hcm m bs o' hmm ho' (fun _ hm' => List.mem_flatMap.mpr ⟨_, hr, hm'⟩) hh).2.2 c0 hc0 hc0g

/-! ### 閉じた経路と開いた経路の頭の探索と依存列の具体化

範囲の実引数が無い組込みの名前では、閉じた経路の頭の探索（`CheckArguments.head`）は組込みの依存列を
`instRangeTel q []` で正規化してから型引数で具体化し、開いた経路の頭の探索（`CheckOpenArguments.head`）は依存列を
そのまま（`openRangeTel q []`）具体化する。依存列と型引数が有限の支持を持てば、二つの具体化は同じ依存列である。 -/

/-- 範囲の実引数の無い範囲の具体化は、正規化だけである。 -/
theorem CheckFormation.instRangeTel_nil (q : CheckFormation.Input) (t : Tel) :
    CheckFormation.instRangeTel q [] t = Tel.normWith q.atoms t := by
  unfold CheckFormation.instRangeTel
  rw [← Tel.rawMapRanges_rangesOnly, rangeAt_nil, Tel.rawMapRanges_id]

/-- 依存列と型引数が有限の支持を持てば、範囲の実引数の無い範囲の具体化の後に型引数で具体化した依存列は、依存列を直接
具体化したものと同じである。 -/
theorem CheckFormation.instTel_instRangeTel_nil {q : CheckFormation.Input} {t : Tel} {ts : List Ty} {es : List Eff}
    (ht : t.Support (· ∈ q.atoms)) (hs : Ty.SupportList (· ∈ q.atoms) ts) (he : ∀ e ∈ es, e.Support (· ∈ q.atoms)) :
    CheckFormation.instTel q (CheckFormation.instRangeTel q [] t) ts es = CheckFormation.instTel q t ts es := by
  rw [CheckFormation.instRangeTel_nil, Tel.normWith_eq_norm _ _ ht,
    CheckFormation.instTel_eq (Tel.norm_support _ ht) hs he, CheckFormation.instTel_eq ht hs he]
  unfold instantiatedTel Tel.bind
  exact Tel.norm_rawBind _ t

/-- 開いた経路の頭の探索が範囲の実引数の無い組込みの名前に返す依存列は、組込みの依存列と型引数が有限の支持を持てば、
閉じた経路と同じ具体化（`instRangeTel q []` の後に型引数で具体化したもの）である。 -/
theorem CheckOpenArguments.head_primName_nil_tel_closed {q : CheckFormation.Input} {D : Declarations}
    {builtinSource : Check.BuiltinSource} {sat : CheckArguments.SatDec} {admits : CheckArguments.AdmitsDec} {admitsR : CheckArguments.RangeAdmitsDec} {caller : List Bool}
    {C : TypeCtx} {Γ : Ctx} {path : List Nat} {b : PrimName} {ts : List Ty} {es : List Eff} {g : CheckArguments.HeadGuide} {t : Tel}
    {ds : List DictEv}
    (h : CheckOpenArguments.head q D builtinSource sat admits admitsR caller C Γ path (.primName b ts es []) g =
      some (t, ds))
    (hsig : ∀ sg, builtinSource.builtins.sig b = some sg → sg.tel.Support (· ∈ q.atoms))
    (hs : Ty.SupportList (· ∈ q.atoms) ts) (he : ∀ e ∈ es, e.Support (· ∈ q.atoms)) :
    ∃ sg, builtinSource.builtins.sig b = some sg ∧
      t = CheckFormation.instTel q (CheckFormation.instRangeTel q [] sg.tel) ts es := by
  obtain ⟨sg, hsg, rfl⟩ := CheckOpenArguments.head_primName_tel h
  exact ⟨sg, hsg, (CheckFormation.instTel_instRangeTel_nil (hsig sg hsg) hs he).symm⟩

/-- 一つの値で依存列を具体化する検査が通れば、依存列は仮引数を一つ持ち、値を当てた続きは結果の型で終わり、その型は照らす
型と構造等号で等しい（開いた経路の依存列の具体化の検査の版）。 -/
theorem CheckOpenArguments.valsTel_one_open {q : CheckFormation.Input} {D : Declarations} {builtinSource : Check.BuiltinSource} {sat : CheckArguments.SatDec}
    {C : TypeCtx} {Γ0 : Ctx} {k : Nat} {Γ : Ctx} {Φ : List Pred} {limit : Nat} {path : List Nat} {v : Val}
    {T : Tel} {r : Ty} {e : Eff} {gs : List CheckArguments.ElemGuide}
    (h : CheckOpenArguments.valsTel q D builtinSource sat C Γ0 k Γ Φ limit path [v] T r e gs = true) :
    ∃ n a rest a' e', T = .param n a rest ∧ CheckFormation.bindValueTel q v rest = .done a' e' ∧
      CheckCompare.rawTyEq q.atoms a' r = true := by
  match T, gs, h with
  | .param n a rest, .mk b g c :: gs, h =>
    simp only [CheckOpenArguments.valsTel, Bool.and_eq_true] at h
    obtain ⟨-, -, -, h⟩ := h
    match hb : CheckFormation.bindValueTel q v rest, gs, h with
    | .done a' e', [], h =>
      simp only [CheckOpenArguments.valsTel, Bool.and_eq_true] at h
      exact ⟨n, a, rest, a', e', rfl, hb, h.1⟩
    | .done _ _, _ :: _, h => simp [CheckOpenArguments.valsTel] at h
    | .param .., _, h => simp [CheckOpenArguments.valsTel] at h
  | .done .., _, h => simp [CheckOpenArguments.valsTel] at h
  | .param .., [], h => simp [CheckOpenArguments.valsTel] at h

/-- 二つの値で依存列を具体化する検査が通れば、依存列は仮引数を二つ持ち、値を順に当てた続きは結果の型で終わり、その型は照らす
型と構造等号で等しい（開いた経路の依存列の具体化の検査の版）。 -/
theorem CheckOpenArguments.valsTel_two_open {q : CheckFormation.Input} {D : Declarations} {builtinSource : Check.BuiltinSource} {sat : CheckArguments.SatDec}
    {C : TypeCtx} {Γ0 : Ctx} {k : Nat} {Γ : Ctx} {Φ : List Pred} {limit : Nat} {path : List Nat} {v w : Val}
    {T : Tel} {r : Ty} {e : Eff} {gs : List CheckArguments.ElemGuide}
    (h : CheckOpenArguments.valsTel q D builtinSource sat C Γ0 k Γ Φ limit path [v, w] T r e gs = true) :
    ∃ n a rest n' a'' rest' a' e', T = .param n a rest ∧ CheckFormation.bindValueTel q v rest = .param n' a'' rest' ∧
      CheckFormation.bindValueTel q w rest' = .done a' e' ∧ CheckCompare.rawTyEq q.atoms a' r = true := by
  match T, gs, h with
  | .param n a rest, .mk b g c :: gs, h =>
    simp only [CheckOpenArguments.valsTel, Bool.and_eq_true] at h
    obtain ⟨-, -, -, h⟩ := h
    match hb : CheckFormation.bindValueTel q v rest, gs, h with
    | .param n' a'' rest', .mk b' g' c' :: gs', h =>
      simp only [CheckOpenArguments.valsTel, Bool.and_eq_true] at h
      obtain ⟨-, -, -, h⟩ := h
      match hb' : CheckFormation.bindValueTel q w rest', gs', h with
      | .done a' e', [], h =>
        simp only [CheckOpenArguments.valsTel, Bool.and_eq_true] at h
        exact ⟨n, a, rest, n', a'', rest', a', e', rfl, hb, hb', h.1⟩
      | .done _ _, _ :: _, h => simp [CheckOpenArguments.valsTel] at h
      | .param .., _, h => simp [CheckOpenArguments.valsTel] at h
    | .param .., [], h => simp [CheckOpenArguments.valsTel] at h
    | .done .., _, h => simp [CheckOpenArguments.valsTel] at h
  | .done .., _, h => simp [CheckOpenArguments.valsTel] at h
  | .param .., [], h => simp [CheckOpenArguments.valsTel] at h

/-- 符号の反転の規則（`E_Neg`）の数学の読みの検査の成功: 子は被演算子の型 `lt`（案内の演算子の型）で検査され、被演算子の観測 `o` が `lt` の
意味を満たせば、写しの値（`o` の整数の符号を反転した観測）は検査の型の意味を満たす（開いた経路の検査器の版。頭の探索の依存列は、範囲の実引数が無いので閉じた経路の依存列と同じ具体化になる）。 -/
theorem CheckOpen.checkExprAt_neg_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {t : Ty} {x : Expr} {a : Ty} {ε : Eff} {hh : Check.Hints} {gx : Check.Guide}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hops : ReflectOpMathAgree q)
    (hint : t.reflectInteger = true) (ha : a.Support (· ∈ q.formation.atoms)) (hhs : hh.Support q.formation.atoms)
    (hq : q.Sound) (ht : t.Support (· ∈ q.formation.atoms))
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.neg t x) a ε (.node .E_Neg hh [gx]) = true)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    ∃ lt, hh.operatorTypes [t] = [lt] ∧ CheckOpen.checkExprAt q rows Δ C Γ Φ R .other (Check.child path 0) x lt ε gx = true ∧
      ∀ o, MathMeaning cons ι ηΓ (lt.subst ts []) o →
        MathMeaning cons ι ηΓ (a.subst ts []) (some (.integer (-Observation.integerD o))) := by
  obtain ⟨b, ts', sg, ds, lt, hop, hhd, hlt, hx, hv, hsub⟩ := CheckOpen.checkExprAt_neg (p := p) hc
  refine ⟨lt, hlt, hx, fun o hm => ?_⟩
  unfold CheckOpen.head at hhd
  obtain ⟨psig, hpsig, rfl⟩ := CheckOpenArguments.head_primName_nil_tel_closed hhd
    (fun s hs => (hq.tables.prims _ s hs).2.2.2) (hq.operators _ _ _ _ hop ht) (fun _ h => by simp at h)
  unfold CheckOpen.valsTel at hv
  obtain ⟨n, a0, rest, a', e', hT, hbind, heq⟩ := CheckOpenArguments.valsTel_one_open hv
  have hret : opRetTy1 q.formation psig ts' = some a' := by
    simp only [opRetTy1, hT, hbind]
  have hslot : reflectOpResultSlot .neg t = some (.fixed .integer) := by simp [reflectOpResultSlot, hint]
  have hmean := hops .neg t _ b ts' psig hslot hop hpsig
  obtain ⟨hsa, hmm⟩ := hmean a' hret
  have hty : a' = hh.ty 0 := (CheckCompare.rawTyEq_spec hsa (hhs.ty 0)).mp heq
  subst hty
  have hη' : ObservationEnvModel.MathCtxSubst cons ι ts (ηΓ.withSelf o) (bindParams Γ [lt]) :=
    hη.extend hm
  have hΦ' : ∀ x ∈ liftMany 1 Φ, x.interpret ι (ηΓ.withSelf o) = true := by
    intro x hx'
    have hx2 : x ∈ Φ.map Pred.lift := hx'
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx2
    rw [Pred.interpret_lift_withSelf]
    exact hΦ y hy
  have hval := hmm cons ι ηΓ ts o
  have hv' : (Term.neg (.var 0)).interpret ι (ηΓ.withSelf o) = some (.integer (-Observation.integerD o)) := by
    simp [Term.interpret, ObservationEnvModel.withSelf]
  rw [hv'] at hval
  simp only [Check.subtype, hr] at hsub
  have ha' : (a.shiftV 1 0).Support (· ∈ q.formation.atoms) := (Ty.support_shiftV_iff _ _ _ _).mpr ha
  have hm' := LeCertificate.checkAs_math_transfer_subst hD (hhs.ty 0) ha' (hhs.le 0) hsub hη' hΦ' _ hval
  exact MathMeaning.unshift_withSelf_subst hη.1 hm'

/-- 二項演算の規則（`E_Binary`）の数学の読みの検査の成功: 子は被演算子の型 `lt`・`ut` で検査され、被演算子の観測
`ol`・`or` がその意味を満たせば、検査の型の意味は、二つの観測を置いた環境で結果の型の意味を満たす値から得られる（開いた経路の検査器の版。頭の探索の依存列は、範囲の実引数が無いので閉じた経路の依存列と同じ具体化になる）。 -/
theorem CheckOpen.checkExprAt_binary_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {op : BinOp} {t : Ty} {l r : Expr} {a : Ty} {ε : Eff} {hh : Check.Hints}
    {gl gr : Check.Guide}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (ha : a.Support (· ∈ q.formation.atoms)) (hhs : hh.Support q.formation.atoms)
    (hq : q.Sound) (ht : t.Support (· ∈ q.formation.atoms))
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.binary op t l r) a ε (.node .E_Binary hh [gl, gr]) = true)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    ∃ b ts' sg lt ut, q.opPrim (.binary op) t = some (b, ts') ∧ q.B.sig b = some sg ∧ hh.operatorTypes [t, t] = [lt, ut] ∧
      CheckOpen.checkExprAt q rows Δ C Γ Φ R .other (Check.child path 0) l lt ε gl = true ∧
      CheckOpen.checkExprAt q rows Δ C Γ Φ R .other (Check.child path 1) r ut ε gr = true ∧
      ∃ rt, opRetTy2 q.formation sg ts' = some rt ∧
        ((rt.Support (· ∈ q.formation.atoms)) →
        ∀ ol or v, MathMeaning cons ι ηΓ (lt.subst ts []) ol → MathMeaning cons ι ηΓ (ut.subst ts []) or →
          MathMeaning cons ι ((ηΓ.withSelf ol).withSelf or) (rt.subst ts []) v →
          MathMeaning cons ι ηΓ (a.subst ts []) v) := by
  obtain ⟨b, ts', sg, ds, lt, ut, hop, hhd, hlu, hl, hr', hv, hsub⟩ := CheckOpen.checkExprAt_binary (p := p) hc
  unfold CheckOpen.head at hhd
  obtain ⟨psig, hpsig, rfl⟩ := CheckOpenArguments.head_primName_nil_tel_closed hhd
    (fun s hs => (hq.tables.prims _ s hs).2.2.2) (hq.operators _ _ _ _ hop ht) (fun _ h => by simp at h)
  unfold CheckOpen.valsTel at hv
  obtain ⟨n, a0, rest, n', a1, rest', a', e', hT, hb1, hb2, heq⟩ := CheckOpenArguments.valsTel_two_open hv
  have hret : opRetTy2 q.formation psig ts' = some a' := by
    simp only [opRetTy2, hT, hb1, hb2]
  refine ⟨b, ts', psig, lt, ut, hop, hpsig, hlu, hl, hr', a', hret, fun hsa ol or v hml hmu hval => ?_⟩
  have hty : a' = hh.ty 0 := (CheckCompare.rawTyEq_spec hsa (hhs.ty 0)).mp heq
  subst hty
  have hmu' : MathMeaning cons ι (ηΓ.withSelf ol) ((ut.shiftV 1 0).subst ts []) or := by
    rw [Ty.subst_shiftV_one_closed hη.1]
    exact hmu.shift_withSelf ol
  have hη' : ObservationEnvModel.MathCtxSubst cons ι ts ((ηΓ.withSelf ol).withSelf or) (bindParams Γ [lt, ut]) := by
    rw [bindParams_two]
    exact (hη.extend hml).extend hmu'
  have hΦ' : ∀ x ∈ liftMany 2 Φ, x.interpret ι ((ηΓ.withSelf ol).withSelf or) = true := by
    intro x hx'
    have hx2 : x ∈ (Φ.map Pred.lift).map Pred.lift := hx'
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx2
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    rw [Pred.interpret_lift_withSelf, Pred.interpret_lift_withSelf]
    exact hΦ z hz
  simp only [Check.subtype, hr] at hsub
  have ha' : (a.shiftV 2 0).Support (· ∈ q.formation.atoms) := (Ty.support_shiftV_iff _ _ _ _).mpr ha
  have hm' := LeCertificate.checkAs_math_transfer_subst hD (hhs.ty 0) ha' (hhs.le 0) hsub hη' hΦ' _ hval
  rw [← Ty.shiftV_add a 1 1] at hm'
  exact MathMeaning.unshift_withSelf_subst hη.1 (MathMeaning.unshift_withSelf_subst
    (fun t ht => hη.1 t ht) hm')

/-- 束ねた値の変数（番号が `k` より小さい）の実引数の検査が数学の読みで通れば、変数の観測は案内の型の意味を満たす。案内は
変数（文脈の型と構造等号）か篩の証明（中の案内の型の意味と篩の証明）で、辞書の案内は、辞書の値が `k` だけずれた変数か変数で
ない値なので当たらない（開いた経路の実引数の検査の版）。 -/
theorem CheckOpenArguments.arg_var_math_open {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : CheckFormation.Input} {D : Declarations} {builtinSource : Check.BuiltinSource} {sat : CheckArguments.SatDec}
    {C : TypeCtx} {Γ0 : Ctx} {k : Nat} {Γ : Ctx} {Φ : List Pred} {limit : Nat} {j : Nat} {η : ObservationEnvModel}
    (hr : q.reading = .math) (hj : j < k) (hctx : CheckFormation.CtxSupport q.atoms Γ)
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts η Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι η = true) :
    (g : CheckArguments.ArgGuide) → (path : List Nat) → (b : Ty) → b.Support (· ∈ q.atoms) → g.Support q.atoms →
    CheckOpenArguments.arg q D builtinSource sat C Γ0 k Γ Φ limit path (.var j) b g = true →
    MathMeaning cons ι η (b.subst ts []) (η j)
  | .var, path, b, hb, _, h => by
    simp only [CheckOpenArguments.arg] at h
    split at h
    · rename_i b' hb'
      simp only [Bool.and_eq_true] at h
      have heq := (CheckCompare.rawTyEq_spec (hctx j b' hb') hb).mp h.1
      subst heq
      exact hη.2 j b' hb'
    · cases h
  | .dictionary d b0 g0, path, b, _, _, h => by
    simp only [CheckOpenArguments.arg, Bool.and_eq_true] at h
    have h1 := h.1
    cases d <;> simp [DictEv.toVal, Val.rename, CheckArguments.valueEq] at h1 <;> omega
  | .refine base pred s proof g, path, b, hb, hg, h => by
    simp only [CheckOpenArguments.arg, Val.toTerm?, Bool.and_eq_true] at h
    obtain ⟨heq, hin, -, -, -, hpf, -⟩ := h
    have hbase : (Ty.refined base pred).Support (· ∈ q.atoms) := hg.1
    have heq := (CheckCompare.rawTyEq_spec hbase hb).mp heq
    subst heq
    have ih := CheckOpenArguments.arg_var_math_open hr hj hctx hη hΦ g (path ++ [0]) base hg.1 hg.2 hin
    rw [hr] at hpf
    have hgoal := LogicCertificate.checkAt_math_holds_subst hpf hη hΦ
    rw [Pred.interpret_open] at hgoal
    have hv : (Term.var j).interpret ι η = η j := by simp [Term.interpret]
    rw [← hv] at ih ⊢
    exact MathMeaning.subst_refined_iff.mpr ⟨ih, (Pred.interpret_conjuncts _ _).mp hgoal⟩
  | .const, _, _, _, _, h => by simp [CheckOpenArguments.arg] at h
  | .con, _, _, _, _, h => by simp [CheckOpenArguments.arg] at h
  | .list _, _, _, _, _, h => by simp [CheckOpenArguments.arg] at h
  | .conFields _ _, _, _, _, _, h => by simp [CheckOpenArguments.arg] at h

/-- 二つの値で依存列を具体化する検査の、値ごとの実引数の検査と、案内の型から仮引数の型への証明書（開いた経路の依存列の具体化の検査の版）。 -/
theorem CheckOpenArguments.valsTel_two_args_open {q : CheckFormation.Input} {D : Declarations} {builtinSource : Check.BuiltinSource} {sat : CheckArguments.SatDec}
    {C : TypeCtx} {Γ0 : Ctx} {k : Nat} {Γ : Ctx} {Φ : List Pred} {limit : Nat} {path : List Nat} {v w : Val}
    {T : Tel} {r : Ty} {e : Eff} {gs : List CheckArguments.ElemGuide}
    (h : CheckOpenArguments.valsTel q D builtinSource sat C Γ0 k Γ Φ limit path [v, w] T r e gs = true) :
    ∃ n a rest n' a'' rest' b g c b' g' c', T = .param n a rest ∧ gs = [.mk b g c, .mk b' g' c'] ∧
      CheckOpenArguments.arg q D builtinSource sat C Γ0 k Γ Φ limit (path ++ [1]) v b g = true ∧
      CheckSubtyping.LeCertificate.checkAs (r := q.reading) q.atoms D.core Γ Φ limit b a c = true ∧
      CheckFormation.bindValueTel q v rest = .param n' a'' rest' ∧
      CheckOpenArguments.arg q D builtinSource sat C Γ0 k Γ Φ limit (path ++ [2] ++ [1]) w b' g' = true ∧
      CheckSubtyping.LeCertificate.checkAs (r := q.reading) q.atoms D.core Γ Φ limit b' a'' c' = true := by
  match T, gs, h with
  | .param n a rest, .mk b g c :: gs, h =>
    simp only [CheckOpenArguments.valsTel, Bool.and_eq_true] at h
    obtain ⟨-, ha1, hc1, h⟩ := h
    match hb : CheckFormation.bindValueTel q v rest, gs, h with
    | .param n' a'' rest', .mk b' g' c' :: gs', h =>
      simp only [CheckOpenArguments.valsTel, Bool.and_eq_true] at h
      obtain ⟨-, ha2, hc2, h⟩ := h
      match hb' : CheckFormation.bindValueTel q w rest', gs', h with
      | .done a' e', [], h =>
        exact ⟨n, a, rest, n', a'', rest', b, g, c, b', g', c', rfl, rfl, ha1, hc1, hb, ha2, hc2⟩
      | .done _ _, _ :: _, h => simp [CheckOpenArguments.valsTel] at h
      | .param .., _, h => simp [CheckOpenArguments.valsTel] at h
    | .param .., [], h => simp [CheckOpenArguments.valsTel] at h
    | .done .., _, h => simp [CheckOpenArguments.valsTel] at h
  | .done .., _, h => simp [CheckOpenArguments.valsTel] at h
  | .param .., [], h => simp [CheckOpenArguments.valsTel] at h

/-- 二項演算の規則（`E_Binary`）の数学の読みの検査の成功: 被演算子の観測が被演算子の型の意味を満たせば、署名の仮引数の型が
全て整数の sort なら、二つの観測は整数である（依存列の具体化の検査が、仮引数に当てた変数を案内の型で検査し、仮引数の型への証明書を
照らす）（開いた経路の検査器の版）。 -/
theorem CheckOpen.checkExprAt_binary_operands {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {op : BinOp} {t : Ty} {l r : Expr} {a : Ty} {ε : Eff} {hh : Check.Hints}
    {gl gr : Check.Guide}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) (hhs : hh.Support q.formation.atoms)
    (hq : q.Sound) (ht : t.Support (· ∈ q.formation.atoms))
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.binary op t l r) a ε (.node .E_Binary hh [gl, gr]) = true)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    ∃ b ts' sg lt ut, q.opPrim (.binary op) t = some (b, ts') ∧ q.B.sig b = some sg ∧
      hh.operatorTypes [t, t] = [lt, ut] ∧
      (lt.Support (· ∈ q.formation.atoms) → ut.Support (· ∈ q.formation.atoms) →
        ∀ ol or, MathMeaning cons ι ηΓ (lt.subst ts []) ol → MathMeaning cons ι ηΓ (ut.subst ts []) or →
          (∀ p ∈ sg.params, p.sort? = some .integer) → (∃ n, ol = some (.integer n)) ∧ ∃ n, or = some (.integer n)) := by
  obtain ⟨b, ts', sg, ds, lt, ut, hop, hhd, hlu, -, -, hv, -⟩ := CheckOpen.checkExprAt_binary (p := p) hc
  unfold CheckOpen.head at hhd
  obtain ⟨psig, hpsig, rfl⟩ := CheckOpenArguments.head_primName_nil_tel_closed hhd
    (fun s hs => (hq.tables.prims _ s hs).2.2.2) (hq.operators _ _ _ _ hop ht) (fun _ h => by simp at h)
  unfold CheckOpen.valsTel at hv
  obtain ⟨n, a0, rest, n', a1, rest', bb, g, c, bb', g', c', hT, hgs, harg1, hcs1, hb1, harg2, hcs2⟩ :=
    CheckOpenArguments.valsTel_two_args_open hv
  refine ⟨b, ts', psig, lt, ut, hop, hpsig, hlu, fun hls hus ol or hml hmu => ?_⟩
  have hmu' : MathMeaning cons ι (ηΓ.withSelf ol) ((ut.shiftV 1 0).subst ts []) or := by
    rw [Ty.subst_shiftV_one_closed hη.1]
    exact hmu.shift_withSelf ol
  have hη' : ObservationEnvModel.MathCtxSubst cons ι ts ((ηΓ.withSelf ol).withSelf or) (bindParams Γ [lt, ut]) := by
    rw [bindParams_two]
    exact (hη.extend hml).extend hmu'
  have hΦ' : ∀ x ∈ liftMany 2 Φ, x.interpret ι ((ηΓ.withSelf ol).withSelf or) = true := by
    intro x hx'
    have hx2 : x ∈ (Φ.map Pred.lift).map Pred.lift := hx'
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx2
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    rw [Pred.interpret_lift_withSelf, Pred.interpret_lift_withSelf]
    exact hΦ z hz
  have hctx' : CheckFormation.CtxSupport q.formation.atoms (bindParams Γ [lt, ut]) := by
    rw [bindParams_two]
    exact (hctx.extend hls).extend ((Ty.support_shiftV_iff _ _ _ _).mpr hus)
  have hga : CheckArguments.ElemGuidesSupport q.formation.atoms (hh.args 0) := by
    unfold Check.Hints.args
    cases h0 : hh.arguments[0]? with
    | none => simp [CheckArguments.ElemGuidesSupport]
    | some gs0 => exact hhs.arguments gs0 (List.mem_of_getElem? h0)
  rw [hgs] at hga
  simp only [CheckArguments.ElemGuidesSupport, CheckArguments.ElemGuide.Support] at hga
  obtain ⟨⟨hbb, hg, hc1⟩, ⟨hbb', hg', hc2⟩, -⟩ := hga
  simp only [hr] at hcs1 hcs2
  have hm1 := CheckOpenArguments.arg_var_math_open (cons := cons) (ts := ts) hr (by decide : 1 < 2) hctx' hη' hΦ' g _ bb hbb hg
    harg1
  have hm2 := CheckOpenArguments.arg_var_math_open (cons := cons) (ts := ts) hr (by decide : 0 < 2) hctx' hη' hΦ' g' _ bb' hbb' hg'
    harg2
  simp only [PrimSig.tel] at hT hb1
  cases hns : psig.names with
  | nil => simp [hns, signatureTel, CheckFormation.instTel, CheckFormation.instRangeTel, Tel.rawBind, Tel.normWith,
      Tel.shiftV] at hT
  | cons n0 ns =>
  cases hps : psig.params with
  | nil => simp [hns, hps, signatureTel, CheckFormation.instTel, CheckFormation.instRangeTel, Tel.rawBind,
      Tel.normWith, Tel.shiftV] at hT
  | cons p0 ps =>
  simp only [hns, hps, signatureTel, CheckFormation.instTel, CheckFormation.instRangeTel, Tel.rawBind, Tel.normWith,
    Tel.shiftV, Tel.param.injEq] at hT
  obtain ⟨-, rfl, rfl⟩ := hT
  intro hall
  refine ⟨?_, ?_⟩
  · have hs0 : p0.sort? = some .integer := hall p0 (by simp)
    have hsa := Ty.sort?_inst_chain q.formation.atoms (SubstEnv.rangesOnly []) (typeEnvAt 0 ts' []) 2 0 p0
      (by rw [hs0]; rfl)
    rw [hs0] at hsa
    have hm := LeCertificate.checkAs_math_transfer_subst hD hbb (Ty.support_of_sort_integer _ _ hsa) hc1 hcs1 hη' hΦ'
      _ hm1
    exact MathMeaning.integer_of_sort hm hsa
  · cases ns with
    | nil => simp [signatureTel, Tel.rawBind, Tel.normWith, Tel.shiftV, CheckFormation.bindValueTel] at hb1
    | cons n1 ns' =>
    cases ps with
    | nil => simp [signatureTel, Tel.rawBind, Tel.normWith, Tel.shiftV, CheckFormation.bindValueTel] at hb1
    | cons p1 ps' =>
    have hs1 : p1.sort? = some .integer := hall p1 (by simp)
    simp only [signatureTel, Tel.rawBind, Tel.normWith, Tel.shiftV, CheckFormation.bindValueTel,
      Tel.param.injEq] at hb1
    obtain ⟨-, ha1, -⟩ := hb1
    have hsb : a1.sort? = some .integer := by
      first | rw [← ha1] | rw [ha1]
      apply Ty.sort?_normWith_rawBind
      rw [Ty.sort?_shiftV]
      apply Ty.sort?_normWith_rawBind
      apply Ty.sort?_normWith_rawBind
      exact hs1
    have hm := LeCertificate.checkAs_math_transfer_subst hD hbb' (Ty.support_of_sort_integer _ _ hsb) hc2 hcs2 hη' hΦ'
      _ hm2
    exact MathMeaning.integer_of_sort hm hsb


/-! ### 演算子の数学の読みの事実

符号の反転と二項演算の数学の読みの事実を検査器の組についての命題として置く。閉じた経路の検査器では既存の事実から、
開いた経路の検査器では、頭の探索と依存列の具体化の対応（`CheckOpenArguments.head_primName_nil_tel_closed`）を通した
開いた経路の版から得る。開いた経路の頭の探索は依存列の支持を検査しないので、検査の入力の健全性と被演算子の型の支持を
前提に置く。 -/

private theorem guideSupport_one_opK {s : List Atom} {r : Check.Rule} {h : Check.Hints} {g' : Check.Guide}
    (hs : (Check.Guide.node r h [g']).Support s) : h.Support s ∧ g'.Support s := by
  simp only [Check.Guide.Support, Check.GuidesSupport] at hs
  exact ⟨hs.1, hs.2.1⟩

/-- 演算子の数学の読みの事実: 層を外した案内での括弧・定数・符号の反転の式の案内の形と、符号の反転と二項演算の数学の読み。 -/
structure ReflectChecker.MathOpSpec (K : ReflectChecker) : Prop where
  paren_peeled : ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {x : Expr} {a : Ty} {ε : Eff} {g : Check.Guide},
    g.reflectPeel = g → K.checkExprAt q rows Δ C Γ Φ R p path (.paren x) a ε g = true →
    ∃ hh ge, g = .node .E_Paren hh [ge]
  const_peeled : ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {t : Ty} {x : Expr} {a : Ty} {ε : Eff} {g : Check.Guide},
    g.reflectPeel = g → K.checkExprAt q rows Δ C Γ Φ R p path (.constE t x) a ε g = true →
    ∃ hh ge, g = .node .E_Const hh [ge]
  neg_peeled : ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {t : Ty} {x : Expr} {a : Ty} {ε : Eff} {g : Check.Guide},
    g.reflectPeel = g → K.checkExprAt q rows Δ C Γ Φ R p path (.neg t x) a ε g = true →
    ∃ hh ge, g = .node .E_Neg hh [ge]
  neg : ∀ {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty} {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {t : Ty} {x : Expr} {a : Ty} {ε : Eff}
    {hh : Check.Hints} {gx : Check.Guide},
    q.Sound → t.Support (· ∈ q.formation.atoms) →
    q.reading = .math → DataTransport cons ι q.D.core → ReflectOpMathAgree q →
    t.reflectInteger = true → a.Support (· ∈ q.formation.atoms) → hh.Support q.formation.atoms →
    K.checkExprAt q rows Δ C Γ Φ R p path (.neg t x) a ε (.node .E_Neg hh [gx]) = true →
    ∀ {ηΓ : ObservationEnvModel}, ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ →
    (∀ x ∈ Φ, x.interpret ι ηΓ = true) →
    ∃ lt, hh.operatorTypes [t] = [lt] ∧ K.checkExprAt q rows Δ C Γ Φ R .other (Check.child path 0) x lt ε gx = true ∧
      ∀ o, MathMeaning cons ι ηΓ (lt.subst ts []) o →
        MathMeaning cons ι ηΓ (a.subst ts []) (some (.integer (-Observation.integerD o)))
  binary : ∀ {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty} {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {op : BinOp} {t : Ty} {l r : Expr}
    {a : Ty} {ε : Eff} {hh : Check.Hints} {gl gr : Check.Guide},
    q.Sound → t.Support (· ∈ q.formation.atoms) →
    q.reading = .math → DataTransport cons ι q.D.core →
    a.Support (· ∈ q.formation.atoms) → hh.Support q.formation.atoms →
    K.checkExprAt q rows Δ C Γ Φ R p path (.binary op t l r) a ε (.node .E_Binary hh [gl, gr]) = true →
    ∀ {ηΓ : ObservationEnvModel}, ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ →
    (∀ x ∈ Φ, x.interpret ι ηΓ = true) →
    ∃ b ts' sg lt ut, q.opPrim (.binary op) t = some (b, ts') ∧ q.B.sig b = some sg ∧ hh.operatorTypes [t, t] = [lt, ut] ∧
      K.checkExprAt q rows Δ C Γ Φ R .other (Check.child path 0) l lt ε gl = true ∧
      K.checkExprAt q rows Δ C Γ Φ R .other (Check.child path 1) r ut ε gr = true ∧
      ∃ rt, opRetTy2 q.formation sg ts' = some rt ∧
        ((rt.Support (· ∈ q.formation.atoms)) →
        ∀ ol or v, MathMeaning cons ι ηΓ (lt.subst ts []) ol → MathMeaning cons ι ηΓ (ut.subst ts []) or →
          MathMeaning cons ι ((ηΓ.withSelf ol).withSelf or) (rt.subst ts []) v →
          MathMeaning cons ι ηΓ (a.subst ts []) v)
  operands : ∀ {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty} {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {op : BinOp} {t : Ty} {l r : Expr}
    {a : Ty} {ε : Eff} {hh : Check.Hints} {gl gr : Check.Guide},
    q.Sound → t.Support (· ∈ q.formation.atoms) →
    q.reading = .math → DataTransport cons ι q.D.core →
    CheckFormation.CtxSupport q.formation.atoms Γ → hh.Support q.formation.atoms →
    K.checkExprAt q rows Δ C Γ Φ R p path (.binary op t l r) a ε (.node .E_Binary hh [gl, gr]) = true →
    ∀ {ηΓ : ObservationEnvModel}, ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ →
    (∀ x ∈ Φ, x.interpret ι ηΓ = true) →
    ∃ b ts' sg lt ut, q.opPrim (.binary op) t = some (b, ts') ∧ q.B.sig b = some sg ∧
      hh.operatorTypes [t, t] = [lt, ut] ∧
      (lt.Support (· ∈ q.formation.atoms) → ut.Support (· ∈ q.formation.atoms) →
        ∀ ol or, MathMeaning cons ι ηΓ (lt.subst ts []) ol → MathMeaning cons ι ηΓ (ut.subst ts []) or →
          (∀ p ∈ sg.params, p.sort? = some .integer) → (∃ n, ol = some (.integer n)) ∧ ∃ n, or = some (.integer n))

/-- 閉じた経路の検査器は、演算子の数学の読みの事実を満たす。 -/
theorem Check.reflectChecker_mathOpSpec : Check.reflectChecker.MathOpSpec where
  paren_peeled := by
    intro q rows Δ C Γ Φ R p path x a ε g hp hc
    obtain ⟨hh, ge, h, -⟩ := Check.checkExprAt_paren_peeled_inv hp hc
    exact ⟨hh, ge, h⟩
  const_peeled := by
    intro q rows Δ C Γ Φ R p path t x a ε g hp hc
    exact Check.checkExprAt_constE_peeled_inv hp hc
  neg_peeled := by
    intro q rows Δ C Γ Φ R p path t x a ε g hp hc
    exact Check.checkExprAt_neg_peeled_inv hp hc
  neg := by
    intro cons ι ts q rows Δ C Γ Φ R p path t x a ε hh gx _ _ hr hD hops hint ha hhs hc ηΓ hη hΦ
    exact Check.checkExprAt_neg_math (p := p) hr hD hops hint ha hhs hc hη hΦ
  binary := by
    intro cons ι ts q rows Δ C Γ Φ R p path op t l r a ε hh gl gr _ _ hr hD ha hhs hc ηΓ hη hΦ
    exact Check.checkExprAt_binary_math (p := p) hr hD ha hhs hc hη hΦ
  operands := by
    intro cons ι ts q rows Δ C Γ Φ R p path op t l r a ε hh gl gr _ _ hr hD hctx hhs hc ηΓ hη hΦ
    exact Check.checkExprAt_binary_operands (p := p) hr hD hctx hhs hc hη hΦ

set_option hygiene false in
local macro "peeled_inv_open_tac" : tactic => `(tactic| (
  cases g with
  | unknown => rw [CheckOpen.checkExprAt.eq_def] at hc; simp at hc
  | failure _ => rw [CheckOpen.checkExprAt.eq_def] at hc; simp at hc
  | node r hh cs =>
    rw [CheckOpen.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨_, hc⟩ := hc
    cases r
    all_goals first | (simp at hc; done) | (simp [dictValueSig] at hc; done) | skip
    all_goals first
      | (match cs with
          | [g'] =>
            first
              | exact ⟨hh, g', rfl, by simpa using hc⟩
              | exact ⟨hh, g', rfl⟩
              | (exfalso
                 simp only [Check.Guide.reflectPeel] at hp
                 have h1 := Check.Guide.reflectPeel_sizeOf g'
                 rw [hp] at h1
                 simp only [Check.Guide.node.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec] at h1
                 omega)
          | [] => simp at hc
          | _ :: _ :: _ => simp at hc)))

/-- 開いた経路の検査器は、演算子の数学の読みの事実を満たす。 -/
theorem CheckOpen.reflectChecker_mathOpSpec : CheckOpen.reflectChecker.MathOpSpec where
  paren_peeled := by
    intro q rows Δ C Γ Φ R p path x a ε g hp hc
    change CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.paren x) a ε g = true at hc
    peeled_inv_open_tac
  const_peeled := by
    intro q rows Δ C Γ Φ R p path t x a ε g hp hc
    change CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.constE t x) a ε g = true at hc
    peeled_inv_open_tac
  neg_peeled := by
    intro q rows Δ C Γ Φ R p path t x a ε g hp hc
    change CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.neg t x) a ε g = true at hc
    peeled_inv_open_tac
  neg := by
    intro cons ι ts q rows Δ C Γ Φ R p path t x a ε hh gx hq ht hr hD hops hint ha hhs hc ηΓ hη hΦ
    exact CheckOpen.checkExprAt_neg_math (p := p) hr hD hops hint ha hhs hq ht hc hη hΦ
  binary := by
    intro cons ι ts q rows Δ C Γ Φ R p path op t l r a ε hh gl gr hq ht hr hD ha hhs hc ηΓ hη hΦ
    exact CheckOpen.checkExprAt_binary_math (p := p) hr hD ha hhs hq ht hc hη hΦ
  operands := by
    intro cons ι ts q rows Δ C Γ Φ R p path op t l r a ε hh gl gr hq ht hr hD hctx hhs hc ηΓ hη hΦ
    exact CheckOpen.checkExprAt_binary_operands (p := p) hr hD hctx hhs hq ht hc hη hΦ

section
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}

/-- 篩の層（`E_Refine`）と部分型の層（`E_Sub`）を外す: 層を外した案内での検査が観測 `obs` で検査の型の意味を満たし、式の値の
項の解釈が `obs` であれば、全ての案内での検査が `obs` で検査の型の意味を満たす（検査器の版）。 -/
theorem ReflectChecker.layers_math {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec) {cons : ConName → Option ConDecl} {e : Expr} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    {path' : List Nat} (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) {obs : Option Observation}
    (hval : ∀ v t, e.valueOf? = some v → v.toTerm? = some t → t.interpret ι ηΓ = obs)
    (hnode : ∀ (g : Check.Guide) (a : Ty) (ε : Eff), g.reflectPeel = g → a.Support (· ∈ q.formation.atoms) →
      g.Support q.formation.atoms → K.checkExprAt q rows Δ C Γ Φ R p path' e a ε g = true →
      MathMeaning cons ι ηΓ (a.subst ts []) obs) :
    (g : Check.Guide) → (a : Ty) → (ε : Eff) → a.Support (· ∈ q.formation.atoms) →
    g.Support q.formation.atoms → K.checkExprAt q rows Δ C Γ Φ R p path' e a ε g = true →
    MathMeaning cons ι ηΓ (a.subst ts []) obs
  | g, a, ε, ha, hg, hc => by
    rcases Check.Guide.reflectPeel_cases g with he | ⟨r, h, g', hr', hgeq, he⟩
    · exact hnode g a ε he ha hg hc
    · rw [hgeq] at hc hg
      obtain ⟨hh, hg'⟩ := guideSupport_one_opK hg
      rcases hr' with rfl | rfl | rfl
      · obtain ⟨v, t', hv, ht', rfl, hc', hpf⟩ := hK.refine ha hh hc
        have hv' : t'.interpret ι ηΓ = obs := hval v t' hv ht'
        have ih := ReflectChecker.layers_math hK hS hr hD hη hΦ hval hnode g' (h.ty 0) ε (hh.ty 0) hg' hc'
        rw [hr] at hpf
        have hgoal := LogicCertificate.checkAt_math_holds_subst hpf hη hΦ
        rw [Pred.interpret_open] at hgoal
        rw [← hv'] at ih ⊢
        exact MathMeaning.subst_refined_iff.mpr ⟨ih, (Pred.interpret_conjuncts _ _).mp hgoal⟩
      · obtain ⟨hc', hs⟩ := hK.sub hc
        simp only [Check.subtype, hr] at hs
        have htr := LeCertificate.checkAs_math_transfer_subst hD (hh.ty 0) ha (hh.le 0) hs hη hΦ
        exact htr _ (ReflectChecker.layers_math hK hS hr hD hη hΦ hval hnode g' (h.ty 0) (h.eff 0) (hh.ty 0) hg' hc')
      · rw [hS.layer_mismatch.1] at hc
        cases hc
termination_by g => sizeOf g
decreasing_by
  all_goals simp_wf
  all_goals subst hgeq
  all_goals (try simp)
  all_goals (try omega)

/-- 整数の定数の式の検査の型の数学の意味: 写しが整数の定数と読む式（`Expr.reflectIntegerConstant?`）の検査が通れば、定数の
整数の観測は検査の型の意味を満たす。定数の式（`E_Const`）の中は、局所を全て隠した文脈と事実の無い前提で検査する（検査器の版）。 -/
theorem ReflectChecker.intConst_math {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec) (hC : K.ControlSpec)
    (hLf : K.MathLeafSpec) (hO : K.MathOpSpec) {cons : ConName → Option ConDecl} (x : Expr) {k : Int} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    {path : List Nat} {a : Ty} {ε : Eff} {g : Check.Guide} {ηΓ : ObservationEnvModel}
    (hq : q.Sound) (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hops : ReflectOpMathAgree q)
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ y ∈ Φ, y.interpret ι ηΓ = true)
    (hk : x.reflectIntegerConstant? = some k) (hes : Check.ExprSupport q x) (ha : a.Support (· ∈ q.formation.atoms))
    (hg : g.Support q.formation.atoms) (hc : K.checkExprAt q rows Δ C Γ Φ R p path x a ε g = true) :
    MathMeaning cons ι ηΓ (a.subst ts []) (some (.integer k)) := by
  refine ReflectChecker.layers_math hK hS hr hD hη hΦ
    (fun v t hv ht => Expr.reflectIntegerConstant?_value ηΓ x hk v t hv ht) ?_ g a ε ha hg hc
  intro g' a' ε' hp ha' hg' hc'
  clear hc hg
  have hk0 := hk
  cases x
  all_goals first | (simp [Expr.reflectIntegerConstant?] at hk; done) | skip
  case paren e =>
    obtain ⟨hh, ge, rfl⟩ := hO.paren_peeled hp hc'
    have hce := hS.paren_inv (h := hh) (ge := ge) hc'
    exact ReflectChecker.intConst_math hK hS hC hLf hO e hq hr hD hops hη hΦ (by simpa [Expr.reflectIntegerConstant?] using hk)
      hes ha' (guideSupport_one_opK hg').2 hce
  case constE t body =>
    obtain ⟨hh, gb, rfl⟩ := hO.const_peeled hp hc'
    obtain ⟨hta, hcb⟩ := hC.const_inv (Δ := Δ) (Φ := Φ) (p := p) (hh := hh) (gb := gb) hc'
    have hta := (CheckCompare.rawTyEq_spec hes.1 ha').mp hta
    subst hta
    simp only [Expr.reflectIntegerConstant?] at hk
    split at hk
    · exact ReflectChecker.intConst_math hK hS hC hLf hO body (q := q.forConstant path) (Check.Input.forConstant_sound hq path) hr hD hops (ObservationEnvModel.MathCtxSubst.hide hη) (fun _ hy => by cases hy) hk hes.2
        hes.1 (guideSupport_one_opK hg').2 hcb
    · cases hk
  case neg t y =>
    obtain ⟨hh, gy, rfl⟩ := hO.neg_peeled hp hc'
    simp only [Expr.reflectIntegerConstant?] at hk
    split at hk
    · rename_i hint
      obtain ⟨k', hk', rfl⟩ := Option.map_eq_some_iff.mp hk
      have hs := guideSupport_one_opK hg'
      obtain ⟨lt, hlt, hcy, hfin⟩ := hO.neg hq hes.1 hr hD hops hint ha' hs.1 hc' hη hΦ
      have hlts : lt.Support (· ∈ q.formation.atoms) := by
        have h1 := hs.1.operatorTypes (show Ty.SupportList (· ∈ q.formation.atoms) [t] from ⟨hes.1, trivial⟩)
        rw [hlt] at h1
        exact h1.1
      have hm := ReflectChecker.intConst_math hK hS hC hLf hO y hq hr hD hops hη hΦ hk' hes.2 hlts hs.2 hcy
      simpa [Observation.integerD] using hfin _ hm
    · cases hk
  case literal l =>
    cases l <;> simp only [Expr.reflectIntegerConstant?, reduceCtorEq] at hk <;>
    · have h1 := Expr.reflectIntegerConstant?_value (ι := ι) ηΓ _ hk0 _ _ rfl rfl
      have h2 := ReflectChecker.leaf_mathValue (cons := cons) hK hS hLf rfl hr hD hη hΦ rfl g' a' ε' ha' hg' hc'
      first | (rw [h1] at h2; exact h2) | simpa [h1] using h2
  all_goals
    have h1 := Expr.reflectIntegerConstant?_value (ι := ι) ηΓ _ hk0 _ _ rfl rfl
    have h2 := ReflectChecker.leaf_mathValue (cons := cons) hK hS hLf rfl hr hD hη hΦ rfl g' a' ε' ha' hg' hc'
    first | (rw [h1] at h2; exact h2) | simpa [h1] using h2
termination_by x

/-- 符号の反転（`E_Neg`）: 子の言明から、式の言明を得る。被演算子が整数の定数の式なら、写しは定数の符号を反転した値で、
その観測は整数の定数の式の検査の型の意味（`Check.checkExprAt_intConst_math`）から得る（検査器の版）。 -/
theorem Expr.MathMeaningAtInK.neg {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec) (hC : K.ControlSpec)
    (hLf : K.MathLeafSpec) (hO : K.MathOpSpec) {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {t : Ty} {x : Expr} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {η : ObservationEnvModel}
    (hq : q.Sound) (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (hops : ReflectOpMathAgree q) (hes : Check.ExprSupport q (.neg t x)) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ihx : Expr.MathMeaningAtInK K Obs cons ι ts η Q B x q rows Δ C Γ Φ R .other E path ηΓ) :
    Expr.MathMeaningAtInK K Obs cons ι ts η Q B (.neg t x) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeledK hK hS hr hD hη hΦ (Expr.reflectReadsPeeled_neg B t x)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hp ha hg hc ho hObs hcvr
  obtain ⟨hh, gx, rfl⟩ := hO.neg_peeled hp hc
  have hs := guideSupport_one_opK hg
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  have hgs' : gs = [gx] := by
    rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨rr, hh', -, hn, -⟩
    · rw [hp] at hu
      cases hu
    · rw [hp] at hn
      cases hn
      rfl
  subst hgs'
  split at ho
  · cases ho
  rename_i hint
  have hint : t.reflectInteger = true := by simpa using hint
  obtain ⟨lt, hlt, hcx, hfin⟩ := hO.neg hq hes.1 hr hD hops hint ha hs.1 hc hη hΦ
  have hlts : lt.Support (· ∈ q.formation.atoms) := by
    have h1 := hs.1.operatorTypes (show Ty.SupportList (· ∈ q.formation.atoms) [t] from ⟨hes.1, trivial⟩)
    rw [hlt] at h1
    exact h1.1
  split at ho
  · rename_i k hk
    cases ho
    have hm := ReflectChecker.intConst_math hK hS hC hLf hO x hq hr hD hops hη hΦ hk hes.2 hlts hs.2 hcx
    exact reflectCasesMeaning_single (by simp [Term.CallsAll])
      (by simpa [Term.interpret, Observation.integerD] using hfin _ hm)
  · obtain ⟨ox, hox, ho⟩ := Option.bind_eq_some_iff.mp ho
    obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp ho
    have hmx := ihx (Check.child path' 0) gx lt ε ox hlts hs.2 hcx hox (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
    refine reflectCombine_meaning (Ms := [MathMeaning cons ι ηΓ (lt.subst ts [])]) (.cons hmx .nil) ?_ ?_ hcs
    · intro xs v hx hb t' ht'
      rcases xs with _ | ⟨⟨oa, sa⟩, _ | ⟨_, _⟩⟩ <;> (try simp at hb)
      rcases oa with _ | a1 <;> simp at hb
      obtain ⟨-, rfl⟩ := hb
      have h1 := hx (some a1, sa) (by simp) a1 rfl
      simp only [Option.some.injEq] at ht'
      subst ht'
      simp [Term.CallsAll, h1]
    · intro xs v hx hb
      rcases xs with _ | ⟨⟨oa, sa⟩, _ | ⟨_, _⟩⟩ <;> (try simp at hb)
      rcases oa with _ | a1 <;> simp at hb
      obtain ⟨-, rfl⟩ := hb
      have h1 : MathMeaning cons ι ηΓ (lt.subst ts []) (a1.interpret ι η) := by
        cases hx with
        | cons h1 _ => simpa using h1
      exact ⟨by simpa [Term.interpret] using hfin _ h1, by simp⟩

/-- 乗算（`E_Binary`）: 二つの子の言明から、式の言明を得る。写しは、整数の定数の被演算子の側を係数にした、他方の被演算子の
値の項の倍（`Term.scale`）である。定数の側の観測は、整数の定数の式の検査の型の意味（`Check.checkExprAt_intConst_math`）から
得る（検査器の版）。 -/
theorem Expr.MathMeaningAtInK.binary_mul {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec) (hC : K.ControlSpec)
    (hLf : K.MathLeafSpec) (hO : K.MathOpSpec) {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {t : Ty} {l r : Expr} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {η : ObservationEnvModel}
    (hq : q.Sound) (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (hops : ReflectOpMathAgree q) (hes : Check.ExprSupport q (.binary .mul t l r)) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ihl : Expr.MathMeaningAtInK K Obs cons ι ts η Q B l q rows Δ C Γ Φ R .other E path ηΓ)
    (ihr : Expr.MathMeaningAtInK K Obs cons ι ts η Q B r q rows Δ C Γ Φ R .other E path ηΓ) :
    Expr.MathMeaningAtInK K Obs cons ι ts η Q B (.binary .mul t l r) q rows Δ C Γ Φ R p E path ηΓ := by
  have ht : t.Support (· ∈ q.formation.atoms) := hes.1
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeledK hK hS hr hD hη hΦ (Expr.reflectReadsPeeled_binary B .mul t l r)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hp ha hg hc ho hObs hcvr
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  have ho' : (if !t.reflectInteger then none
      else match l.reflectIntegerConstant?, r.reflectIntegerConstant? with
        | some k, _ => (r.reflectCases? B E path (reflectChild gs 1)).bind fun or =>
            (reflectCombine [or.cases] fun
              | [(some b, sb)] => if sb == .sort .integer then some (some (.scale k b), .sort .integer) else none
              | _ => none).map fun cs => { cases := cs, obligations := or.obligations }
        | none, some k => (l.reflectCases? B E path (reflectChild gs 0)).bind fun ol =>
            (reflectCombine [ol.cases] fun
              | [(some a, sa)] => if sa == .sort .integer then some (some (.scale k a), .sort .integer) else none
              | _ => none).map fun cs => { cases := cs, obligations := ol.obligations }
        | none, none => none) = some o := ho
  clear ho
  split at ho'
  · cases ho'
  rename_i hint
  have hint : t.reflectInteger = true := by simpa using hint
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨rr, hh, hrr, hn, hl⟩
  · rw [hp] at hu
    subst hu
    rw [hS.unknown.1] at hc
    cases hc
  rw [hp] at hn
  subst hn
  simp only [List.mem_singleton] at hrr
  subst hrr
  match gs, hl with
  | [gl, gr], _ =>
    have hs : hh.Support q.formation.atoms ∧ gl.Support q.formation.atoms ∧ gr.Support q.formation.atoms := by
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      exact ⟨hg.1, hg.2.1, hg.2.2.1⟩
    obtain ⟨b, ts', sg, lt, ut, hopr, hsg, hlu, hcl, hcr, rt, hrt, hfin⟩ :=
      hO.binary hq ht hr hD ha hs.1 hc hη hΦ
    have hlus : lt.Support (· ∈ q.formation.atoms) ∧ ut.Support (· ∈ q.formation.atoms) := by
      have h1 := hs.1.operatorTypes (show Ty.SupportList (· ∈ q.formation.atoms) [t, t] from ⟨ht, ht, trivial⟩)
      rw [hlu] at h1
      exact ⟨h1.1, h1.2.1⟩
    have hslot : reflectOpResultSlot (.binary .mul) t = some (.fixed .integer) := by
      simp [reflectOpResultSlot, hint]
    obtain ⟨hsa, hmm⟩ := hops (.binary .mul) t _ b ts' sg hslot hopr hsg rt hrt
    have hcalls : ∀ (k : Int) (xs : List ReflectValue) (v : ReflectValue),
        (∀ x ∈ xs, ∀ t, x.1 = some t → t.CallsAll Q) →
        ((fun
          | [(some b, sb)] => if sb == .sort .integer then some (some (Term.scale k b), ErasedTy.sort .integer) else none
          | _ => none) : List ReflectValue → Option ReflectValue) xs = some v →
        ∀ t, v.1 = some t → t.CallsAll Q := by
      intro k xs v hx hb t' ht'
      rcases xs with _ | ⟨⟨oa, sa⟩, _ | ⟨_, _⟩⟩ <;> (try simp at hb)
      rcases oa with _ | a1 <;> simp at hb
      obtain ⟨-, rfl⟩ := hb
      have h1 := hx (some a1, sa) (by simp) a1 rfl
      simp only [Option.some.injEq] at ht'
      subst ht'
      simp [Term.CallsAll, h1]
    cases hk : l.reflectIntegerConstant? with
    | some k =>
      rw [hk] at ho'
      obtain ⟨or, hor, ho'⟩ := Option.bind_eq_some_iff.mp ho'
      obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp ho'
      have hml := ReflectChecker.intConst_math hK hS hC hLf hO l hq hr hD hops hη hΦ hk hes.2.1 hlus.1 hs.2.1 hcl
      have hmr := ihr (Check.child path' 1) gr ut ε or hlus.2 hs.2.2 hcr hor (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
      refine reflectCombine_meaning (Ms := [MathMeaning cons ι ηΓ (ut.subst ts [])]) (.cons hmr .nil)
        (hcalls k) ?_ hcs
      intro xs v hx hb
      rcases xs with _ | ⟨⟨oa, sa⟩, _ | ⟨_, _⟩⟩ <;> (try simp at hb)
      rcases oa with _ | a1 <;> simp at hb
      obtain ⟨-, rfl⟩ := hb
      have h2 : MathMeaning cons ι ηΓ (ut.subst ts []) (a1.interpret ι η) := by
        cases hx with
        | cons h2 _ => simpa using h2
      refine ⟨?_, by simp⟩
      have hv := (hmm cons ι ηΓ ts (some (.integer k)) (a1.interpret ι η) k).1
      refine hfin hsa _ _ _ hml h2 ?_
      simpa [Term.interpret, ObservationEnvModel.withSelf] using hv
    | none =>
    cases hk2 : r.reflectIntegerConstant? with
    | none => rw [hk, hk2] at ho'; cases ho'
    | some k =>
      rw [hk, hk2] at ho'
      obtain ⟨ol, hol, ho'⟩ := Option.bind_eq_some_iff.mp ho'
      obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp ho'
      have hml := ihl (Check.child path' 0) gl lt ε ol hlus.1 hs.2.1 hcl hol (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
      have hmr := ReflectChecker.intConst_math hK hS hC hLf hO r hq hr hD hops hη hΦ hk2 hes.2.2 hlus.2 hs.2.2 hcr
      refine reflectCombine_meaning (Ms := [MathMeaning cons ι ηΓ (lt.subst ts [])]) (.cons hml .nil)
        (hcalls k) ?_ hcs
      intro xs v hx hb
      rcases xs with _ | ⟨⟨oa, sa⟩, _ | ⟨_, _⟩⟩ <;> (try simp at hb)
      rcases oa with _ | a1 <;> simp at hb
      obtain ⟨-, rfl⟩ := hb
      have h1 : MathMeaning cons ι ηΓ (lt.subst ts []) (a1.interpret ι η) := by
        cases hx with
        | cons h1 _ => simpa using h1
      refine ⟨?_, by simp⟩
      have hv := (hmm cons ι ηΓ ts (a1.interpret ι η) (some (.integer k)) k).2
      refine hfin hsa _ _ _ h1 hmr ?_
      simpa [Term.interpret, ObservationEnvModel.withSelf] using hv
  | [], h => cases h
  | [_], h => cases h
  | _ :: _ :: _ :: _, h => cases h

/-- 加算と減算（`E_Binary`）: 二つの子の言明から、式の言明を得る。写しの値は二つの被演算子の値の項の和（減算は右の符号を
反転した和）であり、その解釈は、演算子の表が選んだ組込みの署名の結果の型の意味を満たす（`ReflectOpMathAgree`）（検査器の版）。 -/
theorem Expr.MathMeaningAtInK.binary_addSub {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    (hO : K.MathOpSpec) {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {op : BinOp} {t : Ty} {l r : Expr} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hop : op = .add ∨ op = .sub) (hq : q.Sound) (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (hops : ReflectOpMathAgree q) (hes : Check.ExprSupport q (.binary op t l r)) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ihl : Expr.MathMeaningAtInK K Obs cons ι ts η Q B l q rows Δ C Γ Φ R .other E path ηΓ)
    (ihr : Expr.MathMeaningAtInK K Obs cons ι ts η Q B r q rows Δ C Γ Φ R .other E path ηΓ) :
    Expr.MathMeaningAtInK K Obs cons ι ts η Q B (.binary op t l r) q rows Δ C Γ Φ R p E path ηΓ := by
  have ht : t.Support (· ∈ q.formation.atoms) := hes.1
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeledK hK hS hr hD hη hΦ (Expr.reflectReadsPeeled_binary B op t l r)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hp ha hg hc ho hObs hcvr
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  have hcmp : reflectComparison? op = none := by rcases hop with rfl | rfl <;> rfl
  have ho' : (if !t.reflectInteger then none
      else (l.reflectCases? B E path (reflectChild gs 0)).bind fun ol =>
        (r.reflectCases? B E path (reflectChild gs 1)).bind fun or =>
        (reflectCombine [ol.cases, or.cases] fun
          | [(some a, sa), (some b, sb)] => if sa == .sort .integer && sb == .sort .integer then
              some (some (if op == .add then .add a b else .add a (.neg b)), .sort .integer) else none
          | _ => none).map fun cs => { cases := cs, obligations := ol.obligations ++ or.obligations }) = some o := by
    rcases hop with rfl | rfl <;> exact ho
  clear ho
  split at ho'
  · cases ho'
  rename_i hint
  have hint : t.reflectInteger = true := by simpa using hint
  obtain ⟨ol, hol, ho'⟩ := Option.bind_eq_some_iff.mp ho'
  obtain ⟨or, hor, ho'⟩ := Option.bind_eq_some_iff.mp ho'
  obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp ho'
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨rr, hh, hrr, hn, hl⟩
  · rw [hp] at hu
    subst hu
    rw [hS.unknown.1] at hc
    cases hc
  · rw [hp] at hn
    subst hn
    simp only [List.mem_singleton] at hrr
    subst hrr
    match gs, hl with
    | [gl, gr], _ =>
      have hs : hh.Support q.formation.atoms ∧ gl.Support q.formation.atoms ∧ gr.Support q.formation.atoms := by
        simp only [Check.Guide.Support, Check.GuidesSupport] at hg
        exact ⟨hg.1, hg.2.1, hg.2.2.1⟩
      obtain ⟨b, ts', sg, lt, ut, hopr, hsg, hlu, hcl, hcr, rt, hrt, hfin⟩ :=
        hO.binary hq ht hr hD ha hs.1 hc hη hΦ
      have hlus : lt.Support (· ∈ q.formation.atoms) ∧ ut.Support (· ∈ q.formation.atoms) := by
        have h1 := hs.1.operatorTypes (show Ty.SupportList (· ∈ q.formation.atoms) [t, t] from ⟨ht, ht, trivial⟩)
        rw [hlu] at h1
        exact ⟨h1.1, h1.2.1⟩
      have hml := ihl (Check.child path' 0) gl lt ε ol hlus.1 hs.2.1 hcl hol (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
      have hmr := ihr (Check.child path' 1) gr ut ε or hlus.2 hs.2.2 hcr hor (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
      have hslot : reflectOpResultSlot (.binary op) t = some (.fixed .integer) := by
        rcases hop with rfl | rfl <;> simp [reflectOpResultSlot, hint]
      have hmean := hops (.binary op) t _ b ts' sg hslot hopr hsg
      refine reflectCombine_meaning
        (Ms := [MathMeaning cons ι ηΓ (lt.subst ts []), MathMeaning cons ι ηΓ (ut.subst ts [])])
        (.cons hml (.cons hmr .nil)) ?_ ?_ hcs
      · intro xs v hx hb t' ht'
        rcases xs with _ | ⟨⟨oa, sa⟩, _ | ⟨⟨ob, sb⟩, _ | ⟨_, _⟩⟩⟩ <;> (try simp at hb)
        rcases oa with _ | a1 <;> rcases ob with _ | b1 <;> simp at hb
        obtain ⟨-, rfl⟩ := hb
        have h1 := hx (some a1, sa) (by simp) a1 rfl
        have h2 := hx (some b1, sb) (by simp) b1 rfl
        simp only [Option.some.injEq] at ht'
        subst ht'
        split <;> simp [Term.CallsAll, h1, h2]
      · intro xs v hx hb
        rcases xs with _ | ⟨⟨oa, sa⟩, _ | ⟨⟨ob, sb⟩, _ | ⟨_, _⟩⟩⟩ <;> (try simp at hb)
        rcases oa with _ | a1 <;> rcases ob with _ | b1 <;> simp at hb
        obtain ⟨-, rfl⟩ := hb
        obtain ⟨h1, h2⟩ : MathMeaning cons ι ηΓ (lt.subst ts []) (a1.interpret ι η) ∧
            MathMeaning cons ι ηΓ (ut.subst ts []) (b1.interpret ι η) := by
          cases hx with
          | cons h1 hx => cases hx with
            | cons h2 _ => exact ⟨by simpa using h1, by simpa using h2⟩
        refine ⟨?_, by simp⟩
        rcases hop with rfl | rfl
        · obtain ⟨hsa, hmm⟩ := hmean rt hrt
          have hv := hmm cons ι ηΓ ts (a1.interpret ι η) (b1.interpret ι η)
          refine hfin hsa _ _ _ h1 h2 ?_
          simpa [Term.interpret, ObservationEnvModel.withSelf] using hv
        · obtain ⟨hsa, hmm⟩ := hmean rt hrt
          have hv := hmm cons ι ηΓ ts (a1.interpret ι η) (b1.interpret ι η)
          refine hfin hsa _ _ _ h1 h2 ?_
          simpa [Term.interpret, ObservationEnvModel.withSelf] using hv
    | [], h => cases h
    | [_], h => cases h
    | _ :: _ :: _ :: _, h => cases h

/-- 商と余り（`E_Binary`）: 左の子の言明と、右の 0 でない整数の定数の式の意味から、式の言明を得る。写しは、左の
値の項と定数への組込みの `intDiv`・`intMod` の適用である。左の観測が整数であることは、署名の仮引数の型の sort が整数である
こと（`ReflectOpMathAgree`）と、被演算子の観測の sort（`Check.checkExprAt_binary_operands`）から得る（検査器の版）。 -/
theorem Expr.MathMeaningAtInK.binary_divMod {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec) (hC : K.ControlSpec)
    (hLf : K.MathLeafSpec) (hO : K.MathOpSpec) {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {op : BinOp} {t : Ty} {l r : Expr} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {η : ObservationEnvModel}
    (hop : op = .intDiv ∨ op = .mod) (hq : q.Sound) (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (hops : ReflectOpMathAgree q)
    (hes : Check.ExprSupport q (.binary op t l r))
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ihl : Expr.MathMeaningAtInK K Obs cons ι ts η Q B l q rows Δ C Γ Φ R .other E path ηΓ) :
    Expr.MathMeaningAtInK K Obs cons ι ts η Q B (.binary op t l r) q rows Δ C Γ Φ R p E path ηΓ := by
  have ht : t.Support (· ∈ q.formation.atoms) := hes.1
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeledK hK hS hr hD hη hΦ (Expr.reflectReadsPeeled_binary B op t l r)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hp ha hg hc ho hObs hcvr
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  have ho' : (if !t.reflectInteger then none
      else match r.reflectIntegerConstant? with
        | some k => if k == 0 then none else (l.reflectCases? B E path (reflectChild gs 0)).bind fun ol =>
            let b : LogicBuiltin := if op == .intDiv then .intDiv else .intMod
            (reflectCombine [ol.cases] fun
              | [(some a, sa)] => if sa == .sort .integer then
                  some (some (.app (.builtin b) b.signature [some a, some (.integer k)]), .sort .integer) else none
              | _ => none).map fun cs => { cases := cs, obligations := ol.obligations }
        | none => none) = some o := by
    rcases hop with rfl | rfl <;> exact ho
  clear ho
  split at ho'
  · cases ho'
  rename_i hint
  have hint : t.reflectInteger = true := by simpa using hint
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨rr, hh, hrr, hn, hl⟩
  · rw [hp] at hu
    subst hu
    rw [hS.unknown.1] at hc
    cases hc
  rw [hp] at hn
  subst hn
  simp only [List.mem_singleton] at hrr
  subst hrr
  match gs, hl with
  | [gl, gr], _ =>
    have hs : hh.Support q.formation.atoms ∧ gl.Support q.formation.atoms ∧ gr.Support q.formation.atoms := by
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      exact ⟨hg.1, hg.2.1, hg.2.2.1⟩
    obtain ⟨b, ts', sg, lt, ut, hopr, hsg, hlu, hcl, hcr, rt, hrt, hfin⟩ :=
      hO.binary hq ht hr hD ha hs.1 hc hη hΦ
    obtain ⟨b2, ts2, sg2, lt2, ut2, hopr2, hsg2, hlu2, hint2⟩ :=
      hO.operands hq ht hr hD hctx hs.1 hc hη hΦ
    rw [hopr] at hopr2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hopr2)
    rw [hsg] at hsg2
    obtain rfl := Option.some.inj hsg2
    rw [hlu] at hlu2
    simp only [List.cons.injEq, and_true] at hlu2
    obtain ⟨rfl, rfl⟩ := hlu2
    have hlus : lt.Support (· ∈ q.formation.atoms) ∧ ut.Support (· ∈ q.formation.atoms) := by
      have h1 := hs.1.operatorTypes (show Ty.SupportList (· ∈ q.formation.atoms) [t, t] from ⟨ht, ht, trivial⟩)
      rw [hlu] at h1
      exact ⟨h1.1, h1.2.1⟩
    have hslot : reflectOpResultSlot (.binary op) t = some (.fixed .integer) := by
      rcases hop with rfl | rfl <;> simp [reflectOpResultSlot, hint]
    have hmean := hops (.binary op) t _ b ts' sg hslot hopr hsg
    cases hk : r.reflectIntegerConstant? with
    | none => rw [hk] at ho'; cases ho'
    | some k =>
    rw [hk] at ho'
    dsimp only at ho'
    have hk0 : k ≠ 0 := by rintro rfl; simp at ho'
    rw [ite_eq_right_iff.mpr (fun h => absurd (by simpa using h) hk0)] at ho'
    obtain ⟨ol, hol, ho'⟩ := Option.bind_eq_some_iff.mp ho'
    obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp ho'
    have hmr := ReflectChecker.intConst_math hK hS hC hLf hO r hq hr hD hops hη hΦ hk hes.2.2 hlus.2 hs.2.2 hcr
    have hml := ihl (Check.child path' 0) gl lt ε ol hlus.1 hs.2.1 hcl hol (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
    refine reflectCombine_meaning (Ms := [MathMeaning cons ι ηΓ (lt.subst ts [])]) (.cons hml .nil) ?_ ?_ hcs
    · intro xs v hx hb t' ht'
      rcases xs with _ | ⟨⟨oa, sa⟩, _ | ⟨_, _⟩⟩ <;> (try simp at hb)
      rcases oa with _ | a1 <;> simp at hb
      obtain ⟨-, rfl⟩ := hb
      have h1 := hx (some a1, sa) (by simp) a1 rfl
      simp only [Option.some.injEq] at ht'
      subst ht'
      split <;> simp [Term.CallsAll, Term.SlotsCallsAll, h1]
    · intro xs v hx hb
      rcases xs with _ | ⟨⟨oa, sa⟩, _ | ⟨_, _⟩⟩ <;> (try simp at hb)
      rcases oa with _ | a1 <;> simp at hb
      obtain ⟨-, rfl⟩ := hb
      have h1 : MathMeaning cons ι ηΓ (lt.subst ts []) (a1.interpret ι η) := by
        cases hx with
        | cons h1 _ => simpa using h1
      refine ⟨?_, by simp⟩
      have hall : ∀ p ∈ sg.params, p.sort? = some .integer := by
        rcases hop with rfl | rfl
        · exact hmean.1
        · exact hmean.1
      obtain ⟨⟨n, hn⟩, -⟩ := hint2 hlus.1 hlus.2 _ _ h1 hmr hall
      refine hfin (by rcases hop with rfl | rfl <;> exact (hmean.2 rt hrt).1) _ _ _ h1 hmr ?_
      rw [hn]
      rcases hop with rfl | rfl
      · simp only [ite_true, Option.bind_some]
        rw [Term.interpret_intDiv hn rfl hk0]
        exact (hmean.2 rt hrt).2 cons ι ηΓ ts n k hk0
      · simp only [reduceCtorEq, ite_false, Option.bind_some]
        rw [Term.interpret_intMod hn rfl hk0]
        exact (hmean.2 rt hrt).2 cons ι ηΓ ts n k hk0

/-- 比較（`E_Binary`）: 二つの子の言明から、式の言明を得る。写しの値は、二つの被演算子の値の項に被演算子の型の sort で作った
比較の述語の真偽である。署名の結果の型の篩の述語は仮引数の型の sort で作り、篩を持つ署名の仮引数の型の sort は被演算子の型の
sort である（`ReflectOpMathAgree`）。被演算子の型は等号と順序を書けるスカラーの sort を持つので、写しの扱う比較である（検査器の版）。 -/
theorem Expr.MathMeaningAtInK.binary_cmp {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    (hO : K.MathOpSpec) {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {op : BinOp} {t : Ty} {l r : Expr} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {η : ObservationEnvModel}
    (hcmp : (reflectComparison? op).isSome = true) (hq : q.Sound) (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (hops : ReflectOpMathAgree q)
    (hes : Check.ExprSupport q (.binary op t l r)) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ihl : Expr.MathMeaningAtInK K Obs cons ι ts η Q B l q rows Δ C Γ Φ R .other E path ηΓ)
    (ihr : Expr.MathMeaningAtInK K Obs cons ι ts η Q B r q rows Δ C Γ Φ R .other E path ηΓ) :
    Expr.MathMeaningAtInK K Obs cons ι ts η Q B (.binary op t l r) q rows Δ C Γ Φ R p E path ηΓ := by
  have ht : t.Support (· ∈ q.formation.atoms) := hes.1
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeledK hK hS hr hD hη hΦ (Expr.reflectReadsPeeled_binary B op t l r)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hp ha hg hc ho hObs hcvr
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  have ho' : ((l.reflectCases? B E path (reflectChild gs 0)).bind fun ol =>
      (r.reflectCases? B E path (reflectChild gs 1)).bind fun or =>
      (reflectCombinePred [ol.cases, or.cases] fun
        | [(some a, sa), (some b, sb)] =>
          if sa == t.erase && sb == t.erase then reflectCompare op t.erase a b else none
        | _ => none).map fun cs => { cases := cs, obligations := ol.obligations ++ or.obligations }) = some o := by
    cases op <;> simp [reflectComparison?] at hcmp <;> exact ho
  clear ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨rr, hh, hrr, hn, hl⟩
  · rw [hp] at hu
    subst hu
    rw [hS.unknown.1] at hc
    cases hc
  rw [hp] at hn
  subst hn
  simp only [List.mem_singleton] at hrr
  subst hrr
  match gs, hl with
  | [gl, gr], _ =>
    have hs : hh.Support q.formation.atoms ∧ gl.Support q.formation.atoms ∧ gr.Support q.formation.atoms := by
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      exact ⟨hg.1, hg.2.1, hg.2.2.1⟩
    obtain ⟨b, ts', sg, lt, ut, hopr, hsg, hlu, hcl, hcr, rt, hrt, hfin⟩ :=
      hO.binary hq ht hr hD ha hs.1 hc hη hΦ
    obtain ⟨ol, hol, ho'⟩ := Option.bind_eq_some_iff.mp ho'
    obtain ⟨or, hor, ho'⟩ := Option.bind_eq_some_iff.mp ho'
    obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp ho'
    have hlus : lt.Support (· ∈ q.formation.atoms) ∧ ut.Support (· ∈ q.formation.atoms) := by
      have h1 := hs.1.operatorTypes (show Ty.SupportList (· ∈ q.formation.atoms) [t, t] from ⟨ht, ht, trivial⟩)
      rw [hlu] at h1
      exact ⟨h1.1, h1.2.1⟩
    have hml := ihl (Check.child path' 0) gl lt ε ol hlus.1 hs.2.1 hcl hol (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
    have hmr := ihr (Check.child path' 1) gr ut ε or hlus.2 hs.2.2 hcr hor (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
    refine reflectCombinePred_meaning
      (Ms := [MathMeaning cons ι ηΓ (lt.subst ts []), MathMeaning cons ι ηΓ (ut.subst ts [])])
      (.cons hml (.cons hmr .nil)) ?_ ?_ hcs
    · intro xs P hx hb
      rcases xs with _ | ⟨⟨oa, sa⟩, _ | ⟨⟨ob, sb⟩, _ | ⟨_, _⟩⟩⟩ <;> (try simp at hb)
      rcases oa with _ | a1 <;> rcases ob with _ | b1 <;> simp at hb
      have h1 := hx (some a1, sa) (by simp) a1 rfl
      have h2 := hx (some b1, sb) (by simp) b1 rfl
      exact reflectCompare_callsAll h1 h2 hb.2
    · intro xs P hx hb
      rcases xs with _ | ⟨⟨oa, sa⟩, _ | ⟨⟨ob, sb⟩, _ | ⟨_, _⟩⟩⟩ <;> (try simp at hb)
      rcases oa with _ | a1 <;> rcases ob with _ | b1 <;> simp at hb
      have hP := hb.2
      obtain ⟨h1, h2⟩ : MathMeaning cons ι ηΓ (lt.subst ts []) (a1.interpret ι η) ∧
          MathMeaning cons ι ηΓ (ut.subst ts []) (b1.interpret ι η) := by
        cases hx with
        | cons h1 hx => cases hx with
          | cons h2 _ => exact ⟨by simpa using h1, by simpa using h2⟩
      obtain ⟨s, hse, hsc⟩ := reflectCompare_sort hP
      have hts : t.sort? = some s := Ty.sort?_of_erase hse
      have hslot : reflectOpResultSlot (.binary op) t = some (.fixed .boolean) := by
        have hsc' : t.reflectScalar = true := by simp [Ty.reflectScalar, Ty.reflectSlot_of_sort hts, hsc]
        cases op <;> simp [reflectComparison?] at hcmp <;> simp [reflectOpResultSlot, hsc']
      have hmean := hops (.binary op) t _ b ts' sg hslot hopr hsg
      have hsome := reflectCompare_isSome op t.erase a1 b1 (.var 1) (.var 0)
      rw [hP, hse] at hsome
      obtain ⟨P', hP'⟩ := Option.isSome_iff_exists.mp hsome.symm
      obtain ⟨hsa, hmm⟩ := ReflectOpRetMeaning.cmp hmean hcmp rt hrt
      have hv := hmm s P' cons ι ηΓ ts (a1.interpret ι η) (b1.interpret ι η) hse hP'
      rw [hse] at hP
      have hi := reflectCompare_interpret (ι := ι) (η := η)
        (η' := (ηΓ.withSelf (a1.interpret ι η)).withSelf (b1.interpret ι η)) hP hP'
        (by simp [Term.interpret, ObservationEnvModel.withSelf]) (by simp [Term.interpret, ObservationEnvModel.withSelf])
      rw [← hi] at hv
      exact hfin hsa _ _ _ h1 h2 hv

end


/-! ### 構成子の呼出しの数学の読みの事実

構成子の呼出し（`E_ConCall`）の数学の読みの事実と、式の列の検査の空の列の分解を、検査器の組についての命題として置く。
開いた経路の検査器では、束縛した変数の列を欄の型の列に照らす検査（`valsTys`）の開いた経路の版から得る。 -/

/-- 依存列に束縛した変数の列を型の列に照らす検査（`valsTys`。構成子の呼出し・リストの式）が通れば、各変数の観測は、照らす
型の数学の意味を満たす（`CheckOpenArguments.arg_var_math_open` と部分型の証明書の転送を列に重ねる）（開いた経路の実引数の検査の版）。 -/
theorem CheckOpenArguments.valsTys_vars_math_open {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : CheckFormation.Input} {D : Declarations} {builtinSource : Check.BuiltinSource} {sat : CheckArguments.SatDec}
    {C : TypeCtx} {Γ0 : Ctx} {k : Nat} {Γ : Ctx} {Φ : List Pred} {limit : Nat} {η : ObservationEnvModel}
    (hr : q.reading = .math) (hD : DataTransport cons ι D.core) (hctx : CheckFormation.CtxSupport q.atoms Γ)
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts η Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι η = true) :
    (js : List Nat) → (as : List Ty) → (gs : List CheckArguments.ElemGuide) → (path : List Nat) →
    (∀ j ∈ js, j < k) → (∀ a ∈ as, a.Support (· ∈ q.atoms)) → CheckArguments.ElemGuidesSupport q.atoms gs →
    CheckOpenArguments.valsTys q D builtinSource sat C Γ0 k Γ Φ limit path (js.map Val.var) as gs = true →
    MathMeanings cons ι η (as.map (·.subst ts [])) (js.map η)
  | [], [], [], _, _, _, _, _ => .nil
  | j :: js, a :: as, .mk b g c :: gs, path, hjs, has, hgs, h => by
    simp only [List.map_cons, CheckOpenArguments.valsTys, Bool.and_eq_true] at h
    obtain ⟨-, harg, hle, hrest⟩ := h
    obtain ⟨⟨hb, hg, hc⟩, hgs⟩ := hgs
    have hm := CheckOpenArguments.arg_var_math_open (cons := cons) (ts := ts) hr (hjs j (by simp)) hctx hη hΦ g _ b hb hg harg
    rw [hr] at hle
    have hm' := LeCertificate.checkAs_math_transfer_subst hD hb (has a (by simp)) hc hle hη hΦ _ hm
    exact .cons hm' (CheckOpenArguments.valsTys_vars_math_open hr hD hctx hη hΦ js as gs _
      (fun j' hj' => hjs j' (by simp [hj'])) (fun a' ha' => has a' (by simp [ha'])) hgs hrest)
  | [], [], _ :: _, _, _, _, _, h => by simp [CheckOpenArguments.valsTys] at h
  | [], _ :: _, _, _, _, _, _, h => by simp [CheckOpenArguments.valsTys] at h
  | _ :: _, [], _, _, _, _, _, h => by simp [CheckOpenArguments.valsTys] at h
  | _ :: _, _ :: _, [], _, _, _, _, h => by simp [CheckOpenArguments.valsTys] at h

/-- 構成子の値の検査の読み: 引数の型の列 `tys` を依存列に束縛した文脈で、束縛した変数の列（`boundVars`）が欄の型に型引数を
代入した型の列を満たせば（`valsTys`）、型の列の意味を満たす観測の列を欄に並べた構成子の値は、検査の型の意味を満たす。
構成子の呼出しと、右辺が構成子のパイプの検査に共通の部分である（開いた経路の検査器の版）。 -/
theorem CheckOpen.conValsTys_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {path : List Nat} {c : ConName} {us : List Ty}
    {a : Ty} {hh : Check.Hints} {cd : ConDecl} {tys : List Ty}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : cons = q.D.core.cons)
    (hsound : CheckFormation.Input.Sound q.formation q.D.core) (hcd : q.D.cons c = some cd)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) (hhs : hh.Support q.formation.atoms)
    (htys : Ty.SupportList (· ∈ q.formation.atoms) tys)
    (hus : Ty.SupportList (· ∈ q.formation.atoms) us) (ha : a.Support (· ∈ q.formation.atoms))
    (heqa : CheckCompare.rawTyEq q.formation.atoms (.data cd.data us) a = true) (hn : us.length = cd.ntys)
    (hwf : cd.args.all (CheckFormation.wfTy q.formation 0 cd.ntys 0) = true)
    (hvt : CheckOpen.valsTys q C Γ tys.length (bindParams Γ tys) (liftMany tys.length Φ) path (boundVars tys.length)
      (cd.args.map (CheckFormation.substTy q.formation (shiftTs tys.length us) [])) hh 0 = true)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    ∀ (ι' : SymbolModel) (η' : ObservationEnvModel) (xs : List (Option Term)),
      MathMeanings cons ι ηΓ (tys.map (·.subst ts [])) (interpretSlots ι' η' xs) →
      MathMeaning cons ι ηΓ (a.subst ts []) ((Term.dataValue c xs).interpret ι' η') := by
  intro ι' η' xs hms
  have hdat : a = .data cd.data us :=
    ((CheckCompare.rawTyEq_spec (by simpa [Ty.Support] using hus) ha).mp heqa).symm
  have hfsup := hsound.fields c cd hcd
  have hw : ∀ f ∈ cd.args, f.WF 0 cd.ntys 0 := by
    intro f hf
    have h1 := List.all_eq_true.mp hwf f hf
    exact CheckFormation.wfTy_sound (Ty.SupportList.iff.mp hfsup f hf) h1
  have htys' : ∀ b ∈ tys, b.Support (· ∈ q.formation.atoms) := Ty.SupportList.iff.mp htys
  have hl : (interpretSlots ι' η' xs).length = tys.length := by simpa using hms.length_eq
  have hη' := ObservationEnvModel.MathCtxSubst.bindParams hη hms
  have hΦ' := liftMany_interpret_bindArgs hΦ (interpretSlots ι' η' xs)
  rw [hl] at hΦ'
  have hctx' := CheckFormation.CtxSupport.bindParams hctx htys'
  have hsh : Ty.SupportList (· ∈ q.formation.atoms) (shiftTs tys.length us) := Check.types_support_shift hus _
  have hfs : ∀ f ∈ cd.args.map (CheckFormation.substTy q.formation (shiftTs tys.length us) []),
      f.Support (· ∈ q.formation.atoms) := by
    intro f hf
    obtain ⟨f0, hf0, rfl⟩ := List.mem_map.mp hf
    exact CheckFormation.substTy_support (Ty.SupportList.iff.mp hfsup f0 hf0) hsh (by simp)
  have hga : CheckArguments.ElemGuidesSupport q.formation.atoms (hh.args 0) := by
    unfold Check.Hints.args
    cases h0 : hh.arguments[0]? with
    | none => simp [CheckArguments.ElemGuidesSupport]
    | some gs0 => exact hhs.arguments gs0 (List.mem_of_getElem? h0)
  unfold CheckOpen.valsTys boundVars at hvt
  have hm := CheckOpenArguments.valsTys_vars_math_open (cons := cons) (ts := ts) hr hD hctx' hη' hΦ'
    ((List.range tys.length).reverse) _ _ _ (fun j hj => by simpa using hj) hfs hga (by simpa using hvt)
  have hbv : (List.range tys.length).reverse.map (ηΓ.bindArgs (interpretSlots ι' η' xs)) =
      interpretSlots ι' η' xs := by
    rw [← hl]
    exact boundVars_bindArgs _ _
  rw [hbv, List.map_map] at hm
  have hm2 : MathMeanings cons ι ηΓ (cd.args.map (·.subst (us.map (·.subst ts [])) []))
      (interpretSlots ι' η' xs) := by
    refine MathMeanings.map_imp cd.args hm (fun f hf o hmo => ?_)
    have hfS := Ty.SupportList.iff.mp hfsup f hf
    simp only [Function.comp] at hmo
    rw [CheckFormation.substTy_eq hfS hsh (by simp), subst_shiftTs_eq_shiftV (hw f hf),
      Ty.subst_shiftV_closed hη.1, ← hl] at hmo
    have hmo' := hmo.unshiftV (ObservationEnvModel.bindArgs_shift ηΓ _) rfl
    rwa [Ty.subst_subst_typeArgs_of_support (hw f hf) (by omega) hfS ts] at hmo'
  rw [hdat, Ty.subst_data_map]
  exact MathMeaning.dataValue_interpret ι' η' (by rw [hcons]; exact hcd) rfl (by simp; omega) hw hm2

/-- 構成子の呼出しの規則（`E_ConCall`。層を外した案内）の検査の成功: 引数の列は案内の型の列で検査され、引数の観測の列が
その型の列の意味を満たせば、構成子の値は、型引数を代入した検査の型の意味を満たす。欄の型は、入力の形成の支持
（`hsound`）を前提に置く（開いた経路の検査器の版）。 -/
theorem CheckOpen.checkExprAt_conCall_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {c : ConName} {us : List Ty} {args : Exprs} {a : Ty} {ε : Eff}
    {hh : Check.Hints} {ga : Check.Guide}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : cons = q.D.core.cons)
    (hsound : CheckFormation.Input.Sound q.formation q.D.core)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) (hhs : hh.Support q.formation.atoms)
    (hus : Ty.SupportList (· ∈ q.formation.atoms) us) (ha : a.Support (· ∈ q.formation.atoms))
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.conCall c us args) a ε (.node .E_ConCall hh [ga]) = true)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    CheckOpen.checkTypesAt q rows Δ C Γ Φ R (Check.child path 0) args (hh.tys 0) ε ga = true ∧
      ∀ (ι' : SymbolModel) (η' : ObservationEnvModel) (xs : List (Option Term)),
        MathMeanings cons ι ηΓ ((hh.tys 0).map (·.subst ts [])) (interpretSlots ι' η' xs) →
        MathMeaning cons ι ηΓ (a.subst ts []) ((Term.dataValue c xs).interpret ι' η') := by
  rw [CheckOpen.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · rename_i _ cd hcd
    simp only [Check.allChecks, Bool.and_eq_true, Bool.and_true, decide_eq_true_eq] at hc
    obtain ⟨heqa, hn, -, hwf, -, hty, hvt⟩ := hc
    exact ⟨hty, CheckOpen.conValsTys_math hr hD hcons hsound hcd hctx hhs (hhs.tys 0) hus ha heqa hn hwf hvt
      hη hΦ⟩
  · simp at hc

/-- 構成子の呼出しの数学の読みの事実: 空の式の列の検査の型の列は空で、構成子の呼出しの規則の検査は、引数の列を案内の型の
列で検査し、引数の観測の列がその型の列の意味を満たせば構成子の値は検査の型の意味を満たす。 -/
structure ReflectChecker.MathConSpec (K : ReflectChecker) : Prop where
  types_nil_inv : ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {path : List Nat} {as : List Ty} {ε : Eff} {g : Check.Guide},
    K.checkTypesAt q rows Δ C Γ Φ R path .nil as ε g = true → as = []
  conCall : ∀ {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty} {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {c : ConName} {us : List Ty} {args : Exprs} {a : Ty} {ε : Eff}
    {hh : Check.Hints} {ga : Check.Guide},
    q.reading = .math → DataTransport cons ι q.D.core → cons = q.D.core.cons →
    CheckFormation.Input.Sound q.formation q.D.core →
    CheckFormation.CtxSupport q.formation.atoms Γ → hh.Support q.formation.atoms →
    Ty.SupportList (· ∈ q.formation.atoms) us → a.Support (· ∈ q.formation.atoms) →
    K.checkExprAt q rows Δ C Γ Φ R p path (.conCall c us args) a ε (.node .E_ConCall hh [ga]) = true →
    ∀ {ηΓ : ObservationEnvModel}, ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ →
    (∀ x ∈ Φ, x.interpret ι ηΓ = true) →
    K.checkTypesAt q rows Δ C Γ Φ R (Check.child path 0) args (hh.tys 0) ε ga = true ∧
      ∀ (ι' : SymbolModel) (η' : ObservationEnvModel) (xs : List (Option Term)),
        MathMeanings cons ι ηΓ ((hh.tys 0).map (·.subst ts [])) (interpretSlots ι' η' xs) →
        MathMeaning cons ι ηΓ (a.subst ts []) ((Term.dataValue c xs).interpret ι' η')

/-- 閉じた経路の検査器は、構成子の呼出しの数学の読みの事実を満たす。 -/
theorem Check.reflectChecker_mathConSpec : Check.reflectChecker.MathConSpec where
  types_nil_inv := by
    intro q rows Δ C Γ Φ R path as ε g hc
    change Check.checkTypesAt q rows Δ C Γ Φ R path .nil as ε g = true at hc
    rw [Check.checkTypesAt.eq_def] at hc
    split at hc <;> simp_all
  conCall := by
    intro cons ι ts q rows Δ C Γ Φ R p path c us args a ε hh ga hr hD hcons hsound hctx hhs hus ha hc ηΓ hη hΦ
    exact Check.checkExprAt_conCall_math (p := p) hr hD hcons hsound hctx hhs hus ha hc hη hΦ

/-- 開いた経路の検査器は、構成子の呼出しの数学の読みの事実を満たす。 -/
theorem CheckOpen.reflectChecker_mathConSpec : CheckOpen.reflectChecker.MathConSpec where
  types_nil_inv := by
    intro q rows Δ C Γ Φ R path as ε g hc
    change CheckOpen.checkTypesAt q rows Δ C Γ Φ R path .nil as ε g = true at hc
    rw [CheckOpen.checkTypesAt.eq_def] at hc
    split at hc <;> simp_all
  conCall := by
    intro cons ι ts q rows Δ C Γ Φ R p path c us args a ε hh ga hr hD hcons hsound hctx hhs hus ha hc ηΓ hη hΦ
    exact CheckOpen.checkExprAt_conCall_math (p := p) hr hD hcons hsound hctx hhs hus ha hc hη hΦ

section
variable {ι : SymbolModel} {ts : List Ty} {Obs : MetricObligation → Prop}

/-- 型の列で検査した式の列（構成子の呼出し・record の引数。値の引数を飛ばさず、計画の無い写し）の写しの意味: 各要素の式の
言明があれば、検査が通った列の写しの結果は、要素ごとに、その要素を検査した型の数学の意味を満たす（検査器の版）。 -/
theorem Exprs.reflectCasesList?_types_mathMeaningK {K : ReflectChecker} (hT : K.TypesConsSpec) (hN : K.MathConSpec) {cons : ConName → Option ConDecl} {Q : CallCond}
    {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {η ηΓ : ObservationEnvModel} :
    (es : Exprs) →
    (∀ e ∈ es.reflectList, Expr.MathMeaningAtInK K Obs cons ι ts η Q B e q rows Δ C Γ Φ R .other E path ηΓ) →
    ∀ (path' : List Nat) (as : List Ty) (ε : Eff) (g : Check.Guide) (os : List ReflectSlotOut),
    (∀ a ∈ as, a.Support (· ∈ q.formation.atoms)) → g.Support q.formation.atoms →
    K.checkTypesAt q rows Δ C Γ Φ R path' es as ε g = true →
    es.reflectCasesList? B E path false [] g = some os → (∀ o ∈ os, o.ObligationsAll Obs) →
    es.reflectCoveredWith q g = true →
    ListForall₂ (fun (o : ReflectSlotOut) (a : Ty) =>
      ReflectCasesMeaning ι η Q (MathMeaning cons ι ηΓ (a.subst ts [])) o.cases) os as
  | .nil, _, path', as, ε, g, os, _, _, hc, h, _, _ => by
    obtain rfl := hN.types_nil_inv hc
    unfold Exprs.reflectCasesList? at h
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact .nil
  | .cons e rest, hall, path', as, ε, g, os, has, hg, hc, h, hobs, hcvr => by
    obtain ⟨a, as', hh, ge, gs, rfl, rfl, hce, hcs⟩ := hT hc
    simp only [Exprs.reflectCoveredWith, Bool.and_eq_true] at hcvr
    unfold Exprs.reflectCasesList? at h
    have hch : (Check.Guide.node .Types_cons hh [ge, gs]).reflectChildren [.Types_cons, .Each_cons] 2 =
        some [ge, gs] := by rfl
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, hch, Option.bind_some, ReflectArgPlan.headOf,
      reflectChild, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, List.tail_nil] at h
    obtain ⟨o, ho, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨os', hos, rfl⟩ := Option.map_eq_some_iff.mp h
    have hgs : ge.Support q.formation.atoms ∧ gs.Support q.formation.atoms := by
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      exact ⟨hg.2.1, hg.2.2.1⟩
    refine .cons ?_ ?_
    · exact hall e (by simp [Exprs.reflectList]) (Check.child path' 0) ge a ε o (has a (by simp)) hgs.1 hce ho
        (hobs o List.mem_cons_self) hcvr.1
    · exact Exprs.reflectCasesList?_types_mathMeaningK hT hN rest (fun e' he' => hall e' (by simp [Exprs.reflectList, he']))
        (Check.child path' 1) as' ε gs os' (fun a' ha' => has a' (by simp [ha'])) hgs.2 hcs hos
        (fun x hx => hobs x (List.mem_cons_of_mem _ hx)) hcvr.2


end


/-! ### 欄の位置の値の局所の変数の事実

篩の導入の層の値の条件は、値の局所の変数が文脈の型を持つ位置を指すことを前提に置く。それを検査器の組について示すための、
層の一段の分解と、層を外した案内での局所の参照・構成子の呼出し・record の構成・リストのリテラルの分解を置く。 -/

/-- 式の検査が `E_Refine`・`E_Sub` の節点で通れば、同じ文脈・事実・位置で、子の案内による式の検査が、ある型と効果で通る。
`B_Sub` の節点では式の検査は通らない（開いた経路の検査器の版）。 -/
theorem CheckOpen.checkExprAt_peelStep {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx}
    {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {e : Expr} {a : Ty} {ε : Eff}
    {r : Check.Rule} {h : Check.Hints} {g' : Check.Guide} (hr : r = .E_Refine ∨ r = .E_Sub ∨ r = .B_Sub)
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path e a ε (.node r h [g']) = true) :
    ∃ a' ε', CheckOpen.checkExprAt q rows Δ C Γ Φ R p path e a' ε' g' = true := by
  rw [CheckOpen.checkExprAt.eq_def] at hc
  rcases hr with rfl | rfl | rfl
  · simp only [Bool.and_eq_true, Check.allChecks] at hc
    obtain ⟨_, hc⟩ := hc
    split at hc
    · split at hc
      · simp only [Bool.and_eq_true] at hc
        exact ⟨_, _, hc.2.1⟩
      · simp at hc
    · simp at hc
  · simp only [Bool.and_eq_true, Check.allChecks] at hc
    exact ⟨_, _, hc.2.1⟩
  · simp at hc

/-- 層を外した案内で局所の参照を検査に通せば、局所は文脈の型を持つ位置を指す（開いた経路の検査器の版）。 -/
theorem CheckOpen.checkExprAt_local_peeled_inv {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {i : Nat} {a : Ty} {ε : Eff}
    {g : Check.Guide} (hp : g.reflectPeel = g)
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.local i) a ε g = true) : ∃ t, Γ[i]? = some (some t) := by
  cases g with
  | unknown => rw [CheckOpen.checkExprAt.eq_def] at hc; simp at hc
  | failure _ => rw [CheckOpen.checkExprAt.eq_def] at hc; simp at hc
  | node r hh cs =>
    rw [CheckOpen.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨_, hc⟩ := hc
    cases r
    all_goals first | (simp at hc; done) | (simp [dictValueSig] at hc; done) | skip
    all_goals first
      | (match cs with
          | [] =>
            simp only at hc
            split at hc
            · rename_i t ht
              exact ⟨t, ht⟩
            · simp at hc
          | _ :: _ => simp at hc)
      | (match cs with
          | [g'] =>
            exfalso
            simp only [Check.Guide.reflectPeel] at hp
            have h1 := Check.Guide.reflectPeel_sizeOf g'
            rw [hp] at h1
            simp only [Check.Guide.node.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec] at h1
            omega
          | [] => simp at hc
          | _ :: _ :: _ => simp at hc)

set_option hygiene false in
local macro "peeled_args_open_tac" : tactic => `(tactic| (
  cases g with
  | unknown => rw [CheckOpen.checkExprAt.eq_def] at hc; simp at hc
  | failure _ => rw [CheckOpen.checkExprAt.eq_def] at hc; simp at hc
  | node r hh cs =>
    rw [CheckOpen.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨_, hc⟩ := hc
    cases r
    all_goals first | (simp at hc; done) | (simp [dictValueSig] at hc; done) | skip
    all_goals first
      | (match cs with
          | [g'] =>
            first
              | (exfalso
                 simp only [Check.Guide.reflectPeel] at hp
                 have h1 := Check.Guide.reflectPeel_sizeOf g'
                 rw [hp] at h1
                 simp only [Check.Guide.node.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec] at h1
                 omega)
              | (simp only at hc
                 first
                   | exact ⟨g', hh.tys 0, Check.allChecks_mem hc _ (by simp)⟩
                   | (split at hc
                      · exact ⟨g', hh.tys 0, Check.allChecks_mem hc _ (by simp)⟩
                      · simp at hc))
          | [] => simp at hc
          | _ :: _ :: _ => simp at hc)))

/-- 層を外した案内で構成子の呼出しを検査に通せば、引数の列はある型の列で検査に通る（開いた経路の検査器の版）。 -/
theorem CheckOpen.checkExprAt_conCall_peeled_args {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {c : ConName} {us : List Ty}
    {args : Exprs} {a : Ty} {ε : Eff} {g : Check.Guide} (hp : g.reflectPeel = g)
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.conCall c us args) a ε g = true) :
    ∃ ga as, CheckOpen.checkTypesAt q rows Δ C Γ Φ R (Check.child path 0) args as ε ga = true := by
  peeled_args_open_tac

/-- 層を外した案内で record の構成を検査に通せば、引数の列はある型の列で検査に通る（開いた経路の検査器の版）。 -/
theorem CheckOpen.checkExprAt_record_peeled_args {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {c : ConName} {us : List Ty}
    {positions : List Nat} {args : Exprs} {a : Ty} {ε : Eff} {g : Check.Guide} (hp : g.reflectPeel = g)
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.record c us positions args) a ε g = true) :
    ∃ ga as, CheckOpen.checkTypesAt q rows Δ C Γ Φ R (Check.child path 0) args as ε ga = true := by
  peeled_args_open_tac

/-- 層を外した案内でリストのリテラルを検査に通せば、要素の列はある型の列で検査に通る（開いた経路の検査器の版）。 -/
theorem CheckOpen.checkExprAt_list_peeled_args {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {t : Ty} {es : Exprs} {a : Ty}
    {ε : Eff} {g : Check.Guide} (hp : g.reflectPeel = g)
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.list t es) a ε g = true) :
    ∃ ga as, CheckOpen.checkTypesAt q rows Δ C Γ Φ R (Check.child path 0) es as ε ga = true := by
  peeled_args_open_tac

/-- 欄の位置の値の局所の変数の事実のための分解: 層の一段、層を外した案内での局所の参照と、引数の列を持つ式の引数の検査。 -/
structure ReflectChecker.MathLocalsSpec (K : ReflectChecker) : Prop where
  peelStep : ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {e : Expr} {a : Ty} {ε : Eff} {r : Check.Rule} {h : Check.Hints} {g' : Check.Guide},
    (r = .E_Refine ∨ r = .E_Sub ∨ r = .B_Sub) →
    K.checkExprAt q rows Δ C Γ Φ R p path e a ε (.node r h [g']) = true →
    ∃ a' ε', K.checkExprAt q rows Δ C Γ Φ R p path e a' ε' g' = true
  local_peeled : ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {i : Nat} {a : Ty} {ε : Eff} {g : Check.Guide}, g.reflectPeel = g →
    K.checkExprAt q rows Δ C Γ Φ R p path (.local i) a ε g = true → ∃ t, Γ[i]? = some (some t)
  conCall_peeled_args : ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {c : ConName} {us : List Ty} {args : Exprs} {a : Ty} {ε : Eff} {g : Check.Guide},
    g.reflectPeel = g → K.checkExprAt q rows Δ C Γ Φ R p path (.conCall c us args) a ε g = true →
    ∃ ga as, K.checkTypesAt q rows Δ C Γ Φ R (Check.child path 0) args as ε ga = true
  record_peeled_args : ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {c : ConName} {us : List Ty} {positions : List Nat} {args : Exprs} {a : Ty} {ε : Eff}
    {g : Check.Guide}, g.reflectPeel = g →
    K.checkExprAt q rows Δ C Γ Φ R p path (.record c us positions args) a ε g = true →
    ∃ ga as, K.checkTypesAt q rows Δ C Γ Φ R (Check.child path 0) args as ε ga = true
  list_peeled_args : ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {t : Ty} {es : Exprs} {a : Ty} {ε : Eff} {g : Check.Guide},
    g.reflectPeel = g → K.checkExprAt q rows Δ C Γ Φ R p path (.list t es) a ε g = true →
    ∃ ga as, K.checkTypesAt q rows Δ C Γ Φ R (Check.child path 0) es as ε ga = true

/-- 閉じた経路の検査器は、欄の位置の値の局所の変数の事実のための分解を満たす。 -/
theorem Check.reflectChecker_mathLocalsSpec : Check.reflectChecker.MathLocalsSpec where
  peelStep := fun hr hc => Check.checkExprAt_peelStep hr hc
  local_peeled := fun hp hc => Check.checkExprAt_local_peeled_inv hp hc
  conCall_peeled_args := fun hp hc => Check.checkExprAt_conCall_peeled_args hp hc
  record_peeled_args := fun hp hc => Check.checkExprAt_record_peeled_args hp hc
  list_peeled_args := fun hp hc => Check.checkExprAt_list_peeled_args hp hc

/-- 開いた経路の検査器は、欄の位置の値の局所の変数の事実のための分解を満たす。 -/
theorem CheckOpen.reflectChecker_mathLocalsSpec : CheckOpen.reflectChecker.MathLocalsSpec where
  peelStep := fun hr hc => CheckOpen.checkExprAt_peelStep hr hc
  local_peeled := fun hp hc => CheckOpen.checkExprAt_local_peeled_inv hp hc
  conCall_peeled_args := fun hp hc => CheckOpen.checkExprAt_conCall_peeled_args hp hc
  record_peeled_args := fun hp hc => CheckOpen.checkExprAt_record_peeled_args hp hc
  list_peeled_args := fun hp hc => CheckOpen.checkExprAt_list_peeled_args hp hc

/-- 層を外した案内での検査の帰結は、全ての案内での検査の帰結である（篩の導入と包摂の層は、同じ式を子の案内で検査する。
`B_Sub` の層では式の検査は通らない）（検査器の版）。 -/
theorem ReflectChecker.peel_induct {K : ReflectChecker} (hL : K.MathLocalsSpec) {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {e : Expr} {P : Prop}
    (hnode : ∀ (g : Check.Guide) p path a ε, g.reflectPeel = g →
      K.checkExprAt q rows Δ C Γ Φ R p path e a ε g = true → P) :
    (g : Check.Guide) → ∀ p path a ε, K.checkExprAt q rows Δ C Γ Φ R p path e a ε g = true → P
  | g, p, path, a, ε, hc => by
    rcases Check.Guide.reflectPeel_cases g with he | ⟨r, h, g', hr', hgeq, -⟩
    · exact hnode g p path a ε he hc
    · rw [hgeq] at hc
      obtain ⟨a', ε', hc'⟩ := hL.peelStep hr' hc
      exact ReflectChecker.peel_induct hL hnode g' p path a' ε' hc'
termination_by g => sizeOf g
decreasing_by
  all_goals simp_wf
  all_goals subst hgeq
  all_goals (try simp)
  all_goals (try omega)

mutual
  /-- 検査が通った式の欄の位置の値の局所の変数は、全て文脈の型を持つ位置を指す（検査器の版）。 -/
  theorem ReflectChecker.fieldValue_localsIn {K : ReflectChecker} (hS : K.CoreSpec) (hT : K.TypesConsSpec)
      (hO : K.MathOpSpec) (hL : K.MathLocalsSpec) {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
      {Γ : Ctx} {Φ : List Pred} {R : Option Ty} :
      (e : Expr) → (g : Check.Guide) → (p : Position) → (path : List Nat) → (a : Ty) → (ε : Eff) → (v : Val) →
      K.checkExprAt q rows Δ C Γ Φ R p path e a ε g = true → e.fieldValueOf? = some v → v.LocalsIn Γ
    | e, g, p, path, a, ε, v, hc, hv => by
      cases e
      case «local» i =>
        simp only [Expr.fieldValueOf?, Option.some.injEq] at hv
        subst hv
        exact ReflectChecker.peel_induct hL (fun g _ _ _ _ hp hc => hL.local_peeled hp hc)
          g p path a ε hc
      case paren x =>
        simp only [Expr.fieldValueOf?] at hv
        exact ReflectChecker.peel_induct hL (fun g _ _ _ _ hp hc => by
          obtain ⟨hh, ge, rfl⟩ := hO.paren_peeled hp hc
          have hce := hS.paren_inv (h := hh) (ge := ge) hc
          exact ReflectChecker.fieldValue_localsIn hS hT hO hL x ge _ _ _ _ v hce hv) g p path a ε hc
      case conCall c us args =>
        simp only [Expr.fieldValueOf?] at hv
        obtain ⟨vs, hvs, rfl⟩ := Option.map_eq_some_iff.mp hv
        exact ReflectChecker.peel_induct hL (fun g _ _ _ _ hp hc => by
          obtain ⟨ga, as, hty⟩ := hL.conCall_peeled_args hp hc
          exact ReflectChecker.typesAt_fieldValues_localsIn hS hT hO hL args ga _ as _ vs hty hvs) g p path a ε hc
      case record c us positions args =>
        simp only [Expr.fieldValueOf?] at hv
        obtain ⟨vs, hvs, rfl⟩ := Option.map_eq_some_iff.mp hv
        exact ReflectChecker.peel_induct hL (fun g _ _ _ _ hp hc => by
          obtain ⟨ga, as, hty⟩ := hL.record_peeled_args hp hc
          have hl := Val.localsInList_iff.mp (ReflectChecker.typesAt_fieldValues_localsIn hS hT hO hL args ga _ as _ vs hty hvs)
          show Val.LocalsInList Γ _
          refine Val.localsInList_iff.mpr fun w hw => ?_
          obtain ⟨j, -, rfl⟩ := List.mem_map.mp hw
          cases hf : fieldAt j positions vs with
          | none => simp [Val.LocalsIn]
          | some w' => simpa using hl w' (fieldAt_mem_values hf)) g p path a ε hc
      case list t es =>
        simp only [Expr.fieldValueOf?] at hv
        obtain ⟨vs, hvs, rfl⟩ := Option.map_eq_some_iff.mp hv
        exact ReflectChecker.peel_induct hL (fun g _ _ _ _ hp hc => by
          obtain ⟨ga, as, hty⟩ := hL.list_peeled_args hp hc
          exact ReflectChecker.typesAt_elementValues_localsIn hS hT hO hL es ga _ as _ vs hty hvs) g p path a ε hc
      all_goals first
        | (simp [Expr.fieldValueOf?] at hv; done)
        | (simp only [Expr.fieldValueOf?, Option.some.injEq] at hv; subst hv; simp [Val.LocalsIn, Val.LocalsInList])

  /-- 型の列で検査が通った式の列の欄の位置の値の局所の変数は、全て文脈の型を持つ位置を指す。 -/
  theorem ReflectChecker.typesAt_fieldValues_localsIn {K : ReflectChecker} (hS : K.CoreSpec) (hT : K.TypesConsSpec)
      (hO : K.MathOpSpec) (hL : K.MathLocalsSpec) {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
      {Γ : Ctx} {Φ : List Pred} {R : Option Ty} :
      (es : Exprs) → (g : Check.Guide) → (path : List Nat) → (as : List Ty) → (ε : Eff) → (vs : List Val) →
      K.checkTypesAt q rows Δ C Γ Φ R path es as ε g = true → es.fieldValues? = some vs → Val.LocalsInList Γ vs
    | .nil, _, _, _, _, vs, _, hvs => by
      simp only [Exprs.fieldValues?, Option.some.injEq] at hvs
      subst hvs
      trivial
    | .cons e rest, g, path, as, ε, vs, hc, hvs => by
      obtain ⟨a, as', hh, ge, gs, rfl, rfl, hce, hcs⟩ := hT hc
      simp only [Exprs.fieldValues?] at hvs
      obtain ⟨v, hv, hvs⟩ := Option.bind_eq_some_iff.mp hvs
      obtain ⟨vs', hvs', hvs⟩ := Option.bind_eq_some_iff.mp hvs
      simp only [pure, Option.some.injEq] at hvs
      subst hvs
      exact ⟨ReflectChecker.fieldValue_localsIn hS hT hO hL e ge _ _ a ε v hce hv,
        ReflectChecker.typesAt_fieldValues_localsIn hS hT hO hL rest gs _ as' ε vs' hcs hvs'⟩

  /-- 型の列で検査が通ったリストの要素の列の値の局所の変数は、全て文脈の型を持つ位置を指す。 -/
  theorem ReflectChecker.typesAt_elementValues_localsIn {K : ReflectChecker} (hS : K.CoreSpec) (hT : K.TypesConsSpec)
      (hO : K.MathOpSpec) (hL : K.MathLocalsSpec) {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx}
      {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} :
      (es : Exprs) → (g : Check.Guide) → (path : List Nat) → (as : List Ty) → (ε : Eff) → (vs : List Val) →
      K.checkTypesAt q rows Δ C Γ Φ R path es as ε g = true → es.elementValues? = some vs → Val.LocalsInList Γ vs
    | .nil, _, _, _, _, vs, _, hvs => by
      simp only [Exprs.elementValues?, Option.some.injEq] at hvs
      subst hvs
      trivial
    | .cons e rest, g, path, as, ε, vs, hc, hvs => by
      obtain ⟨a, as', hh, ge, gs, rfl, rfl, hce, hcs⟩ := hT hc
      simp only [Exprs.elementValues?] at hvs
      obtain ⟨v, hv, hvs⟩ := Option.bind_eq_some_iff.mp hvs
      obtain ⟨vs', hvs', hvs⟩ := Option.bind_eq_some_iff.mp hvs
      simp only [pure, Option.some.injEq] at hvs
      subst hvs
      exact ⟨ReflectChecker.fieldValue_localsIn hS hT hO hL e ge _ _ a ε v hce (Expr.fieldValueOf_of_valueOf hv),
        ReflectChecker.typesAt_elementValues_localsIn hS hT hO hL rest gs _ as' ε vs' hcs hvs'⟩
end

section
variable {ι : SymbolModel} {ts : List Ty} {Obs : MetricObligation → Prop}

/-- `Expr.reflectCases?_mathMeaning_of_peeled` の、値の条件に「値の局所の変数は文脈の型を持つ位置を指す」
（`v.LocalsIn Γ`）を前提に置ける版。篩の導入の層の子の検査から、値の局所の変数が文脈を指すことを出す
（`Check.checkExprAt_fieldValue_localsIn`）（検査器の版）。 -/
theorem Expr.reflectCases?_mathMeaning_of_peeled_localsK {K : ReflectChecker} (hK : K.MathLayerSpec)
    (hS : K.CoreSpec) (hT : K.TypesConsSpec) (hO : K.MathOpSpec) (hL : K.MathLocalsSpec) {Obs : MetricObligation → Prop} {cons : ConName → Option ConDecl} {Q : CallCond}
    {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred} {e : Expr} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path' : List Nat}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hread : Expr.ReflectReadsPeeled B e)
    (hval : ∀ v t g o, e.valueOf? = some v → v.LocalsIn Γ → v.toTerm? = some t →
      e.reflectCases? B E path g = some o → ∀ c ∈ o.cases, c.1.interpret ι η = true →
        c.2.1.bind (Term.interpret ι η) = t.interpret ι ηΓ)
    (hnode : ∀ (g : Check.Guide) (a : Ty) (ε : Eff) (o : ReflectSlotOut), g.reflectPeel = g →
      a.Support (· ∈ q.formation.atoms) → g.Support q.formation.atoms →
      K.checkExprAt q rows Δ C Γ Φ R p path' e a ε g = true → e.reflectCases? B E path g = some o →
      o.ObligationsAll Obs → e.reflectCoveredWith q g = true →
      ReflectCasesMeaning ι η Q (MathMeaning cons ι ηΓ (a.subst ts [])) o.cases) :
    (g : Check.Guide) → (a : Ty) → (ε : Eff) → (o : ReflectSlotOut) → a.Support (· ∈ q.formation.atoms) →
    g.Support q.formation.atoms → K.checkExprAt q rows Δ C Γ Φ R p path' e a ε g = true →
    e.reflectCases? B E path g = some o → o.ObligationsAll Obs → e.reflectCoveredWith q g = true →
    ReflectCasesMeaning ι η Q (MathMeaning cons ι ηΓ (a.subst ts [])) o.cases
  | g, a, ε, o, ha, hg, hc, ho, hObs, hcvr => by
    rcases Check.Guide.reflectPeel_cases g with he | ⟨r, h, g', hr', hgeq, he⟩
    · exact hnode g a ε o he ha hg hc ho hObs hcvr
    · have ho' : e.reflectCases? B E path g' = some o := by
        rw [hread, he, ← hread] at ho
        exact ho
      rw [hgeq] at hc hg hcvr
      obtain ⟨hh, hg'⟩ := guideSupport_one_opK hg
      rcases hr' with rfl | rfl | rfl
      · obtain ⟨v, t, hv, ht, rfl, hc', hpf⟩ := hK.refine ha hh hc
        have ih := Expr.reflectCases?_mathMeaning_of_peeled_localsK hK hS hT hO hL hr hD hη hΦ hread hval hnode g'
          (h.ty 0) ε o (hh.ty 0) hg' hc' ho' hObs (by rwa [Expr.reflectCoveredWith_refine] at hcvr)
        rw [hr] at hpf
        have hgoal := LogicCertificate.checkAt_math_holds_subst hpf hη hΦ
        rw [Pred.interpret_open] at hgoal
        have hv' := hval v t _ o hv
          (ReflectChecker.fieldValue_localsIn hS hT hO hL e g' _ _ _ _ v hc' (Expr.fieldValueOf_of_valueOf hv)) ht ho
        refine ⟨ih.1, ih.2.1, fun c hc' hgc => ?_⟩
        rw [hv' c hc' hgc]
        refine MathMeaning.subst_refined_iff.mpr ⟨?_, (Pred.interpret_conjuncts _ _).mp hgoal⟩
        rw [← hv' c hc' hgc]
        exact ih.2.2 c hc' hgc
      · obtain ⟨hc', hs⟩ := hK.sub hc
        simp only [Check.subtype, hr] at hs
        have htr := LeCertificate.checkAs_math_transfer_subst hD (hh.ty 0) ha (hh.le 0) hs hη hΦ
        exact (Expr.reflectCases?_mathMeaning_of_peeled_localsK hK hS hT hO hL hr hD hη hΦ hread hval hnode g'
          (h.ty 0) (h.eff 0) o (hh.ty 0) hg' hc' ho' hObs (by rwa [Expr.reflectCoveredWith_sub] at hcvr)).mono htr
      · rw [hS.layer_mismatch.1] at hc
        cases hc
termination_by g => sizeOf g
decreasing_by
  all_goals simp_wf
  all_goals subst hgeq
  all_goals (try simp)
  all_goals (try omega)

end


section
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}

set_option maxHeartbeats 4000000 in
/-- 構成子の呼出し（`Some(f(x))` の形。`E_ConCall`）: 引数の式の言明から、構成子の呼出しの式の言明を得る。写しの値は
引数の写しの値の項を欄に並べた構成子の値の項であり、その解釈は、引数の観測が案内の型の列の意味を満たすことから、
検査の型の意味を満たす（`Check.checkExprAt_conCall_math`）。式が値を持つとき（全ての引数が欄の位置の値）の篩の導入の
層は、引数の欄の位置の値の条件（`hvals`）から得る値の条件で扱う（`Expr.FieldValueCases.conCall`）（検査器の版）。 -/
theorem Expr.MathMeaningAtInK.conCall {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    (hT : K.TypesConsSpec) (hO : K.MathOpSpec) (hL : K.MathLocalsSpec) (hN : K.MathConSpec) {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {c : ConName} {us : List Ty} {args : Exprs} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : cons = q.D.core.cons)
    (hsound : CheckFormation.Input.Sound q.formation q.D.core)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) (hes : Check.ExprSupport q (.conCall c us args))
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hvals : ∀ e ∈ args.reflectList, Expr.FieldValueCases ι η ηΓ B E path Γ e)
    (ih : ∀ e ∈ args.reflectList, Expr.MathMeaningAtInK K Obs cons ι ts η Q B e q rows Δ C Γ Φ R .other E path ηΓ) :
    Expr.MathMeaningAtInK K Obs cons ι ts η Q B (.conCall c us args) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled_localsK hK hS hT hO hL hr hD hη hΦ (Expr.reflectReadsPeeled_conCall B c us args)
    (Expr.FieldValueCases.conCall hvals).hval ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  have hus : Ty.SupportList (· ∈ q.formation.atoms) us := hes.1
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨os, hos, hout⟩ := Option.bind_eq_some_iff.mp ho
  simp only [reflectOuts] at hout
  obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hout
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
  · rw [hgp] at hu
    subst hu
    rw [hS.unknown.1] at hc
    cases hc
  · rw [hgp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    obtain ⟨ga, rfl⟩ : ∃ ga, gs = [ga] := by
      match gs, hl with
      | [ga], _ => exact ⟨ga, rfl⟩
    have hhs : hh.Support q.formation.atoms := by
      simp only [Check.Guide.Support] at hg
      exact hg.1
    have hga : ga.Support q.formation.atoms := by
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      exact hg.2.1
    obtain ⟨hty, hmean⟩ := hN.conCall (p := p) hr hD hcons hsound hctx hhs hus ha hc hη hΦ
    simp only [reflectChild, List.getElem?_cons_zero, Option.getD_some] at hos
    have hall := Exprs.reflectCasesList?_types_mathMeaningK hT hN args ih (Check.child path' 0) (hh.tys 0) ε ga os
      (Ty.SupportList.iff.mp (hhs.tys 0)) hga hty hos (hObs.of_flatMap fun _ hm => hm)
      (by reflect_cov_child)
    refine reflectCombine_meaning (Ms := (hh.tys 0).map fun a => MathMeaning cons ι ηΓ (a.subst ts []))
      (ListForall₂.casesMeaning_map hall) ?_ ?_ hcs
    · intro xs w hx hb
      exact ReflectTermEnv.con?_callsAll hx hb
    · intro xs w hx hb
      have hfst := ReflectTermEnv.con?_fst hb
      have hms := MathMeanings.of_forall₂ hx
      rw [← interpretSlots_map_fst] at hms
      refine ⟨?_, fun hbool => absurd (by simpa using hbool) (ReflectTermEnv.con?_snd_ne_boolean hb)⟩
      rw [hfst, Option.bind_some]
      exact hmean ι η _ hms

end


/-! ### record・リスト・構成子のパイプの数学の読みの事実

record の構成、リストのリテラル、右辺が構成子の呼出しか構成子の値のパイプの数学の読みの事実を、検査器の組についての命題
として置く。開いた経路の検査器では、束縛した変数の列を照らす検査の開いた経路の版から得る。 -/

section
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}

/-- record の構成の検査の読み: 書いた順の引数の型の列 `as` を依存列に束縛した文脈で、宣言の順に並べた束縛した変数の列が
欄の型に型引数を代入した型の列を満たせば（`valsTys`）、書いた順の観測の列 `os` が型の列の意味を満たすとき、宣言の順に
並べた観測の列を欄に持つ構成子の値は data の型の意味を満たす。束縛の環境で読んだ欄の列も返す（篩の証明書を読むため）（開いた経路の検査器の版）。 -/
theorem CheckOpen.recordValsTys_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {path : List Nat} {c : ConName} {us : List Ty}
    {positions : List Nat} {hh : Check.Hints} {cd : ConDecl}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : cons = q.D.core.cons)
    (hsound : CheckFormation.Input.Sound q.formation q.D.core) (hcd : q.D.cons c = some cd)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) (hhs : hh.Support q.formation.atoms)
    (hus : Ty.SupportList (· ∈ q.formation.atoms) us) (hn : us.length = cd.ntys)
    (hwf : cd.args.all (CheckFormation.wfTy q.formation 0 cd.ntys 0) = true)
    (hvt : CheckOpen.valsTys q C Γ (hh.tys 0).length (bindParams Γ (hh.tys 0)) (liftMany (hh.tys 0).length Φ) path
      (recordFields positions.length positions (boundVars (hh.tys 0).length) (.const .unit))
      (cd.args.map (CheckFormation.substTy q.formation (shiftTs (hh.tys 0).length us) [])) hh 0 = true)
    (hpos : recordBuildPositionsOkB cd.args.length positions (hh.tys 0).length = true)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ι' : SymbolModel) (η' : ObservationEnvModel) (os : List (Option Observation)) (xs : List (Option Term))
    (hms : MathMeanings cons ι ηΓ ((hh.tys 0).map (·.subst ts [])) os)
    (hxs : interpretSlots ι' η' xs = recordFields positions.length positions os none) :
    MathMeaning cons ι ηΓ ((Ty.data cd.data us).subst ts []) ((Term.dataValue c xs).interpret ι' η') ∧
      interpretSlots ι (ηΓ.bindArgs os)
        (Val.toTermSlots (recordFields positions.length positions (boundVars (hh.tys 0).length) (.const .unit))) =
        interpretSlots ι' η' xs := by
  obtain ⟨hpl, hperm⟩ := recordBuildPositionsOkB_iff.mp hpos
  have hfsup := hsound.fields c cd hcd
  have hw : ∀ f ∈ cd.args, f.WF 0 cd.ntys 0 := by
    intro f hf
    have h1 := List.all_eq_true.mp hwf f hf
    exact CheckFormation.wfTy_sound (Ty.SupportList.iff.mp hfsup f hf) h1
  have htys : ∀ b ∈ hh.tys 0, b.Support (· ∈ q.formation.atoms) := Ty.SupportList.iff.mp (hhs.tys 0)
  have hl : os.length = (hh.tys 0).length := hms.length_eq.trans (by simp)
  have hη' := ObservationEnvModel.MathCtxSubst.bindParams hη hms
  have hΦ' := liftMany_interpret_bindArgs hΦ os
  rw [hl] at hΦ'
  have hctx' := CheckFormation.CtxSupport.bindParams hctx htys
  have hsh : Ty.SupportList (· ∈ q.formation.atoms) (shiftTs (hh.tys 0).length us) :=
    Check.types_support_shift hus _
  have hfs : ∀ f ∈ cd.args.map (CheckFormation.substTy q.formation (shiftTs (hh.tys 0).length us) []),
      f.Support (· ∈ q.formation.atoms) := by
    intro f hf
    obtain ⟨f0, hf0, rfl⟩ := List.mem_map.mp hf
    exact CheckFormation.substTy_support (Ty.SupportList.iff.mp hfsup f0 hf0) hsh (by simp)
  have hga : CheckArguments.ElemGuidesSupport q.formation.atoms (hh.args 0) := by
    unfold Check.Hints.args
    cases h0 : hh.arguments[0]? with
    | none => simp [CheckArguments.ElemGuidesSupport]
    | some gs0 => exact hhs.arguments gs0 (List.mem_of_getElem? h0)
  have hperm' : positions.Perm (List.range positions.length) := by
    rw [hperm.length_eq, List.length_range]
    exact hperm
  have hlenB : (boundVars (hh.tys 0).length).length = positions.length := by
    simp [boundVars, hpl]
  have hfields : recordFields positions.length positions (boundVars (hh.tys 0).length) (.const .unit) =
      (recordFields positions.length positions (List.range (hh.tys 0).length).reverse 0).map Val.var := by
    rw [recordFields_fallback hperm' hlenB (.const .unit) (.var 0), recordFields_map_eq]
    rfl
  unfold CheckOpen.valsTys at hvt
  rw [hfields] at hvt
  have hjs : ∀ j ∈ recordFields positions.length positions (List.range (hh.tys 0).length).reverse 0,
      j < (hh.tys 0).length := by
    intro j hj
    simp only [recordFields, List.mem_map, List.mem_range] at hj
    obtain ⟨i, hi, rfl⟩ := hj
    have hs := fieldAt_isSome_of_mem (hperm'.mem_iff.mpr (List.mem_range.mpr hi))
      (show ((List.range (hh.tys 0).length).reverse).length = positions.length by simp [hpl])
    cases h : fieldAt i positions (List.range (hh.tys 0).length).reverse with
    | none => simp [h] at hs
    | some v =>
      have hm := fieldAt_mem_values h
      simpa using hm
  have hm := CheckOpenArguments.valsTys_vars_math_open (cons := cons) (ts := ts) hr hD hctx' hη' hΦ' _ _ _ _ hjs hfs hga hvt
  have hobs : (recordFields positions.length positions (List.range (hh.tys 0).length).reverse 0).map
      (ηΓ.bindArgs os) = interpretSlots ι' η' xs := by
    rw [recordFields_map_eq, ← hl, boundVars_bindArgs, hxs]
    exact recordFields_fallback hperm' (by rw [hl, hpl]) _ _
  refine ⟨?_, by rw [hfields, interpretSlots_toTermSlots_vars, hobs]⟩
  rw [hobs, List.map_map] at hm
  have hm2 : MathMeanings cons ι ηΓ (cd.args.map (·.subst (us.map (·.subst ts [])) []))
      (interpretSlots ι' η' xs) := by
    refine MathMeanings.map_imp cd.args hm (fun f hf o hmo => ?_)
    have hfS := Ty.SupportList.iff.mp hfsup f hf
    simp only [Function.comp] at hmo
    rw [CheckFormation.substTy_eq hfS hsh (by simp), subst_shiftTs_eq_shiftV (hw f hf),
      Ty.subst_shiftV_closed hη.1, ← hl] at hmo
    have hmo' := hmo.unshiftV (ObservationEnvModel.bindArgs_shift ηΓ _) rfl
    rwa [Ty.subst_subst_typeArgs_of_support (hw f hf) (by omega) hfS ts] at hmo'
  rw [Ty.subst_data_map]
  exact MathMeaning.dataValue_interpret ι' η' (by rw [hcons]; exact hcd) rfl (by simp; omega) hw hm2

/-- record の構成（`E_Record`）の検査の意味: 引数の列の検査と、書いた順の観測の列 `os` が案内の型の列の意味を満たせば、
宣言の順に並べた観測の列（`recordFields`）を欄に持つ構成子の値が検査の型の意味を満たすこと（開いた経路の検査器の版）。 -/
theorem CheckOpen.checkExprAt_record_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {c : ConName} {us : List Ty} {positions : List Nat} {args : Exprs} {a : Ty}
    {ε : Eff} {hh : Check.Hints} {ga : Check.Guide}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : cons = q.D.core.cons)
    (hsound : CheckFormation.Input.Sound q.formation q.D.core)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) (hhs : hh.Support q.formation.atoms)
    (hus : Ty.SupportList (· ∈ q.formation.atoms) us) (ha : a.Support (· ∈ q.formation.atoms))
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.record c us positions args) a ε
      (.node .E_Record hh [ga]) = true)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    CheckOpen.checkTypesAt q rows Δ C Γ Φ R (Check.child path 0) args (hh.tys 0) ε ga = true ∧
      ∀ (ι' : SymbolModel) (η' : ObservationEnvModel) (os : List (Option Observation)) (xs : List (Option Term)),
        MathMeanings cons ι ηΓ ((hh.tys 0).map (·.subst ts [])) os →
        interpretSlots ι' η' xs = recordFields positions.length positions os none →
        MathMeaning cons ι ηΓ (a.subst ts []) ((Term.dataValue c xs).interpret ι' η') := by
  rw [CheckOpen.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · rename_i _ cd hcd
    simp only [Check.allChecks, Bool.and_eq_true, Bool.and_true, decide_eq_true_eq] at hc
    obtain ⟨heqa, hn, -, hwf, -, hty, hvt, hpos⟩ := hc
    refine ⟨hty, fun ι' η' os xs hms hxs => ?_⟩
    have hdat : a = .data cd.data us :=
      ((CheckCompare.rawTyEq_spec (by simpa [Ty.Support] using hus) ha).mp heqa).symm
    rw [hdat]
    exact (CheckOpen.recordValsTys_math hr hD hcons hsound hcd hctx hhs hus hn hwf hvt hpos hη hΦ
      ι' η' os xs hms hxs).1
  · simp at hc

/-- 篩を持つ record の構成（`E_RecordRefined`）の検査の意味: `E_Record` と同じ形で、篩の述語は、束縛した変数を宣言の順に
並べた構成子の値を自己に開いた述語の証明書から得る（開いた経路の検査器の版）。 -/
theorem CheckOpen.checkExprAt_recordRefined_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {c : ConName} {us : List Ty} {positions : List Nat} {args : Exprs} {a : Ty}
    {ε : Eff} {hh : Check.Hints} {ga : Check.Guide}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : cons = q.D.core.cons)
    (hsound : CheckFormation.Input.Sound q.formation q.D.core)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) (hhs : hh.Support q.formation.atoms)
    (hus : Ty.SupportList (· ∈ q.formation.atoms) us) (ha : a.Support (· ∈ q.formation.atoms))
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.record c us positions args) a ε
      (.node .E_RecordRefined hh [ga]) = true)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    CheckOpen.checkTypesAt q rows Δ C Γ Φ R (Check.child path 0) args (hh.tys 0) ε ga = true ∧
      ∀ (ι' : SymbolModel) (η' : ObservationEnvModel) (os : List (Option Observation)) (xs : List (Option Term)),
        MathMeanings cons ι ηΓ ((hh.tys 0).map (·.subst ts [])) os →
        interpretSlots ι' η' xs = recordFields positions.length positions os none →
        MathMeaning cons ι ηΓ (a.subst ts []) ((Term.dataValue c xs).interpret ι' η') := by
  rw [CheckOpen.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · rename_i _ rd cd hrd hcd
    simp only [Check.allChecks, Bool.and_eq_true, Bool.and_true, decide_eq_true_eq] at hc
    obtain ⟨heqa, hn, -, hwf, -, hty, hvt, hpf, hpos⟩ := hc
    refine ⟨hty, fun ι' η' os xs hms hxs => ?_⟩
    have hl : os.length = (hh.tys 0).length := hms.length_eq.trans (by simp)
    have hrs : (Ty.refined (.data cd.data us) (rd.refinement c)).Support (· ∈ q.formation.atoms) := by
      simpa [Ty.Support] using hus
    have hdat : a = .refined (.data cd.data us) (rd.refinement c) :=
      ((CheckCompare.rawTyEq_spec hrs ha).mp heqa).symm
    obtain ⟨hbase, hslots⟩ := CheckOpen.recordValsTys_math hr hD hcons hsound hcd hctx hhs hus hn hwf
      hvt hpos hη hΦ ι' η' os xs hms hxs
    have hη' := ObservationEnvModel.MathCtxSubst.bindParams hη hms
    have hΦ' := liftMany_interpret_bindArgs hΦ os
    rw [hl] at hΦ'
    rw [hr] at hpf
    have hgoal := LogicCertificate.checkAt_math_holds_subst hpf hη' hΦ'
    rw [Pred.interpret_open, ← hl, Pred.interpret_liftRef_bindArgs] at hgoal
    simp only [Term.interpret] at hgoal
    rw [hl, hslots] at hgoal
    rw [hdat]
    refine MathMeaning.subst_refined_iff.mpr ⟨hbase, (Pred.interpret_conjuncts _ _).mp ?_⟩
    simpa only [Term.interpret] using hgoal
  · simp at hc

/-- リストのリテラル（`E_List`）の検査の意味: 要素の列の検査と、要素の観測の列が型の列の意味を満たせばリストの値が検査の
型の意味を満たすこと。要素の列は、案内の型の列 `as` を依存列に束縛した文脈で、束縛した変数の列が要素の型を満たす
（`valsTys`）（開いた経路の検査器の版）。 -/
theorem CheckOpen.checkExprAt_list_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {t : Ty} {es : Exprs} {a : Ty} {ε : Eff} {hh : Check.Hints} {ga : Check.Guide}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) (hhs : hh.Support q.formation.atoms)
    (ht : t.Support (· ∈ q.formation.atoms)) (ha : a.Support (· ∈ q.formation.atoms))
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.list t es) a ε (.node .E_List hh [ga]) = true)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    CheckOpen.checkTypesAt q rows Δ C Γ Φ R (Check.child path 0) es (hh.tys 0) ε ga = true ∧
      ∀ (ι' : SymbolModel) (η' : ObservationEnvModel) (xs : List (Option Term)),
        MathMeanings cons ι ηΓ ((hh.tys 0).map (·.subst ts [])) (interpretSlots ι' η' xs) →
        MathMeaning cons ι ηΓ (a.subst ts []) ((Term.listValue xs).interpret ι' η') := by
  rw [CheckOpen.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  simp only [Check.allChecks, Bool.and_eq_true, Bool.and_true] at hc
  obtain ⟨heqa, -, hty, hvt⟩ := hc
  refine ⟨hty, fun ι' η' xs hms => ?_⟩
  have hlist : a = .list t :=
    ((CheckCompare.rawTyEq_spec (by simpa [Ty.Support] using ht) ha).mp heqa).symm
  have htys : ∀ b ∈ hh.tys 0, b.Support (· ∈ q.formation.atoms) := Ty.SupportList.iff.mp (hhs.tys 0)
  have hl : (interpretSlots ι' η' xs).length = (hh.tys 0).length := by simpa using hms.length_eq
  have hη' := ObservationEnvModel.MathCtxSubst.bindParams hη hms
  have hΦ' := liftMany_interpret_bindArgs hΦ (interpretSlots ι' η' xs)
  rw [hl] at hΦ'
  have hctx' := CheckFormation.CtxSupport.bindParams hctx htys
  have hfs : ∀ f ∈ List.replicate (hh.tys 0).length (t.shiftV (hh.tys 0).length 0),
      f.Support (· ∈ q.formation.atoms) := by
    intro f hf
    rw [List.eq_of_mem_replicate hf]
    exact (Ty.support_shiftV_iff _ _ _ _).mpr ht
  have hga : CheckArguments.ElemGuidesSupport q.formation.atoms (hh.args 0) := by
    unfold Check.Hints.args
    cases h0 : hh.arguments[0]? with
    | none => simp [CheckArguments.ElemGuidesSupport]
    | some gs0 => exact hhs.arguments gs0 (List.mem_of_getElem? h0)
  unfold CheckOpen.valsTys boundVars at hvt
  have hm := CheckOpenArguments.valsTys_vars_math_open (cons := cons) (ts := ts) hr hD hctx' hη' hΦ'
    ((List.range (hh.tys 0).length).reverse) _ _ _ (fun j hj => by simpa using hj) hfs hga (by simpa using hvt)
  have hbv : (List.range (hh.tys 0).length).reverse.map (ηΓ.bindArgs (interpretSlots ι' η' xs)) =
      interpretSlots ι' η' xs := by
    rw [← hl]
    exact boundVars_bindArgs _ _
  rw [hbv, List.map_replicate] at hm
  rw [hlist, Ty.subst_list]
  refine MathMeaning.listValue_interpret ι' η' fun x hx => ?_
  have hmo := MathMeanings.replicate_mem hm x hx
  rw [Ty.subst_shiftV_closed hη.1, ← hl] at hmo
  exact hmo.unshiftV (ObservationEnvModel.bindArgs_shift ηΓ _) rfl

/-- 篩を持つリストのリテラル（`E_ListRefined`）の検査の意味: 要素の列の検査と、要素の観測の列が型の列の意味を満たせば
リストの値が検査の型の意味を満たすこと。篩の述語は、束縛した要素の変数のリストを自己に開いた述語の証明書から得る（開いた経路の検査器の版）。 -/
theorem CheckOpen.checkExprAt_listRefined_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {t : Ty} {es : Exprs} {a : Ty} {ε : Eff} {hh : Check.Hints} {ga : Check.Guide}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) (hhs : hh.Support q.formation.atoms)
    (ht : t.Support (· ∈ q.formation.atoms)) (ha : a.Support (· ∈ q.formation.atoms))
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.list t es) a ε (.node .E_ListRefined hh [ga]) = true)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    CheckOpen.checkTypesAt q rows Δ C Γ Φ R (Check.child path 0) es (hh.tys 0) ε ga = true ∧
      ∀ (ι' : SymbolModel) (η' : ObservationEnvModel) (xs : List (Option Term)),
        MathMeanings cons ι ηΓ ((hh.tys 0).map (·.subst ts [])) (interpretSlots ι' η' xs) →
        MathMeaning cons ι ηΓ (a.subst ts []) ((Term.listValue xs).interpret ι' η') := by
  rw [CheckOpen.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  simp only [Check.allChecks, Bool.and_eq_true, Bool.and_true] at hc
  obtain ⟨heqa, -, hty, hvt, hpf⟩ := hc
  refine ⟨hty, fun ι' η' xs hms => ?_⟩
  have hlist : a = .refined (.list t) (hh.pred 0) :=
    ((CheckCompare.rawTyEq_spec (show (Ty.refined (.list t) (hh.pred 0)).Support (· ∈ q.formation.atoms) from
      by simpa [Ty.Support] using ht) ha).mp heqa).symm
  have htys : ∀ b ∈ hh.tys 0, b.Support (· ∈ q.formation.atoms) := Ty.SupportList.iff.mp (hhs.tys 0)
  have hl : (interpretSlots ι' η' xs).length = (hh.tys 0).length := by simpa using hms.length_eq
  have hη' := ObservationEnvModel.MathCtxSubst.bindParams hη hms
  have hΦ' := liftMany_interpret_bindArgs hΦ (interpretSlots ι' η' xs)
  rw [hl] at hΦ'
  have hctx' := CheckFormation.CtxSupport.bindParams hctx htys
  have hfs : ∀ f ∈ List.replicate (hh.tys 0).length (t.shiftV (hh.tys 0).length 0),
      f.Support (· ∈ q.formation.atoms) := by
    intro f hf
    rw [List.eq_of_mem_replicate hf]
    exact (Ty.support_shiftV_iff _ _ _ _).mpr ht
  have hga : CheckArguments.ElemGuidesSupport q.formation.atoms (hh.args 0) := by
    unfold Check.Hints.args
    cases h0 : hh.arguments[0]? with
    | none => simp [CheckArguments.ElemGuidesSupport]
    | some gs0 => exact hhs.arguments gs0 (List.mem_of_getElem? h0)
  have hbv : (List.range (hh.tys 0).length).reverse.map (ηΓ.bindArgs (interpretSlots ι' η' xs)) =
      interpretSlots ι' η' xs := by
    rw [← hl]
    exact boundVars_bindArgs _ _
  rw [hr] at hpf
  have hgoal := LogicCertificate.checkAt_math_holds_subst hpf hη' hΦ'
  rw [Pred.interpret_open, ← hl, Pred.interpret_liftRef_bindArgs] at hgoal
  have hlv : (Term.listValue (Val.toTermSlots (boundVars (interpretSlots ι' η' xs).length))).interpret ι
      (ηΓ.bindArgs (interpretSlots ι' η' xs)) = (Term.listValue xs).interpret ι' η' := by
    simp only [Term.interpret]
    rw [interpretSlots_toTermSlots_boundVars, boundVars_bindArgs]
  rw [hlv] at hgoal
  unfold CheckOpen.valsTys boundVars at hvt
  have hm := CheckOpenArguments.valsTys_vars_math_open (cons := cons) (ts := ts) hr hD hctx' hη' hΦ'
    ((List.range (hh.tys 0).length).reverse) _ _ _ (fun j hj => by simpa using hj) hfs hga (by simpa using hvt)
  rw [hbv, List.map_replicate] at hm
  rw [hlist]
  refine MathMeaning.subst_refined_iff.mpr ⟨?_, (Pred.interpret_conjuncts _ _).mp hgoal⟩
  rw [Ty.subst_list]
  refine MathMeaning.listValue_interpret ι' η' fun x hx => ?_
  have hmo := MathMeanings.replicate_mem hm x hx
  rw [Ty.subst_shiftV_closed hη.1, ← hl] at hmo
  exact hmo.unshiftV (ObservationEnvModel.bindArgs_shift ηΓ _) rfl

/-- 右辺が構成子の呼出しのパイプ（`E_PipeConCall`）の検査の意味: 左辺と引数の列の検査と、左辺と引数の観測の列が型の列の
意味を満たせば構成子の値が検査の型の意味を満たすこと（開いた経路の検査器の版）。 -/
theorem CheckOpen.checkExprAt_pipeConCall_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {l : Expr} {c : ConName} {us : List Ty} {args : Exprs} {a : Ty} {ε : Eff}
    {hh : Check.Hints} {gl ga : Check.Guide}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : cons = q.D.core.cons)
    (hsound : CheckFormation.Input.Sound q.formation q.D.core)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) (hhs : hh.Support q.formation.atoms)
    (hus : Ty.SupportList (· ∈ q.formation.atoms) us) (ha : a.Support (· ∈ q.formation.atoms))
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.pipe l (.conCall c us args)) a ε
      (.node .E_PipeConCall hh [gl, ga]) = true)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    CheckOpen.checkExprAt q rows Δ C Γ Φ R .other (Check.child path 0) l (hh.ty 0) ε gl = true ∧
      CheckOpen.checkTypesAt q rows Δ C Γ Φ R (Check.child path 1) args (hh.tys 0) ε ga = true ∧
      ∀ (ι' : SymbolModel) (η' : ObservationEnvModel) (xs : List (Option Term)),
        MathMeanings cons ι ηΓ ((hh.ty 0 :: hh.tys 0).map (·.subst ts [])) (interpretSlots ι' η' xs) →
        MathMeaning cons ι ηΓ (a.subst ts []) ((Term.dataValue c xs).interpret ι' η') := by
  rw [CheckOpen.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · rename_i _ cd hcd
    simp only [Check.allChecks, Bool.and_eq_true, Bool.and_true, decide_eq_true_eq] at hc
    obtain ⟨heqa, hn, -, hwf, -, hcl, hty, hvt⟩ := hc
    refine ⟨hcl, hty, ?_⟩
    have htys : Ty.SupportList (· ∈ q.formation.atoms) (hh.ty 0 :: hh.tys 0) :=
      Ty.SupportList.iff.mpr fun b hb => by
        rcases List.mem_cons.mp hb with rfl | hb
        · exact hhs.ty 0
        · exact Ty.SupportList.iff.mp (hhs.tys 0) b hb
    rw [← boundVars_succ] at hvt
    exact CheckOpen.conValsTys_math (tys := hh.ty 0 :: hh.tys 0) hr hD hcons hsound hcd hctx hhs htys
      hus ha heqa hn hwf hvt hη hΦ
  · simp at hc

/-- 右辺が構成子の値のパイプ（`E_PipeConValue`）の検査の意味: 左辺の検査と、左辺の観測が型の意味を満たせば構成子の値が
検査の型の意味を満たすこと（開いた経路の検査器の版）。 -/
theorem CheckOpen.checkExprAt_pipeConValue_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {l : Expr} {c : ConName} {us : List Ty} {names : List String} {ps : List Ty}
    {a : Ty} {ε : Eff} {hh : Check.Hints} {gl : Check.Guide}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : cons = q.D.core.cons)
    (hsound : CheckFormation.Input.Sound q.formation q.D.core)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) (hhs : hh.Support q.formation.atoms)
    (hus : Ty.SupportList (· ∈ q.formation.atoms) us) (ha : a.Support (· ∈ q.formation.atoms))
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.pipe l (.conValue c us names ps)) a ε
      (.node .E_PipeConValue hh [gl]) = true)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    CheckOpen.checkExprAt q rows Δ C Γ Φ R .other (Check.child path 0) l (hh.ty 0) ε gl = true ∧
      ∀ (ι' : SymbolModel) (η' : ObservationEnvModel) (xs : List (Option Term)),
        MathMeanings cons ι ηΓ ([hh.ty 0].map (·.subst ts [])) (interpretSlots ι' η' xs) →
        MathMeaning cons ι ηΓ (a.subst ts []) ((Term.dataValue c xs).interpret ι' η') := by
  rw [CheckOpen.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · rename_i _ cd hcd
    simp only [Check.allChecks, Bool.and_eq_true, Bool.and_true, decide_eq_true_eq] at hc
    obtain ⟨heqa, hn, -, hwf, -, hcl, hvt⟩ := hc
    refine ⟨hcl, ?_⟩
    have htys : Ty.SupportList (· ∈ q.formation.atoms) [hh.ty 0] :=
      Ty.SupportList.iff.mpr fun b hb => by
        rcases List.mem_singleton.mp hb with rfl
        exact hhs.ty 0
    have hbv : ([Val.var 0] : List Val) = boundVars [hh.ty 0].length := rfl
    rw [hbv] at hvt
    exact CheckOpen.conValsTys_math (tys := [hh.ty 0]) hr hD hcons hsound hcd hctx hhs htys
      hus ha heqa hn hwf hvt hη hΦ
  · simp at hc

end

/-- record・リスト・構成子のパイプの数学の読みの事実。 -/
structure ReflectChecker.MathRecListSpec (K : ReflectChecker) : Prop where
  record : ∀ {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {c : ConName} {us : List Ty} {positions : List Nat} {args : Exprs} {a : Ty}
    {ε : Eff} {hh : Check.Hints} {ga : Check.Guide}
    (_ : q.reading = .math) (_ : DataTransport cons ι q.D.core) (_ : cons = q.D.core.cons)
    (_ : CheckFormation.Input.Sound q.formation q.D.core)
    (_ : CheckFormation.CtxSupport q.formation.atoms Γ) (_ : hh.Support q.formation.atoms)
    (_ : Ty.SupportList (· ∈ q.formation.atoms) us) (_ : a.Support (· ∈ q.formation.atoms))
    (_ : K.checkExprAt q rows Δ C Γ Φ R p path (.record c us positions args) a ε
      (.node .E_Record hh [ga]) = true)
    {ηΓ : ObservationEnvModel} (_ : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (_ : ∀ x ∈ Φ, x.interpret ι ηΓ = true),
    K.checkTypesAt q rows Δ C Γ Φ R (Check.child path 0) args (hh.tys 0) ε ga = true ∧
      ∀ (ι' : SymbolModel) (η' : ObservationEnvModel) (os : List (Option Observation)) (xs : List (Option Term)),
        MathMeanings cons ι ηΓ ((hh.tys 0).map (·.subst ts [])) os →
        interpretSlots ι' η' xs = recordFields positions.length positions os none →
        MathMeaning cons ι ηΓ (a.subst ts []) ((Term.dataValue c xs).interpret ι' η')
  recordRefined : ∀ {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {c : ConName} {us : List Ty} {positions : List Nat} {args : Exprs} {a : Ty}
    {ε : Eff} {hh : Check.Hints} {ga : Check.Guide}
    (_ : q.reading = .math) (_ : DataTransport cons ι q.D.core) (_ : cons = q.D.core.cons)
    (_ : CheckFormation.Input.Sound q.formation q.D.core)
    (_ : CheckFormation.CtxSupport q.formation.atoms Γ) (_ : hh.Support q.formation.atoms)
    (_ : Ty.SupportList (· ∈ q.formation.atoms) us) (_ : a.Support (· ∈ q.formation.atoms))
    (_ : K.checkExprAt q rows Δ C Γ Φ R p path (.record c us positions args) a ε
      (.node .E_RecordRefined hh [ga]) = true)
    {ηΓ : ObservationEnvModel} (_ : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (_ : ∀ x ∈ Φ, x.interpret ι ηΓ = true),
    K.checkTypesAt q rows Δ C Γ Φ R (Check.child path 0) args (hh.tys 0) ε ga = true ∧
      ∀ (ι' : SymbolModel) (η' : ObservationEnvModel) (os : List (Option Observation)) (xs : List (Option Term)),
        MathMeanings cons ι ηΓ ((hh.tys 0).map (·.subst ts [])) os →
        interpretSlots ι' η' xs = recordFields positions.length positions os none →
        MathMeaning cons ι ηΓ (a.subst ts []) ((Term.dataValue c xs).interpret ι' η')
  list : ∀ {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {t : Ty} {es : Exprs} {a : Ty} {ε : Eff} {hh : Check.Hints} {ga : Check.Guide}
    (_ : q.reading = .math) (_ : DataTransport cons ι q.D.core)
    (_ : CheckFormation.CtxSupport q.formation.atoms Γ) (_ : hh.Support q.formation.atoms)
    (_ : t.Support (· ∈ q.formation.atoms)) (_ : a.Support (· ∈ q.formation.atoms))
    (_ : K.checkExprAt q rows Δ C Γ Φ R p path (.list t es) a ε (.node .E_List hh [ga]) = true)
    {ηΓ : ObservationEnvModel} (_ : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (_ : ∀ x ∈ Φ, x.interpret ι ηΓ = true),
    K.checkTypesAt q rows Δ C Γ Φ R (Check.child path 0) es (hh.tys 0) ε ga = true ∧
      ∀ (ι' : SymbolModel) (η' : ObservationEnvModel) (xs : List (Option Term)),
        MathMeanings cons ι ηΓ ((hh.tys 0).map (·.subst ts [])) (interpretSlots ι' η' xs) →
        MathMeaning cons ι ηΓ (a.subst ts []) ((Term.listValue xs).interpret ι' η')
  listRefined : ∀ {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {t : Ty} {es : Exprs} {a : Ty} {ε : Eff} {hh : Check.Hints} {ga : Check.Guide}
    (_ : q.reading = .math) (_ : DataTransport cons ι q.D.core)
    (_ : CheckFormation.CtxSupport q.formation.atoms Γ) (_ : hh.Support q.formation.atoms)
    (_ : t.Support (· ∈ q.formation.atoms)) (_ : a.Support (· ∈ q.formation.atoms))
    (_ : K.checkExprAt q rows Δ C Γ Φ R p path (.list t es) a ε (.node .E_ListRefined hh [ga]) = true)
    {ηΓ : ObservationEnvModel} (_ : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (_ : ∀ x ∈ Φ, x.interpret ι ηΓ = true),
    K.checkTypesAt q rows Δ C Γ Φ R (Check.child path 0) es (hh.tys 0) ε ga = true ∧
      ∀ (ι' : SymbolModel) (η' : ObservationEnvModel) (xs : List (Option Term)),
        MathMeanings cons ι ηΓ ((hh.tys 0).map (·.subst ts [])) (interpretSlots ι' η' xs) →
        MathMeaning cons ι ηΓ (a.subst ts []) ((Term.listValue xs).interpret ι' η')
  pipeConCall : ∀ {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {l : Expr} {c : ConName} {us : List Ty} {args : Exprs} {a : Ty} {ε : Eff}
    {hh : Check.Hints} {gl ga : Check.Guide}
    (_ : q.reading = .math) (_ : DataTransport cons ι q.D.core) (_ : cons = q.D.core.cons)
    (_ : CheckFormation.Input.Sound q.formation q.D.core)
    (_ : CheckFormation.CtxSupport q.formation.atoms Γ) (_ : hh.Support q.formation.atoms)
    (_ : Ty.SupportList (· ∈ q.formation.atoms) us) (_ : a.Support (· ∈ q.formation.atoms))
    (_ : K.checkExprAt q rows Δ C Γ Φ R p path (.pipe l (.conCall c us args)) a ε
      (.node .E_PipeConCall hh [gl, ga]) = true)
    {ηΓ : ObservationEnvModel} (_ : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (_ : ∀ x ∈ Φ, x.interpret ι ηΓ = true),
    K.checkExprAt q rows Δ C Γ Φ R .other (Check.child path 0) l (hh.ty 0) ε gl = true ∧
      K.checkTypesAt q rows Δ C Γ Φ R (Check.child path 1) args (hh.tys 0) ε ga = true ∧
      ∀ (ι' : SymbolModel) (η' : ObservationEnvModel) (xs : List (Option Term)),
        MathMeanings cons ι ηΓ ((hh.ty 0 :: hh.tys 0).map (·.subst ts [])) (interpretSlots ι' η' xs) →
        MathMeaning cons ι ηΓ (a.subst ts []) ((Term.dataValue c xs).interpret ι' η')
  pipeConValue : ∀ {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {l : Expr} {c : ConName} {us : List Ty} {names : List String} {ps : List Ty}
    {a : Ty} {ε : Eff} {hh : Check.Hints} {gl : Check.Guide}
    (_ : q.reading = .math) (_ : DataTransport cons ι q.D.core) (_ : cons = q.D.core.cons)
    (_ : CheckFormation.Input.Sound q.formation q.D.core)
    (_ : CheckFormation.CtxSupport q.formation.atoms Γ) (_ : hh.Support q.formation.atoms)
    (_ : Ty.SupportList (· ∈ q.formation.atoms) us) (_ : a.Support (· ∈ q.formation.atoms))
    (_ : K.checkExprAt q rows Δ C Γ Φ R p path (.pipe l (.conValue c us names ps)) a ε
      (.node .E_PipeConValue hh [gl]) = true)
    {ηΓ : ObservationEnvModel} (_ : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (_ : ∀ x ∈ Φ, x.interpret ι ηΓ = true),
    K.checkExprAt q rows Δ C Γ Φ R .other (Check.child path 0) l (hh.ty 0) ε gl = true ∧
      ∀ (ι' : SymbolModel) (η' : ObservationEnvModel) (xs : List (Option Term)),
        MathMeanings cons ι ηΓ ([hh.ty 0].map (·.subst ts [])) (interpretSlots ι' η' xs) →
        MathMeaning cons ι ηΓ (a.subst ts []) ((Term.dataValue c xs).interpret ι' η')

/-- 閉じた経路の検査器は、record・リスト・構成子のパイプの数学の読みの事実を満たす。 -/
theorem Check.reflectChecker_mathRecListSpec : Check.reflectChecker.MathRecListSpec where
  record := @Check.checkExprAt_record_math
  recordRefined := @Check.checkExprAt_recordRefined_math
  list := @Check.checkExprAt_list_math
  listRefined := @Check.checkExprAt_listRefined_math
  pipeConCall := @Check.checkExprAt_pipeConCall_math
  pipeConValue := @Check.checkExprAt_pipeConValue_math

/-- 開いた経路の検査器は、record・リスト・構成子のパイプの数学の読みの事実を満たす。 -/
theorem CheckOpen.reflectChecker_mathRecListSpec : CheckOpen.reflectChecker.MathRecListSpec where
  record := @CheckOpen.checkExprAt_record_math
  recordRefined := @CheckOpen.checkExprAt_recordRefined_math
  list := @CheckOpen.checkExprAt_list_math
  listRefined := @CheckOpen.checkExprAt_listRefined_math
  pipeConCall := @CheckOpen.checkExprAt_pipeConCall_math
  pipeConValue := @CheckOpen.checkExprAt_pipeConValue_math

section
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}

set_option maxHeartbeats 4000000 in
/-- record の構成（`E_Record`・`E_RecordRefined`）: 引数の式の言明と欄の位置の値の条件から、record の式の言明を得る。写しは、
書いた順の引数の写しの値を宣言の順に並べ（`reflectArgsInOrder`）、欄に並べた構成子の値の項である。篩の導入の層の値の
条件は、引数の欄の位置の値の条件から得る（`Expr.FieldValueCases.record`）（検査器の版）。 -/
theorem Expr.MathMeaningAtInK.record {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    (hT : K.TypesConsSpec) (hO : K.MathOpSpec) (hL : K.MathLocalsSpec) (hN : K.MathConSpec) (hRL : K.MathRecListSpec) {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {c : ConName} {us : List Ty} {positions : List Nat} {args : Exprs}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : cons = q.D.core.cons)
    (hsound : CheckFormation.Input.Sound q.formation q.D.core)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) (hes : Check.ExprSupport q (.record c us positions args))
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hvals : ∀ e ∈ args.reflectList, Expr.FieldValueCases ι η ηΓ B E path Γ e)
    (ih : ∀ e ∈ args.reflectList, Expr.MathMeaningAtInK K Obs cons ι ts η Q B e q rows Δ C Γ Φ R .other E path ηΓ) :
    Expr.MathMeaningAtInK K Obs cons ι ts η Q B (.record c us positions args) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled_localsK hK hS hT hO hL hr hD hη hΦ
    (Expr.reflectReadsPeeled_record B c us positions args) (Expr.FieldValueCases.record hvals).hval ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  have hus : Ty.SupportList (· ∈ q.formation.atoms) us := hes.1
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨os, hos, hout⟩ := Option.bind_eq_some_iff.mp ho
  simp only [reflectOuts] at hout
  obtain ⟨⟨d, n, fields⟩, -, hout⟩ := Option.bind_eq_some_iff.mp hout
  obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hout
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
  · rw [hgp] at hu
    subst hu
    rw [hS.unknown.1] at hc
    cases hc
  · rw [hgp] at hn
    subst hn
    obtain ⟨ga, rfl⟩ : ∃ ga, gs = [ga] := by
      match gs, hl with
      | [ga], _ => exact ⟨ga, rfl⟩
    have hhs : hh.Support q.formation.atoms := by
      simp only [Check.Guide.Support] at hg
      exact hg.1
    have hga : ga.Support q.formation.atoms := by
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      exact hg.2.1
    obtain ⟨hty, hmean⟩ :
        K.checkTypesAt q rows Δ C Γ Φ R (Check.child path' 0) args (hh.tys 0) ε ga = true ∧
          ∀ (ι' : SymbolModel) (η' : ObservationEnvModel) (os : List (Option Observation)) (xs : List (Option Term)),
            MathMeanings cons ι ηΓ ((hh.tys 0).map (·.subst ts [])) os →
            interpretSlots ι' η' xs = recordFields positions.length positions os none →
            MathMeaning cons ι ηΓ (a.subst ts []) ((Term.dataValue c xs).interpret ι' η') := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl
      · exact hRL.record (p := p) hr hD hcons hsound hctx hhs hus ha hc hη hΦ
      · exact hRL.recordRefined (p := p) hr hD hcons hsound hctx hhs hus ha hc hη hΦ
    simp only [reflectChild, List.getElem?_cons_zero, Option.getD_some] at hos
    have hall := Exprs.reflectCasesList?_types_mathMeaningK hT hN args ih (Check.child path' 0) (hh.tys 0) ε ga os
      (Ty.SupportList.iff.mp (hhs.tys 0)) hga hty hos (hObs.of_flatMap fun _ hm => hm)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'; rcases hr' with rfl | rfl <;> reflect_cov_child)
    refine reflectCombine_meaning (Ms := (hh.tys 0).map fun a => MathMeaning cons ι ηΓ (a.subst ts []))
      (ListForall₂.casesMeaning_map hall) ?_ ?_ hcs
    · intro xs w hx hb
      obtain ⟨ordered, hord, hb⟩ := Option.bind_eq_some_iff.mp hb
      exact ReflectTermEnv.con?_callsAll (fun y hy => hx y (reflectArgsInOrder_mem hord y hy)) hb
    · intro xs w hx hb
      obtain ⟨ordered, hord, hb⟩ := Option.bind_eq_some_iff.mp hb
      have hfst := ReflectTermEnv.con?_fst hb
      have hms := MathMeanings.of_forall₂ hx
      refine ⟨?_, fun hbool => absurd (by simpa using hbool) (ReflectTermEnv.con?_snd_ne_boolean hb)⟩
      rw [hfst, Option.bind_some]
      exact hmean ι η _ _ hms (interpretSlots_reflectArgsInOrder ι η hord)

set_option maxHeartbeats 4000000 in
/-- リストのリテラル（`[x, y]` の形。`E_List`・`E_ListRefined`）: 要素の式の言明から、リストの式の言明を得る。写しは要素の
写しの値の項を並べたリストの値の項で、要素の観測は案内の型の列の意味を満たす（`Check.checkExprAt_list_math`・
`Check.checkExprAt_listRefined_math`）。リストのリテラルは値を持たない（`Expr.valueOf?` が none）ので、篩の導入の層は
検査の結果だけから得る（検査器の版）。 -/
theorem Expr.MathMeaningAtInK.list {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    (hT : K.TypesConsSpec) (hN : K.MathConSpec) (hRL : K.MathRecListSpec) {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {t : Ty} {es : Exprs} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) (hes : Check.ExprSupport q (.list t es))
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ih : ∀ e ∈ es.reflectList, Expr.MathMeaningAtInK K Obs cons ι ts η Q B e q rows Δ C Γ Φ R .other E path ηΓ) :
    Expr.MathMeaningAtInK K Obs cons ι ts η Q B (.list t es) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeledK hK hS hr hD hη hΦ (Expr.reflectReadsPeeled_list B t es)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  have ht : t.Support (· ∈ q.formation.atoms) := hes.1
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨os, hos, hout⟩ := Option.bind_eq_some_iff.mp ho
  simp only [reflectOuts] at hout
  obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hout
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
  · rw [hgp] at hu
    subst hu
    rw [hS.unknown.1] at hc
    cases hc
  · rw [hgp] at hn
    subst hn
    obtain ⟨ga, rfl⟩ : ∃ ga, gs = [ga] := by
      match gs, hl with
      | [ga], _ => exact ⟨ga, rfl⟩
    have hhs : hh.Support q.formation.atoms := by
      simp only [Check.Guide.Support] at hg
      exact hg.1
    have hga : ga.Support q.formation.atoms := by
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      exact hg.2.1
    obtain ⟨hty, hmean⟩ :
        K.checkTypesAt q rows Δ C Γ Φ R (Check.child path' 0) es (hh.tys 0) ε ga = true ∧
          ∀ (ι' : SymbolModel) (η' : ObservationEnvModel) (xs : List (Option Term)),
            MathMeanings cons ι ηΓ ((hh.tys 0).map (·.subst ts [])) (interpretSlots ι' η' xs) →
            MathMeaning cons ι ηΓ (a.subst ts []) ((Term.listValue xs).interpret ι' η') := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl
      · exact hRL.list (p := p) hr hD hctx hhs ht ha hc hη hΦ
      · exact hRL.listRefined (p := p) hr hD hctx hhs ht ha hc hη hΦ
    simp only [reflectChild, List.getElem?_cons_zero, Option.getD_some] at hos
    have hall := Exprs.reflectCasesList?_types_mathMeaningK hT hN es ih (Check.child path' 0) (hh.tys 0) ε ga os
      (Ty.SupportList.iff.mp (hhs.tys 0)) hga hty hos (hObs.of_flatMap fun _ hm => hm)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'; rcases hr' with rfl | rfl <;> reflect_cov_child)
    refine reflectCombine_meaning (Ms := (hh.tys 0).map fun a => MathMeaning cons ι ηΓ (a.subst ts []))
      (ListForall₂.casesMeaning_map hall) ?_ ?_ hcs
    · intro xs w hx hb
      rw [reflectListBuild_eq hb]
      intro u hu
      cases hu
      simp only [Term.CallsAll]
      exact Term.slotsCallsAll_of_values xs hx
    · intro xs w hx hb
      rw [reflectListBuild_eq hb]
      have hms := MathMeanings.of_forall₂ hx
      rw [← interpretSlots_map_fst] at hms
      refine ⟨?_, fun hbool => absurd hbool (by simp)⟩
      rw [Option.bind_some]
      exact hmean ι η _ hms

set_option maxHeartbeats 4000000 in
/-- 右辺が構成子の呼出しのパイプ（`x |> Pair(y)` の形。`E_PipeConCall`）: 左辺と引数の式の言明から、パイプの式の言明を
得る。写しは左辺と引数の写しの値の項を欄に並べた構成子の値の項で、左辺と引数の観測の列は型の列の意味を満たす（検査器の版）。 -/
theorem Expr.MathMeaningAtInK.pipeConCall {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    (hT : K.TypesConsSpec) (hN : K.MathConSpec) (hRL : K.MathRecListSpec) {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {l : Expr} {c : ConName} {us : List Ty} {args : Exprs}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : cons = q.D.core.cons)
    (hsound : CheckFormation.Input.Sound q.formation q.D.core)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) (hes : Check.ExprSupport q (.pipe l (.conCall c us args)))
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ihl : Expr.MathMeaningAtInK K Obs cons ι ts η Q B l q rows Δ C Γ Φ R .other E path ηΓ)
    (ih : ∀ e ∈ args.reflectList, Expr.MathMeaningAtInK K Obs cons ι ts η Q B e q rows Δ C Γ Φ R .other E path ηΓ) :
    Expr.MathMeaningAtInK K Obs cons ι ts η Q B (.pipe l (.conCall c us args)) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeledK hK hS hr hD hη hΦ (Expr.reflectReadsPeeled_pipe B _ _)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  have hus : Ty.SupportList (· ∈ q.formation.atoms) us := hes.2.1
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨ol, hol, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨os, hos, hout⟩ := Option.bind_eq_some_iff.mp ho
  simp only [reflectOuts, List.map_cons] at hout
  obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hout
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
  · rw [hgp] at hu
    subst hu
    rw [hS.unknown.1] at hc
    cases hc
  · rw [hgp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    obtain ⟨gl, ga, rfl⟩ : ∃ gl ga, gs = [gl, ga] := by
      match gs, hl with
      | [gl, ga], _ => exact ⟨gl, ga, rfl⟩
    have hhs : hh.Support q.formation.atoms := by
      simp only [Check.Guide.Support] at hg
      exact hg.1
    have hgl : gl.Support q.formation.atoms := by
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      exact hg.2.1
    have hga : ga.Support q.formation.atoms := by
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      exact hg.2.2.1
    obtain ⟨hcl, hty, hmean⟩ :=
      hRL.pipeConCall (p := p) hr hD hcons hsound hctx hhs hus ha hc hη hΦ
    simp only [reflectChild, List.getElem?_cons_zero, Option.getD_some, List.getElem?_cons_succ] at hol hos
    have hml := ihl (Check.child path' 0) gl (hh.ty 0) ε ol (hhs.ty 0) hgl hcl hol
      (hObs.of_flatMap (fun _ hm => hm) ol List.mem_cons_self) (by reflect_cov_child)
    have hall := Exprs.reflectCasesList?_types_mathMeaningK hT hN args ih (Check.child path' 1) (hh.tys 0) ε ga os
      (Ty.SupportList.iff.mp (hhs.tys 0)) hga hty hos
      (fun o' ho' => hObs.of_flatMap (fun _ hm => hm) o' (List.mem_cons_of_mem _ ho')) (by reflect_cov_child)
    refine reflectCombine_meaning (Ms := (hh.ty 0 :: hh.tys 0).map fun a => MathMeaning cons ι ηΓ (a.subst ts []))
      (.cons hml (ListForall₂.casesMeaning_map hall)) ?_ ?_ hcs
    · intro xs w hx hb
      exact ReflectTermEnv.con?_callsAll hx hb
    · intro xs w hx hb
      have hfst := ReflectTermEnv.con?_fst hb
      have hms := MathMeanings.of_forall₂ hx
      rw [← interpretSlots_map_fst] at hms
      refine ⟨?_, fun hbool => absurd (by simpa using hbool) (ReflectTermEnv.con?_snd_ne_boolean hb)⟩
      rw [hfst, Option.bind_some]
      exact hmean ι η _ hms

set_option maxHeartbeats 4000000 in
/-- 右辺が構成子の値のパイプ（`x |> Some` の形。`E_PipeConValue`）: 左辺の式の言明から、パイプの式の言明を得る。写しは
左辺の写しの値の項を欄に置いた構成子の値の項である（検査器の版）。 -/
theorem Expr.MathMeaningAtInK.pipeConValue {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    (hRL : K.MathRecListSpec) {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {l : Expr} {c : ConName} {us : List Ty} {names : List String}
    {ps : List Ty} {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred}
    {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : cons = q.D.core.cons)
    (hsound : CheckFormation.Input.Sound q.formation q.D.core)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ)
    (hes : Check.ExprSupport q (.pipe l (.conValue c us names ps)))
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ihl : Expr.MathMeaningAtInK K Obs cons ι ts η Q B l q rows Δ C Γ Φ R .other E path ηΓ) :
    Expr.MathMeaningAtInK K Obs cons ι ts η Q B (.pipe l (.conValue c us names ps)) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeledK hK hS hr hD hη hΦ (Expr.reflectReadsPeeled_pipe B _ _)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  have hus : Ty.SupportList (· ∈ q.formation.atoms) us := hes.2.1
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨ol, hol, hout⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hout
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
  · rw [hgp] at hu
    subst hu
    rw [hS.unknown.1] at hc
    cases hc
  · rw [hgp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    obtain ⟨gl, rfl⟩ : ∃ gl, gs = [gl] := by
      match gs, hl with
      | [gl], _ => exact ⟨gl, rfl⟩
    have hhs : hh.Support q.formation.atoms := by
      simp only [Check.Guide.Support] at hg
      exact hg.1
    have hgl : gl.Support q.formation.atoms := by
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      exact hg.2.1
    obtain ⟨hcl, hmean⟩ := hRL.pipeConValue (p := p) hr hD hcons hsound hctx hhs hus ha hc hη hΦ
    simp only [reflectChild, List.getElem?_cons_zero, Option.getD_some] at hol
    have hml := ihl (Check.child path' 0) gl (hh.ty 0) ε ol (hhs.ty 0) hgl hcl hol
      (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
    refine reflectCombine_meaning (Ms := [hh.ty 0].map fun a => MathMeaning cons ι ηΓ (a.subst ts []))
      (.cons hml .nil) ?_ ?_ hcs
    · intro xs w hx hb
      exact ReflectTermEnv.con?_callsAll hx hb
    · intro xs w hx hb
      have hfst := ReflectTermEnv.con?_fst hb
      have hms := MathMeanings.of_forall₂ hx
      rw [← interpretSlots_map_fst] at hms
      refine ⟨?_, fun hbool => absurd (by simpa using hbool) (ReflectTermEnv.con?_snd_ne_boolean hb)⟩
      rw [hfst, Option.bind_some]
      exact hmean ι η _ hms

end


/-! ### record の更新の数学の読みの事実

record の更新（`E_RecordUpdate`・`E_RecordUpdateRefined`）の数学の読みの事実と網羅の判定を、検査器の組についての命題として
置く。開いた経路の検査器では、束縛した変数の列を照らす検査の開いた経路の版から得る。 -/

section
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}

/-- 局所の辞書の検査の意味: 局所の変数を指す辞書の検査が通れば、検査の型は、その局所の変数の観測で意味を満たす（開いた経路の実引数の検査の版）。 -/
theorem CheckOpenArguments.dict_var_math_open {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : CheckFormation.Input} {D : Declarations} {builtinSource : Check.BuiltinSource} {sat : CheckArguments.SatDec} {C : TypeCtx} {Γ : Ctx}
    {path : List Nat} {d : DictEv} {a : Ty} {g : CheckArguments.DictGuide} {j : Nat} {η : ObservationEnvModel}
    (hv : d.toVal = .var j) (hctx : CheckFormation.CtxSupport q.atoms Γ)
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts η Γ) (ha : a.Support (· ∈ q.atoms))
    (h : CheckOpenArguments.dict q D builtinSource sat C Γ path d a g = true) : MathMeaning cons ι η (a.subst ts []) (η j) := by
  cases d with
  | «local» i =>
    simp only [DictEv.toVal, Val.var.injEq] at hv
    subst hv
    cases g <;> simp only [CheckOpenArguments.dict] at h <;> try contradiction
    all_goals (split at h <;> try contradiction)
    all_goals
      rename_i cl t hb'
      have heq := (CheckCompare.rawTyEq_spec (hctx _ _ hb') ha).mp h
      subst heq
      exact hη.2 _ _ hb'
  | clause s i depth =>
    simp only [DictEv.toVal, Val.var.injEq] at hv
    subst hv
    cases g <;> simp only [CheckOpenArguments.dict] at h <;> try contradiction
    all_goals (split at h <;> try contradiction)
    all_goals
      rename_i cl t hb'
      have heq := (CheckCompare.rawTyEq_spec (hctx _ _ hb') ha).mp h
      subst heq
      exact hη.2 _ _ hb'
  | impl _ _ _ _ => simp [DictEv.toVal] at hv
  | super _ _ => simp [DictEv.toVal] at hv

/-- 変数の値の検査の数学の意味（深さが 0 で、辞書を検査する文脈が同じ文脈の場合）: 変数を辞書として検査する場合も、
辞書の型はその局所の型である（開いた経路の実引数の検査の版）。 -/
theorem CheckOpenArguments.arg_var_math_self_open {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : CheckFormation.Input} {D : Declarations} {builtinSource : Check.BuiltinSource} {sat : CheckArguments.SatDec}
    {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {limit : Nat} {j : Nat} {η : ObservationEnvModel}
    (hr : q.reading = .math) (hctx : CheckFormation.CtxSupport q.atoms Γ)
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts η Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι η = true) :
    (g : CheckArguments.ArgGuide) → (path : List Nat) → (b : Ty) → b.Support (· ∈ q.atoms) → g.Support q.atoms →
    CheckOpenArguments.arg q D builtinSource sat C Γ 0 Γ Φ limit path (.var j) b g = true →
    MathMeaning cons ι η (b.subst ts []) (η j)
  | .var, path, b, hb, _, h => by
    simp only [CheckOpenArguments.arg] at h
    split at h
    · rename_i b' hb'
      simp only [Bool.and_eq_true] at h
      have heq := (CheckCompare.rawTyEq_spec (hctx j b' hb') hb).mp h.1
      subst heq
      exact hη.2 j b' hb'
    · cases h
  | .dictionary d b0 g0, path, b, hb, hg, h => by
    simp only [CheckOpenArguments.arg, Bool.and_eq_true] at h
    obtain ⟨hv, heq, hd⟩ := h
    have hv' : d.toVal = .var j := by
      cases d with
      | «local» i => simp [CheckArguments.valueEq, DictEv.toVal, Val.rename] at hv ⊢; omega
      | clause s i depth => simp [CheckArguments.valueEq, DictEv.toVal, Val.rename] at hv ⊢; omega
      | impl _ _ _ _ => simp [CheckArguments.valueEq, DictEv.toVal, Val.rename] at hv
      | super _ _ => simp [CheckArguments.valueEq, DictEv.toVal, Val.rename] at hv
    have hb0 : b0.Support (· ∈ q.atoms) := hg.2.1
    rw [Ty.shiftV_zero] at heq
    have heq' := (CheckCompare.rawTyEq_spec hb0 hb).mp heq
    subst heq'
    exact CheckOpenArguments.dict_var_math_open hv' hctx hη hb0 hd
  | .refine base pred s proof g, path, b, hb, hg, h => by
    simp only [CheckOpenArguments.arg, Val.toTerm?, Bool.and_eq_true] at h
    obtain ⟨heq, hin, -, -, -, hpf, -⟩ := h
    have hbase : (Ty.refined base pred).Support (· ∈ q.atoms) := hg.1
    have heq := (CheckCompare.rawTyEq_spec hbase hb).mp heq
    subst heq
    have ih := CheckOpenArguments.arg_var_math_self_open hr hctx hη hΦ g (path ++ [0]) base hg.1 hg.2 hin
    rw [hr] at hpf
    have hgoal := LogicCertificate.checkAt_math_holds_subst hpf hη hΦ
    rw [Pred.interpret_open] at hgoal
    have hv : (Term.var j).interpret ι η = η j := by simp [Term.interpret]
    rw [← hv] at ih ⊢
    exact MathMeaning.subst_refined_iff.mpr ⟨ih, (Pred.interpret_conjuncts _ _).mp hgoal⟩
  | .const, _, _, _, _, h => by simp [CheckOpenArguments.arg] at h
  | .con, _, _, _, _, h => by simp [CheckOpenArguments.arg] at h
  | .conFields _ _, _, _, _, _, h => by simp [CheckOpenArguments.arg] at h
  | .list _, _, _, _, _, h => by simp [CheckOpenArguments.arg] at h

/-- 変数の列の値の検査の数学の意味（深さが 0 で、辞書を検査する文脈が同じ文脈の場合）（開いた経路の実引数の検査の版）。 -/
theorem CheckOpenArguments.valsTys_vars_math_self_open {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : CheckFormation.Input} {D : Declarations} {builtinSource : Check.BuiltinSource} {sat : CheckArguments.SatDec}
    {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {limit : Nat} {η : ObservationEnvModel}
    (hr : q.reading = .math) (hD : DataTransport cons ι D.core) (hctx : CheckFormation.CtxSupport q.atoms Γ)
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts η Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι η = true) :
    (js : List Nat) → (as : List Ty) → (gs : List CheckArguments.ElemGuide) → (path : List Nat) →
    (∀ a ∈ as, a.Support (· ∈ q.atoms)) → CheckArguments.ElemGuidesSupport q.atoms gs →
    CheckOpenArguments.valsTys q D builtinSource sat C Γ 0 Γ Φ limit path (js.map Val.var) as gs = true →
    MathMeanings cons ι η (as.map (·.subst ts [])) (js.map η)
  | [], [], [], _, _, _, _ => .nil
  | j :: js, a :: as, .mk b g c :: gs, path, has, hgs, h => by
    simp only [List.map_cons, CheckOpenArguments.valsTys, Bool.and_eq_true] at h
    obtain ⟨-, harg, hle, hrest⟩ := h
    obtain ⟨⟨hb, hg, hc⟩, hgs⟩ := hgs
    have hm := CheckOpenArguments.arg_var_math_self_open (cons := cons) (ts := ts) hr hctx hη hΦ g _ b hb hg harg
    rw [hr] at hle
    have hm' := LeCertificate.checkAs_math_transfer_subst hD hb (has a (by simp)) hc hle hη hΦ _ hm
    exact .cons hm' (CheckOpenArguments.valsTys_vars_math_self_open hr hD hctx hη hΦ js as gs _
      (fun a' ha' => has a' (by simp [ha'])) hgs hrest)
  | [], [], _ :: _, _, _, _, h => by simp [CheckOpenArguments.valsTys] at h
  | [], _ :: _, _, _, _, _, h => by simp [CheckOpenArguments.valsTys] at h
  | _ :: _, [], _, _, _, _, h => by simp [CheckOpenArguments.valsTys] at h
  | _ :: _, _ :: _, [], _, _, _, h => by simp [CheckOpenArguments.valsTys] at h

/-- record の更新（`E_RecordUpdate`）の検査の意味: 元の値が構成子 `c` の観測 `fs` で data の型の意味を満たし、書いた順の
観測の列 `os` が案内の型の列の意味を満たせば、書いた位置を `os` に、書かない位置を `fs` の欄にした構成子の値は、検査の型の
意味を満たす（開いた経路の検査器の版）。 -/
theorem CheckOpen.checkExprAt_recordUpdate_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {c : ConName} {us : List Ty} {n : Nat} {positions : List Nat} {base : Expr}
    {args : Exprs} {a : Ty} {ε : Eff} {hh : Check.Hints} {gb ga : Check.Guide}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : cons = q.D.core.cons)
    (hsound : CheckFormation.Input.Sound q.formation q.D.core)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) (hhs : hh.Support q.formation.atoms)
    (hus : Ty.SupportList (· ∈ q.formation.atoms) us) (ha : a.Support (· ∈ q.formation.atoms))
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.recordUpdate c us n positions base args) a ε
      (.node .E_RecordUpdate hh [gb, ga]) = true)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    ∃ cd, q.D.cons c = some cd ∧
      CheckOpen.checkExprAt q rows Δ C Γ Φ R .other (Check.child path 0) base (Ty.data cd.data us) ε gb = true ∧
      CheckOpen.checkTypesAt q rows Δ C Γ Φ R (Check.child path 1) args (hh.tys 0) ε ga = true ∧
      ∀ (fs os : List (Option Observation)) (ι' : SymbolModel) (η' : ObservationEnvModel) (xs : List (Option Term)),
        MathMeaning cons ι ηΓ ((Ty.data cd.data us).subst ts []) (some (.dataValue c fs)) →
        MathMeanings cons ι ηΓ ((hh.tys 0).map (·.subst ts [])) os →
        interpretSlots ι' η' xs = recordUpdateFields n positions os fs →
        MathMeaning cons ι ηΓ (a.subst ts []) ((Term.dataValue c xs).interpret ι' η') := by
  rw [CheckOpen.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · rename_i cd hcd
    split at hc
    · rename_i δ hδ
      simp only [Check.allChecks, Bool.and_eq_true, Bool.and_true, decide_eq_true_eq] at hc
      obtain ⟨heqa, ⟨hlen, hn⟩, -, hbase, hty, hvt, -, hwf, -, hpos⟩ := hc
      refine ⟨cd, hcd, hbase, hty, fun fs os ι' η' xs hm hms hxs => ?_⟩
      have hsrc : (Ty.data cd.data us).Support (· ∈ q.formation.atoms) := by simpa [Ty.Support] using hus
      have hl : os.length = (hh.tys 0).length := hms.length_eq.trans (by simp)
      have hpl : positions.length = os.length := by
        rw [hl]; exact (recordUpdatePositionsOkB_iff.mp hpos).2.2.2
      have htys : ∀ b ∈ hh.tys 0, b.Support (· ∈ q.formation.atoms) := Ty.SupportList.iff.mp (hhs.tys 0)
      have hfsup := hsound.fields c cd hcd
      have hw : ∀ f ∈ cd.args, f.WF 0 cd.ntys 0 := by
        intro f hf
        have h1 := List.all_eq_true.mp hwf f hf
        exact CheckFormation.wfTy_sound (Ty.SupportList.iff.mp hfsup f hf) h1
      -- 元の値と書いた欄の値を積んだ環境
      have hms1 : MathMeanings cons ι ηΓ ((Ty.data cd.data us :: hh.tys 0).map (·.subst ts []))
          (some (.dataValue c fs) :: os) := .cons hm hms
      have hη1 := ObservationEnvModel.MathCtxSubst.bindParams hη hms1
      have hlen1 : (some (Observation.dataValue c fs) :: os).length = (hh.tys 0).length + 1 := by simp [hl]
      have hδ' : CheckPatterns.altsTy q.formation q.D.core
          [⟨recordUpdatePattern c n positions, List.range (recordUpdatePattern c n positions).binders⟩]
          ((Ty.data cd.data us).shiftV (some (Observation.dataValue c fs) :: os).length 0) = some δ := by
        rw [hlen1]; exact hδ
      have hδm := Check.recordUpdate_keptMeanings_shift hcons hsound hcd hus hη.1 _ hδ' hm
      have hη2 := ObservationEnvModel.MathCtxSubst.bindParams hη1 hδm
      have hkl : (recordKeptFields n positions fs).length = δ.length := hδm.length_eq.trans (by simp)
      have hΦ1 := liftMany_interpret_bindArgs hΦ (some (.dataValue c fs) :: os)
      rw [hlen1] at hΦ1
      have hΦ2 := liftMany_interpret_bindArgs hΦ1 (recordKeptFields n positions fs)
      rw [hkl] at hΦ2
      have hδs : ∀ b ∈ δ, b.Support (· ∈ q.formation.atoms) :=
        Ty.SupportList.iff.mp (CheckPatterns.altsTy_support hsound
          ((Ty.support_shiftV_iff _ _ _ _).mpr hsrc) hδ)
      have hctx2 := CheckFormation.CtxSupport.bindParams
        (CheckFormation.CtxSupport.bindParams hctx (fun b hb => by
          rcases List.mem_cons.mp hb with rfl | hb
          · exact hsrc
          · exact htys b hb)) hδs
      have hsh : Ty.SupportList (· ∈ q.formation.atoms)
          (shiftTs ((hh.tys 0).length + 1 + δ.length) us) := Check.types_support_shift hus _
      have hfs : ∀ f ∈ cd.args.map
          (CheckFormation.substTy q.formation (shiftTs ((hh.tys 0).length + 1 + δ.length) us) []),
          f.Support (· ∈ q.formation.atoms) := by
        intro f hf
        obtain ⟨f0, hf0, rfl⟩ := List.mem_map.mp hf
        exact CheckFormation.substTy_support (Ty.SupportList.iff.mp hfsup f0 hf0) hsh (by simp)
      have hga : CheckArguments.ElemGuidesSupport q.formation.atoms (hh.args 0) := by
        unfold Check.Hints.args
        cases h0 : hh.arguments[0]? with
        | none => simp [CheckArguments.ElemGuidesSupport]
        | some gs0 => exact hhs.arguments gs0 (List.mem_of_getElem? h0)
      unfold CheckOpen.valsTys at hvt
      rw [recordUpdateValues_boundVars, recordUpdatePattern_binders c n positions fs] at hvt
      have hm2 := CheckOpenArguments.valsTys_vars_math_self_open (cons := cons) (ts := ts) hr hD hctx2 hη2 hΦ2 _ _ _ _
        hfs hga hvt
      rw [← hl, recordUpdateIndices_bindArgs _ _ os fs n positions hpl, ← hxs, List.map_map] at hm2
      have hsh' : Ty.SupportList (· ∈ q.formation.atoms) (shiftTs (os.length + 1 + δ.length) us) :=
        Check.types_support_shift hus _
      have hX : ∀ i, ((ηΓ.bindArgs (some (Observation.dataValue c fs) :: os)).bindArgs
          (recordKeptFields n positions fs)) (shiftIndex (os.length + 1 + δ.length) 0 i) = ηΓ i := by
        intro i
        rw [show os.length + 1 + δ.length =
          (some (Observation.dataValue c fs) :: os).length + (recordKeptFields n positions fs).length by
            simp [hkl]]
        exact ObservationEnvModel.bindArgs_bindArgs_shift_zero _ _ _ i
      have hm3 : MathMeanings cons ι ηΓ (cd.args.map (·.subst (us.map (·.subst ts [])) []))
          (interpretSlots ι' η' xs) := by
        refine MathMeanings.map_imp cd.args hm2 (fun f hf o hmo => ?_)
        have hfS := Ty.SupportList.iff.mp hfsup f hf
        simp only [Function.comp] at hmo
        rw [CheckFormation.substTy_eq hfS hsh' (by simp), subst_shiftTs_eq_shiftV (hw f hf),
          Ty.subst_shiftV_closed hη.1] at hmo
        have hmo' := hmo.unshiftV hX rfl
        rwa [Ty.subst_subst_typeArgs_of_support (hw f hf) (by omega) hfS ts] at hmo'
      have hdat : a = .data cd.data us :=
        ((CheckCompare.rawTyEq_spec hsrc ha).mp heqa).symm
      rw [hdat, Ty.subst_data_map]
      exact MathMeaning.dataValue_interpret ι' η' (by rw [hcons]; exact hcd) rfl (by simp; omega) hw hm3
    · simp at hc
  · simp at hc

/-- 篩を持つ record の更新（`E_RecordUpdateRefined`）の検査の意味: `E_RecordUpdate` と同じ形で、篩の述語は、更新した値の
変数を並べた構成子の値を自己に開いた述語の証明書から得る（開いた経路の検査器の版）。 -/
theorem CheckOpen.checkExprAt_recordUpdateRefined_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {c : ConName} {us : List Ty} {n : Nat} {positions : List Nat} {base : Expr}
    {args : Exprs} {a : Ty} {ε : Eff} {hh : Check.Hints} {gb ga : Check.Guide}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : cons = q.D.core.cons)
    (hsound : CheckFormation.Input.Sound q.formation q.D.core)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) (hhs : hh.Support q.formation.atoms)
    (hus : Ty.SupportList (· ∈ q.formation.atoms) us) (ha : a.Support (· ∈ q.formation.atoms))
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.recordUpdate c us n positions base args) a ε
      (.node .E_RecordUpdateRefined hh [gb, ga]) = true)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    ∃ cd, q.D.cons c = some cd ∧
      CheckOpen.checkExprAt q rows Δ C Γ Φ R .other (Check.child path 0) base (Ty.data cd.data us) ε gb = true ∧
      CheckOpen.checkTypesAt q rows Δ C Γ Φ R (Check.child path 1) args (hh.tys 0) ε ga = true ∧
      ∀ (fs os : List (Option Observation)) (ι' : SymbolModel) (η' : ObservationEnvModel) (xs : List (Option Term)),
        MathMeaning cons ι ηΓ ((Ty.data cd.data us).subst ts []) (some (.dataValue c fs)) →
        MathMeanings cons ι ηΓ ((hh.tys 0).map (·.subst ts [])) os →
        interpretSlots ι' η' xs = recordUpdateFields n positions os fs →
        MathMeaning cons ι ηΓ (a.subst ts []) ((Term.dataValue c xs).interpret ι' η') := by
  rw [CheckOpen.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · rename_i _ rd cd hrd hcd
    split at hc
    · rename_i δ hδ
      simp only [Check.allChecks, Bool.and_eq_true, Bool.and_true, decide_eq_true_eq] at hc
      obtain ⟨heqa, ⟨hlen, hn⟩, -, hbase, hty, hvt, -, hwf, -, hpf, hpos⟩ := hc
      refine ⟨cd, hcd, hbase, hty, fun fs os ι' η' xs hm hms hxs => ?_⟩
      have hsrc : (Ty.data cd.data us).Support (· ∈ q.formation.atoms) := by simpa [Ty.Support] using hus
      have hl : os.length = (hh.tys 0).length := hms.length_eq.trans (by simp)
      have hpl : positions.length = os.length := by
        rw [hl]; exact (recordUpdatePositionsOkB_iff.mp hpos).2.2.2
      have htys : ∀ b ∈ hh.tys 0, b.Support (· ∈ q.formation.atoms) := Ty.SupportList.iff.mp (hhs.tys 0)
      have hfsup := hsound.fields c cd hcd
      have hw : ∀ f ∈ cd.args, f.WF 0 cd.ntys 0 := by
        intro f hf
        have h1 := List.all_eq_true.mp hwf f hf
        exact CheckFormation.wfTy_sound (Ty.SupportList.iff.mp hfsup f hf) h1
      -- 元の値と書いた欄の値を積んだ環境
      have hms1 : MathMeanings cons ι ηΓ ((Ty.data cd.data us :: hh.tys 0).map (·.subst ts []))
          (some (.dataValue c fs) :: os) := .cons hm hms
      have hη1 := ObservationEnvModel.MathCtxSubst.bindParams hη hms1
      have hlen1 : (some (Observation.dataValue c fs) :: os).length = (hh.tys 0).length + 1 := by simp [hl]
      have hδ' : CheckPatterns.altsTy q.formation q.D.core
          [⟨recordUpdatePattern c n positions, List.range (recordUpdatePattern c n positions).binders⟩]
          ((Ty.data cd.data us).shiftV (some (Observation.dataValue c fs) :: os).length 0) = some δ := by
        rw [hlen1]; exact hδ
      have hδm := Check.recordUpdate_keptMeanings_shift hcons hsound hcd hus hη.1 _ hδ' hm
      have hη2 := ObservationEnvModel.MathCtxSubst.bindParams hη1 hδm
      have hkl : (recordKeptFields n positions fs).length = δ.length := hδm.length_eq.trans (by simp)
      have hΦ1 := liftMany_interpret_bindArgs hΦ (some (.dataValue c fs) :: os)
      rw [hlen1] at hΦ1
      have hΦ2 := liftMany_interpret_bindArgs hΦ1 (recordKeptFields n positions fs)
      rw [hkl] at hΦ2
      have hδs : ∀ b ∈ δ, b.Support (· ∈ q.formation.atoms) :=
        Ty.SupportList.iff.mp (CheckPatterns.altsTy_support hsound
          ((Ty.support_shiftV_iff _ _ _ _).mpr hsrc) hδ)
      have hctx2 := CheckFormation.CtxSupport.bindParams
        (CheckFormation.CtxSupport.bindParams hctx (fun b hb => by
          rcases List.mem_cons.mp hb with rfl | hb
          · exact hsrc
          · exact htys b hb)) hδs
      have hsh : Ty.SupportList (· ∈ q.formation.atoms)
          (shiftTs ((hh.tys 0).length + 1 + δ.length) us) := Check.types_support_shift hus _
      have hfs : ∀ f ∈ cd.args.map
          (CheckFormation.substTy q.formation (shiftTs ((hh.tys 0).length + 1 + δ.length) us) []),
          f.Support (· ∈ q.formation.atoms) := by
        intro f hf
        obtain ⟨f0, hf0, rfl⟩ := List.mem_map.mp hf
        exact CheckFormation.substTy_support (Ty.SupportList.iff.mp hfsup f0 hf0) hsh (by simp)
      have hga : CheckArguments.ElemGuidesSupport q.formation.atoms (hh.args 0) := by
        unfold Check.Hints.args
        cases h0 : hh.arguments[0]? with
        | none => simp [CheckArguments.ElemGuidesSupport]
        | some gs0 => exact hhs.arguments gs0 (List.mem_of_getElem? h0)
      unfold CheckOpen.valsTys at hvt
      rw [recordUpdateValues_boundVars, recordUpdatePattern_binders c n positions fs] at hvt hpf
      have hm2 := CheckOpenArguments.valsTys_vars_math_self_open (cons := cons) (ts := ts) hr hD hctx2 hη2 hΦ2 _ _ _ _
        hfs hga hvt
      have hslots : interpretSlots ι
          ((ηΓ.bindArgs (some (Observation.dataValue c fs) :: os)).bindArgs (recordKeptFields n positions fs))
          (Val.toTermSlots ((recordUpdateIndices n positions (hh.tys 0).length
            (recordKeptFields n positions fs).length).map Val.var)) = interpretSlots ι' η' xs := by
        rw [interpretSlots_toTermSlots_vars, ← hl, recordUpdateIndices_bindArgs _ _ os fs n positions hpl, ← hxs]
      rw [hr] at hpf
      have hgoal := LogicCertificate.checkAt_math_holds_subst hpf hη2 hΦ2
      rw [Pred.interpret_open, ObservationEnvModel.bindArgs_bindArgs_eq_append,
        show (hh.tys 0).length + 1 + δ.length =
          ((some (Observation.dataValue c fs) :: os) ++ recordKeptFields n positions fs).length by
            simp [hl, hkl]; omega,
        Pred.interpret_liftRef_bindArgs, ← ObservationEnvModel.bindArgs_bindArgs_eq_append] at hgoal
      simp only [Term.interpret] at hgoal
      rw [hslots] at hgoal
      rw [← hl, recordUpdateIndices_bindArgs _ _ os fs n positions hpl, ← hxs, List.map_map] at hm2
      have hsh' : Ty.SupportList (· ∈ q.formation.atoms) (shiftTs (os.length + 1 + δ.length) us) :=
        Check.types_support_shift hus _
      have hX : ∀ i, ((ηΓ.bindArgs (some (Observation.dataValue c fs) :: os)).bindArgs
          (recordKeptFields n positions fs)) (shiftIndex (os.length + 1 + δ.length) 0 i) = ηΓ i := by
        intro i
        rw [show os.length + 1 + δ.length =
          (some (Observation.dataValue c fs) :: os).length + (recordKeptFields n positions fs).length by
            simp [hkl]]
        exact ObservationEnvModel.bindArgs_bindArgs_shift_zero _ _ _ i
      have hm3 : MathMeanings cons ι ηΓ (cd.args.map (·.subst (us.map (·.subst ts [])) []))
          (interpretSlots ι' η' xs) := by
        refine MathMeanings.map_imp cd.args hm2 (fun f hf o hmo => ?_)
        have hfS := Ty.SupportList.iff.mp hfsup f hf
        simp only [Function.comp] at hmo
        rw [CheckFormation.substTy_eq hfS hsh' (by simp), subst_shiftTs_eq_shiftV (hw f hf),
          Ty.subst_shiftV_closed hη.1] at hmo
        have hmo' := hmo.unshiftV hX rfl
        rwa [Ty.subst_subst_typeArgs_of_support (hw f hf) (by omega) hfS ts] at hmo'
      have hrs : (Ty.refined (.data cd.data us) (rd.refinement c)).Support (· ∈ q.formation.atoms) := by
        simpa [Ty.Support] using hus
      have hdat : a = .refined (.data cd.data us) (rd.refinement c) :=
        ((CheckCompare.rawTyEq_spec hrs ha).mp heqa).symm
      have hbasem : MathMeaning cons ι ηΓ ((Ty.data cd.data us).subst ts []) ((Term.dataValue c xs).interpret ι' η') := by
        rw [Ty.subst_data_map]
        exact MathMeaning.dataValue_interpret ι' η' (by rw [hcons]; exact hcd) rfl (by simp; omega) hw hm3
      rw [hdat]
      refine MathMeaning.subst_refined_iff.mpr ⟨hbasem, (Pred.interpret_conjuncts _ _).mp ?_⟩
      simpa only [Term.interpret] using hgoal
    · simp at hc
  · simp at hc

/-- record の更新の検査（`E_RecordUpdate`）が通れば、更新する構成子の data の宣言の構成子はその構成子だけである（網羅の判定）（開いた経路の検査器の版）。 -/
theorem CheckOpen.checkExprAt_recordUpdate_singleCon {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {c : ConName} {us : List Ty} {n : Nat}
    {positions : List Nat} {base : Expr} {args : Exprs} {a : Ty} {ε : Eff} {hh : Check.Hints} {gb ga : Check.Guide}
    {cd : ConDecl} (hsound : CheckFormation.Input.Sound q.formation q.D.core)
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.recordUpdate c us n positions base args) a ε
      (.node .E_RecordUpdate hh [gb, ga]) = true) (hcd : q.D.cons c = some cd) :
    ∀ c' cd', q.D.cons c' = some cd' → cd'.data = cd.data → c' = c := by
  rw [CheckOpen.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · rename_i cd0 hcd0
    rw [hcd] at hcd0
    cases hcd0
    split at hc
    · rename_i δ hδ
      simp only [Check.allChecks, Bool.and_eq_true, Bool.and_true, decide_eq_true_eq] at hc
      obtain ⟨-, -, -, -, -, -, -, -, hex, -⟩ := hc
      exact CheckPatterns.exhaustiveWithView_singleCon hsound.ctors hex
    · cases hc
  · cases hc

/-- record の更新の検査（`E_RecordUpdateRefined`）が通れば、更新する構成子の data の宣言の構成子はその構成子だけである（開いた経路の検査器の版）。 -/
theorem CheckOpen.checkExprAt_recordUpdateRefined_singleCon {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx}
    {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {c : ConName}
    {us : List Ty} {n : Nat} {positions : List Nat} {base : Expr} {args : Exprs} {a : Ty} {ε : Eff} {hh : Check.Hints}
    {gb ga : Check.Guide} {cd : ConDecl} (hsound : CheckFormation.Input.Sound q.formation q.D.core)
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.recordUpdate c us n positions base args) a ε
      (.node .E_RecordUpdateRefined hh [gb, ga]) = true) (hcd : q.D.cons c = some cd) :
    ∀ c' cd', q.D.cons c' = some cd' → cd'.data = cd.data → c' = c := by
  rw [CheckOpen.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · rename_i _ rd cd0 hrd hcd0
    rw [hcd] at hcd0
    cases hcd0
    split at hc
    · rename_i δ hδ
      simp only [Check.allChecks, Bool.and_eq_true, Bool.and_true, decide_eq_true_eq] at hc
      obtain ⟨-, -, -, -, -, -, -, -, hex, -, -⟩ := hc
      exact CheckPatterns.exhaustiveWithView_singleCon hsound.ctors hex
    · cases hc
  · cases hc

end

/-- record の更新の数学の読みの事実と網羅の判定。 -/
structure ReflectChecker.MathUpdateSpec (K : ReflectChecker) : Prop where
  recordUpdate : ∀ {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {c : ConName} {us : List Ty} {n : Nat} {positions : List Nat} {base : Expr}
    {args : Exprs} {a : Ty} {ε : Eff} {hh : Check.Hints} {gb ga : Check.Guide}
    (_ : q.reading = .math) (_ : DataTransport cons ι q.D.core) (_ : cons = q.D.core.cons)
    (_ : CheckFormation.Input.Sound q.formation q.D.core)
    (_ : CheckFormation.CtxSupport q.formation.atoms Γ) (_ : hh.Support q.formation.atoms)
    (_ : Ty.SupportList (· ∈ q.formation.atoms) us) (_ : a.Support (· ∈ q.formation.atoms))
    (_ : K.checkExprAt q rows Δ C Γ Φ R p path (.recordUpdate c us n positions base args) a ε
      (.node .E_RecordUpdate hh [gb, ga]) = true)
    {ηΓ : ObservationEnvModel} (_ : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (_ : ∀ x ∈ Φ, x.interpret ι ηΓ = true),
    ∃ cd, q.D.cons c = some cd ∧
      K.checkExprAt q rows Δ C Γ Φ R .other (Check.child path 0) base (Ty.data cd.data us) ε gb = true ∧
      K.checkTypesAt q rows Δ C Γ Φ R (Check.child path 1) args (hh.tys 0) ε ga = true ∧
      ∀ (fs os : List (Option Observation)) (ι' : SymbolModel) (η' : ObservationEnvModel) (xs : List (Option Term)),
        MathMeaning cons ι ηΓ ((Ty.data cd.data us).subst ts []) (some (.dataValue c fs)) →
        MathMeanings cons ι ηΓ ((hh.tys 0).map (·.subst ts [])) os →
        interpretSlots ι' η' xs = recordUpdateFields n positions os fs →
        MathMeaning cons ι ηΓ (a.subst ts []) ((Term.dataValue c xs).interpret ι' η')
  recordUpdateRefined : ∀ {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {c : ConName} {us : List Ty} {n : Nat} {positions : List Nat} {base : Expr}
    {args : Exprs} {a : Ty} {ε : Eff} {hh : Check.Hints} {gb ga : Check.Guide}
    (_ : q.reading = .math) (_ : DataTransport cons ι q.D.core) (_ : cons = q.D.core.cons)
    (_ : CheckFormation.Input.Sound q.formation q.D.core)
    (_ : CheckFormation.CtxSupport q.formation.atoms Γ) (_ : hh.Support q.formation.atoms)
    (_ : Ty.SupportList (· ∈ q.formation.atoms) us) (_ : a.Support (· ∈ q.formation.atoms))
    (_ : K.checkExprAt q rows Δ C Γ Φ R p path (.recordUpdate c us n positions base args) a ε
      (.node .E_RecordUpdateRefined hh [gb, ga]) = true)
    {ηΓ : ObservationEnvModel} (_ : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (_ : ∀ x ∈ Φ, x.interpret ι ηΓ = true),
    ∃ cd, q.D.cons c = some cd ∧
      K.checkExprAt q rows Δ C Γ Φ R .other (Check.child path 0) base (Ty.data cd.data us) ε gb = true ∧
      K.checkTypesAt q rows Δ C Γ Φ R (Check.child path 1) args (hh.tys 0) ε ga = true ∧
      ∀ (fs os : List (Option Observation)) (ι' : SymbolModel) (η' : ObservationEnvModel) (xs : List (Option Term)),
        MathMeaning cons ι ηΓ ((Ty.data cd.data us).subst ts []) (some (.dataValue c fs)) →
        MathMeanings cons ι ηΓ ((hh.tys 0).map (·.subst ts [])) os →
        interpretSlots ι' η' xs = recordUpdateFields n positions os fs →
        MathMeaning cons ι ηΓ (a.subst ts []) ((Term.dataValue c xs).interpret ι' η')
  recordUpdate_singleCon : ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {c : ConName} {us : List Ty} {n : Nat}
    {positions : List Nat} {base : Expr} {args : Exprs} {a : Ty} {ε : Eff} {hh : Check.Hints} {gb ga : Check.Guide}
    {cd : ConDecl} (_ : CheckFormation.Input.Sound q.formation q.D.core)
    (_ : K.checkExprAt q rows Δ C Γ Φ R p path (.recordUpdate c us n positions base args) a ε
      (.node .E_RecordUpdate hh [gb, ga]) = true) (_ : q.D.cons c = some cd),
    ∀ c' cd', q.D.cons c' = some cd' → cd'.data = cd.data → c' = c
  recordUpdateRefined_singleCon : ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx}
    {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {c : ConName}
    {us : List Ty} {n : Nat} {positions : List Nat} {base : Expr} {args : Exprs} {a : Ty} {ε : Eff} {hh : Check.Hints}
    {gb ga : Check.Guide} {cd : ConDecl} (_ : CheckFormation.Input.Sound q.formation q.D.core)
    (_ : K.checkExprAt q rows Δ C Γ Φ R p path (.recordUpdate c us n positions base args) a ε
      (.node .E_RecordUpdateRefined hh [gb, ga]) = true) (_ : q.D.cons c = some cd),
    ∀ c' cd', q.D.cons c' = some cd' → cd'.data = cd.data → c' = c

/-- 閉じた経路の検査器は、record の更新の数学の読みの事実を満たす。 -/
theorem Check.reflectChecker_mathUpdateSpec : Check.reflectChecker.MathUpdateSpec where
  recordUpdate := @Check.checkExprAt_recordUpdate_math
  recordUpdateRefined := @Check.checkExprAt_recordUpdateRefined_math
  recordUpdate_singleCon := @Check.checkExprAt_recordUpdate_singleCon
  recordUpdateRefined_singleCon := @Check.checkExprAt_recordUpdateRefined_singleCon

/-- 開いた経路の検査器は、record の更新の数学の読みの事実を満たす。 -/
theorem CheckOpen.reflectChecker_mathUpdateSpec : CheckOpen.reflectChecker.MathUpdateSpec where
  recordUpdate := @CheckOpen.checkExprAt_recordUpdate_math
  recordUpdateRefined := @CheckOpen.checkExprAt_recordUpdateRefined_math
  recordUpdate_singleCon := @CheckOpen.checkExprAt_recordUpdate_singleCon
  recordUpdateRefined_singleCon := @CheckOpen.checkExprAt_recordUpdateRefined_singleCon

section
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}

set_option maxHeartbeats 4000000 in
/-- record の更新（`r with { x = e }` の形。`E_RecordUpdate`・`E_RecordUpdateRefined`）: 元の値と書いた欄の式の言明から、
record の更新の式の言明を得る。写しの値は、書いた位置を書いた欄の値の項に、書かない位置を元の値の欄の読みにした構成子の
値の項であり（`ReflectTermEnv.recordUpdate?_meaning`）、その解釈は検査の型の意味を満たす
（`hU.recordUpdate (p := p)`・`hU.recordUpdateRefined (p := p)`）（検査器の版）。 -/
theorem Expr.MathMeaningAtInK.recordUpdate {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    (hT : K.TypesConsSpec) (hN : K.MathConSpec) (hU : K.MathUpdateSpec) {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {c : ConName} {us : List Ty} {n : Nat} {positions : List Nat}
    {base : Expr} {args : Exprs} {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx}
    {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : cons = q.D.core.cons)
    (hsound : CheckFormation.Input.Sound q.formation q.D.core)
    (hag : E.RecordUpdateAgree cons)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ)
    (hes : Check.ExprSupport q (.recordUpdate c us n positions base args))
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ihb : Expr.MathMeaningAtInK K Obs cons ι ts η Q B base q rows Δ C Γ Φ R .other E path ηΓ)
    (ih : ∀ e ∈ args.reflectList, Expr.MathMeaningAtInK K Obs cons ι ts η Q B e q rows Δ C Γ Φ R .other E path ηΓ) :
    Expr.MathMeaningAtInK K Obs cons ι ts η Q B (.recordUpdate c us n positions base args) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeledK hK hS hr hD hη hΦ (Expr.reflectReadsPeeled_recordUpdate B _ _ _ _ _ _)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  have hus : Ty.SupportList (· ∈ q.formation.atoms) us := hes.1
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨ob, hob, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨os, hos, hout⟩ := Option.bind_eq_some_iff.mp ho
  simp only [reflectOuts] at hout
  obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hout
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
  · rw [hgp] at hu
    subst hu
    rw [hS.unknown.1] at hc
    cases hc
  · rw [hgp] at hn
    subst hn
    obtain ⟨gb, ga, rfl⟩ : ∃ gb ga, gs = [gb, ga] := by
      match gs, hl with
      | [gb, ga], _ => exact ⟨gb, ga, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    have hcov : Expr.reflectCoveredWith q base gb = true ∧ Exprs.reflectCoveredWith q args ga = true := by
      rcases hr' with rfl | rfl <;>
        simpa only [Expr.reflectCoveredWith, Bool.and_eq_true] using hcvr
    have hhs : hh.Support q.formation.atoms := by
      simp only [Check.Guide.Support] at hg
      exact hg.1
    have hgb : gb.Support q.formation.atoms := by
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      exact hg.2.1
    have hga : ga.Support q.formation.atoms := by
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      exact hg.2.2.1
    obtain ⟨cd, hcd, hcb, hty, hmean⟩ : ∃ cd, q.D.cons c = some cd ∧
        K.checkExprAt q rows Δ C Γ Φ R .other (Check.child path' 0) base (Ty.data cd.data us) ε gb = true ∧
        K.checkTypesAt q rows Δ C Γ Φ R (Check.child path' 1) args (hh.tys 0) ε ga = true ∧
        ∀ (fs os : List (Option Observation)) (ι' : SymbolModel) (η' : ObservationEnvModel) (xs : List (Option Term)),
          MathMeaning cons ι ηΓ ((Ty.data cd.data us).subst ts []) (some (.dataValue c fs)) →
          MathMeanings cons ι ηΓ ((hh.tys 0).map (·.subst ts [])) os →
          interpretSlots ι' η' xs = recordUpdateFields n positions os fs →
          MathMeaning cons ι ηΓ (a.subst ts []) ((Term.dataValue c xs).interpret ι' η') := by
      rcases hr' with rfl | rfl
      · exact hU.recordUpdate (p := p) hr hD hcons hsound hctx hhs hus ha hc hη hΦ
      · exact hU.recordUpdateRefined (p := p) hr hD hcons hsound hctx hhs hus ha hc hη hΦ
    have hcd' : cons c = some cd := by rw [hcons]; exact hcd
    have hdts : (Ty.data cd.data us).Support (· ∈ q.formation.atoms) := by
      simp only [Ty.Support]
      exact hus
    simp only [reflectChild, List.getElem?_cons_zero, Option.getD_some, List.getElem?_cons_succ] at hob hos
    have hmb := ihb (Check.child path' 0) gb (Ty.data cd.data us) ε ob hdts hgb hcb hob
      (hObs.of_sub fun _ hm => List.mem_append_left _ hm) hcov.1
    have hall := Exprs.reflectCasesList?_types_mathMeaningK hT hN args ih (Check.child path' 1) (hh.tys 0) ε ga os
      (Ty.SupportList.iff.mp (hhs.tys 0)) hga hty hos
      (fun o' ho' => hObs.of_sub fun _ hm => List.mem_append_right _ (List.mem_flatMap.mpr ⟨o', ho', hm⟩))
      hcov.2
    refine reflectCombine_meaning
      (Ms := MathMeaning cons ι ηΓ ((Ty.data cd.data us).subst ts []) ::
        (hh.tys 0).map fun a => MathMeaning cons ι ηΓ (a.subst ts []))
      (.cons hmb (ListForall₂.casesMeaning_map hall)) ?_ ?_ hcs
    · intro xs w hx hb
      rcases xs with _ | ⟨b, xs⟩
      · cases hb
      · exact ReflectTermEnv.recordUpdate?_callsAll (hx b (by simp)) (fun x hx' => hx x (by simp [hx'])) hb
    · intro xs w hx hb
      rcases xs with _ | ⟨b, xs⟩
      · cases hb
      cases hx with
      | cons hb0 hxs =>
      obtain ⟨hnb, fs, hfs, slots, hw, hsl⟩ := ReflectTermEnv.recordUpdate?_meaning hag hcd' hb (by exact hb0)
      have hms := MathMeanings.of_forall₂ hxs
      rw [hfs] at hb0
      refine ⟨?_, fun hbool => absurd (by simpa using hbool) hnb⟩
      rw [hw, Option.bind_some]
      exact hmean fs _ ι η slots hb0 hms hsl

set_option maxHeartbeats 4000000 in
/-- record の更新の言明（構成子の一意を写しの環境に求めない形）: 元の値の data の型の構成子が一つであることは、検査の網羅の判定
（`hU.recordUpdate_singleCon (p := p)`）から得る。ほかは `Expr.MathMeaningAtIn.recordUpdate` と同じく、元の値と書いた欄の式の言明から、
record の更新の式の言明を得る。写しの値は、書いた位置を書いた欄の値の項に、書かない位置を元の値の欄の読みにした構成子の
値の項であり（`ReflectTermEnv.recordUpdate?_meaning`）、その解釈は検査の型の意味を満たす
（`hU.recordUpdate (p := p)`・`hU.recordUpdateRefined (p := p)`）（検査器の版）。 -/
theorem Expr.MathMeaningAtInK.recordUpdateCon {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    (hT : K.TypesConsSpec) (hN : K.MathConSpec) (hU : K.MathUpdateSpec) {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {c : ConName} {us : List Ty} {n : Nat} {positions : List Nat}
    {base : Expr} {args : Exprs} {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx}
    {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : cons = q.D.core.cons)
    (hsound : CheckFormation.Input.Sound q.formation q.D.core)
    (hag : E.RecordUpdateConAgree cons)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ)
    (hes : Check.ExprSupport q (.recordUpdate c us n positions base args))
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ihb : Expr.MathMeaningAtInK K Obs cons ι ts η Q B base q rows Δ C Γ Φ R .other E path ηΓ)
    (ih : ∀ e ∈ args.reflectList, Expr.MathMeaningAtInK K Obs cons ι ts η Q B e q rows Δ C Γ Φ R .other E path ηΓ) :
    Expr.MathMeaningAtInK K Obs cons ι ts η Q B (.recordUpdate c us n positions base args) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeledK hK hS hr hD hη hΦ (Expr.reflectReadsPeeled_recordUpdate B _ _ _ _ _ _)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  have hus : Ty.SupportList (· ∈ q.formation.atoms) us := hes.1
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨ob, hob, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨os, hos, hout⟩ := Option.bind_eq_some_iff.mp ho
  simp only [reflectOuts] at hout
  obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hout
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
  · rw [hgp] at hu
    subst hu
    rw [hS.unknown.1] at hc
    cases hc
  · rw [hgp] at hn
    subst hn
    obtain ⟨gb, ga, rfl⟩ : ∃ gb ga, gs = [gb, ga] := by
      match gs, hl with
      | [gb, ga], _ => exact ⟨gb, ga, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    have hcov : Expr.reflectCoveredWith q base gb = true ∧ Exprs.reflectCoveredWith q args ga = true := by
      rcases hr' with rfl | rfl <;>
        simpa only [Expr.reflectCoveredWith, Bool.and_eq_true] using hcvr
    have hhs : hh.Support q.formation.atoms := by
      simp only [Check.Guide.Support] at hg
      exact hg.1
    have hgb : gb.Support q.formation.atoms := by
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      exact hg.2.1
    have hga : ga.Support q.formation.atoms := by
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      exact hg.2.2.1
    obtain ⟨cd, hcd, hcb, hty, hmean, huniq⟩ : ∃ cd, q.D.cons c = some cd ∧
        K.checkExprAt q rows Δ C Γ Φ R .other (Check.child path' 0) base (Ty.data cd.data us) ε gb = true ∧
        K.checkTypesAt q rows Δ C Γ Φ R (Check.child path' 1) args (hh.tys 0) ε ga = true ∧
        (∀ (fs os : List (Option Observation)) (ι' : SymbolModel) (η' : ObservationEnvModel) (xs : List (Option Term)),
          MathMeaning cons ι ηΓ ((Ty.data cd.data us).subst ts []) (some (.dataValue c fs)) →
          MathMeanings cons ι ηΓ ((hh.tys 0).map (·.subst ts [])) os →
          interpretSlots ι' η' xs = recordUpdateFields n positions os fs →
          MathMeaning cons ι ηΓ (a.subst ts []) ((Term.dataValue c xs).interpret ι' η')) ∧
        ∀ c' cd', q.D.cons c' = some cd' → cd'.data = cd.data → c' = c := by
      rcases hr' with rfl | rfl
      · obtain ⟨cd, h1, h2, h3, h4⟩ := hU.recordUpdate (p := p) hr hD hcons hsound hctx hhs hus ha hc hη hΦ
        exact ⟨cd, h1, h2, h3, h4, hU.recordUpdate_singleCon (p := p) hsound hc h1⟩
      · obtain ⟨cd, h1, h2, h3, h4⟩ := hU.recordUpdateRefined (p := p) hr hD hcons hsound hctx hhs hus ha hc
          hη hΦ
        exact ⟨cd, h1, h2, h3, h4, hU.recordUpdateRefined_singleCon (p := p) hsound hc h1⟩
    have hcd' : cons c = some cd := by rw [hcons]; exact hcd
    have hdts : (Ty.data cd.data us).Support (· ∈ q.formation.atoms) := by
      simp only [Ty.Support]
      exact hus
    simp only [reflectChild, List.getElem?_cons_zero, Option.getD_some, List.getElem?_cons_succ] at hob hos
    have hmb := ihb (Check.child path' 0) gb (Ty.data cd.data us) ε ob hdts hgb hcb hob
      (hObs.of_sub fun _ hm => List.mem_append_left _ hm) hcov.1
    have hall := Exprs.reflectCasesList?_types_mathMeaningK hT hN args ih (Check.child path' 1) (hh.tys 0) ε ga os
      (Ty.SupportList.iff.mp (hhs.tys 0)) hga hty hos
      (fun o' ho' => hObs.of_sub fun _ hm => List.mem_append_right _ (List.mem_flatMap.mpr ⟨o', ho', hm⟩))
      hcov.2
    refine reflectCombine_meaning
      (Ms := MathMeaning cons ι ηΓ ((Ty.data cd.data us).subst ts []) ::
        (hh.tys 0).map fun a => MathMeaning cons ι ηΓ (a.subst ts []))
      (.cons hmb (ListForall₂.casesMeaning_map hall)) ?_ ?_ hcs
    · intro xs w hx hb
      rcases xs with _ | ⟨b, xs⟩
      · cases hb
      · exact ReflectTermEnv.recordUpdate?_callsAll (hx b (by simp)) (fun x hx' => hx x (by simp [hx'])) hb
    · intro xs w hx hb
      rcases xs with _ | ⟨b, xs⟩
      · cases hb
      cases hx with
      | cons hb0 hxs =>
      obtain ⟨hnb, fs, hfs, slots, hw, hsl⟩ := ReflectTermEnv.recordUpdate?_meaning_at (ReflectTermEnv.RecordUpdateConAgree.at hag hcons huniq hcd') hcd' hb
        (by exact hb0)
      have hms := MathMeanings.of_forall₂ hxs
      rw [hfs] at hb0
      refine ⟨?_, fun hbool => absurd (by simpa using hbool) hnb⟩
      rw [hw, Option.bind_some]
      exact hmean fs _ ι η slots hb0 hms hsl

end

/-- 空の腕の列: 写しの場合の列は空で、網羅の証拠の選択肢も無い（検査器の版）。 -/
theorem Arms.MathMeaningAtInK.nil {K : ReflectChecker} {Obs : MetricObligation → Prop} {cons : ConName → Option ConDecl} {ι : SymbolModel}
    {ts : List Ty} {η : ObservationEnvModel} {Q : CallCond} {B : ReflectBodyEnv} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    {E : ReflectTermEnv} {path : List Pred} {s : Option Term} {ηΓ : ObservationEnvModel} :
    Arms.MathMeaningAtInK K Obs cons ι ts η Q B .nil q rows Δ C Γ Φ R p E path s ηΓ := by
  intro path' g sr b ε excl o _ _ _ _ ho _ _ _ _ _
  simp only [Arms.reflectCases?] at ho
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp ho
  refine ⟨fun c hc => by simp at hc, fun _ ⟨pat, hp, _⟩ => ?_, fun c hc => by simp at hc⟩
  simp [Arms.reflectPlainPatterns] at hp

end Benitoite.Release.Refinement.Surface
