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

end
end Benitoite.Release.Refinement.Surface
