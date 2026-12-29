import Benitoite.Release.Refinement.MathReadingCallArmPremises

/-! # 本体の帰納法の段

本体のブロックの言明（`Block.MathMeaningAtIn`）を本体の構文の帰納法で示すための、帰納法の不変条件と、構文の各形の段を置く。

不変条件（`Expr.MathInv`・`Block.MathInv`）は、式（ブロック）の有限支持（`Check.ExprSupport`・`Check.BlockSupport`）と文脈の
前提（`MathBodyCtx`）の下で、全ての入力・文脈・事実の列・結果の型・位置・写しの環境・経路・文脈の環境について、式（ブロック）の
言明が成り立つことである。文脈の前提は、数学の読み、データの移し、文脈と結果の型の有限支持、文脈の環境の読み、事実が真で
あること、局所の列の対応、局所の項の呼出しの条件、経路の条件が真であることと、入力と写しの環境についての条件 `Ok` である。
`Ok` は呼出しの腕が要る入力と写しの環境の条件（宣言の一致など）を入れる所で、ここの段は、局所を積んでも `Ok` が保たれる
こと（`hpush`）だけを使う。

各段は、子の不変条件から親の不変条件を得る。子の文脈の前提は、親の文脈の前提と、腕が子の言明を求める文脈で与える条件から
組む。 -/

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

/-- 定数の式。 -/
theorem Expr.MathInv.constE (hconst : ∀ q E path₀, Ok q E → Ok (q.forConstant path₀) E) {t : Ty} {body : Expr}
    (ih : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok body) : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.constE t body) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  simp only [Expr.reflectOk] at ho
  exact Expr.MathMeaningAtIn.constE k.reading k.transport k.subst k.facts hs.1
    (fun path₀ => ih (q.forConstant path₀) [] _ [] R .other E path ηΓ hs.2 ho (k.forConstant hconst path₀))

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

end

end Benitoite.Release.Refinement.Surface
