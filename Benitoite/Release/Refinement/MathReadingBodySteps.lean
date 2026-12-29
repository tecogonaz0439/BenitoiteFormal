import Benitoite.Release.Refinement.MathReadingCallArmPremises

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

end Benitoite.Release.Refinement.Surface
