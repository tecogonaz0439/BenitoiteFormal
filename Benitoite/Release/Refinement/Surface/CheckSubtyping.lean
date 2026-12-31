import Benitoite.Release.Refinement.Surface.CheckCompare
import Benitoite.Release.Refinement.Surface.CheckFormation
import Benitoite.Release.Refinement.ProofContract
import Benitoite.Release.Refinement.Patterns
import Benitoite.Release.Refinement.ReadingFacts

/-! 部分型の有限な証明書を、構文の部分型判断へ接続する（設計書 01-12「Finite guides and independent checking」）。 -/
namespace Benitoite.Release.Refinement.Surface.CheckSubtyping
open CheckCompare

/-- 交換の入力が持つ論理の証明書と基本操作の列。推論の問い合わせは含めない。 -/
structure ExchangeCertificate where
  certificate : Certificate
  actions : List StepAccounting.Action

/-- 推論がソースから決めた診断用の問い合わせ。証明の検査の前提としては使わない。 -/
structure LogicQuery where
  path : List Nat
  premises : List Pred
  goal : Pred

/-- 内部の再検査が読む証明書と操作列。交換の入力は ExchangeCertificate を使う。 -/
structure LogicCertificate where
  certificate : Certificate
  actions : List StepAccounting.Action
  /-- 推論が必ず上書きする診断用の記録。交換の証明書の欄には含めない。 -/
  query : Option LogicQuery := none
  /-- 宣言表は検査器が準備する。交換の証明書 `ExchangeCertificate` にこの欄はない。 -/
  formation : Option (CheckFormation.Input × Refinement.Program) := none
  /-- 診断・照会用の製品と検査の上限。受理の検査はこの記録を読まない。 -/
  constantLimits : Option (Nat × Nat) := none
  /-- 推論が組み、組む時に核で検査した構造的な証明書（`CheckStructural.structural`）の印。
  診断の分類（`CheckDiagnostics.certificateDecision`）だけが読み、受理の検査は読まない。 -/
  structural : Bool := false

def LogicCertificate.diagnosticLimit (c : LogicCertificate) (limit : Nat) : Nat :=
  (c.constantLimits.map Prod.snd).getD limit

def LogicCertificate.projection (c : LogicCertificate) (Γ : Ctx) : Term → Bool :=
  match c.formation with
  | some (input, program) => CheckFormation.certificateProjectionCheck input program Γ
  | none => fun _ => false

private def unprepare : Certificate → Certificate
  | .withProjection _ _ _ proof => unprepare proof
  | proof => proof

/-- 証明書の再生に実際の文脈で照合した簡約を用意する。 -/
def LogicCertificate.inContext (Γ : Ctx) (Φ : List Pred) (goal : Pred)
    (c : LogicCertificate) : LogicCertificate :=
  { c with certificate := (unprepare c.certificate).prepareProjection (c.projection Γ) Φ goal }

/-- 不正な証明書の拒否と、予算又は係数の表現による打ち切りを区別する。 -/
inductive Decision where
  | proved
  | unknown (reason : Option ProofStop)
  | rejected
  deriving DecidableEq, Repr

def Decision.isProved : Decision → Bool
  | .proved => true
  | .unknown _ | .rejected => false

private def classify : ProofResult → Decision
  | .proved _ => .proved
  | .unproved => .rejected
  | .stopped .malformed => .rejected
  | .stopped reason => .unknown (some reason)

private theorem classify_proved (r : ProofResult) : (classify r).isProved = r.isProved := by
  cases r with
  | proved _ | unproved => rfl
  | stopped reason => cases reason <;> rfl

def LogicCertificate.result (limit : Nat) (Φ : List Pred) (goal : Pred) (c : LogicCertificate) : Decision :=
  classify (checkAccounted limit c.actions (Pred.ofConjuncts Φ) goal c.certificate)

/-- unknown は、同じ操作列の steps 又は係数の表現による会計の打ち切りに対応する。 -/
theorem LogicCertificate.unknown_accounting {limit : Nat} {Φ : List Pred} {goal : Pred}
    {c : LogicCertificate} {reason : Option ProofStop}
    (h : c.result limit Φ goal = .unknown reason) :
    ∃ stop, reason = some stop ∧
      (stop = .stepsExhausted ∨ stop = .coefficientRepresentation) ∧
      StepAccounting.runActions (StepAccounting.initial limit) c.actions = .error stop := by
  cases ha : StepAccounting.runActions (StepAccounting.initial limit) c.actions with
  | error stop =>
    cases stop with
    | malformed => simp only [result, checkAccounted, ha, classify] at h; cases h
    | coefficientRepresentation =>
      have hr : reason = some .coefficientRepresentation := by
        simpa only [result, checkAccounted, ha, classify, Decision.unknown.injEq] using h.symm
      exact ⟨.coefficientRepresentation, hr, Or.inr rfl, rfl⟩
    | stepsExhausted =>
      have hr : reason = some .stepsExhausted := by
        simpa only [result, checkAccounted, ha, classify, Decision.unknown.injEq] using h.symm
      exact ⟨.stepsExhausted, hr, Or.inl rfl, rfl⟩
  | ok final =>
    simp only [result, checkAccounted, ha, replayProof] at h
    split at h <;> cases h

/-- 実際に malformed と判定した証明書を、不明の結果に変えない。 -/
theorem LogicCertificate.malformed_rejected {limit : Nat} {Φ : List Pred} {goal : Pred}
    {c : LogicCertificate}
    (h : checkAccounted limit c.actions (Pred.ofConjuncts Φ) goal c.certificate = .stopped .malformed) :
    c.result limit Φ goal = .rejected := by
  simp only [result, h, classify]

/-- unknown は成功の証拠に変えない。 -/
def LogicCertificate.check (limit : Nat) (Φ : List Pred) (goal : Pred) (c : LogicCertificate) : Bool :=
  (c.result limit Φ goal).isProved

def LogicCertificate.checkAt (Γ : Ctx) (limit : Nat) (Φ : List Pred) (goal : Pred)
    (c : LogicCertificate) : Bool :=
  (c.inContext Γ Φ goal).check limit Φ goal

theorem LogicCertificate.sound {limit : Nat} {Φ : List Pred} {goal : Pred} {c : LogicCertificate} (h : c.check limit Φ goal = true) : Entails [] .empty S Φ goal := by
  simp only [check, result, classify_proved] at h
  obtain ⟨final, hf⟩ := checkAccounted_proved h
  exact (Certificate.refutation_entails (S := []) hf.checked).ofNil

theorem LogicCertificate.soundAt {Γ : Ctx} {limit : Nat} {Φ : List Pred} {goal : Pred}
    {c : LogicCertificate} (h : c.checkAt Γ limit Φ goal = true) : Entails [] .empty S Φ goal :=
  (c.inContext Γ Φ goal).sound h

/-- 読みで作った前提の検査から、実行時の読みの前提の導出を得る。 -/
theorem LogicCertificate.soundR {Γ' : Ctx} {r : Reading} {limit : Nat} {X : List Pred} {goal : Pred}
    {c : LogicCertificate} (h : c.check limit (Γ'.factsWith r ++ X) goal = true) :
    Entails [] .empty S (Γ'.facts ++ X) goal :=
  (c.sound h).weaken (Ctx.factsWith_append_subset r Γ' X)

theorem LogicCertificate.soundAtR {Γ Γ' : Ctx} {r : Reading} {limit : Nat} {X : List Pred} {goal : Pred}
    {c : LogicCertificate} (h : c.checkAt Γ limit (Γ'.factsWith r ++ X) goal = true) :
    Entails [] .empty S (Γ'.facts ++ X) goal :=
  (c.soundAt h).weaken (Ctx.factsWith_append_subset r Γ' X)

mutual
  /-- 部分型の導出の有限な案。型・論理の証明そのものは格納しない。 -/
  inductive LeCertificate where
    | refl (a : Ty)
    | convert (a b : Ty)
    | trans (first second : LeCertificate)
    | fnEffect (names : List String) (params : List Ty) (result : Ty) (inner outer : Eff)
    | list (element : LeCertificate)
    | lazy (element : LeCertificate)
    | mapValue (key : Ty) (value : LeCertificate)
    | forget (a : Ty) (predicate : Pred)
    | introduce (a : Ty) (predicate : Pred) (proof : LogicCertificate)
    | refine (base : LeCertificate) (premise goal : Pred) (proof : LogicCertificate)
    | dependentFn (signature : TelClosureCertificate)
    | scoped (name : OpaqueName) (kind : Scope.Domain.Kind) (inner outer : RangeIx)
    | scopedForget (name : OpaqueName) (kind : Scope.Domain.Kind) (index : RangeIx)
    | data (name : DataName) (args : TypeArgsCertificate)
  inductive TelCertificate where
    | done (result : LeCertificate) (inner outer : Eff)
    | param (name : String) (argument : LeCertificate) (rest : TelCertificate)
  inductive TelClosureCertificate where
    | refl (t : Tel)
    | tail (first : TelClosureCertificate) (last : TelCertificate)
  inductive TypeArgsCertificate where
    | nil
    | covariant (head : LeCertificate) (tail : TypeArgsCertificate)
    | contravariant (head : LeCertificate) (tail : TypeArgsCertificate)
    | invariant (left right : Ty) (tail : TypeArgsCertificate)
end

mutual
  def LeCertificate.source : LeCertificate → Ty
    | .refl a | .convert a _ | .introduce a _ _ => a
    | .forget a p => .refined a p
    | .trans c _ => c.source
    | .fnEffect ns ps r e _ => .fn ns ps r e
    | .list c => .list c.source
    | .lazy c => .lazy c.source
    | .mapValue k c => .map k c.source
    | .refine c p _ _ => .refined c.source p
    | .dependentFn c => .dependentFn c.source
    | .scoped o k i _ => .scoped o k i
    | .scopedForget o k i => .scoped o k i
    | .data d c => .data d c.source
  def LeCertificate.target : LeCertificate → Ty
    | .refl a => a
    | .convert _ b => b
    | .trans _ c => c.target
    | .fnEffect ns ps r _ e => .fn ns ps r e
    | .list c => .list c.target
    | .lazy c => .lazy c.target
    | .mapValue k c => .map k c.target
    | .forget a _ => a
    | .introduce a p _ => .refined a p
    | .refine c _ q _ => .refined c.target q
    | .dependentFn c => .dependentFn c.target
    | .scoped o k _ i => .scoped o k i
    | .scopedForget o _ i => .opaque o i
    | .data d c => .data d c.target
  def TelCertificate.source : TelCertificate → Tel
    | .done c e _ => .done c.source e
    | .param n c t => .param n c.target t.source
  def TelCertificate.target : TelCertificate → Tel
    | .done c _ e => .done c.target e
    | .param n c t => .param n c.source t.target
  def TelClosureCertificate.source : TelClosureCertificate → Tel
    | .refl t => t
    | .tail c _ => c.source
  def TelClosureCertificate.target : TelClosureCertificate → Tel
    | .refl t => t
    | .tail _ c => c.target
  def TypeArgsCertificate.source : TypeArgsCertificate → List Ty
    | .nil => []
    | .covariant c cs => c.source :: cs.source
    | .contravariant c cs => c.target :: cs.source
    | .invariant a _ cs => a :: cs.source
  def TypeArgsCertificate.target : TypeArgsCertificate → List Ty
    | .nil => []
    | .covariant c cs => c.target :: cs.target
    | .contravariant c cs => c.source :: cs.target
    | .invariant _ b cs => b :: cs.target
end


def TypeArgsCertificate.variances : TypeArgsCertificate → List Variance
  | .nil => []
  | .covariant _ cs => .covariant :: cs.variances
  | .contravariant _ cs => .contravariant :: cs.variances
  | .invariant _ _ cs => .invariant :: cs.variances

mutual
  /-- 比較で読む全ての注釈の有限支持。論理の証明の健全性は含まない。 -/
  def LeCertificate.Supported (s : List Atom) (c : LeCertificate) : Prop :=
    c.source.Support (· ∈ s) ∧ c.target.Support (· ∈ s) ∧ match c with
    | .trans a b => a.Supported s ∧ b.Supported s
    | .list a | .lazy a | .mapValue _ a | .refine a _ _ _ => a.Supported s
    | .dependentFn a => a.Supported s
    | .data _ a => a.Supported s
    | _ => True
  def TelCertificate.Supported (s : List Atom) (c : TelCertificate) : Prop :=
    c.source.Support (· ∈ s) ∧ c.target.Support (· ∈ s) ∧ match c with
    | .done c _ _ => c.Supported s
    | .param _ c t => c.Supported s ∧ t.Supported s
  def TelClosureCertificate.Supported (s : List Atom) (c : TelClosureCertificate) : Prop :=
    c.source.Support (· ∈ s) ∧ c.target.Support (· ∈ s) ∧ match c with
    | .refl _ => True
    | .tail c t => c.Supported s ∧ t.Supported s
  def TypeArgsCertificate.Supported (s : List Atom) (c : TypeArgsCertificate) : Prop :=
    Ty.SupportList (· ∈ s) c.source ∧ Ty.SupportList (· ∈ s) c.target ∧ match c with
    | .nil => True
    | .covariant c cs | .contravariant c cs => c.Supported s ∧ cs.Supported s
    | .invariant _ _ cs => cs.Supported s
end

mutual
  def LeCertificate.check (s : List Atom) (P : Refinement.Program) (Γ : Ctx) (Φ : List Pred)
      (limit : Nat) (r : Reading := .runtime) : LeCertificate → Bool
    | .refl _ | .forget _ _ | .scopedForget _ _ _ => true
    | .convert a b => normTyEq s a b
    | .trans c d => rawTyEq s c.target d.source && c.check s P Γ Φ limit r && d.check s P Γ Φ limit r
    | .fnEffect _ _ _ e f => effCovers s f e
    | .list c | .lazy c | .mapValue _ c => c.check s P Γ Φ limit r
    | .introduce a p proof =>
        decide (p.Sorted Γ (some a)) && CheckFormation.predAppsFormed? Γ (some a) p &&
          proof.checkAt (Γ.extend a) limit (assumptionsWith r Γ Φ a) p
    | .refine c p q proof => c.check s P Γ Φ limit r &&
        (decide (p.Sorted Γ (some c.source)) && CheckFormation.predAppsFormed? Γ (some c.source) p) &&
        (decide (q.Sorted Γ (some c.target)) && CheckFormation.predAppsFormed? Γ (some c.target) q) &&
        proof.checkAt (Γ.extend c.source) limit (p :: assumptionsWith r Γ Φ c.source) q
    | .dependentFn c => c.check s P Γ Φ limit r
    | .scoped _ _ i j => decide (j.Covers i)
    | .data d cs => decide (cs.variances = P.varianceFor d cs.source.length) && cs.check s P Γ Φ limit r
  def TelCertificate.check (s : List Atom) (P : Refinement.Program) (Γ : Ctx) (Φ : List Pred)
      (limit : Nat) (r : Reading := .runtime) : TelCertificate → Bool
    | .done c e f => c.check s P Γ Φ limit r && effCovers s f e
    | .param _ c t => c.check s P Γ Φ limit r && t.check s P (Γ.extend c.source) (Φ.map Pred.lift) limit r
  def TelClosureCertificate.check (s : List Atom) (P : Refinement.Program) (Γ : Ctx) (Φ : List Pred)
      (limit : Nat) (r : Reading := .runtime) : TelClosureCertificate → Bool
    | .refl _ => true
    | .tail c t => rawTelEq s c.target t.source && c.check s P Γ Φ limit r && t.check s P Γ Φ limit r
  def TypeArgsCertificate.check (s : List Atom) (P : Refinement.Program) (Γ : Ctx) (Φ : List Pred)
      (limit : Nat) (r : Reading := .runtime) : TypeArgsCertificate → Bool
    | .nil => true
    | .covariant c cs | .contravariant c cs => c.check s P Γ Φ limit r && cs.check s P Γ Φ limit r
    | .invariant a b cs => normTyEq s a b && cs.check s P Γ Φ limit r
end

theorem LeCertificate.source_supported {s : List Atom} {c : LeCertificate} (h : c.Supported s) :
    (c.source).Support (· ∈ s) := by
  cases c <;> exact h.1

theorem LeCertificate.target_supported {s : List Atom} {c : LeCertificate} (h : c.Supported s) :
    (c.target).Support (· ∈ s) := by
  cases c <;> exact h.2.1

theorem TelCertificate.source_supported {s : List Atom} {c : TelCertificate} (h : c.Supported s) :
    (c.source).Support (· ∈ s) := by
  cases c <;> exact h.1



theorem TelClosureCertificate.target_supported {s : List Atom} {c : TelClosureCertificate} (h : c.Supported s) :
    (c.target).Support (· ∈ s) := by
  cases c <;> exact h.2.1




mutual
  theorem LeCertificate.sound {s : List Atom} {P : Refinement.Program} {Γ : Ctx} {Φ : List Pred} {limit : Nat} {r : Reading} {c : LeCertificate} (hs : c.Supported s)
      (h : c.check s P Γ Φ limit r = true) : Ty.LeQ P L A Γ Φ c.source c.target := by
    cases c with
    | refl a => exact .refl
    | convert a b => exact .convert ((normTyEq_spec hs.1 hs.2.1).mp h)
    | trans c d =>
      simp only [LeCertificate.check, Bool.and_eq_true] at h
      have eq := (rawTyEq_spec (LeCertificate.target_supported hs.2.2.1) (LeCertificate.source_supported hs.2.2.2)).mp h.1.1
      have hd := LeCertificate.sound (L := L) (A := A) hs.2.2.2 h.2
      rw [← eq] at hd
      exact .trans (LeCertificate.sound (c := c) hs.2.2.1 h.1.2) hd
    | fnEffect ns ps r e f => exact .fn_effect (effCovers_sound hs.1.2.2 ((Eff.support_iff _).mp hs.2.1.2.2).2 h)
    | list c => exact .list (LeCertificate.sound hs.2.2 h)
    | lazy c => exact .lazy (LeCertificate.sound hs.2.2 h)
    | mapValue k c => exact .map_value rfl (LeCertificate.sound hs.2.2 h)
    | forget a p => exact .forget
    | introduce a p proof =>
      simp only [LeCertificate.check, Bool.and_eq_true, decide_eq_true_eq] at h
      exact .introduce₀ h.1.1 ((LogicCertificate.sound h.2).weaken (assumptionsWith_subset r Γ Φ a))
    | refine c p q proof =>
      simp only [LeCertificate.check, Bool.and_eq_true, decide_eq_true_eq] at h
      exact .refine₀ (LeCertificate.sound hs.2.2 h.1.1.1) h.1.1.2.1 h.1.2.1 ((LogicCertificate.sound h.2).weaken (assumptionsWith_cons_subset r Γ Φ c.source p))
    | dependentFn c => exact .dependentFn (TelClosureCertificate.sound hs.2.2 h)
    | «scoped» o k i j => exact .scoped (of_decide_eq_true h)
    | scopedForget o k i => exact .scoped_forget
    | data d cs =>
      simp only [LeCertificate.check, Bool.and_eq_true, decide_eq_true_eq] at h
      have hc := TypeArgsCertificate.sound (L := L) (A := A) hs.2.2 h.2
      rw [h.1] at hc
      exact .data hc
  theorem TelCertificate.sound {s : List Atom} {P : Refinement.Program} {Γ : Ctx} {Φ : List Pred} {limit : Nat} {r : Reading} {c : TelCertificate} (hs : c.Supported s)
      (h : c.check s P Γ Φ limit r = true) : TelLe P L A Γ Φ c.source c.target := by
    cases c with
    | done c e f =>
      simp only [TelCertificate.check, Bool.and_eq_true] at h
      exact .done (LeCertificate.sound hs.2.2 h.1) (effCovers_sound hs.1.2 ((Eff.support_iff _).mp hs.2.1.2).2 h.2)
    | param n c t =>
      simp only [TelCertificate.check, Bool.and_eq_true] at h
      exact .param₀ (LeCertificate.sound hs.2.2.1 h.1) (TelCertificate.sound hs.2.2.2 h.2)
  theorem TelClosureCertificate.sound {s : List Atom} {P : Refinement.Program} {Γ : Ctx} {Φ : List Pred} {limit : Nat} {r : Reading} {c : TelClosureCertificate} (hs : c.Supported s)
      (h : c.check s P Γ Φ limit r = true) : TelClosure P L A Γ Φ c.source c.target := by
    cases c with
    | refl t => exact .refl
    | tail c t =>
      simp only [TelClosureCertificate.check, Bool.and_eq_true] at h
      have eq := (rawTelEq_spec (TelClosureCertificate.target_supported hs.2.2.1) (TelCertificate.source_supported hs.2.2.2)).mp h.1.1
      have ht := TelCertificate.sound (L := L) (A := A) hs.2.2.2 h.2
      rw [← eq] at ht
      exact .tail (TelClosureCertificate.sound (c := c) hs.2.2.1 h.1.2) ht
  theorem TypeArgsCertificate.sound {s : List Atom} {P : Refinement.Program} {Γ : Ctx} {Φ : List Pred} {limit : Nat} {r : Reading} {c : TypeArgsCertificate} (hs : c.Supported s)
      (h : c.check s P Γ Φ limit r = true) : TypeArgsLe P L A Γ Φ c.variances c.source c.target := by
    cases c with
    | nil => exact .nil
    | covariant c cs =>
      simp only [TypeArgsCertificate.check, Bool.and_eq_true] at h
      exact .covariant_cons (LeCertificate.sound hs.2.2.1 h.1) (TypeArgsCertificate.sound hs.2.2.2 h.2)
    | contravariant c cs =>
      simp only [TypeArgsCertificate.check, Bool.and_eq_true] at h
      exact .contravariant_cons (LeCertificate.sound hs.2.2.1 h.1) (TypeArgsCertificate.sound hs.2.2.2 h.2)
    | invariant a b cs =>
      simp only [TypeArgsCertificate.check, Bool.and_eq_true] at h
      exact .invariant_cons ((normTyEq_spec hs.1.1 hs.2.1.1).mp h.1)
        (TypeArgsCertificate.sound hs.2.2 h.2)
end

/-- 型の両端を照合し、別の型に対する証明書を流用しない。 -/
def LeCertificate.checkAs (s : List Atom) (P : Refinement.Program) (Γ : Ctx) (Φ : List Pred)
    (limit : Nat) (a b : Ty) (c : LeCertificate) (r : Reading := .runtime) : Bool :=
  rawTyEq s a c.source && rawTyEq s b c.target && c.check s P Γ Φ limit r

theorem LeCertificate.checkAs_sound {s : List Atom} {P : Refinement.Program} {Γ : Ctx} {Φ : List Pred}
    {limit : Nat} {a b : Ty} {c : LeCertificate} {r : Reading}
    (ha : a.Support (· ∈ s)) (hb : b.Support (· ∈ s)) (hs : c.Supported s)
    (h : c.checkAs s P Γ Φ limit a b r = true) : Ty.LeQ P L A Γ Φ a b := by
  simp only [checkAs, Bool.and_eq_true] at h
  have hca := (rawTyEq_spec ha (LeCertificate.source_supported hs)).mp h.1.1
  have hcb := (rawTyEq_spec hb (LeCertificate.target_supported hs)).mp h.1.2
  rw [hca, hcb]
  exact LeCertificate.sound hs h.2

namespace Examples

private def singletonPredicate : Pred := .eq (.var 0) (.integer 1)
private def hypothesisCertificate : LogicCertificate :=
  { certificate := .use 0, actions := [.work .checkCertificate .node] }

example : hypothesisCertificate.result 1 [singletonPredicate] singletonPredicate = .proved ∧
    hypothesisCertificate.result 0 [singletonPredicate] singletonPredicate = .unknown (some .stepsExhausted) ∧
    hypothesisCertificate.result 1 [singletonPredicate] .falsity = .rejected := by
  exact ⟨rfl, rfl, rfl⟩
private def identityCertificate : LeCertificate :=
  .refine (.refl (.base .integer)) singletonPredicate singletonPredicate
    { certificate := .use 0, actions := [.work .checkCertificate .node] }

/-- 同じ含意の証明書でも、関数で選んだ上限を使い切れば成功しない。 -/
example (P : Refinement.Program) :
    identityCertificate.check [] P [] [] 1 = true ∧
      identityCertificate.check [] P [] [] 0 = false := by
  constructor <;> rfl

example (P : Refinement.Program) :
    Ty.LeQ P [] .empty [] [] (.refined (.base .integer) singletonPredicate)
      (.refined (.base .integer) singletonPredicate) :=
  identityCertificate.sound (s := []) (limit := 1) (r := .runtime) (by exact ⟨trivial, trivial, ⟨trivial, trivial, trivial⟩⟩) (by rfl)

/-- 正常な整数 1 は、証明書の始域の篩を満たす。 -/
example (P : Refinement.Program) :
    Inhabits P (.refined (.base .integer) singletonPredicate) (.const (.integer ⟨1, by decide⟩)) := by
  refine Inhabits.refined (Inhabits.const (c := .integer ⟨1, by decide⟩)) ?_
  intro h
  simp [singletonPredicate, Pred.evalWith, Pred.atomReady, Pred.atomValue,
    termReady, integerAs, observeAs, selfModel, selfObservation, Val.toTerm?, Term.observe,
    Term.interpret, Observation.sort, Integer64Value.toInt] at h

end Examples

end Benitoite.Release.Refinement.Surface.CheckSubtyping
