import Benitoite.Release.Refinement.MathReadingFuel

/-!
# 呼出しの燃料から項・述語・節の燃料を作る（試行）

燃料の表の増える列 `G`（例: `LogicDefs.evalFuel`）と、どの燃料の表とも一致する記号の意味 `ι`（例: 標準のモデルに
型引数の割当を置いたもの）を置く。項・原子の述語・述語・節の列について、読む利用者の関数の適用（引数は `ι` で読む）が
それぞれある燃料で値を持つこと（`Term.CallsOk`・`Pred.CallsOk`・`LogicDefs.ClausesCallsOk`）から、それらの燃料の最大
より大きい全ての燃料で、燃料つきの値が `ι` で読む値になること（`Term.observeWith_exists_of_calls` ほか）を示す。

述語の連言と選言は、燃料つきの評価器と同じく左から短絡して読むので、右の述語の呼出しは、左の述語の `ι` での値が
短絡しない値のときだけ求める。節の列も、guard が `ι` で真になる最初の節の結果だけを読む。

最後に、定義の表の一つの関数について、評価の guard と節の列の呼出しが燃料を持ち、評価の guard が真なら、ある燃料で
評価器が値を返し、その値は標準のモデルで読む節の値であること（`LogicDefs.evalFuel_exists_of_calls`）を置く。どれも型付けの規則・論理の導出・主な定理には
つないでいない。
-/
namespace Benitoite.Release.Refinement

/-! ## 呼出しの燃料の条件 -/

mutual
  /-- 項の中の利用者の関数の適用（引数は `ι` で読む）が、それぞれ表の列 `G` のある燃料で値を持つ。 -/
  def Term.CallsOk (G : Nat → FuelTable) (ι : SymbolModel) (η : ObservationEnvModel) : Term → Prop
    | .listValue xs => Term.SlotsCallsOk G ι η xs
    | .setValue xs => Term.SlotsCallsOk G ι η xs
    | .dataValue _ xs => Term.SlotsCallsOk G ι η xs
    | .mapValue ks vs => Term.SlotsCallsOk G ι η ks ∧ Term.SlotsCallsOk G ι η vs
    | .field _ t => t.CallsOk G ι η
    | .measure _ t => t.CallsOk G ι η
    | .neg t => t.CallsOk G ι η
    | .scale _ t => t.CallsOk G ι η
    | .add a b => a.CallsOk G ι η ∧ b.CallsOk G ι η
    | .app f sig args => Term.SlotsCallsOk G ι η args ∧
        (match f with
         | .defined n => ∃ N, (G N n (sig.resolvedTypeArgs ι) (symArgs ι η sig.arguments args)).isSome = true
         | _ => True)
    | _ => True
  def Term.SlotsCallsOk (G : Nat → FuelTable) (ι : SymbolModel) (η : ObservationEnvModel) :
      List (Option Term) → Prop
    | [] => True
    | none :: xs => Term.SlotsCallsOk G ι η xs
    | some t :: xs => t.CallsOk G ι η ∧ Term.SlotsCallsOk G ι η xs
end

/-- 原子の述語の項の呼出しが燃料を持つ。 -/
def Pred.atomCallsOk (G : Nat → FuelTable) (ι : SymbolModel) (η : ObservationEnvModel) : Pred → Prop
  | .eq a b | .le a b | .lt a b | .compare _ _ a b | .obsEq _ a b => a.CallsOk G ι η ∧ b.CallsOk G ι η
  | .floatClass _ _ a | .decimalRepresented a | .charactersIn a _ _ | .member _ a _ | .constructorIs a _ =>
      a.CallsOk G ι η
  | _ => True

/-- 述語の呼出しが燃料を持つ。連言の右は左が `ι` で真のときだけ、選言の右は左が偽のときだけ求める（短絡の読み）。 -/
def Pred.CallsOk (G : Nat → FuelTable) (ι : SymbolModel) (η : ObservationEnvModel) : Pred → Prop
  | .and p q => p.CallsOk G ι η ∧ (p.interpret ι η = true → q.CallsOk G ι η)
  | .or p q => p.CallsOk G ι η ∧ (p.interpret ι η = false → q.CallsOk G ι η)
  | .not p => p.CallsOk G ι η
  | p => p.atomCallsOk G ι η

/-- 節の列の呼出しが燃料を持つ。guard が `ι` で真の最初の節の結果までを読む。 -/
def LogicDefs.ClausesCallsOk (G : Nat → FuelTable) (ι : SymbolModel) (η : ObservationEnvModel) :
    List LogicClause → Prop
  | [] => True
  | cl :: cls => cl.guard.CallsOk G ι η ∧
      (if cl.guard.interpret ι η = true then cl.result.CallsOk G ι η else LogicDefs.ClausesCallsOk G ι η cls)

/-! ## 燃料の最大で値が出る -/

section CallsFuel

variable {G : Nat → FuelTable} {ι : SymbolModel} {τs : List (Option «Sort»)}

mutual
  /-- 項の呼出しが燃料を持てば、ある燃料で項の燃料が尽きない。 -/
  theorem Term.fuelOk_exists_of_calls (hmono : ∀ {n m : Nat}, n ≤ m → (G n).Le (G m))
      (hA : ∀ n, (G n).Agrees ι) (hf : ι.FitsFuel τs) {η : ObservationEnvModel} :
      (t : Term) → t.CallsOk G ι η → ∃ N, t.fuelOk (G N) (SymbolModel.ofFuel (G N) τs) η = true
    | .listValue xs, h => Term.slotsFuelOk_exists_of_calls hmono hA hf xs h
    | .setValue xs, h => Term.slotsFuelOk_exists_of_calls hmono hA hf xs h
    | .dataValue _ xs, h => Term.slotsFuelOk_exists_of_calls hmono hA hf xs h
    | .mapValue ks vs, h => by
        simp only [Term.CallsOk] at h
        obtain ⟨N₁, h₁⟩ := Term.slotsFuelOk_exists_of_calls hmono hA hf ks h.1
        obtain ⟨N₂, h₂⟩ := Term.slotsFuelOk_exists_of_calls hmono hA hf vs h.2
        refine ⟨max N₁ N₂, ?_⟩
        simp only [Term.fuelOk, Bool.and_eq_true]
        exact ⟨Term.slotsFuelOk_mono (hmono (Nat.le_max_left N₁ N₂)) h₁,
          Term.slotsFuelOk_mono (hmono (Nat.le_max_right N₁ N₂)) h₂⟩
    | .field _ t, h => Term.fuelOk_exists_of_calls hmono hA hf t h
    | .measure _ t, h => Term.fuelOk_exists_of_calls hmono hA hf t h
    | .neg t, h => Term.fuelOk_exists_of_calls hmono hA hf t h
    | .scale _ t, h => Term.fuelOk_exists_of_calls hmono hA hf t h
    | .add a b, h => by
        simp only [Term.CallsOk] at h
        obtain ⟨N₁, h₁⟩ := Term.fuelOk_exists_of_calls hmono hA hf a h.1
        obtain ⟨N₂, h₂⟩ := Term.fuelOk_exists_of_calls hmono hA hf b h.2
        refine ⟨max N₁ N₂, ?_⟩
        simp only [Term.fuelOk, Bool.and_eq_true]
        exact ⟨Term.fuelOk_mono (hmono (Nat.le_max_left N₁ N₂)) h₁,
          Term.fuelOk_mono (hmono (Nat.le_max_right N₁ N₂)) h₂⟩
    | .app (.defined n) sig args, h => by
        simp only [Term.CallsOk] at h
        obtain ⟨hs, N₂, h₂⟩ := h
        obtain ⟨N₁, h₁⟩ := Term.slotsFuelOk_exists_of_calls hmono hA hf args hs
        have h₁' := Term.slotsFuelOk_mono (hmono (Nat.le_max_left N₁ N₂)) h₁
        refine ⟨max N₁ N₂, ?_⟩
        simp only [Term.fuelOk, Bool.and_eq_true]
        refine ⟨h₁', ?_⟩
        rw [SymbolSig.resolvedTypeArgs_ofFuel (g := G (max N₁ N₂)) hf sig, symArgs_ofFuel (hA _) hf h₁']
        obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp h₂
        rw [hmono (Nat.le_max_right N₁ N₂) _ _ _ _ ho]
        rfl
    | .app (.param _) _ args, h => by
        simp only [Term.CallsOk] at h
        obtain ⟨N, hN⟩ := Term.slotsFuelOk_exists_of_calls hmono hA hf args h.1
        exact ⟨N, by simp only [Term.fuelOk, hN, Bool.true_and]⟩
    | .app (.builtin _) _ args, h => by
        simp only [Term.CallsOk] at h
        obtain ⟨N, hN⟩ := Term.slotsFuelOk_exists_of_calls hmono hA hf args h.1
        exact ⟨N, by simp only [Term.fuelOk, hN, Bool.true_and]⟩
    | .var _, _ | .integer _, _ | .character _, _ | .float64 _, _ | .float32 _, _ | .decimal _ _, _ | .boolean _, _
    | .unitValue, _ | .string _, _ | .bytesValue _, _ | .targetValue _ _, _ => ⟨0, rfl⟩
  theorem Term.slotsFuelOk_exists_of_calls (hmono : ∀ {n m : Nat}, n ≤ m → (G n).Le (G m))
      (hA : ∀ n, (G n).Agrees ι) (hf : ι.FitsFuel τs) {η : ObservationEnvModel} :
      (xs : List (Option Term)) → Term.SlotsCallsOk G ι η xs →
        ∃ N, Term.slotsFuelOk (G N) (SymbolModel.ofFuel (G N) τs) η xs = true
    | [], _ => ⟨0, rfl⟩
    | none :: xs, h => Term.slotsFuelOk_exists_of_calls hmono hA hf xs h
    | some t :: xs, h => by
        simp only [Term.SlotsCallsOk] at h
        obtain ⟨N₁, h₁⟩ := Term.fuelOk_exists_of_calls hmono hA hf t h.1
        obtain ⟨N₂, h₂⟩ := Term.slotsFuelOk_exists_of_calls hmono hA hf xs h.2
        refine ⟨max N₁ N₂, ?_⟩
        simp only [Term.slotsFuelOk, Bool.and_eq_true]
        exact ⟨Term.fuelOk_mono (hmono (Nat.le_max_left N₁ N₂)) h₁,
          Term.slotsFuelOk_mono (hmono (Nat.le_max_right N₁ N₂)) h₂⟩
end

/-- 項の呼出しが燃料を持てば、ある燃料より大きい全ての燃料で、燃料つきの項の値は `ι` で読む項の値である。 -/
theorem Term.observeWith_exists_of_calls (hmono : ∀ {n m : Nat}, n ≤ m → (G n).Le (G m))
    (hA : ∀ n, (G n).Agrees ι) (hf : ι.FitsFuel τs) {η : ObservationEnvModel} {t : Term}
    (h : t.CallsOk G ι η) :
    ∃ N, ∀ M, N ≤ M → t.observeWith (G M) τs η = some (t.interpret ι η) := by
  obtain ⟨N, hN⟩ := Term.fuelOk_exists_of_calls hmono hA hf t h
  refine ⟨N, fun M hM => ?_⟩
  have hok := Term.fuelOk_mono (hmono hM) hN
  unfold Term.observeWith
  simp only [hok, ↓reduceIte]
  rw [Term.interpret_ofFuel (hA M) hf hok]

/-- 原子の述語の項の呼出しが燃料を持てば、ある燃料より大きい全ての燃料で原子の燃料が尽きない。 -/
theorem Pred.atomFuelOk_exists_of_calls (hmono : ∀ {n m : Nat}, n ≤ m → (G n).Le (G m))
    (hA : ∀ n, (G n).Agrees ι) (hf : ι.FitsFuel τs) {η : ObservationEnvModel} {p : Pred}
    (h : p.atomCallsOk G ι η) :
    ∃ N, ∀ M, N ≤ M → p.atomFuelOk (G M) (SymbolModel.ofFuel (G M) τs) η = true := by
  have one : ∀ {a : Term}, a.CallsOk G ι η →
      ∃ N, ∀ M, N ≤ M → a.fuelOk (G M) (SymbolModel.ofFuel (G M) τs) η = true := by
    intro a ha
    obtain ⟨N, hN⟩ := Term.fuelOk_exists_of_calls hmono hA hf a ha
    exact ⟨N, fun M hM => Term.fuelOk_mono (hmono hM) hN⟩
  have two : ∀ {a b : Term}, a.CallsOk G ι η → b.CallsOk G ι η →
      ∃ N, ∀ M, N ≤ M → (a.fuelOk (G M) (SymbolModel.ofFuel (G M) τs) η &&
        b.fuelOk (G M) (SymbolModel.ofFuel (G M) τs) η) = true := by
    intro a b ha hb
    obtain ⟨N₁, h₁⟩ := one ha
    obtain ⟨N₂, h₂⟩ := one hb
    exact ⟨max N₁ N₂, fun M hM => by
      rw [h₁ M (Nat.le_trans (Nat.le_max_left _ _) hM), h₂ M (Nat.le_trans (Nat.le_max_right _ _) hM)]; rfl⟩
  cases p <;> simp only [Pred.atomCallsOk] at h <;> simp only [Pred.atomFuelOk]
  case eq a b => exact two h.1 h.2
  case le a b => exact two h.1 h.2
  case lt a b => exact two h.1 h.2
  case compare s o a b => exact two h.1 h.2
  case obsEq s a b => exact two h.1 h.2
  case floatClass w c a => exact one h
  case decimalRepresented a => exact one h
  case charactersIn a lo hi => exact one h
  case member k a r => exact one h
  case constructorIs a c => exact one h
  all_goals exact ⟨0, fun _ _ => trivial⟩

/-- 述語の呼出しが燃料を持てば（短絡の読み）、ある燃料より大きい全ての燃料で、燃料つきの述語の値は `ι` で読む
述語の値である。 -/
theorem Pred.observeWith_exists_of_calls (hmono : ∀ {n m : Nat}, n ≤ m → (G n).Le (G m))
    (hA : ∀ n, (G n).Agrees ι) (hf : ι.FitsFuel τs) {η : ObservationEnvModel} (p : Pred) :
    p.CallsOk G ι η → ∃ N, ∀ M, N ≤ M → p.observeWith (G M) τs η = some (p.interpret ι η) := by
  induction p with
  | and p q ihp ihq =>
    intro h
    simp only [Pred.CallsOk] at h
    obtain ⟨N₁, h₁⟩ := ihp h.1
    cases hp : p.interpret ι η with
    | true =>
      obtain ⟨N₂, h₂⟩ := ihq (h.2 hp)
      refine ⟨max N₁ N₂, fun M hM => ?_⟩
      simp only [Pred.observeWith, h₁ M (Nat.le_trans (Nat.le_max_left _ _) hM), hp,
        h₂ M (Nat.le_trans (Nat.le_max_right _ _) hM), Pred.interpret, Bool.true_and]
    | false =>
      refine ⟨N₁, fun M hM => ?_⟩
      simp only [Pred.observeWith, h₁ M hM, hp, Pred.interpret, Bool.false_and]
  | or p q ihp ihq =>
    intro h
    simp only [Pred.CallsOk] at h
    obtain ⟨N₁, h₁⟩ := ihp h.1
    cases hp : p.interpret ι η with
    | false =>
      obtain ⟨N₂, h₂⟩ := ihq (h.2 hp)
      refine ⟨max N₁ N₂, fun M hM => ?_⟩
      simp only [Pred.observeWith, h₁ M (Nat.le_trans (Nat.le_max_left _ _) hM), hp,
        h₂ M (Nat.le_trans (Nat.le_max_right _ _) hM), Pred.interpret, Bool.false_or]
    | true =>
      refine ⟨N₁, fun M hM => ?_⟩
      simp only [Pred.observeWith, h₁ M hM, hp, Pred.interpret, Bool.true_or]
  | not p ih =>
    intro h
    simp only [Pred.CallsOk] at h
    obtain ⟨N, hN⟩ := ih h
    refine ⟨N, fun M hM => ?_⟩
    simp only [Pred.observeWith, hN M hM, Option.map_some, Pred.interpret]
  | _ =>
    intro h
    simp only [Pred.CallsOk] at h
    obtain ⟨N, hN⟩ := Pred.atomFuelOk_exists_of_calls hmono hA hf h
    refine ⟨N, fun M hM => ?_⟩
    simp only [Pred.observeWith, hN M hM, ↓reduceIte, Pred.interpret]
    rw [Pred.atomValue_ofFuel (hA M) hf (hN M hM)]

/-- 節の列の呼出しが燃料を持てば、ある燃料より大きい全ての燃料で、燃料つきの節の読みは `ι` で読む節の値である。 -/
theorem LogicDefs.evalClauses_exists_of_calls (hmono : ∀ {n m : Nat}, n ≤ m → (G n).Le (G m))
    (hA : ∀ n, (G n).Agrees ι) (hf : ι.FitsFuel τs) {η : ObservationEnvModel} :
    (cls : List LogicClause) → LogicDefs.ClausesCallsOk G ι η cls →
      ∃ N, ∀ M, N ≤ M → LogicDefs.evalClauses (G M) τs η cls = some (LogicDefs.clausesValue ι η cls)
  | [], _ => ⟨0, fun _ _ => rfl⟩
  | cl :: cls, h => by
    simp only [LogicDefs.ClausesCallsOk] at h
    obtain ⟨hg, hr⟩ := h
    obtain ⟨N₁, h₁⟩ := Pred.observeWith_exists_of_calls hmono hA hf cl.guard hg
    cases hgv : cl.guard.interpret ι η with
    | true =>
      simp only [hgv, ↓reduceIte] at hr
      obtain ⟨N₂, h₂⟩ := Term.observeWith_exists_of_calls hmono hA hf hr
      refine ⟨max N₁ N₂, fun M hM => ?_⟩
      simp only [LogicDefs.evalClauses, h₁ M (Nat.le_trans (Nat.le_max_left _ _) hM), hgv,
        LogicDefs.clausesValue, ↓reduceIte]
      exact h₂ M (Nat.le_trans (Nat.le_max_right _ _) hM)
    | false =>
      rw [hgv] at hr
      simp only [Bool.false_eq_true, ↓reduceIte] at hr
      obtain ⟨N₂, h₂⟩ := LogicDefs.evalClauses_exists_of_calls hmono hA hf cls hr
      refine ⟨max N₁ N₂, fun M hM => ?_⟩
      simp only [LogicDefs.evalClauses, h₁ M (Nat.le_trans (Nat.le_max_left _ _) hM), hgv,
        LogicDefs.clausesValue, Bool.false_eq_true, ↓reduceIte]
      exact h₂ M (Nat.le_trans (Nat.le_max_right _ _) hM)

end CallsFuel

/-! ## 定義の表の評価器 -/

/-- 燃料の評価器の表の列は増える。 -/
theorem LogicDefs.evalFuel_mono_le (L : LogicDefs) : ∀ {n m : Nat}, n ≤ m → (L.evalFuel n).Le (L.evalFuel m) :=
  fun h => LogicDefs.evalFuel_le h

/-- 行の評価の guard の呼出しが表の列 `G` の燃料を持ち、guard が `ι` で真である。 -/
def LogicDef.GuardCallsOk (G : Nat → FuelTable) (ι : SymbolModel) (η : ObservationEnvModel) (d : LogicDef) : Prop :=
  d.evalGuard.CallsOk G ι η ∧ d.evalGuard.interpret ι η = true

/-- 評価の guard が真の述語の行では、guard の条件は自明に成り立つ。 -/
theorem LogicDef.guardCallsOk_of_truth {G : Nat → FuelTable} {ι : SymbolModel} {η : ObservationEnvModel}
    {d : LogicDef} (h : d.evalGuard = .truth) : d.GuardCallsOk G ι η := by
  rw [LogicDef.GuardCallsOk, h]
  exact ⟨trivial, rfl⟩

/-- 定義の表の関数 `f` の評価の guard と節の列の呼出し（標準のモデルに型引数の割当 `τs` を置いて読む）が燃料を持ち、
評価の guard が真なら、ある燃料で評価器は値を返し、その値は標準のモデルで読む節の値である。 -/
theorem LogicDefs.evalFuel_exists_of_calls {L : LogicDefs} {f : FunName} {τs : List (Option «Sort»)}
    {os : List (Option Observation)} {d : LogicDef} (hd : L.lookup f = some d)
    (hg : d.GuardCallsOk L.evalFuel (L.standardModel.withTypeArgs τs) (ObservationEnvModel.ofArgs os))
    (h : LogicDefs.ClausesCallsOk L.evalFuel (L.standardModel.withTypeArgs τs) (ObservationEnvModel.ofArgs os)
      d.clauses) :
    ∃ N, L.evalFuel N f τs os =
      some (LogicDefs.clausesValue (L.standardModel.withTypeArgs τs) (ObservationEnvModel.ofArgs os) d.clauses) := by
  obtain ⟨N₁, hN₁⟩ := LogicDefs.evalClauses_exists_of_calls (G := L.evalFuel) (τs := τs)
    (LogicDefs.evalFuel_mono_le L) (fun n => LogicDefs.evalFuel_agrees_standard L n τs)
    (LogicDefs.standardModel_fits L τs) d.clauses h
  obtain ⟨N₀, hN₀⟩ := Pred.observeWith_exists_of_calls (G := L.evalFuel) (τs := τs)
    (LogicDefs.evalFuel_mono_le L) (fun n => LogicDefs.evalFuel_agrees_standard L n τs)
    (LogicDefs.standardModel_fits L τs) d.evalGuard hg.1
  refine ⟨max N₀ N₁ + 1, ?_⟩
  show (match L.evalFuel (max N₀ N₁) f τs os with
    | some o => some o
    | none => match L.lookup f with
      | none => some none
      | some d => match d.evalGuard.observeWith (L.evalFuel (max N₀ N₁)) τs (ObservationEnvModel.ofArgs os) with
        | some true => LogicDefs.evalClauses (L.evalFuel (max N₀ N₁)) τs (ObservationEnvModel.ofArgs os) d.clauses
        | some false => some none
        | none => none) = _
  cases hn : L.evalFuel (max N₀ N₁) f τs os with
  | some o =>
    simp only
    rw [LogicDefs.clausesValue_standard hd hg.2 (max N₀ N₁) hn]
  | none =>
    simp only [hd, hN₀ (max N₀ N₁) (Nat.le_max_left _ _), hg.2]
    exact hN₁ (max N₀ N₁) (Nat.le_max_right _ _)

/-! ## 例 -/

namespace FuelCallsExample

/-- `seven` の表（`EvalExample`）の節には利用者の関数の呼出しが無いので、呼出しの条件は自明に成り立ち、評価器は値を返す。 -/
theorem seven_calls :
    LogicDefs.ClausesCallsOk EvalExample.table.evalFuel (EvalExample.table.standardModel.withTypeArgs [])
      (ObservationEnvModel.ofArgs [none]) EvalExample.sevenRow.clauses := by
  simp [LogicDefs.ClausesCallsOk, EvalExample.sevenRow, Pred.CallsOk, Pred.atomCallsOk, Term.CallsOk,
    Pred.interpret, Pred.atomValue]

theorem seven_terminates : ∃ N, EvalExample.table.evalFuel N "seven" [] [none] =
    some (LogicDefs.clausesValue (EvalExample.table.standardModel.withTypeArgs []) (ObservationEnvModel.ofArgs [none])
      EvalExample.sevenRow.clauses) :=
  LogicDefs.evalFuel_exists_of_calls rfl (LogicDef.guardCallsOk_of_truth rfl) seven_calls

end FuelCallsExample

end Benitoite.Release.Refinement
