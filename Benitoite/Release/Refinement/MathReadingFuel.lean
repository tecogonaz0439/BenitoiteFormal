import Benitoite.Release.Refinement.MathReadingAgree
import Benitoite.Release.Refinement.MathReadingMeasureModels

/-!
# 燃料の上限と、燃料を使わない項（試行）

燃料つきの評価器 `LogicDefs.evalFuel` で停止を示すための部品を置く。

- 燃料の上限 `fuelBound m = m.toNat + 1`。負の measure でも本体を一度は読む。停止の義務の一つの呼出しの意味
  （`LogicDef.MeasureDecreasesBetween`、`0 ≤ k < n`）は、呼ばれる側の燃料の上限が呼ぶ側の燃料の上限より小さいことを
  与える（`LogicDef.MeasureDecreasesBetween.fuelBound_lt`）。
- 利用者の関数と述語のパラメータの適用を持たない項（`Term.noDefined`。組込みの適用は持ってよい）は燃料を使わず、
  燃料つきの値はどの燃料の表でも `Term.interpret` の値である（`Term.observeWith_of_noDefined`）。
- 値の大きさの記号 `dataSize` の適用の項は、引数が燃料を使わなければ、燃料つきの評価器でも値の大きさを返す
  （`Term.observeWith_dataSizeApp`）。`dataSize` の measure の値を評価器の中で項として読める。

どれも型付けの規則・論理の導出・主な定理にはつないでいない。
-/
namespace Benitoite.Release.Refinement

/-! ## 燃料の上限 -/

/-- 燃料の上限。負の measure でも本体を一度は評価する。 -/
def fuelBound (m : Int) : Nat := m.toNat + 1

theorem fuelBound_pos (m : Int) : 0 < fuelBound m := Nat.succ_pos _

/-- 0 以上で `n` より小さい measure の燃料の上限は、`n` の燃料の上限より小さい（`fuelBound k ≤ fuelBound n - 1`）。 -/
theorem fuelBound_lt {k n : Int} (h0 : 0 ≤ k) (hlt : k < n) : fuelBound k < fuelBound n := by
  have hk := Int.toNat_of_nonneg h0
  have hn := Int.toNat_of_nonneg (Int.le_of_lt (Int.lt_of_le_of_lt h0 hlt))
  unfold fuelBound
  omega

/-- 停止の義務の一つの呼出しの意味は、呼ばれる側の measure の燃料の上限が、呼ぶ側の measure の燃料の上限より小さい
ことを与える。 -/
theorem LogicDef.MeasureDecreasesBetween.fuelBound_lt {df dg : LogicDef} {ιf ιg : SymbolModel}
    {os os' : List (Option Observation)} (h : df.MeasureDecreasesBetween dg ιf ιg os os') :
    ∃ k n, dg.measureAt ιg os' = some k ∧ df.measureAt ιf os = some n ∧ fuelBound k < fuelBound n := by
  obtain ⟨k, n, hk, hn, h0, hlt⟩ := h
  exact ⟨k, n, hk, hn, _root_.Benitoite.Release.Refinement.fuelBound_lt h0 hlt⟩

/-! ## 燃料を使わない項 -/

mutual
  /-- 項が利用者の関数と述語のパラメータの適用を持たない（組込みの適用は持ってよい）。 -/
  def Term.noDefined : Term → Bool
    | .listValue xs => Term.noDefinedSlots xs
    | .setValue xs => Term.noDefinedSlots xs
    | .dataValue _ xs => Term.noDefinedSlots xs
    | .mapValue ks vs => Term.noDefinedSlots ks && Term.noDefinedSlots vs
    | .field _ t => t.noDefined
    | .measure _ t => t.noDefined
    | .neg t => t.noDefined
    | .scale _ t => t.noDefined
    | .add a b => a.noDefined && b.noDefined
    | .app f _ args => (match f with | .builtin _ => true | _ => false) && Term.noDefinedSlots args
    | _ => true
  def Term.noDefinedSlots : List (Option Term) → Bool
    | [] => true
    | none :: xs => Term.noDefinedSlots xs
    | some t :: xs => t.noDefined && Term.noDefinedSlots xs
end

mutual
  /-- 利用者の関数と述語のパラメータの適用を持たない項は、どの燃料の表でも燃料が尽きない。 -/
  theorem Term.fuelOk_of_noDefined {g : FuelTable} {ι : SymbolModel} {η : ObservationEnvModel} :
      (t : Term) → t.noDefined = true → t.fuelOk g ι η = true
    | .listValue xs, h => Term.slotsFuelOk_of_noDefined xs h
    | .setValue xs, h => Term.slotsFuelOk_of_noDefined xs h
    | .dataValue _ xs, h => Term.slotsFuelOk_of_noDefined xs h
    | .mapValue ks vs, h => by
        simp only [Term.noDefined, Bool.and_eq_true] at h
        simp only [Term.fuelOk, Term.slotsFuelOk_of_noDefined ks h.1, Term.slotsFuelOk_of_noDefined vs h.2,
          Bool.and_self]
    | .field _ t, h => Term.fuelOk_of_noDefined t h
    | .measure _ t, h => Term.fuelOk_of_noDefined t h
    | .neg t, h => Term.fuelOk_of_noDefined t h
    | .scale _ t, h => Term.fuelOk_of_noDefined t h
    | .add a b, h => by
        simp only [Term.noDefined, Bool.and_eq_true] at h
        simp only [Term.fuelOk, Term.fuelOk_of_noDefined a h.1, Term.fuelOk_of_noDefined b h.2, Bool.and_self]
    | .app (.builtin _) _ args, h => by
        simp only [Term.noDefined, Bool.true_and] at h
        simp only [Term.fuelOk, Term.slotsFuelOk_of_noDefined args h, Bool.true_and]
    | .app (.defined _) _ _, h => by simp [Term.noDefined] at h
    | .app (.param _) _ _, h => by simp [Term.noDefined] at h
    | .var _, _ | .integer _, _ | .character _, _ | .float64 _, _ | .float32 _, _ | .decimal _ _, _ | .boolean _, _
    | .unitValue, _ | .string _, _ | .bytesValue _, _ | .targetValue _ _, _ => rfl
  theorem Term.slotsFuelOk_of_noDefined {g : FuelTable} {ι : SymbolModel} {η : ObservationEnvModel} :
      (xs : List (Option Term)) → Term.noDefinedSlots xs = true → Term.slotsFuelOk g ι η xs = true
    | [], _ => rfl
    | none :: xs, h => Term.slotsFuelOk_of_noDefined xs h
    | some t :: xs, h => by
        simp only [Term.noDefinedSlots, Bool.and_eq_true] at h
        simp only [Term.slotsFuelOk, Term.fuelOk_of_noDefined t h.1, Term.slotsFuelOk_of_noDefined xs h.2,
          Bool.and_self]
end

/-- 燃料を使わない項の燃料つきの値は、どの燃料の表でも `Term.interpret` の値である。 -/
theorem Term.observeWith_of_noDefined {g : FuelTable} {τs : List (Option «Sort»)} {η : ObservationEnvModel}
    {t : Term} (h : t.noDefined = true) :
    t.observeWith g τs η = some (t.interpret (SymbolModel.ofFuel g τs) η) := by
  unfold Term.observeWith
  rw [Term.fuelOk_of_noDefined t h]
  rfl

/-- 値の大きさの記号の適用の項は、引数の項が燃料を使わず、その値が data かリストの値なら、燃料つきの評価器でも値の
大きさを返す。 -/
theorem Term.observeWith_dataSizeApp {g : FuelTable} {τs : List (Option «Sort»)} {η : ObservationEnvModel}
    {t : Term} (hd : t.noDefined = true) {o : Observation}
    (ho : t.interpret (SymbolModel.ofFuel g τs) η = some o) (hs : o.sort = .data ∨ o.sort = .list) :
    (Term.app (.builtin .dataSize) (dataSizeSig o.sort) [some t]).observeWith g τs η =
      some (some (.integer (o.dataSize : Int))) := by
  have hn : (Term.app (.builtin .dataSize) (dataSizeSig o.sort) [some t]).noDefined = true := by
    simp only [Term.noDefined, Term.noDefinedSlots, hd, Bool.true_and]
  rw [Term.observeWith_of_noDefined hn, Term.interpret_dataSizeApp ho hs]

/-! ## 例 -/

namespace FuelExample

/-- 変数 0 の値の大きさの項。 -/
def sizeTerm : Term := .app (.builtin .dataSize) (dataSizeSig .data) [some (.var 0)]

theorem sizeTerm_noDefined : sizeTerm.noDefined = true := rfl

/-- 燃料 0 の表（どの適用も尽きる）でも、値の大きさの項は値を持つ。 -/
theorem sizeTerm_fuel0 :
    sizeTerm.observeWith (fun _ _ _ => none) [] (ObservationEnvModel.ofArgs [some Field2Example.root]) =
      some (some (.integer 5)) := by
  have h := Term.observeWith_dataSizeApp (g := fun _ _ _ => none) (τs := [])
    (η := ObservationEnvModel.ofArgs [some Field2Example.root]) (t := .var 0) rfl (o := Field2Example.root) rfl
    (.inl rfl)
  have hs : Field2Example.root.sort = .data := rfl
  have hz : (Field2Example.root.dataSize : Int) = 5 := by decide
  rw [hs, hz] at h
  exact h

theorem fuelBound_example : fuelBound (-1) = 1 ∧ fuelBound 3 = 4 := by decide

end FuelExample

end Benitoite.Release.Refinement
