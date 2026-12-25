import Benitoite.Release.Refinement.MathReadingValueTargets
import Benitoite.Release.Refinement.Surface.ReflectTypeArgsCheck

/-!
# 読む変数が置換の像を持つことの計算できる検査

置換の意味の補題 `Pred.interpret_bind` は、述語の読む変数（`Pred.ReadVarsIn`）が全て置換の像を持つことを求める。
`Pred.Sorted` と sort を保つ置換（`ObservationEnv.SortPreserving ν S₀ S`）だけからはこの前提が出ない（記号の引数の項と
値の項のスロットの中の項の sort は `Sorted` が見ず、`Ctx.sortTable` は型変数の型の変数を `unobserved` にする）。

ここでは、表 `S₀` の上の計算できる検査 `Pred.readVarsObserved? S₀ p`（読む変数が全て `S₀` の `unobserved` でない位置に
ある）を置き、検査が真なら sort を保つ置換の下で `Pred.interpret_bind` の前提が成り立つことを示す。`Entails.checkedAt` と
`Pred.Sorted` と前からの証明書の規則は変えない。表 `S₀` を使う新しい葉の規則を置くとき、その葉の検査にこの判定を足す。
多相の葉では、型変数の位置を `.tvar` のまま残す表（`Ty.reflectSlot` で読む `LogicDef.argTable` など）を使う。
-/
namespace Benitoite.Release.Refinement

mutual
  /-- `Term.ReadVarsIn` の判定。 -/
  def Term.readVarsIn? (Q : Nat → Bool) : Term → Bool
    | .var i => Q i
    | .field _ a | .measure _ a | .neg a | .scale _ a => a.readVarsIn? Q
    | .add a b => a.readVarsIn? Q && b.readVarsIn? Q
    | .listValue xs | .setValue xs | .dataValue _ xs => readVarsInSlots? Q xs
    | .mapValue ks vs => readVarsInSlots? Q ks && readVarsInSlots? Q vs
    | .app _ sig xs => readVarsInArgs? Q sig.arguments xs
    | _ => true
  /-- `readVarsInSlot` の判定。 -/
  def readVarsInSlot? (Q : Nat → Bool) : Option Term → Bool
    | none => true
    | some (.var _) => true
    | some t => t.readVarsIn? Q
  /-- `readVarsInArg` の判定。 -/
  def readVarsInArg? (Q : Nat → Bool) : Option Term → Bool
    | none => true
    | some t => t.readVarsIn? Q
  /-- `readVarsInSlots` の判定。 -/
  def readVarsInSlots? (Q : Nat → Bool) : List (Option Term) → Bool
    | [] => true
    | x :: xs => readVarsInSlot? Q x && readVarsInSlots? Q xs
  /-- `readVarsInArgs` の判定。 -/
  def readVarsInArgs? (Q : Nat → Bool) : List SortSlot → List (Option Term) → Bool
    | _, [] => true
    | ss, x :: xs =>
        (if ss.head? = some .unobserved then readVarsInSlot? Q x else readVarsInArg? Q x) &&
          readVarsInArgs? Q ss.tail xs
end

/-- `Pred.ReadVarsIn` の判定。 -/
def Pred.readVarsIn? (Q : Nat → Bool) : Pred → Bool
  | .truth | .falsity => true
  | .eq a b | .le a b | .lt a b | .compare _ _ a b | .obsEq _ a b => a.readVarsIn? Q && b.readVarsIn? Q
  | .floatClass _ _ a | .decimalRepresented a | .charactersIn a _ _ | .member _ a _
  | .constructorIs a _ => a.readVarsIn? Q
  | .and p q | .or p q => Pred.readVarsIn? Q p && Pred.readVarsIn? Q q
  | .not p => Pred.readVarsIn? Q p

mutual
  theorem Term.readVarsIn_of_check {Q : Nat → Bool} : (t : Term) → t.readVarsIn? Q = true →
      t.ReadVarsIn (fun i => Q i = true)
    | .var _, h => h
    | .field _ a, h | .measure _ a, h | .neg a, h | .scale _ a, h => Term.readVarsIn_of_check a h
    | .add a b, h => by
      simp only [Term.readVarsIn?, Bool.and_eq_true] at h
      exact ⟨Term.readVarsIn_of_check a h.1, Term.readVarsIn_of_check b h.2⟩
    | .listValue xs, h | .setValue xs, h | .dataValue _ xs, h => readVarsInSlots_of_check xs h
    | .mapValue ks vs, h => by
      simp only [Term.readVarsIn?, Bool.and_eq_true] at h
      exact ⟨readVarsInSlots_of_check ks h.1, readVarsInSlots_of_check vs h.2⟩
    | .app _ sig xs, h => readVarsInArgs_of_check sig.arguments xs h
    | .integer _, _ | .character _, _ | .float64 _, _ | .float32 _, _ | .decimal _ _, _ | .boolean _, _
    | .unitValue, _ | .string _, _ | .bytesValue _, _ | .targetValue _ _, _ => trivial
  theorem readVarsInSlot_of_check {Q : Nat → Bool} : (x : Option Term) → readVarsInSlot? Q x = true →
      readVarsInSlot (fun i => Q i = true) x
    | none, _ => trivial
    | some (.var _), _ => trivial
    | some (.field r a), h => Term.readVarsIn_of_check (.field r a) h
    | some (.measure m a), h => Term.readVarsIn_of_check (.measure m a) h
    | some (.neg a), h => Term.readVarsIn_of_check (.neg a) h
    | some (.scale c a), h => Term.readVarsIn_of_check (.scale c a) h
    | some (.add a b), h => Term.readVarsIn_of_check (.add a b) h
    | some (.listValue xs), h => Term.readVarsIn_of_check (.listValue xs) h
    | some (.setValue xs), h => Term.readVarsIn_of_check (.setValue xs) h
    | some (.dataValue c xs), h => Term.readVarsIn_of_check (.dataValue c xs) h
    | some (.mapValue ks vs), h => Term.readVarsIn_of_check (.mapValue ks vs) h
    | some (.app f sig xs), h => Term.readVarsIn_of_check (.app f sig xs) h
    | some (.integer _), _ | some (.character _), _ | some (.float64 _), _ | some (.float32 _), _
    | some (.decimal _ _), _ | some (.boolean _), _ | some .unitValue, _ | some (.string _), _
    | some (.bytesValue _), _ | some (.targetValue _ _), _ => trivial
  theorem readVarsInArg_of_check {Q : Nat → Bool} : (x : Option Term) → readVarsInArg? Q x = true →
      readVarsInArg (fun i => Q i = true) x
    | none, _ => trivial
    | some t, h => Term.readVarsIn_of_check t h
  theorem readVarsInSlots_of_check {Q : Nat → Bool} : (xs : List (Option Term)) → readVarsInSlots? Q xs = true →
      readVarsInSlots (fun i => Q i = true) xs
    | [], _ => trivial
    | x :: xs, h => by
      simp only [readVarsInSlots?, Bool.and_eq_true] at h
      exact ⟨readVarsInSlot_of_check x h.1, readVarsInSlots_of_check xs h.2⟩
  theorem readVarsInArgs_of_check {Q : Nat → Bool} : (ss : List SortSlot) → (xs : List (Option Term)) →
      readVarsInArgs? Q ss xs = true → readVarsInArgs (fun i => Q i = true) ss xs
    | _, [], _ => trivial
    | ss, x :: xs, h => by
      simp only [readVarsInArgs?, Bool.and_eq_true] at h
      refine ⟨?_, readVarsInArgs_of_check ss.tail xs h.2⟩
      have h1 := h.1
      split at h1
      · rw [ite_eq_left (by assumption)]; exact readVarsInSlot_of_check x h1
      · rw [ite_eq_right (by assumption)]; exact readVarsInArg_of_check x h1
end

theorem Pred.readVarsIn_of_check {Q : Nat → Bool} : (p : Pred) → p.readVarsIn? Q = true →
    p.ReadVarsIn (fun i => Q i = true)
  | .truth, _ | .falsity, _ => trivial
  | .eq a b, h | .le a b, h | .lt a b, h | .compare _ _ a b, h | .obsEq _ a b, h => by
    simp only [Pred.readVarsIn?, Bool.and_eq_true] at h
    exact ⟨Term.readVarsIn_of_check a h.1, Term.readVarsIn_of_check b h.2⟩
  | .floatClass _ _ a, h | .decimalRepresented a, h | .charactersIn a _ _, h | .member _ a _, h
  | .constructorIs a _, h => Term.readVarsIn_of_check a h
  | .and p q, h | .or p q, h => by
    simp only [Pred.readVarsIn?, Bool.and_eq_true] at h
    exact ⟨Pred.readVarsIn_of_check p h.1, Pred.readVarsIn_of_check q h.2⟩
  | .not p, h => Pred.readVarsIn_of_check p h

/-- 表 `S₀` の位置 `i` が観測を持つ（表の中で `unobserved` でない）。 -/
def SortSlot.observedAt? (S₀ : List SortSlot) (i : Nat) : Bool :=
  match S₀[i]? with
  | some .unobserved => false
  | some _ => true
  | none => false

theorem SortSlot.observedAt_of_check {S₀ : List SortSlot} {i : Nat} (h : SortSlot.observedAt? S₀ i = true) :
    ∃ σ, S₀[i]? = some σ ∧ σ ≠ .unobserved := by
  cases hs : S₀[i]? with
  | none => simp [SortSlot.observedAt?, hs] at h
  | some σ =>
    refine ⟨σ, rfl, ?_⟩
    intro he
    subst he
    simp [SortSlot.observedAt?, hs] at h

/-- 表 `S₀` の上の検査: 述語の読む変数が全て、表の観測を持つ位置にある。 -/
def Pred.readVarsObserved? (S₀ : List SortSlot) (p : Pred) : Bool :=
  p.readVarsIn? (SortSlot.observedAt? S₀)

/-- 橋渡し: 表 `S₀` の上の検査が真なら、`S₀` から sort を保つ置換の下で、読む変数は全て置換の像を持つ。 -/
theorem Pred.readVarsIn_image_of_check {ν : ObservationEnv} {S₀ S : List SortSlot} (hν : ν.SortPreserving S₀ S)
    {p : Pred} (h : p.readVarsObserved? S₀ = true) : p.ReadVarsIn (fun i => (ν i).isSome = true) :=
  Pred.readVarsIn_of_sortPreserving hν
    (Pred.readVarsIn_mono (fun _ hi => SortSlot.observedAt_of_check hi) p (Pred.readVarsIn_of_check p h))

/-- 表 `S₀` の上の検査が真なら、`S₀` から sort を保つ置換で写した述語の解釈は、像の値の環境での元の述語の解釈である
（`Pred.interpret_bind` の前提を検査から得る）。 -/
theorem Pred.interpret_bind_of_check {ι : SymbolModel} {η : ObservationEnvModel} {ν : ObservationEnv}
    {S₀ S : List SortSlot} (hν : ν.SortPreserving S₀ S) {p : Pred} (h : p.readVarsObserved? S₀ = true) :
    (predBind ν p).interpret ι η = p.interpret ι (ν.imageModel ι η) :=
  Pred.interpret_bind (Pred.readVarsIn_image_of_check hν h)

/-! ## 例 -/

namespace ReadVarsCheckExample

/-- 型変数の位置の引数を持つ記号の適用 `f[T](x₀) = 0`（`x₀` は型変数 `T` の型の変数）。 -/
def sig : SymbolSig := ⟨[.tvar 0], .fixed .integer, none, [.tvar 0]⟩
def pred : Pred := .eq (.app (.defined "f") sig [some (.var 0)]) (.integer 0)

/-- 仮引数が `x: T` 一つの行。行の引数の表は型変数の位置を `.tvar 0` のまま残す。 -/
def row : LogicDef :=
  { sig := sig, tparams := 1, params := [.tvar 0], ret := .base .integer, argumentRefinements := [],
    evalGuard := .truth, resultRefinement := .truth, clauses := [], component := 0, measure := .metric (.integer 0),
    obligations := [] }

example : row.argTable = [.tvar 0] := rfl

/-- 行の引数の表の上では検査が真で、sort を保つ置換は読む変数 0 に像を与える。 -/
example : pred.readVarsObserved? row.argTable = true := by decide

example {ν : ObservationEnv} {S : List SortSlot} (hν : ν.SortPreserving row.argTable S) :
    (ν 0).isSome = true := by
  have h := Pred.readVarsIn_image_of_check hν (p := pred) (by decide)
  simpa [pred, sig, Pred.ReadVarsIn, Term.ReadVarsIn, readVarsInArgs, readVarsInArg] using h

/-- 文脈の sort の表（型変数の型を `unobserved` にする）の上では、同じ述語の検査は偽である。 -/
example : pred.readVarsObserved? (Ctx.sortTable [some (.tvar 0)]) = false := by decide

end ReadVarsCheckExample

end Benitoite.Release.Refinement
