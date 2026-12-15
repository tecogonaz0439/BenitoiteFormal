import Benitoite.Release.Refinement.ObservationInfo
import Benitoite.Release.Refinement.ClosedDecidable
import Benitoite.Release.Refinement.TargetText

/-! # 閉じた有限述語の評価と二値の解釈 -/
namespace Benitoite.Release.Refinement

/-- IEEEの有限ビット列を、NaN・符号・大きさを保って比較する。 -/
def ieeeNaN (fraction exponent bits : Nat) : Bool :=
  decide (bits / 2^fraction % 2^exponent = 2^exponent-1 ∧ bits % 2^fraction ≠ 0)
def ieeeZero (fraction exponent bits : Nat) : Bool := decide (bits % 2^(fraction+exponent) = 0)
def ieeeClass (fraction exponent bits : Nat) (c : FloatClass) : Bool :=
  let sign := bits / 2^(fraction+exponent) != 0
  let inf := decide (bits % 2^(fraction+exponent) = (2^exponent-1)*2^fraction)
  match c with
  | .finite => decide (bits / 2^fraction % 2^exponent ≠ 2^exponent-1)
  | .nan => ieeeNaN fraction exponent bits
  | .positiveInfinity => !sign && inf
  | .negativeInfinity => sign && inf
  | .positiveZero => !sign && ieeeZero fraction exponent bits
  | .negativeZero => sign && ieeeZero fraction exponent bits

def Comparison.fromEqLt (o : Comparison) (eq lt gt : Bool) : Bool := match o with
  | .eq => eq | .ne => !eq | .lt => lt | .le => lt || eq | .gt => gt | .ge => gt || eq

def ieeeCompare (fraction exponent x y : Nat) (o : Comparison) : Bool :=
  if ieeeNaN fraction exponent x || ieeeNaN fraction exponent y then o == .ne
  else
    let bothZero := ieeeZero fraction exponent x && ieeeZero fraction exponent y
    let sx := decide (x / 2^(fraction+exponent) ≠ 0)
    let sy := decide (y / 2^(fraction+exponent) ≠ 0)
    let eq := decide (x = y) || bothZero
    let lt := !bothZero && (if sx != sy then sx else if sx then decide (y < x) else decide (x < y))
    let gt := !bothZero && (if sx != sy then sy else if sx then decide (x < y) else decide (y < x))
    o.fromEqLt eq lt gt


def observeAs (ι : SymbolModel) (η : ObservationEnvModel) (s : «Sort») (t : Term) : Observation :=
  match t.interpret ι η with
  | some o => if o.sort = s then o else Observation.default s
  | none => Observation.default s

def integerAs (ι : SymbolModel) (η : ObservationEnvModel) (t : Term) : Int := match observeAs ι η .integer t with
  | .integer n => n | _ => 0

def Observation.compare (o : Comparison) (a b : Observation) : Bool := match a,b with
  | .character x, .character y => o.fromEqLt (x == y) (decide (x.toNat < y.toNat)) (decide (y.toNat < x.toNat))
  | .decimal c s, .decimal d t =>
      let x := c * (10 : Int)^t
      let y := d * (10 : Int)^s
      o.fromEqLt (x == y) (decide (x < y)) (decide (y < x))
  | .float64 x, .float64 y => ieeeCompare 52 11 x.toNat y.toNat o
  | .float32 x, .float32 y => ieeeCompare 23 8 x.toNat y.toNat o
  | .boolean x, .boolean y => o.fromEqLt (x == y) false false
  | .string x, .string y => o.fromEqLt (x == y) false false
  | .unitValue, .unitValue => o.fromEqLt true false false
  | _,_ => false

/-- 共通の下界を持つ観測どうしの比較は、下界どうしの比較と同じ値を返す（list・map・set・data の
比較は偽である）。 -/
theorem Observation.InfoLE.compare_eq {a a' b b' : Observation} (ha : Observation.InfoLE a a') (hb : Observation.InfoLE b b')
    (op : Comparison) : a'.compare op b' = a.compare op b := by
  cases ha <;> cases hb <;> (try rfl) <;> (try (cases a)) <;> (try (cases b)) <;> rfl

/-- String の対象は絶対形だけを読み、解析できなければ所属しない。 -/
def stringMember (k : Scope.Domain.Kind) (r : RangeExpr) (s : String) : Bool :=
  match parseTargetInput k s with
  | some (.absolute t) => decide (SnapshotMem none k r t)
  | _ => false

def Pred.atomValue (ι : SymbolModel) (η : ObservationEnvModel) : Pred → Bool
  | .truth => true | .falsity => false
  | .eq a b => decide (integerAs ι η a = integerAs ι η b)
  | .le a b => decide (integerAs ι η a ≤ integerAs ι η b)
  | .lt a b => decide (integerAs ι η a < integerAs ι η b)
  | .compare s o a b => (observeAs ι η s a).compare o (observeAs ι η s b)
  | .floatClass w c a => match w,observeAs ι η (match w with | .binary32 => .float32 | .binary64 => .float64) a with
    | .binary32, .float32 b => ieeeClass 23 8 b.toNat c
    | .binary64, .float64 b => ieeeClass 52 11 b.toNat c
    | _,_ => false
  | .decimalRepresented a => match observeAs ι η .decimal a with
    | .decimal c s => decide (c.natAbs < 2^96 ∧ s ≤ 28) | _ => false
  | .charactersIn a lo hi => match observeAs ι η .string a with
    | .string s => s.toList.all (fun c => decide (lo.toNat ≤ c.toNat ∧ c.toNat ≤ hi.toNat)) | _ => false
  | .member k a r => match a.interpret ι η with
    | some (.string s) => stringMember k r s
    | _ => match observeAs ι η (.target k) a with
      | .targetValue bs t => decide (SnapshotMem bs k r t) | _ => false
  | .constructorIs a c => match observeAs ι η .data a with
    | .dataValue d _ => decide (d = c) | _ => false
  -- data は構成子の値の欄を辿る見方、list・map・set は解釈を sort へそろえた値を構造で比べる。
  | .obsEq s a b => if s = .data then (dataSeeG ι η a).structEq (dataSeeG ι η b)
      else (observeAs ι η s a).structEq (observeAs ι η s b)
  | .and _ _ | .or _ _ | .not _ => false

def Pred.interpret (ι : SymbolModel) (η : ObservationEnvModel) : Pred → Bool
  | .and p q => p.interpret ι η && q.interpret ι η
  | .or p q => p.interpret ι η || q.interpret ι η
  | .not p => !p.interpret ι η
  | p => p.atomValue ι η

def termReady (η : ObservationEnvModel) (s : «Sort») (t : Term) : Bool :=
  (t.observe η).any fun o => o.sort == s

/-- readyなら、モデルの射影は部分的な観測と同じsortで、それより情報が多い。 -/
theorem termReady_observation {η : ObservationEnvModel} {s : «Sort»} {t : Term}
    (h : termReady η s t = true) :
    ∃ o o', t.observe η = some o ∧ o.sort = s ∧ t.interpret ι η = some o' ∧
      Observation.InfoLE o o' ∧ observeAs ι η s t = o' := by
  unfold termReady at h
  cases ho : t.observe η with
  | none => simp [ho] at h
  | some o =>
    have hs : o.sort = s := by simpa [ho] using h
    obtain ⟨o', hi, hle⟩ := Term.observe_sound (ι := ι) ho
    have hs' : o'.sort = s := hle.sort ▸ hs
    exact ⟨o, o', rfl, hs, hi, hle, by simp [observeAs, hi, hs']⟩

/-- スカラーの sort では、readyなら部分的な観測とモデルの射影が同じ値を返す。 -/
theorem termReady_observation_scalar {η : ObservationEnvModel} {s : «Sort»} {t : Term}
    (h : termReady η s t = true) (hsc : s ≠ .list ∧ s ≠ .map ∧ s ≠ .set ∧ s ≠ .data) :
    ∃ o, t.observe η = some o ∧ o.sort = s ∧ t.interpret ι η = some o ∧ observeAs ι η s t = o := by
  obtain ⟨o, o', ho, hs, hi, hle, he⟩ := termReady_observation (ι := ι) h
  have heq : o = o' := hle.eq_of_scalar (hs ▸ hsc)
  subst heq
  exact ⟨o, ho, hs, hi, he⟩

/-- String は解析失敗を偽とする。起点を必要とする未解決の範囲は評価不能として扱う。 -/
def memberReady (η : ObservationEnvModel) (k : Scope.Domain.Kind) (a : Term) (r : RangeExpr) : Bool :=
  match a.observe η with
  | some (.targetValue bs t) => decide (t.kind = k ∧ t.WF ∧ r.WF ∧ r.FitsKind k) &&
      (match bs with | none => true | some σ => decide σ.Valid) &&
      (resolveSnapshot bs r).isSome
  | some (.string _) => decide ((k = .path ∨ k = .host) ∧ r.WF ∧ r.FitsKind k) &&
      (resolveSnapshot none r).isSome
  | _ => false

def Pred.atomReady (η : ObservationEnvModel) : Pred → Bool
  | .truth | .falsity => true
  | .eq a b | .le a b | .lt a b => termReady η .integer a && termReady η .integer b
  | .compare s o a b => decide (Comparison.Allowed s o) && termReady η s a && termReady η s b
  | .floatClass w _ a => termReady η (match w with | .binary32 => .float32 | .binary64 => .float64) a
  | .decimalRepresented a => termReady η .decimal a
  | .charactersIn a _ _ => termReady η .string a
  | .member k a r => memberReady η k a r
  | .constructorIs a _ => termReady η .data a
  | .obsEq _ _ _ => false
  | .and _ _ | .or _ _ | .not _ => false

def Pred.evalWith (η : ObservationEnvModel) : Pred → Option Bool
  | .and p q => match p.evalWith η, q.evalWith η with
    | some false, _ | _, some false => some false
    | some true, some true => some true
    | _, _ => none
  | .or p q => match p.evalWith η, q.evalWith η with
    | some true, _ | _, some true => some true
    | some false, some false => some false
    | _, _ => none
  | .not p => (p.evalWith η).map Bool.not
  | p => if p.atomReady η then some (p.atomValue SymbolModel.empty η) else none

def Pred.evalClosed (p : Pred) : Option Bool :=
  if p.WF 0 ∧ p.Sorted [] none then p.evalWith (fun _ => none) else none

/-- some trueだけを成功とし、失敗と偽をともに拒否する。 -/
def Pred.closedTrue (p : Pred) : Bool := p.evalClosed == some true

def Pred.Atomic : Pred → Prop
  | .and _ _ | .or _ _ | .not _ => False
  | _ => True

/-- 構文を辿り、原子に必要な観測がすべて得られることを検査する。 -/
inductive Pred.ClosedObservable : Pred → Prop where
  | atom {p : Pred} : p.Atomic → p.atomReady (fun _ => none) = true → Pred.ClosedObservable p
  | and {p q : Pred} : Pred.ClosedObservable p → Pred.ClosedObservable q → Pred.ClosedObservable (.and p q)
  | or {p q : Pred} : Pred.ClosedObservable p → Pred.ClosedObservable q → Pred.ClosedObservable (.or p q)
  | not {p : Pred} : Pred.ClosedObservable p → Pred.ClosedObservable (.not p)

/-- ready な原子の値は記号の意味に依らない。部分の観測は記号の適用を評価しないので、ready な原子が読む値
（スカラーの観測、範囲の対象と文字列、data の構成子の名前）は全域のモデルでも同じになる。 -/
theorem Pred.atomValue_model_irrel {p : Pred} {η : ObservationEnvModel} (ι ι' : SymbolModel)
    (ha : p.atomReady η = true) : p.atomValue ι η = p.atomValue ι' η := by
  have scalarEq : ∀ {s : «Sort»} {t : Term}, termReady η s t = true →
      (s ≠ .list ∧ s ≠ .map ∧ s ≠ .set ∧ s ≠ .data) → observeAs ι η s t = observeAs ι' η s t := by
    intro s t h hs
    obtain ⟨o, h1, _, _, h4⟩ := termReady_observation_scalar (ι := ι) h hs
    obtain ⟨o', h1', _, _, h4'⟩ := termReady_observation_scalar (ι := ι') h hs
    rw [h1] at h1'; cases h1'
    rw [h4, h4']
  cases p with
  | truth | falsity => rfl
  | and _ _ | or _ _ | not _ => cases ha
  | obsEq _ _ _ => cases ha
  | eq a b | le a b | lt a b =>
    have hs : termReady η .integer a = true ∧ termReady η .integer b = true := by
      simpa only [Pred.atomReady, Bool.and_eq_true] using ha
    have e1 : integerAs ι η a = integerAs ι' η a := by
      unfold integerAs; rw [scalarEq hs.1 (by decide)]
    have e2 : integerAs ι η b = integerAs ι' η b := by
      unfold integerAs; rw [scalarEq hs.2 (by decide)]
    simp only [Pred.atomValue, e1, e2]
  | compare s o a b =>
    have hs : Comparison.Allowed s o ∧ termReady η s a = true ∧ termReady η s b = true := by
      simpa only [Pred.atomReady, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using ha
    have scalar : s ≠ .list ∧ s ≠ .map ∧ s ≠ .set ∧ s ≠ .data := by
      cases s <;> cases o <;> simp_all [Comparison.Allowed]
    simp only [Pred.atomValue, scalarEq hs.2.1 scalar, scalarEq hs.2.2 scalar]
  | floatClass w c a =>
    cases w <;> simp only [Pred.atomValue, scalarEq (by simpa only [Pred.atomReady] using ha) (by decide)]
  | decimalRepresented a =>
    simp only [Pred.atomValue, scalarEq (by simpa only [Pred.atomReady] using ha) (by decide)]
  | charactersIn a lo hi =>
    simp only [Pred.atomValue, scalarEq (by simpa only [Pred.atomReady] using ha) (by decide)]
  | member k a r =>
    have hm : memberReady η k a r = true := by simpa only [Pred.atomReady] using ha
    have hi : a.interpret ι η = a.interpret ι' η := by
      unfold memberReady at hm
      cases ho : a.observe η with
      | none => simp [ho] at hm
      | some o =>
        have hs : o.sort ≠ .list ∧ o.sort ≠ .map ∧ o.sort ≠ .set ∧ o.sort ≠ .data := by
          cases o <;> simp_all [Observation.sort]
        rw [Term.observe_sound_scalar (ι := ι) ho hs, Term.observe_sound_scalar (ι := ι') ho hs]
    simp only [Pred.atomValue, observeAs, hi]
  | constructorIs a c =>
    have hr : termReady η .data a = true := by simpa only [Pred.atomReady] using ha
    obtain ⟨o, o₁, h1, _, _, hle₁, he₁⟩ := termReady_observation (ι := ι) hr
    obtain ⟨o', o₂, h1', _, _, hle₂, he₂⟩ := termReady_observation (ι := ι') hr
    rw [h1] at h1'; cases h1'
    simp only [Pred.atomValue, he₁, he₂]
    cases hle₁ <;> cases hle₂ <;> rfl

theorem Pred.evalWith_sound {p : Pred} {b : Bool} {η : ObservationEnvModel} (h : p.evalWith η = some b) : p.interpret ι η = b := by
  induction p generalizing b with
  | and p q ihp ihq | or p q ihp ihq =>
    cases hp : p.evalWith η with
    | none =>
      cases hq : q.evalWith η with
      | none => simp [Pred.evalWith, hp, hq] at h
      | some c => cases c <;> simp_all [Pred.evalWith, Pred.interpret]
    | some c =>
      cases c <;> cases hq : q.evalWith η with
      | none => simp_all [Pred.evalWith, Pred.interpret]
      | some d => cases d <;> simp_all [Pred.evalWith, Pred.interpret]
  | not p ih =>
    cases hp : p.evalWith η <;> simp [Pred.evalWith, hp] at h
    cases h; simp [Pred.interpret, ih hp]
  | _ =>
    simp only [Pred.evalWith] at h
    split at h
    · rename_i hr
      cases h
      simp only [Pred.interpret]
      exact Pred.atomValue_model_irrel _ _ hr
    · cases h

theorem Pred.evalClosed_sound {p : Pred} {b : Bool} (_hw : p.WF 0) (_hs : p.Sorted [] none)
    (h : p.evalClosed = some b) : p.interpret ι (fun _ => none) = b := by
  unfold Pred.evalClosed at h
  split at h
  · exact Pred.evalWith_sound h
  · cases h

private theorem observable_eval {p : Pred} (h : p.ClosedObservable) :
    p.evalWith (fun _ => none) = some (p.interpret ι (fun _ => none)) := by
  induction h with
  | @atom p ha hr =>
    have hirr := Pred.atomValue_model_irrel (p := p) SymbolModel.empty ι hr
    cases p <;> simp_all [Pred.Atomic, Pred.evalWith, Pred.interpret]
  | @and p q _ _ ih₁ ih₂ | @or p q _ _ ih₁ ih₂ =>
    cases hp : p.interpret ι (fun _ => none) <;> cases hq : q.interpret ι (fun _ => none) <;>
      simp_all [Pred.evalWith, Pred.interpret]
  | not _ ih => simp [Pred.evalWith, Pred.interpret, ih]

theorem Pred.evalClosed_complete {p : Pred} (hw : p.WF 0) (hs : p.Sorted [] none)
    (h : p.ClosedObservable) : p.evalClosed = some (p.interpret ι (fun _ => none)) := by
  simpa [Pred.evalClosed, hw, hs] using observable_eval h

/-- 相手の観測が欠けても、偽との連言と真との選言は左右どちらでも決まる。 -/
theorem Pred.evalWith_and_false_left {p q : Pred} {η : ObservationEnvModel}
    (h : p.evalWith η = some false) : (p.and q).evalWith η = some false := by
  simp [Pred.evalWith, h]
theorem Pred.evalWith_and_false_right {p q : Pred} {η : ObservationEnvModel}
    (h : q.evalWith η = some false) : (p.and q).evalWith η = some false := by
  cases hp : p.evalWith η with
  | none => simp [Pred.evalWith, hp, h]
  | some b => cases b <;> simp [Pred.evalWith, hp, h]
theorem Pred.evalWith_or_true_left {p q : Pred} {η : ObservationEnvModel}
    (h : p.evalWith η = some true) : (p.or q).evalWith η = some true := by
  simp [Pred.evalWith, h]
theorem Pred.evalWith_or_true_right {p q : Pred} {η : ObservationEnvModel}
    (h : q.evalWith η = some true) : (p.or q).evalWith η = some true := by
  cases hp : p.evalWith η with
  | none => simp [Pred.evalWith, hp, h]
  | some b => cases b <;> simp [Pred.evalWith, hp, h]

private theorem evalWith_of_evalClosed {p : Pred} {b : Bool}
    (h : p.evalClosed = some b) : p.evalWith (fun _ => none) = some b := by
  unfold Pred.evalClosed at h
  split at h
  · exact h
  · cases h

theorem Pred.evalClosed_and_false_left {p q : Pred}
    (hw : (p.and q).WF 0) (hs : (p.and q).Sorted [] none)
    (h : p.evalClosed = some false) : (p.and q).evalClosed = some false := by
  simpa [Pred.evalClosed, hw, hs] using
    (Pred.evalWith_and_false_left (q := q) (evalWith_of_evalClosed h))
theorem Pred.evalClosed_and_false_right {p q : Pred}
    (hw : (p.and q).WF 0) (hs : (p.and q).Sorted [] none)
    (h : q.evalClosed = some false) : (p.and q).evalClosed = some false := by
  simpa [Pred.evalClosed, hw, hs] using
    (Pred.evalWith_and_false_right (p := p) (evalWith_of_evalClosed h))
theorem Pred.evalClosed_or_true_left {p q : Pred}
    (hw : (p.or q).WF 0) (hs : (p.or q).Sorted [] none)
    (h : p.evalClosed = some true) : (p.or q).evalClosed = some true := by
  simpa [Pred.evalClosed, hw, hs] using
    (Pred.evalWith_or_true_left (q := q) (evalWith_of_evalClosed h))
theorem Pred.evalClosed_or_true_right {p q : Pred}
    (hw : (p.or q).WF 0) (hs : (p.or q).Sorted [] none)
    (h : q.evalClosed = some true) : (p.or q).evalClosed = some true := by
  simpa [Pred.evalClosed, hw, hs] using
    (Pred.evalWith_or_true_right (p := p) (evalWith_of_evalClosed h))

theorem Pred.bind_closed {p : Pred} (h : p.WF 0) (ν : ObservationEnv) : predBind ν p = p := by
  calc
    predBind ν p = predBind (fun i => some (.var i)) p :=
      Pred.bind_congr (Pred.varsIn_mono h (fun _ hi => by omega))
    _ = p := predBind_id p

theorem Pred.interpret_congr {p : Pred} {η ξ : ObservationEnvModel}
    (h : p.VarsIn (fun i => η i = ξ i)) : p.interpret ι η = p.interpret ι ξ := by
  cases p with
  | truth | falsity => rfl
  | and p q | or p q =>
    simp only [Pred.interpret]
    rw [Pred.interpret_congr h.1, Pred.interpret_congr h.2]
  | not p => simp only [Pred.interpret]; rw [Pred.interpret_congr (p := p) h]
  | eq a b | le a b | lt a b =>
    simp only [Pred.interpret, Pred.atomValue, integerAs, observeAs]
    simp only [Term.interpret_congr (t := a) h.1, Term.interpret_congr (t := b) h.2]
    rfl
  | compare s o a b =>
    simp only [Pred.interpret, Pred.atomValue, observeAs]
    simp only [Term.interpret_congr (t := a) h.1, Term.interpret_congr (t := b) h.2]
  | floatClass w c a | decimalRepresented a | charactersIn a lo hi | member k a r | constructorIs a c =>
    simp only [Pred.interpret, Pred.atomValue, observeAs]
    simp only [Term.interpret_congr (t := a) h]
  | obsEq s a b =>
    simp only [Pred.interpret, Pred.atomValue, dataSeeG_congr h.1, dataSeeG_congr h.2, observeAs]
    simp only [Term.interpret_congr (t := a) h.1, Term.interpret_congr (t := b) h.2]

theorem Pred.interpret_closed {p : Pred} (h : p.WF 0) (η : ObservationEnvModel) :
    p.interpret ι η = p.interpret ι (fun _ => none) :=
  Pred.interpret_congr (Pred.varsIn_mono h (fun _ hi => by omega))

/-- sort不適格と自由変数残りは、原子の既定値によって成功にならない。 -/
theorem Pred.evalClosed_unsorted {p : Pred} (h : ¬ p.Sorted [] none) : p.evalClosed = none := by
  simp [Pred.evalClosed, h]
theorem Pred.evalClosed_open {p : Pred} (h : ¬ p.WF 0) : p.evalClosed = none := by
  simp [Pred.evalClosed, h]
theorem Pred.evalClosed_not_failure {p : Pred} (h : p.evalClosed = none) :
    p.not.evalClosed = none := by
  have he : p.not.evalClosed = p.evalClosed.map Bool.not := by
    unfold Pred.evalClosed
    change (if p.WF 0 ∧ p.Sorted [] none then p.not.evalWith (fun _ => none) else none) = _
    by_cases hw : p.WF 0 ∧ p.Sorted [] none <;> simp [hw, Pred.evalWith]
  rw [he, h]
  rfl

theorem observeAs_sort_data (η : ObservationEnvModel) (t : Term) :
    (observeAs ι η .data t).sort = .data := by
  cases hi : t.interpret ι η with
  | none => simp [observeAs, hi, Observation.default_sort]
  | some o =>
    simp only [observeAs, hi]
    split
    · assumption
    · exact Observation.default_sort .data

theorem normalizeData_interpret_data (η : ObservationEnvModel) (t : Term) :
    normalizeData (t.interpret ι η) = observeAs ι η .data t := by
  cases hi : t.interpret ι η with
  | none => simp [observeAs, hi, normalizeData]
  | some o => simp [observeAs, hi, normalizeData, Observation.atSort]

/-- `data` の観測の構成子名は深い見方でも保たれる。 -/
theorem dataSeeG_constructor_of_observeAs {η : ObservationEnvModel} {t : Term}
    {c : ConName} {xs : List (Option Observation)}
    (h : observeAs ι η .data t = .dataValue c xs) :
    ∃ ys, dataSeeG ι η t = .dataValue c ys := by
  cases hv : dataSeeView ι η [] t with
  | none =>
    refine ⟨xs, ?_⟩
    simp [dataSeeG, dataViewG, hv, normalizeData_interpret_data, h]
  | some deep =>
    have hdeep : deep.sort = .data := dataSeeView_some_sort hv
    obtain ⟨u, hres_u, hu_view⟩ := resolves_of_dataSeeView_some (ι := ι) hv
    obtain ⟨c', xs', hdv, hdv_view⟩ := resolves_nil_dataValue (ι := ι) hres_u hu_view
    have hcomp : dataSeeView ι η [] (.dataValue c' xs') =
        some (.dataValue c' (dataViewSlots ι η xs')) := by simp [dataSeeView]
    rw [hcomp] at hdv_view
    have hdeep_eq : deep = .dataValue c' (dataViewSlots ι η xs') :=
      (Option.some.inj hdv_view).symm
    have hinterpret : t.interpret ι η = some (.dataValue c' (interpretSlots ι η xs')) := by
      have hpath := (resolves_eq_of_view_some (ι := ι) (η := η) hdv hv).2
      rw [interpretPath_nil] at hpath
      rw [hpath]
      simp [Term.interpret]
    have hobs : observeAs ι η .data t = .dataValue c' (interpretSlots ι η xs') := by
      simp [observeAs, hinterpret, Observation.sort]
    rw [hobs] at h
    cases h
    refine ⟨dataViewSlots ι η xs', ?_⟩
    simp [dataSeeG, dataViewG, hv, hdeep_eq, normalizeData, Observation.atSort,
      Observation.sort]

theorem constructorIs_eq_of_dataSeeG_eq {η : ObservationEnvModel} {t u : Term}
    (h : dataSeeG ι η t = dataSeeG ι η u) (c : ConName) :
    (Pred.constructorIs t c).atomValue ι η = (Pred.constructorIs u c).atomValue ι η := by
  cases ht : observeAs ι η .data t with
  | dataValue d xs =>
    obtain ⟨ys, hy⟩ := dataSeeG_constructor_of_observeAs (ι := ι) ht
    cases hu : observeAs ι η .data u with
    | dataValue d' zs =>
      obtain ⟨zs', hz⟩ := dataSeeG_constructor_of_observeAs (ι := ι) hu
      rw [hy, hz] at h
      cases h
      simp [Pred.atomValue, ht, hu]
    | _ =>
      have hsort := observeAs_sort_data (ι := ι) η u
      rw [hu] at hsort
      simp [Observation.sort] at hsort
  | _ =>
    have hsort := observeAs_sort_data (ι := ι) η t
    rw [ht] at hsort
    simp [Observation.sort] at hsort

theorem Observation.measure_eq_none_of_sort_ne {m : Measure} {o : Observation}
    (h : o.sort ≠ m.input) : o.measure m = none := by
  cases m <;> cases o <;> simp [Observation.measure, Observation.sort, Measure.input] at h ⊢

theorem integerAs_measure_eq_of_observeAs_eq {η : ObservationEnvModel} {s : «Sort»}
    {m : Measure} {t u : Term} (hm : m.input = s)
    (h : observeAs ι η s t = observeAs ι η s u) :
    integerAs ι η (.measure m t) = integerAs ι η (.measure m u) := by
  subst hm
  have key : ∀ t : Term, integerAs ι η (.measure m t) =
      match Observation.measure m (observeAs ι η m.input t) with
      | some (.integer n) => n | _ => 0 := by
    intro t
    cases m with
    | stringBytes =>
      cases hi : t.interpret ι η with
      | none => simp [integerAs, observeAs, Term.interpret, hi, Observation.measure, Measure.input,
          Observation.default]
      | some o =>
        by_cases ho : o.sort = .string
        · cases o with
          | string x =>
            simp [integerAs, observeAs, Term.interpret, hi, ho, Observation.measure, Measure.input,
              Observation.sort]
          | _ => simp [Observation.sort] at ho
        · have hnone : o.measure .stringBytes = none :=
            Observation.measure_eq_none_of_sort_ne ho
          have hObsT : observeAs ι η Measure.stringBytes.input t = Observation.default .string := by
            simp [observeAs, hi, ho, Measure.input]
          have hDef : Observation.measure .stringBytes (Observation.default .string) =
              some (.integer 0) := rfl
          rw [hObsT]
          simp [integerAs, observeAs, Term.interpret, hi, hnone, hDef, Observation.sort]
    | stringCharacters =>
      cases hi : t.interpret ι η with
      | none => simp [integerAs, observeAs, Term.interpret, hi, Observation.measure, Measure.input,
          Observation.default]
      | some o =>
        by_cases ho : o.sort = .string
        · cases o with
          | string x =>
            simp [integerAs, observeAs, Term.interpret, hi, ho, Observation.measure, Measure.input,
              Observation.sort]
          | _ => simp [Observation.sort] at ho
        · have hnone : o.measure .stringCharacters = none :=
            Observation.measure_eq_none_of_sort_ne ho
          have hObsT : observeAs ι η Measure.stringCharacters.input t = Observation.default .string := by
            simp [observeAs, hi, ho, Measure.input]
          have hDef : Observation.measure .stringCharacters (Observation.default .string) =
              some (.integer 0) := rfl
          rw [hObsT]
          simp [integerAs, observeAs, Term.interpret, hi, hnone, hDef, Observation.sort]
    | listLength =>
      cases hi : t.interpret ι η with
      | none => simp [integerAs, observeAs, Term.interpret, hi, Observation.measure, Measure.input,
          Observation.default]
      | some o =>
        by_cases ho : o.sort = .list
        · cases o with
          | listValue x =>
            simp [integerAs, observeAs, Term.interpret, hi, ho, Observation.measure, Measure.input,
              Observation.sort]
          | _ => simp [Observation.sort] at ho
        · have hnone : o.measure .listLength = none :=
            Observation.measure_eq_none_of_sort_ne ho
          have hObsT : observeAs ι η Measure.listLength.input t = Observation.default .list := by
            simp [observeAs, hi, ho, Measure.input]
          have hDef : Observation.measure .listLength (Observation.default .list) =
              some (.integer 0) := rfl
          rw [hObsT]
          simp [integerAs, observeAs, Term.interpret, hi, hnone, hDef, Observation.sort]
    | bytesLength =>
      cases hi : t.interpret ι η with
      | none => simp [integerAs, observeAs, Term.interpret, hi, Observation.measure, Measure.input,
          Observation.default]
      | some o =>
        by_cases ho : o.sort = .bytes
        · cases o with
          | bytesValue x =>
            by_cases hx : x.all (· ≤ 255) <;>
              simp [integerAs, observeAs, Term.interpret, hi, ho, Observation.measure, Measure.input,
                Observation.sort, List.all_eq_true, hx]
          | _ => simp [Observation.sort] at ho
        · have hnone : o.measure .bytesLength = none :=
            Observation.measure_eq_none_of_sort_ne ho
          have hObsT : observeAs ι η Measure.bytesLength.input t = Observation.default .bytes := by
            simp [observeAs, hi, ho, Measure.input]
          have hDef : Observation.measure .bytesLength (Observation.default .bytes) =
              some (.integer 0) := rfl
          rw [hObsT]
          simp [integerAs, observeAs, Term.interpret, hi, hnone, hDef, Observation.sort]
    | mapSize =>
      cases hi : t.interpret ι η with
      | none => simp [integerAs, observeAs, Term.interpret, hi, Observation.measure, Measure.input,
          Observation.default, mapKeys, mapKeys.go]
      | some o =>
        by_cases ho : o.sort = .map
        · cases o with
          | mapValue ks vs =>
            cases hk : mapKeys ks vs <;>
              simp [integerAs, observeAs, Term.interpret, hi, ho, Observation.measure, Measure.input,
                Observation.sort, hk]
          | _ => simp [Observation.sort] at ho
        · have hnone : o.measure .mapSize = none :=
            Observation.measure_eq_none_of_sort_ne ho
          have hObsT : observeAs ι η Measure.mapSize.input t = Observation.default .map := by
            simp [observeAs, hi, ho, Measure.input]
          have hDef : Observation.measure .mapSize (Observation.default .map) =
              some (.integer 0) := rfl
          rw [hObsT]
          simp [integerAs, observeAs, Term.interpret, hi, hnone, hDef, Observation.sort]
    | setSize =>
      cases hi : t.interpret ι η with
      | none => simp [integerAs, observeAs, Term.interpret, hi, Observation.measure, Measure.input,
          Observation.default, keySetCodes]
      | some o =>
        by_cases ho : o.sort = .set
        · cases o with
          | setValue x =>
            cases hk : keySetCodes x [] <;>
              simp [integerAs, observeAs, Term.interpret, hi, ho, Observation.measure, Measure.input,
                Observation.sort, hk]
          | _ => simp [Observation.sort] at ho
        · have hnone : o.measure .setSize = none :=
            Observation.measure_eq_none_of_sort_ne ho
          have hObsT : observeAs ι η Measure.setSize.input t = Observation.default .set := by
            simp [observeAs, hi, ho, Measure.input]
          have hDef : Observation.measure .setSize (Observation.default .set) =
              some (.integer 0) := by
              simp [Observation.measure, Observation.default, keySetCodes]
          rw [hObsT]
          simp [integerAs, observeAs, Term.interpret, hi, hnone, hDef, Observation.sort]
    | characterCode =>
      cases hi : t.interpret ι η with
      | none => simp [integerAs, observeAs, Term.interpret, hi, Observation.measure, Measure.input,
          Observation.default]
      | some o =>
        by_cases ho : o.sort = .character
        · cases o with
          | character x =>
            simp [integerAs, observeAs, Term.interpret, hi, ho, Observation.measure, Measure.input,
              Observation.sort]
          | _ => simp [Observation.sort] at ho
        · have hnone : o.measure .characterCode = none :=
            Observation.measure_eq_none_of_sort_ne ho
          have hObsT : observeAs ι η Measure.characterCode.input t = Observation.default .character := by
            simp [observeAs, hi, ho, Measure.input]
          have hDef : Observation.measure .characterCode (Observation.default .character) =
              some (.integer 0) := rfl
          rw [hObsT]
          simp [integerAs, observeAs, Term.interpret, hi, hnone, hDef, Observation.sort]
  rw [key t, key u, h]

theorem observeAs_field_dataValue {η : ObservationEnvModel} {s : «Sort»} {r : FieldRef}
    {c : ConName} {xs : List (Option Term)} {a : Term}
    (hc : c = r.constructor) (hi : xs[r.position]? = some (some a)) (hs : s = r.result) :
    observeAs ι η s (.field r (.dataValue c xs)) = observeAs ι η s a := by
  cases ha : a.interpret ι η with
  | none =>
    have h1 : (Term.field r (.dataValue c xs)).interpret ι η =
        some (Observation.default r.result) := by
      rw [Term.interpret_constructed_field_eq hc hi, ha]
    subst hs
    simp [observeAs, h1, ha, Observation.default_sort]
  | some x =>
    by_cases hx : x.sort = r.result
    · have h1 : (Term.field r (.dataValue c xs)).interpret ι η = some x := by
        rw [Term.interpret_constructed_field_eq hc hi, ha]
        simp [hx]
      simp [observeAs, h1, ha, hx, hs]
    · have h1 : (Term.field r (.dataValue c xs)).interpret ι η =
          some (Observation.default r.result) := by
        rw [Term.interpret_constructed_field_eq hc hi, ha]
        simp [hx]
      simp [observeAs, h1, ha, hx, hs, Observation.default_sort]

theorem observeAs_wrap_other {η : ObservationEnvModel} {t : Term}
    (hf : ∀ r t', t ≠ .field r t') (hd : ∀ c xs, t ≠ .dataValue c xs)
    {rs : List FieldRef} (hne : rs ≠ []) :
    observeAs ι η (fieldPathLastResult rs) (fieldPathWrap rs t) =
      projPathObs rs (dataSeeG ι η t) := by
  have hv_t : dataSeeView ι η [] t = none := by
    cases t with
    | field r' t' => exact absurd rfl (hf r' t')
    | dataValue c xs => exact absurd rfl (hd c xs)
    | _ => rfl
  have hG : dataSeeG ι η t = normalizeData (t.interpret ι η) := by
    simp [dataSeeG, dataViewG, hv_t]
  have hL : (fieldPathWrap rs t).interpret ι η = projectPath rs (t.interpret ι η) := by
    rw [interpret_wrap, interpretPath_other hf hd]
  cases ht : t.interpret ι η with
  | none =>
    have e1 : observeAs ι η (fieldPathLastResult rs) (fieldPathWrap rs t) =
        Observation.default (fieldPathLastResult rs) := by
      simp [observeAs, hL, ht, projectPath_none_default hne, Observation.default_sort]
    have e2 : projPathObs rs (dataSeeG ι η t) =
        Observation.default (fieldPathLastResult rs) := by
      rw [hG, ht]
      simp [normalizeData, projPathObs_default hne]
    rw [e1, e2]
  | some x =>
    have hys : (projPathObs rs x).sort = fieldPathLastResult rs :=
      projPathObs_sort hne x
    have e1 : observeAs ι η (fieldPathLastResult rs) (fieldPathWrap rs t) =
        projPathObs rs x := by
      unfold observeAs
      rw [hL, ht, projectPath_some_projPathObs]
      simp [hys]
    rw [e1, hG, ht, projPathObs_normalize hne]

theorem observeAs_fieldPathWrap_general {η : ObservationEnvModel} {rs : List FieldRef}
    (hne : rs ≠ []) (hlast : fieldPathLastResult rs ≠ .data) {t : Term} :
    observeAs ι η (fieldPathLastResult rs) (fieldPathWrap rs t) =
      projPathObs rs (dataSeeG ι η t) := by
  generalize hn : sizeOf t = n
  induction n using Nat.strongRecOn generalizing rs t with
  | ind n ih =>
    cases t with
    | field r' t' =>
      cases rs with
      | nil => exact absurd rfl hne
      | cons r rs_tail =>
        have hih : observeAs ι η (fieldPathLastResult (r' :: r :: rs_tail))
            (fieldPathWrap (r' :: r :: rs_tail) t') =
            projPathObs (r' :: r :: rs_tail) (dataSeeG ι η t') :=
          ih (sizeOf t') (by simp at hn; omega) (rs := r' :: r :: rs_tail) (by simp) hlast rfl
        have h2 : dataSeeG ι η (.field r' t') =
            normalizeData (some ((dataSeeG ι η t').projectField r')) :=
          dataSeeG_fieldPathWrap_general (rs := [r']) (t := t')
        rw [show observeAs ι η (fieldPathLastResult (r :: rs_tail))
            (fieldPathWrap (r :: rs_tail) (.field r' t')) =
            projPathObs (r' :: r :: rs_tail) (dataSeeG ι η t') from hih, h2,
          projPathObs_normalize (by simp : (r :: rs_tail) ≠ [])]
        simp only [projPathObs]
    | dataValue c xs =>
      cases rs with
      | nil => exact absurd rfl hne
      | cons r rs' =>
        rw [dataSeeG_dataValue]
        by_cases hc : c = r.constructor
        · subst hc
          cases hslot : xs[r.position]? with
          | none =>
            have hnone : ∀ a, xs[r.position]? ≠ some (some a) := by
              intro a ha; simp [hslot] at ha
            have e1 : observeAs ι η (fieldPathLastResult (r :: rs'))
                (fieldPathWrap (r :: rs') (.dataValue r.constructor xs)) =
                Observation.default (fieldPathLastResult (r :: rs')) := by
              have h1 : (fieldPathWrap (r :: rs') (.dataValue r.constructor xs)).interpret ι η =
                  some (Observation.default (fieldPathLastResult (r :: rs'))) := by
                rw [interpret_wrap]
                simp [interpretPath, interpretPathSlot_eq_none hnone]
              simp [observeAs, h1, Observation.default_sort]
            have e2 : projPathObs (r :: rs')
                (Observation.dataValue r.constructor (dataViewSlots ι η xs)) =
                Observation.default (fieldPathLastResult (r :: rs')) := by
              cases rs' with
              | nil =>
                simp [projPathObs, Observation.projectField, dataViewSlots_lookup, hslot,
                  fieldPathLastResult]
              | cons r2 rs2 =>
                have hproj1 : (Observation.dataValue r.constructor
                    (dataViewSlots ι η xs)).projectField r =
                    Observation.default r.result := by
                  simp [Observation.projectField, dataViewSlots_lookup, Option.map_none, hslot]
                have step1 : projPathObs (r :: r2 :: rs2)
                      (Observation.dataValue r.constructor (dataViewSlots ι η xs)) =
                    projPathObs (r2 :: rs2) (Observation.default r.result) := by
                  show projPathObs (r2 :: rs2)
                    ((Observation.dataValue r.constructor (dataViewSlots ι η xs)).projectField r) = _
                  rw [hproj1]
                rw [step1, projPathObs_default (by simp : (r2 :: rs2) ≠ [])]
                rfl
            rw [e1, e2]
          | some slot =>
            cases slot with
            | none =>
              have hnone : ∀ a, xs[r.position]? ≠ some (some a) := by
                intro a ha; simp [hslot] at ha
              have e1 : observeAs ι η (fieldPathLastResult (r :: rs'))
                  (fieldPathWrap (r :: rs') (.dataValue r.constructor xs)) =
                  Observation.default (fieldPathLastResult (r :: rs')) := by
                have h1 : (fieldPathWrap (r :: rs') (.dataValue r.constructor xs)).interpret ι η =
                    some (Observation.default (fieldPathLastResult (r :: rs'))) := by
                  rw [interpret_wrap]
                  simp [interpretPath, interpretPathSlot_eq_none hnone]
                simp [observeAs, h1, Observation.default_sort]
              have e2 : projPathObs (r :: rs')
                  (Observation.dataValue r.constructor (dataViewSlots ι η xs)) =
                  Observation.default (fieldPathLastResult (r :: rs')) := by
                cases rs' with
                | nil =>
                  simp [projPathObs, Observation.projectField, dataViewSlots_lookup, hslot,
                    fieldPathLastResult]
                | cons r2 rs2 =>
                  have hproj1 : (Observation.dataValue r.constructor
                      (dataViewSlots ι η xs)).projectField r =
                      Observation.default r.result := by
                    simp [Observation.projectField, dataViewSlots_lookup, Option.map_some,
                      hslot]
                  have step1 : projPathObs (r :: r2 :: rs2)
                        (Observation.dataValue r.constructor (dataViewSlots ι η xs)) =
                      projPathObs (r2 :: rs2) (Observation.default r.result) := by
                    show projPathObs (r2 :: rs2)
                      ((Observation.dataValue r.constructor (dataViewSlots ι η xs)).projectField r) = _
                    rw [hproj1]
                  rw [step1, projPathObs_default (by simp : (r2 :: rs2) ≠ [])]
                  rfl
              rw [e1, e2]
            | some a =>
              have hlt := List.sizeOf_lt_of_mem (List.mem_of_getElem? hslot)
              have hentry : (dataViewSlots ι η xs)[r.position]? = some (dataViewG ι η a) := by
                simp [dataViewSlots_lookup, hslot]
              cases rs' with
              | nil =>
                cases ha : a.interpret ι η with
                | none =>
                  have hvna : dataSeeView ι η [] a = none := by
                    cases hvna' : dataSeeView ι η [] a with
                    | none => rfl
                    | some oa =>
                      obtain ⟨x0, hx0, -⟩ := interpretPath_some_of_dataSeeView_some (ι := ι) hvna'
                      rw [interpretPath_nil, ha] at hx0
                      cases hx0
                  have hGa : dataViewG ι η a = none := by simp [dataViewG, hvna, ha]
                  have e1 : (Term.field r (.dataValue r.constructor xs)).interpret ι η =
                      some (Observation.default r.result) := by
                    rw [Term.interpret_constructed_field_eq rfl hslot, ha]
                  have e2 : (Observation.dataValue r.constructor
                      (dataViewSlots ι η xs)).projectField r =
                      Observation.default r.result := by
                    simp [Observation.projectField, hentry, hGa]
                  show observeAs ι η r.result (.field r (.dataValue r.constructor xs)) =
                    (Observation.dataValue r.constructor (dataViewSlots ι η xs)).projectField r
                  simp [observeAs, e1, e2, Observation.default_sort]
                | some y =>
                  by_cases hy : y.sort = r.result
                  · have hvna : dataSeeView ι η [] a = none := by
                      cases hvna' : dataSeeView ι η [] a with
                      | none => rfl
                      | some oa =>
                        have hydata : y.sort = .data :=
                          interpret_sort_data_of_dataSeeView_some hvna' ha
                        have hlast' : r.result ≠ .data := hlast
                        exact absurd (hydata.symm.trans hy) (fun h => hlast' h.symm)
                    have hGa : dataViewG ι η a = some y := by simp [dataViewG, hvna, ha]
                    have e1 : (Term.field r (.dataValue r.constructor xs)).interpret ι η =
                        some y := by
                      have hslot' : interpretPathSlot ι η [r] xs r.position =
                          some (interpretPath ι η [] a) :=
                        interpretPathSlot_lookup_cons_of_sort_eq hslot ha hy
                      simp [Term.interpret, interpretPath, hslot', ha, interpretPath_nil]
                    have e2 : (Observation.dataValue r.constructor
                        (dataViewSlots ι η xs)).projectField r = y := by
                      simp [Observation.projectField, hentry, hGa, hy]
                    show observeAs ι η r.result (.field r (.dataValue r.constructor xs)) =
                      (Observation.dataValue r.constructor (dataViewSlots ι η xs)).projectField r
                    simp [observeAs, e1, e2, hy]
                  · have e1 : (Term.field r (.dataValue r.constructor xs)).interpret ι η =
                        some (Observation.default r.result) := by
                      have hslot' : interpretPathSlot ι η [r] xs r.position =
                          some (some (Observation.default (fieldPathLastResult [r]))) :=
                        interpretPathSlot_lookup_cons_of_sort_ne hslot ha hy
                      simp [Term.interpret, interpretPath, hslot', fieldPathLastResult]
                    cases hvna : dataSeeView ι η [] a with
                    | some oa =>
                      have hoas : oa.sort = .data :=
                        (dataSeeView_some_sort_and_result (ι := ι) hvna).1
                      have hGa : dataViewG ι η a = some oa := by simp [dataViewG, hvna]
                      have hydata : y.sort = .data :=
                        interpret_sort_data_of_dataSeeView_some hvna ha
                      have hne : oa.sort ≠ r.result :=
                        fun h => hy (hydata.trans (hoas.symm.trans h))
                      have e2 : (Observation.dataValue r.constructor
                          (dataViewSlots ι η xs)).projectField r =
                          Observation.default r.result := by
                        simp [Observation.projectField, hentry, hGa, hne]
                      show observeAs ι η r.result (.field r (.dataValue r.constructor xs)) =
                        (Observation.dataValue r.constructor
                          (dataViewSlots ι η xs)).projectField r
                      simp [observeAs, e1, e2, Observation.default_sort]
                    | none =>
                      have hGa : dataViewG ι η a = some y := by simp [dataViewG, hvna, ha]
                      have e2 : (Observation.dataValue r.constructor
                          (dataViewSlots ι η xs)).projectField r =
                          Observation.default r.result := by
                        simp [Observation.projectField, hentry, hGa, hy]
                      show observeAs ι η r.result (.field r (.dataValue r.constructor xs)) =
                        (Observation.dataValue r.constructor
                          (dataViewSlots ι η xs)).projectField r
                      simp [observeAs, e1, e2, Observation.default_sort]
              | cons r2 rs2 =>
                have hIHa : observeAs ι η (fieldPathLastResult (r2 :: rs2))
                    (fieldPathWrap (r2 :: rs2) a) =
                    projPathObs (r2 :: rs2) (dataSeeG ι η a) :=
                  ih (sizeOf a) (by simp at hlt hn; omega) (rs := r2 :: rs2) (by simp) hlast rfl
                cases hview' : dataSeeView ι η (r2 :: rs2) a with
                | some o =>
                  have hos : o.sort = .data :=
                    (dataSeeView_some_sort_and_result (ι := ι) hview').1
                  by_cases hs : o.sort = r.result
                  · have hrdata : r.result = .data := hs.symm.trans hos
                    have hL : observeAs ι η (fieldPathLastResult (r :: r2 :: rs2))
                        (fieldPathWrap (r :: r2 :: rs2) (.dataValue r.constructor xs)) =
                        projPathObs (r2 :: rs2) (dataSeeG ι η a) := by
                      have e1 : (fieldPathWrap (r :: r2 :: rs2)
                          (.dataValue r.constructor xs)).interpret ι η =
                          (fieldPathWrap (r2 :: rs2) a).interpret ι η := by
                        rw [interpret_wrap, interpret_wrap]
                        have haint_sort : ∀ y, a.interpret ι η = some y →
                            y.sort = r.result := by
                          intro y hy
                          have hys : y.sort = .data :=
                            interpret_sort_data_of_dataSeeView_some hview' hy
                          exact (hys.trans hos.symm).trans hs
                        cases ha : a.interpret ι η with
                        | none =>
                          obtain ⟨oa, hoa⟩ := dataSeeView_prefix_some (ι := ι) (rs₀ := []) hview'
                          obtain ⟨x0, hx0, -⟩ :=
                            interpretPath_some_of_dataSeeView_some (ι := ι) hoa
                          rw [interpretPath_nil, ha] at hx0
                          cases hx0
                        | some y =>
                          have hy := haint_sort y ha
                          have hslot' : interpretPathSlot ι η (r :: r2 :: rs2)
                              xs r.position =
                              some (interpretPath ι η (r2 :: rs2) a) :=
                            interpretPathSlot_lookup_cons_of_sort_eq hslot ha hy
                          simp [interpretPath, hslot']
                      have e2 : observeAs ι η (fieldPathLastResult (r :: r2 :: rs2))
                          (fieldPathWrap (r :: r2 :: rs2) (.dataValue r.constructor xs)) =
                          observeAs ι η (fieldPathLastResult (r2 :: rs2))
                            (fieldPathWrap (r2 :: rs2) a) := by
                        show observeAs ι η (fieldPathLastResult (r2 :: rs2))
                          (fieldPathWrap (r :: r2 :: rs2) (.dataValue r.constructor xs)) = _
                        simp only [observeAs, e1]
                      rw [e2, hIHa]
                    obtain ⟨oa, hoa⟩ := dataSeeView_prefix_some (ι := ι) (rs₀ := []) hview'
                    have hoas : oa.sort = .data :=
                      (dataSeeView_some_sort_and_result (ι := ι) hoa).1
                    have hGa : dataViewG ι η a = some oa := by simp [dataViewG, hoa]
                    have hG_a : dataSeeG ι η a = oa := by
                      simp [dataSeeG, hGa, normalizeData, Observation.atSort, hoas]
                    have hproj1 : (Observation.dataValue r.constructor
                        (dataViewSlots ι η xs)).projectField r = oa := by
                      simp [Observation.projectField, hentry, hGa, hoas, hrdata]
                    have hproj : projPathObs (r :: r2 :: rs2)
                        (Observation.dataValue r.constructor (dataViewSlots ι η xs)) =
                        projPathObs (r2 :: rs2) oa := by
                      simp only [projPathObs, hproj1]
                    rw [hL, hproj, ← hG_a]
                  · have hrne : r.result ≠ .data := fun h => hs (hos.trans h.symm)
                    have hrne' : (.data : «Sort») ≠ r.result := fun h => hrne h.symm
                    have hL : observeAs ι η (fieldPathLastResult (r :: r2 :: rs2))
                        (fieldPathWrap (r :: r2 :: rs2) (.dataValue r.constructor xs)) =
                        Observation.default (fieldPathLastResult (r :: r2 :: rs2)) := by
                      have e1 : (fieldPathWrap (r :: r2 :: rs2)
                          (.dataValue r.constructor xs)).interpret ι η =
                          some (Observation.default
                            (fieldPathLastResult (r :: r2 :: rs2))) := by
                        rw [interpret_wrap]
                        cases ha : a.interpret ι η with
                        | none =>
                          obtain ⟨oa, hoa⟩ := dataSeeView_prefix_some (ι := ι) (rs₀ := []) hview'
                          obtain ⟨x0, hx0, -⟩ :=
                            interpretPath_some_of_dataSeeView_some (ι := ι) hoa
                          rw [interpretPath_nil, ha] at hx0
                          cases hx0
                        | some y =>
                          have hydata : y.sort = .data :=
                            interpret_sort_data_of_dataSeeView_some hview' ha
                          have hyne : y.sort ≠ r.result :=
                            fun h => hs (hos.trans (hydata.symm.trans h))
                          have hslot' : interpretPathSlot ι η (r :: r2 :: rs2)
                              xs r.position =
                              some (some (Observation.default
                                (fieldPathLastResult (r :: r2 :: rs2)))) :=
                            interpretPathSlot_lookup_cons_of_sort_ne hslot ha hyne
                          simp [interpretPath, hslot']
                      simp [observeAs, e1, Observation.default_sort]
                    obtain ⟨oa, hoa⟩ := dataSeeView_prefix_some (ι := ι) (rs₀ := []) hview'
                    have hoas : oa.sort = .data :=
                      (dataSeeView_some_sort_and_result (ι := ι) hoa).1
                    have hGa : dataViewG ι η a = some oa := by simp [dataViewG, hoa]
                    have hproj1 : (Observation.dataValue r.constructor
                        (dataViewSlots ι η xs)).projectField r =
                        Observation.default r.result := by
                      simp [Observation.projectField, hentry, hGa, hoas, hrne']
                    have hproj : projPathObs (r :: r2 :: rs2)
                        (Observation.dataValue r.constructor (dataViewSlots ι η xs)) =
                        Observation.default (fieldPathLastResult (r :: r2 :: rs2)) := by
                      have step1 : projPathObs (r :: r2 :: rs2)
                          (Observation.dataValue r.constructor (dataViewSlots ι η xs)) =
                          projPathObs (r2 :: rs2) (Observation.default r.result) := by
                        show projPathObs (r2 :: rs2)
                          ((Observation.dataValue r.constructor
                            (dataViewSlots ι η xs)).projectField r) = _
                        rw [hproj1]
                      rw [step1, projPathObs_default (by simp : (r2 :: rs2) ≠ [])]
                      rfl
                    rw [hL, hproj]
                | none =>
                  cases ha : a.interpret ι η with
                  | none =>
                    have hvna : dataSeeView ι η [] a = none := by
                      cases hvna' : dataSeeView ι η [] a with
                      | none => rfl
                      | some oa =>
                        obtain ⟨x0, hx0, -⟩ :=
                          interpretPath_some_of_dataSeeView_some (ι := ι) hvna'
                        rw [interpretPath_nil, ha] at hx0
                        cases hx0
                    have hGa : dataViewG ι η a = none := by simp [dataViewG, hvna, ha]
                    have hG_a : dataSeeG ι η a = Observation.default .data := by
                      simp [dataSeeG, hGa, normalizeData]
                    have hproj1 : (Observation.dataValue r.constructor
                        (dataViewSlots ι η xs)).projectField r =
                        Observation.default r.result := by
                      simp [Observation.projectField, hentry, hGa]
                    have hproj : projPathObs (r :: r2 :: rs2)
                        (Observation.dataValue r.constructor (dataViewSlots ι η xs)) =
                        Observation.default (fieldPathLastResult (r :: r2 :: rs2)) := by
                      have step1 : projPathObs (r :: r2 :: rs2)
                          (Observation.dataValue r.constructor (dataViewSlots ι η xs)) =
                          projPathObs (r2 :: rs2) (Observation.default r.result) := by
                        show projPathObs (r2 :: rs2)
                          ((Observation.dataValue r.constructor
                            (dataViewSlots ι η xs)).projectField r) = _
                        rw [hproj1]
                      rw [step1, projPathObs_default (by simp : (r2 :: rs2) ≠ [])]
                      rfl
                    have hL : observeAs ι η (fieldPathLastResult (r :: r2 :: rs2))
                        (fieldPathWrap (r :: r2 :: rs2) (.dataValue r.constructor xs)) =
                        Observation.default (fieldPathLastResult (r :: r2 :: rs2)) := by
                      have e1 : (fieldPathWrap (r :: r2 :: rs2)
                          (.dataValue r.constructor xs)).interpret ι η =
                          (fieldPathWrap (r2 :: rs2) a).interpret ι η := by
                        rw [interpret_wrap, interpret_wrap]
                        have hslot' : interpretPathSlot ι η (r :: r2 :: rs2)
                            xs r.position =
                            some (interpretPath ι η (r2 :: rs2) a) :=
                          interpretPathSlot_lookup_cons_none_of_ne hslot ha (by simp)
                        simp [interpretPath, hslot']
                      have e2 : observeAs ι η (fieldPathLastResult (r :: r2 :: rs2))
                          (fieldPathWrap (r :: r2 :: rs2) (.dataValue r.constructor xs)) =
                          observeAs ι η (fieldPathLastResult (r2 :: rs2))
                            (fieldPathWrap (r2 :: rs2) a) := by
                        show observeAs ι η (fieldPathLastResult (r2 :: rs2))
                          (fieldPathWrap (r :: r2 :: rs2) (.dataValue r.constructor xs)) = _
                        simp only [observeAs, e1]
                      rw [e2, hIHa, hG_a, projPathObs_default (by simp : (r2 :: rs2) ≠ [])]
                      rfl
                    rw [hL, hproj]
                  | some y =>
                    by_cases hy : y.sort = r.result
                    · have hL : observeAs ι η (fieldPathLastResult (r :: r2 :: rs2))
                          (fieldPathWrap (r :: r2 :: rs2) (.dataValue r.constructor xs)) =
                          projPathObs (r2 :: rs2) (dataSeeG ι η a) := by
                        have e1 : (fieldPathWrap (r :: r2 :: rs2)
                            (.dataValue r.constructor xs)).interpret ι η =
                            (fieldPathWrap (r2 :: rs2) a).interpret ι η := by
                          rw [interpret_wrap, interpret_wrap]
                          have hslot' : interpretPathSlot ι η (r :: r2 :: rs2)
                              xs r.position =
                              some (interpretPath ι η (r2 :: rs2) a) :=
                            interpretPathSlot_lookup_cons_of_sort_eq hslot ha hy
                          simp [interpretPath, hslot']
                        have e2 : observeAs ι η (fieldPathLastResult (r :: r2 :: rs2))
                            (fieldPathWrap (r :: r2 :: rs2) (.dataValue r.constructor xs)) =
                            observeAs ι η (fieldPathLastResult (r2 :: rs2))
                              (fieldPathWrap (r2 :: rs2) a) := by
                          show observeAs ι η (fieldPathLastResult (r2 :: rs2))
                            (fieldPathWrap (r :: r2 :: rs2) (.dataValue r.constructor xs)) = _
                          simp only [observeAs, e1]
                        rw [e2, hIHa]
                      cases hvna : dataSeeView ι η [] a with
                      | some oa =>
                        have hoas : oa.sort = .data :=
                          (dataSeeView_some_sort_and_result (ι := ι) hvna).1
                        have hGa : dataViewG ι η a = some oa := by simp [dataViewG, hvna]
                        have hG_a : dataSeeG ι η a = oa := by
                          simp [dataSeeG, hGa, normalizeData, Observation.atSort, hoas]
                        have hydata : y.sort = .data :=
                          interpret_sort_data_of_dataSeeView_some hvna ha
                        have hrdata : r.result = .data := hy.symm.trans hydata
                        have hproj1 : (Observation.dataValue r.constructor
                            (dataViewSlots ι η xs)).projectField r = oa := by
                          simp [Observation.projectField, hentry, hGa, hoas, hrdata]
                        have hproj : projPathObs (r :: r2 :: rs2)
                            (Observation.dataValue r.constructor (dataViewSlots ι η xs)) =
                            projPathObs (r2 :: rs2) oa := by
                          simp only [projPathObs, hproj1]
                        rw [hL, hproj, ← hG_a]
                      | none =>
                        have hGa : dataViewG ι η a = some y := by simp [dataViewG, hvna, ha]
                        have hG_a : dataSeeG ι η a = normalizeData (some y) := by
                          simp [dataSeeG, hGa]
                        have hproj1 : (Observation.dataValue r.constructor
                            (dataViewSlots ι η xs)).projectField r = y := by
                          simp [Observation.projectField, hentry, hGa, hy]
                        have hproj : projPathObs (r :: r2 :: rs2)
                            (Observation.dataValue r.constructor (dataViewSlots ι η xs)) =
                            projPathObs (r2 :: rs2) y := by
                          simp only [projPathObs, hproj1]
                        rw [hL, hproj, hG_a, projPathObs_normalize (by simp : (r2 :: rs2) ≠ [])]
                    · have hL : observeAs ι η (fieldPathLastResult (r :: r2 :: rs2))
                          (fieldPathWrap (r :: r2 :: rs2) (.dataValue r.constructor xs)) =
                          Observation.default (fieldPathLastResult (r :: r2 :: rs2)) := by
                        have e1 : (fieldPathWrap (r :: r2 :: rs2)
                            (.dataValue r.constructor xs)).interpret ι η =
                            some (Observation.default
                              (fieldPathLastResult (r :: r2 :: rs2))) := by
                          rw [interpret_wrap]
                          have hslot' : interpretPathSlot ι η (r :: r2 :: rs2)
                              xs r.position =
                              some (some (Observation.default
                                (fieldPathLastResult (r :: r2 :: rs2)))) :=
                            interpretPathSlot_lookup_cons_of_sort_ne hslot ha hy
                          simp [interpretPath, hslot']
                        simp [observeAs, e1, Observation.default_sort]
                      cases hvna : dataSeeView ι η [] a with
                      | some oa =>
                        have hoas : oa.sort = .data :=
                          (dataSeeView_some_sort_and_result (ι := ι) hvna).1
                        have hGa : dataViewG ι η a = some oa := by simp [dataViewG, hvna]
                        have hydata : y.sort = .data :=
                          interpret_sort_data_of_dataSeeView_some hvna ha
                        have hne : oa.sort ≠ r.result :=
                          fun h => hy (hydata.trans (hoas.symm.trans h))
                        have hproj1 : (Observation.dataValue r.constructor
                            (dataViewSlots ι η xs)).projectField r =
                            Observation.default r.result := by
                          simp [Observation.projectField, hentry, hGa, hne]
                        have hproj : projPathObs (r :: r2 :: rs2)
                            (Observation.dataValue r.constructor (dataViewSlots ι η xs)) =
                            Observation.default (fieldPathLastResult (r :: r2 :: rs2)) := by
                          have step1 : projPathObs (r :: r2 :: rs2)
                              (Observation.dataValue r.constructor (dataViewSlots ι η xs)) =
                              projPathObs (r2 :: rs2) (Observation.default r.result) := by
                            show projPathObs (r2 :: rs2)
                              ((Observation.dataValue r.constructor
                                (dataViewSlots ι η xs)).projectField r) = _
                            rw [hproj1]
                          rw [step1, projPathObs_default (by simp : (r2 :: rs2) ≠ [])]
                          rfl
                        rw [hL, hproj]
                      | none =>
                        have hGa : dataViewG ι η a = some y := by simp [dataViewG, hvna, ha]
                        have hproj1 : (Observation.dataValue r.constructor
                            (dataViewSlots ι η xs)).projectField r =
                            Observation.default r.result := by
                          simp [Observation.projectField, hentry, hGa, hy]
                        have hproj : projPathObs (r :: r2 :: rs2)
                            (Observation.dataValue r.constructor (dataViewSlots ι η xs)) =
                            Observation.default (fieldPathLastResult (r :: r2 :: rs2)) := by
                          have step1 : projPathObs (r :: r2 :: rs2)
                              (Observation.dataValue r.constructor (dataViewSlots ι η xs)) =
                              projPathObs (r2 :: rs2) (Observation.default r.result) := by
                            show projPathObs (r2 :: rs2)
                              ((Observation.dataValue r.constructor
                                (dataViewSlots ι η xs)).projectField r) = _
                            rw [hproj1]
                          rw [step1, projPathObs_default (by simp : (r2 :: rs2) ≠ [])]
                          rfl
                        rw [hL, hproj]
        · have e1 : observeAs ι η (fieldPathLastResult (r :: rs'))
              (fieldPathWrap (r :: rs') (.dataValue c xs)) =
              Observation.default (fieldPathLastResult (r :: rs')) := by
            have h1 : (fieldPathWrap (r :: rs') (.dataValue c xs)).interpret ι η =
                some (Observation.default (fieldPathLastResult (r :: rs'))) := by
              rw [interpret_wrap]
              simp [interpretPath, hc]
            simp [observeAs, h1, Observation.default_sort]
          have e2 : projPathObs (r :: rs')
              (Observation.dataValue c (dataViewSlots ι η xs)) =
              Observation.default (fieldPathLastResult (r :: rs')) := by
            cases rs' with
            | nil =>
              simp [projPathObs, Observation.projectField, hc, fieldPathLastResult]
            | cons r2 rs2 =>
              have hproj1 : (Observation.dataValue c (dataViewSlots ι η xs)).projectField r =
                  Observation.default r.result := by
                simp [Observation.projectField, hc]
              have step1 : projPathObs (r :: r2 :: rs2)
                    (Observation.dataValue c (dataViewSlots ι η xs)) =
                  projPathObs (r2 :: rs2) (Observation.default r.result) := by
                show projPathObs (r2 :: rs2)
                  ((Observation.dataValue c (dataViewSlots ι η xs)).projectField r) = _
                rw [hproj1]
              rw [step1, projPathObs_default (by simp : (r2 :: rs2) ≠ [])]
              rfl
          rw [e1, e2]
    | _ =>
      exact observeAs_wrap_other (by intro r' t' heq; cases heq)
        (by intro c xs heq; cases heq) hne

/-- O2: 結果の sort が `data` でない欄の射影は、深い見方だけで決まる。 -/
theorem observeAs_field_result {η : ObservationEnvModel} {r : FieldRef} {t : Term}
    (hr : r.result ≠ .data) :
    observeAs ι η r.result (.field r t) = (dataSeeG ι η t).projectField r := by
  have h : observeAs ι η (fieldPathLastResult [r]) (fieldPathWrap [r] t) =
      projPathObs [r] (dataSeeG ι η t) :=
    observeAs_fieldPathWrap_general (by simp) (by simpa [fieldPathLastResult] using hr)
  simpa [fieldPathWrap, projPathObs, fieldPathLastResult] using h

end Benitoite.Release.Refinement
