import Benitoite.Release.Refinement.LogicSymbol

/-!
# 篩を消した型と記号の署名の型のずらしと代入

篩を消した型（`ErasedTy`・`ErasedTyList`）、署名の sort の位置（`SortSlot`）、記号の署名（`SymbolSig`）の型変数の
ずらしと代入を定義する。境界の規則は核の型の `shiftTypes`・`typeEnvAt`（`Subst.lean`）と同じである。代入
`substTypeAt c ts` は、番号 `i < c` の型変数をそのまま残し、`c ≤ i < c + ts.length` の型変数を対応する型 `ts[i - c]` を
`c` だけずらした型に替え、`c + ts.length ≤ i` の型変数の番号を `ts.length` だけ減らす。代入する型は篩を消した型で受ける。

`SortSlot` の代入は、代入先の篩を消した型を `ErasedTy.reflectSlot` で読む。`SortSlot` の列だけを受ける形にしないのは、
`.fixed .data` からは data の名前と型引数を戻せず、署名の `resultData` を作れないためである。署名の `resultData` は、
代入の前に持っていればその型引数に代入し、持たずに結果が型変数で、代入先が data なら代入先から新しく作る。

署名の整形式（`SymbolSig.WellFormed`）と型引数の列の長さは、ずらしと代入で保たれる（代入とずらしは、空の型引数の列から
空でない列を作らない）。空の列の代入は型を変えず、番号 `c` から先を `ts.length` だけずらしてから同じ切れ目で `ts` を
代入すると元に戻る（`ErasedTy`・`ErasedTyList`、`SortSlot`、`SymbolSig` の順に示す）。

この層は論理の記号の表（`LogicSymbol.lean`）だけを読み込み、論理の項・述語の型の操作と、`@reflect` の宣言の署名
（`Surface/ReflectDeclarations.lean`）の両方から使う。
-/

namespace Benitoite.Release.Refinement

/-- 篩を消した型の sort の位置（`Ty.reflectSlot` を消した型で読んだもの。`ErasedTy.reflectSlot_erase`）。 -/
def ErasedTy.reflectSlot : ErasedTy → SortSlot
  | .sort s => .fixed s
  | .data _ _ => .fixed .data
  | .list _ => .fixed .list
  | .map _ _ => .fixed .map
  | .set _ => .fixed .set
  | .tvar i => .tvar i
  | .other => .unobserved

/-- 結果の型が data なら、その data の名前と消した型引数（署名の `resultData`）。ほかの型は `none`。 -/
def ErasedTy.reflectResultData : ErasedTy → Option (DataName × ErasedTyList)
  | .data d as => some (d, as)
  | _ => none

mutual
  /-- 篩を消した型の型変数のずらし。番号 `i < c` はそのまま、`c ≤ i` は `k` だけ増やす（`shiftTypes` と同じ）。 -/
  def ErasedTy.shiftTypes (k c : Nat) : ErasedTy → ErasedTy
    | .sort s => .sort s
    | .data d as => .data d (ErasedTyList.shiftTypes k c as)
    | .list a => .list (a.shiftTypes k c)
    | .map a b => .map (a.shiftTypes k c) (b.shiftTypes k c)
    | .set a => .set (a.shiftTypes k c)
    | .tvar i => .tvar (if i < c then i else i + k)
    | .other => .other
  /-- `ErasedTy.shiftTypes` の列の版。 -/
  def ErasedTyList.shiftTypes (k c : Nat) : ErasedTyList → ErasedTyList
    | .nil => .nil
    | .cons a as => .cons (a.shiftTypes k c) (ErasedTyList.shiftTypes k c as)
end

/-- 代入 `substTypeAt c ts` が型変数 `tvar i` に置く型（`typeEnvAt` の型の部分と同じ境界の規則）。 -/
def ErasedTy.typeEnvAt (c : Nat) (ts : List ErasedTy) (i : Nat) : ErasedTy :=
  if i < c then .tvar i
  else if i - c < ts.length then ((ts[i - c]?).getD (.tvar i)).shiftTypes c 0
  else .tvar (i - ts.length)

mutual
  /-- 篩を消した型の型変数に、番号 `c` から先の型引数 `ts` を代入する。 -/
  def ErasedTy.substTypeAt (c : Nat) (ts : List ErasedTy) : ErasedTy → ErasedTy
    | .sort s => .sort s
    | .data d as => .data d (ErasedTyList.substTypeAt c ts as)
    | .list a => .list (a.substTypeAt c ts)
    | .map a b => .map (a.substTypeAt c ts) (b.substTypeAt c ts)
    | .set a => .set (a.substTypeAt c ts)
    | .tvar i => ErasedTy.typeEnvAt c ts i
    | .other => .other
  /-- `ErasedTy.substTypeAt` の列の版。 -/
  def ErasedTyList.substTypeAt (c : Nat) (ts : List ErasedTy) : ErasedTyList → ErasedTyList
    | .nil => .nil
    | .cons a as => .cons (a.substTypeAt c ts) (ErasedTyList.substTypeAt c ts as)
end

/-- sort の位置の型変数のずらし。 -/
def SortSlot.shiftTypes (k c : Nat) (s : SortSlot) : SortSlot :=
  s.mapTVar fun i => .tvar (if i < c then i else i + k)

/-- sort の位置の型変数への代入。型変数の位置は、代入先の篩を消した型の sort の位置（`ErasedTy.reflectSlot`）になる。 -/
def SortSlot.substTypeAt (c : Nat) (ts : List ErasedTy) (s : SortSlot) : SortSlot :=
  s.mapTVar fun i => (ErasedTy.typeEnvAt c ts i).reflectSlot

/-- 署名の `resultData` への代入。代入の前に持っていれば data の型引数に代入する。持たずに結果が型変数なら、
代入先の型が data のときだけ、その名前と型引数を新しく持つ（`ErasedTy.reflectResultData`）。 -/
def SymbolSig.substResultDataAt (c : Nat) (ts : List ErasedTy) (result : SortSlot) :
    Option (DataName × ErasedTyList) → Option (DataName × ErasedTyList)
  | some (d, as) => some (d, ErasedTyList.substTypeAt c ts as)
  | none => match result with
    | .tvar i => (ErasedTy.typeEnvAt c ts i).reflectResultData
    | _ => none

/-- 署名の型変数のずらし。 -/
def SymbolSig.shiftTypes (k c : Nat) (sig : SymbolSig) : SymbolSig :=
  { arguments := sig.arguments.map (SortSlot.shiftTypes k c), result := sig.result.shiftTypes k c,
    resultData := sig.resultData.map fun (d, as) => (d, ErasedTyList.shiftTypes k c as),
    typeArgs := sig.typeArgs.map (SortSlot.shiftTypes k c) }

/-- 署名への型の代入。引数・結果・型引数の sort の位置は位置ごとに代入し、`resultData` は
`SymbolSig.substResultDataAt` で作る。 -/
def SymbolSig.substTypeAt (c : Nat) (ts : List ErasedTy) (sig : SymbolSig) : SymbolSig :=
  { arguments := sig.arguments.map (SortSlot.substTypeAt c ts), result := sig.result.substTypeAt c ts,
    resultData := SymbolSig.substResultDataAt c ts sig.result sig.resultData,
    typeArgs := sig.typeArgs.map (SortSlot.substTypeAt c ts) }

/-! ## sort の位置と `resultData` の可換 -/

/-- 篩を消した型のずらしは、sort の位置のずらしと可換である。 -/
theorem ErasedTy.reflectSlot_shiftTypes (k c : Nat) (e : ErasedTy) :
    (e.shiftTypes k c).reflectSlot = e.reflectSlot.shiftTypes k c := by
  cases e <;> rfl

/-- 篩を消した型への代入は、sort の位置への代入と可換である。 -/
theorem ErasedTy.reflectSlot_substTypeAt (c : Nat) (ts : List ErasedTy) (e : ErasedTy) :
    (e.substTypeAt c ts).reflectSlot = e.reflectSlot.substTypeAt c ts := by
  cases e <;> rfl

/-- 篩を消した型への代入は、`resultData` への代入と可換である。型変数の型が data に替わる場合は、代入先から
`resultData` を新しく作る。 -/
theorem ErasedTy.reflectResultData_substTypeAt (c : Nat) (ts : List ErasedTy) (e : ErasedTy) :
    (e.substTypeAt c ts).reflectResultData =
      SymbolSig.substResultDataAt c ts e.reflectSlot e.reflectResultData := by
  cases e <;> rfl

/-- 篩を消した型のずらしは、`resultData` のずらし（data の型引数だけをずらす）と可換である。 -/
theorem ErasedTy.reflectResultData_shiftTypes (k c : Nat) (e : ErasedTy) :
    (e.shiftTypes k c).reflectResultData =
      e.reflectResultData.map (fun (d, as) => (d, ErasedTyList.shiftTypes k c as)) := by
  cases e <;> rfl


mutual
  /-- 零のずらしは型を変えない。 -/
  theorem ErasedTy.shiftTypes_zero (c : Nat) : (e : ErasedTy) → e.shiftTypes 0 c = e
    | .sort _ => rfl
    | .data d as => by rw [ErasedTy.shiftTypes, ErasedTyList.shiftTypes_zero c as]
    | .list a => by rw [ErasedTy.shiftTypes, ErasedTy.shiftTypes_zero c a]
    | .map a b => by rw [ErasedTy.shiftTypes, ErasedTy.shiftTypes_zero c a, ErasedTy.shiftTypes_zero c b]
    | .set a => by rw [ErasedTy.shiftTypes, ErasedTy.shiftTypes_zero c a]
    | .tvar i => by simp [ErasedTy.shiftTypes]
    | .other => rfl
  theorem ErasedTyList.shiftTypes_zero (c : Nat) : (as : ErasedTyList) → ErasedTyList.shiftTypes 0 c as = as
    | .nil => rfl
    | .cons a as => by rw [ErasedTyList.shiftTypes, ErasedTy.shiftTypes_zero c a, ErasedTyList.shiftTypes_zero c as]
end

/-- 番号が型引数の数より小さい型変数への `c = 0` の代入は、その型引数である。 -/
theorem ErasedTy.typeEnvAt_zero_of_lt {ts : List ErasedTy} {i : Nat} (h : i < ts.length) :
    ErasedTy.typeEnvAt 0 ts i = ts[i] := by
  simp [ErasedTy.typeEnvAt, h, ErasedTy.shiftTypes_zero]

/-! ## 署名の整形式の保存と、型引数の列の長さ -/

/-- 署名の整形式は、型変数のずらしで保たれる。 -/
theorem SymbolSig.WellFormed.shiftTypes {sig : SymbolSig} (h : sig.WellFormed) (k c : Nat) :
    (sig.shiftTypes k c).WellFormed := by
  obtain ⟨a, r, rd, ta⟩ := sig
  unfold SymbolSig.WellFormed at h ⊢
  intro hs
  cases rd with
  | none => simp [SymbolSig.shiftTypes] at hs
  | some p =>
    have hr : r = .fixed .data := h rfl
    subst hr
    rfl

/-- 署名の整形式は、型の代入で保たれる。`resultData` を新しく作るのは、結果が型変数で代入先が data のときだけで、
そのとき結果の位置は `.fixed .data` になる。 -/
theorem SymbolSig.WellFormed.substTypeAt {sig : SymbolSig} (h : sig.WellFormed) (c : Nat) (ts : List ErasedTy) :
    (sig.substTypeAt c ts).WellFormed := by
  obtain ⟨a, r, rd, ta⟩ := sig
  unfold SymbolSig.WellFormed at h ⊢
  intro hs
  cases rd with
  | some p =>
    have hr : r = .fixed .data := h rfl
    subst hr
    rfl
  | none =>
    cases r with
    | fixed s => simp [SymbolSig.substTypeAt, SymbolSig.substResultDataAt] at hs
    | unobserved => simp [SymbolSig.substTypeAt, SymbolSig.substResultDataAt] at hs
    | tvar i =>
      simp only [SymbolSig.substTypeAt, SymbolSig.substResultDataAt] at hs ⊢
      show (ErasedTy.typeEnvAt c ts i).reflectSlot = .fixed .data
      generalize ErasedTy.typeEnvAt c ts i = e at hs ⊢
      cases e <;> simp_all [ErasedTy.reflectResultData, ErasedTy.reflectSlot]

/-- 型の代入は型引数の列の長さを変えない（空の列から空でない列を作らない）。 -/
theorem SymbolSig.substTypeAt_typeArgs_length (c : Nat) (ts : List ErasedTy) (sig : SymbolSig) :
    (sig.substTypeAt c ts).typeArgs.length = sig.typeArgs.length := by
  simp [SymbolSig.substTypeAt]

/-- 型変数のずらしは型引数の列の長さを変えない。 -/
theorem SymbolSig.shiftTypes_typeArgs_length (k c : Nat) (sig : SymbolSig) :
    (sig.shiftTypes k c).typeArgs.length = sig.typeArgs.length := by
  simp [SymbolSig.shiftTypes]

/-- 型引数の列が空の署名は、型の代入の後も空の列を持つ。 -/
theorem SymbolSig.substTypeAt_typeArgs_eq_nil {sig : SymbolSig} (h : sig.typeArgs = []) (c : Nat)
    (ts : List ErasedTy) : (sig.substTypeAt c ts).typeArgs = [] := by
  simp [SymbolSig.substTypeAt, h]

/-- 型引数の列が空の署名は、型変数のずらしの後も空の列を持つ。 -/
theorem SymbolSig.shiftTypes_typeArgs_eq_nil {sig : SymbolSig} (h : sig.typeArgs = []) (k c : Nat) :
    (sig.shiftTypes k c).typeArgs = [] := by
  simp [SymbolSig.shiftTypes, h]

/-! ## 空の代入と、ずらしの取消し -/

/-- 空の列の代入が型変数に置く型は、その型変数である。 -/
theorem ErasedTy.typeEnvAt_nil (c i : Nat) : ErasedTy.typeEnvAt c [] i = .tvar i := by
  unfold ErasedTy.typeEnvAt
  by_cases h : i < c <;> simp [h]

/-- 番号 `c` から先を `ts.length` だけずらした型変数に、同じ切れ目から `ts` を代入すると、元の型変数に戻る。 -/
theorem ErasedTy.typeEnvAt_shift (c : Nat) (ts : List ErasedTy) (i : Nat) :
    ErasedTy.typeEnvAt c ts (if i < c then i else i + ts.length) = .tvar i := by
  unfold ErasedTy.typeEnvAt
  by_cases h : i < c
  · simp [h]
  · have h1 : ¬ i + ts.length < c := by omega
    have h2 : ¬ i + ts.length - c < ts.length := by omega
    simp [h, h1, h2]

mutual
  /-- 空の列の代入は、篩を消した型を変えない。 -/
  theorem ErasedTy.substTypeAt_nil (c : Nat) : (e : ErasedTy) → e.substTypeAt c [] = e
    | .sort _ => rfl
    | .data d as => by rw [ErasedTy.substTypeAt, ErasedTyList.substTypeAt_nil c as]
    | .list a => by rw [ErasedTy.substTypeAt, ErasedTy.substTypeAt_nil c a]
    | .map a b => by rw [ErasedTy.substTypeAt, ErasedTy.substTypeAt_nil c a, ErasedTy.substTypeAt_nil c b]
    | .set a => by rw [ErasedTy.substTypeAt, ErasedTy.substTypeAt_nil c a]
    | .tvar i => by rw [ErasedTy.substTypeAt, ErasedTy.typeEnvAt_nil]
    | .other => rfl
  /-- `ErasedTy.substTypeAt_nil` の列の版。 -/
  theorem ErasedTyList.substTypeAt_nil (c : Nat) :
      (as : ErasedTyList) → ErasedTyList.substTypeAt c [] as = as
    | .nil => rfl
    | .cons a as => by
        rw [ErasedTyList.substTypeAt, ErasedTy.substTypeAt_nil c a, ErasedTyList.substTypeAt_nil c as]
end

mutual
  /-- 番号 `c` から先を `ts.length` だけずらしてから、同じ切れ目から `ts` を代入すると、元の型に戻る。 -/
  theorem ErasedTy.substTypeAt_shiftTypes (c : Nat) (ts : List ErasedTy) :
      (e : ErasedTy) → (e.shiftTypes ts.length c).substTypeAt c ts = e
    | .sort _ => rfl
    | .data d as => by
        rw [ErasedTy.shiftTypes, ErasedTy.substTypeAt, ErasedTyList.substTypeAt_shiftTypes c ts as]
    | .list a => by rw [ErasedTy.shiftTypes, ErasedTy.substTypeAt, ErasedTy.substTypeAt_shiftTypes c ts a]
    | .map a b => by
        rw [ErasedTy.shiftTypes, ErasedTy.substTypeAt, ErasedTy.substTypeAt_shiftTypes c ts a,
          ErasedTy.substTypeAt_shiftTypes c ts b]
    | .set a => by rw [ErasedTy.shiftTypes, ErasedTy.substTypeAt, ErasedTy.substTypeAt_shiftTypes c ts a]
    | .tvar i => by rw [ErasedTy.shiftTypes, ErasedTy.substTypeAt, ErasedTy.typeEnvAt_shift]
    | .other => rfl
  /-- `ErasedTy.substTypeAt_shiftTypes` の列の版。 -/
  theorem ErasedTyList.substTypeAt_shiftTypes (c : Nat) (ts : List ErasedTy) :
      (as : ErasedTyList) → ErasedTyList.substTypeAt c ts (ErasedTyList.shiftTypes ts.length c as) = as
    | .nil => rfl
    | .cons a as => by
        rw [ErasedTyList.shiftTypes, ErasedTyList.substTypeAt, ErasedTy.substTypeAt_shiftTypes c ts a,
          ErasedTyList.substTypeAt_shiftTypes c ts as]
end

/-- 空の列の代入は、sort の位置を変えない。 -/
theorem SortSlot.substTypeAt_nil (c : Nat) (s : SortSlot) : s.substTypeAt c [] = s := by
  cases s with
  | tvar i => show (ErasedTy.typeEnvAt c [] i).reflectSlot = .tvar i; rw [ErasedTy.typeEnvAt_nil]; rfl
  | fixed _ => rfl
  | unobserved => rfl

/-- sort の位置のずらしの取消し。 -/
theorem SortSlot.substTypeAt_shiftTypes (c : Nat) (ts : List ErasedTy) (s : SortSlot) :
    (s.shiftTypes ts.length c).substTypeAt c ts = s := by
  cases s with
  | tvar i =>
    show (ErasedTy.typeEnvAt c ts (if i < c then i else i + ts.length)).reflectSlot = .tvar i
    rw [ErasedTy.typeEnvAt_shift]; rfl
  | fixed _ => rfl
  | unobserved => rfl

/-- 空の列の代入は、署名を変えない。 -/
theorem SymbolSig.substTypeAt_nil (c : Nat) (sig : SymbolSig) : sig.substTypeAt c [] = sig := by
  obtain ⟨a, r, rd, ta⟩ := sig
  simp only [SymbolSig.substTypeAt, SymbolSig.mk.injEq]
  refine ⟨?_, SortSlot.substTypeAt_nil c r, ?_, ?_⟩
  · show List.map (fun s => SortSlot.substTypeAt c [] s) a = a
    simp [SortSlot.substTypeAt_nil]
  · cases rd with
    | some p => obtain ⟨d, as⟩ := p; simp [SymbolSig.substResultDataAt, ErasedTyList.substTypeAt_nil]
    | none =>
      cases r with
      | tvar i =>
        show (ErasedTy.typeEnvAt c [] i).reflectResultData = none
        rw [ErasedTy.typeEnvAt_nil]; rfl
      | fixed _ => rfl
      | unobserved => rfl
  · show List.map (fun s => SortSlot.substTypeAt c [] s) ta = ta
    simp [SortSlot.substTypeAt_nil]

/-- 番号 `c` から先を `ts.length` だけずらした署名に、同じ切れ目から `ts` を代入すると、元の署名に戻る。 -/
theorem SymbolSig.substTypeAt_shiftTypes (c : Nat) (ts : List ErasedTy) (sig : SymbolSig) :
    (sig.shiftTypes ts.length c).substTypeAt c ts = sig := by
  obtain ⟨a, r, rd, ta⟩ := sig
  simp only [SymbolSig.substTypeAt, SymbolSig.shiftTypes, SymbolSig.mk.injEq]
  refine ⟨?_, SortSlot.substTypeAt_shiftTypes c ts r, ?_, ?_⟩
  · simp [List.map_map, Function.comp_def, SortSlot.substTypeAt_shiftTypes]
  · cases rd with
    | some p =>
      obtain ⟨d, as⟩ := p
      simp [SymbolSig.substResultDataAt, ErasedTyList.substTypeAt_shiftTypes]
    | none =>
      cases r with
      | tvar i =>
        show (ErasedTy.typeEnvAt c ts (if i < c then i else i + ts.length)).reflectResultData = none
        rw [ErasedTy.typeEnvAt_shift]; rfl
      | fixed _ => rfl
      | unobserved => rfl
  · simp [List.map_map, Function.comp_def, SortSlot.substTypeAt_shiftTypes]

end Benitoite.Release.Refinement
