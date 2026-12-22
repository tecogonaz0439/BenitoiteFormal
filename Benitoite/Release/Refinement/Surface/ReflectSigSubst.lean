import Benitoite.Release.Refinement.Surface.ReflectDeclarations

/-!
# 篩を消した型と記号の署名の型のずらしと代入

篩を消した型（`ErasedTy`・`ErasedTyList`）、署名の sort の位置（`SortSlot`）、記号の署名（`SymbolSig`）の型変数の
ずらしと代入を定義する。境界の規則は核の型の `shiftTypes`・`typeEnvAt`（`Subst.lean`）と同じである。代入
`substTypeAt c ts` は、番号 `i < c` の型変数をそのまま残し、`c ≤ i < c + ts.length` の型変数を対応する型 `ts[i - c]` を
`c` だけずらした型に替え、`c + ts.length ≤ i` の型変数の番号を `ts.length` だけ減らす。代入する型は篩を消した型で受ける。

`SortSlot` の代入は、代入先の篩を消した型を `ErasedTy.reflectSlot` で読む。`SortSlot` の列だけを受ける形にしないのは、
`.fixed .data` からは data の名前と型引数を戻せず、署名の `resultData` を作れないためである。署名の `resultData` は、
代入の前に持っていればその型引数に代入し、持たずに結果が型変数で、代入先が data なら代入先から新しく作る。

主な結果は、`@reflect` の関数の宣言の署名（`Program.reflectSymbolSig`）に呼出しの型引数を代入した署名が、具体化した
適用の署名（`reflectInstSig`）と等しいこと（`Program.reflectSymbolSig_substTypeAt`）である。宣言の全ての型パラメータを
具体化する `ErasedTy.inst` と、`c = 0` の一般の代入の関係は、`ErasedTy.substTypeAt_of_inst`（`inst` が成功するとき）と
`ErasedTy.inst_eq_substTypeAt`（型変数の番号が型引数の数より小さいとき）で示す。

署名の整形式（`SymbolSig.WellFormed`）と型引数の列の長さは、ずらしと代入で保たれる（代入とずらしは、空の型引数の列から
空でない列を作らない）。空の列の代入は型を変えず、番号 `c` から先を `ts.length` だけずらしてから同じ切れ目で `ts` を
代入すると元に戻る（`ErasedTy`・`ErasedTyList`、`SortSlot`、`SymbolSig` の順に示す）。
-/

namespace Benitoite.Release.Refinement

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

/-! ## ずらしの零と、`ErasedTy.inst` との関係 -/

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

mutual
  /-- 具体化 `inst` が成功するなら、その結果は `c = 0` の代入と等しい（成功は全ての型変数の番号が型引数の数より
  小さいことを含むので、ほかの前提は要らない）。 -/
  theorem ErasedTy.substTypeAt_of_inst {ts : List ErasedTy} :
      (e : ErasedTy) → {e' : ErasedTy} → e.inst ts = some e' → e.substTypeAt 0 ts = e'
    | .sort _, _, h => by simp only [ErasedTy.inst, Option.some.injEq] at h; subst h; rfl
    | .data d as, _, h => by
        simp only [ErasedTy.inst] at h
        cases h1 : ErasedTyList.inst ts as with
        | none => simp [h1] at h
        | some as' =>
            simp only [h1, Option.map_some, Option.some.injEq] at h
            subst h
            rw [ErasedTy.substTypeAt, ErasedTyList.substTypeAt_of_inst as h1]
    | .list a, _, h => by
        simp only [ErasedTy.inst] at h
        cases h1 : a.inst ts with
        | none => simp [h1] at h
        | some a' =>
            simp only [h1, Option.map_some, Option.some.injEq] at h
            subst h
            rw [ErasedTy.substTypeAt, ErasedTy.substTypeAt_of_inst a h1]
    | .map a b, _, h => by
        simp only [ErasedTy.inst] at h
        cases h1 : a.inst ts with
        | none => simp [h1] at h
        | some a' =>
            cases h2 : b.inst ts with
            | none => simp [h1, h2] at h
            | some b' =>
                simp only [h1, h2, Option.bind_some, Option.map_some, Option.some.injEq] at h
                subst h
                rw [ErasedTy.substTypeAt, ErasedTy.substTypeAt_of_inst a h1, ErasedTy.substTypeAt_of_inst b h2]
    | .set a, _, h => by
        simp only [ErasedTy.inst] at h
        cases h1 : a.inst ts with
        | none => simp [h1] at h
        | some a' =>
            simp only [h1, Option.map_some, Option.some.injEq] at h
            subst h
            rw [ErasedTy.substTypeAt, ErasedTy.substTypeAt_of_inst a h1]
    | .tvar i, _, h => by
        simp only [ErasedTy.inst] at h
        have hi : i < ts.length := by
          rcases Nat.lt_or_ge i ts.length with hi | hi
          · exact hi
          · simp [List.getElem?_eq_none hi] at h
        rw [ErasedTy.substTypeAt, ErasedTy.typeEnvAt_zero_of_lt hi]
        rw [List.getElem?_eq_getElem hi, Option.some.injEq] at h
        exact h
    | .other, _, h => by simp only [ErasedTy.inst, Option.some.injEq] at h; subst h; rfl
  theorem ErasedTyList.substTypeAt_of_inst {ts : List ErasedTy} :
      (as : ErasedTyList) → {as' : ErasedTyList} → ErasedTyList.inst ts as = some as' →
        ErasedTyList.substTypeAt 0 ts as = as'
    | .nil, _, h => by simp only [ErasedTyList.inst, Option.some.injEq] at h; subst h; rfl
    | .cons a as, _, h => by
        simp only [ErasedTyList.inst] at h
        cases h1 : a.inst ts with
        | none => simp [h1] at h
        | some a' =>
            cases h2 : ErasedTyList.inst ts as with
            | none => simp [h1, h2] at h
            | some as' =>
                simp only [h1, h2, Option.bind_some, Option.map_some, Option.some.injEq] at h
                subst h
                rw [ErasedTyList.substTypeAt, ErasedTy.substTypeAt_of_inst a h1,
                  ErasedTyList.substTypeAt_of_inst as h2]
end

mutual
  /-- 篩を消した型に現れる型変数の番号が全て `n` より小さいか。 -/
  def ErasedTy.tvarsLt (n : Nat) : ErasedTy → Bool
    | .sort _ | .other => true
    | .data _ as => ErasedTyList.tvarsLt n as
    | .list a | .set a => a.tvarsLt n
    | .map a b => a.tvarsLt n && b.tvarsLt n
    | .tvar i => decide (i < n)
  /-- `ErasedTy.tvarsLt` の列の版。 -/
  def ErasedTyList.tvarsLt (n : Nat) : ErasedTyList → Bool
    | .nil => true
    | .cons a as => a.tvarsLt n && ErasedTyList.tvarsLt n as
end

mutual
  /-- 型変数の番号が全て型引数の数より小さいなら、具体化 `inst` は成功し、結果は `c = 0` の代入である。 -/
  theorem ErasedTy.inst_eq_substTypeAt {ts : List ErasedTy} :
      (e : ErasedTy) → e.tvarsLt ts.length = true → e.inst ts = some (e.substTypeAt 0 ts)
    | .sort _, _ => rfl
    | .data d as, h => by
        simp only [ErasedTy.tvarsLt] at h
        rw [ErasedTy.inst, ErasedTyList.inst_eq_substTypeAt as h]
        rfl
    | .list a, h => by
        simp only [ErasedTy.tvarsLt] at h
        rw [ErasedTy.inst, ErasedTy.inst_eq_substTypeAt a h]
        rfl
    | .map a b, h => by
        simp only [ErasedTy.tvarsLt, Bool.and_eq_true] at h
        rw [ErasedTy.inst, ErasedTy.inst_eq_substTypeAt a h.1, ErasedTy.inst_eq_substTypeAt b h.2]
        rfl
    | .set a, h => by
        simp only [ErasedTy.tvarsLt] at h
        rw [ErasedTy.inst, ErasedTy.inst_eq_substTypeAt a h]
        rfl
    | .tvar i, h => by
        simp only [ErasedTy.tvarsLt, decide_eq_true_eq] at h
        rw [ErasedTy.inst, ErasedTy.substTypeAt, ErasedTy.typeEnvAt_zero_of_lt h, List.getElem?_eq_getElem h]
    | .other, _ => rfl
  theorem ErasedTyList.inst_eq_substTypeAt {ts : List ErasedTy} :
      (as : ErasedTyList) → ErasedTyList.tvarsLt ts.length as = true →
        ErasedTyList.inst ts as = some (ErasedTyList.substTypeAt 0 ts as)
    | .nil, _ => rfl
    | .cons a as, h => by
        simp only [ErasedTyList.tvarsLt, Bool.and_eq_true] at h
        rw [ErasedTyList.inst, ErasedTy.inst_eq_substTypeAt a h.1, ErasedTyList.inst_eq_substTypeAt as h.2]
        rfl
end

/-- 具体化と sort の位置への代入の対応: `inst` が成功するなら、型の sort の位置に `c = 0` の代入をした位置は、
具体化した型の sort の位置である。 -/
theorem ErasedTy.reflectSlot_of_inst {ts : List ErasedTy} {e e' : ErasedTy} (h : e.inst ts = some e') :
    e.reflectSlot.substTypeAt 0 ts = e'.reflectSlot := by
  rw [← ErasedTy.reflectSlot_substTypeAt, ErasedTy.substTypeAt_of_inst e h]

/-- 具体化と `resultData` の更新の対応: `inst` が成功するなら、型の `resultData` に `c = 0` の代入をしたものは、
具体化した型の `resultData` である（型変数の結果が data に替わる場合を含む）。 -/
theorem ErasedTy.substResultDataAt_of_inst {ts : List ErasedTy} {e e' : ErasedTy} (h : e.inst ts = some e') :
    SymbolSig.substResultDataAt 0 ts e.reflectSlot e.reflectResultData = e'.reflectResultData := by
  rw [← ErasedTy.reflectResultData_substTypeAt, ErasedTy.substTypeAt_of_inst e h]

/-- 宣言の型引数の列 `[.tvar 0, …, .tvar (n-1)]` に、長さ `n` の型引数の列 `es` を代入すると、`es` の各型の sort の
位置の列になる。 -/
theorem reflectDeclTypeArgs_substTypeAt (es : List ErasedTy) :
    (Surface.reflectDeclTypeArgs es.length).map (SortSlot.substTypeAt 0 es) = es.map ErasedTy.reflectSlot := by
  apply List.ext_getElem
  · simp [Surface.reflectDeclTypeArgs]
  · intro i h1 h2
    have hi : i < es.length := by simpa using h2
    simp [Surface.reflectDeclTypeArgs, SortSlot.substTypeAt, SortSlot.mapTVar, ErasedTy.typeEnvAt_zero_of_lt hi]

/-- 仮引数の型の列の具体化が成功するなら、仮引数の sort の位置の列に `c = 0` の代入をした列は、具体化した型の
sort の位置の列である。 -/
theorem map_reflectSlot_substTypeAt_of_mapM {es : List ErasedTy} :
    (as : List Ty) → {want : List ErasedTy} → as.mapM (fun (a : Ty) => a.erase.inst es) = some want →
      (as.map Ty.reflectSlot).map (SortSlot.substTypeAt 0 es) = want.map ErasedTy.reflectSlot
  | [], _, h => by
      simp only [List.mapM_nil, pure, Option.some.injEq] at h
      subst h; rfl
  | a :: as, _, h => by
      simp only [List.mapM_cons] at h
      cases h1 : a.erase.inst es with
      | none => simp [h1] at h
      | some a' =>
          cases h2 : as.mapM (fun (a : Ty) => a.erase.inst es) with
          | none => simp [h1, h2] at h
          | some ws =>
              simp only [h1, h2, bind, Option.bind_some, pure, Option.some.injEq] at h
              subst h
              simp only [List.map_cons, ← ErasedTy.reflectSlot_erase a, ErasedTy.reflectSlot_of_inst h1,
                map_reflectSlot_substTypeAt_of_mapM as h2]

/-! ## 署名の型変数の割当との対応 -/

/-- 代入の後の文脈の割当 `ι` から作る、代入の前の文脈の割当。型変数 `i` の sort は、代入が `i` に置く型の sort の
位置を `ι` で読んだものである。記号の適用の意味は変えない。 -/
def SymbolModel.substTypeAt (ι : SymbolModel) (c : Nat) (ts : List ErasedTy) : SymbolModel :=
  { ι with tvarSort := fun i => (ErasedTy.typeEnvAt c ts i).reflectSlot.resolve ι }

/-- `SortSlot.resolve` と型変数の割当の対応: 代入した位置を `ι` で読むことは、代入の前の位置を、代入から作った
割当で読むことと同じである。 -/
theorem SortSlot.resolve_substTypeAt (ι : SymbolModel) (c : Nat) (ts : List ErasedTy) (s : SortSlot) :
    (s.substTypeAt c ts).resolve ι = s.resolve (ι.substTypeAt c ts) := by
  cases s <;> rfl

/-- 型引数の解決の列の対応: 代入した署名の型引数を `ι` で読んだ列は、代入の前の署名の型引数を、代入から作った
割当で読んだ列である（列の長さと順は変わらない）。 -/
theorem SymbolSig.resolvedTypeArgs_substTypeAt (ι : SymbolModel) (c : Nat) (ts : List ErasedTy)
    (sig : SymbolSig) :
    (sig.substTypeAt c ts).resolvedTypeArgs ι = sig.resolvedTypeArgs (ι.substTypeAt c ts) := by
  simp only [SymbolSig.resolvedTypeArgs, SymbolSig.substTypeAt, List.map_map]
  apply List.map_congr_left
  intro s _
  exact SortSlot.resolve_substTypeAt ι c ts s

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

namespace Surface

/-- 宣言の署名と具体化した適用の署名の一致: `@reflect` の関数 `f` の型引数の数が宣言の型パラメータの数に等しく、
仮引数と結果の篩を消した型の具体化が成功するとき、宣言の署名（`Program.reflectSymbolSig`）に呼出しの型引数の
篩を消した型 `es` を代入した署名は、具体化した適用の署名 `reflectInstSig es want res` と、引数・結果・`resultData`・
型引数の全ての欄で等しい。 -/
theorem Program.reflectSymbolSig_substTypeAt {p : Program} {f : FunName} {d : Def} {ts : List Ty}
    {want : List ErasedTy} {res : ErasedTy}
    (hd : p.defs f = some d) (hr : p.isReflectFun f = true) (hn : ts.length = d.tparams.length)
    (hw : d.params.mapM (fun (a : Ty) => a.erase.inst (ts.map Ty.erase)) = some want)
    (hres : d.ret.erase.inst (ts.map Ty.erase) = some res) :
    (p.reflectSymbolSig f).map (SymbolSig.substTypeAt 0 (ts.map Ty.erase)) =
      some (reflectInstSig (ts.map Ty.erase) want res) := by
  have hlen : d.tparams.length = (ts.map Ty.erase).length := by simp [hn]
  simp only [Program.reflectSymbolSig, hd, hr, ite_true, Option.map_some, Option.some.injEq,
    SymbolSig.substTypeAt, reflectInstSig, SymbolSig.mk.injEq]
  refine ⟨map_reflectSlot_substTypeAt_of_mapM d.params hw, ?_, ?_, ?_⟩
  · rw [← ErasedTy.reflectSlot_erase d.ret]
    exact ErasedTy.reflectSlot_of_inst hres
  · rw [← ErasedTy.reflectSlot_erase d.ret]
    exact ErasedTy.substResultDataAt_of_inst hres
  · rw [hlen]
    exact reflectDeclTypeArgs_substTypeAt _

/-- 生成した適用の項の署名は、宣言の署名に呼出しの型引数を代入した署名である: 宣言を `Program.reflectCallSig` で読む
環境で、`ReflectTermEnv.call?` が `@reflect` の関数 `f` の適用の項を作ったなら、その項の署名は、宣言の署名に呼出しの
型引数の篩を消した型を代入した署名と等しい。 -/
theorem Program.reflectSymbolSig_substTypeAt_of_call {p : Program} {E : ReflectTermEnv}
    (hE : E.sigOf = p.reflectCallSig) {f : FunName} {ts : List Ty} {positions : List Nat} {xs : List ReflectValue}
    {g : SymbolRef} {sig : SymbolSig} {args : List (Option Term)} {res : ErasedTy}
    (h : E.call? f ts positions xs = some (some (.app g sig args), res)) :
    (p.reflectSymbolSig f).map (SymbolSig.substTypeAt 0 (ts.map Ty.erase)) = some sig := by
  unfold ReflectTermEnv.call? at h
  rw [hE] at h
  cases hd : p.defs f with
  | none => simp [Program.reflectCallSig, hd] at h
  | some d =>
    cases hr : p.isReflectFun f with
    | false => simp [Program.reflectCallSig, hd, hr] at h
    | true =>
      simp only [Program.reflectCallSig, hd, hr, ite_true, Option.bind_some] at h
      split at h
      next hc =>
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨ordered, _, want, hw, res', hres, h⟩ := h
        split at h
        next =>
          simp only [Option.some.injEq, Prod.mk.injEq, Term.app.injEq] at h
          obtain ⟨⟨_, rfl, _⟩, _⟩ := h
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          exact Program.reflectSymbolSig_substTypeAt hd hr hc.1 hw hres
        next => simp at h
      next => simp at h

end Surface

end Benitoite.Release.Refinement
