import Benitoite.Release.Refinement.Observation
import Benitoite.Release.Refinement.SymbolSigSubst

/-!
# 記号の署名の型のずらしと代入と、型変数の割当

記号の意味（`SymbolModel`）の型変数の割当と、署名の型のずらし・代入（`SymbolSigSubst.lean`）の対応を示す。代入した
署名を割当 `ι` で読むことは、代入の前の署名を、代入から作った割当 `ι.substTypeAt c ts` で読むことと同じである。ずらしも
同じく、ずらした署名を `ι` で読むことは、元の署名を、元の番号をずらした番号で読む割当 `ι.shiftTypes k c` で読むことと
同じである。記号の適用の意味（`apply`）は変えない。

ずらしは引数の見方（`SortSlot.viewSort`）も変えないので、記号の適用の引数の観測（`symArgs`）は署名のずらしで変わらない。
型の代入では一般に変わる（`Surface/TypeSubstCounterexamples.lean`）。
-/

namespace Benitoite.Release.Refinement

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

/-- 型変数のずらしは、sort の位置の見方（`SortSlot.viewSort`）を変えない（型変数は型変数に、固定の sort はそのまま
写る）。型の代入では一般に成り立たない。 -/
theorem SortSlot.viewSort_shiftTypes (k c : Nat) (s : SortSlot) : (s.shiftTypes k c).viewSort = s.viewSort := by
  cases s <;> rfl

/-- ずらしの後の文脈の割当 `ι` から作る、ずらしの前の文脈の割当。型変数 `i` の sort は、ずらした番号
（`i < c` なら `i`、ほかは `i + k`）を `ι` で読んだものである。記号の適用の意味は変えない。 -/
def SymbolModel.shiftTypes (ι : SymbolModel) (k c : Nat) : SymbolModel :=
  { ι with tvarSort := fun i => ι.tvarSort (if i < c then i else i + k) }

/-- `SortSlot.resolve` とずらしの対応: ずらした位置を `ι` で読むことは、元の位置を、ずらしから作った割当で読むことと
同じである。 -/
theorem SortSlot.resolve_shiftTypes (ι : SymbolModel) (k c : Nat) (s : SortSlot) :
    (s.shiftTypes k c).resolve ι = s.resolve (ι.shiftTypes k c) := by
  cases s <;> rfl

/-- 型引数の解決の列とずらしの対応。 -/
theorem SymbolSig.resolvedTypeArgs_shiftTypes (ι : SymbolModel) (k c : Nat) (sig : SymbolSig) :
    (sig.shiftTypes k c).resolvedTypeArgs ι = sig.resolvedTypeArgs (ι.shiftTypes k c) := by
  simp only [SymbolSig.resolvedTypeArgs, SymbolSig.shiftTypes, List.map_map]
  apply List.map_congr_left
  intro s _
  exact SortSlot.resolve_shiftTypes ι k c s

/-- 記号の適用の値とずらしの対応: ずらした署名の適用を `ι` で読むことは、元の署名の適用を、ずらしから作った割当で
読むことと同じである（引数の観測の列は同じものを渡す）。 -/
theorem SymbolModel.applyRef_shiftTypes (ι : SymbolModel) (k c : Nat) (g : SymbolRef) (sig : SymbolSig)
    (vs : List (Option Observation)) :
    ι.applyRef g (sig.shiftTypes k c) vs = (ι.shiftTypes k c).applyRef g sig vs := by
  cases g with
  | builtin b => simp only [SymbolModel.applyRef_builtin]
  | defined f => exact congrArg (fun l => ι.apply (.defined f) l vs) (SymbolSig.resolvedTypeArgs_shiftTypes ι k c sig)
  | param i => exact congrArg (fun l => ι.apply (.param i) l vs) (SymbolSig.resolvedTypeArgs_shiftTypes ι k c sig)

/-- 記号の適用の引数の観測は、署名の引数の sort の位置のずらしで変わらない（見方が変わらないため）。 -/
theorem symArgs_shiftTypes (ι : SymbolModel) (η : ObservationEnvModel) (k c : Nat) :
    (ss : List SortSlot) → (xs : List (Option Term)) →
      symArgs ι η (ss.map (SortSlot.shiftTypes k c)) xs = symArgs ι η ss xs
  | _, [] => by simp [symArgs]
  | ss, none :: xs => by
      have ih := symArgs_shiftTypes ι η k c ss.tail xs
      cases ss with
      | nil => simp [symArgs]
      | cons s ss => simpa [symArgs, SortSlot.viewSort_shiftTypes] using ih
  | ss, some t :: xs => by
      have ih := symArgs_shiftTypes ι η k c ss.tail xs
      cases ss with
      | nil => simp [symArgs]
      | cons s ss => simpa [symArgs, SortSlot.viewSort_shiftTypes] using ih

/-- 署名だけをずらした記号の適用の解釈: 引数の項は同じ `ι` で読み、結果の sort と型引数は、ずらしから作った割当で
読む。引数の項の中の適用の署名もずらす場合の対応は、項のずらしの意味の対応で扱う。 -/
theorem Term.interpret_app_shiftTypes (ι : SymbolModel) (η : ObservationEnvModel) (k c : Nat) (g : SymbolRef)
    (sig : SymbolSig) (xs : List (Option Term)) :
    (Term.app g (sig.shiftTypes k c) xs).interpret ι η =
      Observation.alignTo (sig.result.resolve (ι.shiftTypes k c))
        ((ι.shiftTypes k c).applyRef g sig (symArgs ι η sig.arguments xs)) := by
  rw [Term.interpret, SymbolModel.applyRef_shiftTypes]
  show Observation.alignTo ((sig.result.shiftTypes k c).resolve ι)
      ((ι.shiftTypes k c).applyRef g sig (symArgs ι η (sig.arguments.map (SortSlot.shiftTypes k c)) xs)) = _
  rw [SortSlot.resolve_shiftTypes, symArgs_shiftTypes]

end Benitoite.Release.Refinement
