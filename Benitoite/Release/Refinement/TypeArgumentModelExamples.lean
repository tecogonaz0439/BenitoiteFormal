import Benitoite.Release.Refinement.InterpretSubstitution

/-! # 記号の意味が受ける型引数の列

記号の意味 `SymbolModel.apply` は、署名の型引数を割当の下で読んだ列（`SymbolSig.resolvedTypeArgs`）を受ける。
型引数の列だけで値を変えるモデルで、列の各位置の読み方、`Term.interpret` と `interpretPath` の両方が列を渡すこと、
組込みの論理関数が列を読まないこと、値の置換が署名を変えないことを照らす。 -/
namespace Benitoite.Release.Refinement.TypeArgumentModelExamples

/-- 型引数の一つの位置の符号。 -/
private def slotCode : Option «Sort» → Int
  | none => 0
  | some .integer => 1
  | some .boolean => 2
  | some .decimal => 3
  | some _ => 9

/-- 型引数の列の符号。列の長さと各位置の `slotCode` を区別する。
`none` の位置も残す。先頭の位置を一の位とする。 -/
private def argsCode : List (Option «Sort») → Int
  | [] => 100
  | t :: ts => slotCode t + 10 * argsCode ts

/-- 先頭の引数の整数の観測（無ければ 0）。 -/
private def firstInt : List (Option Observation) → Int
  | some (.integer n) :: _ => n
  | _ => 0

/-- 型引数の列と先頭の引数から整数を返す意味。`param` の記号は 50000 を足す。組込みには使われない値を置く。 -/
private def intApply : SymbolRef → List (Option «Sort») → List (Option Observation) → Option Observation
  | .defined _, ts, vs => some (.integer (argsCode ts + 100000 * firstInt vs))
  | .param _, ts, vs => some (.integer (50000 + argsCode ts + 100000 * firstInt vs))
  | .builtin _, _, _ => some (.integer 777)

/-- 型引数の列で欄の値を変える data を返す意味。 -/
private def dataApply : SymbolRef → List (Option «Sort») → List (Option Observation) → Option Observation
  | _, ts, _ => some (.dataValue "D.Make" [some (.boolean true), some (.integer (argsCode ts))])

/-- 型変数 0 に Integer を割り当てたモデル。 -/
private def ιI : SymbolModel := ⟨intApply, fun i => if i = 0 then some .integer else none⟩
/-- 型変数に割当の無いモデル。 -/
private def ι0 : SymbolModel := ⟨intApply, fun _ => none⟩
/-- 型変数 0 に Boolean を割り当てたモデル。 -/
private def ιB : SymbolModel := ⟨intApply, fun i => if i = 0 then some .boolean else none⟩
/-- 型変数 0 に Integer、型変数 1 に Boolean を割り当てたモデル。 -/
private def ιIB : SymbolModel :=
  ⟨intApply, fun i => if i = 0 then some .integer else if i = 1 then some .boolean else none⟩
/-- data を返すモデル（型変数 0 に Integer を割り当てる）。 -/
private def ιD : SymbolModel := ⟨dataApply, fun i => if i = 0 then some .integer else none⟩

private def intOf : Option Observation → Option Int
  | some (.integer n) => some n
  | _ => none

private def sigOf (typeArgs : List SortSlot) : SymbolSig := ⟨[.fixed .integer], .fixed .integer, none, typeArgs⟩
private def appOf (f : SymbolRef) (typeArgs : List SortSlot) : Term := .app f (sigOf typeArgs) [some (.var 0)]
private def η : ObservationEnvModel := fun i => if i = 0 then some (.integer 3) else none
/-- 記号 `f` を型引数の列 `typeArgs` で変数 0（値は 3）に適用した項の値。 -/
private def val (ι : SymbolModel) (f : SymbolRef) (typeArgs : List SortSlot) : Option Int :=
  intOf ((appOf f typeArgs).interpret ι η)

private def d : SymbolRef := .defined "f"
private def p : SymbolRef := .param 0

/-! ## 列の解決 -/

/-- 固定の sort・割当のある型変数・割当の無い型変数・観測の無い位置を、位置を落とさずに読む。 -/
theorem resolved_slots :
    (sigOf [.fixed .integer, .tvar 0, .tvar 1, .unobserved, .fixed .decimal]).resolvedTypeArgs ιI =
      [some .integer, some .integer, none, none, some .decimal] := by decide

theorem resolved_nil : (sigOf []).resolvedTypeArgs ιI = [] := by decide
theorem resolved_tvar_unassigned : (sigOf [.tvar 0]).resolvedTypeArgs ι0 = [none] := by decide
theorem resolved_unobserved : (sigOf [.unobserved]).resolvedTypeArgs ιI = [none] := by decide
theorem resolved_mixed : (sigOf [.unobserved, .fixed .integer]).resolvedTypeArgs ιI = [none, some .integer] := by decide

/-! ## 項の意味が受ける列 -/

/-- Integer と Boolean の具体化で値が違う。 -/
theorem fixed_integer : val ιI d [.fixed .integer] = some 301001 := by decide
theorem fixed_boolean : val ιI d [.fixed .boolean] = some 301002 := by decide

/-- 割当のある型変数は、割り当てた固定の sort と同じ値になる。 -/
theorem tvar_assigned : val ιI d [.tvar 0] = some 301001 ∧ val ιI d [.tvar 0] = val ιI d [.fixed .integer] := by
  decide

/-- 割当の無い型変数は `[none]` を渡す（既定の sort を置かない）。 -/
theorem tvar_unassigned : val ι0 d [.tvar 0] = some 301000 := by decide

/-- 観測の無い位置は `[none]` を渡し、空の列とは違う値になる。 -/
theorem unobserved_kept : val ιI d [.unobserved] = some 301000 ∧ val ιI d [] = some 300100 := by decide

/-- 位置の順を保つ。 -/
theorem order_kept :
    val ιI d [.unobserved, .fixed .integer] = some 310010 ∧
      val ιI d [.fixed .integer, .unobserved] = some 310001 := by decide

/-- 固定の Decimal は観測の無い位置と違う（`SortSlot.viewSort` で読まない）。 -/
theorem decimal_not_unobserved : val ιI d [.fixed .decimal] = some 301003 := by decide

/-- `param` の記号にも列を渡す。 -/
theorem param_symbol :
    val ιI p [.fixed .integer] = some 351001 ∧ val ιI p [.fixed .boolean] = some 351002 := by decide

/-- 型引数の列が空なら、`apply` に空の列を直接渡した場合と同じ値になる。 -/
theorem empty_unchanged :
    val ιI d [] = intOf (ιI.apply d [] [some (.integer 3)]) ∧
      val ιI p [] = intOf (ιI.apply p [] [some (.integer 3)]) := by decide

/-! ## 二つの型変数に違う sort を割り当てたモデル -/

/-- 型変数の番号ごとに割当を読む。順を入れ替えた列と、同じ型変数を重ねた列も位置を保つ。 -/
theorem resolved_two_tvars :
    (sigOf [.tvar 0, .tvar 1]).resolvedTypeArgs ιIB = [some .integer, some .boolean] ∧
      (sigOf [.tvar 1, .tvar 0]).resolvedTypeArgs ιIB = [some .boolean, some .integer] ∧
      (sigOf [.tvar 1, .tvar 1]).resolvedTypeArgs ιIB = [some .boolean, some .boolean] := by decide

/-- 二つの型変数の適用の値。 -/
theorem two_tvars_value :
    val ιIB d [.tvar 0, .tvar 1] = some 310021 ∧ val ιIB d [.tvar 1, .tvar 0] = some 310012 ∧
      val ιIB d [.tvar 1, .tvar 1] = some 310022 := by decide

/-- 同じ `.tvar 0` の署名の項を、型変数 0 に Integer を割り当てたモデルと Boolean を割り当てたモデルで読むと値が違う
（型引数は項を作るときでなく、読むときのモデルで解決する）。 -/
theorem same_term_two_models :
    intOf ((appOf d [.tvar 0]).interpret ιI η) = some 301001 ∧
      intOf ((appOf d [.tvar 0]).interpret ιB η) = some 301002 := by decide

/-- 型引数・値の引数・結果の位置が別々の署名（型引数 `[.tvar 1, .unobserved]`、値の引数 `[.fixed .integer]`、結果
`.tvar 0`）。記号の意味が受けるのは型引数の列だけで、値の引数や結果の sort は入らない。 -/
private def splitSig : SymbolSig := ⟨[.fixed .integer], .tvar 0, none, [.tvar 1, .unobserved]⟩
theorem split_positions :
    splitSig.resolvedTypeArgs ιIB = [some .boolean, none] ∧
      intOf ((Term.app d splitSig [some (.var 0)]).interpret ιIB η) = some 310002 := by decide

/-! ## 射影の列を当てた適用 -/

private def secondField : FieldRef := ⟨"D", "D.Make", 1, .integer⟩
private def dataSig (typeArgs : List SortSlot) : SymbolSig := ⟨[], .fixed .data, some ("D", .nil), typeArgs⟩
private def dataApp (typeArgs : List SortSlot) : Term := .app (.defined "g") (dataSig typeArgs) []

/-- data を返す適用の欄を読む（`interpretPath` の記号の適用を通る）。 -/
theorem path_integer : intOf ((Term.field secondField (dataApp [.fixed .integer])).interpret ιD η) = some 1001 := by
  decide
theorem path_boolean : intOf ((Term.field secondField (dataApp [.fixed .boolean])).interpret ιD η) = some 1002 := by
  decide
theorem path_tvar : intOf (interpretPath ιD η [secondField] (dataApp [.tvar 0])) = some 1001 := by decide

/-! ## 組込みの論理関数 -/

private def divSig (typeArgs : List SortSlot) : SymbolSig :=
  ⟨[.fixed .integer, .fixed .integer], .fixed .integer, none, typeArgs⟩
private def divApp (typeArgs : List SortSlot) : Term :=
  .app (.builtin .intDiv) (divSig typeArgs) [some (.integer 7), some (.integer 2)]

/-- 組込みは型引数の列を読まず、`LogicBuiltin.eval` の値を返す。 -/
theorem builtin_ignores_typeArgs :
    intOf ((divApp [.fixed .boolean, .unobserved]).interpret ιI η) = some 3 ∧
      intOf ((divApp []).interpret ιI η) = some 3 := by decide

/-! ## 値の置換 -/

private def ν : ObservationEnv := fun i => if i = 0 then some (.integer 5) else none

/-- 値の置換は署名と型引数の列を変えない。 -/
theorem bind_keeps_signature :
    termBind ν (appOf d [.tvar 0, .unobserved]) = .app d (sigOf [.tvar 0, .unobserved]) [some (.integer 5)] := rfl

theorem bind_value :
    intOf ((termBind ν (appOf d [.tvar 0, .unobserved])).interpret ιI η) = some 510001 ∧
      intOf ((appOf d [.tvar 0, .unobserved]).interpret ιI (ν.imageModel ιI η)) = some 510001 := by decide

end Benitoite.Release.Refinement.TypeArgumentModelExamples
