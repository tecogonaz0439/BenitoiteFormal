import Benitoite.Release.Refinement.Surface.ReflectTypeArgsSafe

/-! # 型変数の位置の条件の判定と、宣言の篩の照合の例

計算できる判定（`Term.tvarArgsSafe?`）を走らせ、命題の版（`Term.TypeArgsSafe`）は同値の定理から得る。宣言の篩の照合
（`LogicDef.declTVarArgsSafe?`）は、`FunDecl.argumentRefinements` で全ての引数の範囲へ写した引数の篩と、宣言の結果の型の
篩を、行の引数の表と結果の表で読む。照合の前の構文の整形式（照合を足す前の `LogicDefs.reflectWellFormedOk`）は、
下の `wellFormedBefore` に写した。照合を外せば通ることは、`wellFormedBefore` が真であることで示す。
-/
namespace Benitoite.Release.Refinement.Surface.ReflectTypeArgsSafeExamples
open Benitoite.Release.Refinement

/-! ## 記号と項 -/

private def int : Ty := .base .integer
/-- `size[T](x: T) -> Integer`（呼ぶ側の型変数 0 で具体化した署名）。 -/
private def sizeSig : SymbolSig := { arguments := [.tvar 0], result := .fixed .integer, resultData := none, typeArgs := [.tvar 0] }
/-- `idT[T](x: T) -> T`。 -/
private def idSig : SymbolSig := { arguments := [.tvar 0], result := .tvar 0, resultData := none, typeArgs := [.tvar 0] }
/-- 結果が別の型変数 1 の `idT`（負の例）。 -/
private def idSig1 : SymbolSig := { arguments := [.tvar 0], result := .tvar 1, resultData := none, typeArgs := [.tvar 0] }
private def size (t : Term) : Term := .app (.defined "size") sizeSig [some t]
private def idT (t : Term) : Term := .app (.defined "idT") idSig [some t]
/-- 型変数の位置に Boolean を置いた適用。 -/
private def bad : Term := idT (.boolean true)

/-- 照合の判定が偽なら、命題の版は成り立たない。 -/
private theorem not_safe {S : List SortSlot} {t : Term} (h : Term.tvarArgsSafe? S t = false) : ¬ t.TypeArgsSafe S :=
  fun hs => by rw [(Term.tvarArgsSafe?_iff S t).mpr hs] at h; cases h
private theorem safe {S : List SortSlot} {t : Term} (h : Term.tvarArgsSafe? S t = true) : t.TypeArgsSafe S :=
  (Term.tvarArgsSafe?_iff S t).mp h

/-! ## 個数と `none`

判定は署名と実引数の列の対応する範囲だけを調べ、個数の一致は形成の検査（`argsAppsFormed?`）に委ねる。型変数の位置の
`none` は断り、実引数の無い列は断らない。 -/

#guard Term.tvarArgsIn? [.tvar 0] [.tvar 0] [] == true
#guard Term.tvarArgsIn? [.tvar 0] [.tvar 0] [none] == false
#guard Term.tvarArgsIn? [.tvar 0] [.tvar 0] [some (.var 0)] == true
-- 署名の列を使い切った後の余分な実引数の位置には条件を置かない（内側は `TypeArgsSafeSlots` が調べる）。
#guard Term.tvarArgsIn? [.tvar 0] [.tvar 0] [some (.var 0), some (.boolean true)] == true
#guard Term.tvarArgsSafe? [.tvar 0] (.app (.defined "size") sizeSig [some (.var 0), some bad]) == false
example : Term.TVarArgsIn [.tvar 0] [.tvar 0] [] := (Term.tvarArgsIn?_iff _ _ _).mp rfl
example : ¬ Term.TVarArgsIn [.tvar 0] [.tvar 0] [none] := fun h => by
  rw [← Term.tvarArgsIn?_iff] at h; cases h

/-! ## 項の形（変数、型変数の結果の適用、入れ子、表の型変数の違い） -/

#guard Term.tvarArgsSafe? [.tvar 0] (size (.var 0)) == true
#guard Term.tvarArgsSafe? [.tvar 0] (size (idT (.var 0))) == true
#guard Term.tvarArgsSafe? [.tvar 0] (size bad) == false
-- 表の型変数が別（`U`）なら断る。
#guard Term.tvarArgsSafe? [.tvar 1] (size (.var 0)) == false
#guard Term.tvarArgsSafe? [.tvar 0] (.app (.defined "size") sizeSig [none]) == false
-- 外側が固定の sort の位置でも、内側の適用を調べる。
private def hSig : SymbolSig :=
  { arguments := [.fixed .integer], result := .fixed .integer, resultData := none, typeArgs := [.fixed .integer] }
#guard Term.tvarArgsSafe? [.tvar 0] (.app (.defined "h") hSig [some (size (.boolean true))]) == false
-- 内側の適用の結果が別の型変数なら断る。
#guard Term.tvarArgsSafe? [.tvar 0] (size (.app (.defined "idT") idSig1 [some (.var 0)])) == false
example : (size (idT (.var 0))).TypeArgsSafe [.tvar 0] := safe rfl
example : ¬ (size bad).TypeArgsSafe [.tvar 0] := not_safe rfl
example : ¬ (size (.var 0)).TypeArgsSafe [.tvar 1] := not_safe rfl

/-! ## data・リスト・欄・測度の下の適用 -/

private def boxRef : FieldRef := ⟨"Box", "Box", 0, .integer⟩
#guard Term.tvarArgsSafe? [.tvar 0] (.listValue [some bad]) == false
#guard Term.tvarArgsSafe? [.tvar 0] (.dataValue "Box" [some bad]) == false
#guard Term.tvarArgsSafe? [.tvar 0] (.field boxRef (.dataValue "Box" [some bad])) == false
#guard Term.tvarArgsSafe? [.tvar 0] (.measure .listLength (.listValue [some bad])) == false
#guard Term.tvarArgsSafe? [.tvar 0] (.measure .listLength (.listValue [some (idT (.var 0))])) == true
#guard Term.tvarArgsSafe? [.tvar 0] (.listValue [none, some (.var 0)]) == true
example : ¬ (Term.measure .listLength (.listValue [some bad])).TypeArgsSafe [.tvar 0] := not_safe rfl

/-! ## 宣言の行

`FunDecl` から、引数の篩（`FunDecl.argumentRefinements`）と結果の篩（宣言の結果の型の篩の連言）を作って行に置く。
評価の guard は、与えなければ引数の篩の全ての連言（`FunDecl.allArgumentGuard`）である。 -/

private def declOf (k : Nat) (params : List Ty) (ret : Ty) : FunDecl :=
  { tparams := List.replicate k TypeCtx.valueParam, neffs := 0, names := params.map fun _ => "x", params := params,
    ret := ret, eff := Eff.empty }
private def rowOf (k : Nat) (params : List Ty) (ret : Ty) (evalGuard : Option Pred := none) : LogicDef :=
  let d := declOf k params ret
  { sig := sizeSig, tparams := k, params := params, ret := ret, argumentRefinements := d.argumentRefinements,
    evalGuard := evalGuard.getD d.allArgumentGuard, resultRefinement := Pred.ofConjuncts ret.refinementPredicates,
    clauses := [⟨.truth, .integer 0⟩], component := 0, measure := .metric (.integer 0), obligations := [] }

/-- 照合を足す前の構文の整形式（`LogicDefs.reflectWellFormedOk` から `LogicDef.declTVarArgsSafe?` を除いた写し）。 -/
private def wellFormedBefore (L : LogicDefs) : Bool :=
  let comp (g : FunName) : Option Nat := (L.lookup g).map (·.component)
  let earlierOrSame (c : Nat) (g : FunName) : Bool := match comp g with | some c' => c' ≤ c | none => false
  (L.map Prod.fst).eraseDups.length == L.length &&
  L.all fun (_, r) =>
    r.obligations.all (fun o => match L.lookup o.callee with
      | some r' => r'.component == r.component && o.arguments.length == r'.params.length &&
          o.typeArgs.length == r'.tparams &&
          o.arguments.all (fun a => match a with
            | some t => t.reflectCalls.all (earlierOrSame r.component)
            | none => true) &&
          o.path.all (fun p => p.reflectCalls.all (earlierOrSame r.component))
      | none => false) &&
    r.clauses.all (fun c => (c.guard.reflectCalls ++ c.result.reflectCalls).all (earlierOrSame r.component)) &&
    r.evalGuard.reflectCalls.all (earlierOrSame r.component) &&
    (match r.measure with
      | .metric t => t.reflectCalls.all fun g => match comp g with | some c' => c' < r.component | none => false
      | _ => true)

/-- 行を、記号 `size`・`idT`・`choose`・`inspectBox`・`same` の行（篩の無い行）と並べた表。 -/
private def tableWith (r : LogicDef) : LogicDefs :=
  let plain := rowOf 1 [.tvar 0] int
  [("size", plain), ("idT", plain), ("choose", plain), ("inspectBox", plain), ("same", plain), ("f", r)]

/-- 正例: 照合と、照合の前の整形式に通る。下の正例の行の多くは、篩で署名に型変数を持つ記号を適用するので、
表の整形式は署名の条件（`LogicDef.declSigsClosed?`）で断る。その行では、表の整形式に通ることの代わりに、表の整形式が
断ることを確かめる。署名の条件を満たす行（`listAtBox` の行）では、表の整形式に通ることを求める。 -/
private def accepts (r : LogicDef) : Bool :=
  r.declTVarArgsSafe? && wellFormedBefore (tableWith r) &&
    (if r.declSigsClosed? then LogicDefs.reflectWellFormedOk (tableWith r)
     else !LogicDefs.reflectWellFormedOk (tableWith r))
/-- 負例: 照合の前は整形式に通り（照合を外せば通る）、照合で断られる。 -/
private def rejectsOnlyBySafe (r : LogicDef) : Bool :=
  !r.declTVarArgsSafe? && wellFormedBefore (tableWith r) && !LogicDefs.reflectWellFormedOk (tableWith r)

/-! ### 型変数の引数をそのまま渡す

`keep[T](x: T, n: Integer{v | size[T](x) <= v}) -> Integer{v | size[T](x) <= v}`。引数の表は `[Integer, T]`
（`n` が番号 0、`x` が番号 1）、結果の表は `[Integer, Integer, T]`（結果が番号 0）。引数の篩の中の `x` は、写す前は番号 1
（自己が番号 0）、全ての引数の範囲へ写しても番号 1 である。結果の篩の中の `x` は番号 2。 -/

private def keepRow : LogicDef :=
  rowOf 1 [.tvar 0, .refined int (.le (size (.var 1)) (.var 0))] (.refined int (.le (size (.var 2)) (.var 0)))
#guard keepRow.argTable == [.fixed .integer, .tvar 0]
#guard keepRow.resultTable == [.fixed .integer, .fixed .integer, .tvar 0]
#guard match keepRow.argumentRefinements, keepRow.resultRefinement with
  | [.truth, .le (.app (.defined "size") _ [some (.var 1)]) (.var 0)], .le (.app (.defined "size") _ [some (.var 2)]) (.var 0) => true
  | _, _ => false
#guard accepts keepRow
-- 表の取り違えを検出する: 結果の篩を引数の表で読むと、`x` の番号 2 は表の外で断る。引数の篩を結果の表で読むと、番号 1 は
-- Integer の位置で断る。
#guard keepRow.resultRefinement.tvarArgsSafe? keepRow.argTable == false
#guard keepRow.argumentRefinements.all (Pred.tvarArgsSafe? keepRow.resultTable) == false
-- 同じ形で、結果の篩の `x` を番号 1（`n`）にした誤った宣言は断る。
private def keepWrongRow : LogicDef :=
  rowOf 1 [.tvar 0, .refined int (.le (size (.var 1)) (.var 0))] (.refined int (.le (size (.var 1)) (.var 0)))
#guard rejectsOnlyBySafe keepWrongRow
example : keepRow.DeclTypeArgsSafe := (LogicDef.declTVarArgsSafe?_iff _).mp rfl
example : ¬ keepWrongRow.DeclTypeArgsSafe := fun h => by
  rw [← LogicDef.declTVarArgsSafe?_iff] at h; cases h

/-! ### 型変数の結果の適用の入れ子

`nested[T](x: T) -> Integer{v | v = size[T](idT[T](x))}`。結果の篩の `x` は番号 1。 -/

private def nestedRow (inner : Term) : LogicDef := rowOf 1 [.tvar 0] (.refined int (.eq (.var 0) (size inner)))
#guard accepts (nestedRow (idT (.var 1)))
#guard rejectsOnlyBySafe (nestedRow (.app (.defined "idT") idSig1 [some (.var 1)]))
#guard rejectsOnlyBySafe (nestedRow (idT (.boolean true)))

/-! ### 結果自身が型変数

`keepT[T](x: T) -> T{v | size[T](v) = size[T](x)}`。結果の表は `[T, T]` で、結果自身の位置に固定の sort を求めない。 -/

private def keepTRow : LogicDef := rowOf 1 [.tvar 0] (.refined (.tvar 0) (.eq (size (.var 0)) (size (.var 1))))
#guard keepTRow.resultTable == [.tvar 0, .tvar 0]
#guard accepts keepTRow

/-! ### 二つの型変数と型引数の入れ替え

`swapped[A, B](x: A, y: B) -> Integer{v | v = choose[B, A](y, x)}`。引数の表は `[B, A]`（`y` が番号 0）で、結果の篩では
`y` が番号 1、`x` が番号 2。`choose[B, A]` の署名の引数の位置は `[B, A]`。 -/

private def chooseBA : SymbolSig :=
  { arguments := [.tvar 1, .tvar 0], result := .fixed .integer, resultData := none, typeArgs := [.tvar 1, .tvar 0] }
private def chooseApp (a b : Term) : Term := .app (.defined "choose") chooseBA [some a, some b]
private def swappedRow (a b : Term) : LogicDef := rowOf 2 [.tvar 0, .tvar 1] (.refined int (.eq (.var 0) (chooseApp a b)))
#guard (swappedRow (.var 1) (.var 2)).argTable == [.tvar 1, .tvar 0]
#guard accepts (swappedRow (.var 1) (.var 2))
#guard rejectsOnlyBySafe (swappedRow (.var 2) (.var 1))
-- 両方の型変数を Integer に具体化すると、入れ替えた負例も具体化した表では条件を満たす。照合は具体化の前の宣言に当てる。
private def intE : ErasedTy := .sort .integer
#guard ((swappedRow (.var 2) (.var 1)).instResultRefinement 0 [intE, intE]).tvarArgsSafe?
  ((swappedRow (.var 2) (.var 1)).instResultTable 0 [intE, intE]) == true
#guard ((swappedRow (.var 1) (.var 2)).instResultRefinement 0 [intE, intE]).tvarArgsSafe?
  ((swappedRow (.var 1) (.var 2)).instResultTable 0 [intE, intE]) == true
#guard (swappedRow (.var 1) (.var 2)).instResultTable 0 [intE, intE] ==
  [.fixed .integer, .fixed .integer, .fixed .integer]

/-! ### data とリストの中の型変数

`inspectBox[T](b: Box[T]) -> Integer` を結果の篩で `inspectBox[T](Box[T](idT[T](x)))` と呼ぶ。外側の署名の引数の位置は
固定の data の位置でも、内側の `idT` を調べる。結果の data に型変数を持つ `listAt` は、そのことだけでは断らない。 -/

private def boxSig : SymbolSig :=
  { arguments := [.fixed .data], result := .fixed .integer, resultData := none, typeArgs := [.tvar 0] }
private def inspectRow (inner : Term) : LogicDef :=
  rowOf 1 [.tvar 0] (.refined int (.eq (.var 0) (.app (.defined "inspectBox") boxSig [some (.dataValue "Box" [some inner])])))
#guard accepts (inspectRow (idT (.var 1)))
#guard rejectsOnlyBySafe (inspectRow (idT (.boolean true)))
private def listAtBox : Term :=
  .app (.builtin .listAt) (listAtSig .data (some ("Box", .cons (.tvar 0) .nil))) [some (.var 1), some (.integer 0)]
#guard accepts (rowOf 1 [.list (.data "Box" [.tvar 0])] (.refined int (.constructorIs listAtBox "Box")))

/-! ### 評価の guard と同じ成分の呼出し

引数の篩 `0 <= v and 0 <= same[T](x)` で、`same` が同じ成分なら評価の guard は前の項だけである。照合は元の引数の篩の
全体と、評価の guard の両方に当てる。負例では、除かれる側の適用だけに不適合な実引数を置く。評価の guard だけを照らすと
見逃す。 -/

private def sameApp (t : Term) : Term := .app (.defined "same") sizeSig [some t]
private def guardRow (t : Term) : LogicDef :=
  rowOf 1 [.tvar 0, .refined int (.and (.le (.integer 0) (.var 0)) (.le (.integer 0) (sameApp t)))] int
    (some (.le (.integer 0) (.var 0)))
#guard accepts (guardRow (.var 1))
#guard rejectsOnlyBySafe (guardRow (.boolean true))
#guard (guardRow (.boolean true)).evalGuard.tvarArgsSafe? (guardRow (.boolean true)).argTable == true
-- 評価の guard だけに不適合がある行も断る。
#guard rejectsOnlyBySafe { guardRow (.var 1) with evalGuard := .le (.integer 0) (sameApp (.boolean true)) }

/-! ## 型の代入と値の置換による保存の例 -/

-- 型変数 0 に Integer を代入すると、条件を満たす項は代入した表で条件を満たす。
#guard (Term.substTypeAt 0 [intE] (size (idT (.var 0)))).tvarArgsSafe? ([SortSlot.tvar 0].map (SortSlot.substTypeAt 0 [intE]))
example : (Term.substTypeAt 0 [intE] (size (idT (.var 0)))).TypeArgsSafe
    ([SortSlot.tvar 0].map (SortSlot.substTypeAt 0 [intE])) :=
  Term.typeArgsSafe_substTypeAt 0 [intE] _ (safe rfl)
-- 型変数 0 を型変数 1 に代入すると、表と署名の型変数が同じく 1 になる。
#guard (Term.substTypeAt 0 [.tvar 1] (size (idT (.var 0)))).tvarArgsSafe?
  ([SortSlot.tvar 0].map (SortSlot.substTypeAt 0 [.tvar 1])) == true

/-! ## 値の置換の例

`size<T>(x)` の `x`（番号 0）を `idT<T>(y)`（`y` も番号 0）に置き換える置換は sort を保ち、像は条件を満たすので、
`Term.typeArgsSafe_bind` を当てられる。`x` を `idT<T>(true)` に置き換える置換も、像の外側は結果が型変数 0 の適用で
型変数 0 の位置に合う（sort を保つ）が、像の内側の Boolean が型変数の位置にあるので、像の条件は成り立たず、置換した項も
条件を満たさない。像の条件は sort を保つことから出ない。 -/

private def nuGood : ObservationEnv := fun i => if i = 0 then some (idT (.var 0)) else none
private def nuBad : ObservationEnv := fun i => if i = 0 then some bad else none

private theorem nu_preserving {u : Term} (hu : u.slotIn? [.tvar 0] (.tvar 0) = true) :
    ObservationEnv.SortPreserving (fun i => if i = 0 then some u else none) [.tvar 0] [.tvar 0] := by
  intro i σ h _
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    exact ⟨u, rfl, (Term.slotIn?_iff _ _ _).mp hu⟩
  | succ i => simp at h

private theorem nuGood_img : ∀ i u, nuGood i = some u → u.TypeArgsSafe [.tvar 0] := by
  intro i u h
  cases i with
  | zero =>
    simp [nuGood] at h
    subst h
    exact safe rfl
  | succ i => simp [nuGood] at h

example : ∀ u, termBind? nuGood (size (.var 0)) = some u → u.TypeArgsSafe [.tvar 0] :=
  Term.typeArgsSafe_bind (nu_preserving rfl) nuGood_img (size (.var 0)) (safe rfl)
#guard (termBind? nuGood (size (.var 0))).map (Term.tvarArgsSafe? [.tvar 0]) == some true
-- 負: sort は保つ（`nu_preserving`）が、像の条件が成り立たず、置換した項も条件を満たさない。
example : ObservationEnv.SortPreserving nuBad [.tvar 0] [.tvar 0] := nu_preserving rfl
example : ¬ ∀ i u, nuBad i = some u → u.TypeArgsSafe [.tvar 0] := fun h => not_safe rfl (h 0 bad rfl)
#guard (termBind? nuBad (size (.var 0))).map (Term.tvarArgsSafe? [.tvar 0]) == some false

/-! ## リストの要素の値

固定の sort の要素は `listAt` の項、型変数のままの要素は値を作らない（`reflectElemValue?_tvar`）。 -/

#guard (match reflectElemValue? (.base .integer) (.var 0) (.integer 0) none with
  | some (some (.app (.builtin .listAt) sig [some (.var 0), some (.integer 0)])) => sig == listAtSig .integer none
  | _ => false)
#guard (match reflectElemValue? (.tvar 0) (.var 0) (.integer 0) none with
  | none => true
  | some _ => false)

end Benitoite.Release.Refinement.Surface.ReflectTypeArgsSafeExamples
