import Benitoite.Release.Refinement.Surface.Syntax
import Benitoite.Release.Refinement.LogicScope
import Benitoite.Release.Refinement.RefinementNormalForm

/-!
# `@reflect` の宣言の断片の判定

`@reflect` の関数の宣言が、定義の表に入れられる形（本体に書ける断片）かを `Bool` で判定する。判定は表層の宣言だけを読み、型付けの結果（演算子の型、型の付いた呼出しの相手）を信用する。

- 署名（`FunDecl.reflectSignatureOk`）: 潜在効果が空、型クラスの制約と辞書の引数が無い、引数と結果の型の sort が
  `unobserved` でない。型変数の位置は `Ty.reflectSlot` で `tvar i` に読み、断らない。関数の型の引数（述語の
  パラメータを含む）は sort が `unobserved` なので断る。
- 本体（`Block.reflectOk`）: 引数と束縛の変数、リテラル、整数の加減と定数倍、定数での `div`・`mod`、比較、
  `and`・`or`・`not`、`if`・`else if`・`match`、構成子と欄の参照、許した組込みの関数、`@reflect` の関数の呼出し。
  `return` は末尾の位置だけで許す。`=`・`<>` はスカラーの型だけで許す。照合する値が整数の `match` は受け皿の腕を要る。
- 引数の篩（`FunDecl.argumentRefinements`）と評価の guard（`FunDecl.evalGuard`）は、全ての引数の範囲の述語にする。
- 入れ子の篩（`Program.hasNestedRefinement`）は、data の宣言を訪問済みの名前の集まりを持って辿る。

潜在効果の原子の判定と data の宣言の辿りは、有限の名前の列（`ReflectUniverse`）の上で行う。
-/

namespace Benitoite.Release.Refinement

/-! ## 型の sort の位置 -/

/-- `@reflect` の宣言の検査が読む型の sort の位置。型変数は `tvar i` に読み、ほかは `Ty.sortSlot` と同じ。 -/
def Ty.reflectSlot : Ty → SortSlot
  | .tvar i => .tvar i
  | .refined a _ => a.reflectSlot
  | a => a.sortSlot

/-- 等号と順序を本体で書けるスカラーの sort。原子の意味が実行時の `=` と一致する sort である（`Float` は IEEE の比較）。 -/
def reflectScalarSort : «Sort» → Bool
  | .integer | .character | .boolean | .unit | .string | .decimal | .float64 | .float32 => true
  | _ => false

/-- 型の sort が固定のスカラーか。型変数は数えない（`totalOrder` の制約は表層の構文に無い）。 -/
def Ty.reflectScalar (a : Ty) : Bool :=
  match a.reflectSlot with
  | .fixed s => reflectScalarSort s
  | _ => false

/-- 型の sort が整数か。 -/
def Ty.reflectInteger (a : Ty) : Bool :=
  match a.reflectSlot with
  | .fixed .integer => true
  | _ => false

/-! ## 判定に使う有限の名前の列 -/

/-- 判定が辿る有限の名前の列。`atoms` は潜在効果の原子の全体、`dataNames` は data の宣言の名前の全体である。 -/
structure ReflectUniverse where
  atoms : List Atom := []
  dataNames : List DataName := []

/-- 潜在効果が原子の全体の上で空で、失敗の型も無いか。 -/
def EffR.reflectPure (U : ReflectUniverse) : Eff → Bool
  | .mk as fs => U.atoms.all (fun a => !as a) && fs.isEmpty

def Const.reflectInteger : Const → Bool
  | .integer _ | .byte _ | .integer8 _ | .integer16 _ | .integer32 _
  | .unsignedInteger16 _ | .unsignedInteger32 _ | .unsignedInteger64 _ => true
  | _ => false

/-! ## 入れ子の篩 -/

mutual
  /-- 型のどこかに篩の層があるか（最上位を含む）。 -/
  def Ty.reflectAnyRefinement : Ty → Bool
    | .refined _ _ => true
    | .data _ as | .external _ as | .tapp _ as => Ty.reflectAnyRefinementList as
    | .list a | .reference a | .lazy a | .set a | .dict _ a => a.reflectAnyRefinement
    | .fn _ ps r e => Ty.reflectAnyRefinementList ps || r.reflectAnyRefinement || EffR.reflectAnyRefinement e
    | .cont b t e => b.reflectAnyRefinement || t.reflectAnyRefinement || EffR.reflectAnyRefinement e
    | .map a b => a.reflectAnyRefinement || b.reflectAnyRefinement
    | .dependentFn t => Tel.reflectAnyRefinement t
    | _ => false
  def Ty.reflectAnyRefinementList : List Ty → Bool
    | [] => false
    | a :: as => a.reflectAnyRefinement || Ty.reflectAnyRefinementList as
  def Tel.reflectAnyRefinement : Tel → Bool
    | .done a e => a.reflectAnyRefinement || EffR.reflectAnyRefinement e
    | .param _ a t => a.reflectAnyRefinement || Tel.reflectAnyRefinement t
  def EffR.reflectAnyRefinement : Eff → Bool
    | .mk _ fs => Ty.reflectAnyRefinementList fs
end

mutual
  /-- 型に現れる data の名前。 -/
  def Ty.reflectDataRefs : Ty → List DataName
    | .data d as => d :: Ty.reflectDataRefsList as
    | .external _ as | .tapp _ as => Ty.reflectDataRefsList as
    | .refined a _ | .list a | .reference a | .lazy a | .set a | .dict _ a => a.reflectDataRefs
    | .fn _ ps r e => Ty.reflectDataRefsList ps ++ r.reflectDataRefs ++ EffR.reflectDataRefs e
    | .cont b t e => b.reflectDataRefs ++ t.reflectDataRefs ++ EffR.reflectDataRefs e
    | .map a b => a.reflectDataRefs ++ b.reflectDataRefs
    | .dependentFn t => Tel.reflectDataRefs t
    | _ => []
  def Ty.reflectDataRefsList : List Ty → List DataName
    | [] => []
    | a :: as => a.reflectDataRefs ++ Ty.reflectDataRefsList as
  def Tel.reflectDataRefs : Tel → List DataName
    | .done a e => a.reflectDataRefs ++ EffR.reflectDataRefs e
    | .param _ a t => a.reflectDataRefs ++ Tel.reflectDataRefs t
  def EffR.reflectDataRefs : Eff → List DataName
    | .mk _ fs => Ty.reflectDataRefsList fs
end

/-- 最上位の篩の層を外す。 -/
def Ty.stripTopRefinements : Ty → Ty
  | .refined a _ => a.stripTopRefinements
  | a => a

namespace Surface

/-! ## 署名 -/

/-- 署名の条件。潜在効果が空、型パラメータに制約が無い、辞書の引数が無い、引数と結果の sort が `unobserved` でない。 -/
def FunDecl.reflectSignatureOk (U : ReflectUniverse) (d : FunDecl) : Bool :=
  d.eff.reflectPure U && d.dictParams.isEmpty &&
    d.tparams.all (fun p => !p.constraints.equality && !p.constraints.key) &&
    d.params.all (fun a => a.reflectSlot != .unobserved) && d.ret.reflectSlot != .unobserved

/-! ## 本体 -/

/-- 本体で呼べる組込みの関数。measure、正規表現の所属、整数の幅を広げる変換（交換の名前）である。
幅を狭める変換（`fromInteger`）は実行時に失敗しうるので入れない。 -/
def reflectPrimNames : List PrimName :=
  ["List.length", "Bytes.length", "Map.size", "Set.size", "String.byteLength", "String.characterCount",
   "Character.toInteger", "String.charactersIn", "String.isPattern", "String.matches",
   "Byte.toInteger.refined", "Integer8.toInteger.refined", "Integer16.toInteger.refined",
   "Integer32.toInteger.refined", "UnsignedInteger16.toInteger.refined",
   "UnsignedInteger32.toInteger.refined"]

/-- 本体の判定が読む宣言。`reflect f` は `f` が `@reflect` の関数か、`accessor f` は `f` が欄の参照か、
`widening f` は `f` が標準の本体を持つ幅を広げる変換（`UnsignedInteger8.toInteger`）か。 -/
structure ReflectEnv where
  reflect : FunName → Bool
  accessor : FunName → Bool
  widening : FunName → Bool := fun _ => false

/-- プログラムから読む。標準の本体を持つ幅を広げる変換の名前は、交換が与える名前の列で渡す。 -/
def ReflectEnv.ofProgram (p : Program) (widening : List FunName := []) : ReflectEnv where
  reflect f := p.reflectNames.contains f
  accessor f := (p.accessors f).isSome
  widening f := widening.contains f

/-- 整数のリテラル（定数倍・定数の除数に使う）。 -/
def Expr.reflectIntegerConstant : Expr → Bool
  | .literal (.integer _) | .negInt _ => true
  | .paren e => e.reflectIntegerConstant
  | _ => false

/-- 整数の値を照合するパターンか。 -/
def Pattern.reflectInteger : Pattern → Bool
  | .integer _ | .negInt _ => true
  | .range lo _ => lo.reflectInteger
  | _ => false

/-- 受け皿のパターン（`_` か変数）。 -/
def Pattern.reflectCatchAll : Pattern → Bool
  | .wild | .var => true
  | _ => false

/-- 分岐の列に整数のパターンがあるか。 -/
def Arms.reflectIntegerScrutinee : Arms → Bool
  | .nil => false
  | .cons alts _ _ rest => alts.any (fun a => a.pat.reflectInteger) || rest.reflectIntegerScrutinee

/-- guard の無い受け皿の腕があるか。 -/
def Arms.reflectCatchAll : Arms → Bool
  | .nil => false
  | .cons alts none _ rest => alts.any (fun a => a.pat.reflectCatchAll) || rest.reflectCatchAll
  | .cons _ (some _) _ rest => rest.reflectCatchAll

/-- 整数の網羅を数学の整数で判定する。整数のパターンを持つ `match` は受け皿の腕を要る。 -/
def Arms.reflectCovered (arms : Arms) : Bool :=
  !arms.reflectIntegerScrutinee || arms.reflectCatchAll

mutual
  /-- 式が断片に入るか。`tail` は関数の末尾の位置か（`return` を許す位置）。 -/
  def Expr.reflectOk (R : ReflectEnv) (tail : Bool) : Expr → Bool
    | .local _ => true
    | .literal _ | .negInt _ | .negFloat _ | .negDecimal _ _ | .negInteger8 _ | .negInteger16 _
    | .negInteger32 _ | .negFloat32 _ | .unit => true
    | .paren e => e.reflectOk R tail
    | .block b => b.reflectOk R tail
    | .nullCon _ _ => true
    | .conCall _ _ es | .record _ _ _ es => es.reflectOk R
    | .list _ es => es.reflectOk R
    | .call (.funName f _ _ _) _ _ es => (R.reflect f || R.accessor f || R.widening f) && es.reflectOk R
    | .call (.primName b _ _ _) _ _ es => reflectPrimNames.contains b && es.reflectOk R
    | .binary op t l r =>
        (match op with
          | .add | .sub => t.reflectInteger
          | .mul => t.reflectInteger && (l.reflectIntegerConstant || r.reflectIntegerConstant)
          | .intDiv | .mod => t.reflectInteger && r.reflectIntegerConstant
          | .div => false
          | .eq | .ne | .lt | .le | .gt | .ge => t.reflectScalar) &&
        l.reflectOk R false && r.reflectOk R false
    | .neg t e => t.reflectInteger && e.reflectOk R false
    | .not e => e.reflectOk R false
    | .and l r | .or l r => l.reflectOk R false && r.reflectOk R false
    | .ite c yes no => c.reflectOk R false && yes.reflectOk R tail && no.reflectOk R tail
    | .elseIf c yes no => c.reflectOk R false && yes.reflectOk R tail && no.reflectOk R tail
    | .matchE _ e arms => arms.reflectCovered && e.reflectOk R false && arms.reflectOk R tail
    | .returnE _ e => tail && e.reflectOk R false
    | _ => false
  def Exprs.reflectOk (R : ReflectEnv) : Exprs → Bool
    | .nil => true
    | .cons e es => e.reflectOk R false && es.reflectOk R
  /-- 穴を持つ呼出しは関数の値になるので、本体の判定は呼ばない。構造の再帰の組のために置く。 -/
  def HoleArgs.reflectOk (R : ReflectEnv) : HoleArgs → Bool
    | .nil => true
    | .expr _ _ e rest => e.reflectOk R false && rest.reflectOk R
    | .hole _ _ _ _ => false
  /-- ハンドラの節は断片に入らないので、本体の判定は呼ばない。構造の再帰の組のために置く。 -/
  def Clauses.reflectOk (R : ReflectEnv) : Clauses → Bool
    | .nil => true
    | .cons _ _ _ body rest _ _ => body.reflectOk R false && rest.reflectOk R
  def Arms.reflectOk (R : ReflectEnv) (tail : Bool) : Arms → Bool
    | .nil => true
    | .cons _ none body rest => body.reflectOk R tail && rest.reflectOk R tail
    | .cons _ (some g) body rest => g.reflectOk R false && body.reflectOk R tail && rest.reflectOk R tail
  def Block.reflectOk (R : ReflectEnv) (tail : Bool) : Block → Bool
    | .empty => true
    | .last e => e.reflectOk R tail
    | .lastDiscard e | .lastBind _ _ e | .lastPat _ _ _ e => e.reflectOk R false
    | .bind _ _ e rest | .bindPat _ _ _ e rest => e.reflectOk R false && rest.reflectOk R tail
    | .discard e rest | .seq e rest => e.reflectOk R false && rest.reflectOk R tail
    | .builderBind _ _ => false
end

/-- `@reflect` の関数の宣言の判定（署名と本体）。 -/
def Def.reflectOk (U : ReflectUniverse) (R : ReflectEnv) (d : Def) : Bool :=
  d.toFunDecl.reflectSignatureOk U && d.body.reflectOk R true

/-! ## 引数の篩と評価の guard -/

/-- `n` 個の引数の `i` 番目の引数の型の篩（自己が番号 0、前の引数が 1 から）を、全ての引数の範囲
（`j` 番目の引数が番号 `n-1-j`）へ写す環境。 -/
def argumentRefinementEnv (n i : Nat) : ObservationEnv :=
  fun k => some (.var (if k = 0 then n - 1 - i else n - 1 - i + k))

/-- 引数ごとの型の最上位の篩の連言を、全ての引数の範囲へ写した列。 -/
def FunDecl.argumentRefinements (d : FunDecl) : List Pred :=
  let n := d.params.length
  (List.range n).zip d.params |>.map fun (i, a) =>
    Pred.ofConjuncts (a.refinementPredicates.map (predBind (argumentRefinementEnv n i)))

/-- 評価の guard。引数の型の最上位の篩の全ての連言である（担い手の事実は入れない）。 -/
def FunDecl.evalGuard (d : FunDecl) : Pred :=
  Pred.ofConjuncts d.argumentRefinements

/-- data の構成子の欄の型。record は宣言の欄の型（欄の篩と欄どうしの依存を含む）を読む。 -/
def Program.dataFieldTys (p : Program) (d : DataName) : List Ty :=
  (p.dataConstructors d).flatMap fun c =>
    match p.records c with
    | some r => r.fields.map Prod.snd
    | none => match p.cons c with
      | some k => k.args
      | none => []

/-- data の宣言を辿り、欄の型に篩の層があるかを判定する。`visited` は辿り終えた名前、`frontier` は次に辿る名前。
辿る名前が全て `dataNames` にあれば、一歩ごとに `visited` が `dataNames` の新しい名前で増えるので、
燃料 `dataNames.length + 1` で尽きない。`dataNames` に無い名前は保守の側（入れ子あり）にする。 -/
def Program.reflectNestedData (p : Program) (U : ReflectUniverse) :
    Nat → List DataName → List DataName → Bool
  | 0, _, _ => true
  | fuel + 1, visited, frontier =>
    let fresh := frontier.filter (fun d => !visited.contains d)
    if fresh.isEmpty then false
    else if fresh.any (fun d => !U.dataNames.contains d) then true
    else
      let tys := fresh.flatMap p.dataFieldTys
      if tys.any Ty.reflectAnyRefinement then true
      else p.reflectNestedData U fuel (visited ++ fresh) (tys.flatMap Ty.reflectDataRefs)

/-- 辿る名前を `visited` に足すと、`U` のうち辿っていない名前が減る。名前の型と等号の実例に依らない
（data の名前の辿りと関数の名前の辿りの両方で使う）。 -/
theorem reflectUnvisited_lt {α : Type} [BEq α] [LawfulBEq α] {U v fresh : List α} {x : α}
    (hx : x ∈ fresh) (hU : x ∈ U) (hv : v.contains x = false) :
    (U.filter (fun d => !(v ++ fresh).contains d)).length <
      (U.filter (fun d => !v.contains d)).length := by
  have heq : U.filter (fun d => !(v ++ fresh).contains d) =
      (U.filter (fun d => !v.contains d)).filter (fun d => !fresh.contains d) := by
    rw [List.filter_filter]
    congr 1
    funext d
    simp [Bool.not_or, Bool.and_comm]
  rw [heq, List.length_filter_lt_length_iff_exists]
  exact ⟨x, List.mem_filter.mpr ⟨hU, by simpa using hv⟩, by simp [hx]⟩

/-- `dataNames` のうち辿っていない名前の数より燃料が多ければ、燃料を一つ増やしても結果は変わらない。 -/
theorem Program.reflectNestedData_succ (p : Program) (U : ReflectUniverse) :
    ∀ (fuel : Nat) (visited frontier : List DataName),
      (U.dataNames.filter (fun d => !visited.contains d)).length < fuel →
      p.reflectNestedData U (fuel + 1) visited frontier = p.reflectNestedData U fuel visited frontier
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | fuel + 1, visited, frontier, h => by
    simp only [Program.reflectNestedData]
    split
    · rfl
    · rename_i hne
      split
      · rfl
      · rename_i hall
        split
        · rfl
        · apply Program.reflectNestedData_succ p U fuel
          obtain ⟨x, hxf, hxv⟩ : ∃ x, x ∈ frontier ∧ ¬x ∈ visited := by simpa using hne
          have hx : x ∈ frontier.filter (fun d => !visited.contains d) :=
            List.mem_filter.mpr ⟨hxf, by simpa using hxv⟩
          have hxU : x ∈ U.dataNames := by
            simp at hall
            exact hall x hxf hxv
          have := reflectUnvisited_lt (U := U.dataNames) hx hxU (by simpa using hxv)
          omega

/-- 辿りの結果は、燃料が `dataNames.length + 1` を超えても変わらない（燃料の尽きで決まらない）。 -/
theorem Program.reflectNestedData_fuel (p : Program) (U : ReflectUniverse) (frontier : List DataName) :
    ∀ k, p.reflectNestedData U (U.dataNames.length + 1 + k) [] frontier =
      p.reflectNestedData U (U.dataNames.length + 1) [] frontier
  | 0 => rfl
  | k + 1 => by
    rw [← Nat.add_assoc, Program.reflectNestedData_succ p U _ [] frontier
      (by have := List.length_filter_le (fun d => !([] : List DataName).contains d) U.dataNames; omega)]
    exact Program.reflectNestedData_fuel p U frontier k

/-- 型が入れ子の篩を持つか。最上位の篩は数えない。要素・型引数・関数の型の中の篩、data の構成子と record の欄の篩
（宣言を推移的に辿る）を数える。 -/
def Program.hasNestedRefinement (p : Program) (U : ReflectUniverse) (a : Ty) : Bool :=
  let b := a.stripTopRefinements
  b.reflectAnyRefinement || p.reflectNestedData U (U.dataNames.length + 1) [] b.reflectDataRefs

/-! ## 例 -/

namespace ReflectFragmentExamples

private def int : Ty := .base .integer
private def lit (n : Nat) (h : n ≤ 9223372036854775807 := by decide) : Expr := .literal (.integer ⟨n, h⟩)
private def noEff : Eff := .mk (fun _ => false) []
private def nonNegative : Pred := .le (.integer 0) (.var 0)
private def one (e : Expr) : Exprs := .cons e .nil

/-- 篩の無い再帰の data と、再帰の先に篩がある data。 -/
private def trees : Program where
  defs := fun _ => none
  cons := fun c =>
    if c = "Tree.Node" then some ⟨"Tree", 0, [int, .list (.data "Tree" [])]⟩
    else if c = "PosTree.PNode" then
      some ⟨"PosTree", 0, [.refined int (.lt (.integer 0) (.var 0)), .list (.data "PosTree" [])]⟩
    else if c = "Holder.Hold" then some ⟨"Holder", 0, [.data "PosTree" []]⟩
    else none
  dataConstructors := fun d =>
    if d = "Tree" then ["Tree.Node"] else if d = "PosTree" then ["PosTree.PNode"]
    else if d = "Holder" then ["Holder.Hold"] else []

private def treeNames : ReflectUniverse := { dataNames := ["Tree", "PosTree", "Holder"] }

#guard !trees.hasNestedRefinement treeNames (.data "Tree" [])
#guard trees.hasNestedRefinement treeNames (.data "PosTree" [])
#guard trees.hasNestedRefinement treeNames (.data "Holder" [])
#guard !trees.hasNestedRefinement treeNames (.refined (.data "Tree" []) .truth)
#guard trees.hasNestedRefinement treeNames (.list (.data "PosTree" []))
#guard trees.hasNestedRefinement treeNames (.list (.refined int nonNegative))
#guard !trees.hasNestedRefinement treeNames (.refined int nonNegative)
-- 宣言の名前の全体に無い data は保守の側にする。
#guard trees.hasNestedRefinement {} (.data "Tree" [])

/-- `sumTo(n: Integer{v | 0 <= v}) -> Integer`:
`return if n <= 0 then 0 else n + sumTo(n: n - 1) end if`。 -/
private def sumToDecl : FunDecl :=
  { tparams := [], neffs := 0, names := ["n"], params := [.refined int nonNegative], ret := int, eff := noEff,
    reflect := some {} }

private def sumToBody : Block :=
  .last (.returnE int (.ite (.binary .le int (.local 0) (lit 0))
    (.last (lit 0))
    (.last (.binary .add int (.local 0)
      (.call (.funName "sumTo" [] []) [some "n"] [0] (one (.binary .sub int (.local 0) (lit 1))))))))

/-- `total(xs: List[Integer{v | 0 <= v}]) -> Integer{v | 0 <= v}`:
`match xs with case [] -> 0 case [first, ..rest] -> first + total(xs: rest) end match`。 -/
private def totalDecl : FunDecl :=
  { tparams := [], neffs := 0, names := ["xs"], params := [.list (.refined int nonNegative)],
    ret := .refined int nonNegative, eff := noEff, reflect := some {} }

private def totalBody : Block :=
  .last (.returnE (.refined int nonNegative) (.matchE (.refined int nonNegative) (.local 0)
    (.cons [⟨.list [] none [], []⟩] none (.last (lit 0))
      (.cons [⟨.list [.var] (some .bind) [], [0, 1]⟩] none
        (.last (.binary .add int (.local 1)
          (.call (.funName "total" [] []) [some "xs"] [0] (one (.local 0)))))
        .nil))))

/-- `three() -> Integer{v | v = sumTo(n: 2)}`: `return 3`（`@reflect` でない）。 -/
private def threeDecl : FunDecl :=
  { tparams := [], neffs := 0, names := [], params := [], ret := int, eff := noEff }

private def threeBody : Block := .last (.returnE int (lit 3))

private def routeProgram : Program where
  defs := fun f =>
    if f = "sumTo" then some { sumToDecl with body := sumToBody }
    else if f = "total" then some { totalDecl with body := totalBody }
    else if f = "three" then some { threeDecl with body := threeBody }
    else none
  cons := fun _ => none
  reflectNames := ["sumTo", "total"]

private def R : ReflectEnv := .ofProgram routeProgram
private def console : Atom := .nameTop "Console"
private def U : ReflectUniverse := { atoms := [console] }

#guard Def.reflectOk U R { sumToDecl with body := sumToBody }
#guard Def.reflectOk U R { totalDecl with body := totalBody }
#guard Def.reflectOk U R { threeDecl with body := threeBody }
#guard !routeProgram.hasNestedRefinement U (.refined int nonNegative)
#guard routeProgram.hasNestedRefinement U (.list (.refined int nonNegative))

example : sumToDecl.argumentRefinements = [.le (.integer 0) (.var 0)] := rfl
example : totalDecl.argumentRefinements = [.truth] := rfl

/-- 二つの引数 `f(a: Integer{v | 0 <= v}, b: Integer{v | a < v})` の篩は、`a` を番号 1、`b` を番号 0 に写す。 -/
private def pairDecl : FunDecl :=
  { tparams := [], neffs := 0, names := ["a", "b"],
    params := [.refined int nonNegative, .refined int (.lt (.var 1) (.var 0))], ret := int, eff := noEff }

example : pairDecl.argumentRefinements = [.le (.integer 0) (.var 1), .lt (.var 1) (.var 0)] := rfl
example : pairDecl.evalGuard = .and (.le (.integer 0) (.var 1)) (.lt (.var 1) (.var 0)) := rfl

-- 幅を狭める変換は断り、広げる変換は受ける。
#guard !Block.reflectOk R true
  (.last (.returnE int (.call (.primName "Byte.fromInteger" [] [] []) [some "value"] [0] (one (.local 0)))))
#guard Block.reflectOk R true
  (.last (.returnE int (.call (.primName "Byte.toInteger.refined" [] [] []) [some "b"] [0] (one (.local 0)))))

-- 潜在効果を持つ署名は断る。
#guard !FunDecl.reflectSignatureOk U { sumToDecl with eff := .mk (fun a => decide (a = console)) [] }
#guard FunDecl.reflectSignatureOk U sumToDecl

-- 関数の型の引数（述語のパラメータ）、等号の制約を持つ型パラメータは断る。型変数の引数は受ける。
#guard !FunDecl.reflectSignatureOk U
  { sumToDecl with params := [.fn ["x"] [int] (.base .boolean) noEff] }
#guard !FunDecl.reflectSignatureOk U
  { sumToDecl with tparams := [⟨{ equality := true }, .value⟩], params := [.tvar 0] }
#guard FunDecl.reflectSignatureOk U { sumToDecl with tparams := [TypeCtx.valueParam], params := [.tvar 0] }

-- data の `=` は断り、整数の `=` は受ける。
#guard !Block.reflectOk R true
  (.last (.returnE (.base .boolean) (.binary .eq (.data "Point" []) (.local 1) (.local 0))))
#guard Block.reflectOk R true
  (.last (.returnE (.base .boolean) (.binary .eq int (.local 1) (.local 0))))

-- 整数の全域を範囲で覆い受け皿の腕の無い `match` は断り、最後の腕を `case _` にすれば受ける。
private def signArms (last : Pattern) : Arms :=
  .cons [⟨last, []⟩] none (.last (lit 1)) .nil

#guard !Block.reflectOk R true
  (.last (.returnE int (.matchE int (.local 0)
    (signArms (.range (.integer (Integer64Literal.toValue ⟨0, by decide⟩))
      (.integer (Integer64Literal.toValue ⟨9223372036854775807, by decide⟩)))))))
#guard Block.reflectOk R true (.last (.returnE int (.matchE int (.local 0) (signArms .wild))))

-- 末尾でない `return`（早い戻り）と関数の値の呼出しは断る。
#guard !Block.reflectOk R true
  (.seq (.ite (.binary .le int (.local 0) (lit 0)) (.last (.returnE int (lit 0))) .empty)
    (.last (.returnE int (lit 1))))
#guard !Block.reflectOk R true
  (.last (.returnE int (.call (.local 0) [none] [0] (one (lit 1)))))

end ReflectFragmentExamples

end Surface

end Benitoite.Release.Refinement
