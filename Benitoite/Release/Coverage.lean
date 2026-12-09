import Benitoite.Release.Typing
import Benitoite.Release.Lemmas.TySubst
import Benitoite.Release.CoverageTypes

/-!
# 契約名を持つ型の網羅性判定と健全性

設計書 02-05「Post-body checks」の有用性の手順を定義し、照合・区間・リストの補題から判定の健全性を証明する。
型の置換では関数型の契約名を保持し、パターン照合の意味と位置による判定を維持する。
`none` だけを健全性の主張に使う。反例は、実在する値とは限らない（残りの値や空の型の構成子も含む）。
網羅性・束縛の左辺・選ばれない選択肢の保証を、既存と同じ前提・結論で保持する。
-/

namespace Benitoite.Release

/-- 一覧には、宣言のあるすべての構成子を含める。余分な名前と重複は許す。 -/
def CtorsComplete (P : Program) (ctors : DataName → List ConName) : Prop :=
  ∀ c cd, P.cons c = some cd → c ∈ ctors cd.data

/-- 一つの本体から見て、将来の形を考慮するデータ型の指定。
宣言そのものの属性とは分ける（設計書 02-05「Post-body checks」）。 -/
abbrev CoverageView := DataName → Bool

/-- 既存の閉じた宣言についての判定を保つ view。 -/
def closedView : CoverageView := fun _ => false

/-- 反例の形。区間の端は符号位置を含めて `Int` のまま保持する。
`other` は列のどのリテラル・範囲にも照合しない残りの値、`wild` は任意の値を表す。
`future d` は指定された型の将来の形であり、現在の値の存在を主張しない。
`long min before after` は長さ `min` 以上のリストである。 -/
inductive CoverageWitness where
  | wild
  | other
  | future (d : DataName)
  | con (c : ConName) (args : List CoverageWitness)
  | invalidCon (c : ConName)
  | boolean (b : Bool)
  | unit
  | interval (character : Bool) (lo hi : Int)
  | string (s : String)
  | exact (elems : List CoverageWitness)
  | long (min : Nat) (before after : List CoverageWitness)
  deriving Repr

/-- 燃料切れを差分テストで数えられるように、判定とは別に記録する。 -/
structure UsefulnessResult where
  witness : Option (List CoverageWitness)
  fuelExhausted : Bool := false
  deriving Repr

namespace Coverage

def isWild : Pat → Bool
  | .wild | .var => true
  | _ => false

/-- 評価には同じ共有型の正規化前の代入を使う。潜在効果の正規化は照合の形を変えない。 -/
def substTy (ts : List Ty) (a : Ty) : Ty := a.rawSubstAt 0 ts []
def substTys (ts : List Ty) (as : List Ty) : List Ty := as.map (substTy ts)

/-- 旧入力では正規化前の計算用代入も公開する代入と等しい。 -/
theorem substTy_eq (ts : List Ty) (ht : ∀ t ∈ ts, t.Legacy) (a : Ty) (ha : a.Legacy) :
    substTy ts a = Ty.subst ts [] a :=
  (Ty.substAt_eq_raw_of_legacy 0 ts [] ht (by simp) a ha).symm

theorem substTys_eq (ts : List Ty) (ht : ∀ t ∈ ts, t.Legacy) (as : List Ty)
    (ha : ∀ a ∈ as, a.Legacy) : substTys ts as = as.map (Ty.subst ts []) := by
  exact List.map_congr_left (fun a h => substTy_eq ts ht a (ha a h))

/-- 宣言の所属と型引数の数も検査し、`Inhabits.con` と同じ型置換をする。 -/
def conFields (P : Program) (d : DataName) (ts : List Ty) (c : ConName) :
    Option (List Ty) := do
  let cd ← P.cons c
  if cd.data = d ∧ cd.ntys = ts.length then
    some (substTys ts cd.args)
  else none

/-- 行の先頭を照合しないものとして除く検査。問いの失敗は有用とする。
型パラメータなどでは値の形が任意なので、非ワイルドカードの問いを有用側に倒す。 -/
def compatible (P : Program) (ty : Ty) (p : Pat) : Bool :=
  if isWild p then true else
  match ty, p with
  | .base .integer, .const (.integer _) => true
  | .base .integer, .range (.integer _) (.integer _) => true
  | .base .character, .const (.character _) => true
  | .base .character, .range (.character _) (.character _) => true
  | .base .boolean, .const (.boolean _) => true
  | .base .unit, .const .unit => true
  | .base .string, .const (.string _) => true
  | .data d ts, .con c ps =>
      match conFields P d ts c with
      | some fields => ps.length == fields.length
      | none => false
  | .list _, .list _ _ _ => true
  | _, _ => false

/-- Integer と Character を混ぜない。逆向きの区間は空なので端の一覧には加えない。 -/
def interval (ty : Ty) (p : Pat) : Option (Int × Int) :=
  let ends := match ty, p with
    | .base .integer, .const (.integer n) => some (n.toInt, n.toInt)
    | .base .integer, .range (.integer lo) (.integer hi) => some (lo.toInt, hi.toInt)
    | .base .character, .const (.character c) => some (Int.ofNat c.toNat, Int.ofNat c.toNat)
    | .base .character, .range (.character lo) (.character hi) =>
        some (Int.ofNat lo.toNat, Int.ofNat hi.toNat)
    | _, _ => none
  ends.filter fun e => e.1 ≤ e.2

/-- 挿入整列。整礎再帰を使う標準の mergeSort は評価例で使わない。 -/
def insertEnd (x : Int) : List Int → List Int
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertEnd x ys

def sortEnds : List Int → List Int
  | [] => []
  | x :: xs => insertEnd x (sortEnds xs)

/-- 元の端から、v 以下の最大の端を求める。整列と重複除去には依存しない。 -/
def lowerEnd (bounds : List Int) (v : Int) : Option Int :=
  bounds.foldl (fun best x =>
    if x ≤ v then some ((best.map (max x)).getD x) else best) none

/-- 元の端から、v より大きい最小の端を求める。上端はこの端から 1 を引いた値。 -/
def upperEnd (bounds : List Int) (v : Int) : Option Int :=
  bounds.foldl (fun best x =>
    if v < x then some ((best.map (min x)).getD x) else best) none

/-- 値を含む区間を、端の極値から直接求める。両側の端がないときは区間なし。 -/
def intervalAt (bounds : List Int) (v : Int) : Option (Int × Int) := do
  let lo ← lowerEnd bounds v
  let next ← upperEnd bounds v
  pure (lo, next - 1)

/-- 整列と重複除去は反例の列挙順だけに使い、区間自体は元の端から求める。 -/
def segments (bounds : List Int) : List (Int × Int) :=
  (sortEnds bounds).eraseDups.filterMap (intervalAt bounds)

/-- Character の二つの値域を、列の下端と上端の直後でも分割する。 -/
def charBounds (column : List Pat) : List Int :=
  [0, 0xD800, 0xE000, 0x110000] ++
    (column.filterMap (interval (.base .character))).flatMap fun (lo, hi) => [lo, hi + 1]

/-- 有効なスカラー値だけを含む閉区間。サロゲートと値域外は列挙しない。 -/
def charPartition (column : List Pat) : List (Int × Int) :=
  (segments (charBounds column)).filter fun (lo, hi) =>
    0 ≤ lo && lo ≤ hi && hi < 0x110000 && (hi < 0xD800 || 0xE000 ≤ lo)

/-- Integer の境界計算は Int のままで行い、max64 + 1 を有界定数に戻さない。 -/
def integerBounds (column : List Pat) : List Int :=
  [min64, max64 + 1] ++
    (column.filterMap (interval (.base .integer))).flatMap fun (lo, hi) => [lo, hi + 1]

/-- 値域内の最小区間。覆われない区間も全域の判定のために保持する。 -/
def integerAtoms (column : List Pat) : List (Int × Int) :=
  (segments (integerBounds column)).filter fun (lo, hi) =>
    min64 ≤ lo && lo ≤ hi && hi ≤ max64

def integerCovered (column : List Pat) (lo hi : Int) : Bool :=
  (column.filterMap (interval (.base .integer))).any fun (a, b) => a ≤ lo && hi ≤ b

/-- 穴が一つでもあれば other を先頭に置く。区間の順と分割は保つ。 -/
def integerHasOther (column : List Pat) : Bool :=
  (integerAtoms column).any fun (lo, hi) => !integerCovered column lo hi

inductive Shape where
  | con (c : ConName) (fields : List Ty)
  | invalidCon (c : ConName)
  | future (d : DataName)
  | boolean (b : Bool)
  | unit
  | interval (character : Bool) (lo hi : Int)
  | string (s : String)
  | exact (n : Nat) (elem : Ty)
  | long (min front back : Nat) (elem : Ty)
  | other

def Shape.fields : Shape → List Ty
  | .con _ fields => fields
  | .exact n a => List.replicate n a
  | .long _ front back a => List.replicate (front + back) a
  | _ => []

/-- exactEnd は残りのないパターンがないとき 0。そうでなければ最大長 + 1。 -/
def listBounds (column : List Pat) : Nat × Nat × Nat :=
  column.foldl (fun (exactEnd, front, back) p =>
    match p with
    | .list before none after => (max exactEnd (before.length + after.length + 1), front, back)
    | .list before (some _) after => (exactEnd, max front before.length, max back after.length)
    | _ => (exactEnd, front, back)) (0, 0, 0)

/-- 列は問いの先頭も含む。整数は全域を覆うときだけ `other` を除く。 -/
def shapes (P : Program) (ctors : DataName → List ConName) (ty : Ty)
    (column : List Pat) : List Shape :=
  match ty with
  | .data d ts => (ctors d).map fun c =>
      match conFields P d ts c with
      | some fields => .con c fields
      | none => .invalidCon c
  | .base .boolean => [.boolean true, .boolean false]
  | .base .unit => [.unit]
  | .base .character =>
      (charPartition column).map fun (lo, hi) => .interval true lo hi
  | .base .integer =>
      let covered := (integerAtoms column).filter fun (lo, hi) => integerCovered column lo hi
      (if integerHasOther column then [.other] else []) ++
        covered.map (fun (lo, hi) => .interval false lo hi)
  | .base .string =>
      let strings := column.filterMap fun p =>
        match p with | .const (.string s) => some s | _ => none
      .other :: strings.eraseDups.map Shape.string
  | .list a =>
      let (exactEnd, front, back) := listBounds column
      let min := max exactEnd (front + back)
      (List.range min).map (fun n => .exact n a) ++ [.long min front back a]
  | _ => [.other]

/-- view 付き判定の列挙。既知の形の順序を保ち、指定された data にだけ将来の形を足す。
view 付き判定の全再帰で同じ指定を使う（設計書 02-05「Post-body checks」）。 -/
def shapesWithView (P : Program) (ctors : DataName → List ConName) (view : CoverageView)
    (ty : Ty) (column : List Pat) : List Shape :=
  shapes P ctors ty column ++ match ty with
    | .data d _ => if view d then [.future d] else []
    | _ => []

/-- 閉じた入力では、形の順序と件数も含めて既存の列挙と一致する。 -/
theorem shapesWithView_closed (P : Program) (ctors : DataName → List ConName)
    (ty : Ty) (column : List Pat) :
    shapesWithView P ctors closedView ty column = shapes P ctors ty column := by
  cases ty <;> simp [shapesWithView, closedView]

/-- 将来の形を加えても、既知の構成子を含む元の形は一つも失わない。 -/
theorem mem_shapesWithView {P : Program} {ctors : DataName → List ConName}
    {ty : Ty} {column : List Pat} {s : Shape} (view : CoverageView)
    (h : s ∈ shapes P ctors ty column) : s ∈ shapesWithView P ctors view ty column := by
  exact List.mem_append_left _ h

/-- 型と合う定数しか特殊化しない。リストの残りなしは before ++ after の固定長。 -/
def specialize (p : Pat) (s : Shape) : Option (List Pat) :=
  if isWild p then some (List.replicate s.fields.length .wild) else
  match p, s with
  | .con c ps, .con d fields =>
      if c = d ∧ ps.length = fields.length then some ps else none
  | .const (.boolean a), .boolean b => if a = b then some [] else none
  | .const .unit, .unit => some []
  | .const (.string a), .string b => if a = b then some [] else none
  | p, .interval chars lo hi => do
      let (a, b) ← interval (if chars then .base .character else .base .integer) p
      if a ≤ lo ∧ hi ≤ b then some [] else none
  | .list before rest after, .exact n _ =>
      let count := before.length + after.length
      if (if rest.isSome then count ≤ n else count = n) then
        some (before ++ List.replicate (n - count) .wild ++ after)
      else none
  | .list before (some _) after, .long min front back _ =>
      let count := before.length + after.length
      if count ≤ min ∧ before.length ≤ front ∧ after.length ≤ back then
        some (before ++ List.replicate (front + back - count) .wild ++ after)
      else none
  | _, _ => none

/-- 将来の形の欄はなく、変数と `_` だけで覆う。既知の構成子では覆わない。 -/
theorem specialize_future (p : Pat) (d : DataName) :
    specialize p (.future d) = if isWild p then some [] else none := by
  cases p <;> simp [specialize, isWild, Shape.fields]

theorem specialize_future_iff (p : Pat) (d : DataName) :
    (specialize p (.future d)).isSome = true ↔ p = .wild ∨ p = .var := by
  cases p <;> simp [specialize_future, isWild]

def specializeRows (s : Shape) (rows : List (List Pat)) : List (List Pat) :=
  rows.filterMap fun row => do
    let p ← row.head?
    let args ← specialize p s
    pure (args ++ row.tail)

def Shape.witness (s : Shape) (args : List CoverageWitness) : CoverageWitness :=
  match s with
  | .con c _ => .con c args
  | .invalidCon c => .invalidCon c
  | .future d => .future d
  | .boolean b => .boolean b
  | .unit => .unit
  | .interval chars lo hi => .interval chars lo hi
  | .string s => .string s
  | .exact _ _ => .exact args
  | .long min front _ _ => .long min (args.take front) (args.drop front)
  | .other => .other

mutual
  /-- 空の行列・不整合・燃料切れでは問いの形を保存する。Float の比較は行わない。 -/
  def queryWitness : Pat → CoverageWitness
    | .wild | .var => .wild
    | .const c => match c with
        | .integer n => .interval false n.toInt n.toInt
        | .character c => .interval true (Int.ofNat c.toNat) (Int.ofNat c.toNat)
        | .boolean b => .boolean b
        | .unit => .unit
        | .string s => .string s
        | _ => .wild
    | .con c ps => .con c (queryWitnessList ps)
    | .range lo hi => match lo, hi with
        | .integer lo, .integer hi => .interval false lo.toInt hi.toInt
        | .character lo, .character hi => .interval true (Int.ofNat lo.toNat) (Int.ofNat hi.toNat)
        | _, _ => .wild
    | .list before rest after => match rest with
        | none => .exact (queryWitnessList before ++ queryWitnessList after)
        | some _ =>
            .long (before.length + after.length) (queryWitnessList before) (queryWitnessList after)
  def queryWitnessList : List Pat → List CoverageWitness
    | [] => []
    | p :: ps => queryWitness p :: queryWitnessList ps
end

def fallback (q : List Pat) (exhausted : Bool := false) : UsefulnessResult :=
  ⟨some (queryWitnessList q), exhausted⟩

/-- 構成子の順に、最初の有用な反例を選ぶ。 -/
def firstUseful (f : Shape → UsefulnessResult) : List Shape → UsefulnessResult
  | [] => ⟨none, false⟩
  | s :: ss =>
      let r := f s
      if r.witness.isSome then r else firstUseful f ss

/-- 燃料だけを一つずつ減らす構造的な再帰。各段で長さの違う行を落とす。
燃料切れ、不整合、どの構成子にも特殊化できない非ワイルドカードの問いは有用とする。 -/
def usefulFuelWithView (P : Program) (ctors : DataName → List ConName) (view : CoverageView) :
    Nat → List Ty → List (List Pat) → List Pat → UsefulnessResult
  | 0, _, _, q => fallback q true
  | fuel + 1, tys, matrix, query =>
      let rows := matrix.filter fun row => row.length == query.length && row.length == tys.length
      if tys.length != query.length then fallback query else
      match tys, query with
      | [], [] => if rows.isEmpty then ⟨some [], false⟩ else ⟨none, false⟩
      | ty :: typesTail, q :: tail =>
          if !compatible P ty q then fallback query else
          let rows := rows.filter fun row => (row.head?).any (compatible P ty)
          if rows.any (List.all · isWild) then ⟨none, false⟩ else
          if rows.isEmpty then fallback query else
          let column := rows.filterMap List.head? ++ [q]
          if column.all isWild then
            let r := usefulFuelWithView P ctors view fuel typesTail (rows.map List.tail) tail
            { r with witness := r.witness.map (CoverageWitness.wild :: ·) }
          else
            let ss := shapesWithView P ctors view ty column
            if !isWild q && !(ss.any fun s => (specialize q s).isSome) then fallback query else
            firstUseful (fun s =>
              match specialize q s with
              | none => ⟨none, false⟩
              | some args =>
                  let fields := s.fields
                  let r := usefulFuelWithView P ctors view fuel (fields ++ typesTail)
                    (specializeRows s rows) (args ++ tail)
                  match r.witness with
                  | none => r
                  | some ws =>
                      if ws.length = fields.length + tail.length then
                        { r with witness := some (s.witness (ws.take fields.length) :: ws.drop fields.length) }
                      else fallback query r.fuelExhausted) ss
      | _, _ => fallback query

/-- 既存の入力は閉じた view で判定する。 -/
def usefulFuel (P : Program) (ctors : DataName → List ConName) :
    Nat → List Ty → List (List Pat) → List Pat → UsefulnessResult :=
  usefulFuelWithView P ctors closedView

mutual
  /-- ワイルドカードでない節の数 N。 -/
  def nodes : Pat → Nat
    | .wild | .var => 0
    | .con _ ps => 1 + nodesList ps
    | .list before _ after => 1 + nodesList before + nodesList after
    | _ => 1
  def nodesList : List Pat → Nat
    | [] => 0
    | p :: ps => nodes p + nodesList ps
end

mutual
  /-- 入力の構成子の節ごとに、宣言のデータ型の全構成子の引数数を足す。
  宣言のない構成子は 0。リストは前後の長さも足す。 -/
  def arityBudget (P : Program) (ctors : DataName → List ConName) : Pat → Nat
    | .con c ps =>
        ((P.cons c).map (fun cd =>
          ((ctors cd.data).map (fun name =>
            ((P.cons name).map (fun decl => decl.args.length)).getD 0)).sum)).getD 0 +
          arityBudgetList P ctors ps
    | .list before _ after =>
        before.length + after.length + arityBudgetList P ctors before + arityBudgetList P ctors after
    | _ => 0
  def arityBudgetList (P : Program) (ctors : DataName → List ConName) : List Pat → Nat
    | [] => 0
    | p :: ps => arityBudget P ctors p + arityBudgetList P ctors ps
end

/-- N * (A + 1) + 初めの列数 + 1。十分性は主張せず、燃料切れは別に記録する。 -/
def fuelFor (P : Program) (ctors : DataName → List ConName)
    (tys : List Ty) (rows : List (List Pat)) (q : List Pat) : Nat :=
  let ps := rows.flatten ++ q
  nodesList ps * (arityBudgetList P ctors ps + 1) + max tys.length q.length + 1

/-- 処理系の overlaps の特殊化を燃料について構造的に再帰する。
非ワイルドカードの再帰では入力の子だけを比較し、増えたワイルドカードでは直ちに止まる。 -/
def overlapsFuelWithView (P : Program) (ctors : DataName → List ConName) (view : CoverageView) :
    Nat → Ty → Pat → Pat → Bool
  | 0, _, _, _ => false
  | fuel + 1, ty, a, b =>
      if isWild a || isWild b then true else
      (shapesWithView P ctors view ty [a, b]).any fun s =>
        match specialize a s, specialize b s with
        | some xs, some ys =>
            xs.length == ys.length &&
              (s.fields.zip (xs.zip ys)).all (fun (t, x, y) => overlapsFuelWithView P ctors view fuel t x y)
        | _, _ => false

/-- 閉じた view の重なり判定との互換入口。 -/
def overlapsFuel (P : Program) (ctors : DataName → List ConName) :
    Nat → Ty → Pat → Pat → Bool :=
  overlapsFuelWithView P ctors closedView

/-! ## 照合と値の並びの補題 -/

@[simp] theorem matchList_cons (p : Pat) (ps : List Pat) (v : Val) (vs : List Val) :
    (Pat.matchList (p :: ps) (v :: vs)).isSome =
      ((Pat.matchVal p v).isSome && (Pat.matchList ps vs).isSome) := by
  simp only [Pat.matchList]
  cases Pat.matchVal p v <;> cases Pat.matchList ps vs <;> rfl

theorem matchList_length {ps : List Pat} {vs : List Val}
    (h : (Pat.matchList ps vs).isSome) : ps.length = vs.length := by
  induction ps generalizing vs with
  | nil => cases vs <;> simp_all [Pat.matchList]
  | cons p ps ih =>
      cases vs with
      | nil => simp [Pat.matchList] at h
      | cons v vs => simp only [matchList_cons, Bool.and_eq_true] at h; simp [ih h.2]

@[simp] theorem matchList_append (ps qs : List Pat) (xs ys : List Val)
    (h : ps.length = xs.length) :
    (Pat.matchList (ps ++ qs) (xs ++ ys)).isSome =
      ((Pat.matchList ps xs).isSome && (Pat.matchList qs ys).isSome) := by
  induction ps generalizing xs with
  | nil => cases xs <;> simp_all [Pat.matchList]
  | cons p ps ih =>
      cases xs with
      | nil => simp at h
      | cons x xs =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at h
          simp [ih xs h, Bool.and_assoc]

theorem matchList_split (ps qs : List Pat) (vs : List Val) :
    (Pat.matchList (ps ++ qs) vs).isSome =
      ((Pat.matchList ps (vs.take ps.length)).isSome &&
       (Pat.matchList qs (vs.drop ps.length)).isSome) := by
  induction ps generalizing vs with
  | nil => simp [Pat.matchList]
  | cons p ps ih =>
      cases vs with
      | nil => simp [Pat.matchList]
      | cons v vs => simp [ih, Bool.and_assoc]

@[simp] theorem matchVal_wild {p : Pat} (hp : isWild p = true) (v : Val) :
    (Pat.matchVal p v).isSome = true := by
  cases p <;> simp_all [isWild, Pat.matchVal]

theorem matchList_wild {ps : List Pat} {vs : List Val}
    (hp : ps.all isWild = true) (hl : ps.length = vs.length) :
    (Pat.matchList ps vs).isSome = true := by
  induction ps generalizing vs with
  | nil => cases vs <;> simp_all [Pat.matchList]
  | cons p ps ih =>
      cases vs with
      | nil => simp at hl
      | cons v vs =>
          simp only [List.all_cons, Bool.and_eq_true] at hp
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
          simp [matchVal_wild hp.1, ih hp.2 hl]

@[simp] theorem matchList_replicate (vs : List Val) :
    (Pat.matchList (List.replicate vs.length .wild) vs).isSome = true := by
  apply matchList_wild <;> simp [isWild]

theorem inhabitsAll_length {P : Program} {ts : List Ty} {vs : List Val}
    (h : InhabitsAll P ts vs) : ts.length = vs.length := by
  induction ts generalizing vs with
  | nil => cases h; rfl
  | cons a ts ih => cases h with | cons _ ht => simp [ih ht]

theorem inhabitsAll_append {P : Program} {ts us : List Ty} {xs ys : List Val}
    (h : InhabitsAll P ts xs) (h' : InhabitsAll P us ys) :
    InhabitsAll P (ts ++ us) (xs ++ ys) := by
  induction ts generalizing xs with
  | nil => cases h; exact h'
  | cons a ts ih => cases h with | cons hv ht => exact .cons hv (ih ht)

theorem inhabitsEach_take {P : Program} {a : Ty} {vs : List Val}
    (h : InhabitsEach P a vs) (n : Nat) : InhabitsEach P a (vs.take n) := by
  induction vs generalizing n with
  | nil => simp; exact .nil
  | cons v vs ih =>
      cases h with | cons hv ht =>
        cases n with
        | zero => exact .nil
        | succ n => exact .cons hv (ih ht n)

theorem inhabitsEach_drop {P : Program} {a : Ty} {vs : List Val}
    (h : InhabitsEach P a vs) (n : Nat) : InhabitsEach P a (vs.drop n) := by
  induction vs generalizing n with
  | nil => simp; exact .nil
  | cons v vs ih =>
      cases h with | cons hv ht =>
        cases n with
        | zero => exact .cons hv ht
        | succ n => exact ih ht n

theorem inhabitsEach_all {P : Program} {a : Ty} {vs : List Val}
    (h : InhabitsEach P a vs) : InhabitsAll P (List.replicate vs.length a) vs := by
  induction vs with
  | nil => exact .nil
  | cons v vs ih =>
      cases h with | cons hv ht =>
        simp only [List.length_cons, List.replicate_succ]; exact .cons hv (ih ht)

@[simp] theorem matchVal_list (before after : List Pat) (rest : Option ListRest) (vs : List Val) :
    (Pat.matchVal (.list before rest after) (.list vs)).isSome =
      (decide (if rest.isSome then before.length + after.length ≤ vs.length
        else before.length + after.length = vs.length) &&
       (Pat.matchList before (vs.take before.length)).isSome &&
       (Pat.matchList after (vs.drop (vs.length - after.length))).isSome) := by
  cases rest with
  | none =>
      simp only [Pat.matchVal, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      split <;> (cases Pat.matchList before (vs.take before.length) <;>
        cases Pat.matchList after (vs.drop (vs.length - after.length)) <;> simp_all)
  | some r =>
      simp only [Pat.matchVal, Option.isSome_some, ↓reduceIte]
      split <;> (cases Pat.matchList before (vs.take before.length) <;>
        cases Pat.matchList after (vs.drop (vs.length - after.length)) <;> simp_all)

/-! ## 区間の端と列挙 -/

theorem snoc_induction {α : Type} {motive : List α → Prop}
    (hnil : motive []) (hsnoc : ∀ xs x, motive xs → motive (xs ++ [x])) (xs : List α) :
    motive xs := by
  have h : ∀ ys : List α, motive ys.reverse := by
    intro ys
    induction ys with
    | nil => exact hnil
    | cons y ys ih => simpa using hsnoc ys.reverse y ih
  simpa using h xs.reverse

def LowerSpec (bounds : List Int) (v : Int) : Option Int → Prop
  | none => ∀ x ∈ bounds, v < x
  | some lo => lo ∈ bounds ∧ lo ≤ v ∧ ∀ x ∈ bounds, x ≤ v → x ≤ lo

def UpperSpec (bounds : List Int) (v : Int) : Option Int → Prop
  | none => ∀ x ∈ bounds, x ≤ v
  | some hi => hi ∈ bounds ∧ v < hi ∧ ∀ x ∈ bounds, v < x → hi ≤ x

theorem lowerEnd_spec (bounds : List Int) (v : Int) :
    LowerSpec bounds v (lowerEnd bounds v) := by
  induction bounds using snoc_induction with
  | hnil => simp [lowerEnd, LowerSpec]
  | hsnoc xs x ih =>
      simp only [lowerEnd, List.foldl_append, List.foldl_cons, List.foldl_nil]
      change LowerSpec (xs ++ [x]) v
        (if x ≤ v then some (((lowerEnd xs v).map (max x)).getD x) else lowerEnd xs v)
      cases he : lowerEnd xs v <;> simp only [he, LowerSpec] at ih
      · by_cases hx : x ≤ v <;> simp [hx, LowerSpec, List.mem_append] <;> grind
      · by_cases hx : x ≤ v <;> simp [hx, LowerSpec, List.mem_append, Int.max_def] <;> grind

theorem upperEnd_spec (bounds : List Int) (v : Int) :
    UpperSpec bounds v (upperEnd bounds v) := by
  induction bounds using snoc_induction with
  | hnil => simp [upperEnd, UpperSpec]
  | hsnoc xs x ih =>
      simp only [upperEnd, List.foldl_append, List.foldl_cons, List.foldl_nil]
      change UpperSpec (xs ++ [x]) v
        (if v < x then some (((upperEnd xs v).map (min x)).getD x) else upperEnd xs v)
      cases he : upperEnd xs v <;> simp only [he, UpperSpec] at ih
      · by_cases hx : v < x <;> simp [hx, UpperSpec, List.mem_append] <;> grind
      · by_cases hx : v < x <;> simp [hx, UpperSpec, List.mem_append, Int.min_def] <;> grind

theorem lowerEnd_some {bounds : List Int} {v lo : Int} (h : lowerEnd bounds v = some lo) :
    lo ∈ bounds ∧ lo ≤ v ∧ ∀ x ∈ bounds, x ≤ v → x ≤ lo := by
  simpa [h, LowerSpec] using lowerEnd_spec bounds v

theorem upperEnd_some {bounds : List Int} {v hi : Int} (h : upperEnd bounds v = some hi) :
    hi ∈ bounds ∧ v < hi ∧ ∀ x ∈ bounds, v < x → hi ≤ x := by
  simpa [h, UpperSpec] using upperEnd_spec bounds v

theorem lowerEnd_none {bounds : List Int} {v : Int} :
    lowerEnd bounds v = none ↔ ∀ x ∈ bounds, v < x := by
  constructor
  · intro h; simpa [h, LowerSpec] using lowerEnd_spec bounds v
  · intro h
    cases he : lowerEnd bounds v with
    | none => rfl
    | some lo => have hl := lowerEnd_some he; have := h lo hl.1; omega

theorem upperEnd_none {bounds : List Int} {v : Int} :
    upperEnd bounds v = none ↔ ∀ x ∈ bounds, x ≤ v := by
  constructor
  · intro h; simpa [h, UpperSpec] using upperEnd_spec bounds v
  · intro h
    cases he : upperEnd bounds v with
    | none => rfl
    | some hi => have hl := upperEnd_some he; have := h hi hl.1; omega

theorem lowerEnd_eq {bounds : List Int} {v lo : Int}
    (hm : lo ∈ bounds) (hl : lo ≤ v) (hmax : ∀ x ∈ bounds, x ≤ v → x ≤ lo) :
    lowerEnd bounds v = some lo := by
  cases he : lowerEnd bounds v with
  | none => have := lowerEnd_none.mp he lo hm; omega
  | some x =>
      have hx := lowerEnd_some he
      have := hmax x hx.1 hx.2.1
      have := hx.2.2 lo hm hl
      congr 1; omega

theorem upperEnd_eq {bounds : List Int} {v hi : Int}
    (hm : hi ∈ bounds) (hl : v < hi) (hmin : ∀ x ∈ bounds, v < x → hi ≤ x) :
    upperEnd bounds v = some hi := by
  cases he : upperEnd bounds v with
  | none => have := upperEnd_none.mp he hi hm; omega
  | some x =>
      have hx := upperEnd_some he
      have := hmin x hx.1 hx.2.1
      have := hx.2.2 hi hm hl
      congr 1; omega

@[simp] theorem mem_insertEnd (v x : Int) (xs : List Int) :
    v ∈ insertEnd x xs ↔ v = x ∨ v ∈ xs := by
  induction xs with
  | nil => simp [insertEnd]
  | cons y ys ih => simp only [insertEnd]; split <;> simp [ih, or_left_comm]

@[simp] theorem mem_sortEnds (v : Int) (xs : List Int) : v ∈ sortEnds xs ↔ v ∈ xs := by
  induction xs with
  | nil => simp [sortEnds]
  | cons x xs ih => simp [sortEnds, ih]

/-- 問いの端が含まれるなら、値を含む区間を列挙から取り出せる。 -/
theorem segments_cover {bounds : List Int} {a b v : Int}
    (ha : a ∈ bounds) (hb : b + 1 ∈ bounds) (hav : a ≤ v) (hvb : v ≤ b) :
    ∃ lo hi, (lo, hi) ∈ segments bounds ∧ a ≤ lo ∧ lo ≤ v ∧ v ≤ hi ∧ hi ≤ b := by
  have hlo : ∃ lo, lowerEnd bounds v = some lo := by
    cases he : lowerEnd bounds v with
    | none => have := lowerEnd_none.mp he a ha; omega
    | some lo => exact ⟨lo, rfl⟩
  have hhi : ∃ hi, upperEnd bounds v = some hi := by
    cases he : upperEnd bounds v with
    | none => have := upperEnd_none.mp he (b + 1) hb; omega
    | some hi => exact ⟨hi, rfl⟩
  obtain ⟨lo, hlo⟩ := hlo
  obtain ⟨next, hhi⟩ := hhi
  have hl := lowerEnd_some hlo
  have hu := upperEnd_some hhi
  have hal := hl.2.2 a ha hav
  have hnb := hu.2.2 (b + 1) hb (by omega)
  have hl' : lowerEnd bounds lo = some lo :=
    lowerEnd_eq hl.1 (by omega) (fun x hx hxlo => hl.2.2 x hx (by omega))
  have hu' : upperEnd bounds lo = some next := by
    apply upperEnd_eq hu.1 (by omega)
    intro x hx hxl
    have hvx : v < x := by
      by_cases hn : v < x
      · exact hn
      · have := hl.2.2 x hx (by omega)
        omega
    exact hu.2.2 x hx hvx
  refine ⟨lo, next - 1, ?_, hal, hl.2.1, by omega, by omega⟩
  apply List.mem_filterMap.mpr
  exact ⟨lo, by simpa using hl.1, by simp [intervalAt, hl', hu']⟩

/-! ## リストの前後の特殊化 -/

/-- 間のワイルドカードは束縛を加えず、照合の成功に影響しない。 -/
theorem padded_match (before after : List Pat) (xs : List Val)
    (h : before.length + after.length ≤ xs.length) :
    (Pat.matchList (before ++ List.replicate (xs.length - (before.length + after.length)) .wild ++ after) xs).isSome =
      ((Pat.matchList before (xs.take before.length)).isSome &&
       (Pat.matchList after (xs.drop (xs.length - after.length))).isSome) := by
  rw [List.append_assoc, matchList_split, matchList_split]
  have hm : ((xs.drop before.length).take (xs.length - (before.length + after.length))).length =
      xs.length - (before.length + after.length) := by simp; omega
  have hw : (Pat.matchList (List.replicate (xs.length - (before.length + after.length)) .wild)
      ((xs.drop before.length).take (xs.length - (before.length + after.length)))).isSome = true := by
    apply matchList_wild <;> simp [isWild, hm]
  simp only [List.length_replicate, hw, Bool.true_and, List.drop_drop]
  have he : before.length + (xs.length - (before.length + after.length)) = xs.length - after.length := by omega
  rw [he]

/-- 長いリストで再帰に渡す値の並び。 -/
def longValues (front back : Nat) (xs : List Val) : List Val :=
  xs.take front ++ xs.drop (xs.length - back)

theorem longValues_length {front back : Nat} {xs : List Val}
    (h : front + back ≤ xs.length) : (longValues front back xs).length = front + back := by
  simp [longValues]; omega

theorem longValues_take {front back n : Nat} {xs : List Val}
    (h : front + back ≤ xs.length) (hn : n ≤ front) :
    (longValues front back xs).take n = xs.take n := by
  rw [longValues, List.take_append_of_le_length (by simp; omega), List.take_take]
  congr 1; omega

theorem longValues_suffix {front back n : Nat} {xs : List Val}
    (h : front + back ≤ xs.length) (hn : n ≤ back) :
    (longValues front back xs).drop ((longValues front back xs).length - n) =
      xs.drop (xs.length - n) := by
  rw [longValues_length h, longValues, List.drop_append]
  have hz : (xs.take front).drop (front + back - n) = [] := by
    apply List.drop_eq_nil_iff.mpr; simp; omega
  rw [hz, List.nil_append, List.length_take, List.drop_drop]
  congr 1; omega

theorem longValues_inhabits {P : Program} {a : Ty} {xs : List Val} {front back : Nat}
    (hx : InhabitsEach P a xs) (h : front + back ≤ xs.length) :
    InhabitsAll P (List.replicate (front + back) a) (longValues front back xs) := by
  have hl := inhabitsEach_all (inhabitsEach_take hx front)
  have hr := inhabitsEach_all (inhabitsEach_drop hx (xs.length - back))
  have hh := inhabitsAll_append hl hr
  simpa [longValues, List.replicate_append_replicate, List.length_take, List.length_drop,
    Nat.min_eq_left (by omega : front ≤ xs.length), Nat.sub_sub_self (by omega : back ≤ xs.length)] using hh

/-- 前後の最大長を増やしても、リストの照合の成否は変わらない。 -/
theorem long_match (before after : List Pat) (r : ListRest) (xs : List Val)
    (front back : Nat) (h : front + back ≤ xs.length)
    (hb : before.length ≤ front) (ha : after.length ≤ back) :
    (Pat.matchList (before ++ List.replicate (front + back - (before.length + after.length)) .wild ++ after)
      (longValues front back xs)).isSome =
      (Pat.matchVal (.list before (some r) after) (.list xs)).isSome := by
  have hc : before.length + after.length ≤ xs.length := by omega
  have hp := padded_match before after (longValues front back xs) (by rw [longValues_length h]; omega)
  rw [longValues_take h hb, longValues_suffix h ha, longValues_length h] at hp
  simpa [matchVal_list, hc] using hp

def ListBoundsSpec (column : List Pat) (bounds : Nat × Nat × Nat) : Prop :=
  ∀ before rest after, Pat.list before rest after ∈ column →
    match rest with
    | none => before.length + after.length + 1 ≤ bounds.1
    | some _ => before.length ≤ bounds.2.1 ∧ after.length ≤ bounds.2.2

theorem listBounds_spec (column : List Pat) : ListBoundsSpec column (listBounds column) := by
  induction column using snoc_induction with
  | hnil => simp [ListBoundsSpec]
  | hsnoc xs p ih =>
      simp only [listBounds, List.foldl_append, List.foldl_cons, List.foldl_nil]
      change ListBoundsSpec (xs ++ [p])
        (match p with
        | .list before none after => (max (listBounds xs).1 (before.length + after.length + 1), (listBounds xs).2)
        | .list before (some _) after => ((listBounds xs).1,
            max (listBounds xs).2.1 before.length, max (listBounds xs).2.2 after.length)
        | _ => listBounds xs)
      intro before rest after hm
      simp only [List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | rfl
      · have hh := ih before rest after hm
        cases p <;> cases rest <;> simp_all [ListBoundsSpec]
        all_goals split <;> simp_all <;> omega
      · cases rest <;> simp <;> omega

/-! ## 値を表す形と照合の復元 -/

inductive Represents : Shape → Val → List Val → Prop
  | other (v) : Represents .other v []
  | future (d v) : Represents (.future d) v []
  | con (c fields ts xs) (hl : fields.length = xs.length) :
      Represents (.con c fields) (.con c ts xs) xs
  | boolean (b) : Represents (.boolean b) (.const (.boolean b)) []
  | unit : Represents .unit (.const .unit) []
  | string (s) : Represents (.string s) (.const (.string s)) []
  | integer (lo hi : Int) (n : Integer64Value) (hl : lo ≤ n.toInt) (hh : n.toInt ≤ hi) :
      Represents (.interval false lo hi) (.const (.integer n)) []
  | character (lo hi : Int) (c : Char) (hl : lo ≤ Int.ofNat c.toNat) (hh : Int.ofNat c.toNat ≤ hi) :
      Represents (.interval true lo hi) (.const (.character c)) []
  | exact (a xs) : Represents (.exact xs.length a) (.list xs) xs
  | long (a min front back xs) (hm : min ≤ xs.length) (hf : front + back ≤ min) :
      Represents (.long min front back a) (.list xs) (longValues front back xs)

theorem Represents.length {s v xs} (h : Represents s v xs) : s.fields.length = xs.length := by
  cases h with
  | long a min front back xs hm hf => simpa [Shape.fields] using (longValues_length (by omega : front + back ≤ xs.length)).symm
  | _ => simp [Shape.fields, *]

theorem interval_integer_sound {p : Pat} {a b : Int} {n : Integer64Value}
    (h : interval (.base .integer) p = some (a, b)) (ha : a ≤ n.toInt) (hb : n.toInt ≤ b) :
    (Pat.matchVal p (.const (.integer n))).isSome = true := by
  cases p with
  | const c => cases c <;> simp_all [interval, Pat.matchVal, Const.matches, Option.filter] <;> omega
  | range lo hi =>
      cases lo <;> cases hi <;> simp_all [interval, Pat.matchVal, Const.inRange, Option.filter] <;> omega
  | _ => simp [interval] at h

theorem interval_character_sound {p : Pat} {a b : Int} {c : Char}
    (h : interval (.base .character) p = some (a, b))
    (ha : a ≤ Int.ofNat c.toNat) (hb : Int.ofNat c.toNat ≤ b) :
    (Pat.matchVal p (.const (.character c))).isSome = true := by
  cases p with
  | const k =>
      cases k <;> simp_all [interval, Pat.matchVal, Const.matches, Option.filter]
      rename_i k
      have he : k.toNat = c.toNat := by omega
      exact Char.toNat_inj.mp he
  | range lo hi =>
      cases lo <;> cases hi <;> simp_all [interval, Pat.matchVal, Const.inRange, Option.filter] <;> omega
  | _ => simp [interval] at h

theorem Represents.restore {s : Shape} {v : Val} {xs : List Val}
    (hr : Represents s v xs) {p : Pat} {ps : List Pat}
    (hs : specialize p s = some ps) (hm : (Pat.matchList ps xs).isSome = true) :
    (Pat.matchVal p v).isSome = true := by
  by_cases hw : isWild p = true
  · exact matchVal_wild hw v
  have hw' : isWild p = false := by cases he : isWild p <;> simp_all
  cases hr with
  | other v => cases p <;> simp_all [specialize, isWild]
  | future d v => cases p <;> simp_all [specialize, isWild]
  | con c fields ts xs hl =>
      cases p <;> simp [specialize, isWild] at hs hw'
      obtain ⟨⟨rfl, _⟩, rfl⟩ := hs
      simpa [Pat.matchVal] using hm
  | boolean b =>
      cases p <;> simp [specialize, isWild] at hs hw'
      rename_i k
      cases k <;> simp at hs
      obtain ⟨rfl, rfl⟩ := hs
      simp [Pat.matchVal, Const.matches]
  | unit =>
      cases p <;> simp [specialize, isWild] at hs hw'
      rename_i k
      cases k <;> simp at hs
      simp [Pat.matchVal, Const.matches]
  | string b =>
      cases p <;> simp [specialize, isWild] at hs hw'
      rename_i k
      cases k <;> simp at hs
      obtain ⟨rfl, rfl⟩ := hs
      simp [Pat.matchVal, Const.matches]
  | integer lo hi n hl hh =>
      simp only [specialize, hw', Bool.false_eq_true, ↓reduceIte] at hs
      change (interval (.base .integer) p).bind (fun ab => if ab.1 ≤ lo ∧ hi ≤ ab.2 then some [] else none) = some ps at hs
      cases he : interval (.base .integer) p with
      | none => simp [he] at hs
      | some ab =>
          obtain ⟨a, b⟩ := ab
          simp [he] at hs
          exact interval_integer_sound he (by omega) (by omega)
  | character lo hi c hl hh =>
      simp only [specialize, hw', Bool.false_eq_true, ↓reduceIte] at hs
      change (interval (.base .character) p).bind (fun ab => if ab.1 ≤ lo ∧ hi ≤ ab.2 then some [] else none) = some ps at hs
      cases he : interval (.base .character) p with
      | none => simp [he] at hs
      | some ab =>
          obtain ⟨a, b⟩ := ab
          simp [he] at hs
          exact interval_character_sound he (by omega) (by omega)
  | exact a xs =>
      cases p <;> simp [specialize, isWild] at hs hw'
      rename_i before rest after
      cases rest with
      | none =>
          simp at hs
          obtain ⟨hc, rfl⟩ := hs
          have hp := padded_match before after xs (by omega)
          rw [List.append_assoc] at hp
          rw [hp] at hm
          simpa [matchVal_list, hc, Bool.and_assoc] using hm
      | some r =>
          simp at hs
          obtain ⟨hc, rfl⟩ := hs
          have hp := padded_match before after xs hc
          rw [List.append_assoc] at hp
          rw [hp] at hm
          simpa [matchVal_list, hc, Bool.and_assoc] using hm
  | long a min front back xs hmin hfb =>
      cases p <;> simp [specialize, isWild] at hs hw'
      rename_i before rest after
      cases rest with
      | none => simp at hs
      | some r =>
          simp at hs
          obtain ⟨hc, rfl⟩ := hs
          have hp := long_match before after r xs front back (by omega) hc.2.1 hc.2.2
          rw [List.append_assoc] at hp
          rwa [hp] at hm

/-- ワイルドカードの問いは、選んだ形の引数数だけワイルドカードを渡す。 -/
theorem specialize_wild {q : Pat} {s : Shape} {v : Val} {xs : List Val}
    (hq : isWild q = true) (hr : Represents s v xs) :
    ∃ ps, specialize q s = some ps ∧ (Pat.matchList ps xs).isSome = true := by
  refine ⟨List.replicate s.fields.length .wild, by simp [specialize, hq], ?_⟩
  simp [hr.length]

theorem integer_interval_of_match {P : Program} {q : Pat} {n : Integer64Value}
    (hw : isWild q = false) (hc : compatible P (.base .integer) q = true)
    (hm : (Pat.matchVal q (.const (.integer n))).isSome = true) :
    ∃ a b, interval (.base .integer) q = some (a, b) ∧ a ≤ n.toInt ∧ n.toInt ≤ b := by
  cases q with
  | const c =>
      cases c <;> simp_all [isWild, compatible, Pat.matchVal, Const.matches]
      exact ⟨n.toInt, n.toInt, by simp [interval, hm], by omega, by omega⟩
  | range a b =>
      cases a <;> cases b <;> simp_all [isWild, compatible, Pat.matchVal, Const.inRange]
      rename_i a b
      exact ⟨a.toInt, b.toInt, by simp [interval, Option.filter, show a.toInt ≤ b.toInt by omega], hm.1, hm.2⟩
  | _ => simp_all [isWild, compatible]

theorem character_interval_of_match {P : Program} {q : Pat} {c : Char}
    (hw : isWild q = false) (hc : compatible P (.base .character) q = true)
    (hm : (Pat.matchVal q (.const (.character c))).isSome = true) :
    ∃ a b, interval (.base .character) q = some (a, b) ∧ a ≤ (c.toNat : Int) ∧ (c.toNat : Int) ≤ b := by
  cases q with
  | const k =>
      cases k <;> simp_all [isWild, compatible, Pat.matchVal, Const.matches]
      exact ⟨(c.toNat : Int), (c.toNat : Int), by simp [interval], by omega, by omega⟩
  | range a b =>
      cases a <;> cases b <;> simp_all [isWild, compatible, Pat.matchVal, Const.inRange]
      rename_i a b
      exact ⟨(a.toNat : Int), (b.toNat : Int),
        by simp [interval, Option.filter, show a.toNat ≤ b.toNat by omega], by omega, by omega⟩
  | _ => simp_all [isWild, compatible]

/-- 分割の区間の内部に、別の分割端はない。 -/
theorem segments_refine {bounds : List Int} {lo hi n x : Int}
    (hs : (lo, hi) ∈ segments bounds) (hl : lo ≤ n) (hh : n ≤ hi) (hx : x ∈ bounds) :
    (x ≤ n → x ≤ lo) ∧ (n < x → hi < x) := by
  obtain ⟨v, _, he⟩ := List.mem_filterMap.mp hs
  unfold intervalAt at he
  cases helo : lowerEnd bounds v with
  | none => simp [helo] at he
  | some l =>
    cases hehi : upperEnd bounds v with
    | none => simp [helo, hehi] at he
    | some h =>
      simp [helo, hehi] at he
      have hlow := lowerEnd_some helo
      have hupp := upperEnd_some hehi
      constructor
      · intro hxn
        by_cases hxv : x ≤ v
        · have := hlow.2.2 x hx hxv; omega
        · have := hupp.2.2 x hx (by omega); omega
      · intro hnx
        by_cases hxv : x ≤ v
        · have := hlow.2.2 x hx hxv; omega
        · have := hupp.2.2 x hx (by omega); omega

/-- 列挙した区間の両端は元の境界に由来する。 -/
theorem segments_ends {bounds : List Int} {lo hi : Int}
    (hs : (lo, hi) ∈ segments bounds) :
    lo ∈ bounds ∧ hi + 1 ∈ bounds ∧ lo ≤ hi := by
  obtain ⟨v, _, he⟩ := List.mem_filterMap.mp hs
  unfold intervalAt at he
  cases hl : lowerEnd bounds v with
  | none => simp [hl] at he
  | some l =>
    cases hh : upperEnd bounds v with
    | none => simp [hl, hh] at he
    | some h =>
      simp only [hl, hh, Option.pure_def] at he
      have hlow := lowerEnd_some hl
      have hupp := upperEnd_some hh
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨hlow.1, by simpa using hupp.1, by omega⟩

/-- 同じ値を含む最小区間は一つである。 -/
theorem segments_unique {bounds : List Int} {lo hi lo' hi' n : Int}
    (hs : (lo, hi) ∈ segments bounds) (hs' : (lo', hi') ∈ segments bounds)
    (hl : lo ≤ n) (hh : n ≤ hi) (hl' : lo' ≤ n) (hh' : n ≤ hi') :
    (lo, hi) = (lo', hi') := by
  have ends := segments_ends hs
  have ends' := segments_ends hs'
  have a := (segments_refine hs hl hh ends'.1).1 hl'
  have b := (segments_refine hs' hl' hh' ends.1).1 hl
  have c := (segments_refine hs hl hh ends'.2.1).2 (by omega)
  have d := (segments_refine hs' hl' hh' ends.2.1).2 (by omega)
  congr 1 <;> omega

/-- 有界整数の各値は、全域内の最小区間のちょうど一つに属する。 -/
theorem integer_partition_unique (column : List Pat) (n : Integer64Value) :
    ∃ atom, (atom ∈ integerAtoms column ∧ atom.1 ≤ n.toInt ∧ n.toInt ≤ atom.2) ∧
      ∀ other, (other ∈ integerAtoms column ∧ other.1 ≤ n.toInt ∧ n.toInt ≤ other.2) → other = atom := by
  have bounds := n.toInt_bounds
  have ends (x : Int) (hx : x ∈ [min64, max64 + 1]) : x ∈ integerBounds column :=
    List.mem_append_left _ hx
  obtain ⟨lo, hi, hs, hmin, hl, hh, hmax⟩ :=
    segments_cover (ends min64 (by simp)) (ends (max64 + 1) (by simp)) bounds.1 bounds.2
  refine ⟨(lo, hi), ⟨List.mem_filter.mpr ⟨hs, by simp [hmin, hmax]; omega⟩, hl, hh⟩, ?_⟩
  intro (lo', hi') h
  exact segments_unique (List.mem_filter.mp h.1).1 hs h.2.1 h.2.2 hl hh

/-- 問いに照合する値を含む最小区間は、その問いの全体にも含まれる。 -/
theorem integer_atom_query {column : List Pat} {q : Pat} {a b lo hi n : Int}
    (hq : q ∈ column) (hqint : interval (.base .integer) q = some (a, b))
    (hs : (lo, hi) ∈ integerAtoms column) (hl : lo ≤ n) (hh : n ≤ hi)
    (ha : a ≤ n) (hb : n ≤ b) : a ≤ lo ∧ hi ≤ b := by
  have hm := List.mem_filterMap.mpr ⟨q, hq, hqint⟩
  have ends (x : Int) (hx : x ∈ [a, b + 1]) : x ∈ integerBounds column :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨(a, b), hm, hx⟩)
  have hseg := (List.mem_filter.mp hs).1
  exact ⟨(segments_refine hseg hl hh (ends a (by simp))).1 ha,
    by have := (segments_refine hseg hl hh (ends (b + 1) (by simp))).2 (by omega); omega⟩

/-- 区間の被覆は、その区間の各値について元の列の被覆と同値である。 -/
theorem integer_covered_iff {column : List Pat} {lo hi n : Int}
    (hs : (lo, hi) ∈ integerAtoms column) (hl : lo ≤ n) (hh : n ≤ hi) :
    integerCovered column lo hi = true ↔
      ∃ q ∈ column, ∃ a b, interval (.base .integer) q = some (a, b) ∧ a ≤ n ∧ n ≤ b := by
  constructor
  · intro h
    obtain ⟨⟨a, b⟩, hm, hc⟩ := List.any_eq_true.mp h
    obtain ⟨q, hq, he⟩ := List.mem_filterMap.mp hm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨q, hq, a, b, he, by omega, by omega⟩
  · rintro ⟨q, hq, a, b, he, ha, hb⟩
    have h := integer_atom_query hq he hs hl hh ha hb
    exact List.any_eq_true.mpr ⟨(a, b), List.mem_filterMap.mpr ⟨q, hq, he⟩, by simp [h.1, h.2]⟩

/-- 全域が覆われる場合に限って other を除く。 -/
theorem integer_full_no_other (column : List Pat) :
    integerHasOther column = false ↔
      ∀ n : Integer64Value, ∃ q ∈ column, ∃ a b,
        interval (.base .integer) q = some (a, b) ∧ a ≤ n.toInt ∧ n.toInt ≤ b := by
  constructor
  · intro h n
    obtain ⟨⟨lo, hi⟩, hs, _⟩ := integer_partition_unique column n
    apply (integer_covered_iff hs.1 hs.2.1 hs.2.2).mp
    have hn := List.any_eq_false.mp h (lo, hi) hs.1
    simpa using hn
  · intro h
    apply List.any_eq_false.mpr
    intro (lo, hi) hs
    have hb := (List.mem_filter.mp hs).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    let n : Integer64Value := ⟨lo, hb.1.1, by omega⟩
    have hc := (integer_covered_iff hs (n := lo) (by omega) hb.1.2).mpr (h n)
    simp [hc]

/-- some は列挙する被覆区間、none はどの区間パターンにも照合しない残り。 -/
def IntegerAtomRepresents (column : List Pat) (n : Integer64Value) :
    Option (Int × Int) → Prop
  | some (lo, hi) => (lo, hi) ∈ integerAtoms column ∧
      integerCovered column lo hi = true ∧ lo ≤ n.toInt ∧ n.toInt ≤ hi
  | none => integerHasOther column = true ∧
      ¬ ∃ q ∈ column, ∃ a b, interval (.base .integer) q = some (a, b) ∧
        a ≤ n.toInt ∧ n.toInt ≤ b

/-- 各値は、列挙する小区間か other のちょうど一つへ入る。 -/
theorem integer_atoms_partition (column : List Pat) (n : Integer64Value) :
    ∃ atom, IntegerAtomRepresents column n atom ∧
      ∀ other, IntegerAtomRepresents column n other → other = atom := by
  obtain ⟨⟨lo, hi⟩, hs, unique⟩ := integer_partition_unique column n
  have equiv := integer_covered_iff hs.1 hs.2.1 hs.2.2
  by_cases hc : integerCovered column lo hi = true
  · refine ⟨some (lo, hi), ⟨hs.1, hc, hs.2⟩, ?_⟩
    intro other hr
    cases other with
    | none => exact False.elim (hr.2 (equiv.mp hc))
    | some atom =>
      exact congrArg some (unique atom ⟨hr.1, hr.2.2⟩)
  · have ho : integerHasOther column = true :=
      List.any_eq_true.mpr ⟨(lo, hi), hs.1, by simp [hc]⟩
    refine ⟨none, ⟨ho, fun h => hc (equiv.mpr h)⟩, ?_⟩
    intro other hr
    cases other with
    | none => rfl
    | some atom =>
      have he := unique atom ⟨hr.1, hr.2.2⟩
      cases atom
      cases he
      exact False.elim (hc hr.2.1)

/-- 全域内の値には、列挙済みの被覆区間か、実際に必要な other がある。 -/
theorem integer_shapes_complete (P : Program) (ctors : DataName → List ConName)
    (column : List Pat) (n : Integer64Value) :
    ∃ s, s ∈ shapes P ctors (.base .integer) column ∧
      Represents s (.const (.integer n)) [] := by
  obtain ⟨⟨lo, hi⟩, hs, _⟩ := integer_partition_unique column n
  by_cases hc : integerCovered column lo hi = true
  · refine ⟨.interval false lo hi, ?_, .integer lo hi n hs.2.1 hs.2.2⟩
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨(lo, hi), List.mem_filter.mpr ⟨hs.1, hc⟩, rfl⟩
  · have ho : integerHasOther column = true :=
      List.any_eq_true.mpr ⟨(lo, hi), hs.1, by simp [hc]⟩
    exact ⟨.other, by simp [shapes, ho], .other _⟩

/-- 整数のパターンから得た区間の端は、必ず値域内にある。 -/
theorem integer_interval_bounds {q : Pat} {a b : Int}
    (h : interval (.base .integer) q = some (a, b)) : min64 ≤ a ∧ b ≤ max64 := by
  cases q <;> simp [interval, Option.filter] at h
  case const c =>
    cases c <;> simp at h
    rename_i n
    obtain ⟨rfl, rfl⟩ := h
    exact n.toInt_bounds
  case range l r =>
    cases l <;> cases r <;> simp at h
    rename_i l r
    obtain ⟨_, rfl, rfl⟩ := h
    exact ⟨l.toInt_bounds.1, r.toInt_bounds.2⟩

/-- 入力の区間を覆う最小区間を、分割したまま取り出す。 -/
theorem shapes_interval_cover (P : Program) (ctors : DataName → List ConName)
    (column : List Pat) (q : Pat) (a b n : Int)
    (hq : q ∈ column) (hi : interval (.base .integer) q = some (a, b))
    (ha : a ≤ n) (hb : n ≤ b) :
    ∃ lo hh, Shape.interval false lo hh ∈ shapes P ctors (.base .integer) column ∧
      lo ≤ n ∧ n ≤ hh ∧ a ≤ lo ∧ hh ≤ b := by
  have bounds := integer_interval_bounds hi
  let value : Integer64Value := ⟨n, by omega, by omega⟩
  obtain ⟨⟨lo, hh⟩, hs, _⟩ := integer_partition_unique column value
  have he := integer_atom_query hq hi hs.1 hs.2.1 hs.2.2 ha hb
  refine ⟨lo, hh, ?_, hs.2.1, hs.2.2, he.1, he.2⟩
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨(lo, hh), List.mem_filter.mpr ⟨hs.1,
    (integer_covered_iff hs.1 hs.2.1 hs.2.2).mpr ⟨q, hq, a, b, hi, ha, hb⟩⟩, rfl⟩

theorem char_scalar (c : Char) :
    (c.toNat : Int) < 55296 ∨ 57343 < (c.toNat : Int) := by
  have hc := c.valid
  change c.toNat < 55296 ∨ 57343 < c.toNat ∧ c.toNat < 1114112 at hc
  omega

/-- 全ての Char は、サロゲートを含まない列挙済みの区間に属する。 -/
theorem char_partition_cover (column : List Pat) (c : Char) :
    ∃ lo hi, (lo, hi) ∈ charPartition column ∧ lo ≤ (c.toNat : Int) ∧ (c.toNat : Int) ≤ hi := by
  have hc := c.valid
  change c.toNat < 55296 ∨ 57343 < c.toNat ∧ c.toNat < 1114112 at hc
  have hb (x : Int) (h : x ∈ ([0, 0xD800, 0xE000, 0x110000] : List Int)) :
      x ∈ charBounds column := List.mem_append_left _ h
  have hz := hb 0 (by simp)
  have he := hb 0x110000 (by simp)
  obtain ⟨lo, hi, hs, hlo, hlc, hch, hhi⟩ :=
    segments_cover hz (b := 0x10FFFF) (by simpa using he)
      (v := (c.toNat : Int)) (by omega) (by omega)
  have hscalar : hi < 0xD800 ∨ 0xE000 ≤ lo := by
    rcases hc with hc | hc
    · have := (segments_refine hs hlc hch (hb 0xD800 (by simp))).2 (by omega)
      exact Or.inl (by omega)
    · have := (segments_refine hs hlc hch (hb 0xE000 (by simp))).1 (by omega)
      exact Or.inr this
  exact ⟨lo, hi, List.mem_filter.mpr ⟨hs, by simp [hlo, hscalar]; omega⟩, hlc, hch⟩

/-- 問いの端も分割に含まれるため、値を含む区間全体が問いの範囲内にある。 -/
theorem char_partition_query {column : List Pat} {q : Pat} {a b : Int} {c : Char}
    (hq : q ∈ column) (hi : interval (.base .character) q = some (a, b))
    (ha : a ≤ (c.toNat : Int)) (hb : (c.toNat : Int) ≤ b) :
    ∃ lo hh, (lo, hh) ∈ charPartition column ∧ lo ≤ (c.toNat : Int) ∧
      (c.toNat : Int) ≤ hh ∧ a ≤ lo ∧ hh ≤ b := by
  obtain ⟨lo, hh, hs, hl, hu⟩ := char_partition_cover column c
  have hm := List.mem_filterMap.mpr ⟨q, hq, hi⟩
  have ends : ∀ x ∈ ([a, b + 1] : List Int), x ∈ charBounds column := by
    intro x hx
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨(a,b), hm, hx⟩)
  have hal := (segments_refine (List.mem_filter.mp hs).1 hl hu (ends a (by simp))).1 ha
  have hhb := (segments_refine (List.mem_filter.mp hs).1 hl hu (ends (b+1) (by simp))).2 (by omega)
  exact ⟨lo, hh, hs, hl, hu, hal, by omega⟩

/-- 先頭の値の照合を、形の引数の照合に移すための全前提。 -/
def ShapeStep (P : Program) (ctors : DataName → List ConName) (ty : Ty)
    (column : List Pat) (q : Pat) (v : Val) : Prop :=
  ∃ s xs ps, s ∈ shapes P ctors ty column ∧ Represents s v xs ∧
    InhabitsAll P s.fields xs ∧ specialize q s = some ps ∧ (Pat.matchList ps xs).isSome = true

theorem shapeStep_wild {P : Program} {ctors : DataName → List ConName} {ty : Ty}
    {column : List Pat} {q : Pat} {v : Val} {s : Shape} {xs : List Val}
    (hs : s ∈ shapes P ctors ty column) (hr : Represents s v xs)
    (hi : InhabitsAll P s.fields xs) (hw : isWild q = true) :
    ShapeStep P ctors ty column q v := by
  obtain ⟨ps, hp, hm⟩ := specialize_wild hw hr
  exact ⟨s, xs, ps, hs, hr, hi, hp, hm⟩

theorem shapeStep_other {P : Program} {ctors : DataName → List ConName} {ty : Ty}
    {column : List Pat} {q : Pat} {v : Val}
    (hs : Shape.other ∈ shapes P ctors ty column) (hw : isWild q = true) :
    ShapeStep P ctors ty column q v :=
  shapeStep_wild hs (.other v) .nil hw

theorem shapeStep_integer {P : Program} {ctors : DataName → List ConName}
    {column : List Pat} {q : Pat} {n : Integer64Value}
    (hq : q ∈ column) (hc : compatible P (.base .integer) q = true)
    (hm : (Pat.matchVal q (.const (.integer n))).isSome = true) :
    ShapeStep P ctors (.base .integer) column q (.const (.integer n)) := by
  by_cases hw : isWild q = true
  · obtain ⟨s, hs, hr⟩ := integer_shapes_complete P ctors column n
    exact shapeStep_wild hs hr (by cases hr <;> exact .nil) hw
  have hw' : isWild q = false := by cases he : isWild q <;> simp_all
  obtain ⟨a,b, hi, ha,hb⟩ := integer_interval_of_match hw' hc hm
  obtain ⟨lo,hh, hs,hl,hu,hal,hhb⟩ := shapes_interval_cover P ctors column q a b n.toInt hq hi ha hb
  refine ⟨.interval false lo hh, [], [], hs, .integer lo hh n hl hu, .nil, ?_, rfl⟩
  simp [specialize, hw', hi, hal, hhb]

theorem shapeStep_character {P : Program} {ctors : DataName → List ConName}
    {column : List Pat} {q : Pat} {c : Char}
    (hq : q ∈ column) (hc : compatible P (.base .character) q = true)
    (hm : (Pat.matchVal q (.const (.character c))).isSome = true) :
    ShapeStep P ctors (.base .character) column q (.const (.character c)) := by
  by_cases hw : isWild q = true
  · obtain ⟨lo, hi, hs, hl, hh⟩ := char_partition_cover column c
    exact shapeStep_wild (List.mem_map.mpr ⟨(lo, hi), hs, rfl⟩) (.character lo hi c hl hh) .nil hw
  have hw' : isWild q = false := by cases he : isWild q <;> simp_all
  obtain ⟨a,b, hi, ha,hb⟩ := character_interval_of_match hw' hc hm
  obtain ⟨lo,hh, hs,hl,hu,hal,hhb⟩ := char_partition_query hq hi ha hb
  refine ⟨.interval true lo hh, [], [], List.mem_map.mpr ⟨(lo,hh), hs, rfl⟩,
    .character lo hh c hl hu, .nil, ?_, rfl⟩
  simp [specialize, hw', hi, hal, hhb]

theorem shapeStep_list {P : Program} {ctors : DataName → List ConName}
    {a : Ty} {column : List Pat} {q : Pat} {xs : List Val}
    (hq : q ∈ column) (hc : compatible P (.list a) q = true)
    (hx : InhabitsEach P a xs) (hm : (Pat.matchVal q (.list xs)).isSome = true) :
    ShapeStep P ctors (.list a) column q (.list xs) := by
  let bounds := listBounds column
  let min := max bounds.1 (bounds.2.1 + bounds.2.2)
  have hfront : bounds.2.1 + bounds.2.2 ≤ min := Nat.le_max_right _ _
  have hexact : bounds.1 ≤ min := Nat.le_max_left _ _
  by_cases hlen : xs.length < min
  · have hs : Shape.exact xs.length a ∈ shapes P ctors (.list a) column := by
      simp only [shapes, List.mem_append]
      left
      apply List.mem_map.mpr
      exact ⟨xs.length, List.mem_range.mpr hlen, rfl⟩
    have hr : Represents (.exact xs.length a) (.list xs) xs := .exact a xs
    have hi : InhabitsAll P (Shape.exact xs.length a).fields xs := by
      simpa [Shape.fields] using inhabitsEach_all hx
    by_cases hw : isWild q = true
    · exact shapeStep_wild hs hr hi hw
    have hw' : isWild q = false := by cases he : isWild q <;> simp_all
    cases q <;> simp [isWild, compatible] at hc hw'
    rename_i before rest after
    have hmc := hm
    simp only [matchVal_list, Bool.and_eq_true, decide_eq_true_eq] at hmc
    have hcount : before.length + after.length ≤ xs.length := by
      cases rest <;> simp_all <;> omega
    refine ⟨.exact xs.length a, xs,
      before ++ List.replicate (xs.length - (before.length + after.length)) .wild ++ after,
      hs, hr, hi, ?_, ?_⟩
    · simp [specialize, isWild, hmc.1.1]
    · rw [padded_match before after xs hcount]
      simp [hmc.1.2, hmc.2]
  · have hmin : min ≤ xs.length := by omega
    have hs : Shape.long min bounds.2.1 bounds.2.2 a ∈ shapes P ctors (.list a) column := by
      simp [shapes, min, bounds]
    have hr : Represents (.long min bounds.2.1 bounds.2.2 a) (.list xs)
        (longValues bounds.2.1 bounds.2.2 xs) := .long a min _ _ xs hmin hfront
    have hi : InhabitsAll P (Shape.long min bounds.2.1 bounds.2.2 a).fields
        (longValues bounds.2.1 bounds.2.2 xs) :=
      longValues_inhabits hx (by omega)
    by_cases hw : isWild q = true
    · exact shapeStep_wild hs hr hi hw
    have hw' : isWild q = false := by cases he : isWild q <;> simp_all
    cases q <;> simp [isWild, compatible] at hc hw'
    rename_i before rest after
    have hbound := listBounds_spec column before rest after hq
    have hmc := hm
    simp only [matchVal_list, Bool.and_eq_true, decide_eq_true_eq] at hmc
    cases rest with
    | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hmc
        change before.length + after.length + 1 ≤ bounds.1 at hbound
        omega
    | some r =>
        change before.length ≤ bounds.2.1 ∧ after.length ≤ bounds.2.2 at hbound
        have hcount : before.length + after.length ≤ min := by omega
        refine ⟨.long min bounds.2.1 bounds.2.2 a, longValues bounds.2.1 bounds.2.2 xs,
          before ++ List.replicate (bounds.2.1 + bounds.2.2 - (before.length + after.length)) .wild ++ after,
          hs, hr, hi, ?_, ?_⟩
        · simp [specialize, isWild, hbound, hcount]
        · rwa [long_match before after r xs _ _ (by omega) hbound.1 hbound.2]

theorem shapeStep_con {P : Program} {ctors : DataName → List ConName}
    {column : List Pat} {q : Pat} {c : ConName} {cd : ConDecl} {ts tys : List Ty} {xs : List Val}
    (hctors : CtorsComplete P ctors) (hdecl : P.cons c = some cd) (hn : cd.ntys = ts.length)
    (hx : InhabitsAll P (cd.args.map (Ty.subst ts [])) xs)
    (hc : compatible P (.data cd.data ts) q = true)
    (hm : (Pat.matchVal q (.con c tys xs)).isSome = true) :
    ShapeStep P ctors (.data cd.data ts) column q (.con c tys xs) := by
  let fields := substTys ts cd.args
  have hf : conFields P cd.data ts c = some fields := by simp [conFields, hdecl, hn, fields]
  have hi : InhabitsAll P fields xs := by
    apply inhabitsAll_erase_transfer hx
    simp only [fields, substTys, eraseTys_map, List.map_map]
    apply List.map_congr_left
    intro a _
    exact erase_subst_raw ts a
  have hs : Shape.con c fields ∈ shapes P ctors (.data cd.data ts) column := by
    apply List.mem_map.mpr
    exact ⟨c, hctors c cd hdecl, by simp [hf]⟩
  have hr : Represents (.con c fields) (.con c tys xs) xs := .con c fields tys xs (inhabitsAll_length hi)
  by_cases hw : isWild q = true
  · exact shapeStep_wild hs hr hi hw
  have hw' : isWild q = false := by cases he : isWild q <;> simp_all
  cases q <;> simp [isWild, compatible] at hc hw'
  rename_i d ps
  simp only [Pat.matchVal] at hm
  split at hm
  · rename_i he
    subst d
    have hp : ps.length = fields.length := by
      have hl := matchList_length hm
      exact hl.trans hr.length.symm
    exact ⟨.con c fields, xs, ps, hs, hr, hi, by simp [specialize, isWild, hp], hm⟩
  · simp_all

theorem shapeStep_boolean {P : Program} {ctors : DataName → List ConName}
    {column : List Pat} {q : Pat} {b : Bool}
    (hc : compatible P (.base .boolean) q = true)
    (hm : (Pat.matchVal q (.const (.boolean b))).isSome = true) :
    ShapeStep P ctors (.base .boolean) column q (.const (.boolean b)) := by
  have hs : Shape.boolean b ∈ shapes P ctors (.base .boolean) column := by cases b <;> simp [shapes]
  by_cases hw : isWild q = true
  · exact shapeStep_wild hs (.boolean b) .nil hw
  have hw' : isWild q = false := by cases he : isWild q <;> simp_all
  cases q <;> simp [compatible, isWild] at hc hw'
  rename_i k
  cases k <;> simp at hc
  simp [Pat.matchVal, Const.matches] at hm
  subst b
  exact ⟨.boolean _, [], [], hs, .boolean _, .nil, by simp [specialize, isWild], rfl⟩

theorem shapeStep_unit {P : Program} {ctors : DataName → List ConName}
    {column : List Pat} {q : Pat}
    (hc : compatible P (.base .unit) q = true)
    (hm : (Pat.matchVal q (.const .unit)).isSome = true) :
    ShapeStep P ctors (.base .unit) column q (.const .unit) := by
  have hs : Shape.unit ∈ shapes P ctors (.base .unit) column := by simp [shapes]
  by_cases hw : isWild q = true
  · exact shapeStep_wild hs .unit .nil hw
  have hw' : isWild q = false := by cases he : isWild q <;> simp_all
  cases q <;> simp [compatible, isWild] at hc hw'
  rename_i k
  cases k <;> simp at hc
  exact ⟨.unit, [], [], hs, .unit, .nil, by simp [specialize, isWild], rfl⟩

theorem shapeStep_string {P : Program} {ctors : DataName → List ConName}
    {column : List Pat} {q : Pat} {s : String} (hq : q ∈ column)
    (hc : compatible P (.base .string) q = true)
    (hm : (Pat.matchVal q (.const (.string s))).isSome = true) :
    ShapeStep P ctors (.base .string) column q (.const (.string s)) := by
  by_cases hw : isWild q = true
  · exact shapeStep_other (by simp [shapes]) hw
  have hw' : isWild q = false := by cases he : isWild q <;> simp_all
  cases q <;> simp [compatible, isWild] at hc hw'
  rename_i k
  cases k <;> simp at hc
  simp [Pat.matchVal, Const.matches] at hm
  subst s
  rename_i str
  have hs : Shape.string str ∈ shapes P ctors (.base .string) column := by
    simp only [shapes, List.mem_cons]
    right
    apply List.mem_map.mpr
    refine ⟨_, List.mem_eraseDups.mpr (List.mem_filterMap.mpr ⟨_, hq, rfl⟩), rfl⟩
  exact ⟨.string _, [], [], hs, .string _, .nil, by simp [specialize, isWild], rfl⟩

/-- 問いが照合する値に対応する形と、特殊化した問いの照合を取り出す。 -/
theorem shapes_cover {P : Program} {ctors : DataName → List ConName}
    {ty : Ty} {column : List Pat} {q : Pat} {v : Val}
    (hctors : CtorsComplete P ctors) (hq : q ∈ column) (hv : Inhabits P ty v)
    (hc : compatible P ty q = true) (hm : (Pat.matchVal q v).isSome = true) :
    ShapeStep P ctors ty column q v := by
  cases hv with
  | const =>
      rename_i c
      cases c with
      | integer n => exact shapeStep_integer hq hc hm
      | character c => exact shapeStep_character hq hc hm
      | boolean b => exact shapeStep_boolean hc hm
      | unit => exact shapeStep_unit hc hm
      | string s => exact shapeStep_string hq hc hm
      | _ =>
          apply shapeStep_other (by simp [Const.type, shapes])
          cases q <;> simp_all [Const.type, compatible, isWild]
  | con hd hn hx => exact shapeStep_con hctors hd hn hx hc hm
  | list hx => exact shapeStep_list hq hc hx hm
  | _ =>
      apply shapeStep_other (by simp [shapes])
      cases q <;> simp_all [compatible, isWild]

/-- 現在の値の特殊化の証拠は、任意の view で列挙した形にも残る。
将来の形に現在の値を割り当てる前提は加えない。 -/
theorem shapesWithView_cover {P : Program} {ctors : DataName → List ConName}
    {ty : Ty} {column : List Pat} {q : Pat} {v : Val} (view : CoverageView)
    (hctors : CtorsComplete P ctors) (hq : q ∈ column) (hv : Inhabits P ty v)
    (hc : compatible P ty q = true) (hm : (Pat.matchVal q v).isSome = true) :
    ∃ s xs ps, s ∈ shapesWithView P ctors view ty column ∧ Represents s v xs ∧
      InhabitsAll P s.fields xs ∧ specialize q s = some ps ∧
      (Pat.matchList ps xs).isSome = true := by
  obtain ⟨s, xs, ps, hs, hr, hi, hp, hm⟩ := shapes_cover hctors hq hv hc hm
  exact ⟨s, xs, ps, mem_shapesWithView view hs, hr, hi, hp, hm⟩

/-! ## 行列の特殊化と燃料についての帰納法 -/

theorem firstUseful_none {f : Shape → UsefulnessResult} {ss : List Shape}
    (h : (firstUseful f ss).witness = none) : ∀ s ∈ ss, (f s).witness = none := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
      simp only [firstUseful] at h
      split at h
      · rename_i hs
        rw [h] at hs
        simp at hs
      · rename_i hs
        have hn : (f s).witness = none := by
          cases he : (f s).witness <;> simp_all
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hn
        · exact ih h x hx

theorem specializeRows_restore {s : Shape} {v : Val} {xs vs : List Val}
    {rows : List (List Pat)} {row : List Pat} (hr : Represents s v xs)
    (hlen : ∀ r ∈ rows, r.length = vs.length + 1)
    (hrow : row ∈ specializeRows s rows) (hm : (Pat.matchList row (xs ++ vs)).isSome = true) :
    ∃ r ∈ rows, (Pat.matchList r (v :: vs)).isSome = true := by
  obtain ⟨r, hmem, he⟩ := List.mem_filterMap.mp hrow
  cases r with
  | nil => simp at he
  | cons p ps =>
      change ((specialize p s).bind (fun args => some (args ++ ps))) = some row at he
      cases hs : specialize p s with
      | none => simp [hs] at he
      | some args =>
          simp only [hs, Option.bind_some, Option.some.injEq] at he
          subst row
          have hl := hlen (p :: ps) hmem
          have hmLen := matchList_length hm
          simp only [List.length_cons, List.length_append] at hl hmLen
          have ha : args.length = xs.length := by omega
          rw [matchList_append args ps xs vs ha] at hm
          simp only [Bool.and_eq_true] at hm
          exact ⟨p :: ps, hmem, by simp [hr.restore hs hm.1, hm.2]⟩

/-- 燃料切れは有用と答えるので、任意の燃料について健全である。 -/
theorem usefulFuelWithView_none_sound (P : Program) (ctors : DataName → List ConName)
    (view : CoverageView) (hc : CtorsComplete P ctors) (fuel : Nat) :
    ∀ tys rows q vs, (usefulFuelWithView P ctors view fuel tys rows q).witness = none →
      InhabitsAll P tys vs → (Pat.matchList q vs).isSome = true →
      ∃ row ∈ rows, (Pat.matchList row vs).isSome = true := by
  induction fuel with
  | zero => intro tys rows q vs h; simp [usefulFuelWithView, fallback] at h
  | succ fuel ih =>
      intro tys matrix query vs h hv hq
      simp only [usefulFuelWithView] at h
      split at h
      · simp [fallback] at h
      · rename_i hlen
        have heq : tys.length = query.length := by simpa using hlen
        let rows0 := matrix.filter fun row => row.length == query.length && row.length == tys.length
        have hsub0 : ∀ r ∈ rows0, r ∈ matrix := fun r hr => (List.mem_filter.mp hr).1
        have hlen0 : ∀ r ∈ rows0, r.length = vs.length := by
          intro r hr
          have hh := (List.mem_filter.mp hr).2
          simp only [Bool.and_eq_true, beq_iff_eq] at hh
          exact hh.2.trans (inhabitsAll_length hv)
        cases tys with
        | nil =>
            cases hv
            cases query with
            | nil =>
                change (if rows0.isEmpty then (⟨some [], false⟩ : UsefulnessResult) else ⟨none, false⟩).witness = none at h
                have hn : rows0 ≠ [] := by intro he; simp [he] at h
                cases he : rows0 with
                | nil => exact False.elim (hn he)
                | cons r rs =>
                    have hmem : r ∈ rows0 := by rw [he]; simp
                    have hm : r ∈ matrix := hsub0 r hmem
                    have hl := hlen0 r hmem
                    have hr : r = [] := by simpa using hl
                    exact ⟨r, hm, by simp [hr, Pat.matchList]⟩
            | cons q qs => simp at heq
        | cons ty tys =>
            cases query with
            | nil => simp at heq
            | cons q qs =>
                cases hv with | @cons _ _ v vs hv hvs =>
                  simp only [matchList_cons, Bool.and_eq_true] at hq
                  change (if !compatible P ty q then fallback (q :: qs) else _).witness = none at h
                  split at h
                  · simp [fallback] at h
                  · rename_i hcompat
                    have hcompat' : compatible P ty q = true := by simpa using hcompat
                    let rows := rows0.filter fun row => row.head?.any (compatible P ty)
                    have hsub : ∀ r ∈ rows, r ∈ matrix := fun r hr => hsub0 r (List.mem_filter.mp hr).1
                    have hlength : ∀ r ∈ rows, r.length = vs.length + 1 := fun r hr => hlen0 r (List.mem_filter.mp hr).1
                    change (if rows.any (List.all · isWild) then (⟨none, false⟩ : UsefulnessResult) else _).witness = none at h
                    split at h
                    · rename_i hwild
                      obtain ⟨r, hr, hw⟩ := List.any_eq_true.mp hwild
                      exact ⟨r, hsub r hr, matchList_wild hw (by simpa using hlength r hr)⟩
                    · change (if rows.isEmpty then fallback (q :: qs) else _).witness = none at h
                      split at h
                      · simp [fallback] at h
                      · let column := rows.filterMap List.head? ++ [q]
                        change UsefulnessResult.witness (if column.all isWild then _ else _) = none at h
                        split at h
                        · rename_i hw
                          have hn : (usefulFuelWithView P ctors view fuel tys (rows.map List.tail) qs).witness = none := by
                            change ((usefulFuelWithView P ctors view fuel tys (rows.map List.tail) qs).witness.map
                              (CoverageWitness.wild :: ·)) = none at h
                            exact Option.map_eq_none_iff.mp h
                          obtain ⟨tail, ht, hm⟩ := ih tys (rows.map List.tail) qs _ hn hvs hq.2
                          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht
                          cases r with
                          | nil => have hh := hlength [] hr; simp only [List.length_nil] at hh; omega
                          | cons p ps =>
                              have hp : p ∈ column := List.mem_append_left _ (List.mem_filterMap.mpr ⟨p :: ps, hr, rfl⟩)
                              have hpw := List.all_eq_true.mp hw p hp
                              have hmt : (Pat.matchList ps vs).isSome = true := by simpa only [List.tail_cons] using hm
                              exact ⟨p :: ps, hsub _ hr, by simp [matchVal_wild hpw, hmt]⟩
                        · let ss := shapesWithView P ctors view ty column
                          change (if !isWild q && !(ss.any fun s => (specialize q s).isSome) then fallback (q :: qs) else _).witness = none at h
                          split at h
                          · simp [fallback] at h
                          · obtain ⟨s, xs, args, hs, hr, hxs, hspec, hargs⟩ :=
                              shapesWithView_cover (column := column) view hc (by simp [column]) hv hcompat' hq.1
                            have hn := firstUseful_none h s hs
                            change (match specialize q s with
                              | none => (⟨none, false⟩ : UsefulnessResult)
                              | some args => _).witness = none at hn
                            rw [hspec] at hn
                            let r := usefulFuelWithView P ctors view fuel (s.fields ++ tys) (specializeRows s rows) (args ++ qs)
                            change (match r.witness with
                              | none => r
                              | some ws => if ws.length = s.fields.length + qs.length then
                                  { r with witness := some (s.witness (ws.take s.fields.length) :: ws.drop s.fields.length) }
                                else fallback (q :: qs) r.fuelExhausted).witness = none at hn
                            have hrec : r.witness = none := by
                              cases he : r.witness with
                              | none => rfl
                              | some ws =>
                                  rw [he] at hn
                                  dsimp only at hn
                                  split at hn <;> simp [fallback] at hn
                            have hqa : (Pat.matchList (args ++ qs) (xs ++ vs)).isSome = true := by
                              rw [matchList_append args qs xs vs (matchList_length hargs)]
                              simp [hargs, hq.2]
                            obtain ⟨r, hrr, hmatch⟩ := ih (s.fields ++ tys) (specializeRows s rows) (args ++ qs)
                              _ hrec (inhabitsAll_append hxs hvs) hqa
                            obtain ⟨r, hrr, hmatch⟩ := specializeRows_restore hr
                              (by intro r hr; have hl := hlength r hr; simpa using hl) hrr hmatch
                            exact ⟨r, hsub r hrr, hmatch⟩

/-- 閉じた入口も同じ前提・結論で健全である。 -/
theorem usefulFuel_none_sound (P : Program) (ctors : DataName → List ConName)
    (hc : CtorsComplete P ctors) (fuel : Nat) :
    ∀ tys rows q vs, (usefulFuel P ctors fuel tys rows q).witness = none →
      InhabitsAll P tys vs → (Pat.matchList q vs).isSome = true →
      ∃ row ∈ rows, (Pat.matchList row vs).isSome = true :=
  usefulFuelWithView_none_sound P ctors closedView hc fuel

end Coverage

/-- 入力の大きさから燃料を決めた有用性の判定と燃料切れの記録。 -/
def usefulReportWithView (P : Program) (ctors : DataName → List ConName) (view : CoverageView)
    (tys : List Ty) (rows : List (List Pat)) (q : List Pat) : UsefulnessResult :=
  Coverage.usefulFuelWithView P ctors view (Coverage.fuelFor P ctors tys rows q) tys rows q

/-- 従来の入力の燃料と反例を保つ閉じた入口。 -/
def usefulReport (P : Program) (ctors : DataName → List ConName) (tys : List Ty)
    (rows : List (List Pat)) (q : List Pat) : UsefulnessResult :=
  usefulReportWithView P ctors closedView tys rows q

/-- `some` が有用、`none` が有用でないことを表す。 -/
def usefulWithView (P : Program) (ctors : DataName → List ConName) (view : CoverageView)
    (tys : List Ty) (rows : List (List Pat)) (q : List Pat) : Option (List CoverageWitness) :=
  (usefulReportWithView P ctors view tys rows q).witness

/-- 閉じた型についての有用性。 -/
def useful (P : Program) (ctors : DataName → List ConName) (tys : List Ty)
    (rows : List (List Pat)) (q : List Pat) : Option (List CoverageWitness) :=
  usefulWithView P ctors closedView tys rows q

/-- 設計書 02-05「Post-body checks」の行列を位置付きで集める。前の分岐はガードなし、同じ分岐はガードを問わない。 -/
def precedingAlternatives (arms : List Arm) (i j : Nat) : List ((Nat × Nat) × Pat) :=
  (arms.take i).zipIdx.flatMap (fun (arm, k) =>
    if arm.guard.isNone then arm.alts.zipIdx.map (fun (alt, l) => ((k, l), alt.pat)) else []) ++
    ((arms[i]?).map (fun arm =>
      (arm.alts.take j).zipIdx.map (fun (alt, l) => ((i, l), alt.pat)))).getD []

/-- 有用性の判定と覆っている選択肢の選択は、同じ前の行を使う。 -/
def precedingPats (arms : List Arm) (i j : Nat) : List Pat :=
  (precedingAlternatives arms i j).map Prod.snd

/-- 二つのパターンの重なり。ワイルドカード・変数はどのパターンとも重なる。
再帰の深さは入力の非ワイルドカードの節の総数以下なので、それに 1 を足して渡す。 -/
def overlapsWithView (P : Program) (ctors : DataName → List ConName) (view : CoverageView)
    (ty : Ty) (a b : Pat) : Bool :=
  Coverage.overlapsFuelWithView P ctors view (Coverage.nodes a + Coverage.nodes b + 1) ty a b

/-- 閉じた型についての重なり。 -/
def overlaps (P : Program) (ctors : DataName → List ConName) (ty : Ty) (a b : Pat) : Bool :=
  overlapsWithView P ctors closedView ty a b

/-- 単独で覆う最初の選択肢を優先する。なければ覆う最小の接頭辞の中で重なるものを選ぶ。
位置と順は処理系の covering_alternatives と同じ。前の行はガードなしの分岐と同じ分岐の前の選択肢から集める。 -/
def coveringAlternativesWithView (P : Program) (ctors : DataName → List ConName) (view : CoverageView)
    (ty : Ty) (arms : List Arm) (i j : Nat) : List (Nat × Nat) :=
  match (arms[i]?).bind (fun arm => (arm.alts[j]?).map Alt.pat) with
  | none => []
  | some target =>
      let previous := precedingAlternatives arms i j
      match previous.find? (fun (_, p) => (usefulWithView P ctors view [ty] [[p]] [target]).isNone) with
      | some (pos, _) => [pos]
      | none =>
          match previous.zipIdx.find? (fun (_, k) =>
            (usefulWithView P ctors view [ty]
              ((previous.take (k + 1)).map (fun (_, p) => [p])) [target]).isNone) with
          | none => []
          | some (_, k) =>
              ((previous.take (k + 1)).filter (fun (_, p) => overlapsWithView P ctors view ty p target)).map Prod.fst

/-- 既存の覆っている選択肢の説明は閉じた view を使う。 -/
def coveringAlternatives (P : Program) (ctors : DataName → List ConName) (ty : Ty)
    (arms : List Arm) (i j : Nat) : List (Nat × Nat) :=
  coveringAlternativesWithView P ctors closedView ty arms i j

structure MatchCoverage where
  uncovered : Option CoverageWitness
  unreachable : List (Nat × Nat)
  /-- 選ばれない位置ごとの覆っている分岐。同じ分岐は除き、昇順で重複なし。 -/
  coveredBy : List ((Nat × Nat) × List Nat)
  fuelExhausted : Bool
  deriving Repr

def MatchCoverage.exhaustive (r : MatchCoverage) : Bool := r.uncovered.isNone

/-- 選ばれない位置は分岐・選択肢の順。網羅性の行列は unguardedPats の順。 -/
def checkMatchWithView (P : Program) (ctors : DataName → List ConName) (view : CoverageView)
    (a : Ty) (arms : List Arm) : MatchCoverage :=
  let checked := arms.zipIdx.flatMap fun (arm, i) =>
    arm.alts.zipIdx.map fun (alt, j) =>
      ((i, j), usefulReportWithView P ctors view [a] ((precedingPats arms i j).map (fun p => [p])) [alt.pat])
  let all := usefulReportWithView P ctors view [a] ((unguardedPats arms).map (fun p => [p])) [.wild]
  let unreachable := checked.filterMap (fun (pos, r) => if r.witness.isNone then some pos else none)
  { uncovered := all.witness.map (fun ws => ws.headD .wild)
    unreachable := unreachable
    coveredBy := unreachable.map (fun (i, j) =>
      -- 選択肢の位置は昇順で得られるため、分岐番号の除外と重複除去だけで昇順を保つ。
      ((i, j), (((coveringAlternativesWithView P ctors view a arms i j).map Prod.fst).filter (· != i)).eraseDups))
    fuelExhausted := all.fuelExhausted || checked.any (fun (_, r) => r.fuelExhausted) }

/-- Surface と交換形式の既存入口は閉じた view で判定する。 -/
def checkMatch (P : Program) (ctors : DataName → List ConName) (a : Ty)
    (arms : List Arm) : MatchCoverage :=
  checkMatchWithView P ctors closedView a arms

/-- 束縛の左辺の網羅性にも、ソースの照合と同じ view を使う。 -/
def irrefutableWithView (P : Program) (ctors : DataName → List ConName) (view : CoverageView)
    (a : Ty) (p : Pat) : Bool :=
  (usefulWithView P ctors view [a] [[p]] [.wild]).isNone

/-- 閉じた型の束縛の左辺についての互換入口。 -/
def irrefutable (P : Program) (ctors : DataName → List ConName) (a : Ty) (p : Pat) : Bool :=
  irrefutableWithView P ctors closedView a p

/-! 閉じた入口との一致は、反例・位置・覆う分岐・燃料切れの記録を含む結果全体について成り立つ。
形の列挙そのものの従来の手順との一致は `shapesWithView_closed` による。 -/

theorem Coverage.usefulFuelWithView_closed (P : Program) (ctors : DataName → List ConName)
    (fuel : Nat) (tys : List Ty) (rows : List (List Pat)) (q : List Pat) :
    Coverage.usefulFuelWithView P ctors closedView fuel tys rows q =
      Coverage.usefulFuel P ctors fuel tys rows q := rfl

theorem usefulReportWithView_closed (P : Program) (ctors : DataName → List ConName)
    (tys : List Ty) (rows : List (List Pat)) (q : List Pat) :
    usefulReportWithView P ctors closedView tys rows q = usefulReport P ctors tys rows q := rfl

theorem usefulWithView_closed (P : Program) (ctors : DataName → List ConName)
    (tys : List Ty) (rows : List (List Pat)) (q : List Pat) :
    usefulWithView P ctors closedView tys rows q = useful P ctors tys rows q := rfl

theorem overlapsWithView_closed (P : Program) (ctors : DataName → List ConName)
    (ty : Ty) (a b : Pat) :
    overlapsWithView P ctors closedView ty a b = overlaps P ctors ty a b := rfl

theorem coveringAlternativesWithView_closed (P : Program) (ctors : DataName → List ConName)
    (ty : Ty) (arms : List Arm) (i j : Nat) :
    coveringAlternativesWithView P ctors closedView ty arms i j =
      coveringAlternatives P ctors ty arms i j := rfl

theorem checkMatchWithView_closed (P : Program) (ctors : DataName → List ConName)
    (a : Ty) (arms : List Arm) :
    checkMatchWithView P ctors closedView a arms = checkMatch P ctors a arms := rfl

theorem irrefutableWithView_closed (P : Program) (ctors : DataName → List ConName)
    (a : Ty) (p : Pat) :
    irrefutableWithView P ctors closedView a p = irrefutable P ctors a p := rfl

/-- slots の整合を仮定しない、パターンの照合だけによる選択。
前のガード付き分岐は、ガードが偽になる可能性があるので条件から外す。
firstAlt と実行の規則への接続には、slots が整うという前提が必要である。 -/
def AlternativeSelected (arms : List Arm) (i j : Nat) (v : Val) : Prop :=
  ∃ arm alt, arms[i]? = some arm ∧ arm.alts[j]? = some alt ∧
    (∀ p ∈ unguardedPats (arms.take i), ¬ (Pat.matchVal p v).isSome) ∧
    (∀ prior ∈ arm.alts.take j, ¬ (Pat.matchVal prior.pat v).isSome) ∧
    (Pat.matchVal alt.pat v).isSome

/-- 補題 U。パターンの型付け・行の長さの整合を前提にしない。 -/
theorem usefulWithView_none_sound (P : Program) (ctors : DataName → List ConName)
    (view : CoverageView)
    (tys : List Ty) (rows : List (List Pat)) (q : List Pat)
    (hc : CtorsComplete P ctors) (h : usefulWithView P ctors view tys rows q = none) :
    ∀ vs, InhabitsAll P tys vs → (Pat.matchList q vs).isSome →
      ∃ row ∈ rows, (Pat.matchList row vs).isSome := by
  intro vs hv hm
  exact Coverage.usefulFuelWithView_none_sound P ctors view hc _ tys rows q vs h hv hm

/-- 閉じた互換入口の健全性。 -/
theorem useful_none_sound (P : Program) (ctors : DataName → List ConName)
    (tys : List Ty) (rows : List (List Pat)) (q : List Pat)
    (hc : CtorsComplete P ctors) (h : useful P ctors tys rows q = none) :
    ∀ vs, InhabitsAll P tys vs → (Pat.matchList q vs).isSome →
      ∃ row ∈ rows, (Pat.matchList row vs).isSome :=
  usefulWithView_none_sound P ctors closedView tys rows q hc h

/-- 一列の行列から、元のパターンの照合を取り出す。 -/
theorem usefulWithView_singleton_none_sound (P : Program) (ctors : DataName → List ConName)
    (view : CoverageView)
    (a : Ty) (ps : List Pat) (q : Pat) (hc : CtorsComplete P ctors)
    (h : usefulWithView P ctors view [a] (ps.map (fun p => [p])) [q] = none)
    (v : Val) (hv : Inhabits P a v) (hq : (Pat.matchVal q v).isSome = true) :
    ∃ p ∈ ps, (Pat.matchVal p v).isSome = true := by
  have hm : (Pat.matchList [q] [v]).isSome = true := by simp [Pat.matchList, hq]
  obtain ⟨row, hr, hm⟩ := usefulWithView_none_sound P ctors view [a] (ps.map (fun p => [p])) [q] hc h
    [v] (.cons hv .nil) hm
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
  exact ⟨p, hp, by simpa [Coverage.matchList_cons, Pat.matchList] using hm⟩

/-- 閉じた互換入口の健全性。 -/
theorem useful_singleton_none_sound (P : Program) (ctors : DataName → List ConName)
    (a : Ty) (ps : List Pat) (q : Pat) (hc : CtorsComplete P ctors)
    (h : useful P ctors [a] (ps.map (fun p => [p])) [q] = none)
    (v : Val) (hv : Inhabits P a v) (hq : (Pat.matchVal q v).isSome = true) :
    ∃ p ∈ ps, (Pat.matchVal p v).isSome = true :=
  usefulWithView_singleton_none_sound P ctors closedView a ps q hc h v hv hq


/-- 系 1: ガードのない選択肢による網羅性。 -/
theorem checkMatchWithView_exhaustive_sound (P : Program) (ctors : DataName → List ConName)
    (view : CoverageView)
    (a : Ty) (arms : List Arm) (hc : CtorsComplete P ctors)
    (h : (checkMatchWithView P ctors view a arms).exhaustive = true) :
    Exhaustive P a (unguardedPats arms) := by
  have hu : usefulWithView P ctors view [a] ((unguardedPats arms).map (fun p => [p])) [.wild] = none := by
    change ((usefulReportWithView P ctors view [a] ((unguardedPats arms).map (fun p => [p])) [.wild]).witness.map
      (fun ws => ws.headD .wild)).isNone = true at h
    simpa [usefulWithView] using h
  intro v hv
  exact usefulWithView_singleton_none_sound P ctors view a (unguardedPats arms) .wild hc hu v hv rfl

/-- 閉じた互換入口の健全性。 -/
theorem checkMatch_exhaustive_sound (P : Program) (ctors : DataName → List ConName)
    (a : Ty) (arms : List Arm) (hc : CtorsComplete P ctors)
    (h : (checkMatch P ctors a arms).exhaustive = true) :
    Exhaustive P a (unguardedPats arms) :=
  checkMatchWithView_exhaustive_sound P ctors closedView a arms hc h


/-- 系 1: 束縛の左辺の網羅性。 -/
theorem irrefutableWithView_sound (P : Program) (ctors : DataName → List ConName)
    (view : CoverageView)
    (a : Ty) (p : Pat) (hc : CtorsComplete P ctors)
    (h : irrefutableWithView P ctors view a p = true) : Exhaustive P a [p] := by
  have hu : usefulWithView P ctors view [a] [[p]] [.wild] = none := by
    simpa [irrefutableWithView] using h
  intro v hv
  exact usefulWithView_singleton_none_sound P ctors view a [p] .wild hc hu v hv rfl

/-- 閉じた互換入口の健全性。 -/
theorem irrefutable_sound (P : Program) (ctors : DataName → List ConName)
    (a : Ty) (p : Pat) (hc : CtorsComplete P ctors)
    (h : irrefutable P ctors a p = true) : Exhaustive P a [p] :=
  irrefutableWithView_sound P ctors closedView a p hc h


/-- ガードのない分岐の一覧を、分岐と選択肢の所属で特徴付ける。 -/
theorem mem_unguardedPats (arms : List Arm) (p : Pat) :
    p ∈ unguardedPats arms ↔
      ∃ arm ∈ arms, arm.guard.isNone = true ∧ ∃ alt ∈ arm.alts, alt.pat = p := by
  induction arms with
  | nil => simp [unguardedPats]
  | cons arm arms ih =>
      cases arm with | mk alts guard body =>
        cases guard <;> simp [unguardedPats, Arm.guard, Arm.alts, ih] <;> grind

/-- 前の行は、前のガードのない分岐か、同じ分岐の前の選択肢である。 -/
theorem precedingPats_mem {arms : List Arm} {i j : Nat} {arm : Arm} {p : Pat}
    (ha : arms[i]? = some arm) (hp : p ∈ precedingPats arms i j) :
    p ∈ unguardedPats (arms.take i) ∨ ∃ prior ∈ arm.alts.take j, prior.pat = p := by
  obtain ⟨⟨pos, pat⟩, hm, he⟩ := List.mem_map.mp hp
  simp only at he
  subst pat
  change (pos, p) ∈ _ ++ _ at hm
  rcases List.mem_append.mp hm with hm | hm
  · obtain ⟨⟨prev,k⟩, hprev, hpat⟩ := List.mem_flatMap.mp hm
    change (pos,p) ∈ (if prev.guard.isNone then
      prev.alts.zipIdx.map (fun (alt,l) => ((k,l),alt.pat)) else []) at hpat
    split at hpat
    · rename_i hg
      obtain ⟨⟨alt,l⟩, halt, he⟩ := List.mem_map.mp hpat
      have hpa := congrArg (fun pair => pair.2) he
      left
      apply (mem_unguardedPats _ _).mpr
      refine ⟨prev, ?_, hg, alt, ?_, hpa⟩
      · exact List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hprev)
      · exact List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp halt)
    · simp at hpat
  · simp only [ha, Option.map_some, Option.getD_some] at hm
    obtain ⟨⟨alt,l⟩, halt, he⟩ := List.mem_map.mp hm
    right
    exact ⟨alt, List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp halt), congrArg (fun pair => pair.2) he⟩

/-- 報告された位置には選択肢があり、その前の行に対して有用でない。 -/
theorem checkMatchWithView_unreachable_lookup {P : Program} {ctors : DataName → List ConName}
    {view : CoverageView} {a : Ty} {arms : List Arm} {i j : Nat}
    (h : (i, j) ∈ (checkMatchWithView P ctors view a arms).unreachable) :
    ∃ arm alt, arms[i]? = some arm ∧ arm.alts[j]? = some alt ∧
      usefulWithView P ctors view [a] ((precedingPats arms i j).map (fun p => [p])) [alt.pat] = none := by
  change (i,j) ∈ List.filterMap _ (arms.zipIdx.flatMap _) at h
  obtain ⟨⟨pos,r⟩, hm, he⟩ := List.mem_filterMap.mp h
  change (if r.witness.isNone then some pos else none) = some (i,j) at he
  split at he
  · rename_i hn
    simp only [Option.some.injEq] at he
    subst pos
    obtain ⟨⟨arm,k⟩, harm, halts⟩ := List.mem_flatMap.mp hm
    obtain ⟨⟨alt,l⟩, halt, hr⟩ := List.mem_map.mp halts
    have hpos := congrArg (fun pair => pair.1) hr
    simp only [Prod.mk.injEq] at hpos
    obtain ⟨rfl,rfl⟩ := hpos
    have hreport := congrArg (fun pair => pair.2) hr
    dsimp only at hreport
    subst r
    exact ⟨arm, alt, List.mem_zipIdx_iff_getElem?.mp harm,
      List.mem_zipIdx_iff_getElem?.mp halt, by simpa [usefulWithView] using hn⟩
  · simp at he

/-- 閉じた互換入口の健全性。 -/
theorem checkMatch_unreachable_lookup {P : Program} {ctors : DataName → List ConName}
    {a : Ty} {arms : List Arm} {i j : Nat}
    (h : (i, j) ∈ (checkMatch P ctors a arms).unreachable) :
    ∃ arm alt, arms[i]? = some arm ∧ arm.alts[j]? = some alt ∧
      useful P ctors [a] ((precedingPats arms i j).map (fun p => [p])) [alt.pat] = none :=
  checkMatchWithView_unreachable_lookup (view := closedView) h

/-- 系 2: パターンの照合の上で選ばれないこと。実行の規則についてはまだ主張しない。 -/
theorem checkMatchWithView_unreachable_sound (P : Program) (ctors : DataName → List ConName)
    (view : CoverageView)
    (a : Ty) (arms : List Arm) (i j : Nat) (hc : CtorsComplete P ctors)
    (h : (i, j) ∈ (checkMatchWithView P ctors view a arms).unreachable) :
    ∀ v, Inhabits P a v → ¬ AlternativeSelected arms i j v := by
  obtain ⟨arm, alt, ha, hal, hu⟩ := checkMatchWithView_unreachable_lookup h
  intro v hv hsel
  obtain ⟨arm', alt', ha', hal', hprev, hprior, hm⟩ := hsel
  have hearm : arm' = arm := Option.some.inj (ha'.symm.trans ha)
  subst arm'
  have healt : alt' = alt := Option.some.inj (hal'.symm.trans hal)
  subst alt'
  obtain ⟨p, hp, hpm⟩ := usefulWithView_singleton_none_sound P ctors view a (precedingPats arms i j) alt.pat hc hu v hv hm
  rcases precedingPats_mem ha hp with hprevp | ⟨prior, hpri, hpat⟩
  · exact hprev p hprevp hpm
  · apply hprior prior hpri
    simpa only [hpat] using hpm

/-- 閉じた互換入口の健全性。 -/
theorem checkMatch_unreachable_sound (P : Program) (ctors : DataName → List ConName)
    (a : Ty) (arms : List Arm) (i j : Nat) (hc : CtorsComplete P ctors)
    (h : (i, j) ∈ (checkMatch P ctors a arms).unreachable) :
    ∀ v, Inhabits P a v → ¬ AlternativeSelected arms i j v :=
  checkMatchWithView_unreachable_sound P ctors closedView a arms i j hc h

/-! ## 評価できる例

手順の入口で、診断の位置・網羅性・反例の形を検査する。既存の実行例はこの手順を呼ばない。
要求された仕様の例に加え、補題 U を偽にする長さの不一致、定数の種類の混同、
問いを区間の分割に含めない誤りを検出する。準備と期待結果は手順から独立して書く。
-/

namespace CoverageExamples

def program : Program where
  defs _ := none
  cons c := if c = "L" ∨ c = "R" then
    some { data := "Choice", ntys := 1, args := [.tvar 0] } else none
  ops _ := none
  effects _ := none
  classes _ := none
  impls _ := none

def ctors : DataName → List ConName
  | "Choice" => ["L", "R"]
  | _ => []

theorem ctors_complete : CtorsComplete program ctors := by
  intro c cd h
  by_cases hc : c = "L" ∨ c = "R"
  · simp [program, hc] at h
    subst cd
    rcases hc with rfl | rfl <;> simp [ctors]
  · simp [program, hc] at h

def intTy : Ty := .base .integer
def boolTy : Ty := .base .boolean

/-- レビューの反例: 入力には現れない Big の 50 引数を特殊化すると列が増える。 -/
def wideProgram : Program :=
  { program with cons := fun c =>
      if c = "Small" then some { data := "T", ntys := 0, args := [] }
      else if c = "Big" then some { data := "T", ntys := 0, args := List.replicate 50 boolTy }
      else if c = "Pair" then some { data := "P", ntys := 0, args := [.data "T" [], boolTy] }
      else none }

def wideCtors : DataName → List ConName
  | "T" => ["Small", "Big"]
  | "P" => ["Pair"]
  | _ => []

def charTy : Ty := .base .character
def int (n : Integer64Value) : Pat := .const (.integer n)
def bool (b : Bool) : Pat := .const (.boolean b)
def chars (lo hi : Nat) : Pat := .range (.character (Char.ofNat lo)) (.character (Char.ofNat hi))

def plain (ps : List Pat) : Arm :=
  .mk (ps.map (fun p => ⟨p, []⟩)) none (.ret (.const .unit))

def guarded (ps : List Pat) : Arm :=
  .mk (ps.map (fun p => ⟨p, []⟩)) (some (.ret (.const (.boolean true)))) (.ret (.const .unit))

def wideArms : List Arm :=
  [plain [.con "Pair" [.con "Small" [], bool true]],
   plain [.con "Pair" [.wild, bool false]], plain [.con "Pair" [.wild, bool true]]]

example : let r := checkMatch wideProgram wideCtors (.data "P" []) wideArms
    (r.exhaustive, r.unreachable, r.fuelExhausted) = (true, [], false) := by decide

/-- 入れ子の反例を、DecidableEq を持つ平たい印の並びに移して比較する。 -/
inductive Tag where
  | wild | other
  | future (d : DataName)
  | con (c : ConName) (arity : Nat)
  | invalidCon (c : ConName)
  | boolean (b : Bool)
  | unit
  | interval (character : Bool) (lo hi : Int)
  | string (s : String)
  | exact (length : Nat)
  | long (min front back : Nat)
  deriving DecidableEq, Repr

mutual
  def summarize : CoverageWitness → List Tag
    | .wild => [.wild]
    | .other => [.other]
    | .future d => [.future d]
    | .con c args => .con c args.length :: summarizeList args
    | .invalidCon c => [.invalidCon c]
    | .boolean b => [.boolean b]
    | .unit => [.unit]
    | .interval chars lo hi => [.interval chars lo hi]
    | .string s => [.string s]
    | .exact elems => .exact elems.length :: summarizeList elems
    | .long min before after =>
        .long min before.length after.length :: (summarizeList before ++ summarizeList after)
  def summarizeList : List CoverageWitness → List Tag
    | [] => []
    | w :: ws => summarize w ++ summarizeList ws
end

def inspect (a : Ty) (arms : List Arm) : Option (List Tag) × List (Nat × Nat) × Bool :=
  let r := checkMatch program ctors a arms
  (r.uncovered.map summarize, r.unreachable, r.fuelExhausted)

/-- 外部で有効な指定は型ごとであり、型引数や列に現れるパターンからは決めない。 -/
def externalChoice : CoverageView := fun d => d == "Choice"

/-- 診断で観測する反例・位置・覆う分岐・燃料切れをまとめて比較する。 -/
def inspectWithView (view : CoverageView) (a : Ty) (arms : List Arm) :
    Option (List Tag) × List (Nat × Nat) × List ((Nat × Nat) × List Nat) × Bool :=
  let r := checkMatchWithView program ctors view a arms
  (r.uncovered.map summarize, r.unreachable, r.coveredBy, r.fuelExhausted)

/-- 全既知構成子の後の包括的な分岐は外部では必要であり、本物の重複は残る。
ガード付きの包括的な分岐は将来の形を網羅しない。 -/
example : ([closedView, externalChoice] : List CoverageView).map (fun view =>
    ([ [plain [.con "L" [.wild]], plain [.con "R" [.wild]]],
       [plain [.con "L" [.wild]], plain [.con "R" [.wild]], plain [.wild]],
       [plain [.con "L" [.wild]], plain [.con "R" [.wild]], plain [.wild],
         guarded [.con "L" [.wild]]],
       [plain [.con "L" [.wild]], plain [.con "R" [.wild]], guarded [.var]],
       [guarded [.con "L" [.wild], .con "L" [.wild]], plain [.var]] ] : List (List Arm)).map
      (inspectWithView view (.data "Choice" [boolTy]))) =
    [[(none, [], [], false),
      (none, [(2, 0)], [((2, 0), [0, 1])], false),
      (none, [(2, 0), (3, 0)], [((2, 0), [0, 1]), ((3, 0), [0])], false),
      (none, [(2, 0)], [((2, 0), [0, 1])], false),
      (none, [(0, 1)], [((0, 1), [])], false)],
     [(some [.future "Choice"], [], [], false),
      (none, [], [], false),
      (none, [(3, 0)], [((3, 0), [0])], false),
      (some [.future "Choice"], [], [], false),
      (none, [(0, 1)], [((0, 1), [])], false)]] := by rfl

/-- 単一構成子の record と同じ形でも、外部の束縛には変数か `_` が要る。 -/
example :
    let p := { program with cons := fun c =>
        if c = "Wrap" then some { data := "Record", ntys := 0, args := [boolTy] }
        else none }
    let cs := fun d => if d == "Record" then ["Wrap"] else []
    ([closedView, fun d => d == "Record"] : List CoverageView).map (fun view =>
      ([.con "Wrap" [.var], .var, .wild] : List Pat).map
        (irrefutableWithView p cs view (.data "Record" []))) =
      [[true, true, true], [false, true, true]] := by decide

/-- 指定の有無にかかわらず燃料切れは反例を返し、網羅とは答えない。 -/
example : ([closedView, externalChoice] : List CoverageView).map (fun view =>
    let r := Coverage.usefulFuelWithView program ctors view 0
      [.data "Choice" [boolTy]] [[.wild]] [.wild]
    (r.witness.map (List.flatMap summarize), r.fuelExhausted)) =
    [(some [.wild], true), (some [.wild], true)] := by decide

/-- 全ワイルドカードの先頭列を落とす再帰でも、残りの列へ指定を渡す。 -/
example : ([closedView, externalChoice] : List CoverageView).map (fun view =>
    let r := usefulReportWithView program ctors view [boolTy, .data "Choice" [boolTy]]
      [[.wild, .con "L" [.wild]], [.wild, .con "R" [.wild]]] [.wild, .wild]
    (r.witness.map (List.flatMap summarize), r.fuelExhausted)) =
    [(none, false), (some [.wild, .future "Choice"], false)] := by decide

example : ([externalChoice, closedView] : List CoverageView).map
    (fun view => (Coverage.shapesWithView program ctors view (.data "Choice" [boolTy]) []).map
      (fun s => summarize (s.witness (List.replicate s.fields.length .wild)))) =
    [[[.con "L" 1, .wild], [.con "R" 1, .wild], [.future "Choice"]],
     [[.con "L" 1, .wild], [.con "R" 1, .wild]]] := by decide

/-- 全既知構成子の行を特殊化しても将来の形の行は残らず、変数と `_` で覆える。 -/
example : ([ [[.con "L" [.wild]], [.con "R" [.wild]]], [[.var]], [[.wild]] ] :
    List (List (List Pat))).map (Coverage.specializeRows (.future "Choice")) =
    [[], [[]], [[]]] := by rfl

/-- 他の型には指定を広げず、整数の other も既存のまま保持する。 -/
example : ([.data "Empty" [], intTy] : List Ty).map
    (fun ty => (Coverage.shapesWithView program ctors externalChoice ty []).map
      (fun s => summarize (s.witness []))) = [[], [[.other]]] := by decide

/-- case _ の後の case 0 は選ばれない。 -/
example : inspect intTy [plain [.wild], plain [int ⟨0, by decide⟩]] = (none, [(1, 0)], false) := by decide

/-- ガードの付いた分岐自身も判定する。case _ の後の case 1 if g は選ばれない。 -/
example : let r := checkMatch program ctors intTy [plain [.wild], guarded [int ⟨1, by decide⟩]]
    (r.exhaustive, r.unreachable, r.coveredBy, r.fuelExhausted) =
      (true, [(1, 0)], [((1, 0), [0])], false) := by decide

/-- 単独で覆う最初の選択肢を優先し、なければ最小の接頭辞の重なる行だけを示す。
同じ分岐の番号は除き、複数の選択肢を持つ前の分岐の番号は一度だけ示す。 -/
example : ([
    (intTy, [plain [.wild], plain [int ⟨1, by decide⟩], plain [int ⟨1, by decide⟩]]),
    (boolTy, [plain [bool true], plain [bool false], plain [.wild]]),
    (boolTy, [plain [bool true], plain [bool false], plain [bool true], plain [bool false],
      plain [.wild]]),
    (intTy, [plain [int ⟨99, by decide⟩], plain [.range (.integer ⟨1, by decide⟩) (.integer ⟨5, by decide⟩)],
      plain [.range (.integer ⟨6, by decide⟩) (.integer ⟨10, by decide⟩)], plain [.range (.integer ⟨1, by decide⟩) (.integer ⟨10, by decide⟩)]]),
    (intTy, [plain [.range (.integer ⟨1, by decide⟩) (.integer ⟨5, by decide⟩)], plain [.range (.integer ⟨6, by decide⟩) (.integer ⟨10, by decide⟩)],
      plain [.range (.integer ⟨1, by decide⟩) (.integer ⟨20, by decide⟩)], plain [.range (.integer ⟨1, by decide⟩) (.integer ⟨10, by decide⟩)]]),
    (boolTy, [plain [bool true, bool false], plain [.wild]]),
    (intTy, [plain [int ⟨1, by decide⟩, int ⟨1, by decide⟩]]),
    (intTy, [guarded [int ⟨1, by decide⟩, int ⟨1, by decide⟩]]),
    (intTy, [guarded [int ⟨1, by decide⟩], plain [int ⟨1, by decide⟩], plain [int ⟨1, by decide⟩]]),
    (boolTy, [plain [bool true], guarded [bool false, .wild]]),
    (.list boolTy, [plain [.list [bool true] none []], plain [.list [bool false] none []],
      plain [.list [.wild] none []]])] : List (Ty × List Arm)).map
    (fun (ty, arms) => (checkMatch program ctors ty arms).coveredBy) =
    [[((1, 0), [0]), ((2, 0), [0])], [((2, 0), [0, 1])],
     [((2, 0), [0]), ((3, 0), [1]), ((4, 0), [0, 1])], [((3, 0), [1, 2])],
     [((3, 0), [2])], [((1, 0), [0])], [((0, 1), [])], [((0, 1), [])],
     [((2, 0), [1])], [((1, 1), [0])], [((2, 0), [0, 1])]] := by decide

/-- 覆う選択肢自体は同じ分岐も含める。存在しない位置なら空の並びを返す。 -/
example : [coveringAlternatives program ctors intTy [guarded [int ⟨1, by decide⟩, int ⟨1, by decide⟩]] 0 1,
    coveringAlternatives program ctors intTy [plain [int ⟨1, by decide⟩]] 1 0,
    coveringAlternatives program ctors intTy [plain [int ⟨1, by decide⟩]] 0 1] =
    [[(0, 0)], [], []] := by decide

/-- 重なりは値の種類・区間の交わり・構成子の引数・リストの対応する位置で判定する。
ワイルドカードと変数だけは型や相手の形を問わない。 -/
example : ([
    (intTy, .var, .const (.string "x")),
    (intTy, int ⟨1, by decide⟩, .range (.integer ⟨1, by decide⟩) (.integer ⟨5, by decide⟩)),
    (intTy, int ⟨6, by decide⟩, .range (.integer ⟨1, by decide⟩) (.integer ⟨5, by decide⟩)),
    (charTy, chars 97 109, chars 109 122),
    (charTy, chars 97 108, chars 109 122),
    (boolTy, bool true, bool false),
    (.base .unit, .const .unit, .const .unit),
    (.base .string, .const (.string "x"), .const (.string "y")),
    (.data "Choice" [boolTy], .con "L" [bool true], .con "L" [bool false]),
    (.data "Choice" [boolTy], .con "L" [bool true], .con "L" [.wild]),
    (.data "Choice" [boolTy], .con "L" [.wild], .con "R" [.wild]),
    (.list boolTy, .list [bool true] (some .skip) [], .list [] (some .skip) [bool false]),
    (.list boolTy, .list [bool true] none [], .list [] (some .skip) [bool false]),
    (.list boolTy, .list [] none [], .list [.wild] none [])] : List (Ty × Pat × Pat)).map
    (fun (ty, a, b) => overlaps program ctors ty a b) =
    [true, true, false, true, false, false, true, false, false, true, false, true, false, false] :=
  by decide

/-- Boolean の網羅性と、欠けた false の反例。 -/
example : ([[], [bool true], [bool true, bool false]] : List (List Pat)).map
    (fun ps => inspect boolTy (ps.map (fun p => plain [p]))) =
    [(some [.wild], [], false), (some [.boolean false], [], false), (none, [], false)] := by decide

/-- [] だけでは長さ 1 以上が欠ける。[] と [_, ..] なら網羅する。 -/
example : inspect (.list boolTy) [plain [.list [] none []]] =
    (some [.long 1 0 0], [], false) := by decide

example : inspect (.list boolTy)
    [plain [.list [] none []], plain [.list [.wild] (some .skip) []]] =
    (none, [], false) := by decide

/-- 同じ分岐の重複はガードの有無によらず選ばれない。 -/
example : [plain [int ⟨1, by decide⟩, int ⟨1, by decide⟩], guarded [int ⟨1, by decide⟩, int ⟨1, by decide⟩]].map
    (fun arm => inspect intTy [arm]) =
    [(some [.other], [(0, 1)], false), (some [.wild], [(0, 1)], false)] := by decide

/-- ガードのある前の分岐は、後の分岐を覆わない。 -/
example : inspect intTy [guarded [int ⟨1, by decide⟩], plain [int ⟨1, by decide⟩], plain [.wild]] =
    (none, [], false) := by decide

/-- サロゲートだけの区間には Character の値がない。連続した問いは選ばれない。
10FFFF は Char.ofNat で書く。0〜96 が欠ける場合と全域の場合を区別する。 -/
example : inspect charTy
    [plain [chars 97 0xD7FF], plain [chars 0xE000 0x10FFFF], plain [chars 97 0x10FFFF]] =
    (some [.interval true 0 96], [(2, 0)], false) := by decide

example : inspect charTy [plain [chars 0 0x10FFFF]] = (none, [], false) := by decide

/-- 単一の全域、サロゲート前後、リテラルとの和、一点と値域の両端の穴。 -/
example : ([
    [chars 0 0xD7FF, chars 0xE000 0x10FFFF],
    [chars 0 96, .const (.character 'a'), chars 98 0x10FFFF],
    [chars 0 96, chars 98 0x10FFFF],
    [chars 1 0x10FFFF], [chars 0 0x10FFFE],
    [chars 0 0xD7FF, chars 0xE001 0x10FFFF],
    [chars 0 0xD7FE, chars 0xE000 0x10FFFF]] : List (List Pat)).map
    (fun ps => inspect charTy (ps.map fun p => plain [p])) =
    [(none, [], false), (none, [], false),
     (some [.interval true 97 97], [], false), (some [.interval true 0 0], [], false),
     (some [.interval true 0x10FFFF 0x10FFFF], [], false),
     (some [.interval true 0xE000 0xE000], [], false),
     (some [.interval true 0xD7FF 0xD7FF], [], false)] := by decide

/-- 全域後の分岐と同じ分岐内の重複は非選択。ガード行は後の分岐を覆わない。 -/
example : [
    inspect charTy [plain [chars 0 0x10FFFF], plain [.wild]],
    inspect charTy [plain [chars 0 0xD7FF], plain [chars 0xE000 0x10FFFF], plain [.wild]],
    inspect charTy [plain [chars 0 0x10FFFF, .wild]],
    inspect charTy [guarded [chars 0 0x10FFFF, .wild]],
    inspect charTy [guarded [chars 0 0x10FFFF], plain [chars 0 0x10FFFF]],
    inspect charTy [guarded [chars 0 0x10FFFF]]] =
    [(none, [(1, 0)], false), (none, [(2, 0)], false), (none, [(0, 1)], false),
     (some [.wild], [(0, 1)], false), (none, [], false), (some [.wild], [], false)] := by decide

/-- Character と Integer の全域は束縛できる。一点を欠く範囲は認めない。 -/
example : [irrefutable program ctors charTy (chars 0 0x10FFFF),
    irrefutable program ctors charTy (chars 1 0x10FFFF),
    irrefutable program ctors intTy (.range (.integer ⟨(-9223372036854775808), by decide⟩)
      (.integer ⟨9223372036854775807, by decide⟩))] = [true, false, true] := by decide

/-- 二欄それぞれの被覆だけでは、交差する組合せを覆ったことにならない。 -/
example : ([
    [[chars 0 0x10FFFF, bool true], [chars 0 0x10FFFF, bool false]],
    [[chars 0 96, bool true], [chars 97 0x10FFFF, bool false]]] : List (List (List Pat))).map
    (fun rows => (useful program ctors [charTy, boolTy] rows [.wild, .wild]).map
      (List.flatMap summarize)) =
    [none, some [.interval true 0 96, .boolean false]] := by decide

/-- 構成子の欄とリストにも同じ分割を適用し、外部viewの将来の形は残す。 -/
example : ([closedView, externalChoice] : List CoverageView).map (fun view =>
    inspectWithView view (.data "Choice" [charTy])
      [plain [.con "L" [chars 0 0x10FFFF]], plain [.con "R" [chars 0 0x10FFFF]]]) =
    [(none, [], [], false), (some [.future "Choice"], [], [], false)] := by rfl

example : inspect (.list charTy)
    [plain [.list [] none []], plain [.list [chars 0 0x10FFFF] (some .skip) []]] =
    (none, [], false) := by decide

/-- 問いを端の分割に含めないと、0 と 2 の間の 1 を見落とす。 -/
example : (useful program ctors [intTy] [[int ⟨0, by decide⟩], [int ⟨2, by decide⟩]]
    [.range (.integer ⟨0, by decide⟩) (.integer ⟨2, by decide⟩)]).map (List.flatMap summarize) =
    some [.interval false 1 1] := by decide

/-- 列の文字列の重複と、新しい文字列の問い。 -/
example : inspect (.base .string)
    [plain [.const (.string "old")], plain [.const (.string "old")], plain [.wild]] =
    (none, [(1, 0)], false) := by decide

example : (useful program ctors [.base .string] [[.const (.string "old")]]
    [.const (.string "new")]).map (List.flatMap summarize) = some [.string "new"] := by decide

/-- 型引数を置換し、構成子の引数に同じデータ型を入れたパターンを検査する。 -/
def nestedTy : Ty := .data "Choice" [.data "Choice" [boolTy]]
def nestedRows : List Arm :=
  [plain [.con "L" [.con "L" [.wild]]],
   plain [.con "L" [.con "R" [.wild]]], plain [.con "R" [.wild]]]

example : inspect nestedTy nestedRows = (none, [], false) := by decide

/-- 型引数とリストの要素の中でも同じ view で将来の形を調べる。
外側の型やリストだけで閉じた判定へ戻すと、この反例を失う。 -/
example : ([closedView, externalChoice] : List CoverageView).map (fun view =>
    [inspectWithView view nestedTy nestedRows,
     inspectWithView view (.list (.data "Choice" [boolTy]))
       [plain [.list [] none []],
        plain [.list [.con "L" [.wild]] (some .skip) []],
        plain [.list [.con "R" [.wild]] (some .skip) []]]]) =
    [[(none, [], [], false), (none, [], [], false)],
     [(some [.con "L" 1, .future "Choice"], [], [], false),
      (some [.long 1 1 0, .future "Choice"], [], [], false)]] := by rfl

example : inspect nestedTy
    [plain [.con "L" [.con "L" [.wild]]],
     plain [.con "L" [.con "R" [bool true]]], plain [.con "R" [.wild]]] =
    (some [.con "L" 1, .con "R" 1, .boolean false], [], false) := by decide

/-- Unit と必ず照合するリスト。空リストだけの束縛は必ず照合しない。 -/
example : [irrefutable program ctors (.base .unit) (.const .unit),
    irrefutable program ctors (.list boolTy) (.list [] (some .bind) []),
    irrefutable program ctors (.list boolTy) (.list [] none [])] = [true, true, false] := by decide

/-- rest = none の after を捨てると、長さ 1 の重複を見落とす。 -/
example : inspect (.list boolTy)
    [plain [.list [] none [.var]], plain [.list [.wild] none []], plain [.wild]] =
    (none, [(1, 0)], false) := by decide

/-- 長いリストの前後を独立して特殊化する。false..true の分岐が欠ける。 -/
example : inspect (.list boolTy)
    [plain [.list [] none []], plain [.list [.wild] none []],
     plain [.list [bool true] (some .skip) [.wild]],
     plain [.list [bool false] (some .skip) [bool false]]] =
    (some [.long 2 1 1, .boolean false, .boolean true], [], false) := by decide

/-- 長さの違う全ワイルドカード行は、問いを覆わない。 -/
example : ([ [[]], [[.wild, .wild]], [[.wild], [.wild, .wild]] ] : List (List (List Pat))).map
    (fun rows => (useful program ctors [intTy] rows [.wild]).isSome) =
    [true, true, false] := by decide

/-- 定数・範囲の種類が列の型と違う行は照合しない。問いなら有用側に倒す。 -/
example : ([.const (.character 'a'), .range (.character 'a') (.character 'z'),
    .range (.integer ⟨0, by decide⟩) (.character 'z'), .const (.boolean true), .const .unit,
    .const (.string "97"), .const (.float 0.0), .const (.byte 97),
    .const (.decimal 97 0), .const (.opaque "O" 97),
    .const (.integer8 97), .const (.integer16 97), .const (.integer32 97),
    .const (.unsignedInteger16 97), .const (.unsignedInteger32 97),
    .const (.unsignedInteger64 97), .const (.float32 0x42c20000)] : List Pat).map
    (fun p => ((useful program ctors [intTy] [[p]] [int ⟨97, by decide⟩]).isSome,
      (useful program ctors [intTy] [[.wild]] [p]).isSome)) =
    List.replicate 17 (true, true) := by decide

/-- 幅付きの数では定数の分岐は網羅性に寄与せず、ワイルドカードで覆う。 -/
example : ([.integer8 1, .integer16 1, .integer32 1, .unsignedInteger16 1,
    .unsignedInteger32 1, .unsignedInteger64 1, .float32 0x3f800000] : List Const).all
    (fun c => !(checkMatch program ctors c.type [plain [.const c]]).exhaustive &&
      (checkMatch program ctors c.type [plain [.wild]]).exhaustive) = true := by decide

example : ([.const (.integer ⟨97, by decide⟩), .range (.integer ⟨0, by decide⟩) (.integer ⟨127, by decide⟩)] : List Pat).map
    (fun p => (useful program ctors [charTy] [[p]] [.const (.character 'a')]).isSome) =
    [true, true] := by decide

/-- 型の列が尽きた、宣言と引数数が違う、型パラメータの非ワイルドカードの問い。 -/
example : [(useful program ctors [] [[.wild]] [.wild]).isSome,
    (useful program ctors [.data "Choice" [boolTy]] [[.wild]] [.con "L" []]).isSome,
    (useful program ctors [.data "Choice" []] [[.wild]] [.con "L" [.wild]]).isSome,
    (useful program ctors [.data "Other" [boolTy]] [[.wild]] [.con "L" [.wild]]).isSome,
    (useful program ctors [.tvar 0] [[.con "L" [.wild]]] [.con "L" [.wild]]).isSome] =
    [true, true, true, true, true] := by decide

/-- 余分な一覧の名前は値のない構成子として扱い、保守的な反例になりうる。 -/
example : ((checkMatch program (fun d => "missing" :: ctors d) (.data "Choice" [boolTy])
    [plain [.con "L" [.wild]], plain [.con "R" [.wild]]]).uncovered.map summarize) =
    some [.invalidCon "missing"] := by decide

/-- 宣言のない構成子の行が落ち、空の行列に対して有用と判定する。 -/
example : inspect (.data "Empty" []) [plain [.con "missing" []]] =
    (some [.wild], [], false) := by decide

/-- 燃料切れは有用側に倒し、記録を残す。 -/
example : (Coverage.usefulFuel program ctors 0 [boolTy] [[.wild]] [.wild]).fuelExhausted = true ∧
    (Coverage.usefulFuel program ctors 0 [boolTy] [[.wild]] [.wild]).witness.isSome := by decide

/-- slots が不整合でも、パターンの照合を覆う行に数える。firstAlt はここで失敗するが、
この言明の選択の定義は slots を使わない。 -/
def malformedSlots : List Arm :=
  [.mk [⟨.wild, [5]⟩] none (.ret (.const .unit)), plain [.wild]]

example : inspect intTy malformedSlots = (none, [(1, 0)], false) := by decide

example : (firstAlt (.const (.integer ⟨0, by decide⟩)) (malformedSlots.headD (plain [])).alts).isNone = true ∧
    (Pat.matchVal .wild (.const (.integer ⟨0, by decide⟩))).isSome := by decide

end CoverageExamples

end Benitoite.Release
