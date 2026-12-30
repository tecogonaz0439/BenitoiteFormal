import Benitoite.Release.Refinement.BuiltinSchema
import Benitoite.Release.Refinement.ReflectLeafKind
import Benitoite.Release.Refinement.LogicReadVarsCheck
import Benitoite.Release.Refinement.LogicTypeSkeletons
import Benitoite.Release.Refinement.LogicReflectRowCheck

/-!
# 利用者の関数の定義を読む葉の行ごとの検査

`ReflectLeaf.check`（`ReflectLeafCheck.lean`）が行ごとに呼ぶ計算できる検査を置く。葉の引数は適用の項そのもので
（`appCongr` は二つ）、引数のスロット `List (Option Term)` を適用の項から取る。適用の署名は、行の署名を葉の型引数で
具体化したものに等しいことを求める。

- `appResult`・`appResultRec` のスロットの検査は、仮引数の型を型引数で具体化した型で分ける。観測の無い型の位置は何も
  求めず、data・list 以外の固定の sort の位置は sort と読む変数の検査だけを求め、list・data・型変数の位置は範囲の主張と
  一方向の照らし `ReflectLeaf.fits` を求める。仮引数の型の最上位の篩は照らしで読まず、前件の引数の篩が受け持つ。
- `unfold` のスロットの検査は、具体化した署名の引数の位置の sort だけを読む（`ReflectLeaf.argSlotsOk`）。観測の無い
  位置は何も求めず、ほかの位置は項が位置に合うことを求める。範囲の主張は読まない。節の結果の項は具体化した結果の位置に
  合うことを求める。
- `unfold`・`appResult`・`appResultRec` は、行の署名の位置が仮引数と結果の型の位置に等しく、署名の型引数が型パラメータの
  番号の列であることを求める（`ReflectLeaf.rowSlotsAgree`）。適用の項は署名の型引数を具体化した列で関数を読むので、行の
  型パラメータの数と署名の型引数の数が食い違う行では、適用の値と具体化した節・篩が別の型引数で読まれる。`appResultRec` の measure の項は整数の sort を持つことを求める。
- `unfold` の葉の前件は具体化した引数の篩と、前の節の guard の否定と、節の guard で、結論は適用の項と節の結果の項の
  反射的な原子（`ReflectLeaf.reflexiveConcl`）である。展開する関数は、範囲の `allowed` の関数か、本体の検査の範囲の
  今の成分（`recursion`）の関数に限る（`ReflectLeaf.unfoldable`）。
- 引数のスロットで読む行の篩・guard・節の結果・measure と、仮引数の型の入れ子の篩は、像を持つスロットの変数だけを読む
  ことを求める（`ReflectLeaf.bindsPred`・`ReflectLeaf.bindsTerm`）。観測の無い位置のスロット `none` を読む変数は、
  置換で既定の項に潰れ、呼ばれる側の引数の環境の読みと食い違うためである。
- `appResult`・`appResultRec` の葉の前件は具体化した引数の篩（`appResultRec` は measure の減少を足す）で、結論は具体化した
  結果の篩である。
- `appCongr` の葉の前件は、二つの適用の構文の異なる位置ごとの等しさで、型変数と観測の無い位置は構文の一致だけを受ける。
-/
namespace Benitoite.Release.Refinement
namespace ReflectLeaf

/-- 引数のスロットの置換（最後の引数が番号 0）。 -/
def argEnv (xs : List (Option Term)) : ObservationEnv := fun i => (xs.reverse[i]?).join

/-- 述語が、置換の像を持つ変数だけを読む。 -/
def bindsPred (ν : ObservationEnv) (p : Pred) : Bool := p.readVarsIn? fun j => (ν j).isSome

/-- 項が、置換の像を持つ変数だけを読む。 -/
def bindsTerm (ν : ObservationEnv) (t : Term) : Bool := t.readVarsIn? fun j => (ν j).isSome

/-- 結果の篩を読む置換（番号 0 が適用の項、`i + 1` が引数）。 -/
def resultEnv (app : Term) (xs : List (Option Term)) : ObservationEnv
  | 0 => some app
  | i + 1 => argEnv xs i

mutual
  /-- 消した型を型へ戻す。型変数は呼出し元の型変数として残す。 -/
  def openTy : ErasedTy → Ty
    | .sort s => s.closedTy
    | .data d as => .data d (openTys as)
    | .list a => .list (openTy a)
    | .map k v => .map (openTy k) (openTy v)
    | .set a => .set (openTy a)
    | .tvar k => .tvar k
    | .other => Ty.closedNoObs
  /-- 消した型の列を型の列へ戻す。 -/
  def openTys : ErasedTyList → List Ty
    | .nil => []
    | .cons a as => openTy a :: openTys as
end

mutual
  /-- 仮引数の型の型変数を、葉の型引数で具体化する（照らしが読む形だけを辿る）。 -/
  def instTy (ts : List ErasedTy) : Ty → Ty
    | .tvar k => ((ts[k]?).map openTy).getD Ty.closedNoObs
    | .refined a q => .refined (instTy ts a) (q.substTypeAt 0 ts)
    | .list a => .list (instTy ts a)
    | .data d as => .data d (instTys ts as)
    | a => a
  /-- 型の列の型変数を具体化する。 -/
  def instTys (ts : List ErasedTy) : List Ty → List Ty
    | [] => []
    | a :: as => instTy ts a :: instTys ts as
end

mutual
  /-- `a` の数学の意味が `p` の数学の意味を含む十分条件。`top` なら `p` の最上位の篩を読まない。`p` の篩は前の引数の
  置換 `σ` を自己の変数の下にずらして読み、像を持つ変数だけを読み、`a` の同じ位置の篩の連言に含まれることを求める。 -/
  def fits (σ : ObservationEnv) (top : Bool) (a : Ty) : Ty → Bool
    | .refined p q =>
        (top || q.conjuncts.all fun q' =>
            bindsPred (upValues σ) q' && a.refinementPredicates.any (predEq (predBind (upValues σ) q'))) &&
          fits σ top a p
    | .tvar j => match a.core with
      | .tvar k => j == k
      | _ => false
    | .list b => match a.core with
      | .list a' => fits σ false a' b
      | _ => false
    | .data d bs => match a.core with
      | .data d' as => d == d' && fitsList σ as bs
      | _ => false
    | p => match p.sort? with
      | none => true
      | some s => a.sort? == some s
  /-- 型引数の列ごとの `fits`。 -/
  def fitsList (σ : ObservationEnv) (as : List Ty) : List Ty → Bool
    | [] => as.isEmpty
    | b :: bs => match as with
      | a :: as => fits σ false a b && fitsList σ as bs
      | [] => false
end

/-- 範囲の主張を求める位置（list・data・型変数）。 -/
def needsClaim : Ty → Bool
  | .list _ | .data _ _ | .tvar _ => true
  | _ => false

/-- 一つのスロットの検査（`p₀` は具体化した仮引数の型、`σ` は前の引数の置換）。 -/
def slotOk (A : ResultScope) (S : List SortSlot) (σ : ObservationEnv) (p₀ : Ty) : Option Term → Bool
  | none => !needsClaim p₀.core && p₀.core.sort?.isNone
  | some t =>
    if needsClaim p₀.core then
      t.readVarsIn? (SortSlot.observedAt? S) &&
        A.typed.any fun (u, a) => termEq u t && fits σ true a p₀ && a.readVarsObserved? S
    else match p₀.core.sort? with
      | none => true
      | some s => t.readVarsIn? (SortSlot.observedAt? S) && t.sortsAs? S s

/-- 全てのスロットの検査。スロットの数は仮引数の数に等しい。 -/
def slotsOk (A : ResultScope) (S : List SortSlot) (d : LogicDef) (ts : List ErasedTy) (xs : List (Option Term)) :
    Bool :=
  xs.length == d.params.length &&
    ((List.range xs.length).zip (xs.zip d.params)).all fun (i, x, p) =>
      slotOk A S (argEnv (xs.take i)) (instTy ts p) x

/-- `unfold` のスロットの検査: 具体化した署名の引数の位置ごとに、観測の無い位置は何も求めず、ほかの位置は項を持ち、
読む変数が表の観測を持つ位置にあり、項が位置に合う。スロットの数は位置の数に等しい。 -/
def argSlotsOk (S : List SortSlot) : List SortSlot → List (Option Term) → Bool
  | [], [] => true
  | σ :: σs, x :: xs =>
    (match σ, x with
     | .unobserved, _ => true
     | _, some t => t.readVarsIn? (SortSlot.observedAt? S) && t.slotIn? S σ
     | _, none => false) && argSlotsOk S σs xs
  | _, _ => false

/-- 適用の項のスロット。関数と署名が合うときだけ。 -/
def appSlots? (f : FunName) (sig : SymbolSig) : Term → Option (List (Option Term))
  | .app (.defined g) sig' xs => if g == f && sig' == sig then some xs else none
  | _ => none

/-- 等しさの比較（`compare … eq`）が反射的な sort。 -/
def reflexiveCompareSort : «Sort» → Bool
  | .character | .boolean | .string | .unit | .decimal => true
  | _ => false

/-- `constructorFieldRelation cs a b` の構成子の列。 -/
def ctorNames? : Pred → Option (List ConName)
  | .truth => some []
  | .and (.or (.and (.constructorIs _ c) _) _) rest => (ctorNames? rest).map (c :: ·)
  | _ => none

/-- 結論 `c` が `lhs` と `rhs` の反射的な関係か。`res` は具体化した結果の位置。 -/
def reflexiveConcl (res : SortSlot) (lhs rhs : Term) (c : Pred) : Bool :=
  (match c with
   | .eq a b => termEq a lhs && termEq b rhs
   | .compare s .eq a b => reflexiveCompareSort s && termEq a lhs && termEq b rhs
   | .obsEq _ a b => termEq a lhs && termEq b rhs
   | _ => false) ||
  (match res with
   | .fixed s =>
     let cs := match c with
       | .and x _ => (ctorNames? x).getD []
       | _ => []
     predEq c (fieldRelation s cs none lhs rhs) ||
       (match c with
        | .eq (.measure m _) _ => predEq c (fieldRelation s cs (some m) lhs rhs)
        | _ => false)
   | _ => false)

/-- `appCongr` の一つの位置の等しさの前件。 -/
def slotEqOk (S : List SortSlot) (σ : SortSlot) (a b : Term) (p : Pred) : Bool :=
  match σ, p with
  | .fixed .integer, .eq a' b' => termEq a a' && termEq b b'
  | .fixed s, .compare s' .eq a' b' =>
      s == s' && (s == .character || s == .boolean || s == .string || s == .unit) && termEq a a' && termEq b b'
  | .fixed s, .obsEq s' a' b' =>
      s == s' && termEq a a' && termEq b b' &&
        ((SortSlot.viewSort (.fixed s)).isSome || (a.sortsAs? S s && b.sortsAs? S s))
  | _, _ => false

/-- `appCongr` の前件: 構文の異なる位置ごとに一つの等しさ。型変数と観測の無い位置は構文の一致だけ。 -/
def congrOk (S : List SortSlot) : List SortSlot → List (Option Term) → List (Option Term) → List Pred → Bool
  | σ :: σs, x :: xs, y :: ys, ps =>
    match x, y with
    | none, none => congrOk S σs xs ys ps
    | some a, some b =>
      if termEq a b then congrOk S σs xs ys ps
      else match ps with
        | p :: ps => slotEqOk S σ a b p && congrOk S σs xs ys ps
        | [] => false
    | _, _ => false
  | [], [], [], [] => true
  | _, _, _, _ => false

/-- 展開してよい関数: 範囲の `allowed` の関数か、本体の検査の範囲の今の成分の関数。 -/
def unfoldable (A : ResultScope) (f : FunName) : Bool :=
  A.allowed.contains f || match A.recursion with
    | some (fs, _) => fs.contains f
    | none => false

/-- 行の署名の位置が、仮引数と結果の型の位置に等しく、署名の型引数が型パラメータの番号の列である。 -/
def rowSlotsAgree (d : LogicDef) : Bool :=
  d.sig.arguments == d.params.map Ty.reflectSlot && d.sig.result == d.ret.reflectSlot &&
    d.sig.typeArgs == (List.range d.tparams).map SortSlot.tvar

/-- `unfold f ts k` の葉の検査（`d` は `f` の行）。節の結果の項は具体化した結果の位置に合うことを求める。 -/
def unfoldCheck (A : ResultScope) (S : List SortSlot) (f : FunName) (d : LogicDef) (ts : List ErasedTy) (k : Nat)
    (l : PreparedLeaf) : Bool :=
  unfoldable A f && ts.length == d.tparams && l.references.isEmpty && l.predicate.readVarsObserved? S &&
    let sig := d.sig.substTypeAt 0 ts
    let cls := d.instClauses 0 ts
    match l.arguments, l.predicate with
    | [app], .or (.not pre) c =>
      match appSlots? f sig app, cls[k]? with
      | some xs, some cl =>
        let ν := argEnv xs
        let refs := d.instArgumentRefinements 0 ts
        xs.length == d.params.length && argSlotsOk S sig.arguments xs && rowSlotsAgree d &&
          cl.result.slotIn? (d.instArgTable 0 ts) sig.result &&
          refs.all (bindsPred ν) && (cls.take (k + 1)).all (fun c => bindsPred ν c.guard) && bindsTerm ν cl.result &&
          predEq pre (Pred.ofConjuncts (refs.map (predBind ν) ++
            (cls.take k).map (fun c => Pred.not (predBind ν c.guard)) ++ [predBind ν cl.guard])) &&
          reflexiveConcl sig.result app (termBind ν cl.result) c
      | _, _ => false
    | _, _ => false

/-- `appResult`・`appResultRec` の葉の検査。`extra` は引数のスロットから前件に足す原子を作る。 -/
def resultCheck (A : ResultScope) (S : List SortSlot) (f : FunName) (d : LogicDef) (ts : List ErasedTy)
    (extra : List (Option Term) → Option (List Pred)) (l : PreparedLeaf) : Bool :=
  ts.length == d.tparams && l.references.isEmpty && l.predicate.readVarsObserved? S &&
    let sig := d.sig.substTypeAt 0 ts
    match l.arguments, l.predicate with
    | [app], .or (.not pre) c =>
      match appSlots? f sig app with
      | some xs =>
        match extra xs with
        | some es =>
          slotsOk A S d ts xs && rowSlotsAgree d && (d.instArgumentRefinements 0 ts).all (bindsPred (argEnv xs)) &&
            bindsPred (resultEnv app xs) (d.instResultRefinement 0 ts) &&
            predEq pre (Pred.ofConjuncts ((d.instArgumentRefinements 0 ts).map (predBind (argEnv xs)) ++ es)) &&
            predEq c (predBind (resultEnv app xs) (d.instResultRefinement 0 ts))
        | none => false
      | none => false
    | _, _ => false

/-- `appResultRec` の前件に足す measure の減少（`μ` は呼ばれる側の具体化した measure を引数で読んだ項）。measure の項は
具体化した引数の表の下で整数の sort を持つことを求める。 -/
def recMeasure (d : LogicDef) (ts : List ErasedTy) (m : Term) (xs : List (Option Term)) : Option (List Pred) :=
  (LogicDef.measureTerm? d.params.length d.params (d.instMeasure 0 ts)).bind fun μ =>
    if bindsTerm (argEnv xs) μ && μ.sortsAs? (d.instArgTable 0 ts) .integer then
      let μ' := termBind (argEnv xs) μ
      some [.le (.integer 0) μ', .lt μ' m]
    else none

/-- `appCongr` の葉の検査。範囲は読まない。 -/
def congrCheck (S : List SortSlot) (f : FunName) (d : LogicDef) (ts : List ErasedTy) (l : PreparedLeaf) : Bool :=
  ts.length == d.tparams && l.references.isEmpty && l.predicate.readVarsObserved? S &&
    let sig := d.sig.substTypeAt 0 ts
    match l.arguments, l.predicate with
    | [app₁, app₂], .or (.not pre) c =>
      match appSlots? f sig app₁, appSlots? f sig app₂ with
      | some xs, some ys =>
        xs.length == d.params.length && congrOk S sig.arguments xs ys pre.conjuncts &&
          reflexiveConcl sig.result app₁ app₂ c
      | _, _ => false
    | _, _ => false

end ReflectLeaf
end Benitoite.Release.Refinement
