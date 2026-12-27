import Benitoite.Release.Refinement.ScopeSyntax

/-!
# 論理の記号の表

篩の論理の項 `Term.app` が参照する記号と署名の構文である（設計書 01-12「Refinement logic and its
soundness」）。新しい演算は、記号の表（`SymbolRef`）・葉の表（`BuiltinLemma`）・事実の規則のどれかに
一行を足す形で入れ、`Term` と `Pred` の構成子は増やさない。

- `SortSlot` は署名の各位置の sort である。型変数の位置は番号で区別し、型の代入が書き換える位置を決める。
- `ErasedTy` は篩と効果を消した型で、計算できる等しさを持ち、`Term` の中に置ける。
- `LogicBuiltin` は組込みの論理関数の行である。整数の `div`・`mod`、リストの要素・部分、正規表現の二行と、data と
  リストの値の大きさ `dataSize` と、観測を持たない欄の射影 `fieldProj` を持つ。`dataSize` は停止の義務が使う記号、
  `fieldProj` は `@reflect` の本体の写しが使う記号で、どちらも利用者は書けない。
-/
namespace Benitoite.Release.Refinement

/-- 署名の各位置の sort。`fixed` は sort の決まった型、`tvar` は型変数（番号で区別する）、
`unobserved` は観測の無い型（関数など）。 -/
inductive SortSlot where
  | fixed (s : «Sort»)
  | tvar (index : Nat)
  | unobserved
  deriving DecidableEq

mutual
  /-- 篩と効果を消した型。範囲の対象は種別だけを残す（`sort (.target k)`）。data の型引数の列は、
  計算できる等しさを導くため、`List` でなく相互の帰納型 `ErasedTyList` で持つ。 -/
  inductive ErasedTy where
    | sort (s : «Sort»)
    | data (d : DataName) (args : ErasedTyList)
    | list (a : ErasedTy)
    | map (k v : ErasedTy)
    | set (a : ErasedTy)
    | tvar (index : Nat)
    | other
  /-- `ErasedTy` の列。 -/
  inductive ErasedTyList where
    | nil
    | cons (head : ErasedTy) (tail : ErasedTyList)
end

deriving instance DecidableEq for ErasedTy, ErasedTyList

def ErasedTyList.ofList : List ErasedTy → ErasedTyList
  | [] => .nil
  | a :: as => .cons a (ofList as)

def ErasedTyList.toList : ErasedTyList → List ErasedTy
  | .nil => []
  | .cons a as => a :: as.toList

theorem ErasedTyList.toList_ofList (as : List ErasedTy) : (ofList as).toList = as := by
  induction as with
  | nil => rfl
  | cons a as ih => simp only [ofList, toList, ih]

/-- 署名。引数と結果の sort の列と、結果が data のときだけ data の名前と消した型引数を添える。`typeArgs` は
多相の記号の適用の型引数を位置ごとに `SortSlot` に写した列である。値の引数と結果の sort が同じでも、この列が異なる
適用を署名で区別できる。既定は空である。 -/
structure SymbolSig where
  arguments : List SortSlot
  result : SortSlot
  resultData : Option (DataName × ErasedTyList)
  typeArgs : List SortSlot := []
  deriving DecidableEq

/-- 署名の整形式。`resultData` は結果が data のときだけ持つ。 -/
def SymbolSig.WellFormed (sig : SymbolSig) : Prop :=
  sig.resultData.isSome = true → sig.result = .fixed .data

instance (sig : SymbolSig) : Decidable sig.WellFormed := by
  unfold SymbolSig.WellFormed; infer_instance

/-- 組込みの論理関数。行は、論理に新しい演算を入れる変更が足す。引数は署名の位置の順に
渡す。`intDiv`・`intMod` はともに整数二つを取り、除数が 0 のときの値は結果の既定値になる。 -/
inductive LogicBuiltin where
  | intDiv
  | intMod
  | listAt
  | listSlice
  | regexMatch
  | regexPattern
  /-- data とリストの値の大きさ（`Observation.dataSize`）。停止の義務の measure を項で読むための記号で、利用者の篩と
  本体には現れない。部分の観測（`LogicBuiltin.eval`）では値を持たず、全域のモデル（`SymbolModel.applyRef`）だけで読む。 -/
  | dataSize
  /-- 構成子 `constructor` の位置 `position` の欄の射影で、欄の型が観測を持たない場合に使う（設計書 4.11 節）。欄の
  観測をそのまま返す（観測の無い欄は `none`）。結果の位置は `unobserved` で、交換には出さない（交換の検査で断る）。
  欄の sort が固定なら `Term.field` を使う。 -/
  | fieldProj (owner : DataName) (constructor : ConName) (position : Nat)
  deriving DecidableEq

/-- リストの要素を取り出す記号の署名。結果の sort は要素の型の sort を写し、
要素が data のときはその名前と消した型引数を `resultData` に持つ。 -/
def listAtSig (s : «Sort») (resultData : Option (DataName × ErasedTyList) := none) : SymbolSig :=
  { arguments := [.fixed .list, .fixed .integer], result := .fixed s, resultData := resultData }

/-- 観測を持たない要素を取り出す記号の署名（設計書 4.11 節。結果の位置は `unobserved` で、交換には出さない）。 -/
def listAtUnobservedSig : SymbolSig :=
  { arguments := [.fixed .list, .fixed .integer], result := .unobserved, resultData := none }

/-- 観測を持たない欄の射影の署名。引数は data の値で、結果の位置は `unobserved` である。 -/
def fieldProjSig : SymbolSig :=
  { arguments := [.fixed .data], result := .unobserved, resultData := none }

/-- リストの部分を取り出す記号の署名。 -/
def listSliceSig : SymbolSig :=
  { arguments := [.fixed .list, .fixed .integer, .fixed .integer],
    result := .fixed .list, resultData := none }

/-- 正規表現の全体一致の記号の署名。対象とパターンの二つの文字列を取る。 -/
def regexMatchSig : SymbolSig :=
  { arguments := [.fixed .string, .fixed .string],
    result := .fixed .boolean, resultData := none }

/-- 正しいパターンかを表す記号の署名。パターンの文字列を取る。 -/
def regexPatternSig : SymbolSig :=
  { arguments := [.fixed .string],
    result := .fixed .boolean, resultData := none }

/-- 値の大きさの記号の署名。引数は data かリストの値（`s` は `.data` か `.list`）で、結果は整数である。 -/
def dataSizeSig (s : «Sort») : SymbolSig :=
  { arguments := [.fixed s], result := .fixed .integer, resultData := none }

/-- 行ごとの署名。`listAt` の結果の sort は出現ごとに選ぶので、ここでは整数を既定にする。`dataSize` の引数は data の
値を既定にする。 -/
def LogicBuiltin.signature : LogicBuiltin → SymbolSig
  | .intDiv | .intMod =>
      { arguments := [.fixed .integer, .fixed .integer],
        result := .fixed .integer, resultData := none }
  | .listAt => listAtSig .integer
  | .listSlice => listSliceSig
  | .regexMatch => regexMatchSig
  | .regexPattern => regexPatternSig
  | .dataSize => dataSizeSig .data
  | .fieldProj .. => fieldProjSig

/-- 行ごとの署名の形。`listAt` は引数の形と、結果が固定の sort か観測を持たない位置（`unobserved`。設計書 4.11 節の
観測を持たない要素）であること、`resultData` を持つなら結果が data で整形式であること、型引数の列（`typeArgs`）が
空であることを確かめる。観測を持たない結果の `listAt` と `fieldProj` は交換に出さない（交換の検査で断る）。
ほかの行は署名の全体の等しさで確かめるので、型引数の列が空であることも求める。`dataSize` は引数が data の署名と
リストの署名の二つを受ける。 -/
def LogicBuiltin.sigOk (b : LogicBuiltin) (sig : SymbolSig) : Bool :=
  match b with
  | .intDiv | .intMod => decide (sig = b.signature)
  | .listAt =>
      decide (sig.arguments = [.fixed .list, .fixed .integer]) &&
      ((match sig.result with | .fixed _ | .unobserved => true | _ => false) &&
        decide sig.WellFormed && sig.typeArgs.isEmpty)
  | .listSlice => decide (sig = listSliceSig)
  | .regexMatch => decide (sig = regexMatchSig)
  | .regexPattern => decide (sig = regexPatternSig)
  | .dataSize => decide (sig = dataSizeSig .data) || decide (sig = dataSizeSig .list)
  | .fieldProj .. => decide (sig = fieldProjSig)

/-- 記号。`defined` は利用者の関数、`param` は述語のパラメータ、`builtin` は組込みの論理関数である。 -/
inductive SymbolRef where
  | defined (name : FunName)
  | param (index : Nat)
  | builtin (b : LogicBuiltin)
  deriving DecidableEq

/-- 型変数の番号を書き換える（型の代入とずらしが使う）。 -/
def SortSlot.mapTVar (f : Nat → SortSlot) : SortSlot → SortSlot
  | .tvar i => f i
  | s => s

theorem SortSlot.mapTVar_id (s : SortSlot) : s.mapTVar .tvar = s := by
  cases s <;> rfl

end Benitoite.Release.Refinement
