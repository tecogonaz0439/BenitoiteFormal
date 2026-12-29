import Benitoite.Release.Refinement.BuiltinLogic

/-! # 有限の登録表と実際の比較・分類の適用例 -/
namespace Benitoite.Release.Refinement.BuiltinLogicExamples
open BuiltinSchema

private def scalarEndpoints : List («Sort» × Term × Term) :=
    [(.character, .character 'a', .character 'b'), (.decimal, .decimal 1 0, .decimal 20 1),
      (.float64, .float64 4607182418800017408, .float64 4611686018427387904),
      (.float32, .float32 1065353216, .float32 1073741824)]
def closedComparisons : List (Pred × Bool) :=
  let numeric := scalarEndpoints.flatMap fun (s,a,b) =>
    (comparisons.zip [false,true,true,true,false,false]).map fun (o,r) => (.compare s o a b,r)
  numeric ++ [(.compare .boolean .eq (.boolean false) (.boolean true),false),
    (.compare .boolean .ne (.boolean false) (.boolean true),true),
    (.compare .string .eq (.string "a") (.string "b"),false),
    (.compare .string .ne (.string "a") (.string "b"),true),
    (.compare .unit .eq .unitValue .unitValue,true),
    (.compare .unit .ne .unitValue .unitValue,false)]

/-- 数の4sortについて、等しい端点と逆向きの端点を6比較で読む。 -/
def closedComparisonBoundaries : List (Pred × Bool) :=
  scalarEndpoints.flatMap fun (s,a,b) =>
    ((comparisons.zip [true,false,false,true,false,true]).map fun (o,r) => (.compare s o a a,r)) ++
    ((comparisons.zip [false,true,false,false,true,true]).map fun (o,r) => (.compare s o b a,r))

def closedClasses : List Pred :=
  let small := classes.zip [1065353216,2143289344,2139095040,4286578688,0,2147483648]
  let large := classes.zip [4607182418800017408,9221120237041090560,
    9218868437227405312,18442240474082181120,0,9223372036854775808]
  (small.map fun (c,b) => .floatClass .binary32 c (.float32 b)) ++
    (large.map fun (c,b) => .floatClass .binary64 c (.float64 b))

theorem comparisons_30 : closedComparisons.length = 30 ∧
    closedComparisons.all (fun (p,b) => p.evalClosed == some b) = true := by decide

theorem comparison_boundaries_48 : closedComparisonBoundaries.length = 48 ∧
    closedComparisonBoundaries.all (fun (p,b) => p.evalClosed == some b) = true := by decide

theorem classes_12 : closedClasses.length = 12 ∧
    closedClasses.all (fun p => p.evalClosed == some true) = true := by decide

def samples : List (List Pred × PreparedLeaf) :=
  [([], ⟨.truth,.closed,[],[]⟩),
   ([], ⟨.le (.integer 0) (.measure .listLength (.listValue [])),.lengthNonnegative,[],[]⟩),
   ([], ⟨.le (.integer 0) (.measure .bytesLength (.var 0)),.measureNonnegative,[.var 0],[]⟩),
   ([], ⟨.not (.and (.compare .boolean .eq (.var 0) (.boolean true))
      (.compare .boolean .eq (.var 0) (.boolean false))),.booleanApart,[.var 0],[]⟩),
   ([], ⟨implies (.not (.compare .float64 .eq (.var 0) (.var 1)))
      (.compare .float64 .ne (.var 0) (.var 1)),.compareComplement,[.var 0,.var 1],[]⟩),
   ([], ⟨implies (.charactersIn (.var 0) 'a' 'z') (.charactersIn (.var 0) 'A' '~'),
      .charactersSubset,[.var 0,.character 'a',.character 'z',.character 'A',.character '~'],[]⟩),
   ([], ⟨.not (.and (.constructorIs (.var 0) "A") (.constructorIs (.var 0) "B")),
      .constructorApart,[.var 0,.string "A",.string "B"],[]⟩),
   ([.constructorIs (.var 0) "A"],⟨.constructorIs (.var 0) "A",.sameObservation,[.var 0,.var 0],[0]⟩),
   ([], ⟨scalarOrder .decimal .ltLe (.var 0) (.var 1) (.var 2),.scalarOrder,[.var 0,.var 1,.var 2],[]⟩),
   ([], ⟨.and (.le (.integer 0) (.measure .characterCode (.var 0)))
      (.and (.le (.measure .characterCode (.var 0)) (.integer 1114111))
        (.or (.lt (.measure .characterCode (.var 0)) (.integer 55296))
          (.lt (.integer 57343) (.measure .characterCode (.var 0))))),.characterCodeRange,[.var 0],[]⟩),
   ([], ⟨characterCompare .le (.var 0) (.var 1),.characterCompare,[.var 0,.var 1],[]⟩),
   ([], ⟨floatClass .binary32 .positiveInfinity (.var 0) (.var 1),.floatCompareClass,[.var 0,.var 1],[]⟩),
   ([], ⟨divModPredicate 2 (.var 0),.divMod,[.var 0,.integer 2],[]⟩),
   ([], ⟨listSliceLengthPredicate (.var 0) (.var 1) (.var 2),.listSliceLength,[.var 0,.var 1,.var 2],[]⟩),
   ([], ⟨listAtSlicePredicate none .integer [] (.var 0) (.var 1) (.var 2) (.var 3),.listAtSlice .integer [] none,[.var 0,.var 1,.var 2,.var 3],[]⟩),
   ([], ⟨listSliceWholePredicate (.var 0),.listSliceWhole,[.var 0],[]⟩)]

theorem registered_samples : samples.length = 16 ∧
    samples.all (fun (Φ,l) => l.checkRaw [] .empty [] Φ) = true ∧
    samples.all (fun (Φ,l) => !(PreparedLeaf.checkRaw [] .empty [] Φ {l with predicate := .falsity})) = true := by decide

/-- 有効な葉に近い改竄。falsityへの一律の差し替えとは別に検査する。 -/
def alteredLeaves : List (List Pred × PreparedLeaf) :=
  [([], ⟨implies (.charactersIn (.var 0) 'A' '~') (.charactersIn (.var 0) 'a' 'z'),
      .charactersSubset, [.var 0,.character 'A',.character '~',.character 'a',.character 'z'], []⟩),
   ([], ⟨.not (.and (.constructorIs (.var 0) "A") (.constructorIs (.var 0) "A")),
      .constructorApart, [.var 0,.string "A",.string "A"], []⟩),
   ([], ⟨implies (.and (.compare .decimal .lt (.var 0) (.var 1))
        (.compare .decimal .lt (.var 1) (.var 2))) (.compare .decimal .lt (.var 2) (.var 0)),
      .scalarOrder, [.var 0,.var 1,.var 2], []⟩),
   ([], ⟨scalarOrder .string .ltTrans (.var 0) (.var 1) (.var 2),
      .scalarOrder, [.var 0,.var 1,.var 2], []⟩),
   ([.le (.var 0) (.integer 1),.le (.var 0) (.integer 1)],
      ⟨.le (.var 0) (.integer 1),.sameObservation,[.var 0,.var 0],[0,1]⟩),
   ([.and .truth .truth], ⟨.and .truth .truth,.sameObservation,[.var 0,.var 0],[0]⟩)]

theorem altered_leaves_rejected : alteredLeaves.length = 6 ∧
    alteredLeaves.all (fun (Φ,l) => !(l.checkRaw [] .empty [] Φ)) = true := by decide

/-- 旧二形は元の葉、開いた十形は登録表の全分岐を同じraw入口で読む。 -/
def registry : List (List PreparedLeaf) := samples.map fun (_, l) =>
  match l.lemma with
  | .closed | .lengthNonnegative => [l]
  | _ => (candidates l.lemma l.arguments).map fun p => {l with predicate := p, references := []}

theorem registry_105 : registry.map List.length = [1,1,7,3,22,1,1,16,30,1,6,12,1,1,1,1] ∧
    registry.flatten.length = 105 ∧ registry.flatten.all (PreparedLeaf.checkRaw [] .empty [] []) = true := by decide

-- 105行の具体検査と、任意の置換像での意味を同じ葉について合成する。
example (ν : ObservationEnv) (η : ObservationEnvModel) :
    ∀ l ∈ registry.flatten, (predBind ν l.predicate).interpret SymbolModel.empty η = true := by
  intro l hl
  exact PreparedLeaf.raw_sound_at ((List.all_eq_true.mp registry_105.2.2) l hl) ν η (.nil _ _ _ _ _) (by simp)

-- Floatの順序の否定は、eq/neの補則の表へ紛れ込ませない。
example : PreparedLeaf.checkRaw [] .empty [] []
    ⟨implies (.not (.compare .decimal .lt (.var 0) (.var 1)))
      (.compare .decimal .ge (.var 0) (.var 1)),.compareComplement,[.var 0,.var 1],[]⟩ = true := by decide
example : PreparedLeaf.checkRaw [] .empty [] []
    ⟨implies (.not (.compare .float64 .lt (.var 0) (.var 1)))
      (.compare .float64 .ge (.var 0) (.var 1)),.compareComplement,[.var 0,.var 1],[]⟩ = false := by decide

-- 前方参照と同じ名前だけの別項は、実際の先行原子を写す根拠にならない。
example : PreparedLeaf.checkRaw [] .empty [] [] ⟨.constructorIs (.var 0) "A",.sameObservation,[.var 0,.var 0],[0]⟩ = false ∧
    PreparedLeaf.checkRaw [] .empty [] [.constructorIs (.var 0) "A"]
      ⟨.constructorIs (.var 0) "A",.sameObservation,[.var 0,.var 1],[0]⟩ = false := by decide

-- listValueLength: 要素を並べたリストの値の長さはスロットの数である。束縛の変数のスロットと観測のないスロットを含んでよい。
def literalSlots : List (Option Term) := [some (.var 1), none, some (.var 0)]
def literalLength (n : Int) (slots : List (Option Term) := literalSlots) : Pred :=
  .eq (.measure .listLength (.listValue slots)) (.integer n)
example : (candidates .listValueLength [.listValue literalSlots]).length = 1 ∧
    (candidates .listValueLength [.listValue literalSlots]).all (predEq (literalLength 3)) = true := by decide
example : PreparedLeaf.checkRaw [] .empty [] [] ⟨literalLength 3,.listValueLength,[.listValue literalSlots],[]⟩ = true ∧
    PreparedLeaf.checkRaw [] .empty [] [] ⟨literalLength 0 [],.listValueLength,[.listValue []],[]⟩ = true := by decide
-- 長さの違い・別のリストの引数・リストの値でない引数・余分な引数・参照列・向きを変えた等号は候補に一致しない。
example : PreparedLeaf.checkRaw [] .empty [] [] ⟨literalLength 2,.listValueLength,[.listValue literalSlots],[]⟩ = false ∧
    PreparedLeaf.checkRaw [] .empty [] [] ⟨literalLength 3,.listValueLength,[.listValue [some (.var 0)]],[]⟩ = false ∧
    PreparedLeaf.checkRaw [] .empty [] [] ⟨.eq (.measure .listLength (.var 0)) (.integer 3),.listValueLength,[.var 0],[]⟩ = false ∧
    PreparedLeaf.checkRaw [] .empty [] [] ⟨literalLength 3,.listValueLength,[.listValue literalSlots,.var 0],[]⟩ = false ∧
    PreparedLeaf.checkRaw [] .empty [] [.truth] ⟨literalLength 3,.listValueLength,[.listValue literalSlots],[0]⟩ = false ∧
    PreparedLeaf.checkRaw [] .empty [] [] ⟨.eq (.integer 3) (.measure .listLength (.listValue literalSlots)),
      .listValueLength,[.listValue literalSlots],[]⟩ = false := by decide
-- Set の値の大きさは重複を除くので、この補題の対象にしない。
example : PreparedLeaf.checkRaw [] .empty [] [] ⟨.eq (.measure .setSize (.setValue [some (.integer 1), some (.integer 1)])) (.integer 2),
    .listValueLength,[.setValue [some (.integer 1), some (.integer 1)]],[]⟩ = false := by decide
-- 任意の置換像と全域の解釈での意味（閉性・観測の成功を仮定しない）。
example (ν : ObservationEnv) (η : ObservationEnvModel) :
    (predBind ν (literalLength 3)).interpret SymbolModel.empty η = true :=
  PreparedLeaf.raw_sound_at (L := []) (A := .empty) (S := []) (Φ := []) (l := ⟨literalLength 3,.listValueLength,[.listValue literalSlots],[]⟩)
    (by decide) ν η (.nil _ _ _ _ _) (by simp)

-- dataEqChain: 順向き・逆向き・混ざった向き・長さ1の鎖は受理する。
example : PreparedLeaf.checkRaw [] .empty [] [.dataEq (.var 0) (.var 1), .dataEq (.var 1) (.var 2)]
      ⟨.dataEq (.var 0) (.var 2), .dataEqChain, [], [0, 1]⟩ = true ∧
    PreparedLeaf.checkRaw [] .empty [] [.dataEq (.var 1) (.var 0), .dataEq (.var 2) (.var 1)]
      ⟨.dataEq (.var 0) (.var 2), .dataEqChain, [], [0, 1]⟩ = true ∧
    PreparedLeaf.checkRaw [] .empty [] [.dataEq (.var 0) (.var 1), .dataEq (.var 2) (.var 1)]
      ⟨.dataEq (.var 0) (.var 2), .dataEqChain, [], [0, 1]⟩ = true ∧
    PreparedLeaf.checkRaw [] .empty [] [.dataEq (.var 1) (.var 0)]
      ⟨.dataEq (.var 0) (.var 1), .dataEqChain, [], [0]⟩ = true := by decide
-- dataEqChain: 引数あり・参照なし・述語が dataEq でない・範囲外・原子でない事実・
-- 端点の不一致・終点の不一致は拒否する。
example : PreparedLeaf.checkRaw [] .empty [] [.dataEq (.var 0) (.var 1)]
      ⟨.dataEq (.var 0) (.var 1), .dataEqChain, [.var 0], [0]⟩ = false ∧
    PreparedLeaf.checkRaw [] .empty [] [.dataEq (.var 0) (.var 1)]
      ⟨.dataEq (.var 0) (.var 0), .dataEqChain, [], []⟩ = false ∧
    PreparedLeaf.checkRaw [] .empty [] [.dataEq (.var 0) (.var 1)]
      ⟨.truth, .dataEqChain, [], [0]⟩ = false ∧
    PreparedLeaf.checkRaw [] .empty [] [.dataEq (.var 0) (.var 1), .dataEq (.var 1) (.var 2)]
      ⟨.dataEq (.var 0) (.var 2), .dataEqChain, [], [5]⟩ = false ∧
    PreparedLeaf.checkRaw [] .empty [] [.not (.dataEq (.var 0) (.var 1))]
      ⟨.dataEq (.var 0) (.var 1), .dataEqChain, [], [0]⟩ = false ∧
    PreparedLeaf.checkRaw [] .empty [] [.and (.dataEq (.var 0) (.var 1)) (.dataEq (.var 1) (.var 2))]
      ⟨.dataEq (.var 0) (.var 2), .dataEqChain, [], [0]⟩ = false ∧
    PreparedLeaf.checkRaw [] .empty [] [.dataEq (.var 1) (.var 2)]
      ⟨.dataEq (.var 0) (.var 2), .dataEqChain, [], [0]⟩ = false ∧
    PreparedLeaf.checkRaw [] .empty [] [.dataEq (.var 0) (.var 1)]
      ⟨.dataEq (.var 0) (.var 2), .dataEqChain, [], [0]⟩ = false := by decide

-- NaNは自身との等号を満たさず、符号の違うゼロは数として等しい。
example : (Pred.compare .float64 .eq (.float64 9221120237041090560)
    (.float64 9221120237041090560)).evalClosed = some false ∧
    (Pred.compare .float64 .eq (.float64 0) (.float64 9223372036854775808)).evalClosed = some true := by decide

/-! 閉じた観測の照合（`sameClosedObservation`）の境界。処理系の `observations_match_lean_examples` の
行 `same_closed_observation_exact_boundaries` と同じ項で真偽を固定する。 -/

private def boxInt : FieldRef := ⟨"Box", "Box.Make", 0, .integer⟩
/-- 観測が失敗する項（整数でない加算）。全域のモデルは既定値で読む。 -/
private def failingAdd : Term := .add (.string "x") (.integer 1)
/-- 欄の項の観測が失敗する、射影の受け手。位置 0 は読めるが位置 1 の項の観測が失敗する。 -/
private def unreadFailing : Term := .dataValue "Box.Make" [some (.integer 1), some failingAdd]

-- 射影で読まない欄の失敗: 部分の観測は成功するが、照合は受けない。
example : (Term.field boxInt unreadFailing).observe (fun _ => none) = some (.integer 1) := rfl
example : sameClosedObservation (.field boxInt unreadFailing) (.integer 1) = false := by decide
-- `listLength` の引数の中の欄の失敗: 部分の観測の長さは 1 だが、照合は受けない。
example : (Term.measure .listLength (.listValue [some failingAdd])).observe (fun _ => none) =
    some (.integer 1) := rfl
example : sameClosedObservation (.measure .listLength (.listValue [some failingAdd])) (.integer 1) =
    false := by decide
-- 入れ子の構成子の深い欄の失敗: 部分の観測は欠けた欄と同じだが、照合は受けない。
example : sameClosedObservation (.dataValue "Box.Make" [some unreadFailing])
    (.dataValue "Box.Make" [some (.dataValue "Box.Make" [some (.integer 1), none])]) = false := by decide
-- 失敗の仕方が違う二つの集合と、失敗する欄と欠けた欄の組は受けない。
example : sameClosedObservation (.setValue [some (.field ⟨"Box", "Box.Make", 0, .string⟩
    (.dataValue "Box.Make" [some (.integer 7)]))]) (.setValue [some failingAdd]) = false := by decide
example : sameClosedObservation (.setValue [some failingAdd]) (.setValue [none]) = false := by decide
-- 欠けた欄どうしは受ける（構文に項の無い欄は失敗でない）。
example : sameClosedObservation (.setValue [none]) (.setValue [none]) = true := by decide
example : sameClosedObservation (.listValue [none, some (.integer 1)])
    (.listValue [none, some (.integer 1)]) = true := by decide
-- 失敗の無い閉じた項は、構文が違っても観測が同じなら受ける。
example : sameClosedObservation (.field boxInt (.dataValue "Box.Make" [some (.integer 1), none]))
    (.add (.integer 0) (.integer 1)) = true := by decide
-- 深い見方（`dataSeeG`）は列の欄の観測が失敗する項を全域のモデルで読む。`Box.Make([x + 1])`
-- （`x` は文字列）は `Box.Make([1])` と同じに見え、`Box.Make([欠けた欄])` とは違って見える
-- （処理系の `data_see_in` の同じ行）。
example : (candidates .dataEqClosed
    [.dataValue "Box.Make" [some (.listValue [some failingAdd])],
     .dataValue "Box.Make" [some (.listValue [some (.integer 1)])]]).length = 1 := by decide
example : (candidates .dataEqClosed
    [.dataValue "Box.Make" [some (.listValue [some failingAdd])],
     .dataValue "Box.Make" [some (.listValue [none])]]).length = 0 := by decide


/-! 正規表現の四つの葉・証人・移送・閉じた引数の手組みの検査 -/

private def regexCharA : Regex := .charClass [(97, 97)]
private def regexWitnessA : List RegexState :=
  [⟨[regexCharA], [regexCharA]⟩, ⟨[.epsilon], [.epsilon]⟩, ⟨[.empty], []⟩]
private def regexWitnessShifted : List RegexState :=
  [⟨[.charClass [(97, 98)]], [.charClass [(97, 98)]]⟩,
   ⟨[.epsilon], [.epsilon]⟩, ⟨[.empty], []⟩]
private def regexWitnessB : List RegexState :=
  [⟨[.charClass [(98, 98)]], [.charClass [(98, 98)]]⟩,
   ⟨[.epsilon], [.epsilon]⟩, ⟨[.empty], []⟩]

private def regexUnsatLeaf (witness : List RegexState) : PreparedLeaf :=
  ⟨regexUnsatPredicate (.var 0) ["a"] ["[a]"], .regexUnsat ["a"] ["[a]"] witness, [.var 0], []⟩

#guard PreparedLeaf.checkRaw [] .empty [] [] (regexUnsatLeaf regexWitnessA) &&
    !PreparedLeaf.checkRaw [] .empty [] [] {regexUnsatLeaf regexWitnessA with predicate := .truth} &&
    !PreparedLeaf.checkRaw [] .empty [] []
      {regexUnsatLeaf regexWitnessA with arguments := [.var 0, .var 1]} &&
    !PreparedLeaf.checkRaw [] .empty [] [] {regexUnsatLeaf regexWitnessA with references := [0]}

private def regexOf (pattern : String) : Regex := (Regex.parse pattern).getD .empty
private def regexWitnessPositiveOnly : List RegexState :=
  [⟨[regexOf "[0-9]+", regexOf "[a-z]+"], []⟩, ⟨[.empty], []⟩]
private def regexWitnessNegativeOnly : List RegexState :=
  [⟨[], [regexOf "(.|\\n)*"]⟩]
private def regexWitnessInvalidNegative : List RegexState :=
  [⟨[regexOf "a+"], [regexOf "[a-z]+"]⟩,
   ⟨[regexOf "a*"], [regexOf "[a-z]*"]⟩,
   ⟨[.empty], []⟩]

-- 片側だけの組: 正の原子が二つ以上で負が無い組と、負の原子だけの組も受理する。
-- 解析できない負のパターンは除いて候補を作る（`["[", "[a-z]+"]` は `["[a-z]+"]` として扱う）。
#guard PreparedLeaf.checkRaw [] .empty [] []
      ⟨regexUnsatPredicate (.var 0) ["[0-9]+", "[a-z]+"] [],
        .regexUnsat ["[0-9]+", "[a-z]+"] [] regexWitnessPositiveOnly, [.var 0], []⟩ &&
    PreparedLeaf.checkRaw [] .empty [] []
      ⟨regexUnsatPredicate (.var 0) [] ["(.|\\n)*"],
        .regexUnsat [] ["(.|\\n)*"] regexWitnessNegativeOnly, [.var 0], []⟩ &&
    PreparedLeaf.checkRaw [] .empty [] []
      ⟨regexUnsatPredicate (.var 0) ["a+"] ["[a-z]+"],
        .regexUnsat ["a+"] ["[", "[a-z]+"] regexWitnessInvalidNegative, [.var 0], []⟩ &&
    !PreparedLeaf.checkRaw [] .empty [] []
      ⟨regexUnsatPredicate (.var 0) ["a+"] ["[a-z]+", "["],
        .regexUnsat ["a+"] ["[a-z]+", "["] regexWitnessInvalidNegative, [.var 0], []⟩

-- 壊した証人: 閉包の状態を抜く、始めの状態を抜く、区間の境をずらす、別パターンの証人。
#guard !PreparedLeaf.checkRaw [] .empty [] []
      (regexUnsatLeaf (regexWitnessA.take 2)) &&
    !PreparedLeaf.checkRaw [] .empty [] []
      (regexUnsatLeaf (regexWitnessA.drop 1)) &&
    !PreparedLeaf.checkRaw [] .empty [] []
      (regexUnsatLeaf regexWitnessShifted) &&
    !PreparedLeaf.checkRaw [] .empty [] []
      (regexUnsatLeaf regexWitnessB)

-- 長さ・文字の範囲・バイト数・正しいパターンの葉。
#guard PreparedLeaf.checkRaw [] .empty [] []
      ⟨regexLengthPredicate "a" (.var 0) 1 (some 1), .regexLength "a", [.var 0], []⟩ &&
    !PreparedLeaf.checkRaw [] .empty [] []
      ⟨implies (regexMatchAtom (.var 0) (.string "a"))
        (.le (.measure .stringCharacters (.var 0)) (.integer 1)),
        .regexLength "a", [.var 0], []⟩ &&
    !PreparedLeaf.checkRaw [] .empty [] []
      ⟨regexLengthPredicate "a" (.var 0) 1 (some 1), .regexLength "[", [.var 0], []⟩ &&
    PreparedLeaf.checkRaw [] .empty [] []
      ⟨regexCharsPredicate "[a-z]" 'a' 'z' (.var 0),
        .regexChars "[a-z]" 'a' 'z', [.var 0], []⟩ &&
    !PreparedLeaf.checkRaw [] .empty [] []
      ⟨implies (regexMatchAtom (.var 0) (.string "[a-z]")) (.charactersIn (.var 0) 'a' 'z'),
        .regexChars "[a-z]" 'b' 'c', [.var 0], []⟩ &&
    PreparedLeaf.checkRaw [] .empty [] []
      ⟨charactersBytesPredicate (.var 0) 'a' 'z',
        .charactersBytes 'a' 'z', [.var 0], []⟩ &&
    PreparedLeaf.checkRaw [] .empty [] []
      ⟨regexPatternOfMatchPredicate (.var 0) (.var 1),
        .regexPatternOfMatch, [.var 0, .var 1], []⟩ &&
    !PreparedLeaf.checkRaw [] .empty [] []
      ⟨.truth, .regexPatternOfMatch, [.var 0, .var 1], []⟩

-- 対象とパターンの移送は三つの比較の形のそれぞれを含み、値の引数を閉じても同じ形である。
#guard !PreparedLeaf.checkRaw [] .empty [] []
      ⟨.truth, .fieldAtom .string [], [.var 0, .var 1, .var 2], []⟩ &&
    !PreparedLeaf.checkRaw [] .empty [] []
      ⟨regexUnsatPredicate (.var 0) ["a"] ["[a]"],
        .fieldAtom .string [], [.var 0, .var 1], []⟩

example : (candidates (.fieldAtom .string []) [.var 0, .var 1, .var 2]).length = 36 ∧
    (candidates (.fieldAtom .string []) [.var 0, .var 1, .var 2]).all (fun p =>
      PreparedLeaf.checkRaw [] .empty [] []
        ⟨p, .fieldAtom .string [], [.var 0, .var 1, .var 2], []⟩ = true) ∧
    (candidates (.fieldAtom .string []) [.var 0, .var 1]).length = 6 ∧
    (candidates (.fieldAtom .string []) [.var 0, .var 1]).all (fun p =>
      PreparedLeaf.checkRaw [] .empty [] []
        ⟨p, .fieldAtom .string [], [.var 0, .var 1], []⟩ = true) := by decide

#guard PreparedLeaf.checkRaw [] .empty [] []
      (regexUnsatLeaf regexWitnessA) &&
    PreparedLeaf.checkRaw [] .empty [] []
      ⟨regexUnsatPredicate (.string "abc") ["a"] ["[a]"],
        .regexUnsat ["a"] ["[a]"] regexWitnessA, [.string "abc"], []⟩ &&
    !PreparedLeaf.checkRaw [] .empty [] []
      ⟨regexUnsatPredicate (.string "abc") ["a"] ["[a]"],
        .regexUnsat ["a"] ["[a]"] regexWitnessA, [.var 0], []⟩ &&
    PreparedLeaf.checkRaw [] .empty [] []
      ⟨regexLengthPredicate "a" (.string "abc") 1 (some 1), .regexLength "a", [.string "abc"], []⟩ &&
    PreparedLeaf.checkRaw [] .empty [] []
      ⟨regexCharsPredicate "[a-z]" 'a' 'z' (.string "abc"),
        .regexChars "[a-z]" 'a' 'z', [.string "abc"], []⟩ &&
    PreparedLeaf.checkRaw [] .empty [] []
      ⟨charactersBytesPredicate (.string "abc") 'a' 'z',
        .charactersBytes 'a' 'z', [.string "abc"], []⟩ &&
    PreparedLeaf.checkRaw [] .empty [] []
      ⟨regexPatternOfMatchPredicate (.string "abc") (.string "a"),
        .regexPatternOfMatch, [.string "abc", .string "a"], []⟩

end Benitoite.Release.Refinement.BuiltinLogicExamples
