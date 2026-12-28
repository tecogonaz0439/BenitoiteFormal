import Benitoite.Release.Refinement.MathReadingDataSize
import Benitoite.Release.Refinement.MathReadingValueTargets
import Benitoite.Release.Refinement.FieldRelationSyntax

/-!
# 部分値の葉の項の層と停止の義務

観測の層で示した部分値の葉（`MathReadingDataSize.lean` の `dataSize` の葉と、`MathReadingValueTargets.lean` の値の意味の
葉）を、本体の写しが作る項（`listAtTerm`・`listSliceTerm`・欄の射影 `.field r t`）の解釈 `Term.interpret` へ移し、停止の
義務の一つの呼出しの意味（`LogicDef.MeasureDecreasesAt`。呼ばれる側の measure の値が 0 以上で呼ぶ側の値より小さい）へ
つなぐ。

- リストのパターンの残り `listSlice(s, n, List.length(s) - m)` は、`1 ≤ n + m` のときだけ小さい。`[..rest]`（`n = 0`・
  `m = 0`）の残りは元のリストと同じ値で、大きさは減らない（下の例）。
- 欄の射影は、受け手が射影でも構成子の値の項でもない項（変数、記号の適用など）なら、受け手の解釈を射影した値である
  （`Term.interpret_field_base`）。一般の受け手では、data の深い見方 `dataSeeG` を射影した値として読む
  （`dataSeeG_field_data`・`observeAs_field_result` の一段）。どちらも構成子の名前が空でない `constructorIs` の下で
  大きさが減る。
- 文脈の変数の型の最上位に篩が付く場合（`List[a]{l | …}`・`Tree{t | …}`）のために、型の核（`Ty.core`）で読む形を置く。
- 相互再帰の多分木（`size`・`sizeAll`。既定の measure はどちらも `dataSize`）の三つの義務の例を置く。
-/
namespace Benitoite.Release.Refinement

/-! ## 項の解釈 -/

theorem Observation.alignTo_some_list (xs : List (Option Observation)) :
    Observation.alignTo (some .list) (some (.listValue xs)) = some (.listValue xs) := by
  simp [Observation.alignTo, Observation.sort]

theorem Observation.alignTo_some_integer (k : Int) :
    Observation.alignTo (some .integer) (some (.integer k)) = some (.integer k) := by
  simp [Observation.alignTo, Observation.sort]

/-- 固定の sort へそろえた値は、いつも値を持ち、その sort はそろえた sort である。 -/
theorem Observation.alignTo_some_exists (s : «Sort») (x : Option Observation) :
    ∃ o, Observation.alignTo (some s) x = some o ∧ o.sort = s := by
  cases x with
  | none => exact ⟨_, rfl, Observation.default_sort s⟩
  | some o =>
    refine ⟨_, rfl, ?_⟩
    by_cases h : o.sort = s
    · simp [h]
    · simp [h, Observation.default_sort]

@[simp] theorem Term.interpret_integer (ι : SymbolModel) (η : ObservationEnvModel) (k : Int) :
    (Term.integer k).interpret ι η = some (.integer k) := rfl

/-- 要素を取り出す項の解釈は、組込みの `listAt` を、引数をリストと整数へそろえて当て、結果を要素の sort へそろえた値である。 -/
theorem Term.interpret_listAtTerm (ι : SymbolModel) (η : ObservationEnvModel) (s : «Sort») (l i : Term)
    (rd : Option (DataName × ErasedTyList)) :
    (listAtTerm s l i rd).interpret ι η =
      Observation.alignTo (some s) (LogicBuiltin.evalListAt
        [Observation.alignTo (some .list) (l.interpret ι η), Observation.alignTo (some .integer) (i.interpret ι η)]) := by
  simp [listAtTerm, listAtSig, Term.interpret, symArgs, SymbolModel.applyRef, SortSlot.resolve, SortSlot.viewSort]

/-- 部分列を取り出す項の解釈は、組込みの `listSlice` を、引数をリストと整数へそろえて当て、結果をリストへそろえた値である。 -/
theorem Term.interpret_listSliceTerm (ι : SymbolModel) (η : ObservationEnvModel) (l a b : Term) :
    (listSliceTerm l a b).interpret ι η =
      Observation.alignTo (some .list) (LogicBuiltin.eval .listSlice
        [Observation.alignTo (some .list) (l.interpret ι η), Observation.alignTo (some .integer) (a.interpret ι η),
          Observation.alignTo (some .integer) (b.interpret ι η)]) := by
  simp [listSliceTerm, listSliceSig, Term.interpret, symArgs, SymbolModel.applyRef, SortSlot.resolve,
    SortSlot.viewSort]

/-- リストのパターンが作る長さの項 `List.length(s) + c` の解釈。 -/
theorem Term.interpret_patternLength {ι : SymbolModel} {η : ObservationEnvModel} {s : Term}
    {xs : List (Option Observation)} (hs : s.interpret ι η = some (.listValue xs)) (c : Int) :
    (Term.add (.measure .listLength s) (.integer c)).interpret ι η = some (.integer ((xs.length : Int) + c)) := by
  simp [Term.interpret, hs, Observation.measure, Observation.integerD]

/-- 受け手が射影でも構成子の値の項でもない項の欄の射影は、受け手の解釈を射影した値である（値が無ければ欄の結果の sort の
既定値）。 -/
theorem Term.interpret_field_base {ι : SymbolModel} {η : ObservationEnvModel} {t : Term}
    (hf : ∀ r' t', t ≠ .field r' t') (hd : ∀ c xs, t ≠ .dataValue c xs) (r : FieldRef) :
    (Term.field r t).interpret ι η =
      some (match t.interpret ι η with
        | some v => v.projectField r
        | none => Observation.default r.result) := by
  cases t with
  | field r' t' => exact absurd rfl (hf r' t')
  | dataValue c xs => exact absurd rfl (hd c xs)
  | _ => rfl

/-- 受け手が射影でも構成子の値の項でもない項の data の深い見方は、data の見方（`observeAs`）である。 -/
theorem dataSeeG_base {ι : SymbolModel} {η : ObservationEnvModel} {t : Term}
    (hf : ∀ r' t', t ≠ .field r' t') (hd : ∀ c xs, t ≠ .dataValue c xs) :
    dataSeeG ι η t = observeAs ι η .data t := by
  have hv : dataSeeView ι η [] t = none := by
    cases t with
    | field r' t' => exact absurd rfl (hf r' t')
    | dataValue c xs => exact absurd rfl (hd c xs)
    | _ => rfl
  simp only [dataSeeG, dataViewG, hv]
  exact normalizeData_interpret_data η t

/-! ## `dataSize` の葉（項の層） -/

/-- 設計の葉 `dataSizeListAt` の項の層: 範囲の中の位置の `listAt(l, i)` の項の値は、どの要素の sort へそろえても、`l` の
値より小さい。 -/
theorem listAtTerm_dataSize_lt {ι : SymbolModel} {η : ObservationEnvModel} {s : «Sort»} {l i : Term}
    {rd : Option (DataName × ErasedTyList)} {xs : List (Option Observation)} {k : Int}
    (hl : l.interpret ι η = some (.listValue xs)) (hi : i.interpret ι η = some (.integer k)) (h0 : 0 ≤ k)
    (hk : k < (xs.length : Int)) :
    ∃ o, (listAtTerm s l i rd).interpret ι η = some o ∧ o.sort = s ∧
      o.dataSize < (Observation.listValue xs).dataSize := by
  rw [Term.interpret_listAtTerm, hl, hi, Observation.alignTo_some_list, Observation.alignTo_some_integer]
  obtain ⟨o, ho, hs⟩ := Observation.alignTo_some_exists s
    (LogicBuiltin.evalListAt [some (.listValue xs), some (.integer k)])
  exact ⟨o, ho, hs, Observation.dataSize_listAt_lt h0 hk (some s) ho⟩

/-- 設計の葉 `dataSizeListSlice` の項の層: リストのパターンの残り `listSlice(s, n, List.length(s) - m)` の項の値は、
`1 ≤ n + m` かつ `n + m ≤ List.length(s)` なら、`s` の値より小さい。`n = m = 0`（`[..rest]`）では減らない。 -/
theorem listSliceTerm_pattern_dataSize_lt {ι : SymbolModel} {η : ObservationEnvModel} {s : Term}
    {xs : List (Option Observation)} {n m : Nat} (hs : s.interpret ι η = some (.listValue xs))
    (hnm : 1 ≤ n + m) (hle : n + m ≤ xs.length) :
    ∃ ys, (listSliceTerm s (.integer n) (.add (.measure .listLength s) (.integer (-(m : Int))))).interpret ι η =
        some (.listValue ys) ∧ (Observation.listValue ys).dataSize < (Observation.listValue xs).dataSize := by
  obtain ⟨ys, he, hlt⟩ := Observation.dataSize_listSlice_pattern_lt (xs := xs) hnm hle
  refine ⟨ys, ?_, hlt⟩
  rw [Term.interpret_listSliceTerm, hs, Term.interpret_patternLength hs, Term.interpret_integer,
    Observation.alignTo_some_list, Observation.alignTo_some_integer, Observation.alignTo_some_integer,
    ← Int.sub_eq_add_neg, he,
    Observation.alignTo_some_list]

/-- 設計の葉 `dataSizeField` の項の層（受け手が射影でも構成子の値の項でもない場合）: 構成子の名前が空でない
`constructorIs(t, c)` が真なら、`t` の欄の射影の項の値は `t` の値より小さい。 -/
theorem field_dataSize_lt_of_constructorIs {ι : SymbolModel} {η : ObservationEnvModel} {t : Term}
    (hf : ∀ r' t', t ≠ .field r' t') (hd : ∀ c xs, t ≠ .dataValue c xs) {c : ConName}
    (h : (Pred.constructorIs t c).interpret ι η = true) (hc : c ≠ "") (r : FieldRef) :
    ∃ o xs, (Term.field r t).interpret ι η = some o ∧ t.interpret ι η = some (.dataValue c xs) ∧
      o.sort = r.result ∧ o.dataSize < (Observation.dataValue c xs).dataSize := by
  obtain ⟨xs, ht, _⟩ := Pred.constructorIs_observeAs h hc
  refine ⟨_, xs, by rw [Term.interpret_field_base hf hd, ht], ht, Observation.projectField_sort _ r,
    Observation.dataSize_projectField_lt hc r⟩

/-- `constructorIs(t, c)` が真で `c` が空でなければ、`t` の data の深い見方は構成子 `c` の値である。 -/
theorem dataSeeG_of_constructorIs {ι : SymbolModel} {η : ObservationEnvModel} {t : Term} {c : ConName}
    (h : (Pred.constructorIs t c).interpret ι η = true) (hc : c ≠ "") :
    ∃ ys, dataSeeG ι η t = .dataValue c ys := by
  obtain ⟨xs, _, he⟩ := Pred.constructorIs_observeAs h hc
  exact dataSeeG_constructor_of_observeAs he

/-- 設計の葉 `dataSizeField` の深い見方の層（一般の受け手）: 構成子の名前が空でない `constructorIs(t, c)` が真なら、
結果が data の欄の射影の深い見方の大きさは、`t` の深い見方の大きさより小さい。 -/
theorem dataSeeG_field_dataSize_lt {ι : SymbolModel} {η : ObservationEnvModel} {t : Term} {c : ConName}
    (h : (Pred.constructorIs t c).interpret ι η = true) (hc : c ≠ "") {r : FieldRef} (hr : r.result = .data) :
    (dataSeeG ι η (.field r t)).dataSize < (dataSeeG ι η t).dataSize := by
  obtain ⟨ys, hy⟩ := dataSeeG_of_constructorIs h hc
  rw [dataSeeG_field_data hr, hy]
  exact Observation.dataSize_projectField_lt hc r

/-- 結果が data でない欄（リストの欄など）の射影の見方の大きさは、`t` の深い見方の大きさより小さい。 -/
theorem observeAs_field_dataSize_lt {ι : SymbolModel} {η : ObservationEnvModel} {t : Term} {c : ConName}
    (h : (Pred.constructorIs t c).interpret ι η = true) (hc : c ≠ "") {r : FieldRef} (hr : r.result ≠ .data) :
    (observeAs ι η r.result (.field r t)).dataSize < (dataSeeG ι η t).dataSize := by
  obtain ⟨ys, hy⟩ := dataSeeG_of_constructorIs h hc
  rw [observeAs_field_result hr, hy]
  exact Observation.dataSize_projectField_lt hc r

/-! ## 停止の義務の一つの呼出し -/

/-- 停止の義務の一つの呼出しの意味: 呼ばれる側の行 `dg` の measure の値が、呼出しの引数の観測 `os'` で 0 以上であり、
呼ぶ側の行 `df` の measure の値（呼ぶ側の引数の観測 `os`）より小さい（`ScopeHoldsAt` の `recursion` の欄が求める形）。 -/
def LogicDef.MeasureDecreasesAt (df dg : LogicDef) (ι : SymbolModel) (os os' : List (Option Observation)) : Prop :=
  ∃ k n, dg.measureAt ι os' = some k ∧ df.measureAt ι os = some n ∧ 0 ≤ k ∧ k < n

/-- `dataSize` の行の measure の値は、位置の引数の観測が data かリストの sort なら、その大きさである。 -/
theorem LogicDef.measureAt_dataSize_of_sort {d : LogicDef} {i : Nat} (hm : d.measure = .dataSize i)
    (ι : SymbolModel) {os : List (Option Observation)} {o : Observation} (ho : (os[i]?).join = some o)
    (hs : o.sort = .data ∨ o.sort = .list) : d.measureAt ι os = some (o.dataSize : Int) := by
  cases o with
  | dataValue c xs => exact LogicDef.measureAt_dataSize hm ι ho
  | listValue xs => exact LogicDef.measureAt_dataSize_list hm ι ho
  | _ => simp [Observation.sort] at hs

/-- 呼ぶ側と呼ばれる側の measure がどちらも `dataSize` なら、呼ばれる側の位置の引数の大きさが呼ぶ側の位置の引数の大きさより
小さいことが、停止の義務の一つの呼出しの意味である。 -/
theorem LogicDef.measureDecreasesAt_dataSize {df dg : LogicDef} {i j : Nat} (hf : df.measure = .dataSize i)
    (hg : dg.measure = .dataSize j) (ι : SymbolModel) {os os' : List (Option Observation)} {o o' : Observation}
    (ho : (os[i]?).join = some o) (ho' : (os'[j]?).join = some o') (hs : o.sort = .data ∨ o.sort = .list)
    (hs' : o'.sort = .data ∨ o'.sort = .list) (hlt : o'.dataSize < o.dataSize) :
    df.MeasureDecreasesAt dg ι os os' :=
  ⟨_, _, LogicDef.measureAt_dataSize_of_sort hg ι ho' hs', LogicDef.measureAt_dataSize_of_sort hf ι ho hs,
    by omega, by omega⟩

/-- 停止の義務の一つの呼出しの意味は、`ScopeHoldsAt` の `recursion` の欄の前提（measure の値が 0 以上で、呼ぶ側の
measure の項の値より小さい）を与える。呼ぶ側の measure の項の値は、呼ぶ側の行の measure の値である。

この形は呼ぶ側の measure を呼ばれる側の具体化の割当で読む（`hmn`）。呼ぶ側の measure が多相の呼出しを持つ `.metric`
の行では、呼ぶ側の範囲の項の値（`hn`、呼ぶ側の記号の意味で読む）と `hmn` の値が食い違い、`hmn` を満たせないことがある。
その行では、二つの記号の意味で読む `ScopeHoldsAt.nested_rec_of_decreasesBetween`（`MathReadingMeasureModels.lean`）を
使う。 -/
theorem ScopeHoldsAt.nested_rec_of_decreases {cons L ι η A fs m g} {df d : LogicDef} {ts os os' n}
    (hA : ScopeHoldsAt cons L ι η A) (hr : A.recursion = some (fs, m)) (hg : g ∈ fs) (hd : L.lookup g = some d)
    (hdec : df.MeasureDecreasesAt d (ι.withTypeArgs (Ty.typeArgSorts ts)) os os')
    (hn : m.interpret ι η = some (.integer n)) (hmn : df.measureAt (ι.withTypeArgs (Ty.typeArgSorts ts)) os = some n)
    (hl : ts.length = d.tparams) (hw : ∀ t ∈ ts, t.WF 0 0 0) (ho : ∀ t ∈ ts, t.Ordinary)
    (ha : MathArgs cons (ι.withTypeArgs (Ty.typeArgSorts ts)) (d.params.map (·.subst ts [])) os')
    (hargs : ∀ p ∈ d.argumentRefinements,
      p.interpret (ι.withTypeArgs (Ty.typeArgSorts ts)) (ObservationEnvModel.ofArgs os') = true) :
    MathMeaning cons (ι.withTypeArgs (Ty.typeArgSorts ts)) (ObservationEnvModel.ofArgs os') (d.ret.subst ts [])
      (ι.apply (.defined g) (Ty.typeArgSorts ts) os') := by
  obtain ⟨k, n', hk, hn', h0, hlt⟩ := hdec
  rw [hmn] at hn'
  cases hn'
  exact hA.nested_rec hr hg hd hk hn h0 hlt hl hw ho ha hargs

/-- 葉 `dataSizeListAt` の義務: 呼ぶ側の位置の引数がリストの値で、呼出しの引数が範囲の中の位置の要素の項（要素の sort は
data かリスト）なら、停止の義務の一つの呼出しが成り立つ。 -/
theorem measureDecreasesAt_listAt {df dg : LogicDef} {i j : Nat} (hf : df.measure = .dataSize i)
    (hg : dg.measure = .dataSize j) (ι ι' : SymbolModel) {η : ObservationEnvModel} {os os' : List (Option Observation)}
    {xs : List (Option Observation)} (ho : (os[i]?).join = some (.listValue xs)) {s : «Sort»}
    (hs : s = .data ∨ s = .list) {l idx : Term} {rd : Option (DataName × ErasedTyList)}
    (ho' : os'[j]? = some ((listAtTerm s l idx rd).interpret ι' η))
    (hl : l.interpret ι' η = some (.listValue xs)) {k : Int} (hi : idx.interpret ι' η = some (.integer k))
    (h0 : 0 ≤ k) (hk : k < (xs.length : Int)) :
    df.MeasureDecreasesAt dg ι os os' := by
  obtain ⟨o, he, hso, hlt⟩ := listAtTerm_dataSize_lt (s := s) (rd := rd) hl hi h0 hk
  rw [he] at ho'
  exact LogicDef.measureDecreasesAt_dataSize hf hg ι ho (by simp [ho']) (by simp [Observation.sort])
    (by rw [hso]; exact hs) hlt

/-- 葉 `dataSizeListSlice` の義務: リストのパターンの残り（`1 ≤ n + m`）を渡す呼出し。 -/
theorem measureDecreasesAt_listSlicePattern {df dg : LogicDef} {i j : Nat} (hf : df.measure = .dataSize i)
    (hg : dg.measure = .dataSize j) (ι ι' : SymbolModel) {η : ObservationEnvModel} {os os' : List (Option Observation)}
    {xs : List (Option Observation)} (ho : (os[i]?).join = some (.listValue xs)) {s : Term} {n m : Nat}
    (ho' : os'[j]? = some ((listSliceTerm s (.integer n) (.add (.measure .listLength s) (.integer (-(m : Int))))).interpret ι' η))
    (hs : s.interpret ι' η = some (.listValue xs)) (hnm : 1 ≤ n + m) (hle : n + m ≤ xs.length) :
    df.MeasureDecreasesAt dg ι os os' := by
  obtain ⟨ys, he, hlt⟩ := listSliceTerm_pattern_dataSize_lt hs hnm hle
  rw [he] at ho'
  exact LogicDef.measureDecreasesAt_dataSize hf hg ι ho (by simp [ho']) (by simp [Observation.sort])
    (by simp [Observation.sort]) hlt

/-- 葉 `dataSizeField` の義務: 受け手が射影でも構成子の値の項でもない項 `t` の値が呼ぶ側の位置の引数で、構成子の名前が
空でない `constructorIs(t, c)` が真なら、結果が data かリストの欄の射影を渡す呼出し。 -/
theorem measureDecreasesAt_field {df dg : LogicDef} {i j : Nat} (hf : df.measure = .dataSize i)
    (hg : dg.measure = .dataSize j) (ι ι' : SymbolModel) {η : ObservationEnvModel} {os os' : List (Option Observation)}
    {t : Term} (hft : ∀ r' t', t ≠ .field r' t') (hdt : ∀ c xs, t ≠ .dataValue c xs)
    (ho : (os[i]?).join = t.interpret ι' η) {c : ConName}
    (h : (Pred.constructorIs t c).interpret ι' η = true) (hc : c ≠ "") {r : FieldRef}
    (hr : r.result = .data ∨ r.result = .list) (ho' : os'[j]? = some ((Term.field r t).interpret ι' η)) :
    df.MeasureDecreasesAt dg ι os os' := by
  obtain ⟨o, xs, he, ht, hso, hlt⟩ := field_dataSize_lt_of_constructorIs hft hdt h hc r
  rw [he] at ho'
  rw [ht] at ho
  exact LogicDef.measureDecreasesAt_dataSize hf hg ι ho (by simp [ho']) (by simp [Observation.sort])
    (by rw [hso]; exact hr) hlt

/-! ## 型の最上位の篩を外した文脈の形

文脈の変数の型が最上位に篩を持つ場合（`List[a]{l | 0 < List.length(l)}`・`Tree{t | isNode(t)}`）にも当てられるよう、
型の核（`Ty.core`）が `List[a]`・`d[ts]` であることから読む。 -/

/-- 型の核がリストの型なら、リストの値の要素は要素の型（正規形）の値の意味を持つ。 -/
theorem ValueMeaningWith.core_list_elems {ι P η a e elems} (h : ValueMeaningWith ι P η a (.list elems))
    (hc : a.core = .list e) : ValueMeaningEachWith ι P η e.norm elems := by
  cases h with
  | mk hs _ _ =>
    rw [Ty.core_norm, hc] at hs
    simp only [Ty.norm] at hs
    generalize he : Ty.list e.norm = t at hs
    generalize hv : Val.list elems = w at hs
    cases hs with
    | list hx => cases he; cases hv; exact hx
    | const => cases hv
    | con => cases he
    | atError => simp [atErrorType] at he
    | _ => first | cases he | cases hv

/-- `listAt_meaning_ctx` の、文脈の型の核で読む形。 -/
theorem listAt_meaning_ctx_core {ι P η} {as : List Ty} {vs : List Val} (h : ValueMeaningsWith ι P η as vs)
    (hw : Val.TargetsWFList vs) {j : Nat} {a e : Ty} {elems : List Val} (ha : as[j]? = some a)
    (hc : a.core = .list e) (hv : vs[j]? = some (.list elems)) {i : Nat} (hi : i < elems.length) :
    MathMeaning P.cons ι η e (LogicBuiltin.eval .listAt [selfObservation (.list elems), some (.integer i)]) :=
  (MathMeaning.norm_iff e _).mp
    (listAt_elem_meaning ((h.get? ha hv).core_list_elems hc) (hw.getElem hv).list_elems hi)

/-- `listSlice_meaning_ctx` の、文脈の型の核で読む形。 -/
theorem listSlice_meaning_ctx_core {ι P η} {as : List Ty} {vs : List Val} (h : ValueMeaningsWith ι P η as vs)
    (hw : Val.TargetsWFList vs) {j : Nat} {a e : Ty} {elems : List Val} (ha : as[j]? = some a)
    (hc : a.core = .list e) (hv : vs[j]? = some (.list elems)) {m n : Nat} (hmn : m ≤ n) (hn : n ≤ elems.length) :
    LogicBuiltin.eval .listSlice [selfObservation (.list elems), some (.integer m), some (.integer n)] =
        selfObservation (.list ((elems.drop m).take (n - m))) ∧
      ValueMeaningEachWith ι P η e.norm ((elems.drop m).take (n - m)) ∧
      (Val.list ((elems.drop m).take (n - m))).TargetsWF ∧
      MathMeaning P.cons ι η (.list e)
        (LogicBuiltin.eval .listSlice [selfObservation (.list elems), some (.integer m), some (.integer n)]) := by
  have hsub : ((elems.drop m).take (n - m)).Sublist elems := (List.take_sublist _ _).trans (List.drop_sublist _ _)
  have he := ((h.get? ha hv).core_list_elems hc).sublist hsub
  refine ⟨listSlice_selfObservation elems hmn hn, he, (hw.getElem hv).list_slice m (n - m), ?_⟩
  rw [listSlice_selfObservation elems hmn hn, selfObservation_list]
  exact MathMeaning.list_of_each (he.toMath)

/-- `projectField_meaning_ctx` の、文脈の型の核で読む形。 -/
theorem projectField_meaning_ctx_core {ι P η} {as : List Ty} {vs : List Val} (h : ValueMeaningsWith ι P η as vs)
    {j : Nat} {a : Ty} {d : DataName} {ts : List Ty} {c : ConName} {tys : List Ty} {args : List Val}
    (ha : as[j]? = some a) (hca : a.core = .data d ts) (hv : vs[j]? = some (.con c tys args)) {r : FieldRef}
    {cd : ConDecl} {f : Ty} (hc : c = r.constructor) (hcd : P.cons c = some cd)
    (hf : cd.args[r.position]? = some f) (hs : (f.subst (Ty.normTys ts) []).sort? = some r.result) :
    ∃ o, selfObservation (.con c tys args) = some o ∧
      MathMeaning P.cons ι η (f.subst (Ty.normTys ts) []) (some (o.projectField r)) := by
  refine ⟨_, selfObservation_con c tys args, ?_⟩
  have hm := (h.get? ha hv).toMath
  rw [selfObservation_con] at hm
  cases hm with
  | mk hshape _ =>
    rw [Ty.core_norm, hca] at hshape
    simp only [Ty.norm] at hshape
    exact MathShape.projectField_meaning hshape hcd hc hf hs

/-! ## 項の層の値の意味の葉 -/

/-- 文脈の変数の値がリストの値の観測なら、範囲の中の位置の要素の項の値（要素の型の sort へそろえる）は、要素の型の意味を
持つ。型の核で読むので、文脈の型の最上位の篩を問わない。 -/
theorem listAtTerm_meaning_ctx {ι P η} {as : List Ty} {vs : List Val} (h : ValueMeaningsWith ι P η as vs)
    (hw : Val.TargetsWFList vs) {j : Nat} {a e : Ty} {elems : List Val} (ha : as[j]? = some a)
    (hc : a.core = .list e) (hv : vs[j]? = some (.list elems)) {s : «Sort»} (hse : e.sort? = some s)
    {ι' : SymbolModel} {ηt : ObservationEnvModel} {l idx : Term} {rd : Option (DataName × ErasedTyList)}
    (hl : l.interpret ι' ηt = selfObservation (.list elems)) {i : Nat} (hi : idx.interpret ι' ηt = some (.integer i))
    (hlt : i < elems.length) :
    MathMeaning P.cons ι η e ((listAtTerm s l idx rd).interpret ι' ηt) := by
  have hm := listAt_meaning_ctx_core h hw ha hc hv hlt
  rw [Term.interpret_listAtTerm, hl, hi, selfObservation_list, Observation.alignTo_some_list,
    Observation.alignTo_some_integer, ← selfObservation_list,
    evalListAt_selfObservation (hw.getElem hv).list_elems hlt, ← hse, hm.alignTo_sort]
  exact hm

/-- 文脈の変数の値がリストの値の観測なら、リストのパターンの残りの項の値は、リストの型（核の要素の型）の意味を持つ。 -/
theorem listSliceTerm_meaning_ctx {ι P η} {as : List Ty} {vs : List Val} (h : ValueMeaningsWith ι P η as vs)
    (hw : Val.TargetsWFList vs) {j : Nat} {a e : Ty} {elems : List Val} (ha : as[j]? = some a)
    (hc : a.core = .list e) (hv : vs[j]? = some (.list elems)) {ι' : SymbolModel} {ηt : ObservationEnvModel}
    {s : Term} (hs : s.interpret ι' ηt = selfObservation (.list elems)) {n m : Nat} (hle : n + m ≤ elems.length) :
    MathMeaning P.cons ι η (.list e)
      ((listSliceTerm s (.integer n) (.add (.measure .listLength s) (.integer (-(m : Int))))).interpret ι' ηt) := by
  have hs' : s.interpret ι' ηt = some (.listValue (elems.map selfObservation)) := by rw [hs, selfObservation_list]
  obtain ⟨_, _, _, hm⟩ := listSlice_meaning_ctx_core h hw ha hc hv (m := n) (n := elems.length - m) (by omega) (by omega)
  have hlen : ((elems.map selfObservation).length : Int) + -(m : Int) = ((elems.length - m : Nat) : Int) := by
    simp only [List.length_map]; omega
  rw [Term.interpret_listSliceTerm, hs', Term.interpret_patternLength hs', hlen, Term.interpret_integer,
    Observation.alignTo_some_list,
    Observation.alignTo_some_integer, Observation.alignTo_some_integer, ← selfObservation_list]
  have hsl := listSlice_selfObservation elems (m := n) (n := elems.length - m) (by omega) (by omega)
  rw [hsl, selfObservation_list, Observation.alignTo_some_list, ← selfObservation_list, ← hsl]
  exact hm

/-! ## 例 -/

namespace TermLeafExample

/-- `[..rest]` の残り `listSlice(s, 0, List.length(s) - 0)` は元のリストと同じ値で、大きさは減らない（葉の条件
`1 ≤ n + m` が要る）。 -/
example (ι : SymbolModel) :
    (listSliceTerm (.var 0) (.integer (0 : Nat)) (.add (.measure .listLength (.var 0)) (.integer (-((0 : Nat) : Int))))).interpret
      ι (fun _ => some (.listValue [some (.integer 5)])) = some (.listValue [some (.integer 5)]) := by
  rw [Term.interpret_listSliceTerm, Term.interpret_patternLength (xs := [some (.integer 5)]) rfl]
  simp [Term.interpret, LogicBuiltin.eval, Observation.alignTo, Observation.sort]

/-- 多分木 `Node(value: Integer, children: List[Tree])` の値 `Node(1, [Node(2, [])])`（`RoseSizeExample.root`）。 -/
def treeEnv : ObservationEnvModel := ObservationEnvModel.ofArgs [some RoseSizeExample.root]
/-- `[Node(1, [Node(2, [])])]` を引数に持つ環境。 -/
def forestEnv : ObservationEnvModel := ObservationEnvModel.ofArgs [some (.listValue [some RoseSizeExample.root])]

/-- 欄 `children` の参照。 -/
def childrenRef : FieldRef := ⟨"Tree", "Node", 1, .list⟩

/-- 相互再帰の `size(t)`・`sizeAll(ts)`（measure はどちらも `dataSize 0`）の三つの呼出しの義務。`size → sizeAll(cs)`
（`cs` は `t` の欄 `children`、前提は `constructorIs(t, Node)`）、`sizeAll → size(first)`（`first` は `listAt(ts, 0)`、
前提は `1 ≤ List.length(ts)`）、`sizeAll → sizeAll(rest)`（`rest` は `listSlice(ts, 1, List.length(ts) - 0)`）。 -/
example {dsize dall : LogicDef} (hs : dsize.measure = .dataSize 0) (ha : dall.measure = .dataSize 0)
    (ι : SymbolModel) :
    dsize.MeasureDecreasesAt dall ι [some RoseSizeExample.root]
        [(Term.field childrenRef (.var 0)).interpret ι treeEnv] ∧
      dall.MeasureDecreasesAt dsize ι [some (.listValue [some RoseSizeExample.root])]
        [(listAtTerm .data (.var 0) (.integer 0)).interpret ι forestEnv] ∧
      dall.MeasureDecreasesAt dall ι [some (.listValue [some RoseSizeExample.root])]
        [(listSliceTerm (.var 0) (.integer (1 : Nat))
          (.add (.measure .listLength (.var 0)) (.integer (-((0 : Nat) : Int))))).interpret ι forestEnv] := by
  refine ⟨?_, ?_, ?_⟩
  · exact measureDecreasesAt_field hs ha ι ι (t := .var 0) (by intro _ _ h; cases h) (by intro _ _ h; cases h)
      (by rfl) (c := "Node") (by first | rfl | simp [Pred.interpret, Pred.atomValue, observeAs, Term.interpret, treeEnv,
        ObservationEnvModel.ofArgs, RoseSizeExample.root, Observation.sort]) (by decide) (by simp [childrenRef]) rfl
  · exact measureDecreasesAt_listAt ha hs ι ι (η := forestEnv) (xs := [some RoseSizeExample.root]) (l := .var 0)
      (idx := .integer 0) (k := 0) (rd := none)
      (os := [some (.listValue [some RoseSizeExample.root])])
      (os' := [(listAtTerm .data (.var 0) (.integer 0)).interpret ι forestEnv]) rfl (Or.inl rfl) rfl rfl rfl
      (by decide) (by decide)
  · exact measureDecreasesAt_listSlicePattern ha ha ι ι (η := forestEnv) (xs := [some RoseSizeExample.root])
      (s := .var 0) (os := [some (.listValue [some RoseSizeExample.root])]) rfl rfl rfl (by decide) (by decide)

end TermLeafExample

end Benitoite.Release.Refinement
