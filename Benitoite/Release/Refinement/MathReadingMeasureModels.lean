import Benitoite.Release.Refinement.MathReadingTermLeaves

/-!
# 停止の義務の二つのモデルと、入れ子の構成子のパターンの欄

`LogicDef.MeasureDecreasesAt` は呼ぶ側と呼ばれる側の measure を一つの記号の意味で読む。呼出しの範囲 `ScopeHoldsAt` の
`recursion` の欄は、呼ばれる側の measure を呼ばれる側の具体化の割当（`ι.withTypeArgs (Ty.typeArgSorts ts)`）で読み、
呼ぶ側の measure の項を呼ぶ側の記号の意味 `ι` で読む。`.metric e` の measure の `e` が多相の呼出しを持つと、二つの読みは
違う値になる（下の例）。そこで二つの記号の意味を別に取る形 `LogicDef.MeasureDecreasesBetween` を置き、呼ぶ側の measure
を呼ぶ側の記号の意味で読む `ScopeHoldsAt.nested_rec_of_decreasesBetween` を示す。`dataSize`・`listLength` の measure は
記号の意味を読まないので、一つの記号の意味の形から二つの記号の意味の形へ移る。

入れ子の構成子のパターン（`case Node(Node(_, cs), _) -> f(cs)`）の欄の項は、射影の鎖 `.field r₂ (.field r₁ t)` である。
受け手の鎖の根が射影でも構成子の値の項でもないとき、射影の鎖の解釈は根の解釈を順に射影した値である
（`Term.interpretPath_chain`）。各段の `constructorIs` の下で大きさが減るので、二段の入れ子の欄は根の値より小さい。

呼ぶ側の measure の項の値が呼ぶ側の行の measure の値であること（`hmn`）は、`.metric e` の行では項 `e` の解釈から、
`listLength` の行では長さの項の解釈から出る（`LogicDef.measureAt_metric_of_interpret`・`measureAt_listLength_term`）。
`dataSize` の行では、論理の組込み `LogicBuiltin.dataSize` の適用の項の解釈から出る（`LogicDef.measureAt_dataSize_term`。
位置の引数が data の値なら引数が data の署名、リストの値ならリストの署名を使う）。
-/
namespace Benitoite.Release.Refinement

/-! ## 二つの記号の意味で読む停止の義務 -/

/-- 停止の義務の一つの呼出しの意味（二つの記号の意味）: 呼ばれる側の行 `dg` の measure を呼ばれる側の記号の意味 `ιg` で、
呼ぶ側の行 `df` の measure を呼ぶ側の記号の意味 `ιf` で読み、前者が 0 以上で後者より小さい。 -/
def LogicDef.MeasureDecreasesBetween (df dg : LogicDef) (ιf ιg : SymbolModel) (os os' : List (Option Observation)) :
    Prop :=
  ∃ k n, dg.measureAt ιg os' = some k ∧ df.measureAt ιf os = some n ∧ 0 ≤ k ∧ k < n

/-- 一つの記号の意味の形は、二つの記号の意味が同じ場合である。 -/
theorem LogicDef.measureDecreasesAt_iff_between {df dg : LogicDef} {ι : SymbolModel}
    {os os' : List (Option Observation)} :
    df.MeasureDecreasesAt dg ι os os' ↔ df.MeasureDecreasesBetween dg ι ι os os' := Iff.rfl

/-- 行の measure の値が記号の意味に依らない。 -/
def LogicDef.MeasureModelFree (d : LogicDef) : Prop :=
  ∀ (ι ι' : SymbolModel) (os : List (Option Observation)), d.measureAt ι os = d.measureAt ι' os

theorem LogicDef.measureModelFree_dataSize {d : LogicDef} {i : Nat} (hm : d.measure = .dataSize i) :
    d.MeasureModelFree := by
  intro ι ι' os
  unfold LogicDef.measureAt
  rw [hm]

theorem LogicDef.measureModelFree_listLength {d : LogicDef} {i : Nat} (hm : d.measure = .listLength i) :
    d.MeasureModelFree := by
  intro ι ι' os
  unfold LogicDef.measureAt
  rw [hm]

/-- 記号の意味に依らない measure の行どうしでは、一つの記号の意味の形から、どの二つの記号の意味の形へも移る。 -/
theorem LogicDef.MeasureDecreasesAt.between {df dg : LogicDef} {ι : SymbolModel} {os os' : List (Option Observation)}
    (h : df.MeasureDecreasesAt dg ι os os') (hf : df.MeasureModelFree) (hg : dg.MeasureModelFree)
    (ιf ιg : SymbolModel) : df.MeasureDecreasesBetween dg ιf ιg os os' := by
  obtain ⟨k, n, hk, hn, h0, hlt⟩ := h
  exact ⟨k, n, by rw [hg ιg ι]; exact hk, by rw [hf ιf ι]; exact hn, h0, hlt⟩

/-- 停止の義務の一つの呼出しの意味（二つの記号の意味）は、`ScopeHoldsAt` の `recursion` の欄の前提を与える。呼ぶ側の
measure は呼ぶ側の記号の意味 `ι` で読み（`hmn`）、呼ばれる側の measure は呼ばれる側の具体化の割当で読む。 -/
theorem ScopeHoldsAt.nested_rec_of_decreasesBetween {cons L ι η A fs m g} {df d : LogicDef} {ts os os' n}
    (hA : ScopeHoldsAt cons L ι η A) (hr : A.recursion = some (fs, m)) (hg : g ∈ fs) (hd : L.lookup g = some d)
    (hdec : df.MeasureDecreasesBetween d ι (ι.withTypeArgs (Ty.typeArgSorts ts)) os os')
    (hn : m.interpret ι η = some (.integer n)) (hmn : df.measureAt ι os = some n)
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

/-! ## 呼ぶ側の measure の項と行の measure の値（`hmn`） -/

/-- `.metric e` の行では、呼ぶ側の引数の環境で読む項 `e` の値が、行の measure の値である。 -/
theorem LogicDef.measureAt_metric_of_interpret {d : LogicDef} {e : Term} (hm : d.measure = .metric e)
    {ι : SymbolModel} {os : List (Option Observation)} {n : Int}
    (he : e.interpret ι (ObservationEnvModel.ofArgs os) = some (.integer n)) : d.measureAt ι os = some n := by
  unfold LogicDef.measureAt
  rw [hm]
  dsimp only
  rw [he]

/-- `listLength` の行では、位置の引数がリストの値なら、その長さの項の値と行の measure の値が同じである。 -/
theorem LogicDef.measureAt_listLength_term {d : LogicDef} {i : Nat} (hm : d.measure = .listLength i)
    {ι : SymbolModel} {os : List (Option Observation)} {xs : List (Option Observation)}
    (ho : (os[i]?).join = some (.listValue xs)) {t : Term} (ht : t.interpret ι (ObservationEnvModel.ofArgs os) = (os[i]?).join) :
    (Term.measure .listLength t).interpret ι (ObservationEnvModel.ofArgs os) = some (.integer xs.length) ∧
      d.measureAt ι os = some xs.length := by
  refine ⟨?_, ?_⟩
  · simp [Term.interpret, ht, ho, Observation.measure]
  · unfold LogicDef.measureAt
    rw [hm]
    dsimp only
    simp only [ho]
    rfl

/-- 値の大きさの記号の適用の項（引数の sort の署名 `dataSizeSig o.sort`）は、引数の項の値が data かリストの値 `o` なら、
どの記号の意味と環境でも `o` の大きさを値に持つ。 -/
theorem Term.interpret_dataSizeApp {ι : SymbolModel} {η : ObservationEnvModel} {t : Term} {o : Observation}
    (ht : t.interpret ι η = some o) (hs : o.sort = .data ∨ o.sort = .list) :
    (Term.app (.builtin .dataSize) (dataSizeSig o.sort) [some t]).interpret ι η = some (.integer (o.dataSize : Int)) := by
  cases o with
  | dataValue c xs =>
    simp [Term.interpret, symArgs, dataSizeSig, SortSlot.viewSort, SortSlot.resolve, SymbolModel.applyRef,
      LogicBuiltin.evalDataSize, Observation.alignTo, Observation.sort, ht]
  | listValue xs =>
    simp [Term.interpret, symArgs, dataSizeSig, SortSlot.viewSort, SortSlot.resolve, SymbolModel.applyRef,
      LogicBuiltin.evalDataSize, Observation.alignTo, Observation.sort, ht]
  | _ => simp [Observation.sort] at hs

/-- `dataSize` の行では、位置の引数が data かリストの値なら、その値の大きさの記号の適用の項（引数の sort の署名
`dataSizeSig o.sort`）の値と行の measure の値が同じである。 -/
theorem LogicDef.measureAt_dataSize_term {d : LogicDef} {i : Nat} (hm : d.measure = .dataSize i)
    {ι : SymbolModel} {os : List (Option Observation)} {o : Observation}
    (ho : (os[i]?).join = some o) (hs : o.sort = .data ∨ o.sort = .list)
    {t : Term} (ht : t.interpret ι (ObservationEnvModel.ofArgs os) = (os[i]?).join) :
    (Term.app (.builtin .dataSize) (dataSizeSig o.sort) [some t]).interpret ι (ObservationEnvModel.ofArgs os) =
        some (.integer (o.dataSize : Int)) ∧
      d.measureAt ι os = some (o.dataSize : Int) := by
  rw [ho] at ht
  exact ⟨Term.interpret_dataSizeApp ht hs, LogicDef.measureAt_dataSize_of_sort hm ι ho hs⟩

/-- `dataSize` の行で、呼ぶ側の範囲の measure の項が位置の引数の値の大きさの記号の適用であり、その引数の項を呼ぶ側の
引数の環境で読んだ値が位置の引数の値なら、`ScopeHoldsAt.nested_rec_of_decreasesBetween` の `hmn` が成り立つ
（`.metric`・`listLength` の行と同じ形）。 -/
theorem LogicDef.measureAt_dataSize_of_interpret {d : LogicDef} {i : Nat} (hm : d.measure = .dataSize i)
    {ι : SymbolModel} {os : List (Option Observation)} {o : Observation}
    (ho : (os[i]?).join = some o) (hs : o.sort = .data ∨ o.sort = .list)
    {t : Term} (ht : t.interpret ι (ObservationEnvModel.ofArgs os) = (os[i]?).join) {n : Int}
    (hn : (Term.app (.builtin .dataSize) (dataSizeSig o.sort) [some t]).interpret ι (ObservationEnvModel.ofArgs os) =
      some (.integer n)) :
    d.measureAt ι os = some n := by
  obtain ⟨h1, h2⟩ := LogicDef.measureAt_dataSize_term hm ho hs ht
  rw [h1] at hn
  simp only [Option.some.injEq, Observation.integer.injEq] at hn
  rw [h2, hn]

/-- 値の大きさの記号の二つの署名は、署名の検査に通る。 -/
theorem dataSizeSig_sigOk : LogicBuiltin.dataSize.sigOk (dataSizeSig .data) = true ∧
    LogicBuiltin.dataSize.sigOk (dataSizeSig .list) = true := by decide

/-! ## `listLength` の measure の葉（リストのパターンの残り） -/

/-- `listLength` の行の measure の値は、位置の引数のリストの値の長さである。 -/
theorem LogicDef.measureAt_listLength_of {d : LogicDef} {i : Nat} (hm : d.measure = .listLength i) (ι : SymbolModel)
    {os : List (Option Observation)} {xs : List (Option Observation)} (ho : (os[i]?).join = some (.listValue xs)) :
    d.measureAt ι os = some xs.length := by
  unfold LogicDef.measureAt
  rw [hm]
  dsimp only
  simp only [ho]
  rfl

/-- リストのパターンの残り（`1 ≤ n + m`）の値は、元のリストより短い。 -/
theorem Observation.length_listSlice_pattern_lt {xs : List (Option Observation)} {n m : Nat}
    (hnm : 1 ≤ n + m) (hle : n + m ≤ xs.length) :
    ∃ ys, LogicBuiltin.eval .listSlice
        [some (.listValue xs), some (.integer n), some (.integer ((xs.length : Int) - m))] =
      some (.listValue ys) ∧ ys.length < xs.length := by
  have ha : (0 : Int) ≤ (n : Int) := by omega
  have hab : (n : Int) ≤ (xs.length : Int) - m := by omega
  have hb : (xs.length : Int) - m ≤ (xs.length : Int) := by omega
  refine ⟨(xs.drop (n : Int).toNat).take ((xs.length : Int) - m - n).toNat, ?_, ?_⟩
  · simp only [LogicBuiltin.eval, ha, hab, hb, and_self, ↓reduceIte]
  · have hl := List.length_take_le ((xs.length : Int) - m - n).toNat (xs.drop (n : Int).toNat)
    omega

/-- 項の層: リストのパターンの残り `listSlice(s, n, List.length(s) - m)` の項の値は、`1 ≤ n + m` なら `s` の値より短い。 -/
theorem listSliceTerm_pattern_length_lt {ι : SymbolModel} {η : ObservationEnvModel} {s : Term}
    {xs : List (Option Observation)} {n m : Nat} (hs : s.interpret ι η = some (.listValue xs))
    (hnm : 1 ≤ n + m) (hle : n + m ≤ xs.length) :
    ∃ ys, (listSliceTerm s (.integer n) (.add (.measure .listLength s) (.integer (-(m : Int))))).interpret ι η =
        some (.listValue ys) ∧ ys.length < xs.length := by
  obtain ⟨ys, he, hlt⟩ := Observation.length_listSlice_pattern_lt (xs := xs) hnm hle
  refine ⟨ys, ?_, hlt⟩
  rw [Term.interpret_listSliceTerm, hs, Term.interpret_patternLength hs, Term.interpret_integer,
    Observation.alignTo_some_list, Observation.alignTo_some_integer, Observation.alignTo_some_integer,
    ← Int.sub_eq_add_neg, he,
    Observation.alignTo_some_list]

/-- 葉の義務（measure はどちらも `listLength`）: リストのパターンの残り（`1 ≤ n + m`）を渡す呼出し。 -/
theorem measureDecreasesAt_listSlicePattern_length {df dg : LogicDef} {i j : Nat} (hf : df.measure = .listLength i)
    (hg : dg.measure = .listLength j) (ι ι' : SymbolModel) {η : ObservationEnvModel} {os os' : List (Option Observation)}
    {xs : List (Option Observation)} (ho : (os[i]?).join = some (.listValue xs)) {s : Term} {n m : Nat}
    (ho' : os'[j]? = some ((listSliceTerm s (.integer n) (.add (.measure .listLength s) (.integer (-(m : Int))))).interpret ι' η))
    (hs : s.interpret ι' η = some (.listValue xs)) (hnm : 1 ≤ n + m) (hle : n + m ≤ xs.length) :
    df.MeasureDecreasesAt dg ι os os' := by
  obtain ⟨ys, he, hlt⟩ := listSliceTerm_pattern_length_lt hs hnm hle
  rw [he] at ho'
  exact ⟨ys.length, xs.length, LogicDef.measureAt_listLength_of hg ι (by simp [ho']),
    LogicDef.measureAt_listLength_of hf ι ho, by omega, by omega⟩

/-! ## 例: 二つの記号の意味が違う `.metric` の measure -/

namespace MeasureModelsExample

/-- 型引数を一つ取る記号 `h[T]()` の署名（結果は整数）。 -/
def hSig : SymbolSig := { arguments := [], result := .fixed .integer, resultData := none, typeArgs := [.tvar 0] }

/-- 呼ぶ側の measure `decreases h[T]()`（呼ぶ側の型変数 `T` を型引数に渡す）。 -/
def mTerm : Term := .app (.defined "h") hSig []

/-- 呼ぶ側の行 `f[T]()`（measure は `mTerm`）。 -/
def fRow : LogicDef :=
  { sig := { arguments := [], result := .fixed .integer, resultData := none, typeArgs := [.tvar 0] }, tparams := 1,
    params := [], ret := .base .integer, argumentRefinements := [], evalGuard := .truth,
    resultRefinement := .truth, clauses := [], component := 0, measure := .metric mTerm, obligations := [] }

/-- 型引数の sort が整数なら 1、ほかなら 5 を返す記号の意味（呼ぶ側の型変数 `T` は整数）。 -/
def model : SymbolModel :=
  ⟨fun _ τs _ => if τs = [some .integer] then some (.integer 1) else some (.integer 5), fun _ => some .integer⟩

/-- 呼ぶ側の記号の意味で読む measure の値は 1、呼ばれる側の具体化（型引数 `String`）の割当で読む値は 5 である。 -/
theorem measure_two_models :
    fRow.measureAt model [] = some 1 ∧
      fRow.measureAt (model.withTypeArgs (Ty.typeArgSorts [.base .string])) [] = some 5 := by
  refine ⟨rfl, rfl⟩

/-- 二つの読みは違う。`ScopeHoldsAt.nested_rec_of_decreases` の `hmn`（呼ばれる側の割当で呼ぶ側の measure を読む）は、
呼ぶ側の measure の項の値 `hn`（呼ぶ側の記号の意味で 1）と同じ `n` では成り立たない。 -/
theorem measure_models_differ :
    fRow.measureAt model [] ≠ fRow.measureAt (model.withTypeArgs (Ty.typeArgSorts [.base .string])) [] := by
  rw [measure_two_models.1, measure_two_models.2]
  decide

theorem mTerm_interpret (η : ObservationEnvModel) : mTerm.interpret model η = some (.integer 1) := rfl

/-- 新しい形の `hmn` は、呼ぶ側の measure の項の値 `hn` と同じ `n = 1` で成り立つ。 -/
theorem hmn_caller : fRow.measureAt model [] = some 1 :=
  LogicDef.measureAt_metric_of_interpret rfl (mTerm_interpret _)

end MeasureModelsExample

/-! ## 入れ子の構成子のパターンの欄 -/

/-- 射影の鎖で、根が射影でも構成子の値の項でもない項。 -/
def Term.FieldChainBase : Term → Prop
  | .field _ t => t.FieldChainBase
  | .dataValue _ _ => False
  | _ => True

/-- 根が射影でも構成子の値の項でもない射影の鎖の射影の列の解釈は、鎖の解釈を順に射影した値である。 -/
theorem Term.interpretPath_chain {ι : SymbolModel} {η : ObservationEnvModel} :
    (t : Term) → t.FieldChainBase → ∀ rs, interpretPath ι η rs t = projectPath rs (t.interpret ι η)
  | .field r t, h, rs => by
    rw [interpretPath, Term.interpretPath_chain t h (r :: rs)]
    show projectPath (r :: rs) (t.interpret ι η) = projectPath rs (interpretPath ι η [r] t)
    rw [Term.interpretPath_chain t h [r]]
    rfl
  | .dataValue _ _, h, _ => h.elim
  | .var _, _, rs | .integer _, _, rs | .character _, _, rs | .float64 _, _, rs | .float32 _, _, rs
  | .decimal _ _, _, rs | .boolean _, _, rs | .unitValue, _, rs | .string _, _, rs | .listValue _, _, rs
  | .bytesValue _, _, rs | .mapValue _ _, _, rs | .setValue _, _, rs | .targetValue _ _, _, rs | .measure _ _, _, rs
  | .add _ _, _, rs | .neg _, _, rs | .scale _ _, _, rs | .app _ _ _, _, rs => by
    cases rs <;> rfl

/-- 根が射影でも構成子の値の項でもない射影の鎖の欄の射影は、鎖の解釈を射影した値である（`Term.interpret_field_base` の
一般の形）。 -/
theorem Term.interpret_field_chain {ι : SymbolModel} {η : ObservationEnvModel} {t : Term} (ht : t.FieldChainBase)
    (r : FieldRef) :
    (Term.field r t).interpret ι η =
      some (match t.interpret ι η with
        | some v => v.projectField r
        | none => Observation.default r.result) := by
  show interpretPath ι η [r] t = _
  rw [Term.interpretPath_chain t ht [r]]
  rfl

/-- 欄の射影の項の解釈は、受け手の項の解釈を射影した値である。受け手の形は限らない（構成子の値の項の欄を読む
`interpretPath` の値も、項の解釈を射影した値に等しい。`interpretPath_eq_projectPath`）。 -/
theorem Term.interpret_field {ι : SymbolModel} {η : ObservationEnvModel} (t : Term) (r : FieldRef) :
    (Term.field r t).interpret ι η =
      some (match t.interpret ι η with
        | some v => v.projectField r
        | none => Observation.default r.result) := by
  show interpretPath ι η [r] t = _
  rw [interpretPath_eq_projectPath [r] t]
  rfl

/-- 根が射影でも構成子の値の項でもない射影の鎖は、深い見方の構文の経路を持たない。 -/
theorem dataSeeView_chain {ι : SymbolModel} {η : ObservationEnvModel} :
    (t : Term) → t.FieldChainBase → ∀ rs, dataSeeView ι η rs t = none
  | .field r t, h, rs => by rw [dataSeeView]; exact dataSeeView_chain t h (r :: rs)
  | .dataValue _ _, h, _ => h.elim
  | .var _, _, rs | .integer _, _, rs | .character _, _, rs | .float64 _, _, rs | .float32 _, _, rs
  | .decimal _ _, _, rs | .boolean _, _, rs | .unitValue, _, rs | .string _, _, rs | .listValue _, _, rs
  | .bytesValue _, _, rs | .mapValue _ _, _, rs | .setValue _, _, rs | .targetValue _ _, _, rs | .measure _ _, _, rs
  | .add _ _, _, rs | .neg _, _, rs | .scale _ _, _, rs | .app _ _ _, _, rs => by
    cases rs <;> rfl

/-- 根が射影でも構成子の値の項でもない射影の鎖の data の深い見方は、data の見方（`observeAs`）である（`dataSeeG_base`
の一般の形）。射影の鎖の解釈（`Term.interpret_field_chain`）と深い見方をつなぐ。 -/
theorem dataSeeG_chain {ι : SymbolModel} {η : ObservationEnvModel} {t : Term} (ht : t.FieldChainBase) :
    dataSeeG ι η t = observeAs ι η .data t := by
  simp only [dataSeeG, dataViewG, dataSeeView_chain t ht []]
  exact normalizeData_interpret_data η t

/-- 射影の鎖の欄の葉: 構成子の名前が空でない `constructorIs(t, c)` が真なら、`t` の欄の射影の値は `t` の値より小さい。 -/
theorem field_dataSize_lt_of_constructorIs_chain {ι : SymbolModel} {η : ObservationEnvModel} {t : Term}
    (ht : t.FieldChainBase) {c : ConName} (h : (Pred.constructorIs t c).interpret ι η = true) (hc : c ≠ "")
    (r : FieldRef) :
    ∃ o xs, (Term.field r t).interpret ι η = some o ∧ t.interpret ι η = some (.dataValue c xs) ∧
      o.sort = r.result ∧ o.dataSize < (Observation.dataValue c xs).dataSize := by
  obtain ⟨xs, hx, _⟩ := Pred.constructorIs_observeAs h hc
  refine ⟨_, xs, by rw [Term.interpret_field_chain ht, hx], hx, Observation.projectField_sort _ r,
    Observation.dataSize_projectField_lt hc r⟩

/-- 二段の入れ子の欄: 根 `t` で `constructorIs(t, c₁)`、一段目の欄 `t.r₁` で `constructorIs(t.r₁, c₂)` が真（名前は空で
ない）なら、二段目の欄 `t.r₁.r₂` の値は `t` の値より小さい。 -/
theorem field2_dataSize_lt_of_constructorIs {ι : SymbolModel} {η : ObservationEnvModel} {t : Term}
    (ht : t.FieldChainBase) {c₁ c₂ : ConName} (h₁ : (Pred.constructorIs t c₁).interpret ι η = true) (hc₁ : c₁ ≠ "")
    {r₁ : FieldRef} (h₂ : (Pred.constructorIs (.field r₁ t) c₂).interpret ι η = true) (hc₂ : c₂ ≠ "")
    (r₂ : FieldRef) :
    ∃ o xs, (Term.field r₂ (.field r₁ t)).interpret ι η = some o ∧ t.interpret ι η = some (.dataValue c₁ xs) ∧
      o.sort = r₂.result ∧ o.dataSize < (Observation.dataValue c₁ xs).dataSize := by
  obtain ⟨o₁, xs, he₁, hx, _, hlt₁⟩ := field_dataSize_lt_of_constructorIs_chain ht h₁ hc₁ r₁
  obtain ⟨o₂, ys, he₂, hy, hs₂, hlt₂⟩ :=
    field_dataSize_lt_of_constructorIs_chain (t := .field r₁ t) ht h₂ hc₂ r₂
  rw [he₁] at hy
  cases hy
  exact ⟨o₂, xs, he₂, hx, hs₂, Nat.lt_trans hlt₂ hlt₁⟩

/-- 葉 `dataSizeField` の二段の入れ子の義務: 根 `t` の値が呼ぶ側の位置の引数で、二段の `constructorIs` が真なら、結果が
data かリストの二段目の欄の射影を渡す呼出し。 -/
theorem measureDecreasesAt_field2 {df dg : LogicDef} {i j : Nat} (hf : df.measure = .dataSize i)
    (hg : dg.measure = .dataSize j) (ι ι' : SymbolModel) {η : ObservationEnvModel} {os os' : List (Option Observation)}
    {t : Term} (ht : t.FieldChainBase) (ho : (os[i]?).join = t.interpret ι' η) {c₁ c₂ : ConName}
    (h₁ : (Pred.constructorIs t c₁).interpret ι' η = true) (hc₁ : c₁ ≠ "") {r₁ : FieldRef}
    (h₂ : (Pred.constructorIs (.field r₁ t) c₂).interpret ι' η = true) (hc₂ : c₂ ≠ "") {r₂ : FieldRef}
    (hr : r₂.result = .data ∨ r₂.result = .list) (ho' : os'[j]? = some ((Term.field r₂ (.field r₁ t)).interpret ι' η)) :
    df.MeasureDecreasesAt dg ι os os' := by
  obtain ⟨o, xs, he, hx, hso, hlt⟩ := field2_dataSize_lt_of_constructorIs ht h₁ hc₁ h₂ hc₂ r₂
  rw [he] at ho'
  rw [hx] at ho
  exact LogicDef.measureDecreasesAt_dataSize hf hg ι ho (by simp [ho']) (by simp [Observation.sort])
    (by rw [hso]; exact hr) hlt

/-- 葉 `dataSizeField` の射影の鎖の義務（一段。根が変数でない射影の鎖でもよい）。 -/
theorem measureDecreasesAt_field_chain {df dg : LogicDef} {i j : Nat} (hf : df.measure = .dataSize i)
    (hg : dg.measure = .dataSize j) (ι ι' : SymbolModel) {η : ObservationEnvModel} {os os' : List (Option Observation)}
    {t : Term} (ht : t.FieldChainBase) (ho : (os[i]?).join = t.interpret ι' η) {c : ConName}
    (h : (Pred.constructorIs t c).interpret ι' η = true) (hc : c ≠ "") {r : FieldRef}
    (hr : r.result = .data ∨ r.result = .list) (ho' : os'[j]? = some ((Term.field r t).interpret ι' η)) :
    df.MeasureDecreasesAt dg ι os os' := by
  obtain ⟨o, xs, he, hx, hso, hlt⟩ := field_dataSize_lt_of_constructorIs_chain ht h hc r
  rw [he] at ho'
  rw [hx] at ho
  exact LogicDef.measureDecreasesAt_dataSize hf hg ι ho (by simp [ho']) (by simp [Observation.sort])
    (by rw [hso]; exact hr) hlt

/-! ## 例: 二段の入れ子の構成子のパターン

`data Tree = Node(left: Tree, kids: List[Tree]) | Leaf` の `case Node(Node(_, cs), _) -> f(cs)`。根は変数 0、一段目の
欄 `left`（位置 0、結果は data）、二段目の欄 `kids`（位置 1、結果はリスト）。 -/

namespace Field2Example

def leftRef : FieldRef := { owner := "Tree", constructor := "Node", position := 0, result := .data }
def kidsRef : FieldRef := { owner := "Tree", constructor := "Node", position := 1, result := .list }

def leaf : Observation := .dataValue "Leaf" []
/-- `Node(Node(Leaf, [Leaf]), [])`。 -/
def inner : Observation := .dataValue "Node" [some leaf, some (.listValue [some leaf])]
def root : Observation := .dataValue "Node" [some inner, some (.listValue [])]

def env : ObservationEnvModel := ObservationEnvModel.ofArgs [some root]

def csTerm : Term := .field kidsRef (.field leftRef (.var 0))

/-- 二段目の欄の値は `[Leaf]` で、大きさは根より小さい（2 と 5）。 -/
theorem cs_value : csTerm.interpret SymbolModel.empty env = some (.listValue [some leaf]) := rfl

theorem cs_smaller : (Observation.listValue [some leaf]).dataSize < root.dataSize := by decide

/-- 二段の `constructorIs` の下の義務（measure はどちらも `dataSize`）。 -/
theorem obligation {df dg : LogicDef} (hf : df.measure = .dataSize 0) (hg : dg.measure = .dataSize 0) :
    df.MeasureDecreasesAt dg SymbolModel.empty [some root] [csTerm.interpret SymbolModel.empty env] :=
  measureDecreasesAt_field2 hf hg SymbolModel.empty SymbolModel.empty (t := .var 0) trivial rfl
    (c₁ := "Node") (c₂ := "Node") (by decide) (by decide) (r₁ := leftRef) (by decide) (by decide)
    (r₂ := kidsRef) (.inr rfl) rfl

/-- 二つの記号の意味の形へ移す（measure は記号の意味を読まない）。 -/
theorem obligation_between {df dg : LogicDef} (hf : df.measure = .dataSize 0) (hg : dg.measure = .dataSize 0)
    (ιf ιg : SymbolModel) :
    df.MeasureDecreasesBetween dg ιf ιg [some root] [csTerm.interpret SymbolModel.empty env] :=
  (obligation hf hg).between (LogicDef.measureModelFree_dataSize hf) (LogicDef.measureModelFree_dataSize hg) ιf ιg

end Field2Example

end Benitoite.Release.Refinement
