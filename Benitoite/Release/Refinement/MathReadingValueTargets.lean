import Benitoite.Release.Refinement.MathReadingValue
import Benitoite.Release.Refinement.MathReadingAgree
import Benitoite.Release.Refinement.InterpretSubstitution

/-!
# 部分値の範囲の対象の整形式

値が保持する範囲の対象の整形式（`Val.TargetsWF`）は、リストの部分列（`listSlice` の値）、リストの要素（`listAt` の
値）、構成子の欄（欄の射影の値）に受け継がれる。型付けから得る整形式（`HasTypeVQ.targets_wf`）を、部分値を読む葉の
健全性へ渡すときに使う。

部分値を読む葉の健全性は、文脈の値の列（値の意味 `ValueMeaningsWith` と範囲の対象の整形式 `Val.TargetsWFList`）の
位置の値について示す。リストの要素（`listAt_meaning_ctx`。整形式は型付けからも得る `listAt_meaning_typed`）、リストの
部分列（`listSlice_meaning_ctx`。部分列の値は値の意味と整形式を受け継ぐ）、構成子の欄の射影（`projectField_meaning_ctx`。
欄の型の sort が欄の参照の結果の sort であることを求める）である。どれも観測の層の葉であり、項の層（`Term.interpret` の
組込みの適用と `.field`）にはつないでいない。置換の像を持つ読む変数の補題（`Pred.readVarsIn_of_sortPreserving`）も置く。
-/
namespace Benitoite.Release.Refinement

theorem Val.targetsWFList_iff : (vs : List Val) → (Val.TargetsWFList vs ↔ ∀ v ∈ vs, v.TargetsWF)
  | [] => by simp [Val.TargetsWFList]
  | v :: vs => by simp [Val.TargetsWFList, Val.targetsWFList_iff vs]

theorem Val.TargetsWFList.getElem {vs : List Val} {i : Nat} {v : Val} (h : Val.TargetsWFList vs)
    (hv : vs[i]? = some v) : v.TargetsWF :=
  (Val.targetsWFList_iff vs).1 h v (List.mem_of_getElem? hv)

theorem Val.TargetsWFList.sublist {vs ws : List Val} (h : Val.TargetsWFList vs) (hs : ws.Sublist vs) :
    Val.TargetsWFList ws :=
  (Val.targetsWFList_iff ws).2 fun v hv => (Val.targetsWFList_iff vs).1 h v (hs.subset hv)

/-- リストの部分列（`listSlice` の値の形 `(elems.drop a).take n`）は、元のリストの値の範囲の対象の整形式を受け継ぐ。 -/
theorem Val.TargetsWF.list_slice {elems : List Val} (h : (Val.list elems).TargetsWF) (a n : Nat) :
    (Val.list ((elems.drop a).take n)).TargetsWF := by
  simp only [Val.TargetsWF]
  exact h.list_elems.sublist ((List.take_sublist _ _).trans (List.drop_sublist _ _))

/-- リストの要素（`listAt` の値）は、元のリストの値の範囲の対象の整形式を受け継ぐ。 -/
theorem Val.TargetsWF.list_getElem {elems : List Val} {i : Nat} {v : Val} (h : (Val.list elems).TargetsWF)
    (hv : elems[i]? = some v) : v.TargetsWF :=
  h.list_elems.getElem hv

/-- 構成子の値の欄（欄の射影の値）は、元の値の範囲の対象の整形式を受け継ぐ。 -/
theorem Val.TargetsWF.con_getElem {c : ConName} {tys : List Ty} {args : List Val} {i : Nat} {v : Val}
    (h : (Val.con c tys args).TargetsWF) (hv : args[i]? = some v) : v.TargetsWF :=
  h.con_args.getElem hv


/-- 写像の鍵の値は、写像の値の範囲の対象の整形式を受け継ぐ。 -/
theorem Val.TargetsWF.map_key_getElem {ks vs : List Val} {i : Nat} {v : Val} (h : (Val.mapV ks vs).TargetsWF)
    (hv : ks[i]? = some v) : v.TargetsWF := by
  simp only [Val.TargetsWF] at h
  exact h.1.getElem hv

/-- 写像の値の要素は、写像の値の範囲の対象の整形式を受け継ぐ。 -/
theorem Val.TargetsWF.map_value_getElem {ks vs : List Val} {i : Nat} {v : Val} (h : (Val.mapV ks vs).TargetsWF)
    (hv : vs[i]? = some v) : v.TargetsWF := by
  simp only [Val.TargetsWF] at h
  exact h.2.getElem hv

/-- 集合の要素は、集合の値の範囲の対象の整形式を受け継ぐ。 -/
theorem Val.TargetsWF.set_getElem {xs : List Val} {i : Nat} {v : Val} (h : (Val.setV xs).TargetsWF)
    (hv : xs[i]? = some v) : v.TargetsWF := by
  simp only [Val.TargetsWF] at h
  exact h.getElem hv

/-! ## 部分値の観測

`listAt` の葉の観測の補題 `listAt_selfObservation` に当たる、部分列（`listSlice`）と構成子の欄の射影（`projectField`）の
補題。部分列は `filterTarget` を通さないので範囲の対象の整形式を求めない。欄の射影は、欄の観測の sort が欄の参照の
結果の sort と合わないと既定値に落ちるので、その一致を前提に置く。 -/

theorem selfObservation_list (elems : List Val) :
    selfObservation (.list elems) = some (.listValue (elems.map selfObservation)) := by
  rw [← observeSlots_toTermSlots]; simp [selfObservation, Val.toTerm?, Term.observe]

theorem selfObservation_con (c : ConName) (tys : List Ty) (args : List Val) :
    selfObservation (.con c tys args) = some (.dataValue c (args.map selfObservation)) := by
  rw [← observeSlots_toTermSlots]; simp [selfObservation, Val.toTerm?, Term.observe]

/-- リストの値の観測に `listSlice` を当てると、範囲 `[m, n)` が列の内なら、部分列の値の観測を返す。 -/
theorem listSlice_selfObservation (elems : List Val) {m n : Nat} (hmn : m ≤ n) (hn : n ≤ elems.length) :
    LogicBuiltin.eval .listSlice [selfObservation (.list elems), some (.integer m), some (.integer n)] =
      selfObservation (.list ((elems.drop m).take (n - m))) := by
  rw [selfObservation_list, selfObservation_list]
  have hc : (0 : Int) ≤ (m : Int) ∧ (m : Int) ≤ (n : Int) ∧ (n : Int) ≤ ((elems.map selfObservation).length : Int) := by
    simp only [List.length_map]; omega
  have h1 : ((n : Int) - (m : Int)).toNat = n - m := by omega
  simp only [LogicBuiltin.eval, ite_eq_left hc, Int.toNat_natCast, h1, List.map_take, List.map_drop]

/-- 構成子の値の観測の欄の射影は、構成子が合い、欄の値の観測の sort が欄の参照の結果の sort なら、欄の値の観測である。 -/
theorem projectField_selfObservation {c : ConName} {tys : List Ty} {args : List Val} {r : FieldRef} {w : Val}
    {ob : Observation} (hc : c = r.constructor) (hw : args[r.position]? = some w) (hob : selfObservation w = some ob)
    (hs : ob.sort = r.result) :
    ∃ o, selfObservation (.con c tys args) = some o ∧ o.projectField r = ob := by
  refine ⟨_, selfObservation_con c tys args, ?_⟩
  simp [Observation.projectField, hc, List.getElem?_map, hw, hob, hs]

/-! ## 部分値を読む葉の健全性（文脈の値の列） -/

theorem ValueMeaningsWith.get? {ι P η} :
    ∀ {as : List Ty} {vs : List Val}, ValueMeaningsWith ι P η as vs →
      ∀ {i : Nat} {a : Ty} {v : Val}, as[i]? = some a → vs[i]? = some v → ValueMeaningWith ι P η a v
  | [], _, _, _, _, _, ha, _ => by simp at ha
  | _ :: _, [], h, _, _, _, _, _ => by cases h
  | _ :: _, _ :: _, h, i, a, v, ha, hv => by
    cases h with
    | cons h hs =>
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at ha hv
        subst ha; subst hv; exact h
      | succ i => exact ValueMeaningsWith.get? hs (by simpa using ha) (by simpa using hv)

theorem ValueMeaningEachWith.mem {ι P η a} :
    ∀ {xs : List Val}, ValueMeaningEachWith ι P η a xs → ∀ x ∈ xs, ValueMeaningWith ι P η a x
  | [], _, x, hx => by simp at hx
  | _ :: _, h, x, hx => by
    cases h with
    | cons h hs =>
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h
      · exact ValueMeaningEachWith.mem hs x hx

theorem ValueMeaningEachWith.of_mem {ι P η a} :
    ∀ (xs : List Val), (∀ x ∈ xs, ValueMeaningWith ι P η a x) → ValueMeaningEachWith ι P η a xs
  | [], _ => .nil
  | x :: xs, h => .cons (h x List.mem_cons_self) (ValueMeaningEachWith.of_mem xs fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem ValueMeaningEachWith.sublist {ι P η a} {xs ys : List Val} (h : ValueMeaningEachWith ι P η a xs)
    (hs : ys.Sublist xs) : ValueMeaningEachWith ι P η a ys :=
  ValueMeaningEachWith.of_mem ys fun y hy => h.mem y (hs.subset hy)

/-- リストの型の値の意味は、要素の値の意味（要素の型の正規形）を与える。 -/
theorem ValueMeaningWith.list_elems {ι P η a elems} (h : ValueMeaningWith ι P η (.list a) (.list elems)) :
    ValueMeaningEachWith ι P η a.norm elems := by
  cases h with
  | mk hs _ _ =>
    simp only [Ty.norm, Ty.core] at hs
    generalize he : Ty.list a.norm = t at hs
    generalize hv : Val.list elems = w at hs
    cases hs with
    | list hx => cases he; cases hv; exact hx
    | const => cases hv
    | con => cases he
    | atError => simp [atErrorType] at he
    | _ => first | cases he | cases hv

/-- 要素ごとの意味を持つ観測の列のリストの観測は、リストの型の意味を持つ。 -/
theorem MathMeaning.list_of_each {cons ι η a xs} (h : MathMeaningEach cons ι η a.norm xs) :
    MathMeaning cons ι η (.list a) (some (.listValue xs)) :=
  .mk (by simp only [Ty.norm, Ty.core]; exact .list h) (by simp [Ty.norm, Ty.refinementPredicates])

/-- 文脈の値の列の位置 `j` の値（型 `List[a]`）の要素を `listAt` で読む葉の健全性。範囲の対象の整形式は文脈の値の列の
ものを受け継ぐ。 -/
theorem listAt_meaning_ctx {ι P η} {as : List Ty} {vs : List Val} (h : ValueMeaningsWith ι P η as vs)
    (hw : Val.TargetsWFList vs) {j : Nat} {a : Ty} {elems : List Val} (ha : as[j]? = some (.list a))
    (hv : vs[j]? = some (.list elems)) {i : Nat} (hi : i < elems.length) :
    MathMeaning P.cons ι η a (LogicBuiltin.eval .listAt [selfObservation (.list elems), some (.integer i)]) :=
  (MathMeaning.norm_iff a _).mp (listAt_elem_meaning (h.get? ha hv).list_elems (hw.getElem hv).list_elems hi)

/-- 型付けた文脈の値の列（`HasTypeVsQ`）では、範囲の対象の整形式を型付けから得る。 -/
theorem listAt_meaning_typed {ι P η} {as : List Ty} {vs : List Val} (h : ValueMeaningsWith ι P η as vs)
    {P' B Ψ Q C Γ Φ ts} (ht : HasTypeVsQ P' B Ψ Q C Γ Φ vs ts) {j : Nat} {a : Ty} {elems : List Val}
    (ha : as[j]? = some (.list a)) (hv : vs[j]? = some (.list elems)) {i : Nat} (hi : i < elems.length) :
    MathMeaning P.cons ι η a (LogicBuiltin.eval .listAt [selfObservation (.list elems), some (.integer i)]) :=
  listAt_meaning_ctx h ht.targets_wf ha hv hi

/-- 文脈の値の列の位置 `j` の値（型 `List[a]`）の部分列を `listSlice` で読む葉の健全性。部分列の値は、元の要素の型の
値の意味と範囲の対象の整形式を受け継ぐ（続けて `listAt` で読める）。 -/
theorem listSlice_meaning_ctx {ι P η} {as : List Ty} {vs : List Val} (h : ValueMeaningsWith ι P η as vs)
    (hw : Val.TargetsWFList vs) {j : Nat} {a : Ty} {elems : List Val} (ha : as[j]? = some (.list a))
    (hv : vs[j]? = some (.list elems)) {m n : Nat} (hmn : m ≤ n) (hn : n ≤ elems.length) :
    LogicBuiltin.eval .listSlice [selfObservation (.list elems), some (.integer m), some (.integer n)] =
        selfObservation (.list ((elems.drop m).take (n - m))) ∧
      ValueMeaningEachWith ι P η a.norm ((elems.drop m).take (n - m)) ∧
      (Val.list ((elems.drop m).take (n - m))).TargetsWF ∧
      MathMeaning P.cons ι η (.list a)
        (LogicBuiltin.eval .listSlice [selfObservation (.list elems), some (.integer m), some (.integer n)]) := by
  have hsub : ((elems.drop m).take (n - m)).Sublist elems := (List.take_sublist _ _).trans (List.drop_sublist _ _)
  have he := (h.get? ha hv).list_elems.sublist hsub
  refine ⟨listSlice_selfObservation elems hmn hn, he, (hw.getElem hv).list_slice m (n - m), ?_⟩
  rw [listSlice_selfObservation elems hmn hn, selfObservation_list]
  exact MathMeaning.list_of_each (he.toMath)

/-- 欄の射影の葉の健全性（観測の層）: data の型の核の形を持つ構成子の観測の欄の射影は、欄の型に型引数を代入した型の
sort が欄の参照の結果の sort なら、その型の意味を持つ（既定値に落ちない）。 -/
theorem MathShape.projectField_meaning {cons ι η d ts c fs cd f} {r : FieldRef}
    (h : MathShape cons ι η (.data d ts) (some (.dataValue c fs))) (hcd : cons c = some cd)
    (hc : c = r.constructor) (hf : cd.args[r.position]? = some f) (hs : (f.subst ts []).sort? = some r.result) :
    MathMeaning cons ι η (f.subst ts []) (some ((Observation.dataValue c fs).projectField r)) := by
  cases h with
  | unobserved hs0 => simp [Ty.sort?] at hs0
  | sorted hs0 hd _ _ => simp [Ty.sort?] at hs0; exact absurd hs0.symm hd
  | data hc' _ _ _ hfs =>
    rw [hcd] at hc'
    cases hc'
    obtain ⟨o, ho, hm⟩ := MathMeanings.get? hfs (by rw [List.getElem?_map, hf]; rfl)
    obtain ⟨x, rfl, hx⟩ := hm.observed hs
    have hp : (Observation.dataValue c fs).projectField r = x := by
      simp [Observation.projectField, ← hc, ho, hx]
    rw [hp]
    exact hm

/-- 文脈の値の列の位置 `j` の構成子の値（型 `d[ts]`）の欄を射影で読む葉の健全性。欄の型には、正規形の型引数
（`Ty.normTys ts`、data の型の値の意味が読む型引数）を代入する。 -/
theorem projectField_meaning_ctx {ι P η} {as : List Ty} {vs : List Val} (h : ValueMeaningsWith ι P η as vs)
    {j : Nat} {d : DataName} {ts : List Ty} {c : ConName} {tys : List Ty} {args : List Val}
    (ha : as[j]? = some (.data d ts)) (hv : vs[j]? = some (.con c tys args)) {r : FieldRef} {cd : ConDecl} {f : Ty}
    (hc : c = r.constructor) (hcd : P.cons c = some cd) (hf : cd.args[r.position]? = some f)
    (hs : (f.subst (Ty.normTys ts) []).sort? = some r.result) :
    ∃ o, selfObservation (.con c tys args) = some o ∧
      MathMeaning P.cons ι η (f.subst (Ty.normTys ts) []) (some (o.projectField r)) := by
  refine ⟨_, selfObservation_con c tys args, ?_⟩
  have hm := (h.get? ha hv).toMath
  rw [selfObservation_con] at hm
  cases hm with
  | mk hshape _ =>
    simp only [Ty.norm, Ty.core] at hshape
    exact MathShape.projectField_meaning hshape hcd hc hf hs


/-! ## 置換の像を持つ読む変数

置換の意味の補題 `Pred.interpret_bind` は、述語の読む変数（`Pred.ReadVarsIn`。欄のスロットの項そのものと、署名の位置が
`unobserved` の記号の引数のスロットの項そのものを除く変数の出現）が置換の像を持つことを求める。sort を保つ置換
（`ObservationEnv.SortPreserving ν S₀ S`）は、`S₀` の位置が `unobserved` でない変数に像を与えるので、読む変数がその
ような変数だけの述語では前提が成り立つ。 -/

mutual
  theorem Term.readVarsIn_mono {P Q : Nat → Prop} (hPQ : ∀ i, P i → Q i) : (t : Term) → t.ReadVarsIn P → t.ReadVarsIn Q
    | .var i, h => hPQ i h
    | .field _ a, h | .measure _ a, h | .neg a, h | .scale _ a, h => Term.readVarsIn_mono hPQ a h
    | .add a b, h => ⟨Term.readVarsIn_mono hPQ a h.1, Term.readVarsIn_mono hPQ b h.2⟩
    | .listValue xs, h | .setValue xs, h | .dataValue _ xs, h => readVarsInSlots_mono hPQ xs h
    | .mapValue ks vs, h => ⟨readVarsInSlots_mono hPQ ks h.1, readVarsInSlots_mono hPQ vs h.2⟩
    | .app _ sig xs, h => readVarsInArgs_mono hPQ sig.arguments xs h
    | .integer _, _ | .character _, _ | .float64 _, _ | .float32 _, _ | .decimal _ _, _ | .boolean _, _
    | .unitValue, _ | .string _, _ | .bytesValue _, _ | .targetValue _ _, _ => trivial
  theorem readVarsInSlot_mono {P Q : Nat → Prop} (hPQ : ∀ i, P i → Q i) :
      (x : Option Term) → readVarsInSlot P x → readVarsInSlot Q x
    | none, _ => trivial
    | some (.var _), _ => trivial
    | some (.field r a), h => Term.readVarsIn_mono hPQ (.field r a) h
    | some (.measure m a), h => Term.readVarsIn_mono hPQ (.measure m a) h
    | some (.neg a), h => Term.readVarsIn_mono hPQ (.neg a) h
    | some (.scale c a), h => Term.readVarsIn_mono hPQ (.scale c a) h
    | some (.add a b), h => Term.readVarsIn_mono hPQ (.add a b) h
    | some (.listValue xs), h => Term.readVarsIn_mono hPQ (.listValue xs) h
    | some (.setValue xs), h => Term.readVarsIn_mono hPQ (.setValue xs) h
    | some (.dataValue c xs), h => Term.readVarsIn_mono hPQ (.dataValue c xs) h
    | some (.mapValue ks vs), h => Term.readVarsIn_mono hPQ (.mapValue ks vs) h
    | some (.app f sig xs), h => Term.readVarsIn_mono hPQ (.app f sig xs) h
    | some (.integer _), _ | some (.character _), _ | some (.float64 _), _ | some (.float32 _), _
    | some (.decimal _ _), _ | some (.boolean _), _ | some .unitValue, _ | some (.string _), _
    | some (.bytesValue _), _ | some (.targetValue _ _), _ => trivial
  theorem readVarsInArg_mono {P Q : Nat → Prop} (hPQ : ∀ i, P i → Q i) :
      (x : Option Term) → readVarsInArg P x → readVarsInArg Q x
    | none, _ => trivial
    | some t, h => Term.readVarsIn_mono hPQ t h
  theorem readVarsInSlots_mono {P Q : Nat → Prop} (hPQ : ∀ i, P i → Q i) :
      (xs : List (Option Term)) → readVarsInSlots P xs → readVarsInSlots Q xs
    | [], _ => trivial
    | x :: xs, h => ⟨readVarsInSlot_mono hPQ x h.1, readVarsInSlots_mono hPQ xs h.2⟩
  theorem readVarsInArgs_mono {P Q : Nat → Prop} (hPQ : ∀ i, P i → Q i) :
      (ss : List SortSlot) → (xs : List (Option Term)) → readVarsInArgs P ss xs → readVarsInArgs Q ss xs
    | _, [], _ => trivial
    | ss, x :: xs, h => by
      refine ⟨?_, readVarsInArgs_mono hPQ ss.tail xs h.2⟩
      have h1 := h.1
      split at h1
      · rw [ite_eq_left (by assumption)]; exact readVarsInSlot_mono hPQ x h1
      · rw [ite_eq_right (by assumption)]; exact readVarsInArg_mono hPQ x h1
end

theorem Pred.readVarsIn_mono {P Q : Nat → Prop} (hPQ : ∀ i, P i → Q i) : (p : Pred) → p.ReadVarsIn P → p.ReadVarsIn Q
  | .truth, _ | .falsity, _ => trivial
  | .eq a b, h | .le a b, h | .lt a b, h | .compare _ _ a b, h | .obsEq _ a b, h =>
      ⟨Term.readVarsIn_mono hPQ a h.1, Term.readVarsIn_mono hPQ b h.2⟩
  | .floatClass _ _ a, h | .decimalRepresented a, h | .charactersIn a _ _, h | .member _ a _, h
  | .constructorIs a _, h => Term.readVarsIn_mono hPQ a h
  | .and p q, h | .or p q, h => ⟨Pred.readVarsIn_mono hPQ p h.1, Pred.readVarsIn_mono hPQ q h.2⟩
  | .not p, h => Pred.readVarsIn_mono hPQ p h

/-- sort を保つ置換のもとで、読む変数が `S₀` の観測を持つ位置（`unobserved` でない位置）の変数だけの述語は、読む変数が
全て置換の像を持つ（`Pred.interpret_bind` の前提）。 -/
theorem Pred.readVarsIn_of_sortPreserving {ν : ObservationEnv} {S₀ S : List SortSlot} (hν : ν.SortPreserving S₀ S)
    {p : Pred} (h : p.ReadVarsIn (fun i => ∃ σ, S₀[i]? = some σ ∧ σ ≠ .unobserved)) :
    p.ReadVarsIn (fun i => (ν i).isSome = true) :=
  Pred.readVarsIn_mono (fun i ⟨σ, hσ, hne⟩ => by
    obtain ⟨u, hu, _⟩ := hν i σ hσ hne
    simp [hu]) p h


/-! ## 例 -/

namespace SubvalueLeafExample

/-- 二つの整形式のパスの対象のリスト。 -/
def two : List Val := [.checked (.path ["a"]), .checked (.path ["b"])]

/-- 部分列 `[1, 2)` の観測は、二つ目の要素だけのリストの観測。 -/
example : LogicBuiltin.eval .listSlice [selfObservation (.list two), some (.integer 1), some (.integer 2)] =
    selfObservation (.list [.checked (.path ["b"])]) :=
  listSlice_selfObservation two (by decide) (by decide)

/-- 部分列の値は範囲の対象の整形式を受け継ぎ、続けて `listAt` で要素の観測を読める。 -/
example : LogicBuiltin.eval .listAt [selfObservation (.list ((two.drop 1).take (2 - 1))), some (.integer 0)] =
    some (.targetValue none (.path ["b"])) := by
  have hw : (Val.list two).TargetsWF := by
    simp only [two, Val.TargetsWF, Val.TargetsWFList]; exact ⟨by decide, by decide, trivial⟩
  have h := listAt_selfObservation (hw.list_slice 1 (2 - 1)) (i := 0) (by simp [two])
  simpa [two] using h

/-- 範囲が列の外（`[1, 3)`）なら、`listSlice` は値を持たない。 -/
example : LogicBuiltin.eval .listSlice [selfObservation (.list two), some (.integer 1), some (.integer 3)] = none := by
  rw [selfObservation_list]
  simp [LogicBuiltin.eval, two]

/-- 欄の射影: 欄の観測の sort が欄の参照の結果の sort と同じなら欄の観測、違えば既定値。 -/
example : (Observation.dataValue "C" [some (.integer 1)]).projectField ⟨"D", "C", 0, .integer⟩ = .integer 1 := by
  simp [Observation.projectField, Observation.sort]
example : (Observation.dataValue "C" [some (.integer 1)]).projectField ⟨"D", "C", 0, .boolean⟩ =
    Observation.default .boolean := by
  simp [Observation.projectField, Observation.sort]

end SubvalueLeafExample

end Benitoite.Release.Refinement
