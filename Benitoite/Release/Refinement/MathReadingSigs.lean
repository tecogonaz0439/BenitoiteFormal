import Benitoite.Release.Refinement.MathReadingAgree
import Benitoite.Release.Refinement.TermTypeSubstModel

/-!
# 篩の中の署名の型変数と、型変数の割当に依らない数学の意味

型の代入（`Ty.subst`）は、篩の述語の値の変数だけを置き換え（`Ty.rawBind` の `refined` の場合は `predBind`）、述語の中の
記号の適用の署名（`SymbolSig`）の型変数（`SortSlot.tvar`）を代入しない。そのため、多相の関数の結果の篩が別の多相の
関数の適用を持つと、閉じた型引数で代入した結果の型の篩にも型変数が残り、その読みは記号の意味の型変数の割当に依る
（`TVarExample`）。

ここでは次を置く。

- 型の中の全ての篩の述語を写す `Ty.mapPreds` と、述語の署名に型引数を当てる `Ty.substSigs`（`Pred.substTypeAt`）。
  型引数の sort の位置の見方を変えない代入なら、当てた述語を読むことは、元の述語を代入から作った割当で読むことと
  同じである（`Pred.interpret_substTypeAt_of`。割当の切替は `SortSlot.resolve_substTypeAt`）。見方を変える型引数
  （`Integer`・`String`・リスト・data）でも、型変数の位置の引数の値がその見方でそろっていれば同じである
  （`Ty.substSigs_refined_interpret_aligned`。位置の条件は型の意味から出る。`SlotAligned.of_mathMeaning`）。
- 署名の結果の位置と型引数の位置に型変数を持たない項と述語（`Term.AllSigs SymbolSig.NoTVar`）の解釈は、適用の関数が
  同じなら型変数の割当に依らない（`Term.interpret_tvarIrrel`・`Pred.interpret_tvarIrrel`）。割当で署名の型変数を閉じる
  写し（`SymbolSig.closeWith`）が `SigMapAgrees` を満たすことから、`Term.interpret_mapSigs` の相互の再帰を使って示す。
- 型の側は、篩の述語が型変数を持たない型の族（`SigsClosedFamily`。data の欄の型と要素の型で閉じる）について、
  数学の意味が割当に依らないことを、`MathMeaning` の相互の帰納法で示す（`MathMeaning.tvarIrrel`）。
- 入れ子の呼出しの結果を、内の割当（型引数の sort の列）から外の記号の意味の読みへ移す（`ScopeHoldsAt.nested_general`）。
  閉じた型引数で具体化してから読む形（多相の本体の照会を閉じた型引数で具体化した照会として読む）で使う。
- 署名に型引数を当ててから型を代入する形（`Ty.substWithSigs`）と、篩の述語が署名の型変数を持たない型の具体の族
  （`Ty.AllPredsNoTVar`。構成子の表の条件 `ConsFieldsNoTVar` のもとで `SigsClosedFamily` になる。
  `Ty.allPredsNoTVar_family`）。
- 入れ子の呼出しの結果を、署名に型引数を当てた結果の型の外の記号の意味へ移す（`ScopeHoldsAt.nested_substWithSigs`）。
  代入した結果の型が篩の型 `refined b q` に落ちる場合の形で、内の割当は割当を持たない記号の意味から型引数を当てて
  作る（`SymbolModel.withTypeArgs_nil_substTypeAt`）。

どれも型付けの規則・論理の導出・主な定理にはつないでいない。
-/
namespace Benitoite.Release.Refinement

/-! ## 型の代入が述語の署名の型変数を残すこと -/

namespace TVarExample

/-- 結果と型引数の位置が型変数 0 の署名（多相の関数 `g[T]() -> T` の適用）。 -/
def polySig : SymbolSig := { arguments := [], result := .tvar 0, resultData := none, typeArgs := [.tvar 0] }

/-- 結果の篩が多相の関数の適用を持つ型 `Integer{v | v = g[T]()}`。 -/
def retTy : Ty := .refined (.base .integer) (.eq (.var 0) (.app (.defined "g") polySig []))

/-- 閉じた型引数 `Integer` で代入しても型は変わらず、篩の署名に型変数 0 が残る。 -/
theorem retTy_subst : retTy.subst [.base .integer] [] = retTy := by
  simp [retTy, Ty.subst, Ty.substAt, substTypeAt, Ty.bind, Ty.rawBind, typeEnvAt, upValues_id, predBind_id,
    Ty.norm, Ty.refineNorm, Ty.packRefinements, Ty.refinementPredicates, Pred.conjuncts, Pred.ofConjuncts]

theorem retTy_subst_tvar : polySig.result = .tvar 0 := rfl

/-- 適用の値が 5 の記号の意味で、割当だけを替える。 -/
def model (s : «Sort») : SymbolModel := ⟨fun _ _ _ => some (.integer 5), fun _ => some s⟩

/-- 自己を 5 に置いた環境で、同じ述語の値が割当で変わる（整数の割当では真、真偽値の割当では偽）。 -/
theorem retTy_pred_depends :
    (Pred.eq (.var 0) (.app (.defined "g") polySig [])).interpret (model .integer)
        (ObservationEnvModel.withSelf (fun _ => none) (some (.integer 5))) = true ∧
      (Pred.eq (.var 0) (.app (.defined "g") polySig [])).interpret (model .boolean)
        (ObservationEnvModel.withSelf (fun _ => none) (some (.integer 5))) = false := by
  decide

end TVarExample

/-! ## 型の中の篩の述語の写し -/

mutual
  /-- 型の中の全ての篩の述語を `F` で写す（型の構造は変えない）。 -/
  def Ty.mapPreds (F : Pred → Pred) : Ty → Ty
    | .base b => .base b
    | .opaque o ix => .opaque o ix
    | .data d as => .data d (Ty.mapPredsTys F as)
    | .list a => .list (a.mapPreds F)
    | .fn ns ps r e => .fn ns (Ty.mapPredsTys F ps) (r.mapPreds F) (Eff.mapPreds F e)
    | .tvar i => .tvar i
    | .reference a => .reference (a.mapPreds F)
    | .lazy a => .lazy (a.mapPreds F)
    | .cont b t e => .cont (b.mapPreds F) (t.mapPreds F) (Eff.mapPreds F e)
    | .map a b => .map (a.mapPreds F) (b.mapPreds F)
    | .set a => .set (a.mapPreds F)
    | .bytes => .bytes
    | .dict cl a => .dict cl (a.mapPreds F)
    | .tapp i as => .tapp i (Ty.mapPredsTys F as)
    | .ctor φ => .ctor φ
    | .refined a p => .refined (a.mapPreds F) (F p)
    | .dependentFn t => .dependentFn (Tel.mapPreds F t)
    | .external id as => .external id (Ty.mapPredsTys F as)
    | .scoped o k ix => .scoped o k ix
    | .pathBases => .pathBases
    | .scopePattern k => .scopePattern k
  def Tel.mapPreds (F : Pred → Pred) : Tel → Tel
    | .done r e => .done (r.mapPreds F) (Eff.mapPreds F e)
    | .param n a t => .param n (a.mapPreds F) (Tel.mapPreds F t)
  def Ty.mapPredsTys (F : Pred → Pred) : List Ty → List Ty
    | [] => []
    | a :: as => a.mapPreds F :: Ty.mapPredsTys F as
  def Eff.mapPreds (F : Pred → Pred) : Eff → Eff
    | .mk a fs => .mk a (Ty.mapPredsTys F fs)
end

/-- 型の中の述語の署名に、番号 `c` から先の型引数 `ts`（消した型）を当てる。`Ty.subst` は述語の署名を代入しないので、
閉じた型引数で具体化した型を読むときは、この写しを合わせて当てる。 -/
def Ty.substSigs (c : Nat) (ts : List ErasedTy) : Ty → Ty := Ty.mapPreds (Pred.substTypeAt c ts)

@[simp] theorem Ty.substSigs_refined (c : Nat) (ts : List ErasedTy) (a : Ty) (p : Pred) :
    (Ty.refined a p).substSigs c ts = .refined (a.substSigs c ts) (p.substTypeAt c ts) := by
  simp only [Ty.substSigs, Ty.mapPreds]

/-- 見方を変えない型引数なら、当てた篩の述語を読むことは、元の述語を代入から作った割当で読むことと同じである。 -/
theorem Ty.substSigs_refined_interpret (ι : SymbolModel) (η : ObservationEnvModel) {c : Nat} {ts : List ErasedTy}
    (hts : ∀ e ∈ ts, e.reflectSlot.viewSort = none) (a : Ty) (p : Pred) :
    ((Ty.refined a p).substSigs c ts = .refined (a.substSigs c ts) (p.substTypeAt c ts)) ∧
      (p.substTypeAt c ts).interpret ι η = p.interpret (ι.substTypeAt c ts) η :=
  ⟨Ty.substSigs_refined c ts a p, Pred.interpret_substTypeAt_of ι η hts p⟩

/-- 見方を変える型引数でも、篩の述語の型変数の位置の引数が代入で入る型の見方でそろっていれば、当てた篩の述語を
読むことは、元の述語を代入から作った割当で読むことと同じである（`Ty.substSigs_refined_interpret` の前提
`viewSort = none` を外した版）。 -/
theorem Ty.substSigs_refined_interpret_aligned (ι : SymbolModel) (η : ObservationEnvModel) {c : Nat}
    {ts : List ErasedTy} (a : Ty) (p : Pred) (hp : p.TVarArgsAligned c ts (ι.substTypeAt c ts) η) :
    ((Ty.refined a p).substSigs c ts = .refined (a.substSigs c ts) (p.substTypeAt c ts)) ∧
      (p.substTypeAt c ts).interpret ι η = p.interpret (ι.substTypeAt c ts) η :=
  ⟨Ty.substSigs_refined c ts a p, Pred.interpret_substTypeAt_aligned ι η p hp⟩

/-- 篩を消した型の見方は、観測をそのまま渡す（`none`）か、型の sort である。 -/
theorem Ty.erase_viewSort (a : Ty) :
    (Ty.erase a).reflectSlot.viewSort = none ∨ (Ty.erase a).reflectSlot.viewSort = a.sort? := by
  match a with
  | .refined b _ =>
    rw [Ty.erase]
    simpa only [Ty.sort?] using Ty.erase_viewSort b
  | .base b => cases b <;> simp [Ty.erase, ErasedTy.reflectSlot, SortSlot.viewSort, Ty.sort?]
  | .data _ _ | .list _ | .map _ _ | .set _ | .tvar _ | .bytes | .scoped _ _ _ =>
    simp [Ty.erase, ErasedTy.reflectSlot, SortSlot.viewSort, Ty.sort?]
  | .opaque _ _ | .fn _ _ _ _ | .reference _ | .lazy _ | .cont _ _ _ | .dict _ _ | .tapp _ _ | .ctor _
  | .dependentFn _ | .external _ _ | .pathBases | .scopePattern _ =>
    left; simp [Ty.erase, ErasedTy.reflectSlot, SortSlot.viewSort]

/-- 型の意味を持つ値の項は、その型を消した型の見方でそろっている（`MathMeaning.alignTo_sort`）。 -/
theorem SlotAligned.of_mathMeaning {cons : ConName → Option ConDecl} {ι ι' : SymbolModel}
    {η η' : ObservationEnvModel} {a : Ty} {t : Term} (h : MathMeaning cons ι' η' a (t.interpret ι η)) :
    SlotAligned ι η (Ty.erase a).reflectSlot.viewSort (some t) := by
  rcases Ty.erase_viewSort a with hv | hv
  · rw [hv]; exact SlotAligned.of_none _
  · rw [hv]; exact h.alignTo_sort

/-- 型引数の列 `as` を番号 0 から消して当てるとき、型変数 `i` の位置の値の項が `i` 番目の型引数の意味を持てば、
その位置はそろっている。 -/
theorem SlotAligned.typeArg_of_mathMeaning {cons : ConName → Option ConDecl} {ι ι' : SymbolModel}
    {η η' : ObservationEnvModel} {as : List Ty} {i : Nat} {a : Ty} {t : Term} (hi : as[i]? = some a)
    (h : MathMeaning cons ι' η' a (t.interpret ι η)) :
    SlotAligned ι η (ErasedTy.typeEnvAt 0 (as.map Ty.erase) i).reflectSlot.viewSort (some t) := by
  rw [ErasedTy.typeEnvAt_zero_viewSort, List.getElem?_map, hi, Option.map_some, Option.bind_some]
  exact SlotAligned.of_mathMeaning h

namespace AlignedExample

/-- 引数と型引数の位置が型変数 0 で、結果が整数の署名（`g[T](x: T) -> Integer` の適用）。 -/
def argSig : SymbolSig :=
  { arguments := [.tvar 0], result := .fixed .integer, resultData := none, typeArgs := [.tvar 0] }

/-- 自己が適用 `g[T](x)` に等しい篩（`x` は番号 1 の値の変数）。 -/
def pred : Pred := .eq (.var 0) (.app (.defined "g") argSig [some (.var 1)])

/-- 自己が 1 で、番号 1 の変数が `o` の環境。 -/
def env (o : Observation) : ObservationEnvModel := fun i => if i = 0 then some (.integer 1) else if i = 1 then some o else none

/-- 型変数の位置の引数（番号 1 の変数の値 `o`）が型引数 `e` の見方でそろっていれば、代入した述語の読みは、元の述語を
代入から作った割当で読むことと同じである。 -/
theorem interpret_of_aligned (e : ErasedTy) (o : Observation)
    (h : Observation.alignTo e.reflectSlot.viewSort (some o) = some o) (ι : SymbolModel) :
    (pred.substTypeAt 0 [e]).interpret ι (env o) = pred.interpret (ι.substTypeAt 0 [e]) (env o) := by
  apply Pred.interpret_substTypeAt_aligned
  simp only [pred, Pred.TVarArgsAligned, Term.TVarArgsAligned, Term.TVarArgsAlignedSlots]
  refine ⟨trivial, fun k i x hk hx => ?_, trivial, trivial⟩
  cases k with
  | zero =>
    simp only [argSig, List.getElem?_cons_zero, Option.some.injEq, SortSlot.tvar.injEq] at hk
    subst hk
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
    subst hx
    rw [ErasedTy.typeEnvAt_zero_viewSort]
    simpa [SlotAligned, Term.interpret, env] using h
  | succ k => simp [argSig] at hk

/-- `Integer` での具体化（見方は整数）。 -/
theorem integer_inst (ι : SymbolModel) :
    (pred.substTypeAt 0 [.sort .integer]).interpret ι (env (.integer 3)) =
      pred.interpret (ι.substTypeAt 0 [.sort .integer]) (env (.integer 3)) :=
  interpret_of_aligned _ _ (by simp [Observation.alignTo, ErasedTy.reflectSlot, SortSlot.viewSort, Observation.sort]) ι

/-- `String` での具体化（見方は文字列）。 -/
theorem string_inst (ι : SymbolModel) :
    (pred.substTypeAt 0 [.sort .string]).interpret ι (env (.string "a")) =
      pred.interpret (ι.substTypeAt 0 [.sort .string]) (env (.string "a")) :=
  interpret_of_aligned _ _ (by simp [Observation.alignTo, ErasedTy.reflectSlot, SortSlot.viewSort, Observation.sort]) ι

/-- `List[Integer]` での具体化（見方はリスト）。 -/
theorem list_inst (ι : SymbolModel) :
    (pred.substTypeAt 0 [.list (.sort .integer)]).interpret ι (env (.listValue [some (.integer 2)])) =
      pred.interpret (ι.substTypeAt 0 [.list (.sort .integer)]) (env (.listValue [some (.integer 2)])) :=
  interpret_of_aligned _ _ (by simp [Observation.alignTo, ErasedTy.reflectSlot, SortSlot.viewSort, Observation.sort]) ι

/-- data `Box` での具体化（見方は data）。 -/
theorem data_inst (ι : SymbolModel) :
    (pred.substTypeAt 0 [.data "Box" .nil]).interpret ι (env (.dataValue "Box" [])) =
      pred.interpret (ι.substTypeAt 0 [.data "Box" .nil]) (env (.dataValue "Box" [])) :=
  interpret_of_aligned _ _ (by simp [Observation.alignTo, ErasedTy.reflectSlot, SortSlot.viewSort, Observation.sort]) ι

/-- 型の意味から位置の条件を得る形: 番号 1 の変数の値が型引数 `Integer` の数学の意味を持てばそろっている。 -/
theorem integer_inst_of_meaning {cons : ConName → Option ConDecl} (ι : SymbolModel) (o : Observation)
    (hm : MathMeaning cons ι (env o) (.base .integer) (some o)) :
    (pred.substTypeAt 0 [Ty.erase (.base .integer)]).interpret ι (env o) =
      pred.interpret (ι.substTypeAt 0 [Ty.erase (.base .integer)]) (env o) := by
  apply Pred.interpret_substTypeAt_aligned
  simp only [pred, Pred.TVarArgsAligned, Term.TVarArgsAligned, Term.TVarArgsAlignedSlots]
  refine ⟨trivial, fun k i x hk hx => ?_, trivial, trivial⟩
  cases k with
  | zero =>
    simp only [argSig, List.getElem?_cons_zero, Option.some.injEq, SortSlot.tvar.injEq] at hk
    subst hk
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
    subst hx
    have ht : (Term.var 1).interpret (ι.substTypeAt 0 [Ty.erase (.base .integer)]) (env o) = some o := by
      simp [Term.interpret, env]
    exact SlotAligned.typeArg_of_mathMeaning (as := [.base .integer]) rfl (ht ▸ hm)
  | succ k => simp [argSig] at hk

/-- 適用の値が整数の引数に 1 を足したもので、ほかの引数では 7 の記号の意味。 -/
def succModel : SymbolModel :=
  ⟨fun _ _ args => match args with
    | [some (.integer n)] => some (.integer (n + 1))
    | _ => some (.integer 7), fun _ => none⟩

/-- 位置がそろわないとき（型引数 `Integer` の位置に真偽値）、代入した述語の読みと、元の述語を代入から作った割当で
読むものは違う（代入した側は引数を整数の既定値 0 にそろえて 1 を得て、元の側は真偽値をそのまま渡して 7 を得る）。 -/
theorem misaligned_differs :
    (pred.substTypeAt 0 [.sort .integer]).interpret succModel (env (.boolean true)) = true ∧
      pred.interpret (succModel.substTypeAt 0 [.sort .integer]) (env (.boolean true)) = false := by
  decide

end AlignedExample

/-! ## 署名の型変数 -/

/-- 署名の結果の位置と型引数の位置に型変数が無い（解釈が割当を読む位置。引数の位置の型変数の見方は割当に依らない）。 -/
def SymbolSig.NoTVar (sig : SymbolSig) : Prop :=
  (∀ i, sig.result ≠ .tvar i) ∧ ∀ i, SortSlot.tvar i ∉ sig.typeArgs

mutual
  /-- 項の中の全ての記号の適用の署名が `P` を満たす。 -/
  def Term.AllSigs (P : SymbolSig → Prop) : Term → Prop
    | .listValue xs => Term.AllSigsSlots P xs
    | .mapValue ks vs => Term.AllSigsSlots P ks ∧ Term.AllSigsSlots P vs
    | .setValue xs => Term.AllSigsSlots P xs
    | .dataValue _ xs => Term.AllSigsSlots P xs
    | .field _ a => a.AllSigs P
    | .measure _ a => a.AllSigs P
    | .add a b => a.AllSigs P ∧ b.AllSigs P
    | .neg a => a.AllSigs P
    | .scale _ a => a.AllSigs P
    | .app _ sig xs => P sig ∧ Term.AllSigsSlots P xs
    | _ => True
  def Term.AllSigsSlots (P : SymbolSig → Prop) : List (Option Term) → Prop
    | [] => True
    | none :: xs => Term.AllSigsSlots P xs
    | some t :: xs => t.AllSigs P ∧ Term.AllSigsSlots P xs
end

/-- 述語の中の全ての記号の適用の署名が `P` を満たす。 -/
def Pred.AllSigs (P : SymbolSig → Prop) : Pred → Prop
  | .truth | .falsity => True
  | .eq a b | .le a b | .lt a b | .compare _ _ a b | .obsEq _ a b => a.AllSigs P ∧ b.AllSigs P
  | .floatClass _ _ a | .decimalRepresented a | .charactersIn a _ _ | .member _ a _ | .constructorIs a _ => a.AllSigs P
  | .and p q | .or p q => p.AllSigs P ∧ q.AllSigs P
  | .not p => p.AllSigs P

mutual
  /-- 項の署名が全て `P` を満たし、`P` を満たす署名を `F` が変えないなら、写しは項を変えない。 -/
  theorem Term.mapSigs_eq_self_of {P : SymbolSig → Prop} {F : SymbolSig → SymbolSig} (hF : ∀ sig, P sig → F sig = sig) :
      (t : Term) → t.AllSigs P → t.mapSigs F = t
    | .var _, _ | .integer _, _ | .character _, _ | .float64 _, _ | .float32 _, _ | .decimal _ _, _ | .boolean _, _
    | .unitValue, _ | .string _, _ | .bytesValue _, _ | .targetValue _ _, _ => rfl
    | .listValue xs, h => by simp only [Term.mapSigs, Term.mapSigsSlots_eq_self_of hF xs h]
    | .mapValue ks vs, h => by
      simp only [Term.mapSigs, Term.mapSigsSlots_eq_self_of hF ks h.1, Term.mapSigsSlots_eq_self_of hF vs h.2]
    | .setValue xs, h => by simp only [Term.mapSigs, Term.mapSigsSlots_eq_self_of hF xs h]
    | .dataValue _ xs, h => by simp only [Term.mapSigs, Term.mapSigsSlots_eq_self_of hF xs h]
    | .field _ a, h => by simp only [Term.mapSigs, Term.mapSigs_eq_self_of hF a h]
    | .measure _ a, h => by simp only [Term.mapSigs, Term.mapSigs_eq_self_of hF a h]
    | .add a b, h => by simp only [Term.mapSigs, Term.mapSigs_eq_self_of hF a h.1, Term.mapSigs_eq_self_of hF b h.2]
    | .neg a, h => by simp only [Term.mapSigs, Term.mapSigs_eq_self_of hF a h]
    | .scale _ a, h => by simp only [Term.mapSigs, Term.mapSigs_eq_self_of hF a h]
    | .app _ sig xs, h => by simp only [Term.mapSigs, hF sig h.1, Term.mapSigsSlots_eq_self_of hF xs h.2]
  theorem Term.mapSigsSlots_eq_self_of {P : SymbolSig → Prop} {F : SymbolSig → SymbolSig}
      (hF : ∀ sig, P sig → F sig = sig) : (xs : List (Option Term)) → Term.AllSigsSlots P xs → Term.mapSigsSlots F xs = xs
    | [], _ => rfl
    | none :: xs, h => by simp only [Term.mapSigsSlots, Term.mapSigsSlots_eq_self_of hF xs h]
    | some t :: xs, h => by
      simp only [Term.mapSigsSlots, Term.mapSigs_eq_self_of hF t h.1, Term.mapSigsSlots_eq_self_of hF xs h.2]
end

theorem Pred.mapSigs_eq_self_of {P : SymbolSig → Prop} {F : SymbolSig → SymbolSig} (hF : ∀ sig, P sig → F sig = sig) :
    (p : Pred) → p.AllSigs P → p.mapSigs F = p
  | .truth, _ | .falsity, _ => rfl
  | .eq a b, h | .le a b, h | .lt a b, h | .compare _ _ a b, h | .obsEq _ a b, h => by
      simp only [Pred.mapSigs, Term.mapSigs_eq_self_of hF a h.1, Term.mapSigs_eq_self_of hF b h.2]
  | .floatClass _ _ a, h | .decimalRepresented a, h | .charactersIn a _ _, h | .member _ a _, h
  | .constructorIs a _, h => by simp only [Pred.mapSigs, Term.mapSigs_eq_self_of hF a h]
  | .and p q, h | .or p q, h => by
      simp only [Pred.mapSigs, Pred.mapSigs_eq_self_of hF p h.1, Pred.mapSigs_eq_self_of hF q h.2]
  | .not p, h => by simp only [Pred.mapSigs, Pred.mapSigs_eq_self_of hF p h]

/-! ## 割当で署名の型変数を閉じる写し -/

/-- 型変数の位置を、割当 `ι` の sort で固定の位置（割当が無ければ観測の無い位置）に替える。 -/
def SortSlot.closeWith (ι : SymbolModel) : SortSlot → SortSlot
  | .tvar i => match ι.tvarSort i with
    | some s => .fixed s
    | none => .unobserved
  | s => s

/-- 閉じた位置は、どの割当で読んでも、元の位置を `ι` で読んだ値である。 -/
theorem SortSlot.resolve_closeWith (ι ι' : SymbolModel) (s : SortSlot) : (s.closeWith ι).resolve ι' = s.resolve ι := by
  cases s with
  | tvar i =>
    simp only [SortSlot.closeWith, SortSlot.resolve]
    cases ι.tvarSort i <;> rfl
  | fixed _ => rfl
  | unobserved => rfl

theorem SortSlot.closeWith_of_ne {s : SortSlot} (h : ∀ i, s ≠ .tvar i) (ι : SymbolModel) : s.closeWith ι = s := by
  cases s with
  | tvar i => exact absurd rfl (h i)
  | fixed _ => rfl
  | unobserved => rfl

/-- 署名の結果の位置と型引数の位置を `ι` で閉じる（引数の位置は変えない）。 -/
def SymbolSig.closeWith (ι : SymbolModel) (sig : SymbolSig) : SymbolSig :=
  { sig with result := sig.result.closeWith ι, typeArgs := sig.typeArgs.map (SortSlot.closeWith ι) }

theorem SymbolSig.closeWith_of_noTVar {sig : SymbolSig} (h : sig.NoTVar) (ι : SymbolModel) : sig.closeWith ι = sig := by
  cases sig with
  | mk args res rd tas =>
    simp only [SymbolSig.closeWith, SymbolSig.mk.injEq, true_and]
    refine ⟨SortSlot.closeWith_of_ne h.1 ι, ?_⟩
    conv => rhs; rw [← List.map_id tas]
    exact List.map_congr_left (fun s hs => SortSlot.closeWith_of_ne (fun i he => h.2 i (he ▸ hs)) ι)

/-- 割当で閉じる写しは、適用の関数が同じ二つの記号の意味の間で、記号の適用の読み方を変えない。 -/
theorem SigMapAgrees.closeWith {ι ι' : SymbolModel} (hap : ι'.apply = ι.apply) :
    SigMapAgrees (SymbolSig.closeWith ι) ι' ι :=
  SigMapAgrees.of_resolvedTypeArgs (fun sig => SortSlot.resolve_closeWith ι ι' sig.result) (fun _ => rfl)
    (fun sig => by
      simp only [SymbolSig.resolvedTypeArgs, SymbolSig.closeWith, List.map_map]
      exact List.map_congr_left (fun s _ => SortSlot.resolve_closeWith ι ι' s))
    hap

/-- 署名の結果と型引数の位置に型変数を持たない項の解釈は、適用の関数が同じなら型変数の割当に依らない。 -/
theorem Term.interpret_tvarIrrel {ι ι' : SymbolModel} (hap : ι.apply = ι'.apply) {t : Term}
    (ht : t.AllSigs SymbolSig.NoTVar) (η : ObservationEnvModel) : t.interpret ι η = t.interpret ι' η := by
  have h1 := Term.interpret_mapSigs (SigMapAgrees.closeWith (ι := ι) (ι' := ι') hap.symm) η t
  rw [Term.mapSigs_eq_self_of (fun sig hs => SymbolSig.closeWith_of_noTVar hs ι) t ht] at h1
  exact h1.symm

/-- 述語の版（射影と data の観測を含む）。 -/
theorem Pred.interpret_tvarIrrel {ι ι' : SymbolModel} (hap : ι.apply = ι'.apply) {p : Pred}
    (hp : p.AllSigs SymbolSig.NoTVar) (η : ObservationEnvModel) : p.interpret ι η = p.interpret ι' η := by
  have h1 := Pred.interpret_mapSigs (SigMapAgrees.closeWith (ι := ι) (ι' := ι') hap.symm) η p
  rw [Pred.mapSigs_eq_self_of (fun sig hs => SymbolSig.closeWith_of_noTVar hs ι) p hp] at h1
  exact h1.symm

/-! ## 閉じた型引数を署名に当てると型変数が残らないこと -/

/-- 位置の型変数の番号が `n` より小さい。 -/
def SortSlot.TVarBelow (n : Nat) (s : SortSlot) : Prop := ∀ i, s = .tvar i → i < n

/-- 署名の結果と型引数の位置の型変数の番号が `n` より小さい。 -/
def SymbolSig.TVarsBelow (n : Nat) (sig : SymbolSig) : Prop :=
  sig.result.TVarBelow n ∧ ∀ s ∈ sig.typeArgs, s.TVarBelow n

/-- 型変数を持たない消した型の列を番号 0 から当てると、番号が列の長さより小さい型変数の位置は型変数でなくなる。 -/
theorem SortSlot.substTypeAt_ne_tvar {ts : List ErasedTy} (hts : ∀ e ∈ ts, ∀ j, e.reflectSlot ≠ .tvar j)
    {s : SortSlot} (hs : s.TVarBelow ts.length) : ∀ j, s.substTypeAt 0 ts ≠ .tvar j := by
  intro j
  cases s with
  | fixed _ => intro h; cases h
  | unobserved => intro h; cases h
  | tvar i =>
    have hi := hs i rfl
    show (ErasedTy.typeEnvAt 0 ts i).reflectSlot ≠ .tvar j
    unfold ErasedTy.typeEnvAt
    simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, hi, List.getElem?_eq_getElem hi, Option.getD_some]
    rw [ErasedTy.reflectSlot_shiftTypes]
    have hne := hts _ (List.getElem_mem hi)
    intro h
    cases he : (ts[i]).reflectSlot with
    | tvar j' => exact hne j' he
    | fixed _ => rw [he] at h; cases h
    | unobserved => rw [he] at h; cases h

theorem SymbolSig.noTVar_substTypeAt {ts : List ErasedTy} (hts : ∀ e ∈ ts, ∀ j, e.reflectSlot ≠ .tvar j)
    {sig : SymbolSig} (h : sig.TVarsBelow ts.length) : (sig.substTypeAt 0 ts).NoTVar := by
  refine ⟨SortSlot.substTypeAt_ne_tvar hts h.1, fun i hi => ?_⟩
  simp only [SymbolSig.substTypeAt, List.mem_map] at hi
  obtain ⟨s, hs, he⟩ := hi
  exact SortSlot.substTypeAt_ne_tvar hts (h.2 s hs) i he

mutual
  /-- 写した項の署名の条件は、元の項の署名の写しの条件である。 -/
  theorem Term.allSigs_mapSigs {P : SymbolSig → Prop} {F : SymbolSig → SymbolSig} :
      (t : Term) → t.AllSigs (fun sig => P (F sig)) → (t.mapSigs F).AllSigs P
    | .var _, _ | .integer _, _ | .character _, _ | .float64 _, _ | .float32 _, _ | .decimal _ _, _ | .boolean _, _
    | .unitValue, _ | .string _, _ | .bytesValue _, _ | .targetValue _ _, _ => trivial
    | .listValue xs, h => Term.allSigsSlots_mapSigs xs h
    | .mapValue ks vs, h => ⟨Term.allSigsSlots_mapSigs ks h.1, Term.allSigsSlots_mapSigs vs h.2⟩
    | .setValue xs, h => Term.allSigsSlots_mapSigs xs h
    | .dataValue _ xs, h => Term.allSigsSlots_mapSigs xs h
    | .field _ a, h => Term.allSigs_mapSigs a h
    | .measure _ a, h => Term.allSigs_mapSigs a h
    | .add a b, h => ⟨Term.allSigs_mapSigs a h.1, Term.allSigs_mapSigs b h.2⟩
    | .neg a, h => Term.allSigs_mapSigs a h
    | .scale _ a, h => Term.allSigs_mapSigs a h
    | .app _ _ xs, h => ⟨h.1, Term.allSigsSlots_mapSigs xs h.2⟩
  theorem Term.allSigsSlots_mapSigs {P : SymbolSig → Prop} {F : SymbolSig → SymbolSig} :
      (xs : List (Option Term)) → Term.AllSigsSlots (fun sig => P (F sig)) xs →
        Term.AllSigsSlots P (Term.mapSigsSlots F xs)
    | [], _ => trivial
    | none :: xs, h => Term.allSigsSlots_mapSigs (P := P) xs h
    | some t :: xs, h => ⟨Term.allSigs_mapSigs t h.1, Term.allSigsSlots_mapSigs xs h.2⟩
end

theorem Pred.allSigs_mapSigs {P : SymbolSig → Prop} {F : SymbolSig → SymbolSig} :
    (p : Pred) → p.AllSigs (fun sig => P (F sig)) → (p.mapSigs F).AllSigs P
  | .truth, _ | .falsity, _ => trivial
  | .eq a b, h | .le a b, h | .lt a b, h | .compare _ _ a b, h | .obsEq _ a b, h =>
      ⟨Term.allSigs_mapSigs a h.1, Term.allSigs_mapSigs b h.2⟩
  | .floatClass _ _ a, h | .decimalRepresented a, h | .charactersIn a _ _, h | .member _ a _, h
  | .constructorIs a _, h => Term.allSigs_mapSigs a h
  | .and p q, h | .or p q, h => ⟨Pred.allSigs_mapSigs p h.1, Pred.allSigs_mapSigs q h.2⟩
  | .not p, h => Pred.allSigs_mapSigs p h

/-! ## 型変数の割当に依らない数学の意味 -/

/-- 篩の述語が署名の結果と型引数の位置に型変数を持たない型の族。正規形の核の型、リストの要素の型、data の構成子の欄に
型引数を代入した型で閉じる（`MathMeaning` が読む型は全てこの族に入る）。 -/
structure SigsClosedFamily (cons : ConName → Option ConDecl) (G : Ty → Prop) : Prop where
  preds : ∀ a, G a → ∀ p ∈ a.norm.refinementPredicates, p.AllSigs SymbolSig.NoTVar
  core : ∀ a, G a → G a.norm.core
  list : ∀ a, G (.list a) → G a
  data : ∀ d ts c cd, G (.data d ts) → cons c = some cd → cd.data = d → ∀ f ∈ cd.args, G (f.subst ts [])

mutual
  /-- 族の型の数学の意味は、適用の関数が同じなら型変数の割当に依らない。 -/
  theorem MathMeaning.tvarIrrel {cons} {G : Ty → Prop} (hG : SigsClosedFamily cons G) {ι ι' : SymbolModel}
      (hap : ι.apply = ι'.apply) {η : ObservationEnvModel} {a : Ty} {o : Option Observation}
      (ha : G a) (h : MathMeaning cons ι η a o) : MathMeaning cons ι' η a o :=
    match h with
    | .mk hs hp => .mk (MathShape.tvarIrrel hG hap (hG.core a ha) hs) (fun p hp' => by
        rw [← Pred.interpret_tvarIrrel hap (hG.preds a ha p hp')]
        exact hp p hp')
  theorem MathShape.tvarIrrel {cons} {G : Ty → Prop} (hG : SigsClosedFamily cons G) {ι ι' : SymbolModel}
      (hap : ι.apply = ι'.apply) {η : ObservationEnvModel} {t : Ty} {o : Option Observation}
      (ht : G t) (h : MathShape cons ι η t o) : MathShape cons ι' η t o :=
    match h, ht with
    | .unobserved hs, _ => .unobserved hs
    | .sorted hs hd hl hob, _ => .sorted hs hd hl hob
    | @MathShape.data _ _ _ d ts c fs cd hc hd hn hw hf, ht =>
      .data hc hd hn hw (MathMeanings.tvarIrrel hG hap (fun b hb => by
        obtain ⟨f, hf', rfl⟩ := List.mem_map.mp hb
        exact hG.data d ts c cd ht hc hd f hf') hf)
    | .list hx, ht => .list (MathMeaningEach.tvarIrrel hG hap (hG.list _ ht) hx)
  theorem MathMeanings.tvarIrrel {cons} {G : Ty → Prop} (hG : SigsClosedFamily cons G) {ι ι' : SymbolModel}
      (hap : ι.apply = ι'.apply) {η : ObservationEnvModel} {as : List Ty} {os : List (Option Observation)}
      (has : ∀ a ∈ as, G a) (h : MathMeanings cons ι η as os) : MathMeanings cons ι' η as os :=
    match h with
    | .nil => .nil
    | .cons h hs => .cons (MathMeaning.tvarIrrel hG hap (has _ List.mem_cons_self) h)
        (MathMeanings.tvarIrrel hG hap (fun b hb => has b (List.mem_cons_of_mem _ hb)) hs)
  theorem MathMeaningEach.tvarIrrel {cons} {G : Ty → Prop} (hG : SigsClosedFamily cons G) {ι ι' : SymbolModel}
      (hap : ι.apply = ι'.apply) {η : ObservationEnvModel} {a : Ty} {xs : List (Option Observation)}
      (ha : G a) (h : MathMeaningEach cons ι η a xs) : MathMeaningEach cons ι' η a xs :=
    match h with
    | .nil => .nil
    | .cons h hs => .cons (MathMeaning.tvarIrrel hG hap ha h) (MathMeaningEach.tvarIrrel hG hap ha hs)
end

/-- 引数の列の数学の意味も、族の型の列なら割当に依らない。 -/
theorem MathArgs.tvarIrrel {cons} {G : Ty → Prop} (hG : SigsClosedFamily cons G) {ι ι' : SymbolModel}
    (hap : ι.apply = ι'.apply) {as : List Ty} {os : List (Option Observation)} (has : ∀ a ∈ as, G a)
    (h : MathArgs cons ι as os) : MathArgs cons ι' as os :=
  ⟨h.1, fun i a o ha ho => MathMeaning.tvarIrrel hG hap (has a (List.mem_of_getElem? ha)) (h.2 i a o ha ho)⟩

/-- 入れ子の呼出しの結果（割当の違う場合）: 内の型引数の割当（`Ty.typeArgSorts ts`）で読む `ScopeHoldsAt.nested` の
結論を、外の記号の意味 `ι` の読みへ移す。代入した引数の型と結果の型が族に入り、引数の篩が署名の型変数を持たなければ、
外の割当が内の型引数の sort の列と違ってもよい。閉じた型引数で具体化した照会（`ts` は閉じた型）として読む形である。
述語の署名に型変数が残る結果の型（`TVarExample.retTy`）は族に入らないので、`Ty.substSigs` で署名に型引数を当てて
から族に入れる。 -/
theorem ScopeHoldsAt.nested_general {cons L ι η A g d ts os} {G : Ty → Prop} (hG : SigsClosedFamily cons G)
    (hA : ScopeHoldsAt cons L ι η A) (hg : g ∈ A.allowed)
    (hd : L.lookup g = some d) (hl : ts.length = d.tparams) (hw : ∀ t ∈ ts, t.WF 0 0 0)
    (ho : ∀ t ∈ ts, t.Ordinary)
    (hGp : ∀ a ∈ d.params.map (·.subst ts []), G a) (hGr : G (d.ret.subst ts []))
    (hrs : ∀ p ∈ d.argumentRefinements, p.AllSigs SymbolSig.NoTVar)
    (ha : MathArgs cons ι (d.params.map (·.subst ts [])) os)
    (hr : ∀ p ∈ d.argumentRefinements, p.interpret ι (ObservationEnvModel.ofArgs os) = true) :
    MathMeaning cons ι (ObservationEnvModel.ofArgs os) (d.ret.subst ts [])
      (ι.apply (.defined g) (Ty.typeArgSorts ts) os) := by
  have hap : ι.apply = (ι.withTypeArgs (Ty.typeArgSorts ts)).apply := rfl
  have h := ScopeHoldsAt.nested hA hg hd hl hw ho (MathArgs.tvarIrrel hG hap hGp ha)
    (fun p hp => by rw [← Pred.interpret_tvarIrrel hap (hrs p hp)]; exact hr p hp)
  exact MathMeaning.tvarIrrel hG hap.symm hGr h


/-! ## 多くの束縛の逆の向きと、範囲のずらし -/

/-- 多くの束縛の逆の向き: 仮引数の列を一度に足した環境で、列の長さだけずらした型の意味を満たす観測は、外の環境で
もとの型の意味を満たす。 -/
theorem MathMeaning.unshift_bindArgs {cons ι η a o} (os : List (Option Observation))
    (h : MathMeaning cons ι (η.bindArgs os) (a.shiftV os.length 0) o) : MathMeaning cons ι η a o :=
  h.unshiftV (ObservationEnvModel.bindArgs_shift η os) rfl

/-- 仮引数の列を一度に足した環境では、列の長さだけずらした measure の項は、もとの項をもとの環境で読む値になる。 -/
theorem Term.interpret_shift_bindArgs (ι : SymbolModel) (η : ObservationEnvModel) (os : List (Option Observation))
    (m : Term) :
    (termBind (fun i => some (.var (shiftIndex os.length 0 i))) m).interpret ι (η.bindArgs os) = m.interpret ι η := by
  have hf : (fun i => (η.bindArgs os) (shiftIndex os.length 0 i)) = η := by
    funext i
    exact ObservationEnvModel.bindArgs_shift η os i
  simp only [termBind]
  rw [Term.interpret_rename_model m (shiftIndex os.length 0) (η.bindArgs os), hf]

/-- 範囲の成り立ちは、仮引数の列を一度に足した環境と、列の長さだけずらした範囲へ移る（`ScopeHoldsAt.shift` の
多くの束縛の版）。 -/
theorem ScopeHoldsAt.shiftMany {cons L ι η A} (os : List (Option Observation)) (h : ScopeHoldsAt cons L ι η A) :
    ScopeHoldsAt cons L ι (η.bindArgs os) (A.shiftV os.length 0) := by
  refine ⟨by simpa only [ResultScope.shiftV_allowed] using h.1, ?_⟩
  intro fs m' hm g hg d hd ts os' k n hk hn h0 hlt
  cases hA : A.recursion with
  | none => simp [ResultScope.shiftV, hA] at hm
  | some p =>
    obtain ⟨fs₀, m⟩ := p
    simp only [ResultScope.shiftV, hA, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact h.2 _ m hA g hg d hd ts os' k n hk (by rw [← Term.interpret_shift_bindArgs ι η os m]; exact hn) h0 hlt

/-! ## 署名に型引数を当ててから型を代入する形 -/

/-- 型引数 `ts` で具体化した型。述語の署名に型引数（消した型）を当ててから（`Ty.substSigs`）、型を代入する
（`Ty.subst`）。`Ty.subst` は述語の署名を代入しないので、`Ty.subst` の後に当てると、代入で入った型の中の篩の
署名まで番号 0 から読み替えてしまう。前に当てれば、`a` の中の型変数の位置だけが読み替わる。 -/
noncomputable def Ty.substWithSigs (ts : List Ty) (a : Ty) : Ty := (a.substSigs 0 (ts.map Ty.erase)).subst ts []

theorem Ty.substWithSigs_refined (ts : List Ty) (a : Ty) (p : Pred) :
    (Ty.refined a p).substWithSigs ts =
      (Ty.refined (a.substSigs 0 (ts.map Ty.erase)) (p.substTypeAt 0 (ts.map Ty.erase))).subst ts [] := by
  simp only [Ty.substWithSigs, Ty.substSigs_refined]

/-- 入れ子の呼出しの宣言の仮引数と結果を、署名に型引数を当てて具体化した型。 -/
theorem Ty.substWithSigs_params (ts : List Ty) (ps : List Ty) :
    ps.map (Ty.substWithSigs ts) = (ps.map (Ty.substSigs 0 (ts.map Ty.erase))).map (·.subst ts []) := by
  simp [Ty.substWithSigs, List.map_map, Function.comp_def]

namespace TVarExample

/-- 署名に型引数 `Integer` を当てた署名。結果と型引数の位置は整数の sort になる。 -/
def closedSig : SymbolSig := polySig.substTypeAt 0 [Ty.erase (.base .integer)]

theorem closedSig_noTVar : closedSig.NoTVar :=
  SymbolSig.noTVar_substTypeAt (by intro e he j; simp only [List.mem_singleton] at he; subst he; simp [Ty.erase, ErasedTy.reflectSlot])
    ⟨fun i h => by cases h; simp, fun s hs i h => by simp [polySig] at hs; subst hs; cases h; simp⟩

theorem retTy_substSigs :
    retTy.substSigs 0 [Ty.erase (.base .integer)] =
      .refined (.base .integer) (.eq (.var 0) (.app (.defined "g") closedSig [])) := by
  simp [retTy, closedSig, Ty.substSigs, Ty.mapPreds, Pred.substTypeAt, Pred.mapSigs, Term.mapSigs,
    Term.mapSigsSlots]

/-- `TVarExample.retTy` を `Integer` で具体化した型は、署名の型変数を持たない。 -/
theorem retTy_substWithSigs :
    retTy.substWithSigs [.base .integer] =
      .refined (.base .integer) (.eq (.var 0) (.app (.defined "g") closedSig [])) := by
  rw [Ty.substWithSigs, List.map_singleton, retTy_substSigs]
  simp [Ty.subst, Ty.substAt, substTypeAt, Ty.bind, Ty.rawBind, typeEnvAt, upValues_id, predBind_id,
    Ty.norm, Ty.refineNorm, Ty.packRefinements, Ty.refinementPredicates, Pred.conjuncts, Pred.ofConjuncts]

end TVarExample

/-! ## 篩の述語が署名の型変数を持たない型の族 -/

mutual
  /-- 型の中の全ての篩の述語が、署名の結果と型引数の位置に型変数を持たない（型の構造に沿う形）。 -/
  def Ty.PredsNoTVar : Ty → Prop
    | .data _ ts | .tapp _ ts | .external _ ts => Ty.PredsNoTVarList ts
    | .list t | .reference t | .lazy t | .set t | .dict _ t => t.PredsNoTVar
    | .refined t p => t.PredsNoTVar ∧ p.AllSigs SymbolSig.NoTVar
    | .fn _ ps r e => Ty.PredsNoTVarList ps ∧ r.PredsNoTVar ∧ Eff.PredsNoTVar e
    | .cont a b e => a.PredsNoTVar ∧ b.PredsNoTVar ∧ Eff.PredsNoTVar e
    | .map a b => a.PredsNoTVar ∧ b.PredsNoTVar
    | .dependentFn t => Tel.PredsNoTVar t
    | _ => True
  def Ty.PredsNoTVarList : List Ty → Prop
    | [] => True
    | t :: ts => t.PredsNoTVar ∧ Ty.PredsNoTVarList ts
  def Eff.PredsNoTVar : Eff → Prop
    | .mk _ fs => Ty.PredsNoTVarList fs
  def Tel.PredsNoTVar : Tel → Prop
    | .done r e => r.PredsNoTVar ∧ Eff.PredsNoTVar e
    | .param _ a t => a.PredsNoTVar ∧ Tel.PredsNoTVar t
end

/-- 型の正規形の中の全ての篩の述語が、署名の結果と型引数の位置に型変数を持たない。 -/
def Ty.AllPredsNoTVar (a : Ty) : Prop := a.norm.PredsNoTVar

theorem Pred.allSigs_conjuncts {P : SymbolSig → Prop} (p : Pred) (h : p.AllSigs P) :
    ∀ q ∈ p.conjuncts, q.AllSigs P := by
  induction p
  case truth => simp [Pred.conjuncts]
  case and p q ihp ihq =>
    intro r hr
    simp only [Pred.conjuncts, List.mem_append] at hr
    rcases hr with hr | hr
    · exact ihp h.1 r hr
    · exact ihq h.2 r hr
  all_goals (intro r hr; simp only [Pred.conjuncts, List.mem_singleton] at hr; subst hr; exact h)

theorem Ty.PredsNoTVar.preds : (a : Ty) → a.PredsNoTVar → ∀ p ∈ a.refinementPredicates, p.AllSigs SymbolSig.NoTVar
  | .refined b q, h, p, hp => by
    simp only [Ty.refinementPredicates, List.mem_append] at hp
    simp only [Ty.PredsNoTVar] at h
    rcases hp with hp | hp
    · exact Ty.PredsNoTVar.preds b h.1 p hp
    · exact Pred.allSigs_conjuncts q h.2 p hp
  | .base _, _, _, hp | .opaque .., _, _, hp | .data .., _, _, hp | .list _, _, _, hp | .fn .., _, _, hp
  | .tvar _, _, _, hp | .reference _, _, _, hp | .lazy _, _, _, hp | .cont .., _, _, hp | .map .., _, _, hp
  | .set _, _, _, hp | .bytes, _, _, hp | .dict .., _, _, hp | .tapp .., _, _, hp | .ctor _, _, _, hp
  | .dependentFn _, _, _, hp | .external .., _, _, hp | .scoped .., _, _, hp | .pathBases, _, _, hp
  | .scopePattern _, _, _, hp => by simp [Ty.refinementPredicates] at hp

theorem Ty.PredsNoTVar.core : (a : Ty) → a.PredsNoTVar → a.core.PredsNoTVar
  | .refined b _, h => by simp only [Ty.core]; exact Ty.PredsNoTVar.core b (by simp only [Ty.PredsNoTVar] at h; exact h.1)
  | .base _, h | .opaque .., h | .data .., h | .list _, h | .fn .., h
  | .tvar _, h | .reference _, h | .lazy _, h | .cont .., h | .map .., h
  | .set _, h | .bytes, h | .dict .., h | .tapp .., h | .ctor _, h
  | .dependentFn _, h | .external .., h | .scoped .., h | .pathBases, h
  | .scopePattern _, h => h

/-- data の構成子の欄に、族の型を型引数に代入した型が族に入るという、構成子の表の条件。 -/
def ConsFieldsNoTVar (cons : ConName → Option ConDecl) : Prop :=
  ∀ d ts c cd, Ty.AllPredsNoTVar (.data d ts) → cons c = some cd → cd.data = d →
    ∀ f ∈ cd.args, Ty.AllPredsNoTVar (f.subst ts [])

/-- 篩の述語が署名の型変数を持たない型は、構成子の表の条件のもとで、`SigsClosedFamily` の族になる。 -/
theorem Ty.allPredsNoTVar_family {cons : ConName → Option ConDecl} (hcons : ConsFieldsNoTVar cons) :
    SigsClosedFamily cons Ty.AllPredsNoTVar where
  preds a h p hp := Ty.PredsNoTVar.preds a.norm h p hp
  core a h := by
    unfold Ty.AllPredsNoTVar at h ⊢
    rw [Ty.core_norm, Ty.norm_idem, ← Ty.core_norm]
    exact Ty.PredsNoTVar.core _ h
  list a h := by
    unfold Ty.AllPredsNoTVar at h ⊢
    simpa only [Ty.norm, Ty.PredsNoTVar] using h
  data := hcons

/-- 構成子を持たない表は条件を満たす。 -/
theorem ConsFieldsNoTVar.noCons : ConsFieldsNoTVar (fun _ => none) := by
  intro d ts c cd _ hc; cases hc

namespace TVarExample

/-- 署名に型変数を残す `retTy` は族に入らない。 -/
theorem retTy_not_allPredsNoTVar : ¬ Ty.AllPredsNoTVar retTy := by
  intro h
  have h3 := Ty.PredsNoTVar.preds _ h (.eq (.var 0) (.app (.defined "g") polySig [])) (by
    rw [Ty.predicates_norm]; simp [retTy, Ty.refinementPredicates, Pred.conjuncts])
  simp only [Pred.AllSigs, Term.AllSigs, SymbolSig.NoTVar] at h3
  exact h3.2.1.1 0 rfl

/-- `Integer` で署名ごと具体化した型は族に入る。 -/
theorem retTy_substWithSigs_allPredsNoTVar : Ty.AllPredsNoTVar (retTy.substWithSigs [.base .integer]) := by
  rw [retTy_substWithSigs]
  unfold Ty.AllPredsNoTVar
  simp only [Ty.norm, Ty.refineNorm, Ty.core, Ty.refinementPredicates, Pred.conjuncts, List.nil_append,
    Ty.packRefinements, Pred.ofConjuncts, Ty.PredsNoTVar, Pred.AllSigs, Term.AllSigs, Term.AllSigsSlots]
  exact ⟨trivial, trivial, closedSig_noTVar, trivial⟩

end TVarExample


/-! ## 入れ子の呼出しの結果を、署名に型引数を当てた結果の型の意味へ移す -/

/-- 述語の署名の写しは、連言の分け方を変えない。 -/
theorem Pred.conjuncts_mapSigs (F : SymbolSig → SymbolSig) :
    (p : Pred) → (p.mapSigs F).conjuncts = p.conjuncts.map (Pred.mapSigs F)
  | .and p q => by
    simp only [Pred.mapSigs, Pred.conjuncts, List.map_append, Pred.conjuncts_mapSigs F p, Pred.conjuncts_mapSigs F q]
  | .truth => rfl
  | .falsity | .eq _ _ | .le _ _ | .lt _ _ | .compare _ _ _ _ | .floatClass _ _ _ | .decimalRepresented _
  | .charactersIn _ _ _ | .member _ _ _ | .constructorIs _ _ | .obsEq _ _ _ | .or _ _ | .not _ => rfl

/-- 型変数の割当を持たない記号の意味で読むと、篩を消した型の sort の位置は型の sort である。 -/
theorem Ty.erase_resolve_of_none {ι : SymbolModel} (hι : ∀ i, ι.tvarSort i = none) (a : Ty) :
    (Ty.erase a).reflectSlot.resolve ι = a.sort? := by
  match a with
  | .refined b _ =>
    rw [Ty.erase]
    simpa only [Ty.sort?] using Ty.erase_resolve_of_none hι b
  | .base b => cases b <;> simp [Ty.erase, ErasedTy.reflectSlot, SortSlot.resolve, Ty.sort?]
  | .tvar i => simp [Ty.erase, ErasedTy.reflectSlot, SortSlot.resolve, Ty.sort?, hι]
  | .data _ _ | .list _ | .map _ _ | .set _ | .bytes | .scoped _ _ _ =>
    simp [Ty.erase, ErasedTy.reflectSlot, SortSlot.resolve, Ty.sort?]
  | .opaque _ _ | .fn _ _ _ _ | .reference _ | .lazy _ | .cont _ _ _ | .dict _ _ | .tapp _ _ | .ctor _
  | .dependentFn _ | .external _ _ | .pathBases | .scopePattern _ =>
    simp [Ty.erase, ErasedTy.reflectSlot, SortSlot.resolve, Ty.sort?]

theorem SortSlot.shiftTypes_zero_zero (s : SortSlot) : s.shiftTypes 0 0 = s := by
  cases s <;> simp [SortSlot.shiftTypes, SortSlot.mapTVar]

/-- 型引数の sort の列の割当（`ScopeHoldsAt.nested` の内の割当）は、割当を持たない記号の意味から、型引数を消して
当てた代入で作った割当である。 -/
theorem SymbolModel.withTypeArgs_nil_substTypeAt (ι : SymbolModel) (ts : List Ty) :
    (ι.withTypeArgs []).substTypeAt 0 (ts.map Ty.erase) = ι.withTypeArgs (Ty.typeArgSorts ts) := by
  have hnone : ∀ i, (ι.withTypeArgs []).tvarSort i = none := fun i => by simp [SymbolModel.withTypeArgs]
  simp only [SymbolModel.substTypeAt, SymbolModel.withTypeArgs, SymbolModel.mk.injEq, true_and]
  funext i
  unfold ErasedTy.typeEnvAt
  simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, List.length_map]
  split
  · rename_i hlt
    rw [ErasedTy.reflectSlot_shiftTypes, SortSlot.shiftTypes_zero_zero, List.getElem?_map,
      List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]
    have h := Ty.erase_resolve_of_none hnone ts[i]
    simp only [SymbolModel.withTypeArgs] at h
    rw [h, Ty.typeArgSorts, List.getElem?_map, List.getElem?_eq_getElem hlt]
    rfl
  · rename_i hge
    simp only [ErasedTy.reflectSlot, SortSlot.resolve, List.getElem?_nil, Option.join_none]
    rw [Ty.typeArgSorts, List.getElem?_map, List.getElem?_eq_none (Nat.le_of_not_lt hge)]
    rfl

/-- 篩の型 `refined b q` の意味を、述語の署名に型引数を当てた型の意味へ移す。核の型 `b` が族に入り、`q` の各連言の
型変数の位置の引数が当てる型の見方でそろっていれば（自己を置いた環境で読む）、代入から作った割当で読む元の型の意味は、
外の記号の意味で読む当てた型の意味である。 -/
theorem MathMeaning.refined_substSigs {cons} {G : Ty → Prop} (hG : SigsClosedFamily cons G) {ι : SymbolModel}
    {η : ObservationEnvModel} {c : Nat} {es : List ErasedTy} {b : Ty} {q : Pred} {o : Option Observation}
    (hb : G b) (hq : ∀ p ∈ q.conjuncts, p.TVarArgsAligned c es (ι.substTypeAt c es) (η.withSelf o))
    (h : MathMeaning cons (ι.substTypeAt c es) η (.refined b q) o) :
    MathMeaning cons ι η (.refined b (q.substTypeAt c es)) o := by
  have hap : (ι.substTypeAt c es).apply = ι.apply := rfl
  cases h with
  | mk hs hp =>
    refine .mk ?_ ?_
    · have hcore : G b.norm.core := hG.core b hb
      simp only [Ty.core_norm, Ty.core] at hs hcore ⊢
      exact MathShape.tvarIrrel hG hap hcore hs
    · intro p hp'
      simp only [Ty.predicates_norm, Ty.refinementPredicates, List.mem_append] at hp' hp
      rcases hp' with hp' | hp'
      · rw [← Pred.interpret_tvarIrrel hap (hG.preds b hb p (by rw [Ty.predicates_norm]; exact hp'))]
        exact hp p (.inl hp')
      · simp only [Pred.substTypeAt, Pred.conjuncts_mapSigs, List.mem_map] at hp'
        obtain ⟨r, hr, rfl⟩ := hp'
        show (r.substTypeAt c es).interpret ι (η.withSelf o) = true
        rw [Pred.interpret_substTypeAt_aligned ι _ r (hq r hr)]
        exact hp r (.inr hr)

/-- `MathMeaning.refined_substSigs` の両向きの形。同じ前提のもとで、代入から作った割当で読む元の型の意味と、外の記号の
意味で読む当てた型の意味は同値である。 -/
theorem MathMeaning.refined_substSigs_iff {cons} {G : Ty → Prop} (hG : SigsClosedFamily cons G) {ι : SymbolModel}
    {η : ObservationEnvModel} {c : Nat} {es : List ErasedTy} {b : Ty} {q : Pred} {o : Option Observation}
    (hb : G b) (hq : ∀ p ∈ q.conjuncts, p.TVarArgsAligned c es (ι.substTypeAt c es) (η.withSelf o)) :
    MathMeaning cons (ι.substTypeAt c es) η (.refined b q) o ↔
      MathMeaning cons ι η (.refined b (q.substTypeAt c es)) o := by
  refine ⟨MathMeaning.refined_substSigs hG hb hq, fun h => ?_⟩
  have hap : ι.apply = (ι.substTypeAt c es).apply := rfl
  cases h with
  | mk hs hp =>
    refine .mk ?_ ?_
    · have hcore : G b.norm.core := hG.core b hb
      simp only [Ty.core_norm, Ty.core] at hs hcore ⊢
      exact MathShape.tvarIrrel hG hap hcore hs
    · intro p hp'
      simp only [Ty.predicates_norm, Ty.refinementPredicates, List.mem_append] at hp' hp
      rcases hp' with hp' | hp'
      · rw [← Pred.interpret_tvarIrrel hap (hG.preds b hb p (by rw [Ty.predicates_norm]; exact hp'))]
        exact hp p (.inl hp')
      · have hmem : p.substTypeAt c es ∈ (q.substTypeAt c es).conjuncts := by
          simp only [Pred.substTypeAt, Pred.conjuncts_mapSigs]
          exact List.mem_map_of_mem hp'
        have hv := hp _ (.inr hmem)
        rw [Pred.interpret_substTypeAt_aligned ι _ p (hq p hp')] at hv
        exact hv

/-- 入れ子の呼出しの結果を、署名に型引数を当てた結果の型（`Ty.substWithSigs`）の外の記号の意味へ移す。代入した結果の
型が篩の型 `refined b q` で、当てた結果の型がその述語に型引数を当てた型 `refined b (q.substTypeAt 0 (ts.map Ty.erase))`
になる場合の形である。核の型 `b` と当てた結果の型が族に入り、`q` の各連言の型変数の位置の引数がそろっていれば、内の割当
（型引数の sort の列）で読む `ScopeHoldsAt.nested` の結論は、外の `ι` で読む当てた結果の型の意味になる。 -/
theorem ScopeHoldsAt.nested_substWithSigs {cons L ι η A g d ts os} {G : Ty → Prop} (hG : SigsClosedFamily cons G)
    (hA : ScopeHoldsAt cons L ι η A) (hg : g ∈ A.allowed)
    (hd : L.lookup g = some d) (hl : ts.length = d.tparams) (hw : ∀ t ∈ ts, t.WF 0 0 0)
    (ho : ∀ t ∈ ts, t.Ordinary) {b : Ty} {q : Pred}
    (hret : d.ret.subst ts [] = .refined b q)
    (hret' : d.ret.substWithSigs ts = .refined b (q.substTypeAt 0 (ts.map Ty.erase)))
    (hb : G b) (hGr : G (d.ret.substWithSigs ts))
    (hq : ∀ p ∈ q.conjuncts, p.TVarArgsAligned 0 (ts.map Ty.erase) (ι.withTypeArgs (Ty.typeArgSorts ts))
      ((ObservationEnvModel.ofArgs os).withSelf (ι.apply (.defined g) (Ty.typeArgSorts ts) os)))
    (ha : MathArgs cons (ι.withTypeArgs (Ty.typeArgSorts ts)) (d.params.map (·.subst ts [])) os)
    (hr : ∀ p ∈ d.argumentRefinements,
      p.interpret (ι.withTypeArgs (Ty.typeArgSorts ts)) (ObservationEnvModel.ofArgs os) = true) :
    MathMeaning cons ι (ObservationEnvModel.ofArgs os) (d.ret.substWithSigs ts)
      (ι.apply (.defined g) (Ty.typeArgSorts ts) os) := by
  have h := ScopeHoldsAt.nested hA hg hd hl hw ho ha hr
  rw [hret, ← SymbolModel.withTypeArgs_nil_substTypeAt] at h
  rw [← SymbolModel.withTypeArgs_nil_substTypeAt] at hq
  have h2 := MathMeaning.refined_substSigs hG hb hq h
  rw [← hret'] at h2
  have hap : (ι.withTypeArgs []).apply = ι.apply := rfl
  exact MathMeaning.tvarIrrel hG hap hGr h2

/-- 引数の位置ごとの、外の記号の意味から内の割当（型引数の sort の列）への移し。仮引数 `p` を代入した型が篩の型
`refined b q` で、当てた型がその述語に型引数を当てた型になり、`b` と当てた型が族に入り、`q` の各連言の位置の条件が
内の割当でそろうなら、外の `ι` で読む当てた型の意味から、内の割当で読む代入した型の意味が従う
（`MathMeaning.refined_substSigs_iff` の逆の向き）。 -/
theorem MathMeaning.inner_of_substWithSigs {cons} {G : Ty → Prop} (hG : SigsClosedFamily cons G) {ι : SymbolModel}
    {η : ObservationEnvModel} {ts : List Ty} {p b : Ty} {q : Pred} {o : Option Observation}
    (hp : p.subst ts [] = .refined b q) (hp' : p.substWithSigs ts = .refined b (q.substTypeAt 0 (ts.map Ty.erase)))
    (hb : G b) (hGp : G (p.substWithSigs ts))
    (hq : ∀ r ∈ q.conjuncts, r.TVarArgsAligned 0 (ts.map Ty.erase) (ι.withTypeArgs (Ty.typeArgSorts ts)) (η.withSelf o))
    (h : MathMeaning cons ι η (p.substWithSigs ts) o) :
    MathMeaning cons (ι.withTypeArgs (Ty.typeArgSorts ts)) η (p.subst ts []) o := by
  have hap : ι.apply = (ι.withTypeArgs []).apply := rfl
  have h1 := MathMeaning.tvarIrrel hG hap hGp h
  rw [hp'] at h1
  rw [← SymbolModel.withTypeArgs_nil_substTypeAt] at hq
  have h2 := (MathMeaning.refined_substSigs_iff hG hb hq).mpr h1
  rw [SymbolModel.withTypeArgs_nil_substTypeAt] at h2
  rw [hp]
  exact h2

/-- 引数の最上位の篩の、外の記号の意味から内の割当への移し。当てた述語が型変数の署名を持たず、位置の条件が内の割当で
そろうなら、外の `ι` で読む当てた述語の値は、内の割当で読む元の述語の値である。 -/
theorem Pred.inner_of_substTypeAt {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {p : Pred}
    (hc : (p.substTypeAt 0 (ts.map Ty.erase)).AllSigs SymbolSig.NoTVar)
    (ha : p.TVarArgsAligned 0 (ts.map Ty.erase) (ι.withTypeArgs (Ty.typeArgSorts ts)) η)
    (h : (p.substTypeAt 0 (ts.map Ty.erase)).interpret ι η = true) :
    p.interpret (ι.withTypeArgs (Ty.typeArgSorts ts)) η = true := by
  rw [← SymbolModel.withTypeArgs_nil_substTypeAt] at ha ⊢
  rw [← Pred.interpret_substTypeAt_aligned _ η p ha]
  have hap : ι.apply = (ι.withTypeArgs []).apply := rfl
  rw [← Pred.interpret_tvarIrrel hap hc η]
  exact h

/-- `ScopeHoldsAt.nested_substWithSigs` の引数の前提を、外の `ι` で読む当てた仮引数の型（`d.params.map
(Ty.substWithSigs ts)`）と当てた最上位の篩から受ける形。仮引数の型は位置ごとに結果の型と同じ限り（代入した型が篩の型で、
当てた型がその述語に型引数を当てた型）に置き、位置の条件は内の割当で与える。 -/
theorem ScopeHoldsAt.nested_substWithSigs_outer {cons L ι η A g d ts os} {G : Ty → Prop}
    (hG : SigsClosedFamily cons G)
    (hA : ScopeHoldsAt cons L ι η A) (hg : g ∈ A.allowed)
    (hd : L.lookup g = some d) (hl : ts.length = d.tparams) (hw : ∀ t ∈ ts, t.WF 0 0 0)
    (ho : ∀ t ∈ ts, t.Ordinary) {b : Ty} {q : Pred}
    (hret : d.ret.subst ts [] = .refined b q)
    (hret' : d.ret.substWithSigs ts = .refined b (q.substTypeAt 0 (ts.map Ty.erase)))
    (hb : G b) (hGr : G (d.ret.substWithSigs ts))
    (hq : ∀ p ∈ q.conjuncts, p.TVarArgsAligned 0 (ts.map Ty.erase) (ι.withTypeArgs (Ty.typeArgSorts ts))
      ((ObservationEnvModel.ofArgs os).withSelf (ι.apply (.defined g) (Ty.typeArgSorts ts) os)))
    (hps : ∀ (i : Nat) (p : Ty), d.params[i]? = some p → ∃ (bp : Ty) (qp : Pred), p.subst ts [] = .refined bp qp ∧
      p.substWithSigs ts = .refined bp (qp.substTypeAt 0 (ts.map Ty.erase)) ∧ G bp ∧ G (p.substWithSigs ts) ∧
      ∀ o, os[i]? = some o → ∀ r ∈ qp.conjuncts, r.TVarArgsAligned 0 (ts.map Ty.erase)
        (ι.withTypeArgs (Ty.typeArgSorts ts)) ((ObservationEnvModel.ofArgs (os.take i)).withSelf o))
    (ha : MathArgs cons ι (d.params.map (Ty.substWithSigs ts)) os)
    (hrc : ∀ p ∈ d.argumentRefinements, (p.substTypeAt 0 (ts.map Ty.erase)).AllSigs SymbolSig.NoTVar)
    (hra : ∀ p ∈ d.argumentRefinements, p.TVarArgsAligned 0 (ts.map Ty.erase) (ι.withTypeArgs (Ty.typeArgSorts ts))
      (ObservationEnvModel.ofArgs os))
    (hr : ∀ p ∈ d.argumentRefinements,
      (p.substTypeAt 0 (ts.map Ty.erase)).interpret ι (ObservationEnvModel.ofArgs os) = true) :
    MathMeaning cons ι (ObservationEnvModel.ofArgs os) (d.ret.substWithSigs ts)
      (ι.apply (.defined g) (Ty.typeArgSorts ts) os) := by
  refine ScopeHoldsAt.nested_substWithSigs hG hA hg hd hl hw ho hret hret' hb hGr hq ?_
    (fun p hp => Pred.inner_of_substTypeAt (hrc p hp) (hra p hp) (hr p hp))
  refine ⟨by simpa using ha.1, fun i a o hai hoi => ?_⟩
  rw [List.getElem?_map] at hai
  cases hpi : d.params[i]? with
  | none => rw [hpi] at hai; cases hai
  | some p =>
    rw [hpi] at hai
    simp only [Option.map_some, Option.some.injEq] at hai
    subst hai
    obtain ⟨bp, qp, h1, h2, h3, h4, h5⟩ := hps i p hpi
    have hm := ha.2 i (p.substWithSigs ts) o (by rw [List.getElem?_map, hpi]; rfl) hoi
    exact MathMeaning.inner_of_substWithSigs hG h1 h2 h3 h4 (h5 o hoi) hm

namespace TVarExample

/-- `retTy` の篩の述語に型引数 `Integer` を当てたもの。 -/
theorem retPred_substTypeAt :
    (Pred.eq (.var 0) (.app (.defined "g") polySig [])).substTypeAt 0 [Ty.erase (.base .integer)] =
      .eq (.var 0) (.app (.defined "g") closedSig []) := by
  simp [closedSig, Pred.substTypeAt, Pred.mapSigs, Term.mapSigs, Term.mapSigsSlots]

/-- 具体の例: 結果の型が `retTy`（`Integer{v | v = g[T]()}`）で引数の無い多相の関数 `g` を、型引数 `Integer` で
呼んだ結果は、範囲が成り立つなら、外のどの記号の意味でも、署名ごと具体化した型 `Integer{v | v = g[Integer]()}` の
意味を持つ。 -/
theorem nested_retTy {L : LogicDefs} {ι : SymbolModel} {η : ObservationEnvModel} {A : ResultScope} {d : LogicDef}
    (hA : ScopeHoldsAt (fun _ => none) L ι η A) (hg : "g" ∈ A.allowed) (hd : L.lookup "g" = some d)
    (htp : d.tparams = 1) (hps : d.params = []) (hrs : d.argumentRefinements = []) (hret : d.ret = retTy) :
    MathMeaning (fun _ => none) ι (ObservationEnvModel.ofArgs []) (retTy.substWithSigs [.base .integer])
      (ι.apply (.defined "g") (Ty.typeArgSorts [.base .integer]) []) := by
  have hG := Ty.allPredsNoTVar_family ConsFieldsNoTVar.noCons
  have h := ScopeHoldsAt.nested_substWithSigs (ts := [.base .integer]) (os := []) hG hA hg hd (by simp [htp])
    (by intro t ht; simp only [List.mem_singleton] at ht; subst ht; trivial)
    (by intro t ht; simp only [List.mem_singleton] at ht; subst ht; simp [Ty.Ordinary, Ty.core])
    (b := .base .integer) (q := .eq (.var 0) (.app (.defined "g") polySig []))
    (by rw [hret]; exact retTy_subst)
    (by rw [hret, retTy_substWithSigs, List.map_singleton, retPred_substTypeAt])
    (by unfold Ty.AllPredsNoTVar; simp [Ty.norm, Ty.PredsNoTVar])
    (by rw [hret]; exact retTy_substWithSigs_allPredsNoTVar)
    (by
      intro p hp
      simp only [Pred.conjuncts, List.mem_singleton] at hp
      subst hp
      simp only [Pred.TVarArgsAligned, Term.TVarArgsAligned, Term.TVarArgsAlignedSlots]
      refine ⟨trivial, fun k i x hk _ => ?_, trivial⟩
      simp [polySig] at hk)
    (by rw [hps]; exact ⟨rfl, fun i a o ha _ => by simp at ha⟩)
    (by rw [hrs]; intro p hp; cases hp)
  rwa [hret] at h

end TVarExample

namespace AlignedExample

/-- 引数の位置が型変数 0 で、値の無い引数を持つ適用 `g[T](x)` の篩（`x` は観測の無い値）。 -/
def nonePred : Pred := .eq (.var 0) (.app (.defined "g") argSig [none])

/-- 引数が空の文字列のときだけ 1 を返し、ほかでは 0 の記号の意味。 -/
def emptyStringModel : SymbolModel :=
  ⟨fun _ _ args => match args with
    | [some (.string "")] => some (.integer 1)
    | _ => some (.integer 0), fun _ => none⟩

/-- 値の無い位置と型引数 `String` の組では、代入した述語の読み（値の無い位置を空の文字列で読むので真）と、代入から
作った割当で読む元の述語（値の無い位置は値を持たないので偽）が違う（`SlotAligned` の値の無い位置の条件が要る）。 -/
theorem none_string_differs :
    (nonePred.substTypeAt 0 [.sort .string]).interpret emptyStringModel (env (.integer 0)) = true ∧
      nonePred.interpret (emptyStringModel.substTypeAt 0 [.sort .string]) (env (.integer 0)) = false := by
  decide

/-- 自己を除いた環境（番号 0 の値の変数が `integer 0`）。自己 `integer 1` を足すと `env (.integer 0)` になる。 -/
def outerEnv : ObservationEnvModel := fun i => env (.integer 0) (i + 1)

theorem outerEnv_withSelf : outerEnv.withSelf (some (.integer 1)) = env (.integer 0) := by
  funext i
  cases i <;> rfl

/-- 外の記号の意味で読む当てた述語の篩の型の意味は、自己 1 で成り立つ。 -/
theorem meaning_substPred :
    MathMeaning (fun _ => none) emptyStringModel outerEnv
      (.refined (.base .integer) (nonePred.substTypeAt 0 [.sort .string])) (some (.integer 1)) := by
  refine .mk ?_ ?_
  · simp only [Ty.core_norm, Ty.core]
    exact .sorted rfl (by decide) (by decide) rfl
  · intro p hp
    simp only [Ty.predicates_norm, Ty.refinementPredicates, List.mem_append] at hp
    rcases hp with hp | hp
    · simp at hp
    · simp [nonePred, Pred.substTypeAt, Pred.conjuncts_mapSigs, Pred.conjuncts] at hp
      subst hp
      rw [outerEnv_withSelf]
      exact none_string_differs.1

/-- 代入から作った割当で読む元の篩の型の意味は、自己 1 で成り立たない。 -/
theorem not_meaning_substModel :
    ¬ MathMeaning (fun _ => none) (emptyStringModel.substTypeAt 0 [.sort .string]) outerEnv
      (.refined (.base .integer) nonePred) (some (.integer 1)) := by
  intro h
  cases h with
  | mk _ hp =>
    have hv := hp nonePred (by simp [Ty.predicates_norm, Ty.refinementPredicates, nonePred, Pred.conjuncts])
    rw [outerEnv_withSelf, none_string_differs.2] at hv
    cases hv

/-- 位置の条件（`MathMeaning.refined_substSigs_iff` の `hq`）が無ければ、両向きの形そのものが偽になる。核の型 `Integer`
は族の条件を満たすので、反例は位置の条件だけで分かれる。 -/
theorem iff_fails_without_aligned :
    ¬ (MathMeaning (fun _ => none) (emptyStringModel.substTypeAt 0 [.sort .string]) outerEnv
        (.refined (.base .integer) nonePred) (some (.integer 1)) ↔
      MathMeaning (fun _ => none) emptyStringModel outerEnv
        (.refined (.base .integer) (nonePred.substTypeAt 0 [.sort .string])) (some (.integer 1))) :=
  fun h => not_meaning_substModel (h.mpr meaning_substPred)

end AlignedExample

namespace TVarExample

/-- 割当を持つ記号の意味から作った代入の割当は、型引数の sort の列の割当と違う（型引数の列の外の番号で、元の割当の
sort が残る。`SymbolModel.withTypeArgs_nil_substTypeAt` は割当を持たない記号の意味から作る）。 -/
theorem substTypeAt_any_ne :
    (SymbolModel.mk (fun _ _ _ => none) (fun _ => some .integer)).substTypeAt 0 (([] : List Ty).map Ty.erase) ≠
      (SymbolModel.mk (fun _ _ _ => none) (fun _ => some .integer)).withTypeArgs (Ty.typeArgSorts []) := by
  intro h
  have h0 := congrArg (fun ι : SymbolModel => ι.tvarSort 0) h
  have h1 : ((SymbolModel.mk (fun _ _ _ => none) (fun _ => some .integer)).substTypeAt 0
      (([] : List Ty).map Ty.erase)).tvarSort 0 = some .integer := rfl
  have h2 : ((SymbolModel.mk (fun _ _ _ => none) (fun _ => some .integer)).withTypeArgs
      (Ty.typeArgSorts [])).tvarSort 0 = none := rfl
  have h3 := h1.symm.trans (h0.trans h2)
  cases h3

end TVarExample

namespace TVarExample

/-- 欄に `retTy` を持つ構成子 `Wrap` の表。 -/
def retCons : ConName → Option ConDecl := fun c => if c = "Wrap" then some ⟨"W", 0, [retTy]⟩ else none

/-- 欄の篩に署名の型変数を残す構成子の表は、`ConsFieldsNoTVar` を満たさない（型引数 `Integer` で代入した欄の型が
`retTy` のまま残る）。 -/
theorem retCons_not_consFieldsNoTVar : ¬ ConsFieldsNoTVar retCons := by
  intro h
  have h1 := h "W" [.base .integer] "Wrap" ⟨"W", 0, [retTy]⟩
    (by unfold Ty.AllPredsNoTVar; simp [Ty.norm, Ty.normTys, Ty.PredsNoTVar, Ty.PredsNoTVarList])
    (by simp [retCons]) rfl retTy (by simp)
  rw [retTy_subst] at h1
  exact retTy_not_allPredsNoTVar h1

end TVarExample

end Benitoite.Release.Refinement
