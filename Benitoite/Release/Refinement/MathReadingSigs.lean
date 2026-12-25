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
  同じである（`Pred.interpret_substTypeAt_of`。割当の切替は `SortSlot.resolve_substTypeAt`）。
- 署名の結果の位置と型引数の位置に型変数を持たない項と述語（`Term.AllSigs SymbolSig.NoTVar`）の解釈は、適用の関数が
  同じなら型変数の割当に依らない（`Term.interpret_tvarIrrel`・`Pred.interpret_tvarIrrel`）。割当で署名の型変数を閉じる
  写し（`SymbolSig.closeWith`）が `SigMapAgrees` を満たすことから、`Term.interpret_mapSigs` の相互の再帰を使って示す。
- 型の側は、篩の述語が型変数を持たない型の族（`SigsClosedFamily`。data の欄の型と要素の型で閉じる）について、
  数学の意味が割当に依らないことを、`MathMeaning` の相互の帰納法で示す（`MathMeaning.tvarIrrel`）。
- 入れ子の呼出しの結果を、内の割当（型引数の sort の列）から外の記号の意味の読みへ移す（`ScopeHoldsAt.nested_general`）。
  閉じた型引数で具体化してから読む形（多相の本体の照会を閉じた型引数で具体化した照会として読む）で使う。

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

end Benitoite.Release.Refinement
