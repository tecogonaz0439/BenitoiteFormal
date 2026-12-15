import Benitoite.Release.Refinement.FiniteSupport
import Benitoite.Release.Order.FiniteAtoms

/-! 有限支持付きの生の構造比較。型全域の決定可能等号ではない。 -/
namespace Benitoite.Release.Refinement
open Order

private def labelTag : Label → Nat
  | .rank _ => 0 | .nat _ => 1 | .text _ => 2 | .texts _ => 3 | .atoms _ => 4

private def scalarLabelCompare : Label → Label → Ordering
  | .rank a, .rank b | .nat a, .nat b => compare a b
  | .text a, .text b => stringCompare a b
  | .texts a, .texts b => List.compareLex stringCompare a b
  | a, b => compare (labelTag a) (labelTag b)

private def scalarLabel : Label → Prop
  | .atoms _ => False | _ => True

mutual
  private def scalarTree : Tree Label → Prop
    | .node a as => scalarLabel a ∧ scalarTrees as
  private def scalarTrees : List (Tree Label) → Prop
    | [] => True
    | a :: as => scalarTree a ∧ scalarTrees as
end

private theorem scalar_label_compare {a b : Label} (ha : scalarLabel a) (hb : scalarLabel b) :
    scalarLabelCompare a b = labelCompare a b := by
  cases a <;> cases b <;> first | contradiction | rfl

mutual
  private theorem scalar_tree_compare (a b : Tree Label) (ha : scalarTree a) (hb : scalarTree b) :
      treeCompare scalarLabelCompare a b = treeCompare labelCompare a b := by
    cases a; cases b
    simp only [treeCompare, scalar_label_compare ha.1 hb.1, scalar_trees_compare _ _ ha.2 hb.2]
  private theorem scalar_trees_compare (as bs : List (Tree Label))
      (ha : scalarTrees as) (hb : scalarTrees bs) :
      treesCompare scalarLabelCompare as bs = treesCompare labelCompare as bs := by
    cases as <;> cases bs <;> first | rfl | skip
    simp only [treesCompare, scalar_tree_compare _ _ ha.1 hb.1, scalar_trees_compare _ _ ha.2 hb.2]
end

mutual
  private theorem termTree_scalar (t : Term) : scalarTree (termTree t) := by
    cases t <;> simp only [termTree, scalarTree, scalarTrees, scalarLabel,
      termTree_scalar, slotTrees_scalar, and_self]
  private theorem slotTree_scalar (t : Option Term) : scalarTree (slotTree t) := by
    cases t <;> simp only [slotTree, scalarTree, scalarTrees, scalarLabel, termTree_scalar, and_self]
  private theorem slotTrees_scalar (ts : List (Option Term)) : scalarTrees (slotTrees ts) := by
    cases ts <;> simp only [slotTrees, scalarTrees, slotTree_scalar, slotTrees_scalar, and_self]
end

private theorem predTree_scalar (p : Pred) : scalarTree (predTree p) := by
  cases p <;> simp only [predTree, scalarTree, scalarTrees, scalarLabel,
    termTree_scalar, predTree_scalar, and_self]
  all_goals (split <;> simp [scalarTrees, scalarTree, scalarLabel])

private def predCompare (a b : Pred) : Ordering :=
  treeCompare scalarLabelCompare (predTree a) (predTree b)

private theorem predCompare_eq (a b : Pred) :
    predCompare a b = treeCompare labelCompare (predTree a) (predTree b) :=
  scalar_tree_compare _ _ (predTree_scalar a) (predTree_scalar b)

private def conCompare (a b : TyCon) : Ordering :=
  treeCompare scalarLabelCompare a.toTree b.toTree

private theorem conCompare_eq (a b : TyCon) :
    conCompare a b = treeCompare labelCompare a.toTree b.toTree := by
  apply scalar_tree_compare
  · cases a <;> simp [TyCon.toTree, scalarTree, scalarTrees, scalarLabel]
  · cases b <;> simp [TyCon.toTree, scalarTree, scalarTrees, scalarLabel]

private def typeRank : Ty → Nat
  | .base _ => 0
  | .opaque _ _ => 1
  | .data _ _ => 2
  | .list _ => 3
  | .fn _ _ _ _ => 4
  | .tvar _ => 5
  | .reference _ => 6
  | .lazy _ => 7
  | .cont _ _ _ => 8
  | .map _ _ => 9
  | .set _ => 10
  | .bytes => 11
  | .dict _ _ => 12
  | .tapp _ _ => 13
  | .ctor _ => 14
  | .refined _ _ => 15
  | .dependentFn _ => 16
  | .external _ _ => 17
  | .scoped _ _ _ => 18
  | .pathBases => 19
  | .scopePattern _ => 20

/-- 実行側は候補上の所属だけを調べ、旧rhoの符号順を保つ。 -/
def finiteEncodeAtoms (s : List Atom) (f : Atom → Bool) : Benitoite.Release.Atom → Bool := fun old =>
  s.any (fun a => decide (old = Benitoite.Release.Atom.rho a.code) && f a)

private def finiteAtomsCompare (s : List Atom) (f g : Atom → Bool) : Ordering :=
  Benitoite.Release.atomsCompareWith (s.map (fun a => .rho a.code))
    (finiteEncodeAtoms s f) (finiteEncodeAtoms s g)

mutual
  /-- 型の組へ再帰し、効果原子は有限候補上の所属だけで比較する。 -/
  def tyCompareWith (s : List Atom) : Ty → Ty → Ordering
    | .base a, .base b => compare a.rank b.rank
    | .opaque a r, .opaque b r2 => (stringCompare a b).then (compare r.code r2.code)
    | .data d as, .data e bs => (stringCompare d e).then (tysCompareWith s as bs)
    | .list a, .list b => tyCompareWith s a b
    | .fn ns as a e, .fn ms bs b f =>
        (List.compareLex stringCompare ns ms).then
          ((tysCompareWith s as bs).then ((tyCompareWith s a b).then (effCompareWith s e f)))
    | .tvar i, .tvar j => compare i j
    | .reference a, .reference b => tyCompareWith s a b
    | .lazy a, .lazy b => tyCompareWith s a b
    | .cont a b e, .cont c d f =>
        (tyCompareWith s a c).then ((tyCompareWith s b d).then (effCompareWith s e f))
    | .map a b, .map c d => (tyCompareWith s a c).then (tyCompareWith s b d)
    | .set a, .set b => tyCompareWith s a b
    | .bytes, .bytes => .eq
    | .dict cl a, .dict dl b => (stringCompare cl dl).then (tyCompareWith s a b)
    | .tapp i as, .tapp j bs => (compare i j).then (tysCompareWith s as bs)
    | .ctor a, .ctor b => conCompare a b
    | .refined a p, .refined b q => (tyCompareWith s a b).then (predCompare p q)
    | .dependentFn a, .dependentFn b => telCompareWith s a b
    | .external i as, .external j bs => (compare (code i) (code j)).then (tysCompareWith s as bs)
    | .scoped o k ix, .scoped p l jx =>
        (stringCompare o p).then ((compare (code k) (code l)).then (compare ix.code jx.code))
    | .pathBases, .pathBases => .eq
    | .scopePattern k, .scopePattern l => compare (code k) (code l)
    | a, b => compare (typeRank a) (typeRank b)

  termination_by structural a _ => a

  /-- 効果は名前・行の関数、Fail 列の順で比較する。 -/
  def effCompareWith (s : List Atom) : Eff → Eff → Ordering
    | .mk a fs, .mk b gs => (finiteAtomsCompare s a b).then (tysCompareWith s fs gs)

  termination_by structural a _ => a

  /-- 型列の辞書式比較。空列では型の比較を呼ばない。 -/
  def tysCompareWith (s : List Atom) : List Ty → List Ty → Ordering
    | [], [] => .eq
    | [], _ :: _ => .lt
    | _ :: _, [] => .gt
    | a :: as, b :: bs => (tyCompareWith s a b).then (tysCompareWith s as bs)
  termination_by structural a _ => a

  def telCompareWith (s : List Atom) : Tel → Tel → Ordering
    | .done r e, .done t f => (tyCompareWith s r t).then (effCompareWith s e f)
    | .param n a t, .param m b u =>
        (stringCompare n m).then ((tyCompareWith s a b).then (telCompareWith s t u))
    | .done _ _, .param _ _ _ => .lt
    | .param _ _ _, .done _ _ => .gt
  termination_by structural a _ => a
end

theorem finiteEncodeAtoms_eq (s : List Atom) (f : Atom → Bool)
    (hf : ∀ a, f a = true → a ∈ s) : finiteEncodeAtoms s f = encodeAtoms f := by
  funext old
  cases old with
  | name l ix => simp [finiteEncodeAtoms, encodeAtoms]
  | rho n =>
    by_cases h : ∃ a : Atom, a.code = n
    · obtain ⟨a, rfl⟩ := h
      rw [encodeAtoms_at]
      cases hfa : f a with
      | true => simp [finiteEncodeAtoms]; exact ⟨a, hf a hfa, rfl, hfa⟩
      | false =>
        simp [finiteEncodeAtoms]
        intro b _ hc
        have := Atom.code_injective hc
        subst this; simpa using hfa
    · have : encodeAtoms f (.rho n) = false := by
        classical
        simp only [encodeAtoms, h, dite_eq_right, not_false_eq_true]
      rw [this]
      simp only [finiteEncodeAtoms, List.any_eq_false]
      intro a _ 
      simp
      intro hn
      exact absurd ⟨a, hn.symm⟩ h

private theorem finiteEncodeAtoms_support (s : List Atom) (f : Atom → Bool) :
    ∀ a, finiteEncodeAtoms s f a = true → a ∈ s.map (fun a => Benitoite.Release.Atom.rho a.code) := by
  intro old h
  simp only [finiteEncodeAtoms, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨a, ha, he, _⟩ := h
  exact List.mem_map.mpr ⟨a, ha, he.symm⟩

private theorem finiteAtomsCompare_eq (s : List Atom) (f g : Atom → Bool)
    (hf : ∀ a, f a = true → a ∈ s) (hg : ∀ a, g a = true → a ∈ s) :
    finiteAtomsCompare s f g = Benitoite.Release.atomsCompare (encodeAtoms f) (encodeAtoms g) := by
  unfold finiteAtomsCompare
  rw [Benitoite.Release.atomsCompareWith_eq_compare (finiteEncodeAtoms_support s f) (finiteEncodeAtoms_support s g),
    finiteEncodeAtoms_eq s f hf, finiteEncodeAtoms_eq s g hg]

set_option maxRecDepth 4096 in
mutual
  theorem compareWith_eq_compare (s : List Atom) (a b : Ty)
      (ha : a.Support (· ∈ s)) (hb : b.Support (· ∈ s)) :
      tyCompareWith s a b = tyCompare a b := by
    cases a <;> cases b <;>
      simp_all only [tyCompareWith, tyCompare, Ty.toTree,
        treeCompare, treesCompare, labelCompare, typeRank, Ty.Support,
        compareWith_eq_compare, tysCompareWith_eq_compare, effCompareWith_eq_compare,
        telCompareWith_eq_compare, predCompare_eq, conCompare_eq]
    all_goals first | rfl | (simp only [Std.ReflCmp.compare_self, Ordering.eq_then, Ordering.then_eq] <;> rfl)
  termination_by structural a

  theorem tysCompareWith_eq_compare (s : List Atom) (as bs : List Ty)
      (ha : Ty.SupportList (· ∈ s) as) (hb : Ty.SupportList (· ∈ s) bs) :
      tysCompareWith s as bs = treesCompare labelCompare (Ty.toTrees as) (Ty.toTrees bs) := by
    cases as <;> cases bs <;>
      simp_all only [tysCompareWith, Ty.toTrees, treesCompare, Ty.SupportList,
        compareWith_eq_compare, tysCompareWith_eq_compare, tyCompare]

  termination_by structural as

  theorem effCompareWith_eq_compare (s : List Atom) (e f : Eff)
      (he : e.Support (· ∈ s)) (hf : f.Support (· ∈ s)) :
      effCompareWith s e f = treeCompare labelCompare (Eff.toTree e) (Eff.toTree f) := by
    cases e; cases f
    simp only [effCompareWith, Eff.toTree, treeCompare, labelCompare,
      finiteAtomsCompare_eq s _ _ he.1 hf.1, tysCompareWith_eq_compare s _ _ he.2 hf.2]
  termination_by structural e

  theorem telCompareWith_eq_compare (s : List Atom) (t u : Tel)
      (ht : t.Support (· ∈ s)) (hu : u.Support (· ∈ s)) :
      telCompareWith s t u = treeCompare labelCompare (Tel.toTree t) (Tel.toTree u) := by
    cases t <;> cases u <;>
      simp_all only [telCompareWith, Tel.toTree, treeCompare, treesCompare, labelCompare, Tel.Support,
        compareWith_eq_compare, effCompareWith_eq_compare, telCompareWith_eq_compare, tyCompare]
    all_goals first | rfl | (simp only [Std.ReflCmp.compare_self, Ordering.eq_then, Ordering.then_eq] <;> rfl)
  termination_by structural t
end


/-! ## 等しさだけの比較

`rawTyEq` などの等しさの検査は、順序の比較が `.eq` を返すかだけを使う。順序の比較は効果原子の最小の相違点を
原子の符号（文字列を大きな自然数に写す `Order.charListCode` を含む）で選ぶので、候補列の長さの二乗の回数だけ符号を
求める。等しさだけなら、候補の全てで所属が一致するかを調べれば足りる。次の関数は順序の比較と同じ形で辿り、
効果原子だけを候補上の所属の一致で比べる。旧の比較と同じ真偽を返すことは `tyEqWith_eq_compare` などで示す。 -/

/-- 有限候補の全てで所属が一致するか。原子の符号を求めない。 -/
def finiteAtomsEq (s : List Atom) (f g : Atom → Bool) : Bool := s.all fun a => f a == g a

private theorem atomsCompareWith_eq_eq {L : List Benitoite.Release.Atom} {F G : Benitoite.Release.Atom → Bool} :
    Benitoite.Release.atomsCompareWith L F G = .eq ↔ ∀ x ∈ L, F x = G x := by
  have hs := Benitoite.Release.firstDifference_spec L F G
  unfold Benitoite.Release.atomsCompareWith
  cases hd : Benitoite.Release.firstDifference L F G with
  | none =>
    simp only [hd] at hs
    exact iff_of_true rfl hs
  | some a =>
    simp only [hd] at hs
    obtain ⟨ha, hne, _⟩ := hs
    refine iff_of_false ?_ (fun h => hne (h a ha))
    show compare (F a) (G a) ≠ .eq
    cases hF : F a <;> cases hG : G a
    all_goals first | exact absurd (hF.trans hG.symm) hne | decide

private theorem finiteEncodeAtoms_at {s : List Atom} {f : Atom → Bool} {a : Atom} (ha : a ∈ s) :
    finiteEncodeAtoms s f (.rho a.code) = f a := by
  cases hfa : f a with
  | true => simp [finiteEncodeAtoms]; exact ⟨a, ha, rfl, hfa⟩
  | false =>
    simp [finiteEncodeAtoms]
    intro b _ hc
    have := Atom.code_injective hc
    subst this; simpa using hfa

/-- 候補上の所属の一致は、順序の比較が `.eq` を返すことと同じである。 -/
private theorem finiteAtomsEq_iff (s : List Atom) (f g : Atom → Bool) :
    finiteAtomsEq s f g = true ↔ finiteAtomsCompare s f g = .eq := by
  unfold finiteAtomsEq finiteAtomsCompare
  rw [atomsCompareWith_eq_eq, List.all_eq_true, List.forall_mem_map]
  constructor
  · intro h a ha
    rw [finiteEncodeAtoms_at ha, finiteEncodeAtoms_at ha]
    exact eq_of_beq (h a ha)
  · intro h a ha
    have he := h a ha
    rw [finiteEncodeAtoms_at ha, finiteEncodeAtoms_at ha] at he
    exact beq_iff_eq.mpr he

mutual
  /-- `tyCompareWith` が `.eq` を返すかを判定する（`tyEqWith_eq_compare`）。効果原子は `finiteAtomsEq` で比べる。 -/
  def tyEqWith (s : List Atom) : Ty → Ty → Bool
    | .base a, .base b => decide (compare a.rank b.rank = .eq)
    | .opaque a r, .opaque b r2 => decide (stringCompare a b = .eq) && decide (compare r.code r2.code = .eq)
    | .data d as, .data e bs => decide (stringCompare d e = .eq) && tysEqWith s as bs
    | .list a, .list b => tyEqWith s a b
    | .fn ns as a e, .fn ms bs b f =>
        decide (List.compareLex stringCompare ns ms = .eq) &&
          (tysEqWith s as bs && (tyEqWith s a b && effEqWith s e f))
    | .tvar i, .tvar j => decide (compare i j = .eq)
    | .reference a, .reference b => tyEqWith s a b
    | .lazy a, .lazy b => tyEqWith s a b
    | .cont a b e, .cont c d f => tyEqWith s a c && (tyEqWith s b d && effEqWith s e f)
    | .map a b, .map c d => tyEqWith s a c && tyEqWith s b d
    | .set a, .set b => tyEqWith s a b
    | .bytes, .bytes => true
    | .dict cl a, .dict dl b => decide (stringCompare cl dl = .eq) && tyEqWith s a b
    | .tapp i as, .tapp j bs => decide (compare i j = .eq) && tysEqWith s as bs
    | .ctor a, .ctor b => decide (conCompare a b = .eq)
    | .refined a p, .refined b q => tyEqWith s a b && decide (predCompare p q = .eq)
    | .dependentFn a, .dependentFn b => telEqWith s a b
    | .external i as, .external j bs => decide (compare (code i) (code j) = .eq) && tysEqWith s as bs
    | .scoped o k ix, .scoped p l jx =>
        decide (stringCompare o p = .eq) &&
          (decide (compare (code k) (code l) = .eq) && decide (compare ix.code jx.code = .eq))
    | .pathBases, .pathBases => true
    | .scopePattern k, .scopePattern l => decide (compare (code k) (code l) = .eq)
    | a, b => decide (compare (typeRank a) (typeRank b) = .eq)
  termination_by structural a _ => a

  /-- `effCompareWith` が `.eq` を返すかを判定する。 -/
  def effEqWith (s : List Atom) : Eff → Eff → Bool
    | .mk a fs, .mk b gs => finiteAtomsEq s a b && tysEqWith s fs gs
  termination_by structural a _ => a

  /-- `tysCompareWith` が `.eq` を返すかを判定する。 -/
  def tysEqWith (s : List Atom) : List Ty → List Ty → Bool
    | [], [] => true
    | [], _ :: _ => false
    | _ :: _, [] => false
    | a :: as, b :: bs => tyEqWith s a b && tysEqWith s as bs
  termination_by structural a _ => a

  /-- `telCompareWith` が `.eq` を返すかを判定する。 -/
  def telEqWith (s : List Atom) : Tel → Tel → Bool
    | .done r e, .done t f => tyEqWith s r t && effEqWith s e f
    | .param n a t, .param m b u =>
        decide (stringCompare n m = .eq) && (tyEqWith s a b && telEqWith s t u)
    | .done _ _, .param _ _ _ => false
    | .param _ _ _, .done _ _ => false
  termination_by structural a _ => a
end

set_option maxRecDepth 4096 in
mutual
  private theorem tyEqWith_iff (s : List Atom) (a b : Ty) :
      tyEqWith s a b = true ↔ tyCompareWith s a b = .eq := by
    cases a <;> cases b
    all_goals simp only [tyEqWith, tyCompareWith, Ordering.then_eq_eq, Bool.and_eq_true, decide_eq_true_eq,
      eq_self, iff_self]
    all_goals simp only [tyEqWith_iff, tysEqWith_iff, effEqWith_iff, telEqWith_iff]
  termination_by structural a

  private theorem effEqWith_iff (s : List Atom) (e f : Eff) :
      effEqWith s e f = true ↔ effCompareWith s e f = .eq := by
    cases e; cases f
    simp only [effEqWith, effCompareWith, Ordering.then_eq_eq, Bool.and_eq_true, finiteAtomsEq_iff]
    simp only [tysEqWith_iff]
  termination_by structural e

  private theorem tysEqWith_iff (s : List Atom) (as bs : List Ty) :
      tysEqWith s as bs = true ↔ tysCompareWith s as bs = .eq := by
    cases as <;> cases bs
    all_goals simp only [tysEqWith, tysCompareWith, Ordering.then_eq_eq, Bool.and_eq_true,
      eq_self, iff_self, reduceCtorEq, Bool.false_eq_true]
    all_goals simp only [tyEqWith_iff, tysEqWith_iff]
  termination_by structural as

  private theorem telEqWith_iff (s : List Atom) (t u : Tel) :
      telEqWith s t u = true ↔ telCompareWith s t u = .eq := by
    cases t <;> cases u
    all_goals simp only [telEqWith, telCompareWith, Ordering.then_eq_eq, Bool.and_eq_true, decide_eq_true_eq,
      iff_self, reduceCtorEq, Bool.false_eq_true]
    all_goals simp only [tyEqWith_iff, effEqWith_iff, telEqWith_iff]
  termination_by structural t
end

/-- 等しさだけの比較は、順序の比較が `.eq` を返すかと同じ真偽を返す。支持の仮定を置かない。 -/
theorem tyEqWith_eq_compare (s : List Atom) (a b : Ty) :
    tyEqWith s a b = decide (tyCompareWith s a b = .eq) :=
  Bool.eq_iff_iff.mpr ((tyEqWith_iff s a b).trans decide_eq_true_iff.symm)

theorem effEqWith_eq_compare (s : List Atom) (e f : Eff) :
    effEqWith s e f = decide (effCompareWith s e f = .eq) :=
  Bool.eq_iff_iff.mpr ((effEqWith_iff s e f).trans decide_eq_true_iff.symm)

theorem tysEqWith_eq_compare (s : List Atom) (as bs : List Ty) :
    tysEqWith s as bs = decide (tysCompareWith s as bs = .eq) :=
  Bool.eq_iff_iff.mpr ((tysEqWith_iff s as bs).trans decide_eq_true_iff.symm)

theorem telEqWith_eq_compare (s : List Atom) (t u : Tel) :
    telEqWith s t u = decide (telCompareWith s t u = .eq) :=
  Bool.eq_iff_iff.mpr ((telEqWith_iff s t u).trans decide_eq_true_iff.symm)

end Benitoite.Release.Refinement
