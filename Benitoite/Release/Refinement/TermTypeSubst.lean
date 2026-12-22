import Benitoite.Release.Refinement.TermSyntax
import Benitoite.Release.Refinement.SymbolSigSubst

/-!
# 論理の項と述語の型のずらしと代入

論理の項（`Term`）と述語（`Pred`）の型変数のずらしと代入を定義する。項が型変数を持つのは記号の適用の署名
（`Term.app` の `SymbolSig`）だけなので、全ての記号の適用の署名を同じ写しで書き換える `Term.mapSigs` を定め、
ずらしと代入はその写しを署名のずらし（`SymbolSig.shiftTypes`）と代入（`SymbolSig.substTypeAt`）にしたものとする。
入れ子の適用（適用の引数の中の適用、list・map・set・data の値のスロットの中の適用、欄の参照・測度・整数の演算の中の
適用）も、外側の適用と同じく一度ずつ書き換える。値の無いスロット（`none`）はそのまま残し、項や既定値を作らない。
値の変数の番号、定数、欄の参照（`FieldRef`）、測度、述語の sort と範囲は変えない。

構文の基本の法則として、写しの合成、空の列の代入が項を変えないこと、型引数の数だけずらしてから同じ切れ目で代入すると
元に戻ること、値の置換（`termBind?`・`predBind`）との可換を示す。値の置換との可換は、置換の環境が返す項にも同じ写しを
行った形である（置換の環境の項が記号の適用を持つと、片側だけに写した等式は一般に成り立たない）。

記号の意味の下での解釈の対応（ずらしの保存と、代入の条件付きの保存）は、この層では扱わない。型の代入は、記号の適用の
引数の見方（`SortSlot.viewSort`）を変えて、引数の観測を変えることがある（`Surface/TypeSubstCounterexamples.lean`）。
-/

namespace Benitoite.Release.Refinement

mutual
  /-- 項の中の全ての記号の適用の署名を `F` で写す。 -/
  def Term.mapSigs (F : SymbolSig → SymbolSig) : Term → Term
    | .var i => .var i
    | .integer n => .integer n
    | .character c => .character c
    | .float64 b => .float64 b
    | .float32 b => .float32 b
    | .decimal c s => .decimal c s
    | .boolean b => .boolean b
    | .unitValue => .unitValue
    | .string s => .string s
    | .listValue xs => .listValue (Term.mapSigsSlots F xs)
    | .bytesValue xs => .bytesValue xs
    | .mapValue ks vs => .mapValue (Term.mapSigsSlots F ks) (Term.mapSigsSlots F vs)
    | .setValue xs => .setValue (Term.mapSigsSlots F xs)
    | .dataValue c xs => .dataValue c (Term.mapSigsSlots F xs)
    | .targetValue bs t => .targetValue bs t
    | .field r t => .field r (t.mapSigs F)
    | .measure m t => .measure m (t.mapSigs F)
    | .add a b => .add (a.mapSigs F) (b.mapSigs F)
    | .neg a => .neg (a.mapSigs F)
    | .scale c a => .scale c (a.mapSigs F)
    | .app f sig xs => .app f (F sig) (Term.mapSigsSlots F xs)
  /-- `Term.mapSigs` のスロットの列の版。値の無いスロットはそのまま残す。 -/
  def Term.mapSigsSlots (F : SymbolSig → SymbolSig) : List (Option Term) → List (Option Term)
    | [] => []
    | none :: xs => none :: Term.mapSigsSlots F xs
    | some t :: xs => some (t.mapSigs F) :: Term.mapSigsSlots F xs
end

/-- 述語の中の全ての項の記号の適用の署名を `F` で写す。 -/
def Pred.mapSigs (F : SymbolSig → SymbolSig) : Pred → Pred
  | .truth => .truth
  | .falsity => .falsity
  | .eq a b => .eq (a.mapSigs F) (b.mapSigs F)
  | .le a b => .le (a.mapSigs F) (b.mapSigs F)
  | .lt a b => .lt (a.mapSigs F) (b.mapSigs F)
  | .compare s o a b => .compare s o (a.mapSigs F) (b.mapSigs F)
  | .floatClass w c a => .floatClass w c (a.mapSigs F)
  | .decimalRepresented a => .decimalRepresented (a.mapSigs F)
  | .charactersIn a l h => .charactersIn (a.mapSigs F) l h
  | .member k a r => .member k (a.mapSigs F) r
  | .constructorIs a c => .constructorIs (a.mapSigs F) c
  | .obsEq s a b => .obsEq s (a.mapSigs F) (b.mapSigs F)
  | .and p q => .and (p.mapSigs F) (q.mapSigs F)
  | .or p q => .or (p.mapSigs F) (q.mapSigs F)
  | .not p => .not (p.mapSigs F)

/-- 項の型変数のずらし。番号 `i < c` はそのまま、`c ≤ i` は `k` だけ増やす。 -/
def Term.shiftTypes (k c : Nat) (t : Term) : Term := t.mapSigs (SymbolSig.shiftTypes k c)
/-- 項の型変数に、番号 `c` から先の型引数 `ts` を代入する（境界の規則は `SymbolSig.substTypeAt` と同じ）。 -/
def Term.substTypeAt (c : Nat) (ts : List ErasedTy) (t : Term) : Term := t.mapSigs (SymbolSig.substTypeAt c ts)
/-- 述語の型変数のずらし。 -/
def Pred.shiftTypes (k c : Nat) (p : Pred) : Pred := p.mapSigs (SymbolSig.shiftTypes k c)
/-- 述語の型変数への代入。 -/
def Pred.substTypeAt (c : Nat) (ts : List ErasedTy) (p : Pred) : Pred := p.mapSigs (SymbolSig.substTypeAt c ts)

/-! ## 写しの合成と恒等 -/

/-- スロットの列の写しは、各スロットの項を写した列である。 -/
theorem Term.mapSigsSlots_eq_map (F : SymbolSig → SymbolSig) :
    (xs : List (Option Term)) → Term.mapSigsSlots F xs = xs.map (Option.map (Term.mapSigs F))
  | [] => rfl
  | none :: xs => by rw [Term.mapSigsSlots, Term.mapSigsSlots_eq_map F xs]; rfl
  | some t :: xs => by rw [Term.mapSigsSlots, Term.mapSigsSlots_eq_map F xs]; rfl

mutual
  /-- 二つの写しを続けて行うことは、合成した写しを一度行うことと同じである。 -/
  theorem Term.mapSigs_comp (F G : SymbolSig → SymbolSig) :
      (t : Term) → (t.mapSigs G).mapSigs F = t.mapSigs (fun sig => F (G sig))
    | .var _ | .integer _ | .character _ | .float64 _ | .float32 _ | .decimal _ _ | .boolean _ | .unitValue
    | .string _ | .bytesValue _ | .targetValue _ _ => rfl
    | .listValue xs => by simp only [Term.mapSigs, Term.mapSigsSlots_comp F G xs]
    | .mapValue ks vs => by simp only [Term.mapSigs, Term.mapSigsSlots_comp F G ks, Term.mapSigsSlots_comp F G vs]
    | .setValue xs => by simp only [Term.mapSigs, Term.mapSigsSlots_comp F G xs]
    | .dataValue _ xs => by simp only [Term.mapSigs, Term.mapSigsSlots_comp F G xs]
    | .field _ a => by simp only [Term.mapSigs, Term.mapSigs_comp F G a]
    | .measure _ a => by simp only [Term.mapSigs, Term.mapSigs_comp F G a]
    | .add a b => by simp only [Term.mapSigs, Term.mapSigs_comp F G a, Term.mapSigs_comp F G b]
    | .neg a => by simp only [Term.mapSigs, Term.mapSigs_comp F G a]
    | .scale _ a => by simp only [Term.mapSigs, Term.mapSigs_comp F G a]
    | .app _ _ xs => by simp only [Term.mapSigs, Term.mapSigsSlots_comp F G xs]
  /-- `Term.mapSigs_comp` のスロットの列の版。 -/
  theorem Term.mapSigsSlots_comp (F G : SymbolSig → SymbolSig) :
      (xs : List (Option Term)) →
        Term.mapSigsSlots F (Term.mapSigsSlots G xs) = Term.mapSigsSlots (fun sig => F (G sig)) xs
    | [] => rfl
    | none :: xs => by simp only [Term.mapSigsSlots, Term.mapSigsSlots_comp F G xs]
    | some t :: xs => by simp only [Term.mapSigsSlots, Term.mapSigs_comp F G t, Term.mapSigsSlots_comp F G xs]
end

mutual
  /-- 全ての署名を変えない写しは、項を変えない。 -/
  theorem Term.mapSigs_eq_self {F : SymbolSig → SymbolSig} (hF : ∀ sig, F sig = sig) :
      (t : Term) → t.mapSigs F = t
    | .var _ | .integer _ | .character _ | .float64 _ | .float32 _ | .decimal _ _ | .boolean _ | .unitValue
    | .string _ | .bytesValue _ | .targetValue _ _ => rfl
    | .listValue xs => by simp only [Term.mapSigs, Term.mapSigsSlots_eq_self hF xs]
    | .mapValue ks vs => by simp only [Term.mapSigs, Term.mapSigsSlots_eq_self hF ks, Term.mapSigsSlots_eq_self hF vs]
    | .setValue xs => by simp only [Term.mapSigs, Term.mapSigsSlots_eq_self hF xs]
    | .dataValue _ xs => by simp only [Term.mapSigs, Term.mapSigsSlots_eq_self hF xs]
    | .field _ a => by simp only [Term.mapSigs, Term.mapSigs_eq_self hF a]
    | .measure _ a => by simp only [Term.mapSigs, Term.mapSigs_eq_self hF a]
    | .add a b => by simp only [Term.mapSigs, Term.mapSigs_eq_self hF a, Term.mapSigs_eq_self hF b]
    | .neg a => by simp only [Term.mapSigs, Term.mapSigs_eq_self hF a]
    | .scale _ a => by simp only [Term.mapSigs, Term.mapSigs_eq_self hF a]
    | .app _ sig xs => by simp only [Term.mapSigs, hF sig, Term.mapSigsSlots_eq_self hF xs]
  /-- `Term.mapSigs_eq_self` のスロットの列の版。 -/
  theorem Term.mapSigsSlots_eq_self {F : SymbolSig → SymbolSig} (hF : ∀ sig, F sig = sig) :
      (xs : List (Option Term)) → Term.mapSigsSlots F xs = xs
    | [] => rfl
    | none :: xs => by simp only [Term.mapSigsSlots, Term.mapSigsSlots_eq_self hF xs]
    | some t :: xs => by simp only [Term.mapSigsSlots, Term.mapSigs_eq_self hF t, Term.mapSigsSlots_eq_self hF xs]
end

theorem Pred.mapSigs_comp (F G : SymbolSig → SymbolSig) :
    (p : Pred) → (p.mapSigs G).mapSigs F = p.mapSigs (fun sig => F (G sig))
  | .truth | .falsity => rfl
  | .eq a b | .le a b | .lt a b | .compare _ _ a b | .obsEq _ a b => by
      simp only [Pred.mapSigs, Term.mapSigs_comp F G a, Term.mapSigs_comp F G b]
  | .floatClass _ _ a | .decimalRepresented a | .charactersIn a _ _ | .member _ a _ | .constructorIs a _ => by
      simp only [Pred.mapSigs, Term.mapSigs_comp F G a]
  | .and p q | .or p q => by simp only [Pred.mapSigs, Pred.mapSigs_comp F G p, Pred.mapSigs_comp F G q]
  | .not p => by simp only [Pred.mapSigs, Pred.mapSigs_comp F G p]

theorem Pred.mapSigs_eq_self {F : SymbolSig → SymbolSig} (hF : ∀ sig, F sig = sig) :
    (p : Pred) → p.mapSigs F = p
  | .truth | .falsity => rfl
  | .eq a b | .le a b | .lt a b | .compare _ _ a b | .obsEq _ a b => by
      simp only [Pred.mapSigs, Term.mapSigs_eq_self hF a, Term.mapSigs_eq_self hF b]
  | .floatClass _ _ a | .decimalRepresented a | .charactersIn a _ _ | .member _ a _ | .constructorIs a _ => by
      simp only [Pred.mapSigs, Term.mapSigs_eq_self hF a]
  | .and p q | .or p q => by simp only [Pred.mapSigs, Pred.mapSigs_eq_self hF p, Pred.mapSigs_eq_self hF q]
  | .not p => by simp only [Pred.mapSigs, Pred.mapSigs_eq_self hF p]

/-! ## 空の代入と、ずらしの取消し -/

/-- 空の列の代入は、項を変えない。 -/
theorem Term.substTypeAt_nil (c : Nat) (t : Term) : t.substTypeAt c [] = t :=
  Term.mapSigs_eq_self (SymbolSig.substTypeAt_nil c) t

/-- 番号 `c` から先を `ts.length` だけずらした項に、同じ切れ目から `ts` を代入すると、元の項に戻る。 -/
theorem Term.substTypeAt_shiftTypes (c : Nat) (ts : List ErasedTy) (t : Term) :
    (t.shiftTypes ts.length c).substTypeAt c ts = t := by
  unfold Term.substTypeAt Term.shiftTypes
  rw [Term.mapSigs_comp]
  exact Term.mapSigs_eq_self (SymbolSig.substTypeAt_shiftTypes c ts) t

/-- 零のずらしは、項を変えない。 -/
theorem Term.shiftTypes_zero (c : Nat) (t : Term) : t.shiftTypes 0 c = t := by
  refine Term.mapSigs_eq_self (fun sig => ?_) t
  obtain ⟨a, r, rd, ta⟩ := sig
  simp only [SymbolSig.shiftTypes, SymbolSig.mk.injEq]
  have hs : ∀ s : SortSlot, s.shiftTypes 0 c = s := fun s => by
    cases s <;> simp [SortSlot.shiftTypes, SortSlot.mapTVar]
  have hm : SortSlot.shiftTypes 0 c = id := funext hs
  refine ⟨by rw [hm, List.map_id], hs r, ?_, by rw [hm, List.map_id]⟩
  cases rd with
  | none => rfl
  | some p => obtain ⟨d, as⟩ := p; simp [ErasedTyList.shiftTypes_zero]

/-- 空の列の代入は、述語を変えない。 -/
theorem Pred.substTypeAt_nil (c : Nat) (p : Pred) : p.substTypeAt c [] = p :=
  Pred.mapSigs_eq_self (SymbolSig.substTypeAt_nil c) p

/-- 述語のずらしの取消し。 -/
theorem Pred.substTypeAt_shiftTypes (c : Nat) (ts : List ErasedTy) (p : Pred) :
    (p.shiftTypes ts.length c).substTypeAt c ts = p := by
  unfold Pred.substTypeAt Pred.shiftTypes
  rw [Pred.mapSigs_comp]
  exact Pred.mapSigs_eq_self (SymbolSig.substTypeAt_shiftTypes c ts) p

/-! ## 値の置換との可換 -/

/-- 置換の環境の各項に写しを行った環境。 -/
def ObservationEnv.mapSigs (F : SymbolSig → SymbolSig) (ν : ObservationEnv) : ObservationEnv :=
  fun i => (ν i).map (Term.mapSigs F)

private theorem getD_integer_mapSigs (F : SymbolSig → SymbolSig) (o : Option Term) :
    (o.map (Term.mapSigs F)).getD (.integer 0) = (o.getD (.integer 0)).mapSigs F := by
  cases o <;> rfl

mutual
  /-- 値の置換と写しの可換: 写した項を、写した環境で置換することは、置換の結果を写すことと同じである。 -/
  theorem Term.bind_mapSigs (F : SymbolSig → SymbolSig) (ν : ObservationEnv) :
      (t : Term) → termBind? (ν.mapSigs F) (t.mapSigs F) = (termBind? ν t).map (Term.mapSigs F)
    | .var _ => rfl
    | .integer _ | .character _ | .float64 _ | .float32 _ | .decimal _ _ | .boolean _ | .unitValue
    | .string _ | .bytesValue _ | .targetValue _ _ => rfl
    | .listValue xs => by
        simp only [Term.mapSigs, termBind?, Option.map_some]
        rw [Term.bindSlots_mapSigs F ν xs, Term.mapSigsSlots_eq_map]
    | .mapValue ks vs => by
        simp only [Term.mapSigs, termBind?, Option.map_some]
        rw [Term.bindSlots_mapSigs F ν ks, Term.bindSlots_mapSigs F ν vs, Term.mapSigsSlots_eq_map F (bindSlots ν ks),
          Term.mapSigsSlots_eq_map F (bindSlots ν vs)]
    | .setValue xs => by
        simp only [Term.mapSigs, termBind?, Option.map_some]
        rw [Term.bindSlots_mapSigs F ν xs, Term.mapSigsSlots_eq_map]
    | .dataValue _ xs => by
        simp only [Term.mapSigs, termBind?, Option.map_some]
        rw [Term.bindSlots_mapSigs F ν xs, Term.mapSigsSlots_eq_map]
    | .field _ a => by
        simp only [Term.mapSigs, termBind?, Term.bind_mapSigs F ν a, getD_integer_mapSigs, Option.map_some]
    | .measure _ a => by
        simp only [Term.mapSigs, termBind?, Term.bind_mapSigs F ν a, getD_integer_mapSigs, Option.map_some]
    | .add a b => by
        simp only [Term.mapSigs, termBind?, Term.bind_mapSigs F ν a, Term.bind_mapSigs F ν b,
          getD_integer_mapSigs, Option.map_some]
    | .neg a => by
        simp only [Term.mapSigs, termBind?, Term.bind_mapSigs F ν a, getD_integer_mapSigs, Option.map_some]
    | .scale _ a => by
        simp only [Term.mapSigs, termBind?, Term.bind_mapSigs F ν a, getD_integer_mapSigs, Option.map_some]
    | .app _ _ xs => by
        simp only [Term.mapSigs, termBind?, Option.map_some]
        rw [Term.bindSlots_mapSigs F ν xs, Term.mapSigsSlots_eq_map]
  /-- `Term.bind_mapSigs` のスロットの列の版。 -/
  theorem Term.bindSlots_mapSigs (F : SymbolSig → SymbolSig) (ν : ObservationEnv) :
      (xs : List (Option Term)) →
        bindSlots (ν.mapSigs F) (Term.mapSigsSlots F xs) = (bindSlots ν xs).map (Option.map (Term.mapSigs F))
    | [] => rfl
    | none :: xs => by
        simp only [Term.mapSigsSlots, bindSlots, slotBind, Term.bindSlots_mapSigs F ν xs, List.map_cons,
          Option.map_none]
    | some t :: xs => by
        simp only [Term.mapSigsSlots, bindSlots, slotBind, Term.bind_mapSigs F ν t,
          Term.bindSlots_mapSigs F ν xs, List.map_cons]
end

/-- 値の置換と写しの可換（値の無い結果を `.integer 0` に読む `termBind` の版）。 -/
theorem Term.termBind_mapSigs (F : SymbolSig → SymbolSig) (ν : ObservationEnv) (t : Term) :
    termBind (ν.mapSigs F) (t.mapSigs F) = (termBind ν t).mapSigs F := by
  unfold termBind
  rw [Term.bind_mapSigs]
  exact getD_integer_mapSigs F _

/-- 述語の値の置換と写しの可換。 -/
theorem Pred.predBind_mapSigs (F : SymbolSig → SymbolSig) (ν : ObservationEnv) :
    (p : Pred) → predBind (ν.mapSigs F) (p.mapSigs F) = (predBind ν p).mapSigs F
  | .truth | .falsity => rfl
  | .eq a b | .le a b | .lt a b | .compare _ _ a b | .obsEq _ a b => by
      simp only [Pred.mapSigs, predBind, Term.termBind_mapSigs]
  | .floatClass _ _ a | .decimalRepresented a | .charactersIn a _ _ | .member _ a _ | .constructorIs a _ => by
      simp only [Pred.mapSigs, predBind, Term.termBind_mapSigs]
  | .and p q | .or p q => by
      simp only [Pred.mapSigs, predBind, Pred.predBind_mapSigs F ν p, Pred.predBind_mapSigs F ν q]
  | .not p => by simp only [Pred.mapSigs, predBind, Pred.predBind_mapSigs F ν p]

/-- 値の置換と型の代入の可換（置換の環境の項にも同じ代入を行う）。 -/
theorem Pred.predBind_substTypeAt (c : Nat) (ts : List ErasedTy) (ν : ObservationEnv) (p : Pred) :
    predBind (ν.mapSigs (SymbolSig.substTypeAt c ts)) (p.substTypeAt c ts) = (predBind ν p).substTypeAt c ts :=
  Pred.predBind_mapSigs _ ν p

/-- 値の置換と型のずらしの可換（置換の環境の項にも同じずらしを行う）。 -/
theorem Pred.predBind_shiftTypes (k c : Nat) (ν : ObservationEnv) (p : Pred) :
    predBind (ν.mapSigs (SymbolSig.shiftTypes k c)) (p.shiftTypes k c) = (predBind ν p).shiftTypes k c :=
  Pred.predBind_mapSigs _ ν p

end Benitoite.Release.Refinement
