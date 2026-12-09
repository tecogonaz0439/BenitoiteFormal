import Benitoite.Scope.Domain

/-!
# 範囲付きの署名の形と観測の条件（採用定義）

採用した骨格のうち、署名表の範囲の位置・IO の形・観測の条件・範囲の
具体化の許容を、本番の型（`Release` の `Ty`・`Atom`・`PrimSig`・`Builtins`）に依存しない形で置く
（設計書 01-12「Syntax」）。本番の構成子と署名は、これらの定義で拡張したものである。

- 範囲の位置 `Ix`: 閉じた範囲 `fixed R` か、署名表の項目の範囲の変数 `rvar i`。格納方式の案 (i) では、
  本番の `Atom.name` と `Ty.opaque` の範囲の引数がこの型になる。旧の名前だけの原子と添字のない不透明型は
  明示の構築関数 `Ix.top` で書き、既定引数と暗黙の変換を置かない。プログラムの型に `rvar` を置かせない
  条件は型の整形式性に置く（`Ix.WF 0`。設計書 01-12「Typing rules」）。
- IO の形 `IOShape` と観測の条件 `ShapeTargets`: 計画済みの信頼条件 `io_target` の内容である（設計書 07-04「Assumptions of the formalization」）。
  信頼条件は旧の条件（`CoreAssumptions`）と対象一致の条件（`TargetAgreement`）に分ける。両者の構造体は
  本番の型の上で `Release/Assumptions.lean` が定め、`TargetAgreement` の唯一の欄 `io_target` は `ShapeTargets` を結論に持つ。
- 範囲の具体化の許容 `RangeAdmissible`: 個数・範囲の変数ごとの種類・整形式性・項目ごとの制約。
  型の整形式性（`Ix.WF`）は閉じた範囲に整形式性と正規形を求めるので、具体化した型の整形式性には、
  具体化の範囲の正規形（`Range.Canonical`）も要る。

`ShapeTargets` の形ごとの文言は次のとおりである。対象なしの形は対象を報告しない。旧 Top の形は宣言した種類の
対象だけを報告する（リダイレクト・再帰・複数の対象を含めてよい）。新しい単一の対象の形は、対象の位置の引数が
保持する同じ対象をちょうど一つ報告する。対象を隠さないことは、旧 Top の形について
「実装が作用した対象をすべて観測に含む」を信頼条件の文言として足して保つ。この完全性は対象の
健全性の証明に使わないので Lean の条件には書かず、`io_target` の信頼の対象の一覧（設計書 07-04「Assumptions of the formalization」）に載せて照合する。
署名表のデータ（エフェクトの名前の種類 `effKind`、値型の名前の種類 `valKind`、具体化の制約 `admitsR`）の正しさも
同じ一覧に加え、`Builtins.Assumptions` の欄にはしない。
-/

namespace Benitoite.Scope.Signature

open Benitoite.Scope.Domain

/-! ## 範囲の位置 -/

/-- 署名の中の範囲の位置。`fixed` は閉じた範囲、`rvar i` は表の項目の i 番目の範囲の変数である。
範囲の変数は組み込みの署名の中だけに現れ、利用者が宣言する範囲の変数ではない（設計書 01-12「Syntax」）。 -/
inductive Ix where
  | fixed (r : Range)
  | rvar (i : Nat)
  deriving DecidableEq, Repr

namespace Ix

/-- 旧の名前だけの原子と添字のない不透明型の範囲の位置（明示の Top の構築関数）。 -/
@[simp] def top : Ix := .fixed .top

/-- 範囲の変数の具体化。長さが足りないときは変数のまま残し、黙って Top に狭めない。 -/
def inst (rs : List Range) : Ix → Ix
  | .fixed r => .fixed r
  | .rvar i =>
      match rs[i]? with
      | some r => .fixed r
      | none => .rvar i

@[simp] theorem inst_nil (ix : Ix) : ix.inst [] = ix := by cases ix <;> rfl

@[simp] theorem inst_fixed (rs : List Range) (r : Range) : (Ix.fixed r).inst rs = .fixed r := rfl

@[simp] theorem inst_top (rs : List Range) : Ix.top.inst rs = Ix.top := rfl

theorem inst_rvar {rs : List Range} {i : Nat} {r : Range} (h : rs[i]? = some r) :
    (Ix.rvar i).inst rs = .fixed r := by
  simp [inst, h]

/-- 範囲の位置の整形式性（型の整形式性に置く条件。設計書 01-12「Typing rules」）。閉じた範囲は範囲の整形式性と
正規形（`Range.WF`・`Range.Canonical`）を満たし、範囲の変数は番号が n 未満である。プログラムの型は n = 0、
組み込みの署名は項目の範囲の変数の個数で検査する。 -/
def WF (n : Nat) : Ix → Prop
  | .fixed r => r.WF ∧ r.Canonical
  | .rvar i => i < n

instance (n : Nat) (ix : Ix) : Decidable (ix.WF n) := by cases ix <;> unfold WF <;> infer_instance

@[simp] theorem wf_fixed (n : Nat) (r : Range) : (Ix.fixed r).WF n ↔ r.WF ∧ r.Canonical := Iff.rfl

@[simp] theorem wf_rvar (n i : Nat) : (Ix.rvar i).WF n ↔ i < n := Iff.rfl

/-- Top の位置はどの文脈でも整形式である。 -/
@[simp] theorem top_wf (n : Nat) : Ix.top.WF n := ⟨trivial, trivial⟩

/-- 閉じた範囲の位置の整形式性は文脈の範囲の変数の個数によらない。 -/
theorem wf_fixed_iff_zero {n : Nat} {r : Range} : (Ix.fixed r).WF n ↔ (Ix.fixed r).WF 0 := Iff.rfl

/-- 範囲の変数の個数の上限を広げても整形式性は保たれる。 -/
theorem WF.mono {n m : Nat} {ix : Ix} (hn : n ≤ m) (h : ix.WF n) : ix.WF m := by
  cases ix with
  | fixed r => exact h
  | rvar i => exact Nat.lt_of_lt_of_le h hn

/-- 範囲の変数の番号の上限（範囲の変数の番号が n 未満）。閉じた範囲の整形式性と正規形は求めない。効果の名前の原子の
範囲の位置の条件（`Atom.WF`）が読む。 -/
def Bound (n : Nat) : Ix → Prop
  | .fixed _ => True
  | .rvar i => i < n

instance (n : Nat) (ix : Ix) : Decidable (ix.Bound n) := by cases ix <;> unfold Bound <;> infer_instance

@[simp] theorem bound_fixed (n : Nat) (r : Range) : (Ix.fixed r).Bound n := trivial

@[simp] theorem bound_rvar (n i : Nat) : (Ix.rvar i).Bound n ↔ i < n := Iff.rfl

/-- 整形式の位置は番号の上限を満たす。 -/
theorem WF.bound {n : Nat} {ix : Ix} (h : ix.WF n) : ix.Bound n := by
  cases ix with
  | fixed r => trivial
  | rvar i => exact h

/-- 番号の上限を満たす位置は、閉じた範囲が整形式で正規形なら整形式である。 -/
theorem Bound.wf {n : Nat} {ix : Ix} (h : ix.Bound n) (hr : ∀ r, ix = .fixed r → r.WF ∧ r.Canonical) :
    ix.WF n := by
  cases ix with
  | fixed r => exact hr r rfl
  | rvar i => exact h

/-- 範囲の変数の個数の上限を広げても番号の上限は保たれる。 -/
theorem Bound.mono {n m : Nat} {ix : Ix} (hn : n ≤ m) (h : ix.Bound n) : ix.Bound m := by
  cases ix with
  | fixed r => trivial
  | rvar i => exact Nat.lt_of_lt_of_le h hn

/-- 範囲の変数のない位置（`Bound 0`）は、どの具体化でも変わらない。 -/
theorem inst_of_bound_zero {ix : Ix} (h : ix.Bound 0) (rs : List Range) : ix.inst rs = ix := by
  cases ix with
  | fixed r => rfl
  | rvar i => exact absurd h (Nat.not_lt_zero i)

/-- 個数の足りる具体化の後は、範囲の変数が残らない。 -/
theorem inst_bound_zero {n : Nat} {ix : Ix} (h : ix.Bound n) {rs : List Range} (hn : n ≤ rs.length) :
    (ix.inst rs).Bound 0 := by
  cases ix with
  | fixed r => trivial
  | rvar i =>
    have hi : i < rs.length := Nat.lt_of_lt_of_le h hn
    simp [inst, List.getElem?_eq_getElem hi, Bound]

/-- 範囲の変数のない位置（`WF 0`）は、どの具体化でも変わらない。 -/
theorem inst_of_wf_zero {ix : Ix} (h : ix.WF 0) (rs : List Range) : ix.inst rs = ix := by
  cases ix with
  | fixed r => rfl
  | rvar i => exact absurd h (Nat.not_lt_zero i)

/-- 個数の足りる、整形式で正規形の範囲の具体化の後は、範囲の変数が残らず、閉じた範囲は整形式である。 -/
theorem inst_wf_zero {n : Nat} {ix : Ix} (h : ix.WF n) {rs : List Range} (hn : n ≤ rs.length)
    (hrs : ∀ r ∈ rs, r.WF ∧ r.Canonical) :
    (ix.inst rs).WF 0 := by
  cases ix with
  | fixed r => exact h
  | rvar i =>
    have hi : i < rs.length := Nat.lt_of_lt_of_le h hn
    simp only [inst, List.getElem?_eq_getElem hi, WF]
    exact hrs _ (List.getElem_mem hi)

end Ix

/-! ## IO の形と観測の条件 -/

/-- IO の形（設計書 07-04「Assumptions of the formalization」）。`untargeted` は旧の対象なし（Console など）、`topTargeted k` は旧の対象あり
（種類 k の Top）、`single k pos` は新しい単一の対象（引数の位置 pos が種類 k の範囲付きの値型）。 -/
inductive IOShape where
  | untargeted
  | topTargeted (k : Kind)
  | single (k : Kind) (pos : Nat)
  deriving DecidableEq, Repr

/-- 形ごとの観測の対象の条件（`io_target` の内容）。`target?` は引数の値が保持する検査済みの対象を取り出す。
値の表現（本番の `Val` かモデルの値）によらない。 -/
def ShapeTargets {V : Type} (target? : V → Option Target) : IOShape → List V → List Target → Prop
  | .untargeted, _, obs => obs = []
  | .topTargeted k, _, obs => ∀ t ∈ obs, t.kind = k
  | .single _ p, ws, obs => ∃ t, (ws[p]?).bind target? = some t ∧ obs = [t]

namespace ShapeTargets

variable {V : Type} {target? : V → Option Target} {ws : List V} {obs : List Target}

theorem untargeted_nil (h : ShapeTargets target? .untargeted ws obs) : obs = [] := h

/-- 旧 Top の形の観測は、種類 k の名前のもとで Top に所属する。種類の違う対象は許さない。 -/
theorem topTargeted_memK {k : Kind} (h : ShapeTargets target? (.topTargeted k) ws obs) :
    ∀ t ∈ obs, Range.top.MemK k t :=
  fun t ht => (Range.memK_top_iff k t).mpr (h t ht)

/-- 単一の対象の形の観測は、対象の位置の引数が保持する対象一つである。 -/
theorem single_eq {k : Kind} {p : Nat} (h : ShapeTargets target? (.single k p) ws obs) :
    ∃ t, (ws[p]?).bind target? = some t ∧ obs = [t] := h

/-- 単一の対象の形: 対象の位置の引数の所属（値の型付けが与える）から、観測の所属が出る。 -/
theorem single_memK {k : Kind} {p : Nat} {R : Range} (h : ShapeTargets target? (.single k p) ws obs)
    (hin : ∀ t, (ws[p]?).bind target? = some t → R.MemK k t) : ∀ t ∈ obs, R.MemK k t := by
  obtain ⟨t, ht, rfl⟩ := h
  intro t' ht'
  rw [List.mem_singleton] at ht'
  rw [ht']
  exact hin t ht

end ShapeTargets

/-! ## 範囲の具体化の許容 -/

/-- 範囲の具体化の許容。範囲の変数ごとの種類 `ks` に置けること（個数の一致を含む）、
整形式性、項目ごとの制約 `admits`（型引数の `admits` に当たる。明示拡大の被覆などを置く）。 -/
def RangeAdmissible (ks : List Kind) (admits : List Range → Prop) (rs : List Range) : Prop :=
  Range.FitsKinds rs ks ∧ (∀ r ∈ rs, r.WF) ∧ admits rs

namespace RangeAdmissible

variable {ks : List Kind} {admits : List Range → Prop} {rs : List Range}

theorem length (h : RangeAdmissible ks admits rs) : rs.length = ks.length := h.1.length

theorem wf (h : RangeAdmissible ks admits rs) : ∀ r ∈ rs, r.WF := h.2.1

theorem admits_of (h : RangeAdmissible ks admits rs) : admits rs := h.2.2

theorem fits {i : Nat} {r : Range} {k : Kind} (h : RangeAdmissible ks admits rs) (hr : rs[i]? = some r)
    (hk : ks[i]? = some k) : r.FitsKind k := h.1.getElem? hr hk

/-- 範囲の変数のない項目の許容は、空の具体化と項目の制約だけである。 -/
theorem nil_iff : RangeAdmissible [] admits rs ↔ rs = [] ∧ admits [] := by
  constructor
  · intro h
    have hl := h.length
    have : rs = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
    subst this
    exact ⟨rfl, h.2.2⟩
  · rintro ⟨rfl, h⟩
    exact ⟨Range.fitsKinds_nil, by simp, h⟩

end RangeAdmissible

-- 種類の違う範囲では具体化を許さない（`admits` が自明でも）。
#guard !decide (Range.FitsKinds [.endpoint ⟨.name (.exact ["a", "example"]), ⟨443, 443⟩⟩] [.path])
#guard decide (Range.FitsKinds [.top, .path (.tree ["data"])] [.endpoint, .path])
#guard (Ix.rvar 1).inst [.top] == .rvar 1
#guard (Ix.rvar 0).inst [.path (.tree ["data"])] == .fixed (.path (.tree ["data"]))

end Benitoite.Scope.Signature
