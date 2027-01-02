import Benitoite.Release.Refinement.CertificateKernel
import Benitoite.Release.Refinement.FieldRelationSyntax
import Benitoite.Release.Refinement.LogicScope

namespace Benitoite.Release.Refinement

/-- 有限の仮定からの構文による含意。定義の表 `L`、結果の篩を使える記号 `A`、文脈の sort の表 `S` を
添字に持つ（`LogicScope.lean`）。 -/
inductive Entails (L : LogicDefs) (A : ResultScope) (S : List SortSlot) : List Pred → Pred → Prop where
  | hyp {Ξ p} : p ∈ Ξ → Entails L A S Ξ p
  | truth {Ξ} : Entails L A S Ξ .truth
  | false_elim {Ξ p} : Entails L A S Ξ .falsity → Entails L A S Ξ p
  | and_intro {Ξ p q} : Entails L A S Ξ p → Entails L A S Ξ q → Entails L A S Ξ (.and p q)
  | and_left {Ξ p q} : Entails L A S Ξ (.and p q) → Entails L A S Ξ p
  | and_right {Ξ p q} : Entails L A S Ξ (.and p q) → Entails L A S Ξ q
  | or_left {Ξ p q} : Entails L A S Ξ p → Entails L A S Ξ (.or p q)
  | or_right {Ξ p q} : Entails L A S Ξ q → Entails L A S Ξ (.or p q)
  | or_elim {Ξ p q r} : Entails L A S Ξ (.or p q) → Entails L A S (p::Ξ) r →
      Entails L A S (q::Ξ) r → Entails L A S Ξ r
  | not_intro {Ξ p} : Entails L A S (p::Ξ) .falsity → Entails L A S Ξ (.not p)
  | not_elim {Ξ p} : Entails L A S Ξ p → Entails L A S Ξ (.not p) → Entails L A S Ξ .falsity
  | not_not_elim {Ξ p} : Entails L A S Ξ (.not (.not p)) → Entails L A S Ξ p
  | eq_refl {Ξ t} : Entails L A S Ξ (.eq t t)
  | le_refl {Ξ t} : Entails L A S Ξ (.le t t)
  | integer_eq {Ξ n m} : n = m → Entails L A S Ξ (.eq (.integer n) (.integer m))
  | integer_le {Ξ n m} : n ≤ m → Entails L A S Ξ (.le (.integer n) (.integer m))
  | integer_lt {Ξ n m} : n < m → Entails L A S Ξ (.lt (.integer n) (.integer m))
  | closed {Ξ p} : p.WF 0 → p.Sorted [] none → p.evalClosed = some true → Entails L A S Ξ p
  /-- 全域のモデルで同じ値を持つ閉じた二項の測度を結ぶ。測度の部分評価が不能でも、モデルの両辺は
  同じ射影を持つ。 -/
  | measured {Ξ a b m o} : a.Closed → b.Closed →
      (∀ ι : SymbolModel, a.interpret ι (fun _ => none) = some o) →
      (∀ ι : SymbolModel, b.interpret ι (fun _ => none) = some o) →
      Entails L A S Ξ (.eq (.measure m a) (.measure m b))

  /-- 解釈を保存する原子だけを、欄の関係の左辺から右辺へ移す。 -/
  | fieldAtom {Ξ s cs a b p q} : FieldAtom s cs a b p q →
      Entails L A S Ξ (fieldRelation s cs none a b) → Entails L A S Ξ p → Entails L A S Ξ q

  /-- 検査済みの含意を、sort を保つ置換の像に当てる。検査の sort の表 `S₀` と結果の篩の範囲 `A₀` は、導出の
  `S`・`A` と分ける。 -/
  | checkedAt {Ξ p q c S₀ A₀} (ν : ObservationEnv) :
      ObservationEnv.SortPreserving ν S₀ S → ResultScope.Linked ν A₀ A →
      CertificateKernel.check L A₀ S₀ p q c = true → Entails L A S Ξ (predBind ν p) → Entails L A S Ξ (predBind ν q)

/-- 恒等置換で検査済みの含意を適用する。 -/
theorem Entails.checked {L A S Ξ p q c} (hc : CertificateKernel.check L A S p q c = true)
    (hp : Entails L A S Ξ p) : Entails L A S Ξ q := by
  simpa only [predBind_id] using
    (Entails.checkedAt (S₀ := S) (A₀ := A) (fun i => some (.var i)) (.id S) (.id A) hc
      (by simpa only [predBind_id] using hp))

/-- 空の sort の表と空の結果の範囲で検査した含意を、恒等置換でどの導出の表にも当てる。 -/
theorem Entails.checkedNil {L A S Ξ p q c} (hc : CertificateKernel.check L .empty [] p q c = true)
    (hp : Entails L A S Ξ p) : Entails L A S Ξ q := by
  simpa only [predBind_id] using
    (Entails.checkedAt (S₀ := []) (A₀ := .empty) (fun i => some (.var i)) (.nil _ S) (.empty _ A) hc
      (by simpa only [predBind_id] using hp))

/-- 導出の sort の表を細かくする。 -/
theorem Entails.refine {L A S S' Ξ p} (h : Entails L A S Ξ p) (hS : SortTable.Refines S S') :
    Entails L A S' Ξ p := by
  induction h with
  | hyp h => exact .hyp h
  | truth => exact .truth
  | false_elim _ ih => exact .false_elim ih
  | and_intro _ _ ih₁ ih₂ => exact .and_intro ih₁ ih₂
  | and_left _ ih => exact .and_left ih
  | and_right _ ih => exact .and_right ih
  | or_left _ ih => exact .or_left ih
  | or_right _ ih => exact .or_right ih
  | or_elim _ _ _ ih₀ ih₁ ih₂ => exact .or_elim ih₀ ih₁ ih₂
  | not_intro _ ih => exact .not_intro ih
  | not_elim _ _ ih₁ ih₂ => exact .not_elim ih₁ ih₂
  | not_not_elim _ ih => exact .not_not_elim ih
  | eq_refl => exact .eq_refl
  | le_refl => exact .le_refl
  | integer_eq h => exact .integer_eq h
  | integer_le h => exact .integer_le h
  | integer_lt h => exact .integer_lt h
  | closed hw hs he => exact .closed hw hs he
  | measured ha hb oa ob => exact .measured ha hb oa ob
  | fieldAtom atom _ _ ih₁ ih₂ => exact .fieldAtom atom ih₁ ih₂
  | checkedAt ν hs hl hc _ ih => exact .checkedAt ν (hs.mono hS) hl hc ih

/-- sort の表が空の導出は、どの sort の表の導出でもある。 -/
theorem Entails.ofNil {L A S Ξ p} (h : Entails L A [] Ξ p) : Entails L A S Ξ p :=
  h.refine (.nil S)

/-- 閉じた計算の成功から、仮定を使わず導く。 -/
theorem Entails.ground {L A S} {p : Pred} (hw : p.WF 0) (hs : p.Sorted [] none)
    (he : p.evalClosed = some true) : Entails L A S [] p := .closed hw hs he


/-- 仮定の包含に沿う弱化。 -/
theorem Entails.weaken {L A S Ξ p} (h : Entails L A S Ξ p) {Δ} (hm : ∀ q ∈ Ξ, q ∈ Δ) :
    Entails L A S Δ p := by
  induction h generalizing Δ with
  | hyp h => exact .hyp (hm _ h)
  | truth => exact .truth
  | false_elim _ ih => exact .false_elim (ih hm)
  | and_intro _ _ ih₁ ih₂ => exact .and_intro (ih₁ hm) (ih₂ hm)
  | and_left _ ih => exact .and_left (ih hm)
  | and_right _ ih => exact .and_right (ih hm)
  | or_left _ ih => exact .or_left (ih hm)
  | or_right _ ih => exact .or_right (ih hm)
  | or_elim _ _ _ ih₀ ih₁ ih₂ =>
    exact .or_elim (ih₀ hm)
      (ih₁ (fun _ h => by rcases List.mem_cons.mp h with rfl | h; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (hm _ h)))
      (ih₂ (fun _ h => by rcases List.mem_cons.mp h with rfl | h; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (hm _ h)))
  | not_intro _ ih =>
    exact .not_intro (ih (fun _ h => by
      rcases List.mem_cons.mp h with rfl | h
      exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (hm _ h)))
  | not_elim _ _ ih₁ ih₂ => exact .not_elim (ih₁ hm) (ih₂ hm)
  | not_not_elim _ ih => exact .not_not_elim (ih hm)
  | eq_refl => exact .eq_refl
  | le_refl => exact .le_refl
  | integer_eq h => exact .integer_eq h
  | integer_le h => exact .integer_le h
  | integer_lt h => exact .integer_lt h
  | closed hw hs he => exact .closed hw hs he
  | measured ha hb oa ob => exact .measured ha hb oa ob
  | fieldAtom atom _ _ ih₁ ih₂ => exact .fieldAtom atom (ih₁ hm) (ih₂ hm)
  | checkedAt ν hs hl hc _ ih => exact .checkedAt ν hs hl hc (ih hm)

private theorem consTransport {L A S} {Ξ Δ : List Pred} (hm : ∀ q ∈ Ξ, Entails L A S Δ q) (p : Pred) :
    ∀ q ∈ p::Ξ, Entails L A S (p::Δ) q := by
  intro q h
  rcases List.mem_cons.mp h with rfl | h
  · exact .hyp List.mem_cons_self
  · exact (hm q h).weaken (fun _ => List.mem_cons_of_mem p)

/-- 各仮定の導出を代入する cut。仮定を増やす論理規則も含む。 -/
theorem Entails.cut {L A S Ξ p} (h : Entails L A S Ξ p) {Δ} (hm : ∀ q ∈ Ξ, Entails L A S Δ q) :
    Entails L A S Δ p := by
  induction h generalizing Δ with
  | hyp h => exact hm _ h
  | truth => exact .truth
  | false_elim _ ih => exact .false_elim (ih hm)
  | and_intro _ _ ih₁ ih₂ => exact .and_intro (ih₁ hm) (ih₂ hm)
  | and_left _ ih => exact .and_left (ih hm)
  | and_right _ ih => exact .and_right (ih hm)
  | or_left _ ih => exact .or_left (ih hm)
  | or_right _ ih => exact .or_right (ih hm)
  | or_elim _ _ _ ih₀ ih₁ ih₂ =>
    exact .or_elim (ih₀ hm) (ih₁ (consTransport hm _)) (ih₂ (consTransport hm _))
  | not_intro _ ih => exact .not_intro (ih (consTransport hm _))
  | not_elim _ _ ih₁ ih₂ => exact .not_elim (ih₁ hm) (ih₂ hm)
  | not_not_elim _ ih => exact .not_not_elim (ih hm)
  | eq_refl => exact .eq_refl
  | le_refl => exact .le_refl
  | integer_eq h => exact .integer_eq h
  | integer_le h => exact .integer_le h
  | integer_lt h => exact .integer_lt h
  | closed hw hs he => exact .closed hw hs he
  | measured ha hb oa ob => exact .measured ha hb oa ob
  | fieldAtom atom _ _ ih₁ ih₂ => exact .fieldAtom atom (ih₁ hm) (ih₂ hm)
  | checkedAt ν hs hl hc _ ih => exact .checkedAt ν hs hl hc (ih hm)

/-! ## 導出の範囲の移し -/

/-- 範囲を広げても、検査の範囲との結びは保たれる: 使える関数の包含、measure の項の緩め（広い範囲の使える関数に
成分の関数が全て入るか、同じ measure の項を持つ）、型の主張の包含。 -/
theorem ResultScope.Linked.mono {ν : ObservationEnv} {A₀ A₁ A₂ : ResultScope} (h : A₀.Linked ν A₁)
    (ha : ∀ f ∈ A₁.allowed, f ∈ A₂.allowed)
    (hr : ∀ fs m, A₁.recursion = some (fs, m) → (∀ f ∈ fs, f ∈ A₂.allowed) ∨ A₂.recursion = some (fs, m))
    (ht : ∀ x ∈ A₁.typed, x ∈ A₂.typed) : A₀.Linked ν A₂ := by
  refine ⟨fun f hf => ha f (h.1 f hf), ?_, ?_⟩
  · intro fs m hm
    rcases h.2.1 fs m hm with hl | hl
    · exact .inl (fun f hf => ha f (hl f hf))
    · exact hr fs _ hl
  · intro t a hm
    obtain ⟨b, hb, hm⟩ := h.2.2 t a hm
    exact ⟨b, hb, ht _ hm⟩

/-- 導出の範囲を広げる（`ResultScope.Linked.mono` の三つの条件で）。 -/
theorem Entails.mono_scope {L A₁ A₂ S Ξ p} (h : Entails L A₁ S Ξ p)
    (ha : ∀ f ∈ A₁.allowed, f ∈ A₂.allowed)
    (hr : ∀ fs m, A₁.recursion = some (fs, m) → (∀ f ∈ fs, f ∈ A₂.allowed) ∨ A₂.recursion = some (fs, m))
    (ht : ∀ x ∈ A₁.typed, x ∈ A₂.typed) : Entails L A₂ S Ξ p := by
  induction h with
  | hyp h => exact .hyp h
  | truth => exact .truth
  | false_elim _ ih => exact .false_elim ih
  | and_intro _ _ ih₁ ih₂ => exact .and_intro ih₁ ih₂
  | and_left _ ih => exact .and_left ih
  | and_right _ ih => exact .and_right ih
  | or_left _ ih => exact .or_left ih
  | or_right _ ih => exact .or_right ih
  | or_elim _ _ _ ih₀ ih₁ ih₂ => exact .or_elim ih₀ ih₁ ih₂
  | not_intro _ ih => exact .not_intro ih
  | not_elim _ _ ih₁ ih₂ => exact .not_elim ih₁ ih₂
  | not_not_elim _ ih => exact .not_not_elim ih
  | eq_refl => exact .eq_refl
  | le_refl => exact .le_refl
  | integer_eq h => exact .integer_eq h
  | integer_le h => exact .integer_le h
  | integer_lt h => exact .integer_lt h
  | closed hw hs he => exact .closed hw hs he
  | measured ha hb oa ob => exact .measured ha hb oa ob
  | fieldAtom atom _ _ ih₁ ih₂ => exact .fieldAtom atom ih₁ ih₂
  | checkedAt ν hs hl hc _ ih => exact .checkedAt ν hs (hl.mono ha hr ht) hc ih

/-- 空の表の導出は、範囲を外しても導出である（空の表では証明書の検査が範囲に依らないので、検査の範囲を空にする）。
空の表の導出についての補題であり、核の判断の照会（表 `P.logic`）には、表が空と分かる具体のプログラムでだけ使える。 -/
theorem Entails.stripScope_nil {A S Ξ p} (h : Entails [] A S Ξ p) : Entails [] .empty S Ξ p := by
  induction h with
  | hyp h => exact .hyp h
  | truth => exact .truth
  | false_elim _ ih => exact .false_elim ih
  | and_intro _ _ ih₁ ih₂ => exact .and_intro ih₁ ih₂
  | and_left _ ih => exact .and_left ih
  | and_right _ ih => exact .and_right ih
  | or_left _ ih => exact .or_left ih
  | or_right _ ih => exact .or_right ih
  | or_elim _ _ _ ih₀ ih₁ ih₂ => exact .or_elim ih₀ ih₁ ih₂
  | not_intro _ ih => exact .not_intro ih
  | not_elim _ _ ih₁ ih₂ => exact .not_elim ih₁ ih₂
  | not_not_elim _ ih => exact .not_not_elim ih
  | eq_refl => exact .eq_refl
  | le_refl => exact .le_refl
  | integer_eq h => exact .integer_eq h
  | integer_le h => exact .integer_le h
  | integer_lt h => exact .integer_lt h
  | closed hw hs he => exact .closed hw hs he
  | measured ha hb oa ob => exact .measured ha hb oa ob
  | fieldAtom atom _ _ ih₁ ih₂ => exact .fieldAtom atom ih₁ ih₂
  | @checkedAt _ p q c S₀ A₀ ν hs _ hc _ ih =>
    exact .checkedAt (A₀ := .empty) ν hs (.empty ν _)
      (by rw [CertificateKernel.check_scope_nil .empty A₀]; exact hc) ih

end Benitoite.Release.Refinement
