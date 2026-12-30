import Benitoite.Release.Refinement.BuiltinSchema
import Benitoite.Release.Refinement.ValueSlotSound
import Benitoite.Release.Refinement.LogicDefs
import Benitoite.Release.Refinement.ReflectLeafKind
import Benitoite.Release.Refinement.ReflectLeafRows

/-!
# 利用者の関数の定義を読む葉の行と、その実例が成り立つという前提

利用者の関数の定義を読む葉の行 `ReflectLeafKind`（`ReflectLeafKind.lean`）の検査 `ReflectLeaf.check`、核の健全性が受ける前提
`ReflectLeavesHold` を置く。`ReflectLeavesHold L A S ι ν η` は、検査に通った行の葉の実例について、仮定の置換の像が
真なら葉の述語の置換の像も真であることである。核の健全性の定理（`PreparedLeaf.raw_sound_at` から
`CertificateKernel.check_sound` まで）はこの前提を一つ受けて渡す。前提の中身は、記号の意味と定義の表の意味を読む
上の層で示す。

検査はどの行も、初めに定義の表で関数の行を引き、引けなければ断る（`ReflectLeaf.check_nil`）。行ごとの検査は
`ReflectLeafRows.lean` に置く。`unfold` が展開する関数は、範囲の `allowed` の関数か、本体の検査の範囲の今の成分の
関数に限る。
-/
namespace Benitoite.Release.Refinement

/-- 葉の行の検査。どの行も、初めに定義の表で関数の行を引く。 -/
def ReflectLeaf.check (L : LogicDefs) (A : ResultScope) (S : List SortSlot) (_Φ : List Pred)
    (k : ReflectLeafKind) (l : PreparedLeaf) : Bool :=
  match k with
  | .unfold f ts c => match L.lookup f with
    | some d => ReflectLeaf.unfoldCheck A S f d ts c l
    | none => false
  | .appResult f ts => match L.lookup f with
    | some d => A.allowed.contains f && ReflectLeaf.resultCheck A S f d ts (fun _ => some []) l
    | none => false
  | .appResultRec f ts => match L.lookup f with
    | some d => match A.recursion with
      | some (fs, m) => fs.contains f && ReflectLeaf.resultCheck A S f d ts (ReflectLeaf.recMeasure d ts m) l
      | none => false
    | none => false
  | .appCongr f ts => match L.lookup f with
    | some d => ReflectLeaf.congrCheck S f d ts l
    | none => false

/-- 定義の表が空なら、どの行も通らない。 -/
theorem ReflectLeaf.check_nil (A : ResultScope) (S : List SortSlot) (Φ : List Pred) (k : ReflectLeafKind)
    (l : PreparedLeaf) : ReflectLeaf.check [] A S Φ k l = false := by
  cases k <;> rfl

/-- 定義の表を、引ける行を変えずに広げても、通る葉は通る。 -/
theorem ReflectLeaf.check_mono_logic {L L' : LogicDefs} (hL : ∀ f d, L.lookup f = some d → L'.lookup f = some d)
    {A : ResultScope} {S : List SortSlot} {Φ : List Pred} {k : ReflectLeafKind} {l : PreparedLeaf}
    (h : ReflectLeaf.check L A S Φ k l = true) : ReflectLeaf.check L' A S Φ k l = true := by
  cases k with
  | unfold f ts c =>
    simp only [ReflectLeaf.check] at h ⊢
    split at h
    · rename_i d hd; rw [hL f d hd]; exact h
    · cases h
  | appResult f ts =>
    simp only [ReflectLeaf.check] at h ⊢
    split at h
    · rename_i d hd; rw [hL f d hd]; exact h
    · cases h
  | appResultRec f ts =>
    simp only [ReflectLeaf.check] at h ⊢
    split at h
    · rename_i d hd; rw [hL f d hd]; exact h
    · cases h
  | appCongr f ts =>
    simp only [ReflectLeaf.check] at h ⊢
    split at h
    · rename_i d hd; rw [hL f d hd]; exact h
    · cases h

/-- 核の健全性が受ける前提: 検査に通った行の葉の実例は、仮定の置換の像が真なら、葉の述語の置換の像も真である。 -/
def ReflectLeavesHold (L : LogicDefs) (A : ResultScope) (S : List SortSlot) (ι : SymbolModel)
    (ν : ObservationEnv) (η : ObservationEnvModel) : Prop :=
  ∀ Φ k l, ReflectLeaf.check L A S Φ k l = true → (∀ p ∈ Φ, (predBind ν p).interpret ι η = true) →
    (predBind ν l.predicate).interpret ι η = true

/-- 定義の表が空なら、前提は成り立つ。 -/
theorem ReflectLeavesHold.nil (A : ResultScope) (S : List SortSlot) (ι : SymbolModel) (ν : ObservationEnv)
    (η : ObservationEnvModel) : ReflectLeavesHold [] A S ι ν η := by
  intro Φ k l h
  rw [ReflectLeaf.check_nil] at h
  cases h

end Benitoite.Release.Refinement
