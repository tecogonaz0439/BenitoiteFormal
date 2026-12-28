import Benitoite.Release.Refinement.MathReadingTerminates
import Benitoite.Release.Refinement.MathReadingDataSizeSig
import Benitoite.Release.Refinement.Surface.ReflectResolved

/-!
# 帰納の一歩の停止の部分を、停止の義務の意味と呼出しの対応から導く（試行）

`LogicDefs.ResultStep`（帰納の一歩）の結論は、節の列の呼出しが燃料を持つこと（`LogicDefs.ClausesCallsOk`）と、節の値が
代入した結果の型の数学の意味を満たすことの組である。ここでは前者を、次の三つから導く。

- 停止の義務の意味（`LogicDefs.ObligationsDecrease`）: 各行の各停止の義務について、呼ぶ側の型引数が適格で引数が数学の
  意味を満たし、評価の guard と義務の経路の条件が真で、前の成分の関数の適用が停止して結果の篩が成り立てば、義務の呼出しの
  署名で読む義務の引数で、呼ばれる側の measure が 0 以上で呼ぶ側の measure より小さい。義務の文脈は、引数の篩のうち評価の
  guard の部分・経路の条件・前の成分の停止と結果の篩だけで、同じ成分の結果の篩を使わない（範囲 `⟨前の成分, none⟩`）。
  前の成分の停止は、前の成分の関数を定義の式で展開する（`LogicDefs.standardModel_defining`）ために置く。停止の義務の
  証明書の健全性から満たすことは、まだ示していない。この形は内部の補題の前提であり、公理でも主な定理の前提でもない。
- 読む位置の呼出しの対応: 節の列の短絡で読む位置の利用者の関数の適用ごとに、呼ばれる側は表にあり成分が前か同じで
  （構文の整形式 `Surface.LogicDefs.reflectWellFormedOk` から出る）、同じ成分なら、呼出しの引数の項と署名が同じで経路の
  条件がその位置で真の停止の義務が行にある（`LogicDefs.CallCovered`）。
- 本体の意味（`LogicDefs.BodyMeaning`）: 順位の小さい適用の停止と結果の篩を仮定して、読む位置の呼出しの引数が呼ばれる側の
  前提（`LogicDefs.ArgsPre`）を満たし、節の値が結果の型の数学の意味を満たす。本体の数学の読みの導出とその健全性は形式化に
  まだ無いので、この形を前提に置く。

読む位置の呼出しの条件は、`Term.CallsOk`・`Pred.CallsOk`・`LogicDefs.ClausesCallsOk` と同じ短絡の再帰で、呼出しの条件を
引数に取る形（`Term.CallsAll`・`Pred.CallsAll`・`LogicDefs.ClausesCallsAll`）にした。評価の guard は節の guard に入って
いない別の欄なので、引数の篩から評価の guard が真になること（`LogicDefs.EvalGuardOk`）を置き、実入口の表の行について
示す（`Surface.Program.reflectDefsWith_evalGuardOk`）。

後半は、行の measure から本体の検査の範囲の measure の項を作る関数（`LogicDef.measureTerm?`）と、既定の measure の選択が
仮引数の型に合えば項があること、項の値が行の measure の値であること（`ScopeHoldsAt.of_fuelRank` の `hrec` と同じ形）で
ある。どれも型付けの規則・論理の導出・主な定理にはつないでいない。

写しの guard の組み立て（`reflectAnd`・`reflectNot`・`reflectOrList`・`reflectBoolAtom`・`reflectCasesPred?`）が読む位置の
呼出しの条件を保つことも示す。最後に、停止の義務を一つ持つ自己再帰の表（`ResultStepExample.table`）で、前提を手で示し、
全ての整数の引数で停止と結果の篩を導く例を置く。もう一つの例（`EarlierUnfoldExample`）は、義務の引数が前の成分の関数の
呼出し `h(dec(n))` で、停止の義務の意味を、前の成分の停止から定義の式で `dec` を展開して示す。
-/
namespace Benitoite.Release.Refinement

/-! ## 読む位置の呼出しの条件 -/

/-- 利用者の関数の適用（関数の名前、項の署名、引数の項）についての条件。 -/
abbrev CallCond := FunName → SymbolSig → List (Option Term) → Prop

mutual
  /-- 項の中の利用者の関数の適用が、それぞれ条件 `Q` を満たす。 -/
  def Term.CallsAll (Q : CallCond) : Term → Prop
    | .listValue xs => Term.SlotsCallsAll Q xs
    | .setValue xs => Term.SlotsCallsAll Q xs
    | .dataValue _ xs => Term.SlotsCallsAll Q xs
    | .mapValue ks vs => Term.SlotsCallsAll Q ks ∧ Term.SlotsCallsAll Q vs
    | .field _ t => t.CallsAll Q
    | .measure _ t => t.CallsAll Q
    | .neg t => t.CallsAll Q
    | .scale _ t => t.CallsAll Q
    | .add a b => a.CallsAll Q ∧ b.CallsAll Q
    | .app f sig args => Term.SlotsCallsAll Q args ∧
        (match f with
         | .defined n => Q n sig args
         | _ => True)
    | _ => True
  def Term.SlotsCallsAll (Q : CallCond) : List (Option Term) → Prop
    | [] => True
    | none :: xs => Term.SlotsCallsAll Q xs
    | some t :: xs => t.CallsAll Q ∧ Term.SlotsCallsAll Q xs
end

/-- 原子の述語の項の呼出しが条件を満たす。 -/
def Pred.atomCallsAll (Q : CallCond) : Pred → Prop
  | .eq a b | .le a b | .lt a b | .compare _ _ a b | .obsEq _ a b => a.CallsAll Q ∧ b.CallsAll Q
  | .floatClass _ _ a | .decimalRepresented a | .charactersIn a _ _ | .member _ a _ | .constructorIs a _ =>
      a.CallsAll Q
  | _ => True

/-- 述語の読む位置の呼出しが条件を満たす。連言の右は左が `ι` で真のときだけ、選言の右は左が偽のときだけ求める。 -/
def Pred.CallsAll (ι : SymbolModel) (η : ObservationEnvModel) (Q : CallCond) : Pred → Prop
  | .and p q => p.CallsAll ι η Q ∧ (p.interpret ι η = true → q.CallsAll ι η Q)
  | .or p q => p.CallsAll ι η Q ∧ (p.interpret ι η = false → q.CallsAll ι η Q)
  | .not p => p.CallsAll ι η Q
  | p => p.atomCallsAll Q

/-- 節の列の読む位置の呼出しが条件を満たす。guard が `ι` で真の最初の節の結果までを読む。 -/
def LogicDefs.ClausesCallsAll (ι : SymbolModel) (η : ObservationEnvModel) (Q : CallCond) :
    List LogicClause → Prop
  | [] => True
  | cl :: cls => cl.guard.CallsAll ι η Q ∧
      (if cl.guard.interpret ι η = true then cl.result.CallsAll Q else LogicDefs.ClausesCallsAll ι η Q cls)

section CallsAll

variable {ι : SymbolModel} {η : ObservationEnvModel}

/-! ### 呼出しの燃料へ -/

section ToCallsOk

variable {G : Nat → FuelTable} {Q : CallCond}

mutual
  /-- 読む位置の各呼出しの条件が呼出しの燃料を与えれば、項の呼出しは燃料を持つ。 -/
  theorem Term.callsOk_of_callsAll
      (hQ : ∀ n sig args, Q n sig args →
        ∃ N, (G N n (sig.resolvedTypeArgs ι) (symArgs ι η sig.arguments args)).isSome = true) :
      (t : Term) → t.CallsAll Q → t.CallsOk G ι η
    | .listValue xs, h => by
        simp only [Term.CallsAll] at h; simp only [Term.CallsOk]; exact Term.slotsCallsOk_of_callsAll hQ xs h
    | .setValue xs, h => by
        simp only [Term.CallsAll] at h; simp only [Term.CallsOk]; exact Term.slotsCallsOk_of_callsAll hQ xs h
    | .dataValue _ xs, h => by
        simp only [Term.CallsAll] at h; simp only [Term.CallsOk]; exact Term.slotsCallsOk_of_callsAll hQ xs h
    | .mapValue ks vs, h => by
        simp only [Term.CallsAll] at h; simp only [Term.CallsOk]
        exact ⟨Term.slotsCallsOk_of_callsAll hQ ks h.1, Term.slotsCallsOk_of_callsAll hQ vs h.2⟩
    | .field _ t, h => by
        simp only [Term.CallsAll] at h; simp only [Term.CallsOk]; exact Term.callsOk_of_callsAll hQ t h
    | .measure _ t, h => by
        simp only [Term.CallsAll] at h; simp only [Term.CallsOk]; exact Term.callsOk_of_callsAll hQ t h
    | .neg t, h => by
        simp only [Term.CallsAll] at h; simp only [Term.CallsOk]; exact Term.callsOk_of_callsAll hQ t h
    | .scale _ t, h => by
        simp only [Term.CallsAll] at h; simp only [Term.CallsOk]; exact Term.callsOk_of_callsAll hQ t h
    | .add a b, h => by
        simp only [Term.CallsAll] at h; simp only [Term.CallsOk]
        exact ⟨Term.callsOk_of_callsAll hQ a h.1, Term.callsOk_of_callsAll hQ b h.2⟩
    | .app (.defined n) sig args, h => by
        simp only [Term.CallsAll] at h; simp only [Term.CallsOk]
        exact ⟨Term.slotsCallsOk_of_callsAll hQ args h.1, hQ n sig args h.2⟩
    | .app (.param _) _ args, h => by
        simp only [Term.CallsAll] at h; simp only [Term.CallsOk]
        exact ⟨Term.slotsCallsOk_of_callsAll hQ args h.1, trivial⟩
    | .app (.builtin _) _ args, h => by
        simp only [Term.CallsAll] at h; simp only [Term.CallsOk]
        exact ⟨Term.slotsCallsOk_of_callsAll hQ args h.1, trivial⟩
    | .var _, _ | .integer _, _ | .character _, _ | .float64 _, _ | .float32 _, _ | .decimal _ _, _ | .boolean _, _
    | .unitValue, _ | .string _, _ | .bytesValue _, _ | .targetValue _ _, _ => by simp [Term.CallsOk]
  theorem Term.slotsCallsOk_of_callsAll
      (hQ : ∀ n sig args, Q n sig args →
        ∃ N, (G N n (sig.resolvedTypeArgs ι) (symArgs ι η sig.arguments args)).isSome = true) :
      (xs : List (Option Term)) → Term.SlotsCallsAll Q xs → Term.SlotsCallsOk G ι η xs
    | [], _ => by simp [Term.SlotsCallsOk]
    | none :: xs, h => by
        simp only [Term.SlotsCallsAll] at h; simp only [Term.SlotsCallsOk]
        exact Term.slotsCallsOk_of_callsAll hQ xs h
    | some t :: xs, h => by
        simp only [Term.SlotsCallsAll] at h; simp only [Term.SlotsCallsOk]
        exact ⟨Term.callsOk_of_callsAll hQ t h.1, Term.slotsCallsOk_of_callsAll hQ xs h.2⟩
end

theorem Pred.atomCallsOk_of_callsAll
    (hQ : ∀ n sig args, Q n sig args →
      ∃ N, (G N n (sig.resolvedTypeArgs ι) (symArgs ι η sig.arguments args)).isSome = true) :
    (p : Pred) → p.atomCallsAll Q → p.atomCallsOk G ι η
  | .eq a b, h | .le a b, h | .lt a b, h | .compare _ _ a b, h | .obsEq _ a b, h => by
      simp only [Pred.atomCallsAll] at h; simp only [Pred.atomCallsOk]
      exact ⟨Term.callsOk_of_callsAll hQ a h.1, Term.callsOk_of_callsAll hQ b h.2⟩
  | .floatClass _ _ a, h | .decimalRepresented a, h | .charactersIn a _ _, h | .member _ a _, h
  | .constructorIs a _, h => by
      simp only [Pred.atomCallsAll] at h; simp only [Pred.atomCallsOk]
      exact Term.callsOk_of_callsAll hQ a h
  | .truth, _ | .falsity, _ | .and _ _, _ | .or _ _, _ | .not _, _ => by simp [Pred.atomCallsOk]

/-- 読む位置の各呼出しの条件が呼出しの燃料を与えれば、述語の読む位置の呼出しは燃料を持つ。 -/
theorem Pred.callsOk_of_callsAll
    (hQ : ∀ n sig args, Q n sig args →
      ∃ N, (G N n (sig.resolvedTypeArgs ι) (symArgs ι η sig.arguments args)).isSome = true) :
    (p : Pred) → p.CallsAll ι η Q → p.CallsOk G ι η
  | .and p q, h => by
      simp only [Pred.CallsAll] at h; simp only [Pred.CallsOk]
      exact ⟨Pred.callsOk_of_callsAll hQ p h.1, fun hp => Pred.callsOk_of_callsAll hQ q (h.2 hp)⟩
  | .or p q, h => by
      simp only [Pred.CallsAll] at h; simp only [Pred.CallsOk]
      exact ⟨Pred.callsOk_of_callsAll hQ p h.1, fun hp => Pred.callsOk_of_callsAll hQ q (h.2 hp)⟩
  | .not p, h => by
      simp only [Pred.CallsAll] at h; simp only [Pred.CallsOk]
      exact Pred.callsOk_of_callsAll hQ p h
  | .truth, h | .falsity, h | .eq _ _, h | .le _ _, h | .lt _ _, h | .compare _ _ _ _, h | .obsEq _ _ _, h
  | .floatClass _ _ _, h | .decimalRepresented _, h | .charactersIn _ _ _, h | .member _ _ _, h
  | .constructorIs _ _, h => by
      simp only [Pred.CallsAll] at h; simp only [Pred.CallsOk]
      exact Pred.atomCallsOk_of_callsAll hQ _ h

/-- 読む位置の各呼出しの条件が呼出しの燃料を与えれば、節の列の読む位置の呼出しは燃料を持つ。 -/
theorem LogicDefs.clausesCallsOk_of_callsAll
    (hQ : ∀ n sig args, Q n sig args →
      ∃ N, (G N n (sig.resolvedTypeArgs ι) (symArgs ι η sig.arguments args)).isSome = true) :
    (cls : List LogicClause) → LogicDefs.ClausesCallsAll ι η Q cls → LogicDefs.ClausesCallsOk G ι η cls
  | [], _ => by simp [LogicDefs.ClausesCallsOk]
  | cl :: cls, h => by
      simp only [LogicDefs.ClausesCallsAll] at h
      simp only [LogicDefs.ClausesCallsOk]
      refine ⟨Pred.callsOk_of_callsAll hQ _ h.1, ?_⟩
      have h2 := h.2
      cases hg : cl.guard.interpret ι η
      · simp only [hg, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
        exact LogicDefs.clausesCallsOk_of_callsAll hQ cls h2
      · simp only [hg, ↓reduceIte] at h2 ⊢
        exact Term.callsOk_of_callsAll hQ _ h2

end ToCallsOk

/-! ### 二つの条件を合わせる -/

section Mono

variable {Q₁ Q₂ Q : CallCond}

mutual
  theorem Term.CallsAll.mono₂ (hQ : ∀ n sig args, Q₁ n sig args → Q₂ n sig args → Q n sig args) :
      (t : Term) → t.CallsAll Q₁ → t.CallsAll Q₂ → t.CallsAll Q
    | .listValue xs, h₁, h₂ => by
        simp only [Term.CallsAll] at h₁ h₂ ⊢; exact Term.SlotsCallsAll.mono₂ hQ xs h₁ h₂
    | .setValue xs, h₁, h₂ => by
        simp only [Term.CallsAll] at h₁ h₂ ⊢; exact Term.SlotsCallsAll.mono₂ hQ xs h₁ h₂
    | .dataValue _ xs, h₁, h₂ => by
        simp only [Term.CallsAll] at h₁ h₂ ⊢; exact Term.SlotsCallsAll.mono₂ hQ xs h₁ h₂
    | .mapValue ks vs, h₁, h₂ => by
        simp only [Term.CallsAll] at h₁ h₂ ⊢
        exact ⟨Term.SlotsCallsAll.mono₂ hQ ks h₁.1 h₂.1, Term.SlotsCallsAll.mono₂ hQ vs h₁.2 h₂.2⟩
    | .field _ t, h₁, h₂ => by
        simp only [Term.CallsAll] at h₁ h₂ ⊢; exact Term.CallsAll.mono₂ hQ t h₁ h₂
    | .measure _ t, h₁, h₂ => by
        simp only [Term.CallsAll] at h₁ h₂ ⊢; exact Term.CallsAll.mono₂ hQ t h₁ h₂
    | .neg t, h₁, h₂ => by
        simp only [Term.CallsAll] at h₁ h₂ ⊢; exact Term.CallsAll.mono₂ hQ t h₁ h₂
    | .scale _ t, h₁, h₂ => by
        simp only [Term.CallsAll] at h₁ h₂ ⊢; exact Term.CallsAll.mono₂ hQ t h₁ h₂
    | .add a b, h₁, h₂ => by
        simp only [Term.CallsAll] at h₁ h₂ ⊢
        exact ⟨Term.CallsAll.mono₂ hQ a h₁.1 h₂.1, Term.CallsAll.mono₂ hQ b h₁.2 h₂.2⟩
    | .app (.defined n) sig args, h₁, h₂ => by
        simp only [Term.CallsAll] at h₁ h₂ ⊢
        exact ⟨Term.SlotsCallsAll.mono₂ hQ args h₁.1 h₂.1, hQ n sig args h₁.2 h₂.2⟩
    | .app (.param _) _ args, h₁, h₂ => by
        simp only [Term.CallsAll] at h₁ h₂ ⊢
        exact ⟨Term.SlotsCallsAll.mono₂ hQ args h₁.1 h₂.1, trivial⟩
    | .app (.builtin _) _ args, h₁, h₂ => by
        simp only [Term.CallsAll] at h₁ h₂ ⊢
        exact ⟨Term.SlotsCallsAll.mono₂ hQ args h₁.1 h₂.1, trivial⟩
    | .var _, _, _ | .integer _, _, _ | .character _, _, _ | .float64 _, _, _ | .float32 _, _, _
    | .decimal _ _, _, _ | .boolean _, _, _ | .unitValue, _, _ | .string _, _, _ | .bytesValue _, _, _
    | .targetValue _ _, _, _ => by simp [Term.CallsAll]
  theorem Term.SlotsCallsAll.mono₂ (hQ : ∀ n sig args, Q₁ n sig args → Q₂ n sig args → Q n sig args) :
      (xs : List (Option Term)) → Term.SlotsCallsAll Q₁ xs → Term.SlotsCallsAll Q₂ xs → Term.SlotsCallsAll Q xs
    | [], _, _ => by simp [Term.SlotsCallsAll]
    | none :: xs, h₁, h₂ => by
        simp only [Term.SlotsCallsAll] at h₁ h₂ ⊢; exact Term.SlotsCallsAll.mono₂ hQ xs h₁ h₂
    | some t :: xs, h₁, h₂ => by
        simp only [Term.SlotsCallsAll] at h₁ h₂ ⊢
        exact ⟨Term.CallsAll.mono₂ hQ t h₁.1 h₂.1, Term.SlotsCallsAll.mono₂ hQ xs h₁.2 h₂.2⟩
end

theorem Pred.atomCallsAll.mono₂ (hQ : ∀ n sig args, Q₁ n sig args → Q₂ n sig args → Q n sig args) :
    (p : Pred) → p.atomCallsAll Q₁ → p.atomCallsAll Q₂ → p.atomCallsAll Q
  | .eq a b, h₁, h₂ | .le a b, h₁, h₂ | .lt a b, h₁, h₂ | .compare _ _ a b, h₁, h₂ | .obsEq _ a b, h₁, h₂ => by
      simp only [Pred.atomCallsAll] at h₁ h₂ ⊢
      exact ⟨Term.CallsAll.mono₂ hQ a h₁.1 h₂.1, Term.CallsAll.mono₂ hQ b h₁.2 h₂.2⟩
  | .floatClass _ _ a, h₁, h₂ | .decimalRepresented a, h₁, h₂ | .charactersIn a _ _, h₁, h₂
  | .member _ a _, h₁, h₂ | .constructorIs a _, h₁, h₂ => by
      simp only [Pred.atomCallsAll] at h₁ h₂ ⊢
      exact Term.CallsAll.mono₂ hQ a h₁ h₂
  | .truth, _, _ | .falsity, _, _ | .and _ _, _, _ | .or _ _, _, _ | .not _, _, _ => by simp [Pred.atomCallsAll]

theorem Pred.CallsAll.mono₂ (hQ : ∀ n sig args, Q₁ n sig args → Q₂ n sig args → Q n sig args) :
    (p : Pred) → p.CallsAll ι η Q₁ → p.CallsAll ι η Q₂ → p.CallsAll ι η Q
  | .and p q, h₁, h₂ => by
      simp only [Pred.CallsAll] at h₁ h₂ ⊢
      exact ⟨Pred.CallsAll.mono₂ hQ p h₁.1 h₂.1, fun hp => Pred.CallsAll.mono₂ hQ q (h₁.2 hp) (h₂.2 hp)⟩
  | .or p q, h₁, h₂ => by
      simp only [Pred.CallsAll] at h₁ h₂ ⊢
      exact ⟨Pred.CallsAll.mono₂ hQ p h₁.1 h₂.1, fun hp => Pred.CallsAll.mono₂ hQ q (h₁.2 hp) (h₂.2 hp)⟩
  | .not p, h₁, h₂ => by
      simp only [Pred.CallsAll] at h₁ h₂ ⊢
      exact Pred.CallsAll.mono₂ hQ p h₁ h₂
  | .truth, h₁, h₂ | .falsity, h₁, h₂ | .eq _ _, h₁, h₂ | .le _ _, h₁, h₂ | .lt _ _, h₁, h₂
  | .compare _ _ _ _, h₁, h₂ | .obsEq _ _ _, h₁, h₂ | .floatClass _ _ _, h₁, h₂ | .decimalRepresented _, h₁, h₂
  | .charactersIn _ _ _, h₁, h₂ | .member _ _ _, h₁, h₂ | .constructorIs _ _, h₁, h₂ => by
      simp only [Pred.CallsAll] at h₁ h₂ ⊢
      exact Pred.atomCallsAll.mono₂ hQ _ h₁ h₂

theorem LogicDefs.ClausesCallsAll.mono₂ (hQ : ∀ n sig args, Q₁ n sig args → Q₂ n sig args → Q n sig args) :
    (cls : List LogicClause) → LogicDefs.ClausesCallsAll ι η Q₁ cls → LogicDefs.ClausesCallsAll ι η Q₂ cls →
      LogicDefs.ClausesCallsAll ι η Q cls
  | [], _, _ => by simp [LogicDefs.ClausesCallsAll]
  | cl :: cls, h₁, h₂ => by
      simp only [LogicDefs.ClausesCallsAll] at h₁ h₂ ⊢
      refine ⟨Pred.CallsAll.mono₂ hQ _ h₁.1 h₂.1, ?_⟩
      have h₁' := h₁.2
      have h₂' := h₂.2
      cases hg : cl.guard.interpret ι η
      · simp only [hg, Bool.false_eq_true, ↓reduceIte] at h₁' h₂' ⊢
        exact LogicDefs.ClausesCallsAll.mono₂ hQ cls h₁' h₂'
      · simp only [hg, ↓reduceIte] at h₁' h₂' ⊢
        exact Term.CallsAll.mono₂ hQ _ h₁' h₂'

end Mono

/-! ### 項の全ての呼出しから -/

section OfCalls

variable {P : FunName → Prop}

mutual
  /-- 項の全ての利用者の関数の記号が `P` を満たせば、読む位置の呼出しも満たす。 -/
  theorem Term.callsAll_of_reflectCalls :
      (t : Term) → (∀ g ∈ t.reflectCalls, P g) → t.CallsAll (fun g _ _ => P g)
    | .listValue xs, h => by
        simp only [Term.reflectCalls] at h; simp only [Term.CallsAll]; exact Term.slotsCallsAll_of_reflectCalls xs h
    | .setValue xs, h => by
        simp only [Term.reflectCalls] at h; simp only [Term.CallsAll]; exact Term.slotsCallsAll_of_reflectCalls xs h
    | .dataValue _ xs, h => by
        simp only [Term.reflectCalls] at h; simp only [Term.CallsAll]; exact Term.slotsCallsAll_of_reflectCalls xs h
    | .mapValue ks vs, h => by
        simp only [Term.reflectCalls, List.mem_append] at h; simp only [Term.CallsAll]
        exact ⟨Term.slotsCallsAll_of_reflectCalls ks (fun g hg => h g (Or.inl hg)),
          Term.slotsCallsAll_of_reflectCalls vs (fun g hg => h g (Or.inr hg))⟩
    | .field _ t, h => by
        simp only [Term.reflectCalls] at h; simp only [Term.CallsAll]; exact Term.callsAll_of_reflectCalls t h
    | .measure _ t, h => by
        simp only [Term.reflectCalls] at h; simp only [Term.CallsAll]; exact Term.callsAll_of_reflectCalls t h
    | .neg t, h => by
        simp only [Term.reflectCalls] at h; simp only [Term.CallsAll]; exact Term.callsAll_of_reflectCalls t h
    | .scale _ t, h => by
        simp only [Term.reflectCalls] at h; simp only [Term.CallsAll]; exact Term.callsAll_of_reflectCalls t h
    | .add a b, h => by
        simp only [Term.reflectCalls, List.mem_append] at h; simp only [Term.CallsAll]
        exact ⟨Term.callsAll_of_reflectCalls a (fun g hg => h g (Or.inl hg)),
          Term.callsAll_of_reflectCalls b (fun g hg => h g (Or.inr hg))⟩
    | .app (.defined n) sig args, h => by
        simp only [Term.reflectCalls, List.mem_cons] at h; simp only [Term.CallsAll]
        exact ⟨Term.slotsCallsAll_of_reflectCalls args (fun g hg => h g (Or.inr hg)), h n (Or.inl rfl)⟩
    | .app (.param _) _ args, h => by
        simp only [Term.reflectCalls] at h; simp only [Term.CallsAll]
        exact ⟨Term.slotsCallsAll_of_reflectCalls args h, trivial⟩
    | .app (.builtin _) _ args, h => by
        simp only [Term.reflectCalls] at h; simp only [Term.CallsAll]
        exact ⟨Term.slotsCallsAll_of_reflectCalls args h, trivial⟩
    | .var _, _ | .integer _, _ | .character _, _ | .float64 _, _ | .float32 _, _ | .decimal _ _, _ | .boolean _, _
    | .unitValue, _ | .string _, _ | .bytesValue _, _ | .targetValue _ _, _ => by simp [Term.CallsAll]
  theorem Term.slotsCallsAll_of_reflectCalls :
      (xs : List (Option Term)) → (∀ g ∈ Term.reflectCallsSlots xs, P g) → Term.SlotsCallsAll (fun g _ _ => P g) xs
    | [], _ => by simp [Term.SlotsCallsAll]
    | none :: xs, h => by
        simp only [Term.reflectCallsSlots, Term.reflectCallsSlot, List.nil_append] at h
        simp only [Term.SlotsCallsAll]
        exact Term.slotsCallsAll_of_reflectCalls xs h
    | some t :: xs, h => by
        simp only [Term.reflectCallsSlots, Term.reflectCallsSlot, List.mem_append] at h
        simp only [Term.SlotsCallsAll]
        exact ⟨Term.callsAll_of_reflectCalls t (fun g hg => h g (Or.inl hg)),
          Term.slotsCallsAll_of_reflectCalls xs (fun g hg => h g (Or.inr hg))⟩
end

theorem Pred.callsAll_of_reflectCalls :
    (p : Pred) → (∀ g ∈ p.reflectCalls, P g) → p.CallsAll ι η (fun g _ _ => P g)
  | .and p q, h => by
      simp only [Pred.reflectCalls, List.mem_append] at h; simp only [Pred.CallsAll]
      exact ⟨Pred.callsAll_of_reflectCalls p (fun g hg => h g (Or.inl hg)),
        fun _ => Pred.callsAll_of_reflectCalls q (fun g hg => h g (Or.inr hg))⟩
  | .or p q, h => by
      simp only [Pred.reflectCalls, List.mem_append] at h; simp only [Pred.CallsAll]
      exact ⟨Pred.callsAll_of_reflectCalls p (fun g hg => h g (Or.inl hg)),
        fun _ => Pred.callsAll_of_reflectCalls q (fun g hg => h g (Or.inr hg))⟩
  | .not p, h => by
      simp only [Pred.reflectCalls] at h; simp only [Pred.CallsAll]
      exact Pred.callsAll_of_reflectCalls p h
  | .eq a b, h | .le a b, h | .lt a b, h | .compare _ _ a b, h | .obsEq _ a b, h => by
      simp only [Pred.reflectCalls, List.mem_append] at h; simp only [Pred.CallsAll, Pred.atomCallsAll]
      exact ⟨Term.callsAll_of_reflectCalls a (fun g hg => h g (Or.inl hg)),
        Term.callsAll_of_reflectCalls b (fun g hg => h g (Or.inr hg))⟩
  | .floatClass _ _ a, h | .decimalRepresented a, h | .charactersIn a _ _, h | .member _ a _, h
  | .constructorIs a _, h => by
      simp only [Pred.reflectCalls] at h; simp only [Pred.CallsAll, Pred.atomCallsAll]
      exact Term.callsAll_of_reflectCalls a h
  | .truth, _ | .falsity, _ => by simp [Pred.CallsAll, Pred.atomCallsAll]

theorem LogicDefs.clausesCallsAll_of_reflectCalls :
    (cls : List LogicClause) → (∀ c ∈ cls, ∀ g ∈ c.guard.reflectCalls ++ c.result.reflectCalls, P g) →
      LogicDefs.ClausesCallsAll ι η (fun g _ _ => P g) cls
  | [], _ => by simp [LogicDefs.ClausesCallsAll]
  | cl :: cls, h => by
      simp only [LogicDefs.ClausesCallsAll]
      have hcl := h cl List.mem_cons_self
      refine ⟨Pred.callsAll_of_reflectCalls _ (fun g hg => hcl g (List.mem_append_left _ hg)), ?_⟩
      cases hg : cl.guard.interpret ι η
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact LogicDefs.clausesCallsAll_of_reflectCalls cls (fun c hc => h c (List.mem_cons_of_mem _ hc))
      · simp only [↓reduceIte]
        exact Term.callsAll_of_reflectCalls _ (fun g hg' => hcl g (List.mem_append_right _ hg'))

end OfCalls

end CallsAll

/-! ## 写しの guard の組み立ての読む位置の呼出し -/

namespace Surface

variable {ι : SymbolModel} {η : ObservationEnvModel} {Q : CallCond}

/-- 真を省き偽を吸収する連言は、左の読む位置の呼出しと、左が真のときの右の読む位置の呼出しの条件を保つ。 -/
theorem reflectAnd_callsAll {p q : Pred} (hp : p.CallsAll ι η Q) (hq : p.interpret ι η = true → q.CallsAll ι η Q) :
    (reflectAnd p q).CallsAll ι η Q := by
  unfold reflectAnd
  split
  · exact hq (by simp [Pred.interpret, Pred.atomValue])
  · exact hp
  · simp [Pred.CallsAll, Pred.atomCallsAll]
  · simp [Pred.CallsAll, Pred.atomCallsAll]
  · simp only [Pred.CallsAll]; exact ⟨hp, hq⟩

/-- 真と偽を入れ替える否定は、読む位置の呼出しの条件を保つ。 -/
theorem reflectNot_callsAll {p : Pred} (hp : p.CallsAll ι η Q) : (reflectNot p).CallsAll ι η Q := by
  unfold reflectNot
  split
  · simp [Pred.CallsAll, Pred.atomCallsAll]
  · simp [Pred.CallsAll, Pred.atomCallsAll]
  · simp only [Pred.CallsAll]; exact hp

/-- 選言の列は、各項の読む位置の呼出しの条件から、条件を満たす（右の項は左が偽のときだけ読むので、各項で条件を求めれば
足りる）。 -/
theorem reflectOrList_callsAll :
    (ps : List Pred) → (∀ p ∈ ps, p.CallsAll ι η Q) → (reflectOrList ps).CallsAll ι η Q
  | [], _ => by simp [reflectOrList, Pred.CallsAll, Pred.atomCallsAll]
  | [p], h => h p (by simp)
  | p :: q :: ps, h => by
      show Pred.CallsAll ι η Q (.or p (reflectOrList (q :: ps)))
      simp only [Pred.CallsAll]
      exact ⟨h p (by simp), fun _ => reflectOrList_callsAll (q :: ps) (fun r hr => h r (List.mem_cons_of_mem _ hr))⟩

/-- 真偽値の項の述語は、項の読む位置の呼出しの条件を保つ。 -/
theorem reflectBoolAtom_callsAll {t : Term} (ht : t.CallsAll Q) : (reflectBoolAtom t).CallsAll ι η Q := by
  unfold reflectBoolAtom
  split
  · simp [Pred.CallsAll, Pred.atomCallsAll]
  · simp [Pred.CallsAll, Pred.atomCallsAll]
  · simp only [Pred.CallsAll, Pred.atomCallsAll]
    exact ⟨ht, by simp [Term.CallsAll]⟩

/-- 場合の guard を条件で包むと、条件の読む位置の呼出しと、条件が真のときの guard の読む位置の呼出しの条件を保つ。 -/
theorem ReflectSlotCase.guarded_callsAll {p : Pred} {c : ReflectSlotCase} (hp : p.CallsAll ι η Q)
    (hc : p.interpret ι η = true → c.1.CallsAll ι η Q) : (ReflectSlotCase.guarded p c).1.CallsAll ι η Q :=
  reflectAnd_callsAll hp hc

/-- 真偽値の場合の一つの組の条件（偽を除き、guard と原子の連言）は、guard の読む位置の呼出しと、guard が真のときの
項の読む位置の呼出しの条件を保つ。 -/
theorem reflectCasesPred_atom_callsAll {g : Pred} {t : Term} {q : Pred} (hg : g.CallsAll ι η Q)
    (ht : g.interpret ι η = true → t.CallsAll Q)
    (hq : (match reflectBoolAtom t with
      | .falsity => none
      | a => some (reflectAnd g a) : Option Pred) = some q) : q.CallsAll ι η Q := by
  have hA : g.interpret ι η = true → (reflectBoolAtom t).CallsAll ι η Q := fun h => reflectBoolAtom_callsAll (ht h)
  revert hq
  generalize reflectBoolAtom t = a0 at hA ⊢
  intro hq
  cases a0 <;> first | (cases hq; exact reflectAnd_callsAll hg hA) | cases hq

/-- 真偽値の場合の列が真になる条件（`reflectCasesPred?`）は、各場合の guard の読む位置の呼出しと、guard が真のときの
値の項の読む位置の呼出しの条件から、条件を満たす。 -/
theorem reflectCasesPred?_callsAll {cs : List ReflectSlotCase} {p : Pred}
    (hcs : ∀ c ∈ cs, c.1.CallsAll ι η Q ∧ (c.1.interpret ι η = true → ∀ t, c.2.1 = some t → t.CallsAll Q))
    (h : reflectCasesPred? cs = some p) : p.CallsAll ι η Q := by
  unfold reflectCasesPred? at h
  obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.mp h
  apply reflectOrList_callsAll
  intro q hq
  obtain ⟨⟨g, t⟩, hm, hq⟩ := List.mem_filterMap.mp hq
  obtain ⟨c, hc, he⟩ := reflectMapM_mem hbs (g, t) hm
  have hcc := hcs c hc
  have hgt : g.CallsAll ι η Q ∧ (g.interpret ι η = true → t.CallsAll Q) := by
    obtain ⟨cg, ct, ca⟩ := c
    dsimp only at he hcc
    split at he
    · obtain ⟨t', ht', he'⟩ := Option.map_eq_some_iff.mp he
      subst ht'
      cases he'
      exact ⟨hcc.1, fun hg => hcc.2 hg _ rfl⟩
    · cases he
  exact reflectCasesPred_atom_callsAll hgt.1 hgt.2 hq

end Surface

/-! ## 構文の整形式から、読む位置の呼出しの成分 -/

/-- 構文の整形式に通る表の行の節の列の読む位置の呼出しは、表にあり、成分が前か同じである。 -/
theorem LogicDefs.clausesCallsAll_component_of_wellFormed {L : LogicDefs}
    (h : Surface.LogicDefs.reflectWellFormedOk L = true) {f : FunName} {d : LogicDef} (hd : L.lookup f = some d)
    (ι : SymbolModel) (η : ObservationEnvModel) :
    LogicDefs.ClausesCallsAll ι η (fun g _ _ => ∃ dg, L.lookup g = some dg ∧ dg.component ≤ d.component) d.clauses := by
  obtain ⟨before, after, eq, _⟩ := List.lookup_eq_some_iff.mp hd
  have hm : (f, d) ∈ L := by rw [eq]; exact List.mem_append_right _ List.mem_cons_self
  simp only [Surface.LogicDefs.reflectWellFormedOk, Bool.and_eq_true, List.all_eq_true] at h
  have hcl := (h.2 (f, d) hm).1.1.1.1.2
  refine LogicDefs.clausesCallsAll_of_reflectCalls _ ?_
  intro c hc g hg
  have hgc := hcl c hc g hg
  cases hlk : L.lookup g with
  | none => simp [hlk] at hgc
  | some dg =>
    simp only [hlk, Option.map_some, decide_eq_true_eq] at hgc
    exact ⟨dg, rfl, hgc⟩

/-! ## 評価の guard -/

/-- 連言の列の解釈が真であることは、全ての項の解釈が真であることと同じである。 -/
theorem Pred.interpret_ofConjuncts_eq_true_iff (ι : SymbolModel) (η : ObservationEnvModel) :
    (ps : List Pred) → (Pred.ofConjuncts ps).interpret ι η = true ↔ ∀ p ∈ ps, p.interpret ι η = true
  | [] => by simp [Pred.ofConjuncts, Pred.interpret, Pred.atomValue]
  | [p] => by simp [Pred.ofConjuncts]
  | p :: q :: ps => by
      have ih := Pred.interpret_ofConjuncts_eq_true_iff ι η (q :: ps)
      simp only [Pred.ofConjuncts, Pred.interpret, Bool.and_eq_true] at ih ⊢
      rw [ih]
      simp

/-- 表の評価の guard の条件: 行の引数の篩が全て真なら、評価の guard も真である。 -/
def LogicDefs.EvalGuardOk (L : LogicDefs) : Prop :=
  ∀ f d, L.lookup f = some d → ∀ (ι : SymbolModel) (η : ObservationEnvModel),
    (∀ p ∈ d.argumentRefinements, p.interpret ι η = true) → d.evalGuard.interpret ι η = true

namespace Surface

/-- 宣言の引数の篩が全て真なら、評価の guard（同じ成分の関数を呼ぶ連言の項を除いた連言）も真である。 -/
theorem Program.reflectArgumentGuard_interpret {p : Program} {U : ReflectUniverse} {f : FunName} {d : FunDecl}
    {ι : SymbolModel} {η : ObservationEnvModel} (h : ∀ q ∈ d.argumentRefinements, q.interpret ι η = true) :
    (p.reflectArgumentGuard U f d).interpret ι η = true := by
  unfold Program.reflectArgumentGuard
  rw [Pred.interpret_ofConjuncts_eq_true_iff]
  intro q hq
  simp only [Program.reflectArgumentConjuncts, List.mem_flatMap, List.mem_map, List.mem_filter] at hq
  obtain ⟨⟨i, a⟩, hia, r, ⟨hr, _⟩, rfl⟩ := hq
  have hm : Pred.ofConjuncts (a.refinementPredicates.map (predBind (argumentRefinementEnv d.params.length i))) ∈
      d.argumentRefinements := by
    simp only [FunDecl.argumentRefinements, List.mem_map]
    exact ⟨(i, a), hia, rfl⟩
  exact (Pred.interpret_ofConjuncts_eq_true_iff ι η _).mp (h _ hm) _ (List.mem_map.mpr ⟨r, hr, rfl⟩)

/-- 定義の表の行の引数の篩と評価の guard は、宣言の引数の篩と評価の guard である。 -/
theorem Program.reflectDefRow?_guards {formation : CheckFormation.Input} {guideOf : FunName → Option Check.Guide}
    {p : Program} {U : ReflectUniverse} {R : ReflectEnv} {choice : FunName → Option DefaultMeasureChoice}
    {f : FunName} {r : LogicDef} (h : p.reflectDefRow? formation guideOf U R choice f = some r) :
    ∃ d, p.defs f = some d ∧ r.argumentRefinements = d.toFunDecl.argumentRefinements ∧
      r.evalGuard = p.reflectArgumentGuard U f d.toFunDecl := by
  unfold Program.reflectDefRow? at h
  split at h
  · cases h
  · obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
    subst h
    exact ⟨d, hd, rfl, rfl⟩

/-- 定義の表（`Program.reflectDefsWith`）は、評価の guard の条件を満たす。 -/
theorem Program.reflectDefsWith_evalGuardOk {formation : CheckFormation.Input}
    {guideOf : FunName → Option Check.Guide} {p : Program} {U : ReflectUniverse} {R : ReflectEnv}
    {choice : FunName → Option DefaultMeasureChoice} :
    LogicDefs.EvalGuardOk (p.reflectDefsWith formation guideOf U R choice) := by
  intro f r hr ι η h
  obtain ⟨before, after, eq, _⟩ := List.lookup_eq_some_iff.mp hr
  have hm : (f, r) ∈ p.reflectDefsWith formation guideOf U R choice := by
    rw [eq]; exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨_, hrow⟩ := Program.reflectDefsWith_mem hm
  obtain ⟨d, _, ha, hg⟩ := Program.reflectDefRow?_guards hrow
  rw [hg]
  exact Program.reflectArgumentGuard_interpret (by rw [← ha]; exact h)

/-- 実入口の定義の表は、評価の guard の条件を満たす。 -/
theorem Program.reflectDefs_evalGuardOk (q : Check.Input) (p : Program) : LogicDefs.EvalGuardOk (p.reflectDefs q) :=
  Program.reflectDefsWith_evalGuardOk

end Surface

/-! ## 停止の義務の意味と呼出しの対応 -/

/-- 停止の義務の呼出しの署名: 呼出しの写し（`Surface.ReflectTermEnv.call?`）と同じく、呼ばれる側の行の引数と結果の型の
篩を消した型を、義務の型引数の篩を消した型で具体化した署名。 -/
def MetricObligation.callSig? (dg : LogicDef) (ob : MetricObligation) : Option SymbolSig :=
  let es := ob.typeArgs.map Ty.erase
  (dg.params.mapM fun (a : Ty) => a.erase.inst es).bind fun want =>
    (dg.ret.erase.inst es).map fun res => Surface.reflectInstSig es want res

/-- 停止の義務の意味: 表の各行の各停止の義務について、呼ぶ側の型引数の列が適格で、引数が代入した引数の型の数学の
意味を満たし、評価の guard が真で、前の成分の関数の適用が停止して結果の篩が成り立ち、義務の経路の条件が全て真なら、
義務の呼出しの署名で読む義務の引数で、呼ばれる側の measure（呼ばれる側の型引数の割当で読む）が 0 以上で呼ぶ側の measure
より小さい。前の成分の停止は、前の成分の関数を定義の式で展開するために置く。停止の義務の証明書の健全性から満たす形として
置く（ここでは前提）。 -/
def LogicDefs.ObligationsDecrease (cons : ConName → Option ConDecl) (L : LogicDefs) : Prop :=
  ∀ f d (ts : List Ty) (os : List (Option Observation)), L.lookup f = some d →
    ts.length = d.tparams → (∀ t ∈ ts, t.WF 0 0 0) → (∀ t ∈ ts, t.Ordinary) →
    MathArgs cons (L.standardModel.withTypeArgs (Ty.typeArgSorts ts)) (d.params.map (·.subst ts [])) os →
    d.evalGuard.interpret (L.standardModel.withTypeArgs (Ty.typeArgSorts ts)) (ObservationEnvModel.ofArgs os) = true →
    (∀ g dg ts' os', L.lookup g = some dg → dg.component < d.component →
      (L.ArgsPre cons L.standardModel g ts' os' → ∃ N o, L.evalFuel N g (Ty.typeArgSorts ts') os' = some o) ∧
        L.ResultHoldsAt cons L.standardModel g ts' os') →
    ∀ ob ∈ d.obligations, ∀ dg sig, L.lookup ob.callee = some dg → ob.callSig? dg = some sig →
      (∀ p ∈ ob.path,
        p.interpret (L.standardModel.withTypeArgs (Ty.typeArgSorts ts)) (ObservationEnvModel.ofArgs os) = true) →
      d.MeasureDecreasesBetween dg (L.standardModel.withTypeArgs (Ty.typeArgSorts ts))
        (L.standardModel.withTypeArgs (sig.resolvedTypeArgs (L.standardModel.withTypeArgs (Ty.typeArgSorts ts))))
        os (symArgs (L.standardModel.withTypeArgs (Ty.typeArgSorts ts)) (ObservationEnvModel.ofArgs os)
          sig.arguments ob.arguments)

/-- 読む位置の同じ成分の呼出しの対応: 呼ばれる側が表にあって行 `d` と同じ成分なら、呼出しの引数の項と署名が同じで、
経路の条件がその位置で全て真の停止の義務が行 `d` にある。 -/
def LogicDefs.CallCovered (L : LogicDefs) (d : LogicDef) (ι : SymbolModel) (η : ObservationEnvModel) : CallCond :=
  fun g sig args => ∀ dg, L.lookup g = some dg → dg.component = d.component →
    ∃ ob ∈ d.obligations, ob.callee = g ∧ ob.arguments = args ∧ ob.callSig? dg = some sig ∧
      ∀ p ∈ ob.path, p.interpret ι η = true

/-- 表の全ての行で、節の列の読む位置の同じ成分の呼出しが停止の義務に対応する（行の引数の観測と型引数の sort の列の
全てで）。 -/
def LogicDefs.CallsCovered (L : LogicDefs) : Prop :=
  ∀ f d, L.lookup f = some d → ∀ (τs : List (Option «Sort»)) (os : List (Option Observation)),
    LogicDefs.ClausesCallsAll (L.standardModel.withTypeArgs τs) (ObservationEnvModel.ofArgs os)
      (L.CallCovered d (L.standardModel.withTypeArgs τs) (ObservationEnvModel.ofArgs os)) d.clauses

/-- 読む位置の呼出しの引数が、呼ばれる側の前提を満たす（型引数の列は、署名の型引数の sort の列に落ちるもの）。 -/
def LogicDefs.CallArgsPre (cons : ConName → Option ConDecl) (L : LogicDefs) (ι : SymbolModel)
    (η : ObservationEnvModel) : CallCond :=
  fun g sig args => ∃ ts' : List Ty, Ty.typeArgSorts ts' = sig.resolvedTypeArgs ι ∧
    L.ArgsPre cons L.standardModel g ts' (symArgs ι η sig.arguments args)

/-- 本体の意味: 前提を満たす適用で、順位の小さい適用の停止と結果の篩を仮定すれば、節の列の読む位置の呼出しの引数は
呼ばれる側の前提を満たし、節の値は代入した結果の型の数学の意味を満たす。順位の小さい適用の停止は、本体の読みで呼ばれる
側を定義の式で展開するために置く。本体の数学の読みの導出の健全性から満たす形として置く（ここでは前提）。 -/
def LogicDefs.BodyMeaning (cons : ConName → Option ConDecl) (L : LogicDefs) : Prop :=
  ∀ f ts os d, L.lookup f = some d → ts.length = d.tparams → (∀ t ∈ ts, t.WF 0 0 0) → (∀ t ∈ ts, t.Ordinary) →
    MathArgs cons (L.standardModel.withTypeArgs (Ty.typeArgSorts ts)) (d.params.map (·.subst ts [])) os →
    (∀ p ∈ d.argumentRefinements,
      p.interpret (L.standardModel.withTypeArgs (Ty.typeArgSorts ts)) (ObservationEnvModel.ofArgs os) = true) →
    (∀ g ts' os', RankLt (L.fuelRank g (Ty.typeArgSorts ts') os') (L.fuelRank f (Ty.typeArgSorts ts) os) →
      (L.ArgsPre cons L.standardModel g ts' os' → ∃ N o, L.evalFuel N g (Ty.typeArgSorts ts') os' = some o) ∧
        L.ResultHoldsAt cons L.standardModel g ts' os') →
    LogicDefs.ClausesCallsAll (L.standardModel.withTypeArgs (Ty.typeArgSorts ts)) (ObservationEnvModel.ofArgs os)
        (L.CallArgsPre cons (L.standardModel.withTypeArgs (Ty.typeArgSorts ts)) (ObservationEnvModel.ofArgs os))
        d.clauses ∧
      MathMeaning cons (L.standardModel.withTypeArgs (Ty.typeArgSorts ts)) (ObservationEnvModel.ofArgs os)
        (d.ret.subst ts [])
        (LogicDefs.clausesValue (L.standardModel.withTypeArgs (Ty.typeArgSorts ts)) (ObservationEnvModel.ofArgs os)
          d.clauses)

/-- 帰納の一歩の導出: 構文の整形式に通る表で、評価の guard の条件、停止の義務の意味、読む位置の同じ成分の呼出しの
対応、本体の意味が成り立てば、帰納の一歩が成り立つ。 -/
theorem LogicDefs.resultStep_of_obligations {cons : ConName → Option ConDecl} {L : LogicDefs}
    (hwf : Surface.LogicDefs.reflectWellFormedOk L = true) (hev : L.EvalGuardOk)
    (hdec : L.ObligationsDecrease cons) (hcov : L.CallsCovered) (hbody : L.BodyMeaning cons) :
    L.ResultStep cons := by
  intro f ts os d hd hl hw ho hargs hrefs IH
  obtain ⟨hcallArgs, hmean⟩ := hbody f ts os d hd hl hw ho hargs hrefs IH
  refine ⟨?_, hmean⟩
  have hcomp := LogicDefs.clausesCallsAll_component_of_wellFormed hwf hd
    (L.standardModel.withTypeArgs (Ty.typeArgSorts ts)) (ObservationEnvModel.ofArgs os)
  have hcov' := hcov f d hd (Ty.typeArgSorts ts) os
  have hall := LogicDefs.ClausesCallsAll.mono₂ (Q := fun g sig args =>
      (∃ dg, L.lookup g = some dg ∧ dg.component ≤ d.component) ∧
        L.CallCovered d (L.standardModel.withTypeArgs (Ty.typeArgSorts ts)) (ObservationEnvModel.ofArgs os) g sig args)
    (fun _ _ _ h₁ h₂ => ⟨h₁, h₂⟩) _ hcomp hcov'
  have hall' := LogicDefs.ClausesCallsAll.mono₂ (Q := fun g sig args =>
      ((∃ dg, L.lookup g = some dg ∧ dg.component ≤ d.component) ∧
        L.CallCovered d (L.standardModel.withTypeArgs (Ty.typeArgSorts ts)) (ObservationEnvModel.ofArgs os) g sig args) ∧
      L.CallArgsPre cons (L.standardModel.withTypeArgs (Ty.typeArgSorts ts)) (ObservationEnvModel.ofArgs os) g sig args)
    (fun _ _ _ h₁ h₂ => ⟨h₁, h₂⟩) _ hall hcallArgs
  have hev' := hev f d hd _ _ hrefs
  have hearlier : ∀ g dg ts' os', L.lookup g = some dg → dg.component < d.component →
      (L.ArgsPre cons L.standardModel g ts' os' → ∃ N o, L.evalFuel N g (Ty.typeArgSorts ts') os' = some o) ∧
        L.ResultHoldsAt cons L.standardModel g ts' os' :=
    fun g dg ts' os' hg hlt => IH g ts' os' (LogicDefs.fuelRank_lt_of_component hd hg hlt)
  refine LogicDefs.clausesCallsOk_of_callsAll ?_ _ hall'
  rintro n sig args ⟨⟨⟨dg, hdg, hle⟩, hcovn⟩, ts', hts', hpre⟩
  have hrank : RankLt (L.fuelRank n (Ty.typeArgSorts ts')
      (symArgs (L.standardModel.withTypeArgs (Ty.typeArgSorts ts)) (ObservationEnvModel.ofArgs os) sig.arguments args))
      (L.fuelRank f (Ty.typeArgSorts ts) os) := by
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · exact LogicDefs.fuelRank_lt_of_component hd hdg hlt
    · obtain ⟨ob, hob, hcal, harg, hsig, hpath⟩ := hcovn dg hdg heq
      have hdg' : L.lookup ob.callee = some dg := by rw [hcal]; exact hdg
      have hdecr := hdec f d ts os hd hl hw ho hargs hev' hearlier ob hob dg sig hdg' hsig hpath
      rw [harg] at hdecr
      rw [hts']
      exact LogicDefs.fuelRank_lt_of_decreases hd hdg heq hdecr
  obtain ⟨N, o, hN⟩ := (IH n ts' _ hrank).1 hpre
  refine ⟨N, ?_⟩
  rw [← hts', hN]
  rfl

/-- 帰納の一歩の導出を、停止と結果の篩の行の成り立ちへつなぐ形: 同じ前提の下で、前提を満たす適用は停止し、全ての関数の
結果の篩の行は標準のモデルで成り立つ。 -/
theorem LogicDefs.resultsHold_of_obligations {cons : ConName → Option ConDecl} {L : LogicDefs}
    (hwf : Surface.LogicDefs.reflectWellFormedOk L = true) (hev : L.EvalGuardOk)
    (hdec : L.ObligationsDecrease cons) (hcov : L.CallsCovered) (hbody : L.BodyMeaning cons) :
    ∀ f ts os, (L.ArgsPre cons L.standardModel f ts os → ∃ N o, L.evalFuel N f (Ty.typeArgSorts ts) os = some o) ∧
      L.ResultHoldsAt cons L.standardModel f ts os :=
  LogicDefs.resultsHold_of_steps (LogicDefs.resultStep_of_obligations hwf hev hdec hcov hbody)

/-- 実入口の表の検査に通るプログラムの定義の表で、停止の義務の意味、読む位置の同じ成分の呼出しの対応、本体の意味が
成り立てば、前提を満たす適用は停止し、結果の篩の行は標準のモデルで成り立つ。構文の整形式は表の検査から、評価の guard の
条件は行の作り方から出る。 -/
theorem Surface.Program.resultsHold_of_tableOk {cons : ConName → Option ConDecl} {q : Check.Input}
    {p : Surface.Program} (htable : p.reflectTableOk q = true)
    (hdec : (p.reflectDefs q).ObligationsDecrease cons) (hcov : (p.reflectDefs q).CallsCovered)
    (hbody : (p.reflectDefs q).BodyMeaning cons) :
    ∀ f ts os, ((p.reflectDefs q).ArgsPre cons (p.reflectDefs q).standardModel f ts os →
        ∃ N o, (p.reflectDefs q).evalFuel N f (Ty.typeArgSorts ts) os = some o) ∧
      (p.reflectDefs q).ResultHoldsAt cons (p.reflectDefs q).standardModel f ts os :=
  LogicDefs.resultsHold_of_obligations (Bool.and_eq_true_iff.mp htable).2
    (Surface.Program.reflectDefs_evalGuardOk q p) hdec hcov hbody

/-! ## 本体の検査の範囲の measure の項 -/

/-- 行の measure から、本体の検査の範囲（`ResultScope.recursion`）の measure の項を作る。`n` は仮引数の数、`params` は
仮引数の型。`decreases` の項はそのまま、既定のリストの長さは仮引数の型の位置（`Ty.reflectSlot`）が `.fixed .list` の
ときの長さの項、既定の値の大きさは位置が `.fixed .data` か `.fixed .list` のときの、その位置から選んだ署名の大きさの項
（`DefaultMeasureChoice.fits` が受ける場合と同じ）。仮引数の変数の番号は、最後の仮引数が 0。 -/
def LogicDef.measureTerm? (n : Nat) (params : List Ty) : MeasureKind → Option Term
  | .metric e => some e
  | .listLength i =>
    match params[i]? with
    | some a =>
      match a.reflectSlot with
      | .fixed .list => some (.measure .listLength (.var (n - 1 - i)))
      | _ => none
    | none => none
  | .dataSize i =>
    match params[i]? with
    | some a =>
      match a.reflectSlot with
      | .fixed .data => some (.app (.builtin .dataSize) (dataSizeSig .data) [some (.var (n - 1 - i))])
      | .fixed .list => some (.app (.builtin .dataSize) (dataSizeSig .list) [some (.var (n - 1 - i))])
      | _ => none
    | none => none

/-- 既定の measure の選択が仮引数の型に合えば（`DefaultMeasureChoice.fits`）、選んだ measure の項がある。 -/
theorem Surface.DefaultMeasureChoice.measureTerm?_isSome {d : Surface.FunDecl} {c : DefaultMeasureChoice}
    (h : c.fits d = true) :
    (LogicDef.measureTerm? d.params.length d.params (c.toMeasure d.params.length)).isSome = true := by
  cases c with
  | integerArg i => simp [DefaultMeasureChoice.toMeasure, LogicDef.measureTerm?]
  | listArg i =>
    simp only [DefaultMeasureChoice.fits] at h
    simp only [DefaultMeasureChoice.toMeasure, LogicDef.measureTerm?]
    cases hp : d.params[i]? with
    | none => simp [hp] at h
    | some a =>
      cases hs : a.reflectSlot with
      | fixed s => cases s <;> simp_all
      | tvar _ => simp_all
      | unobserved => simp_all
  | dataArg i =>
    simp only [DefaultMeasureChoice.fits] at h
    simp only [DefaultMeasureChoice.toMeasure, LogicDef.measureTerm?]
    cases hp : d.params[i]? with
    | none => simp [hp] at h
    | some a =>
      cases hs : a.reflectSlot with
      | fixed s => cases s <;> simp_all
      | tvar _ => simp_all
      | unobserved => simp_all

/-- 引数の環境で、`i` 番目の仮引数の変数（番号 `n - 1 - i`）は `i` 番目の引数の観測を読む。 -/
theorem Term.interpret_var_ofArgs (ι : SymbolModel) {os : List (Option Observation)} {i : Nat} (hi : i < os.length) :
    (Term.var (os.length - 1 - i)).interpret ι (ObservationEnvModel.ofArgs os) = (os[i]?).join := by
  simp only [Term.interpret, ObservationEnvModel.ofArgs]
  rw [List.getElem?_reverse (by omega)]
  have h : os.length - 1 - (os.length - 1 - i) = i := by omega
  rw [h]

/-- 篩を持つ型の位置が固定の sort なら、型の代入の後も同じ位置である。 -/
theorem Ty.reflectSlot_subst_of_fixed {a : Ty} {s : «Sort»} (h : a.reflectSlot = .fixed s) (ts : List Ty) :
    (a.subst ts []).reflectSlot = .fixed s :=
  (Surface.Ty.reflectSlot_fixed_iff _).mpr
    (Ty.sort?_subst_of ((Surface.Ty.reflectSlot_fixed_iff a).mp h) ts)

/-- リストの sort の観測は、リストの値である。 -/
theorem Observation.eq_listValue_of_sort {o : Observation} (h : o.sort = .list) : ∃ xs, o = .listValue xs := by
  cases o <;> simp_all [Observation.sort]

/-- 本体の検査の範囲の measure の項の値は、行の measure の値である（`ScopeHoldsAt.of_fuelRank` の `hrec` の二つ目の
形）。項は代入の前の仮引数の型の列 `as` の位置で選び、引数は代入した型の数学の意味を満たす。 -/
theorem LogicDef.measureAt_of_measureTerm? {d : LogicDef} {cons : ConName → Option ConDecl} {ι ι' : SymbolModel}
    {as : List Ty} {ts : List Ty} {os : List (Option Observation)} {m : Term}
    (hm : LogicDef.measureTerm? as.length as d.measure = some m)
    (hargs : MathArgs cons ι' (as.map (·.subst ts [])) os) :
    ∀ n : Int, m.interpret ι (ObservationEnvModel.ofArgs os) = some (.integer n) → d.measureAt ι os = some n := by
  intro n hn
  have hlen : as.length = os.length := by rw [← List.length_map (f := fun a : Ty => a.subst ts []), hargs.1]
  cases hd : d.measure with
  | metric e =>
    rw [hd] at hm
    simp only [LogicDef.measureTerm?, Option.some.injEq] at hm
    subst hm
    exact LogicDef.measureAt_metric_of_interpret hd hn
  | listLength i =>
    rw [hd] at hm
    simp only [LogicDef.measureTerm?] at hm
    cases hp : as[i]? with
    | none => simp [hp] at hm
    | some a =>
      simp only [hp] at hm
      have hi : i < os.length := by
        rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hp).1
      have hv := Term.interpret_var_ofArgs ι hi
      have hpa : (as.map (·.subst ts []))[i]? = some (a.subst ts []) := by simp [hp]
      cases hs : a.reflectSlot with
      | fixed s =>
        simp only [hs] at hm
        have hsl : s = .list := by cases s <;> simp_all
        subst hsl
        simp only [Option.some.injEq] at hm
        subst hm
        have hs' := Ty.reflectSlot_subst_of_fixed hs ts
        obtain ⟨o, ho⟩ : ∃ o, os[i]? = some o := ⟨os[i], List.getElem?_eq_getElem hi⟩
        have hmean := hargs.2 i _ o hpa ho
        obtain ⟨ob, hob, hsort⟩ := hmean.observed ((Surface.Ty.reflectSlot_fixed_iff _).mp hs')
        obtain ⟨xs, rfl⟩ := Observation.eq_listValue_of_sort hsort
        have hj : (os[i]?).join = some (.listValue xs) := by rw [ho, hob]; rfl
        rw [hlen] at hn
        obtain ⟨h1, h2⟩ := LogicDef.measureAt_listLength_term hd hj hv
        rw [h1] at hn
        simp only [Option.some.injEq, Observation.integer.injEq] at hn
        rw [← hn]
        exact h2
      | tvar _ => simp [hs] at hm
      | unobserved => simp [hs] at hm
  | dataSize i =>
    rw [hd] at hm
    simp only [LogicDef.measureTerm?] at hm
    cases hp : as[i]? with
    | none => simp [hp] at hm
    | some a =>
      simp only [hp] at hm
      have hi : i < os.length := by
        rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hp).1
      have hv := Term.interpret_var_ofArgs ι hi
      have hpa : (as.map (·.subst ts []))[i]? = some (a.subst ts []) := by simp [hp]
      cases hs : a.reflectSlot with
      | fixed s =>
        simp only [hs] at hm
        have hs' := Ty.reflectSlot_subst_of_fixed hs ts
        have hsd : s = .data ∨ s = .list := by cases s <;> simp_all
        have hmeq : m = .app (.builtin .dataSize) (dataSizeSig s) [some (.var (as.length - 1 - i))] := by
          rcases hsd with rfl | rfl <;> simp_all
        subst hmeq
        rw [hlen] at hn
        obtain ⟨k, hk, hk'⟩ := LogicDef.measureAt_dataSize_of_mathArgs hd hargs hpa hs' hsd hv
        rw [hk] at hn
        simp only [Option.some.injEq, Observation.integer.injEq] at hn
        rw [← hn]
        exact hk'
      | tvar _ => simp [hs] at hm
      | unobserved => simp [hs] at hm

/-! ## 例: 停止の義務を持つ自己再帰 -/

namespace ResultStepExample

open TerminatesExample (intSig)

/-- `cd(n) = if n <= 0 then 0 else cd(n - 1)`（`decreases n`）の停止の義務: 呼出しの引数は `n - 1`、経路の条件は
`not (n <= 0)`。 -/
def obl : MetricObligation :=
  { callee := "cd", arguments := [some (.add (.var 0) (.integer (-1)))], path := [.not (.le (.var 0) (.integer 0))] }

/-- 停止の義務を一つ持つ `cd` の行。 -/
def cdRow : LogicDef := { TerminatesExample.cdRow with obligations := [obl] }

def table : LogicDefs := [("cd", cdRow)]

theorem lookup_cd {f : FunName} {d : LogicDef} (h : table.lookup f = some d) : f = "cd" ∧ d = cdRow := by
  obtain ⟨before, after, eq, _⟩ := List.lookup_eq_some_iff.mp h
  have hm : (f, d) ∈ table := by rw [eq]; exact List.mem_append_right _ List.mem_cons_self
  simp only [table, List.mem_singleton, Prod.mk.injEq] at hm
  exact hm

theorem wellFormed : Surface.LogicDefs.reflectWellFormedOk table = true := by decide

theorem evalGuardOk : table.EvalGuardOk := by
  intro f d hd ι η _
  obtain ⟨_, rfl⟩ := lookup_cd hd
  rfl

theorem callSig_obl : obl.callSig? cdRow = some intSig := by
  simp [MetricObligation.callSig?, cdRow, TerminatesExample.cdRow, obl, Ty.erase, ErasedTy.inst,
    Surface.reflectInstSig, intSig, ErasedTy.reflectSlot, ErasedTy.reflectResultData]

theorem intMeaning (cons : ConName → Option ConDecl) (ι : SymbolModel) (η : ObservationEnvModel) (k : Int) :
    MathMeaning cons ι η (.base .integer) (some (.integer k)) :=
  .mk (.sorted rfl (by decide) (by decide) rfl) (by simp [Ty.norm, Ty.refinementPredicates])

theorem alignInt_meaning (cons : ConName → Option ConDecl) (ι : SymbolModel) (η : ObservationEnvModel)
    (x : Option Observation) : MathMeaning cons ι η (.base .integer) (Observation.alignTo (some .integer) x) := by
  cases x with
  | none => exact intMeaning cons ι η 0
  | some o =>
    by_cases h : o.sort = .integer
    · obtain ⟨k, rfl⟩ : ∃ k, o = .integer k := by cases o <;> simp_all [Observation.sort]
      exact intMeaning cons ι η k
    · simp only [Observation.alignTo, h, ↓reduceIte]
      exact intMeaning cons ι η 0

theorem params_subst (ts : List Ty) : cdRow.params.map (·.subst ts []) = [.base .integer] := rfl

theorem mathArgs_int {cons : ConName → Option ConDecl} {ι : SymbolModel} {os : List (Option Observation)}
    (h : MathArgs cons ι [.base .integer] os) : ∃ m : Int, os = [some (.integer m)] := by
  obtain ⟨hl, hm⟩ := h
  match os, hl with
  | [o], _ =>
    obtain ⟨ob, rfl, hs⟩ := (hm 0 _ o rfl rfl).observed (s := .integer) rfl
    obtain ⟨k, rfl⟩ : ∃ k, ob = .integer k := by cases ob <;> simp_all [Observation.sort]
    exact ⟨k, rfl⟩

theorem mathArgs_of_int (cons : ConName → Option ConDecl) (ι : SymbolModel) (m : Int) :
    MathArgs cons ι [.base .integer] [some (.integer m)] := by
  refine ⟨rfl, ?_⟩
  intro i a o ha ho
  match i, ha, ho with
  | 0, ha, ho =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at ha ho
    subst ha ho
    exact intMeaning cons ι _ m

theorem guard_le (ι : SymbolModel) (m : Int) :
    (Pred.le (.var 0) (.integer 0)).interpret ι (ObservationEnvModel.ofArgs [some (.integer m)]) = decide (m ≤ 0) :=
  rfl

/-- 停止の義務の意味（ここでは手で示す。証明書の健全性から満たす形の例）。 -/
theorem decrease (cons : ConName → Option ConDecl) : table.ObligationsDecrease cons := by
  intro f d ts os hd _ _ _ hargs _ _ ob hob dg sig hdg hsig hpath
  obtain ⟨rfl, rfl⟩ := lookup_cd hd
  simp only [cdRow, List.mem_singleton] at hob
  subst hob
  obtain ⟨_, rfl⟩ := lookup_cd hdg
  rw [callSig_obl, Option.some.injEq] at hsig
  subst hsig
  rw [params_subst] at hargs
  obtain ⟨m, rfl⟩ := mathArgs_int hargs
  have hp := hpath _ (List.mem_singleton_self _)
  have hnot : ¬ m ≤ 0 := by
    have : (!(Pred.le (.var 0) (.integer 0)).interpret
        (table.standardModel.withTypeArgs (Ty.typeArgSorts ts)) (ObservationEnvModel.ofArgs [some (.integer m)])) =
        true := hp
    rw [guard_le] at this
    simpa using this
  exact ⟨m + -1, m, rfl, rfl, by omega, by omega⟩

/-- 読む位置の同じ成分の呼出しは、停止の義務に対応する（呼出しは二つ目の節の結果にだけあり、その節の guard が義務の
経路の条件である）。 -/
theorem covered : table.CallsCovered := by
  intro f d hd τs os
  obtain ⟨rfl, rfl⟩ := lookup_cd hd
  simp only [cdRow, TerminatesExample.cdRow, LogicDefs.ClausesCallsAll, Pred.CallsAll, Pred.atomCallsAll,
    Term.CallsAll, Term.SlotsCallsAll, and_self, true_and]
  split
  · trivial
  · rename_i hg1
    split
    · rename_i hg2
      intro dg hdg _
      obtain ⟨_, rfl⟩ := lookup_cd hdg
      exact ⟨obl, List.mem_singleton_self _, rfl, rfl, callSig_obl, fun p hp => by
        simp only [obl, List.mem_singleton] at hp
        subst hp
        exact hg2⟩
    · trivial

/-- 本体の意味（ここでは手で示す。本体の数学の読みの導出の健全性から満たす形の例）。 -/
theorem body (cons : ConName → Option ConDecl) : table.BodyMeaning cons := by
  intro f ts os d hd hl _ _ hargs _ _
  obtain ⟨rfl, rfl⟩ := lookup_cd hd
  rw [params_subst] at hargs
  obtain ⟨m, rfl⟩ := mathArgs_int hargs
  have hts : ts = [] := List.eq_nil_of_length_eq_zero hl
  subst hts
  refine ⟨?_, ?_⟩
  · simp only [cdRow, TerminatesExample.cdRow, LogicDefs.ClausesCallsAll, Pred.CallsAll, Pred.atomCallsAll,
      Term.CallsAll, Term.SlotsCallsAll, and_self, true_and]
    split
    · trivial
    · split
      · refine ⟨[], rfl, cdRow, rfl, rfl, by simp, by simp, ?_, by simp [cdRow, TerminatesExample.cdRow]⟩
        exact mathArgs_of_int cons _ (m + -1)
      · trivial
  · show MathMeaning cons _ _ (.base .integer) _
    simp only [cdRow, TerminatesExample.cdRow, LogicDefs.clausesValue]
    split
    · exact intMeaning cons _ _ 0
    · split
      · exact alignInt_meaning cons _ _ _
      · rename_i h1 h2
        exfalso
        apply h2
        show (!(Pred.le (.var 0) (.integer 0)).interpret _ _) = true
        simpa using h1

/-- 全ての整数で `cd` は停止し、結果の篩の行（結果は整数）は標準のモデルで成り立つ。 -/
theorem cd_holds (cons : ConName → Option ConDecl) (n : Int) :
    (∃ N o, table.evalFuel N "cd" [] [some (.integer n)] = some o) ∧
      table.ResultHoldsAt cons table.standardModel "cd" [] [some (.integer n)] := by
  have h := LogicDefs.resultsHold_of_obligations wellFormed evalGuardOk (decrease cons) covered (body cons)
    "cd" [] [some (.integer n)]
  exact ⟨h.1 ⟨cdRow, rfl, rfl, by simp, by simp, mathArgs_of_int cons _ n, by simp [cdRow, TerminatesExample.cdRow]⟩,
    h.2⟩

end ResultStepExample

/-! ## 例: 停止の義務の意味で前の成分の関数を定義の式で展開する -/

namespace EarlierUnfoldExample

open TerminatesExample (intSig)

/-- `dec(n) = n - 1`（前の成分の、再帰しない関数）。 -/
def decRow : LogicDef :=
  { TerminatesExample.cdRow with
    clauses := [{ guard := .truth, result := .add (.var 0) (.integer (-1)) }],
    measure := .metric (.integer 0), obligations := [] }

/-- 呼出し `dec(n)`。 -/
def decCall : Term := .app (.defined "dec") intSig [some (.var 0)]

/-- `h(n) = if n <= 0 then 0 else h(dec(n))`（`decreases n`）の停止の義務: 呼出しの引数は `dec(n)`、経路の条件は
`not (n <= 0)`。 -/
def hObl : MetricObligation :=
  { callee := "h", arguments := [some decCall], path := [.not (.le (.var 0) (.integer 0))] }

/-- 後の成分の `h` の行。 -/
def hRow : LogicDef :=
  { TerminatesExample.cdRow with
    clauses := [{ guard := .le (.var 0) (.integer 0), result := .integer 0 },
      { guard := .not (.le (.var 0) (.integer 0)), result := .app (.defined "h") intSig [some decCall] }],
    component := 1, obligations := [hObl] }

def table : LogicDefs := [("dec", decRow), ("h", hRow)]

theorem lookup_table {f : FunName} {d : LogicDef} (h : table.lookup f = some d) :
    (f = "dec" ∧ d = decRow) ∨ (f = "h" ∧ d = hRow) := by
  obtain ⟨before, after, eq, _⟩ := List.lookup_eq_some_iff.mp h
  have hm : (f, d) ∈ table := by rw [eq]; exact List.mem_append_right _ List.mem_cons_self
  simp only [table, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  exact hm

theorem wellFormed : Surface.LogicDefs.reflectWellFormedOk table = true := by decide

theorem callSig_h : hObl.callSig? hRow = some intSig := by
  simp [MetricObligation.callSig?, hRow, TerminatesExample.cdRow, hObl, Ty.erase, ErasedTy.inst,
    Surface.reflectInstSig, intSig, ErasedTy.reflectSlot, ErasedTy.reflectResultData]

/-- 停止の義務の意味: 義務の引数 `dec(n)` の値は、前の成分の `dec` の停止（停止の義務の意味の前の成分の仮定の停止の
半分）から定義の式で `n - 1` と読め、経路の条件 `not (n <= 0)` の下で measure が減る。 -/
theorem decrease (cons : ConName → Option ConDecl) : table.ObligationsDecrease cons := by
  intro f d ts os hd hl _ _ hargs _ hearlier ob hob dg sig hdg hsig hpath
  rcases lookup_table hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [decRow] at hob
  · simp only [hRow, List.mem_singleton] at hob
    subst hob
    rcases lookup_table hdg with ⟨hc, _⟩ | ⟨_, rfl⟩
    · simp [hObl] at hc
    · rw [callSig_h, Option.some.injEq] at hsig
      subst hsig
      have hts : ts = [] := List.eq_nil_of_length_eq_zero hl
      subst hts
      rw [show hRow.params.map (·.subst ([] : List Ty) []) = [.base .integer] from rfl] at hargs
      obtain ⟨m, rfl⟩ := ResultStepExample.mathArgs_int hargs
      have hp := hpath _ (List.mem_singleton_self _)
      have hnot : ¬ m ≤ 0 := by
        have : (!(Pred.le (.var 0) (.integer 0)).interpret
            (table.standardModel.withTypeArgs (Ty.typeArgSorts [])) (ObservationEnvModel.ofArgs [some (.integer m)])) =
            true := hp
        rw [ResultStepExample.guard_le] at this
        simpa using this
      have hpre : table.ArgsPre cons table.standardModel "dec" [] [some (.integer m)] :=
        ⟨decRow, rfl, rfl, by simp, by simp,
          by rw [show decRow.params.map (·.subst ([] : List Ty) []) = [.base .integer] from rfl]
             exact ResultStepExample.mathArgs_of_int cons _ m,
          by simp [decRow, TerminatesExample.cdRow]⟩
      have hterm := (hearlier "dec" decRow [] [some (.integer m)] rfl (by decide)).1 hpre
      have hdef := LogicDefs.standardModel_defining (L := table) (f := "dec") (d := decRow) rfl hterm
      have hval : table.standardModel.apply (.defined "dec") [] [some (.integer m)] = some (.integer (m + -1)) := by
        rw [show ([] : List (Option «Sort»)) = Ty.typeArgSorts [] from rfl, hdef]
        rfl
      have hsym : symArgs (table.standardModel.withTypeArgs (Ty.typeArgSorts []))
          (ObservationEnvModel.ofArgs [some (.integer m)]) intSig.arguments hObl.arguments =
          [Observation.alignTo (some .integer) (Observation.alignTo (some .integer)
            (table.standardModel.apply (.defined "dec") [] [some (.integer m)]))] := rfl
      rw [hsym, hval]
      exact ⟨m + -1, m, rfl, rfl, by omega, by omega⟩

end EarlierUnfoldExample

end Benitoite.Release.Refinement
