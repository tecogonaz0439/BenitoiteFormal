import Benitoite.Release.Refinement.NormalizationLogic
import Benitoite.Release.Refinement.Syntax
import Benitoite.Release.Refinement.ClosedClaims
import Benitoite.Release.Refinement.LogicMono

/-!
# 有限の論理を使う部分型と被覆

構文の導出を旧判断と並置し、Fail の比較には正規形の等号を使う。篩の規則（`introduce`・`refine`）の照会は、
自己の変数を束縛した範囲に、部分型で正当化した自己の主張の列 `cs` を足した範囲の閉じた部分で行う。依存の関数の
仮引数（`TelLe.param`）も、後の型を、前の仮引数とその正当化した主張の列を範囲に入れて比べる。
-/

namespace Benitoite.Release.Refinement

/-- 構造上の包含。内側の行を先に置く。 -/
def Eff.Sub (inner outer : Eff) : Prop :=
  (∀ a, inner.mem a → outer.mem a) ∧ (∀ t, inner.memFail t → outer.memFail t)

/-- 一つの内側の原子に対し、一つの外側の原子を選ぶ被覆。Fail は不変である。 -/
def Eff.Covers (_Γ : Ctx) (_Φ : List Pred) (outer inner : Eff) : Prop :=
  (∀ a, inner.mem a → ∃ b, outer.mem b ∧ b.Covers a) ∧
  (∀ t, inner.memFail t → outer.memFail t)

def assumptions (Γ : Ctx) (Φ : List Pred) (a : Ty) : List Pred :=
  a.assume ++ (Γ.facts ++ Φ).map Pred.lift

mutual
/-- 有限の論理の文脈を持つ部分型判断。 -/
inductive Ty.LeQ (P : Program) (L : LogicDefs) : ResultScope → Ctx → List Pred → Ty → Ty → Prop where
  | refl {Γ Φ} {a} : Ty.LeQ P L A Γ Φ a a
  | convert {Γ Φ a b} : a.norm = b.norm → Ty.LeQ P L A Γ Φ a b
  | trans {Γ Φ} {a b c} : Ty.LeQ P L A Γ Φ a b → Ty.LeQ P L A Γ Φ b c → Ty.LeQ P L A Γ Φ a c
  | fn_effect {Γ Φ} {ns ps r ε ε'} : Eff.Covers Γ Φ ε' ε →
      Ty.LeQ P L A Γ Φ (.fn ns ps r ε) (.fn ns ps r ε')
  | list {Γ Φ} {a b} : Ty.LeQ P L A Γ Φ a b → Ty.LeQ P L A Γ Φ (.list a) (.list b)
  | lazy {Γ Φ} {a b} : Ty.LeQ P L A Γ Φ a b → Ty.LeQ P L A Γ Φ (.lazy a) (.lazy b)
  | map_value {Γ Φ} {k k' a b} : k = k' → Ty.LeQ P L A Γ Φ a b → Ty.LeQ P L A Γ Φ (.map k a) (.map k' b)
  | forget {Γ Φ} {a p} : Ty.LeQ P L A Γ Φ (.refined a p) a
  | introduce {Γ Φ} {a p cs} : (∀ c ∈ cs, Ty.LeQ P L A Γ Φ a c) → p.Sorted Γ (some a) →
      Entails L ((A.extend a).withSelf cs).closedPart (Ctx.sortTable (some a :: Γ)) (assumptions Γ Φ a) p →
      Ty.LeQ P L A Γ Φ a (.refined a p)
  | refine {Γ Φ} {a b p q cs} : Ty.LeQ P L A Γ Φ a b → (∀ c ∈ cs, Ty.LeQ P L A Γ Φ a c) →
      p.Sorted Γ (some a) → q.Sorted Γ (some b) →
      Entails L ((A.extend a).withSelf cs).closedPart (Ctx.sortTable (some a :: Γ)) (p :: assumptions Γ Φ a) q →
      Ty.LeQ P L A Γ Φ (.refined a p) (.refined b q)

  | dependentFn {Γ Φ t u} : TelClosure P L A Γ Φ t u → Ty.LeQ P L A Γ Φ (.dependentFn t) (.dependentFn u)
  | scoped {Γ Φ o k inner outer} : RangeIx.Covers outer inner →
      Ty.LeQ P L A Γ Φ (.scoped o k inner) (.scoped o k outer)
  | scoped_forget {Γ Φ o k ix} : Ty.LeQ P L A Γ Φ (.scoped o k ix) (.opaque o ix)

  | data {Γ Φ d as bs} : TypeArgsLe P L A Γ Φ (P.varianceFor d as.length) as bs →
      Ty.LeQ P L A Γ Φ (.data d as) (.data d bs)

inductive TelLe (P : Program) (L : LogicDefs) : ResultScope → Ctx → List Pred → Tel → Tel → Prop where
  | done {Γ Φ r s e f} : Ty.LeQ P L A Γ Φ r s → Eff.Covers Γ Φ f e →
      TelLe P L A Γ Φ (.done r e) (.done s f)
  | param {A Γ Φ n a b t u cs} : Ty.LeQ P L A Γ Φ b a → (∀ c ∈ cs, Ty.LeQ P L A Γ Φ b c) →
      TelLe P L ((A.extend b).withSelf cs) (Γ.extend b) (Φ.map Pred.lift) t u →
      TelLe P L A Γ Φ (.param n a t) (.param n b u)

inductive TelClosure (P : Program) (L : LogicDefs) : ResultScope → Ctx → List Pred → Tel → Tel → Prop where
  | refl {Γ Φ t} : TelClosure P L A Γ Φ t t
  | tail {Γ Φ t u v} : TelClosure P L A Γ Φ t u → TelLe P L A Γ Φ u v → TelClosure P L A Γ Φ t v

inductive TypeArgsLe (P : Program) (L : LogicDefs) : ResultScope → Ctx → List Pred → List Variance → List Ty → List Ty → Prop where
  | nil {Γ Φ} : TypeArgsLe P L A Γ Φ [] [] []
  | covariant_cons {Γ Φ vs a b as bs} : Ty.LeQ P L A Γ Φ a b → TypeArgsLe P L A Γ Φ vs as bs →
      TypeArgsLe P L A Γ Φ (.covariant :: vs) (a :: as) (b :: bs)
  | contravariant_cons {Γ Φ vs a b as bs} : Ty.LeQ P L A Γ Φ b a → TypeArgsLe P L A Γ Φ vs as bs →
      TypeArgsLe P L A Γ Φ (.contravariant :: vs) (a :: as) (b :: bs)
  | invariant_cons {Γ Φ vs a b as bs} : a.norm = b.norm → TypeArgsLe P L A Γ Φ vs as bs →
      TypeArgsLe P L A Γ Φ (.invariant :: vs) (a :: as) (b :: bs)
end

/-! ## 主張の列の無い構成（今の照会の形からの構成） -/

/-- 自己の主張の列を空にした `introduce`。照会は空の表と空の範囲の導出から移す（`Entails.ofEmpty`）。 -/
theorem Ty.LeQ.introduce₀ {P L A Γ Φ a p} (hs : p.Sorted Γ (some a))
    (he : Entails [] .empty (Ctx.sortTable (some a :: Γ)) (assumptions Γ Φ a) p) :
    Ty.LeQ P L A Γ Φ a (.refined a p) :=
  .introduce (cs := []) (fun _ hc => nomatch hc) hs (Entails.ofEmpty he)

/-- 自己の主張の列を空にした `refine`。 -/
theorem Ty.LeQ.refine₀ {P L A Γ Φ a b p q} (h : Ty.LeQ P L A Γ Φ a b) (hp : p.Sorted Γ (some a))
    (hq : q.Sorted Γ (some b))
    (he : Entails [] .empty (Ctx.sortTable (some a :: Γ)) (p :: assumptions Γ Φ a) q) :
    Ty.LeQ P L A Γ Φ (.refined a p) (.refined b q) :=
  .refine (cs := []) h (fun _ hc => nomatch hc) hp hq (Entails.ofEmpty he)

/-- 自己の主張の列を空にした `TelLe.param`（後の型は、前の仮引数を束縛した範囲で比べる）。 -/
theorem TelLe.param₀ {P L A Γ Φ n a b t u} (h : Ty.LeQ P L A Γ Φ b a)
    (ht : TelLe P L (A.extend b) (Γ.extend b) (Φ.map Pred.lift) t u) :
    TelLe P L A Γ Φ (.param n a t) (.param n b u) :=
  .param (cs := []) h (fun _ hc => nomatch hc) ht

/-! ## 範囲と表の移し -/

mutual
/-- 範囲を広げる（型の主張は構文の包含）。 -/
theorem Ty.LeQ.mono_scope {P L A Γ Φ a b} (h : Ty.LeQ P L A Γ Φ a b) {B} (hs : ScopeLe A B) :
    Ty.LeQ P L B Γ Φ a b :=
  match h with
  | .refl => .refl
  | .convert he => .convert he
  | .trans h₁ h₂ => .trans (h₁.mono_scope hs) (h₂.mono_scope hs)
  | .fn_effect hc => .fn_effect hc
  | .list h => .list (h.mono_scope hs)
  | .lazy h => .lazy (h.mono_scope hs)
  | .map_value hk h => .map_value hk (h.mono_scope hs)
  | .forget => .forget
  | .introduce hcs hp he =>
    .introduce (fun c hc => (hcs c hc).mono_scope hs) hp (he.mono_scopeLe ((hs.extend _).withSelf _).closedPart)
  | .refine h hcs hp hq he =>
    .refine (h.mono_scope hs) (fun c hc => (hcs c hc).mono_scope hs) hp hq
      (he.mono_scopeLe ((hs.extend _).withSelf _).closedPart)
  | .dependentFn h => .dependentFn (h.mono_scope hs)
  | .scoped hc => .scoped hc
  | .scoped_forget => .scoped_forget
  | .data h => .data (h.mono_scope hs)
theorem TelLe.mono_scope {P L A Γ Φ t u} (h : TelLe P L A Γ Φ t u) {B} (hs : ScopeLe A B) : TelLe P L B Γ Φ t u :=
  match h with
  | .done h hc => .done (h.mono_scope hs) hc
  | .param h hcs t =>
    .param (h.mono_scope hs) (fun c hc => (hcs c hc).mono_scope hs) (t.mono_scope ((hs.extend _).withSelf _))
theorem TelClosure.mono_scope {P L A Γ Φ t u} (h : TelClosure P L A Γ Φ t u) {B} (hs : ScopeLe A B) :
    TelClosure P L B Γ Φ t u :=
  match h with
  | .refl => .refl
  | .tail h t => .tail (h.mono_scope hs) (t.mono_scope hs)
theorem TypeArgsLe.mono_scope {P L A Γ Φ vs as bs} (h : TypeArgsLe P L A Γ Φ vs as bs) {B} (hs : ScopeLe A B) :
    TypeArgsLe P L B Γ Φ vs as bs :=
  match h with
  | .nil => .nil
  | .covariant_cons h t => .covariant_cons (h.mono_scope hs) (t.mono_scope hs)
  | .contravariant_cons h t => .contravariant_cons (h.mono_scope hs) (t.mono_scope hs)
  | .invariant_cons he t => .invariant_cons he (t.mono_scope hs)
end

mutual
/-- 引ける行を変えずに表を広げる（`Entails.mono_logic`）。 -/
theorem Ty.LeQ.mono_logic {P L A Γ Φ a b} (h : Ty.LeQ P L A Γ Φ a b) {L'}
    (hL : ∀ f d, L.lookup f = some d → L'.lookup f = some d) : Ty.LeQ P L' A Γ Φ a b :=
  match h with
  | .refl => .refl
  | .convert he => .convert he
  | .trans h₁ h₂ => .trans (h₁.mono_logic hL) (h₂.mono_logic hL)
  | .fn_effect hc => .fn_effect hc
  | .list h => .list (h.mono_logic hL)
  | .lazy h => .lazy (h.mono_logic hL)
  | .map_value hk h => .map_value hk (h.mono_logic hL)
  | .forget => .forget
  | .introduce hcs hp he => .introduce (fun c hc => (hcs c hc).mono_logic hL) hp (he.mono_logic hL)
  | .refine h hcs hp hq he =>
    .refine (h.mono_logic hL) (fun c hc => (hcs c hc).mono_logic hL) hp hq (he.mono_logic hL)
  | .dependentFn h => .dependentFn (h.mono_logic hL)
  | .scoped hc => .scoped hc
  | .scoped_forget => .scoped_forget
  | .data h => .data (h.mono_logic hL)
theorem TelLe.mono_logic {P L A Γ Φ t u} (h : TelLe P L A Γ Φ t u) {L'}
    (hL : ∀ f d, L.lookup f = some d → L'.lookup f = some d) : TelLe P L' A Γ Φ t u :=
  match h with
  | .done h hc => .done (h.mono_logic hL) hc
  | .param h hcs t => .param (h.mono_logic hL) (fun c hc => (hcs c hc).mono_logic hL) (t.mono_logic hL)
theorem TelClosure.mono_logic {P L A Γ Φ t u} (h : TelClosure P L A Γ Φ t u) {L'}
    (hL : ∀ f d, L.lookup f = some d → L'.lookup f = some d) : TelClosure P L' A Γ Φ t u :=
  match h with
  | .refl => .refl
  | .tail h t => .tail (h.mono_logic hL) (t.mono_logic hL)
theorem TypeArgsLe.mono_logic {P L A Γ Φ vs as bs} (h : TypeArgsLe P L A Γ Φ vs as bs) {L'}
    (hL : ∀ f d, L.lookup f = some d → L'.lookup f = some d) : TypeArgsLe P L' A Γ Φ vs as bs :=
  match h with
  | .nil => .nil
  | .covariant_cons h t => .covariant_cons (h.mono_logic hL) (t.mono_logic hL)
  | .contravariant_cons h t => .contravariant_cons (h.mono_logic hL) (t.mono_logic hL)
  | .invariant_cons he t => .invariant_cons he (t.mono_logic hL)
end

mutual
/-- 空の表の導出は、範囲を空にしても導出である（空の表では証明書の検査が範囲に依らない。`Entails.stripScope_nil`）。 -/
theorem Ty.LeQ.stripScope_nil {P A Γ Φ a b} (h : Ty.LeQ P [] A Γ Φ a b) : Ty.LeQ P [] .empty Γ Φ a b :=
  match h with
  | .refl => .refl
  | .convert he => .convert he
  | .trans h₁ h₂ => .trans h₁.stripScope_nil h₂.stripScope_nil
  | .fn_effect hc => .fn_effect hc
  | .list h => .list h.stripScope_nil
  | .lazy h => .lazy h.stripScope_nil
  | .map_value hk h => .map_value hk h.stripScope_nil
  | .forget => .forget
  | .introduce hcs hp he =>
    .introduce (fun c hc => (hcs c hc).stripScope_nil) hp (he.stripScope_nil.mono_scopeLe (ScopeLe.empty _))
  | .refine h hcs hp hq he =>
    .refine h.stripScope_nil (fun c hc => (hcs c hc).stripScope_nil) hp hq
      (he.stripScope_nil.mono_scopeLe (ScopeLe.empty _))
  | .dependentFn h => .dependentFn h.stripScope_nil
  | .scoped hc => .scoped hc
  | .scoped_forget => .scoped_forget
  | .data h => .data h.stripScope_nil
theorem TelLe.stripScope_nil {P A Γ Φ t u} (h : TelLe P [] A Γ Φ t u) : TelLe P [] .empty Γ Φ t u :=
  match h with
  | .done h hc => .done h.stripScope_nil hc
  | .param h hcs t =>
    .param h.stripScope_nil (fun c hc => (hcs c hc).stripScope_nil)
      (t.stripScope_nil.mono_scope (ScopeLe.empty _))
theorem TelClosure.stripScope_nil {P A Γ Φ t u} (h : TelClosure P [] A Γ Φ t u) : TelClosure P [] .empty Γ Φ t u :=
  match h with
  | .refl => .refl
  | .tail h t => .tail h.stripScope_nil t.stripScope_nil
theorem TypeArgsLe.stripScope_nil {P A Γ Φ vs as bs} (h : TypeArgsLe P [] A Γ Φ vs as bs) :
    TypeArgsLe P [] .empty Γ Φ vs as bs :=
  match h with
  | .nil => .nil
  | .covariant_cons h t => .covariant_cons h.stripScope_nil t.stripScope_nil
  | .contravariant_cons h t => .contravariant_cons h.stripScope_nil t.stripScope_nil
  | .invariant_cons he t => .invariant_cons he t.stripScope_nil
end

/-- 空の表の導出の範囲を、どの範囲へも移す（`stripScope_nil` の後に空の範囲から広げる）。 -/
theorem Ty.LeQ.toScope_nil {P A Γ Φ a b} (h : Ty.LeQ P [] A Γ Φ a b) {B} : Ty.LeQ P [] B Γ Φ a b :=
  h.stripScope_nil.mono_scope (ScopeLe.empty B)

theorem TypeArgsLe.toScope_nil {P A Γ Φ vs as bs} (h : TypeArgsLe P [] A Γ Φ vs as bs) {B} :
    TypeArgsLe P [] B Γ Φ vs as bs :=
  h.stripScope_nil.mono_scope (ScopeLe.empty B)

theorem TelLe.toScope_nil {P A Γ Φ t u} (h : TelLe P [] A Γ Φ t u) {B} : TelLe P [] B Γ Φ t u :=
  h.stripScope_nil.mono_scope (ScopeLe.empty B)

theorem TelClosure.toScope_nil {P A Γ Φ t u} (h : TelClosure P [] A Γ Φ t u) {B} : TelClosure P [] B Γ Φ t u :=
  h.stripScope_nil.mono_scope (ScopeLe.empty B)

/-- 正規化の前後の型を、検査した構造等号でつなぐ。 -/
theorem Ty.LeQ.norm {P : Program} {Γ Φ a b} (h : Ty.LeQ P L A Γ Φ a b) : Ty.LeQ P L A Γ Φ a.norm b.norm :=
  .trans (.convert (Ty.norm_idem a)) (.trans h (.convert (Ty.norm_idem b).symm))

theorem TypeArgsLe.length {P Γ Φ vs as bs} (h : TypeArgsLe P L A Γ Φ vs as bs) :
    as.length = vs.length ∧ bs.length = vs.length := by
  match h with
  | .nil => exact ⟨rfl, rfl⟩
  | .covariant_cons _ h | .contravariant_cons _ h | .invariant_cons _ h =>
    exact ⟨congrArg Nat.succ h.length.1, congrArg Nat.succ h.length.2⟩

theorem TypeArgsLe.refl {P Γ Φ} (vs : List Variance) (as : List Ty)
    (hl : as.length = vs.length) : TypeArgsLe P L A Γ Φ vs as as := by
  match vs, as with
  | [], [] => exact .nil
  | v :: vs, a :: as =>
    have ht := TypeArgsLe.refl (P := P) (L := L) (A := A) (Γ := Γ) (Φ := Φ) vs as (Nat.succ.inj hl)
    cases v
    · exact .covariant_cons .refl ht
    · exact .contravariant_cons .refl ht
    · exact .invariant_cons rfl ht

theorem TypeArgsLe.trans {P Γ Φ vs as bs cs} (h : TypeArgsLe P L A Γ Φ vs as bs)
    (g : TypeArgsLe P L A Γ Φ vs bs cs) : TypeArgsLe P L A Γ Φ vs as cs := by
  match h, g with
  | .nil, .nil => exact .nil
  | .covariant_cons h t, .covariant_cons g u => exact .covariant_cons (.trans h g) (t.trans u)
  | .contravariant_cons h t, .contravariant_cons g u => exact .contravariant_cons (.trans g h) (t.trans u)
  | .invariant_cons h t, .invariant_cons g u => exact .invariant_cons (h.trans g) (t.trans u)

theorem TypeArgsLe.norm {P Γ Φ vs as bs} (h : TypeArgsLe P L A Γ Φ vs as bs) :
    TypeArgsLe P L A Γ Φ vs (Ty.normTys as) (Ty.normTys bs) := by
  match h with
  | .nil => exact .nil
  | .covariant_cons h t => exact .covariant_cons h.norm t.norm
  | .contravariant_cons h t => exact .contravariant_cons h.norm t.norm
  | .invariant_cons h t => exact .invariant_cons (by simpa only [Ty.norm_idem] using h) t.norm

theorem Ty.LeQ.notContCore {P : Program} {Γ Φ a b} (h : Ty.LeQ P L A Γ Φ a b) : a.NotContCore ↔ b.NotContCore := by
  match h with
  | .refl => rfl
  | .convert he => rw [← Ty.notContCore_norm a, he, Ty.notContCore_norm]
  | .trans h₁ h₂ => exact h₁.notContCore.trans h₂.notContCore
  | .data _ | .fn_effect _ | .list _ | .lazy _ | .map_value _ _ | .dependentFn _ | .scoped _ | .scoped_forget => simp [Ty.NotContCore, Ty.core]
  | .forget | .introduce .. => rfl
  | .refine hv .. => exact hv.notContCore

private theorem Ty.sort?_norm_le (a : Ty) : a.norm.sort? = a.sort? := by
  cases a <;> simp only [Ty.norm, Ty.sort?]
  case refined a p =>
    rw [←Ty.sort?_core, Ty.core_refineNorm, Ty.sort?_core]
    exact Ty.sort?_norm_le a
  case dependentFn t => unfold Ty.foldFn; split <;> rfl

@[simp] theorem Ty.sortSlot_norm (a : Ty) : a.norm.sortSlot = a.sortSlot := by
  simp only [Ty.sortSlot, Ty.sort?_norm_le]

/-- 部分型の上の型が sort を持てば、下の型も同じ sort を持つ。 -/
theorem Ty.LeQ.sort_source {P Γ Φ a b s} (h : Ty.LeQ P L A Γ Φ a b) (hs : b.sort? = some s) :
    a.sort? = some s := by
  match h with
  | .refl => exact hs
  | .convert he => rw [← Ty.sort?_norm_le a, he, Ty.sort?_norm_le]; exact hs
  | .trans h g => exact h.sort_source (g.sort_source hs)
  | .data _ | .fn_effect _ | .list _ | .lazy _ | .map_value _ _ => exact hs
  | .forget | .introduce .. => exact hs
  | .refine h .. => exact h.sort_source hs
  | .dependentFn _ | .scoped _ => exact hs
  | .scoped_forget => cases hs

/-- 部分型の下の型の値の文脈の表は、上の型の表より細かい。 -/
theorem Ty.LeQ.refinesTable {P Γ Φ a b} (h : Ty.LeQ P L A Γ Φ a b) (Δ : Ctx) :
    SortTable.Refines (Ctx.sortTable (some b :: Δ)) (Ctx.sortTable (some a :: Δ)) := by
  intro i σ hi hσ
  cases i with
  | zero =>
    simp only [Ctx.sortTable_cons_some, List.getElem?_cons_zero, Option.some.injEq] at hi ⊢
    subst hi
    obtain ⟨s, hs, he⟩ := Ty.sortSlot_ne_unobserved hσ
    rw [he, Ty.sortSlot_of_sort (h.sort_source hs)]
  | succ i => exact hi

/-- 部分型の導出で、行き先の各最外の事実を元の事実から導く。照会の範囲は、元の型を自己の変数に束縛した範囲に、
部分型で正当化した自己の主張の列 `cs` を足した範囲の閉じた部分である（`introduce`・`refine` の列を回収する）。 -/
theorem Ty.LeQ.assume {P : Program} {Γ Φ a b} (h : Ty.LeQ P L A Γ Φ a b) :
    ∃ cs, (∀ c ∈ cs, Ty.LeQ P L A Γ Φ a c) ∧
      ∀ q ∈ b.assume, Entails L ((A.extend a).withSelf cs).closedPart (Ctx.sortTable (some a :: Γ))
        (a.assume ++ (Γ.facts ++ Φ).map Pred.lift) q := by
  match h with
  | .refl => exact ⟨[], (fun _ hc => nomatch hc), fun q hq => .hyp (List.mem_append_left _ hq)⟩
  | .convert he =>
    exact ⟨[], (fun _ hc => nomatch hc), Ty.assume_of_norm_eq he _ (fun q hq => .hyp (List.mem_append_left _ hq))⟩
  | .trans (b := m) h₁ h₂ =>
    obtain ⟨cs₁, hcs₁, ih₁⟩ := Ty.LeQ.assume h₁
    obtain ⟨cs₂, hcs₂, ih₂⟩ := Ty.LeQ.assume h₂
    refine ⟨m :: (cs₂ ++ cs₁), ?_, ?_⟩
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact h₁
      rcases List.mem_append.mp hc with hc | hc
      · exact .trans h₁ (hcs₂ c hc)
      · exact hcs₁ c hc
    have hs₂ : ScopeLe ((A.extend m).withSelf cs₂).closedPart
        ((A.extend a).withSelf (m :: (cs₂ ++ cs₁))).closedPart :=
      (ScopeLe.extend_withSelf (.inr List.mem_cons_self)
        (fun _ hc => .inr (List.mem_cons_of_mem _ (List.mem_append_left _ hc)))).closedPart
    have hs₁ : ScopeLe ((A.extend a).withSelf cs₁).closedPart
        ((A.extend a).withSelf (m :: (cs₂ ++ cs₁))).closedPart :=
      (ScopeLe.extend_withSelf (.inl rfl)
        (fun _ hc => .inr (List.mem_cons_of_mem _ (List.mem_append_right _ hc)))).closedPart
    intro q hq
    apply (((ih₂ q hq).mono_scopeLe hs₂).refine (Ty.LeQ.refinesTable h₁ Γ)).cut
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact (ih₁ r hr).mono_scopeLe hs₁
    · exact .hyp (List.mem_append_right _ hr)
  | .fn_effect _ | .dependentFn _ | .scoped _ | .scoped_forget =>
    exact ⟨[], (fun _ hc => nomatch hc), fun q hq => by cases hq⟩
  | .data _ | .list _ => exact ⟨[], (fun _ hc => nomatch hc), fun q hq => by cases hq⟩
  | .lazy _ => exact ⟨[], (fun _ hc => nomatch hc), fun q hq => by cases hq⟩
  | .map_value _ _ => exact ⟨[], (fun _ hc => nomatch hc), fun q hq => by cases hq⟩
  | .forget =>
    refine ⟨[], (fun _ hc => nomatch hc), ?_⟩
    intro q hq
    rw [Ty.assume_refined (Ty.assume_ordinary hq)]
    exact .hyp (List.mem_append_left _ (List.mem_append_left _ hq))
  | .introduce (a := a) (cs := cs) hcs _ hp =>
    refine ⟨cs, hcs, ?_⟩
    intro q hq
    have ho := Ty.assume_ordinary hq
    rw [Ty.assume_refined (a := a) ho] at hq
    rcases List.mem_append.mp hq with hq | hq
    · exact .hyp (List.mem_append_left _ hq)
    · exact Entails.conjuncts hp q hq
  | .refine (a := a) (b := b) (p := p) (q := q) (cs := cs) hv hcs _ _ hp =>
    obtain ⟨cs₀, hcs₀, ih⟩ := Ty.LeQ.assume hv
    refine ⟨a :: (cs ++ cs₀), ?_, ?_⟩
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact .forget
      rcases List.mem_append.mp hc with hc | hc
      · exact .trans .forget (hcs c hc)
      · exact .trans .forget (hcs₀ c hc)
    have hs₀ : ScopeLe ((A.extend a).withSelf cs₀).closedPart
        ((A.extend (.refined a p)).withSelf (a :: (cs ++ cs₀))).closedPart :=
      (ScopeLe.extend_withSelf (.inr List.mem_cons_self)
        (fun _ hc => .inr (List.mem_cons_of_mem _ (List.mem_append_right _ hc)))).closedPart
    have hs₁ : ScopeLe ((A.extend a).withSelf cs).closedPart
        ((A.extend (.refined a p)).withSelf (a :: (cs ++ cs₀))).closedPart :=
      (ScopeLe.extend_withSelf (.inr List.mem_cons_self)
        (fun _ hc => .inr (List.mem_cons_of_mem _ (List.mem_append_left _ hc)))).closedPart
    have hp₁ := hp.mono_scopeLe hs₁
    by_cases ho : a.Ordinary
    · have hob : b.Ordinary := hv.notContCore.mp ho
      have hsa : (Ty.refined a p).assume = a.assume ++ p.conjuncts :=
        Ty.assume_refined ho p
      have hsb : (Ty.refined b q).assume = b.assume ++ q.conjuncts :=
        Ty.assume_refined hob q
      have liftOld : ∀ r ∈ assumptions Γ Φ a,
          Entails L ((A.extend (.refined a p)).withSelf (a :: (cs ++ cs₀))).closedPart (Ctx.sortTable (some a :: Γ))
            (assumptions Γ Φ (.refined a p)) r := by
        intro r hr
        simp only [assumptions, hsa] at *
        rcases List.mem_append.mp hr with hr | hr
        · exact .hyp (List.mem_append_left _ (List.mem_append_left _ hr))
        · exact .hyp (List.mem_append_right _ hr)
      have hp' : Entails L ((A.extend (.refined a p)).withSelf (a :: (cs ++ cs₀))).closedPart
          (Ctx.sortTable (some a :: Γ)) (assumptions Γ Φ (.refined a p)) _ := hp₁.cut (by
        intro r hr
        simp only [assumptions, hsa] at *
        rcases List.mem_cons.mp hr with rfl | hr
        · exact Entails.of_conjuncts (fun q hq =>
            .hyp (List.mem_append_left _ (List.mem_append_right _ hq)))
        · exact liftOld r hr)
      intro q hq
      rw [hsb] at hq
      rcases List.mem_append.mp hq with hq | hq
      · exact ((ih q hq).mono_scopeLe hs₀).cut liftOld
      · exact Entails.conjuncts hp' q hq
    · have hnb : ¬ b.Ordinary := fun hb => ho (hv.notContCore.mpr hb)
      intro r hr
      rw [Ty.assume_eq_nil (a := .refined b q) hnb] at hr
      cases hr

/-- 空の表の版: 照会の範囲を空にする（`Entails.stripScope_nil`）。 -/
theorem Ty.LeQ.assume_nil {P : Program} {A Γ Φ a b} (h : Ty.LeQ P [] A Γ Φ a b) :
    ∀ q ∈ b.assume, Entails [] .empty (Ctx.sortTable (some a :: Γ)) (a.assume ++ (Γ.facts ++ Φ).map Pred.lift) q := by
  obtain ⟨_, _, h⟩ := h.assume
  exact fun q hq => (h q hq).stripScope_nil
/-- 旧被覆を任意の開いた Γ/Φ の下へ写す。 -/
theorem embedCovers {outer inner : Benitoite.Release.Eff} {Γ Φ}
    (h : Benitoite.Release.Eff.Covers outer inner) :
    Eff.Covers Γ Φ (embedEff outer) (embedEff inner) := by
  refine ⟨?_, ?_⟩
  · intro a ha
    have ha' : embedAtoms inner.atoms a = true := by cases inner; exact ha
    obtain ⟨oa, hoa, rfl⟩ := (embedAtoms_true _ _).mp ha'
    obtain ⟨ob, hob, hba⟩ := h.1 oa hoa
    exact ⟨embedAtom ob, by cases outer; simpa only [embedEff, Eff.mem, Eff.test, Eff.atoms, embedAtoms_embed, Benitoite.Release.Eff.mem, Benitoite.Release.Eff.test, Benitoite.Release.Eff.atoms] using hob,
      embedAtom_covers hba⟩
  · intro t ht
    cases inner with
    | mk ia fs =>
      obtain ⟨u, hu, he⟩ := ht
      have hum : u ∈ fs.map embedTy := by simpa only [embedEff, Eff.fails, embedTys_eq_map] using hu
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hum
      have hi : Benitoite.Release.Eff.memFail (.mk ia fs) x := ⟨x, hx, rfl⟩
      obtain ⟨y, hy, heq⟩ := h.2 x hi
      cases outer with
      | mk oa gs =>
        refine ⟨embedTy y, ?_, ?_⟩
        · simpa only [embedEff, Eff.fails, embedTys_eq_map, List.mem_map] using
            (show ∃ z ∈ gs, embedTy z = embedTy y from ⟨y, hy, rfl⟩)
        · rw [← embedTy_norm, heq, embedTy_norm]
          exact he

/-- 旧 Le の等号と最外関数の二枝を、新判断の規則で再構成する。 -/
theorem embedLe {a b : Benitoite.Release.Ty} {P : Program} {Γ Φ} (h : Benitoite.Release.Ty.Le a b) :
    Ty.LeQ P L A Γ Φ (embedTy a) (embedTy b) := by
  rcases h with rfl | ⟨ns, ps, r, ε, ε', rfl, rfl, hc⟩
  · exact .refl
  · exact .fn_effect (embedCovers hc)

end Benitoite.Release.Refinement
