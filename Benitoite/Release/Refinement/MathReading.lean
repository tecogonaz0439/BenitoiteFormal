import Benitoite.Release.Refinement.Le
import Benitoite.Release.Refinement.ClosedEvaluation
import Benitoite.Release.Refinement.LogicScope
import Benitoite.Release.Refinement.EffectCover
import Benitoite.Release.Refinement.TypeSubst

/-!
# 数学の読みの仮定と、篩を論理の値で読む意味

型付けの仮定を二つの読みで作る。実行時の読み（`Reading.runtime`）は型の担い手の事実（整数の型の幅など、
`Ty.carrierFacts`）と篩を仮定し、数学の読み（`Reading.math`）は篩だけを仮定する。実行時の読みの仮定は今の
`Ty.assume`・`Ctx.facts`・`assumptions` と同じ値であり、数学の読みの仮定はその部分である。

`Ty.LeQR` は、読みと結果の篩を使える記号の範囲（`ResultScope`）を添字に持つ部分型の判断の一部である。篩を足す
二つの規則は自己の変数を束縛するので、導出の範囲を `A.shiftV 1 0` にずらし、含意の文脈を `Γ.extend a`（前の型の
値の番号を一つずらし、自己の型を先頭に置いた文脈）にする。この文脈の sort の表は `some a :: Γ` の表と同じである。依存の関数の型の一つの仮引数の下でも
同じだけずらす。今の `Ty.LeQ` の導出は実行時の読みでだけ受け（`ofLeQ`）、数学の読みでも使う構造の規則（反射、
正規形の一致、篩を忘れる規則、推移、関数の効果、リスト、`Lazy`、写像の値、範囲）は読みを添字にして直接持つ。この判断は
型付けの規則につないでいない。

`MathMeaning` は、型の篩を記号の意味 `ι` と観測の環境で読む意味である。担い手の事実を含めず、data の値は構成子の表
`cons` の欄の型で、リストの値は要素の型で読む。data の形は、値の意味（`ValueShapeMeaning.con`）と構成子の型付けと
同じく、構成子の欄の型が値の変数について閉じていること（`Ty.WF 0 cd.ntys 0`）を持つ。これも型付けと定義の表の健全性にはつないでいない。
-/
namespace Benitoite.Release.Refinement

/-! ## 読みと仮定 -/

/-- 型の読み。`runtime` は担い手の事実を仮定し、`math` は仮定しない。 -/
inductive Reading where
  | runtime
  | math
  deriving DecidableEq

/-- 読みごとの担い手の事実。 -/
def Reading.carrier : Reading → Ty → List Pred
  | .runtime, a => a.carrierFacts
  | .math, _ => []

/-- 読みごとの型の仮定（`Ty.assume` の担い手の事実を読みで替えたもの）。 -/
def Ty.assumeWith (r : Reading) (a : Ty) : List Pred := match a.core with
  | .cont _ _ _ => []
  | _ => r.carrier a ++ a.refinementPredicates

theorem Ty.assumeWith_runtime (a : Ty) : a.assumeWith .runtime = a.assume := by
  unfold Ty.assumeWith Ty.assume
  generalize a.core = c
  cases c <;> rfl

/-- 数学の読みの型の仮定は、実行時の読みの仮定に含まれる。 -/
theorem Ty.assumeWith_math_subset (a : Ty) : ∀ p ∈ a.assumeWith .math, p ∈ a.assume := by
  intro p hp
  rw [← Ty.assumeWith_runtime]
  unfold Ty.assumeWith at hp ⊢
  generalize a.core = c at hp ⊢
  cases c <;> simp_all [Reading.carrier]

/-- 継続の型でなければ、数学の読みの型の仮定は篩だけである。 -/
theorem Ty.assumeWith_math_ordinary {a : Ty} (ho : a.Ordinary) : a.assumeWith .math = a.refinementPredicates := by
  unfold Ty.assumeWith
  cases hc : a.core <;> simp [Reading.carrier]
  exact False.elim (ho _ _ _ hc)

/-- 読みごとの文脈の事実（`Ctx.facts` の型の仮定を読みで替えたもの）。 -/
def Ctx.factsWith (r : Reading) (Γ : Ctx) : List Pred :=
  (Γ.zipIdx).flatMap fun (a, i) =>
    match a with
    | none => []
    | some a => (a.assumeWith r).map (fun p => p.open (.var i))

theorem Ctx.factsWith_runtime (Γ : Ctx) : Γ.factsWith .runtime = Γ.facts := by
  unfold Ctx.factsWith Ctx.facts
  congr 1

/-- 数学の読みの文脈の事実は、実行時の読みの事実に含まれる。 -/
theorem Ctx.factsWith_math_subset (Γ : Ctx) : ∀ p ∈ Γ.factsWith .math, p ∈ Γ.facts := by
  intro p hp
  rw [← Ctx.factsWith_runtime]
  simp only [Ctx.factsWith, List.mem_flatMap] at hp ⊢
  obtain ⟨⟨a, i⟩, hmem, hp⟩ := hp
  refine ⟨(a, i), hmem, ?_⟩
  cases a with
  | none => simp at hp
  | some a =>
    simp only [List.mem_map] at hp ⊢
    obtain ⟨q, hq, rfl⟩ := hp
    refine ⟨q, ?_, rfl⟩
    rw [Ty.assumeWith_runtime]
    exact Ty.assumeWith_math_subset a q hq

/-- 読みごとの部分型の仮定（`assumptions` の版）。 -/
def assumptionsWith (r : Reading) (Γ : Ctx) (Φ : List Pred) (a : Ty) : List Pred :=
  a.assumeWith r ++ (Γ.factsWith r ++ Φ).map Pred.lift

theorem assumptionsWith_runtime (Γ : Ctx) (Φ : List Pred) (a : Ty) :
    assumptionsWith .runtime Γ Φ a = assumptions Γ Φ a := by
  simp only [assumptionsWith, assumptions, Ty.assumeWith_runtime, Ctx.factsWith_runtime]

theorem assumptionsWith_math_subset (Γ : Ctx) (Φ : List Pred) (a : Ty) :
    ∀ p ∈ assumptionsWith .math Γ Φ a, p ∈ assumptions Γ Φ a := by
  intro p hp
  simp only [assumptionsWith, assumptions, List.mem_append, List.mem_map] at hp ⊢
  rcases hp with hp | ⟨q, hq | hq, rfl⟩
  · exact .inl (Ty.assumeWith_math_subset a p hp)
  · exact .inr ⟨q, .inl (Ctx.factsWith_math_subset Γ q hq), rfl⟩
  · exact .inr ⟨q, .inr hq, rfl⟩

/-- 数学の読みの仮定からの導出は、実行時の読みの仮定からの導出である。 -/
theorem Entails.of_mathAssumptions {L A S Γ Φ a p}
    (h : Entails L A S (assumptionsWith .math Γ Φ a) p) : Entails L A S (assumptions Γ Φ a) p :=
  h.weaken (assumptionsWith_math_subset Γ Φ a)

/-! ## 結果の篩の範囲と束縛 -/

/-- 本体の外の範囲（measure の項を持たない）は、束縛の下でずらしても変わらない。 -/
@[simp] theorem ResultScope.shiftV_noRecursion (xs : List FunName) (k c : Nat) :
    (⟨xs, none⟩ : ResultScope).shiftV k c = ⟨xs, none⟩ := rfl

/-- 本体の範囲は、束縛の下で measure の項の番号だけをずらす。 -/
theorem ResultScope.shiftV_recursion (xs fs : List FunName) (m : Term) (k c : Nat) :
    (⟨xs, some (fs, m)⟩ : ResultScope).shiftV k c =
      ⟨xs, some (fs, termBind (fun i => some (.var (shiftIndex k c i))) m)⟩ := rfl

@[simp] theorem ResultScope.shiftV_allowed (A : ResultScope) (k c : Nat) : (A.shiftV k c).allowed = A.allowed := rfl

/-! ## 読みと範囲を添字に持つ部分型の一部 -/

/-- 読み `r`、定義の表 `L`、結果の篩の範囲 `A` を添字に持つ部分型の判断の一部。今の `Ty.LeQ` の導出を受ける
`ofLeQ` は実行時の読みに限る（`Ty.LeQ` の篩の規則は担い手の事実を仮定するので、数学の読みへ持ち込まない）。
数学の読みでも使う構造の規則は、読み・表・範囲を添字にして直接持つ。 -/
inductive Ty.LeQR (r : Reading) (P : Program) (L : LogicDefs) :
    ResultScope → Ctx → List Pred → Ty → Ty → Prop where
  | ofLeQ {A Γ Φ a b} : r = .runtime → Ty.LeQ P Γ Φ a b → Ty.LeQR r P L A Γ Φ a b
  | refl {A Γ Φ a} : Ty.LeQR r P L A Γ Φ a a
  | convert {A Γ Φ a b} : a.norm = b.norm → Ty.LeQR r P L A Γ Φ a b
  | forget {A Γ Φ a p} : Ty.LeQR r P L A Γ Φ (.refined a p) a
  | trans {A Γ Φ a b c} : Ty.LeQR r P L A Γ Φ a b → Ty.LeQR r P L A Γ Φ b c → Ty.LeQR r P L A Γ Φ a c
  | fn_effect {A Γ Φ ns ps rt ε ε'} : Eff.Covers Γ Φ ε' ε →
      Ty.LeQR r P L A Γ Φ (.fn ns ps rt ε) (.fn ns ps rt ε')
  | list {A Γ Φ a b} : Ty.LeQR r P L A Γ Φ a b → Ty.LeQR r P L A Γ Φ (.list a) (.list b)
  | lazy {A Γ Φ a b} : Ty.LeQR r P L A Γ Φ a b → Ty.LeQR r P L A Γ Φ (.lazy a) (.lazy b)
  | map_value {A Γ Φ k k' a b} : k = k' → Ty.LeQR r P L A Γ Φ a b →
      Ty.LeQR r P L A Γ Φ (.map k a) (.map k' b)
  | scoped {A Γ Φ o k inner outer} : RangeIx.Covers outer inner →
      Ty.LeQR r P L A Γ Φ (.scoped o k inner) (.scoped o k outer)
  | scoped_forget {A Γ Φ o k ix} : Ty.LeQR r P L A Γ Φ (.scoped o k ix) (.opaque o ix)
  | introduce {A Γ Φ a p} : p.Sorted Γ (some a) →
      Entails L (A.shiftV 1 0) (Γ.extend a).sortTable (assumptionsWith r Γ Φ a) p →
      Ty.LeQR r P L A Γ Φ a (.refined a p)
  | refine {A Γ Φ a b p q} : Ty.LeQR r P L A Γ Φ a b → p.Sorted Γ (some a) → q.Sorted Γ (some b) →
      Entails L (A.shiftV 1 0) (Γ.extend a).sortTable (p :: assumptionsWith r Γ Φ a) q →
      Ty.LeQR r P L A Γ Φ (.refined a p) (.refined b q)
  | param {A Γ Φ n c a b e} : Ty.LeQR r P L (A.shiftV 1 0) (Γ.extend c) (Φ.map Pred.lift) a b →
      Ty.LeQR r P L A Γ Φ (.dependentFn (.param n c (.done a e))) (.dependentFn (.param n c (.done b e)))

/-- 数学の読みの導出は、同じ表と範囲の実行時の読みの導出である。 -/
theorem Ty.LeQR.toRuntime {P L A Γ Φ a b} (h : Ty.LeQR .math P L A Γ Φ a b) :
    Ty.LeQR .runtime P L A Γ Φ a b := by
  induction h with
  | ofLeQ hr _ => cases hr
  | refl => exact .refl
  | convert he => exact .convert he
  | forget => exact .forget
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | fn_effect hc => exact .fn_effect hc
  | list _ ih => exact .list ih
  | lazy _ ih => exact .lazy ih
  | map_value hk _ ih => exact .map_value hk ih
  | «scoped» hc => exact .scoped hc
  | scoped_forget => exact .scoped_forget
  | introduce hs he =>
    exact .introduce hs (by rw [assumptionsWith_runtime]; exact Entails.of_mathAssumptions he)
  | refine _ hp hq he ih =>
    refine .refine ih hp hq (he.weaken ?_)
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (by rw [assumptionsWith_runtime]; exact assumptionsWith_math_subset _ _ _ x hx)
  | param _ ih => exact .param ih

/-- 空の表と空の範囲の実行時の読みの導出は、今の部分型の導出である（束縛の下の導出の範囲は、帰納法の添字として
`A.shiftV 1 0` に一般化される）。 -/
theorem Ty.LeQR.toLeQ {P A Γ Φ a b} (h : Ty.LeQR .runtime P [] A Γ Φ a b) (hA : A = .empty) :
    Ty.LeQ P Γ Φ a b := by
  induction h with
  | ofLeQ _ h => exact h
  | refl => exact .refl
  | convert he => exact .convert he
  | forget => exact .forget
  | trans _ _ ih₁ ih₂ => exact .trans (ih₁ hA) (ih₂ hA)
  | fn_effect hc => exact .fn_effect hc
  | list _ ih => exact .list (ih hA)
  | lazy _ ih => exact .lazy (ih hA)
  | map_value hk _ ih => exact .map_value hk (ih hA)
  | «scoped» hc => exact .scoped hc
  | scoped_forget => exact .scoped_forget
  | introduce hs he =>
    subst hA
    rw [assumptionsWith_runtime, Ctx.sortTable_extend, ← Ctx.sortTable_cons_some] at he
    exact .introduce hs he
  | refine _ hp hq he ih =>
    subst hA
    rw [assumptionsWith_runtime, Ctx.sortTable_extend, ← Ctx.sortTable_cons_some] at he
    exact .refine (ih rfl) hp hq he
  | param _ ih =>
    subst hA
    exact .dependentFn (.tail .refl (.param .refl (.done (ih rfl) (Eff.Covers.refl _ _ _))))

/-- 今の部分型の導出は、どの表・範囲の実行時の読みの導出でもある。 -/
theorem Ty.LeQ.toLeQR {P Γ Φ a b} (h : Ty.LeQ P Γ Φ a b) (L : LogicDefs) (A : ResultScope) :
    Ty.LeQR .runtime P L A Γ Φ a b := .ofLeQ rfl h

/-! ## 篩を論理の値で読む意味（関係の形） -/

/-- 観測 `o` を自己の変数（番号 0）とし、`η` を外の変数とする環境。 -/
def ObservationEnvModel.withSelf (η : ObservationEnvModel) (o : Option Observation) : ObservationEnvModel
  | 0 => o
  | i + 1 => η i

mutual
  /-- 型 `a` の数学の意味: 正規形の核の型の形と、篩の各述語の解釈（`ValueMeaning` と同じく `a.norm` で読む）。
  担い手の事実は含めない。 -/
  inductive MathMeaning (cons : ConName → Option ConDecl) (ι : SymbolModel) (η : ObservationEnvModel) :
      Ty → Option Observation → Prop where
    | mk {a o} : MathShape cons ι η a.norm.core o →
        (∀ p ∈ a.norm.refinementPredicates, p.interpret ι (η.withSelf o) = true) → MathMeaning cons ι η a o
  /-- 核の型の形。観測を持たない型は条件を置かず、data・リスト以外の観測を持つ型は sort だけを読む。 -/
  inductive MathShape (cons : ConName → Option ConDecl) (ι : SymbolModel) (η : ObservationEnvModel) :
      Ty → Option Observation → Prop where
    | unobserved {a o} : a.sort? = none → MathShape cons ι η a o
    | sorted {a ob s} : a.sort? = some s → s ≠ .data → s ≠ .list → ob.sort = s → MathShape cons ι η a (some ob)
    | data {d ts c fs cd} : cons c = some cd → cd.data = d → cd.ntys = ts.length →
        (∀ a ∈ cd.args, a.WF 0 cd.ntys 0) →
        MathMeanings cons ι η (cd.args.map (Ty.subst ts [])) fs →
        MathShape cons ι η (.data d ts) (some (.dataValue c fs))
    | list {a xs} : MathMeaningEach cons ι η a xs → MathShape cons ι η (.list a) (some (.listValue xs))
  inductive MathMeanings (cons : ConName → Option ConDecl) (ι : SymbolModel) (η : ObservationEnvModel) :
      List Ty → List (Option Observation) → Prop where
    | nil : MathMeanings cons ι η [] []
    | cons {a as o os} : MathMeaning cons ι η a o → MathMeanings cons ι η as os →
        MathMeanings cons ι η (a :: as) (o :: os)
  inductive MathMeaningEach (cons : ConName → Option ConDecl) (ι : SymbolModel) (η : ObservationEnvModel) :
      Ty → List (Option Observation) → Prop where
    | nil {a} : MathMeaningEach cons ι η a []
    | cons {a o os} : MathMeaning cons ι η a o → MathMeaningEach cons ι η a os →
        MathMeaningEach cons ι η a (o :: os)
end

/-- 正規形の型の意味は、もとの型の意味である。 -/
theorem MathMeaning.norm_iff {cons ι η} (a : Ty) (o : Option Observation) :
    MathMeaning cons ι η a.norm o ↔ MathMeaning cons ι η a o := by
  constructor <;> intro h <;> cases h with
  | mk hs hp =>
    exact .mk (by simpa only [Ty.norm_idem] using hs) (by simpa only [Ty.norm_idem] using hp)

/-- 正規形が等しい型は、同じ意味を持つ。 -/
theorem MathMeaning.of_norm_eq {cons ι η a b o} (he : a.norm = b.norm) (h : MathMeaning cons ι η a o) :
    MathMeaning cons ι η b o := by
  cases h with
  | mk hs hp => exact .mk (he ▸ hs) (he ▸ hp)

private theorem Ty.sort?_norm_core_math (a : Ty) : a.norm.core.sort? = a.sort? := by
  rw [Ty.sort?_core]
  cases a <;> simp only [Ty.norm, Ty.sort?]
  case refined a p =>
    rw [←Ty.sort?_core, Ty.core_refineNorm, Ty.sort?_core]
    exact (Ty.sort?_core _).symm.trans (Ty.sort?_norm_core_math a)
  case dependentFn t => unfold Ty.foldFn; split <;> rfl

/-- 形の合う観測は、型の sort を持つ。 -/
theorem MathShape.observed {cons ι η t o s} (h : MathShape cons ι η t o) (hs : t.sort? = some s) :
    ∃ ob, o = some ob ∧ ob.sort = s := by
  cases h with
  | unobserved h0 => rw [h0] at hs; cases hs
  | sorted h0 _ _ hob => rw [h0] at hs; cases hs; exact ⟨_, rfl, hob⟩
  | data => simp only [Ty.sort?, Option.some.injEq] at hs; subst hs; exact ⟨_, rfl, rfl⟩
  | list _ => simp only [Ty.sort?, Option.some.injEq] at hs; subst hs; exact ⟨_, rfl, rfl⟩

/-- 意味を持つ観測は、型の sort を持つ。 -/
theorem MathMeaning.observed {cons ι η a o s} (h : MathMeaning cons ι η a o) (hs : a.sort? = some s) :
    ∃ ob, o = some ob ∧ ob.sort = s := by
  cases h with
  | mk hm _ => exact hm.observed (by rw [Ty.sort?_norm_core_math]; exact hs)

/-- 観測を持たない篩の無い型は、どの観測でも意味を満たす。 -/
theorem MathMeaning.of_unobserved {cons ι η a o} (hs : a.sort? = none) (hp : a.refinementPredicates = []) :
    MathMeaning cons ι η a o :=
  .mk (.unobserved (by rw [Ty.sort?_norm_core_math]; exact hs)) (by simp [Ty.predicates_norm, hp])

/-- data・リストでない同じ sort を持つ二つの型で、篩の無い側へ意味を移す。 -/
theorem MathMeaning.sorted_transfer {cons ι η a b o s} (ha : a.sort? = some s) (hb : b.sort? = some s)
    (hd : s ≠ .data) (hl : s ≠ .list) (hp : b.refinementPredicates = []) (h : MathMeaning cons ι η a o) :
    MathMeaning cons ι η b o := by
  obtain ⟨ob, rfl, hob⟩ := h.observed ha
  exact .mk (.sorted (by rw [Ty.sort?_norm_core_math]; exact hb) hd hl hob) (by simp [Ty.predicates_norm, hp])

/-- 要素ごとの意味を、型の間の写しで移す。 -/
theorem MathMeaningEach.map {cons ι η a b}
    (f : ∀ o, MathMeaning cons ι η a o → MathMeaning cons ι η b o) :
    ∀ xs, MathMeaningEach cons ι η a xs → MathMeaningEach cons ι η b xs
  | [], _ => .nil
  | o :: os, h => by
    cases h with
    | cons h hs => exact .cons (f o h) (MathMeaningEach.map f os hs)

/-- リストの型の意味は、要素の型の写しで移る。 -/
theorem MathMeaning.list_of {cons ι η a b o}
    (f : ∀ o, MathMeaning cons ι η a o → MathMeaning cons ι η b o)
    (h : MathMeaning cons ι η (.list a) o) : MathMeaning cons ι η (.list b) o := by
  cases h with
  | mk hs _ =>
    simp only [Ty.norm, Ty.core] at hs
    generalize he : Ty.list a.norm = t at hs
    cases hs with
    | unobserved h0 => subst he; simp [Ty.sort?] at h0
    | sorted h0 _ hl _ => subst he; simp only [Ty.sort?, Option.some.injEq] at h0; exact absurd h0.symm hl
    | data => cases he
    | list hx =>
      cases he
      refine .mk ?_ (by simp [Ty.predicates_norm, Ty.refinementPredicates])
      simp only [Ty.norm, Ty.core]
      exact .list (MathMeaningEach.map (fun o h =>
        (MathMeaning.norm_iff b o).mpr (f o ((MathMeaning.norm_iff a o).mp h))) _ hx)

/-- 篩の型の意味は、基の型の意味と篩の連言の項の解釈である。 -/
theorem MathMeaning.refined_iff {cons ι η a p o} :
    MathMeaning cons ι η (.refined a p) o ↔
      MathMeaning cons ι η a o ∧ ∀ q ∈ p.conjuncts, q.interpret ι (η.withSelf o) = true := by
  have hc : (Ty.refined a p).norm.core = a.norm.core := by simp only [Ty.norm, Ty.core_refineNorm]
  have hr : (Ty.refined a p).norm.refinementPredicates = a.norm.refinementPredicates ++ p.conjuncts := by
    simp only [Ty.predicates_norm, Ty.refinementPredicates]
  constructor
  · intro h
    cases h with
    | mk hs hp =>
      rw [hc] at hs
      rw [hr] at hp
      exact ⟨.mk hs (fun q hq => hp q (List.mem_append_left _ hq)), fun q hq => hp q (List.mem_append_right _ hq)⟩
  · rintro ⟨h, hq⟩
    cases h with
    | mk hs hp =>
      refine .mk (by rw [hc]; exact hs) (fun q h => ?_)
      rw [hr] at h
      rcases List.mem_append.mp h with h | h
      · exact hp q h
      · exact hq q h

/-- 整数の型の意味は担い手の幅を含まない（64 ビットの範囲の外の整数も意味を満たす）。 -/
theorem MathMeaning.integer (cons : ConName → Option ConDecl) (ι : SymbolModel) (η : ObservationEnvModel) (n : Int) :
    MathMeaning cons ι η (.base .integer) (some (.integer n)) :=
  .mk (.sorted (s := .integer) (by simp [Ty.norm, Ty.sort?]) (by decide) (by decide) rfl)
    (by simp [Ty.norm, Ty.refinementPredicates])

end Benitoite.Release.Refinement
