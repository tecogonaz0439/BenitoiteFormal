import Benitoite.Release.Refinement.Surface.ReflectTypedAll
import Benitoite.Release.Refinement.Surface.ReflectCheckerOpen
import Benitoite.Release.Refinement.Surface.PredicateProjectionCalls
import Benitoite.Release.Refinement.Surface.ReflectBodySafe

/-! # 判定の呼出しを解決した本体を検査する検査器の組

型付けの準備（`CheckPreparation.prepare`）は、端が文字のリテラルの `String.charactersIn` などの公開の判定の呼出しを、
内部の述語の呼出し（`.partialCall`）に替えた本体を検査する。本体の写し（`Expr.reflectCases?`）は元の本体を読む。
二つを同じ帰納で扱うため、検査器の組 `K` と解決の関数 `r` から、式を `r` で解決してから `K` で検査する検査器の組
`K.resolved r` を置く。

解決は名前だけの組込みの呼出し `.call (.primName name [] [] []) …` のほかは構文の準同型なので、本体の写しの言明が使う
規則ごとの分解の事実の組のうち、呼出しの組（`CallSpec`）を除く十二の組は、言明を変えずに `K` の組から移る。呼出しの組の
うち、内部の述語の規則で呼出しが通らないこと（`CallSpec.call_other` の一つ目）は `K.resolved r` では成り立たない（解決した
呼出しは内部の述語の規則で通る）。そこで、呼出しの組を `ReflectChecker.CallSpecResolved` に替えた束
`ReflectChecker.SpecResolved` を置き、`Surface/ReflectTypedAll.lean` と同じ相互の構造再帰で言明を組み上げる。
`CallSpecResolved` の内部の述語の二つの規則の欄は `String.charactersIn` の呼出しについて述べ、結果の型の位置と、値でない
引数の写しの安全性を与える事実を持つ。ほかの欄は、解決の関数の出力が元の呼出しか穴を持つ呼出しであること
（`PredicateCalls.ResolverShape`）と、`K` が穴を持つ呼出しを直接の呼出しの規則で断ること
（`ReflectChecker.PartialCallSpec`）から移る（`ReflectChecker.resolved_specResolved`）。型付けの準備の解決の関数
`PredicateProjectionCalls.resolveCall` については、内部の述語の二つの欄を、解決した `String.charactersIn` の引数の形と、
検査器の組の内部の述語の規則の分解（`ReflectChecker.PredicateRuleSpec`）から示し、閉じた経路と開いた経路の検査器の組に
ついて束を得る（`Check.reflectChecker_resolved_specResolved`・`CheckOpen.reflectChecker_resolved_specResolved`）。
最後に、準備で本体が変わる関数を含む統合の定理（`Program.reflectBodyOut?_typed_of_resolved_any`・
`Program.reflectBodyOut?_safe_of_resolved_any`）を置く。 -/

namespace Benitoite.Release.Refinement.Surface
open Check

/-! ## 解決してから検査する検査器の組 -/

/-- 式・ブロック・腕の列・式の列を、解決の関数 `r` で解決してから検査器の組 `K` で検査する検査器の組。 -/
def ReflectChecker.resolved (K : ReflectChecker) (r : PrimName → List (Option String) → List Nat → Exprs → Expr) :
    ReflectChecker where
  checkExprAt q rows Δ C Γ Φ R p path e a ε g :=
    K.checkExprAt q rows Δ C Γ Φ R p path (PredicateCalls.resolveExprWith r e) a ε g
  checkBlockAt q rows Δ C Γ Φ R p path b a ε g :=
    K.checkBlockAt q rows Δ C Γ Φ R p path (PredicateCalls.resolveBlockWith r b) a ε g
  checkArmsAt q rows Δ C Γ Φ R p path arms a b ε g :=
    K.checkArmsAt q rows Δ C Γ Φ R p path (PredicateCalls.resolveArmsWith r arms) a b ε g
  checkTypesAt q rows Δ C Γ Φ R path es as ε g :=
    K.checkTypesAt q rows Δ C Γ Φ R path (PredicateCalls.resolveExprsWith r es) as ε g

section Lift

variable {K : ReflectChecker} {r : PrimName → List (Option String) → List Nat → Exprs → Expr}

/-- 定数の葉は解決で変わらない。 -/
theorem PredicateCalls.resolveExprWith_leaf (r : PrimName → List (Option String) → List Nat → Exprs → Expr)
    {e : Expr} (h : e.reflectLeaf = true) : PredicateCalls.resolveExprWith r e = e := by
  cases e <;> first | rfl | (simp [Expr.reflectLeaf] at h)

theorem ReflectChecker.resolved_coreSpec (hK : K.CoreSpec) : (K.resolved r).CoreSpec where
  expr_sub := fun ha hh hc => hK.expr_sub ha hh hc
  expr_refine := fun ha hh hc => hK.expr_refine ha hh hc
  block_sub := fun ha hh hc => hK.block_sub ha hh hc
  unknown := ⟨hK.unknown.1, hK.unknown.2⟩
  layer_mismatch := ⟨hK.layer_mismatch.1, hK.layer_mismatch.2.1, hK.layer_mismatch.2.2⟩
  paren_inv := fun hc => hK.paren_inv hc
  blockE_inv := fun hc => hK.blockE_inv hc
  last_inv := fun hc => hK.last_inv hc

theorem ReflectChecker.resolved_controlSpec (hK : K.ControlSpec) : (K.resolved r).ControlSpec where
  return_inv := fun hr hc => hK.return_inv hr hc
  const_inv := fun hc => hK.const_inv hc
  not_inv := fun hc => hK.not_inv hc
  ite_inv := fun hc => hK.ite_inv hc

theorem ReflectChecker.resolved_blockSpec (hK : K.BlockSpec) : (K.resolved r).BlockSpec where
  empty_inv := fun hc => hK.empty_inv hc
  bind_inv := fun hc => hK.bind_inv hc
  discard_inv := fun hc => hK.discard_inv hc
  lastBind_inv := fun hc => hK.lastBind_inv hc
  lastDiscard_inv := fun hc => hK.lastDiscard_inv hc

theorem ReflectChecker.resolved_opSpec (hK : K.OpSpec) : (K.resolved r).OpSpec where
  neg_inv := fun ha hh hc => hK.neg_inv ha hh hc
  binary_inv := fun ha hh hc => hK.binary_inv ha hh hc

theorem ReflectChecker.resolved_leafSpec (hK : K.LeafSpec) : (K.resolved r).LeafSpec where
  local_inv := fun hctx ha hp hc => hK.local_inv hctx ha hp hc
  boolLit_inv := fun ha hp hc => hK.boolLit_inv ha hp hc

theorem ReflectChecker.resolved_literalSpec (hK : K.LiteralSpec) : (K.resolved r).LiteralSpec where
  leaf_inv := fun {q rows Δ C Γ Φ R p path e a ε g} hleaf hp hc => by
    change K.checkExprAt q rows Δ C Γ Φ R p path (PredicateCalls.resolveExprWith r e) a ε g = true at hc
    rw [PredicateCalls.resolveExprWith_leaf r hleaf] at hc
    exact hK.leaf_inv hleaf hp hc
  nullCon_inv := fun hp hc => hK.nullCon_inv hp hc

theorem ReflectChecker.resolved_shortSpec (hK : K.ShortSpec) : (K.resolved r).ShortSpec :=
  ⟨fun ha hc => hK.1 ha hc, fun hc => hK.2.1 hc, fun ha hc => hK.2.2.1 ha hc, fun hc => hK.2.2.2 hc⟩

theorem ReflectChecker.resolved_branchSpec (hK : K.BranchSpec) : (K.resolved r).BranchSpec where
  elseIf_inv := fun hc => hK.elseIf_inv hc
  ifOnly_inv := fun hr hc => hK.ifOnly_inv hr hc
  seq_inv := fun hr hc => hK.seq_inv hr hc

theorem ReflectChecker.resolved_patSpec (hK : K.PatSpec) : (K.resolved r).PatSpec :=
  ⟨fun hc => hK.1 hc, fun hc => hK.2 hc⟩

theorem ReflectChecker.resolved_armsSpec (hK : K.ArmsSpec) : (K.resolved r).ArmsSpec where
  peel := fun hc => hK.peel hc
  unknown := hK.unknown
  plain_inv := fun hc => hK.plain_inv hc
  guarded_inv := fun hc => hK.guarded_inv hc
  matchE_inv := fun hc => hK.matchE_inv hc

theorem ReflectChecker.resolved_dataSpec (hK : K.DataSpec) : (K.resolved r).DataSpec where
  conCall_inv := fun hc => hK.conCall_inv hc
  record_inv := fun hr hc => hK.record_inv hr hc
  recordUpdate_inv := fun hr hc => hK.recordUpdate_inv hr hc
  list_inv := fun hr hc => hK.list_inv hr hc

theorem ReflectChecker.resolved_typesCons (hK : K.TypesConsSpec) : (K.resolved r).TypesConsSpec :=
  fun hc => hK hc

theorem ReflectChecker.resolved_typesNil (hK : K.TypesNilSpec) : (K.resolved r).TypesNilSpec :=
  hK

end Lift

/-! ## 解決の関数の出力の形と、解決が保つ値 -/

/-- 解決の関数の出力は、元の呼出しか、穴を持つ呼出し（`.partialCall`）である。 -/
def PredicateCalls.ResolverShape (r : PrimName → List (Option String) → List Nat → Exprs → Expr) : Prop :=
  ∀ name labels positions args, r name labels positions args = .call (.primName name [] [] []) labels positions args ∨
    ∃ f names hs ret eff, r name labels positions args = .partialCall f names hs ret eff

private theorem PredicateProjectionCalls.resolveCall_found_partial {rows : PredicateProjectionCalls.Rows} {p : Program}
    {entry : PredicateRows.Entry} {target e : Expr}
    (he : ((PredicateProjectionCalls.resolve rows p entry target).orElse fun _ =>
      (PredicateProjectionCalls.scalarName rows entry).bind fun key => PredicateCalls.resolvedCall key entry target) =
        some e) :
    ∃ f names hs ret eff, e = Expr.partialCall f names hs ret eff := by
  cases hres : PredicateProjectionCalls.resolve rows p entry target with
  | some e' =>
    rw [hres] at he
    simp only [Option.orElse] at he
    cases he
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := PredicateProjectionCalls.resolve_spec hres
    exact ⟨_, _, _, _, _, rfl⟩
  | none =>
    rw [hres] at he
    simp only [Option.orElse] at he
    obtain ⟨key, _, he⟩ := Option.bind_eq_some_iff.mp he
    unfold PredicateCalls.resolvedCall at he
    obtain ⟨v, _, he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨t, _, he⟩ := Option.bind_eq_some_iff.mp he
    cases he
    exact ⟨_, _, _, _, _, rfl⟩

/-- 型付けの準備が使う解決の関数（`PredicateProjectionCalls.resolveCall`）の出力の形。 -/
theorem PredicateProjectionCalls.resolveCall_shape (rows : PredicateProjectionCalls.Rows) (p : Program) :
    PredicateCalls.ResolverShape (PredicateProjectionCalls.resolveCall rows p) := by
  intro name labels positions args
  have hpart : ∀ (o : Option Expr), (∀ e, o = some e → ∃ f names hs ret eff, e = Expr.partialCall f names hs ret eff) →
      o.getD (.call (.primName name [] [] []) labels positions args) =
          .call (.primName name [] [] []) labels positions args ∨
        ∃ f names hs ret eff, o.getD (.call (.primName name [] [] []) labels positions args) =
          .partialCall f names hs ret eff := by
    intro o ho
    cases o with
    | none => exact .inl rfl
    | some e =>
      obtain ⟨f, names, hs, ret, eff, rfl⟩ := ho e rfl
      exact .inr ⟨f, names, hs, ret, eff, rfl⟩
  unfold PredicateProjectionCalls.resolveCall
  split
  · exact .inl rfl
  · split
    · split
      · exact .inl rfl
      · exact hpart _ (fun e he => PredicateProjectionCalls.resolveCall_found_partial he)
    · exact .inl rfl

section Shape

variable {r : PrimName → List (Option String) → List Nat → Exprs → Expr}

/-- 呼出しの式の解決は、呼ぶ値と引数の列の解決か、穴を持つ呼出しである。 -/
theorem PredicateCalls.resolveExprWith_call_cases (hr : PredicateCalls.ResolverShape r) (f : Expr)
    (labels : List (Option String)) (positions : List Nat) (args : Exprs) :
    PredicateCalls.resolveExprWith r (.call f labels positions args) =
        .call (PredicateCalls.resolveExprWith r f) labels positions (PredicateCalls.resolveExprsWith r args) ∨
      ∃ f' names hs ret eff, PredicateCalls.resolveExprWith r (.call f labels positions args) =
        .partialCall f' names hs ret eff := by
  by_cases hf : ∃ name, f = .primName name [] [] []
  · obtain ⟨name, rfl⟩ := hf
    rcases hr name labels positions (PredicateCalls.resolveExprsWith r args) with h | h
    · left
      simp only [PredicateCalls.resolveExprWith]
      rw [h]
    · right
      simp only [PredicateCalls.resolveExprWith]
      exact h
  · left
    cases f <;> try rfl
    rename_i b ts es rs
    cases ts <;> cases es <;> cases rs <;> first | rfl | exact absurd ⟨b, rfl⟩ hf

mutual
  /-- 解決は、式の値（`valueOf?`）と欄の位置の値（`fieldValueOf?`）を保つ。 -/
  theorem PredicateCalls.resolveExprWith_values (hr : PredicateCalls.ResolverShape r) (e : Expr) :
      (PredicateCalls.resolveExprWith r e).valueOf? = e.valueOf? ∧
        (PredicateCalls.resolveExprWith r e).fieldValueOf? = e.fieldValueOf? := by
    cases e
    case paren x =>
      have ih := PredicateCalls.resolveExprWith_values hr x
      simp only [PredicateCalls.resolveExprWith, Expr.valueOf?, Expr.fieldValueOf?]
      exact ih
    case conCall c ts args =>
      have ih := PredicateCalls.resolveExprsWith_values hr args
      simp [PredicateCalls.resolveExprWith, Expr.valueOf?, Expr.fieldValueOf?, ih.1]
    case record c ts positions args =>
      have ih := PredicateCalls.resolveExprsWith_values hr args
      simp [PredicateCalls.resolveExprWith, Expr.valueOf?, Expr.fieldValueOf?, ih.1]
    case list t es =>
      have ih := PredicateCalls.resolveExprsWith_values hr es
      simp [PredicateCalls.resolveExprWith, Expr.valueOf?, Expr.fieldValueOf?, ih.2]
    case call f labels positions args =>
      rcases PredicateCalls.resolveExprWith_call_cases hr f labels positions args with h | ⟨f', names, hs, ret, eff, h⟩ <;>
        rw [h] <;> exact ⟨rfl, rfl⟩
    all_goals first
      | exact ⟨rfl, rfl⟩
      | (simp only [PredicateCalls.resolveExprWith]; exact ⟨rfl, rfl⟩)
      | (rename_i msg; cases msg <;> exact ⟨rfl, rfl⟩)
  termination_by sizeOf e
  decreasing_by all_goals first | omega | (simp_wf; omega) | (simp; omega) | simp

  /-- 解決は、欄の値の列（`fieldValues?`）とリストの要素の値の列（`elementValues?`）を保つ。 -/
  theorem PredicateCalls.resolveExprsWith_values (hr : PredicateCalls.ResolverShape r) (es : Exprs) :
      (PredicateCalls.resolveExprsWith r es).fieldValues? = es.fieldValues? ∧
        (PredicateCalls.resolveExprsWith r es).elementValues? = es.elementValues? := by
    cases es with
    | nil => exact ⟨rfl, rfl⟩
    | cons e rest =>
      have h1 := PredicateCalls.resolveExprWith_values hr e
      have h2 := PredicateCalls.resolveExprsWith_values hr rest
      simp [PredicateCalls.resolveExprsWith, Exprs.fieldValues?, Exprs.elementValues?, h1.1, h1.2, h2.1, h2.2]
  termination_by sizeOf es
  decreasing_by all_goals first | omega | (simp_wf; omega) | (simp; omega) | simp
end

/-- 解決は、呼出しの引数の位置の値（`argValueOf?`）を保つ。 -/
theorem PredicateCalls.resolveExprWith_argValueOf (hr : PredicateCalls.ResolverShape r) (e : Expr) :
    (PredicateCalls.resolveExprWith r e).argValueOf? = e.argValueOf? := by
  cases e
  case paren x =>
    simp only [PredicateCalls.resolveExprWith, Expr.argValueOf?]
    exact PredicateCalls.resolveExprWith_argValueOf hr x
  case list t es =>
    simp [PredicateCalls.resolveExprWith, Expr.argValueOf?, (PredicateCalls.resolveExprsWith_values hr es).2]
  case call f labels positions args =>
    rcases PredicateCalls.resolveExprWith_call_cases hr f labels positions args with h | ⟨f', names, hs, ret, eff, h⟩ <;>
      rw [h] <;> rfl
  all_goals first
    | rfl
    | (have hv := (PredicateCalls.resolveExprWith_values hr _).1
       simp only [PredicateCalls.resolveExprWith, Expr.argValueOf?, Expr.valueOf?] at hv ⊢
       done)
    | (simp only [PredicateCalls.resolveExprWith]; simp [Expr.argValueOf?, Expr.valueOf?])
    | (rename_i msg; cases msg <;> rfl)
termination_by structural e

/-- 解決は、評価する引数の列（`Exprs.evaluated`）と交換する。 -/
theorem PredicateCalls.resolveExprsWith_evaluated (hr : PredicateCalls.ResolverShape r) :
    (es : Exprs) → (PredicateCalls.resolveExprsWith r es).evaluated = PredicateCalls.resolveExprsWith r es.evaluated
  | .nil => rfl
  | .cons e rest => by
      simp only [PredicateCalls.resolveExprsWith, Exprs.evaluated_cons, PredicateCalls.resolveExprWith_argValueOf hr e]
      cases e.argValueOf? with
      | some _ => exact PredicateCalls.resolveExprsWith_evaluated hr rest
      | none =>
        simp only [PredicateCalls.resolveExprsWith]
        rw [PredicateCalls.resolveExprsWith_evaluated hr rest]

/-- 解決は、全ての引数が値の列（`Exprs.values?`）を保つ。 -/
theorem PredicateCalls.resolveExprsWith_values? (hr : PredicateCalls.ResolverShape r) :
    (es : Exprs) → (PredicateCalls.resolveExprsWith r es).values? = es.values?
  | .nil => rfl
  | .cons e rest => by
      simp only [PredicateCalls.resolveExprsWith, Exprs.values_cons, PredicateCalls.resolveExprWith_argValueOf hr e,
        PredicateCalls.resolveExprsWith_values? hr rest]

/-- 解決は、直接の呼出しの頭（`directCallee`）を保つ。 -/
theorem PredicateCalls.resolveExprWith_directCallee (hr : PredicateCalls.ResolverShape r) (f : Expr) :
    directCallee (PredicateCalls.resolveExprWith r f) = directCallee f := by
  cases f
  case call g labels positions args =>
    rcases PredicateCalls.resolveExprWith_call_cases hr g labels positions args with h | ⟨f', names, hs, ret, eff, h⟩ <;>
      rw [h] <;> rfl
  all_goals first | rfl | (simp only [PredicateCalls.resolveExprWith]; rfl) | (rename_i msg; cases msg <;> rfl)

/-- 解決は、値だけの呼出しの値の列（`callValues?`）を保つ。 -/
theorem PredicateCalls.resolve_callValues (hr : PredicateCalls.ResolverShape r) (f : Expr) (args : Exprs) :
    callValues? (PredicateCalls.resolveExprWith r f) (PredicateCalls.resolveExprsWith r args) = callValues? f args := by
  unfold callValues?
  rw [PredicateCalls.resolveExprWith_directCallee hr f, PredicateCalls.resolveExprsWith_values? hr args]

/-- 呼ぶ値の宣言の結果の型の sort は、解決した呼ぶ値でも同じである（名前は解決で変わらない）。 -/
theorem CalleeRetSort.resolve {q : Check.Input} {f : Expr} {s : «Sort»} (h : CalleeRetSort q f s) :
    CalleeRetSort q (PredicateCalls.resolveExprWith r f) s := by
  cases f <;> first | exact h | exact h.elim

/-- 解決した呼ぶ値についての型の位置の対応は、元の呼ぶ値についての対応である。 -/
theorem CalleeSlotAt.of_resolve {q : Check.Input} {f : Expr} {a : Ty}
    (h : CalleeSlotAt q (PredicateCalls.resolveExprWith r f) a) : CalleeSlotAt q f a := by
  intro fn ts effs rs fd hf
  subst hf
  exact h fn ts effs rs fd rfl

end Shape

/-! ## 穴を持つ呼出しを断る規則 -/

/-- 外部の関数の呼出しの規則（`E_CallExternal`・`E_CallExternalValues`）が、呼ぶ値が関数か組込みの名前の呼出しの式を
断ること（`CallOtherSpec` の二つ目）。 -/
def ReflectChecker.CallExternalSpec (K : ReflectChecker) : Prop :=
  ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {f : Expr} {labels : List (Option String)} {positions : List Nat}
    {args : Exprs} {a : Ty} {ε : Eff} {r : Rule} {h : Hints} {gs : List Guide},
    (r = .E_CallExternal ∨ r = .E_CallExternalValues) →
    ((∃ fn ts effs rs, f = .funName fn ts effs rs) ∨ (∃ b ts effs rs, f = .primName b ts effs rs)) →
    K.checkExprAt q rows Δ C Γ Φ R p path (.call f labels positions args) a ε (.node r h gs) = false

/-- 直接の呼出しの規則と外部の関数の呼出しの規則、右辺が呼出しのパイプの規則は、穴を持つ呼出しの式（`.partialCall`）を
断る。 -/
structure ReflectChecker.PartialCallSpec (K : ReflectChecker) : Prop where
  call : ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred}
    {R : Option Ty} {p : Position} {path : List Nat} {f : Expr} {names : List String} {hs : HoleArgs} {ret : Ty}
    {eff : Eff} {a : Ty} {ε : Eff} {r : Rule} {h : Hints} {gs : List Guide},
    (r = .E_CallDirect ∨ r = .E_CallDirectValues ∨ r = .E_CallExternal ∨ r = .E_CallExternalValues) →
    K.checkExprAt q rows Δ C Γ Φ R p path (.partialCall f names hs ret eff) a ε (.node r h gs) = false
  pipeCall : ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred}
    {R : Option Ty} {p : Position} {path : List Nat} {l f : Expr} {names : List String} {hs : HoleArgs} {ret : Ty}
    {eff : Eff} {a : Ty} {ε : Eff} {h : Hints} {gs : List Guide},
    K.checkExprAt q rows Δ C Γ Φ R p path (.pipe l (.partialCall f names hs ret eff)) a ε
      (.node .E_PipeCallDirect h gs) = false

theorem Check.reflectChecker_partialCallSpec : Check.reflectChecker.PartialCallSpec where
  call := fun hr => by
    rcases hr with rfl | rfl | rfl | rfl <;> (show Check.checkExprAt _ _ _ _ _ _ _ _ _ _ _ _ _ = false) <;>
      rw [Check.checkExprAt.eq_def] <;> simp
  pipeCall := by
    intros
    show Check.checkExprAt _ _ _ _ _ _ _ _ _ _ _ _ _ = false
    rw [Check.checkExprAt.eq_def]; simp

theorem CheckOpen.reflectChecker_partialCallSpec : CheckOpen.reflectChecker.PartialCallSpec where
  call := fun hr => by
    rcases hr with rfl | rfl | rfl | rfl <;> (show CheckOpen.checkExprAt _ _ _ _ _ _ _ _ _ _ _ _ _ = false) <;>
      rw [CheckOpen.checkExprAt.eq_def] <;> simp
  pipeCall := by
    intros
    show CheckOpen.checkExprAt _ _ _ _ _ _ _ _ _ _ _ _ _ = false
    rw [CheckOpen.checkExprAt.eq_def]; simp

theorem Check.reflectChecker_callExternal : Check.reflectChecker.CallExternalSpec :=
  fun hr hf => Check.reflectChecker_callOther.2 hr hf

theorem CheckOpen.reflectChecker_callExternal : CheckOpen.reflectChecker.CallExternalSpec :=
  fun hr hf => CheckOpen.reflectChecker_callOther.2 hr hf

/-! ## 呼出しの組とパイプの組のうち、解決した検査器の組へ移る欄 -/

section LiftCall

variable {K : ReflectChecker} {r : PrimName → List (Option String) → List Nat → Exprs → Expr}

theorem ReflectChecker.resolved_callDirect (hr : PredicateCalls.ResolverShape r) (hP : K.PartialCallSpec)
    (hK : K.CallDirectSpec) : (K.resolved r).CallDirectSpec := by
  intro q rows Δ C Γ Φ R p path f labels positions args a ε h gs ha hh hc
  change K.checkExprAt q rows Δ C Γ Φ R p path (PredicateCalls.resolveExprWith r (.call f labels positions args)) a ε
    (.node .E_CallDirect h gs) = true at hc
  rcases PredicateCalls.resolveExprWith_call_cases hr f labels positions args with he | ⟨f', names, hs, ret, eff, he⟩
  · rw [he] at hc
    obtain ⟨ga, rfl, hta, hslot, hfun⟩ := hK ha hh hc
    refine ⟨ga, rfl, ?_, fun s hs hx => hslot s hs.resolve hx, hfun.of_resolve⟩
    show K.checkTypesAt q rows Δ C Γ Φ R (child path 0) (PredicateCalls.resolveExprsWith r args.evaluated) (h.tys 0) ε ga
      = true
    rw [← PredicateCalls.resolveExprsWith_evaluated hr]
    exact hta
  · rw [he, hP.call (.inl rfl)] at hc
    cases hc

theorem ReflectChecker.resolved_callValues (hr : PredicateCalls.ResolverShape r) (hP : K.PartialCallSpec)
    (hK : K.CallValuesSpec) : (K.resolved r).CallValuesSpec := by
  intro q rows Δ C Γ Φ R p path f labels positions args a ε h gs ha hh hc
  change K.checkExprAt q rows Δ C Γ Φ R p path (PredicateCalls.resolveExprWith r (.call f labels positions args)) a ε
    (.node .E_CallDirectValues h gs) = true at hc
  rcases PredicateCalls.resolveExprWith_call_cases hr f labels positions args with he | ⟨f', names, hs, ret, eff, he⟩
  · rw [he] at hc
    obtain ⟨hg, ⟨vs, hvs⟩, hslot, hfun⟩ := hK ha hh hc
    rw [PredicateCalls.resolve_callValues hr] at hvs
    exact ⟨hg, ⟨vs, hvs⟩, fun s hs hx => hslot s hs.resolve hx, hfun.of_resolve⟩
  · rw [he, hP.call (.inr (.inl rfl))] at hc
    cases hc

theorem ReflectChecker.resolved_callExternal (hr : PredicateCalls.ResolverShape r) (hP : K.PartialCallSpec)
    (hK : K.CallExternalSpec) : (K.resolved r).CallExternalSpec := by
  intro q rows Δ C Γ Φ R p path f labels positions args a ε rule h gs hrule hf
  change K.checkExprAt q rows Δ C Γ Φ R p path (PredicateCalls.resolveExprWith r (.call f labels positions args)) a ε
    (.node rule h gs) = false
  rcases PredicateCalls.resolveExprWith_call_cases hr f labels positions args with he | ⟨f', names, hs, ret, eff, he⟩
  · rw [he]
    have hf' : PredicateCalls.resolveExprWith r f = f := by
      rcases hf with ⟨fn, ts, effs, rs, rfl⟩ | ⟨b, ts, effs, rs, rfl⟩ <;> rfl
    rw [hf']
    exact hK hrule hf
  · rw [he]
    rcases hrule with rfl | rfl
    · exact hP.call (.inr (.inr (.inl rfl)))
    · exact hP.call (.inr (.inr (.inr rfl)))

theorem ReflectChecker.resolved_pipeSpec (hr : PredicateCalls.ResolverShape r) (hP : K.PartialCallSpec)
    (hK : K.PipeSpec) : (K.resolved r).PipeSpec where
  pipeApply_inv := fun ha hh hc => by
    obtain ⟨gl, hgs, hl, hslot, hfun⟩ := hK.pipeApply_inv ha hh hc
    exact ⟨gl, hgs, hl, fun s hs hx => hslot s hs.resolve hx, hfun.of_resolve⟩
  pipeCall_inv := fun {q rows Δ C Γ Φ R p path l f labels positions args a ε h gs} ha hh hc => by
    change K.checkExprAt q rows Δ C Γ Φ R p path
      (.pipe (PredicateCalls.resolveExprWith r l) (PredicateCalls.resolveExprWith r (.call f labels positions args))) a ε
      (.node .E_PipeCallDirect h gs) = true at hc
    rcases PredicateCalls.resolveExprWith_call_cases hr f labels positions args with he | ⟨f', names, hs, ret, eff, he⟩
    · rw [he] at hc
      obtain ⟨gl, ga, hgs, hl, hta, hslot, hfun⟩ := hK.pipeCall_inv ha hh hc
      exact ⟨gl, ga, hgs, hl, hta, fun s hs hx => hslot s hs.resolve hx, hfun.of_resolve⟩
    · rw [he, hP.pipeCall] at hc
      cases hc
  pipeConCall_inv := fun hc => hK.pipeConCall_inv hc
  pipeConValue_inv := fun hc => hK.pipeConValue_inv hc

end LiftCall

/-! ## 値の式の写しの安全性と、括弧の層の案内 -/

section ValueSafe

variable {S : List SortSlot} {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred}

theorem Exprs.fieldValues_isSome_mem : (es : Exprs) → es.fieldValues?.isSome = true →
    ∀ e ∈ es.reflectList, e.fieldValueOf?.isSome = true
  | .nil, _ => fun e he => by simp [Exprs.reflectList] at he
  | .cons x rest, h => by
      simp only [Exprs.fieldValues?] at h
      cases hx : x.fieldValueOf? with
      | none => simp [hx] at h
      | some v =>
        cases hr : rest.fieldValues? with
        | none => simp [hx, hr] at h
        | some vs =>
          intro e he
          simp only [Exprs.reflectList, List.mem_cons] at he
          rcases he with rfl | he
          · simp [hx]
          · exact Exprs.fieldValues_isSome_mem rest (by simp [hr]) e he

theorem Exprs.elementValues_isSome_mem : (es : Exprs) → es.elementValues?.isSome = true →
    ∀ e ∈ es.reflectList, e.fieldValueOf?.isSome = true
  | .nil, _ => fun e he => by simp [Exprs.reflectList] at he
  | .cons x rest, h => by
      simp only [Exprs.elementValues?] at h
      cases hx : x.valueOf? with
      | none => simp [hx] at h
      | some v =>
        cases hr : rest.elementValues? with
        | none => simp [hx, hr] at h
        | some vs =>
          intro e he
          simp only [Exprs.reflectList, List.mem_cons] at he
          rcases he with rfl | he
          · simp [Expr.fieldValueOf_of_valueOf hx]
          · exact Exprs.elementValues_isSome_mem rest (by simp [hr]) e he

mutual
/-- 欄の位置の値（`fieldValueOf?`）を持つ式の写しは、どの案内でも安全である（局所・定数の葉・引数の無い構成子・欄が
全て値の構成子の呼出しと record の構成・要素が全て値のリストと、その括弧）。 -/
theorem Expr.reflectCases?_safe_of_fieldValue (hE : E.Safe S) (e : Expr) (h : e.fieldValueOf?.isSome = true) :
    ∀ g o, e.reflectCases? B E path g = some o → ReflectSlotOut.Safe S o := by
  intro g o ho
  cases e
  case paren x =>
      simp only [Expr.fieldValueOf?] at h
      unfold Expr.reflectCases? at ho
      obtain ⟨cs, _, ho⟩ := Option.bind_eq_some_iff.mp ho
      exact Expr.reflectCases?_safe_of_fieldValue hE x h _ o ho
  case «local» i =>
      unfold Expr.reflectCases? at ho
      obtain ⟨⟨t, b⟩, hx, ho⟩ := Option.bind_eq_some_iff.mp ho
      dsimp only at ho
      split at ho
      · cases ho
        have hv : ReflectValue.Safe S (t, b.erase) := hE _ (List.mem_of_getElem? hx)
        exact ⟨reflectTermCases_safe (S := S) (g := .truth) True.intro hv, fun _ hb => by cases hb⟩
      · cases ho
  case nullCon c ts =>
      unfold Expr.reflectCases? at ho
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp ho
      exact ⟨reflectTermCases_safe True.intro (ReflectTermEnv.con?_safe (fun _ h => by cases h) hx),
        fun _ hb => by cases hb⟩
  case conCall c ts args =>
      have hargs : args.fieldValues?.isSome = true := by
        simp only [Expr.fieldValueOf?, Option.isSome_map] at h; exact h
      unfold Expr.reflectCases? at ho
      obtain ⟨gs, _, ho⟩ := Option.bind_eq_some_iff.mp ho
      obtain ⟨os, hos, ho⟩ := Option.bind_eq_some_iff.mp ho
      generalize hro : reflectOuts os = ro at ho
      obtain ⟨cs0, obs⟩ := ro
      obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp ho
      have hosS := Exprs.reflectCasesList?_safe_of_nil hE
        (Exprs.reflectCases?_safe_of_fieldValues hE args (Exprs.fieldValues_isSome_mem args hargs)) hos
      obtain ⟨houtC, houtO⟩ := reflectOuts_safe hosS
      rw [hro] at houtC houtO
      exact ⟨reflectCombine_safe houtC (fun xs v hxs hv => ReflectTermEnv.con?_safe hxs hv) hcs, houtO⟩
  case record c ts positions args =>
      have hargs : args.fieldValues?.isSome = true := by
        simp only [Expr.fieldValueOf?, Option.isSome_map] at h; exact h
      unfold Expr.reflectCases? at ho
      obtain ⟨gs, _, ho⟩ := Option.bind_eq_some_iff.mp ho
      obtain ⟨os, hos, ho⟩ := Option.bind_eq_some_iff.mp ho
      generalize hro : reflectOuts os = ro at ho
      obtain ⟨cs0, obs⟩ := ro
      obtain ⟨⟨d, n, fields⟩, _, ho⟩ := Option.bind_eq_some_iff.mp ho
      obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp ho
      have hosS := Exprs.reflectCasesList?_safe_of_nil hE
        (Exprs.reflectCases?_safe_of_fieldValues hE args (Exprs.fieldValues_isSome_mem args hargs)) hos
      obtain ⟨houtC, houtO⟩ := reflectOuts_safe hosS
      rw [hro] at houtC houtO
      exact ⟨reflectCombine_safe houtC (fun xs v hxs hv => by
        obtain ⟨ys, hys, hv⟩ := Option.bind_eq_some_iff.mp hv
        exact ReflectTermEnv.con?_safe (fun y hy => hxs y (reflectArgsInOrder_mem hys y hy)) hv) hcs, houtO⟩
  case list t es =>
      have hes : es.elementValues?.isSome = true := by
        simp only [Expr.fieldValueOf?, Option.isSome_map] at h; exact h
      unfold Expr.reflectCases? at ho
      obtain ⟨gs, _, ho⟩ := Option.bind_eq_some_iff.mp ho
      obtain ⟨os, hos, ho⟩ := Option.bind_eq_some_iff.mp ho
      generalize hro : reflectOuts os = ro at ho
      obtain ⟨cs0, obs⟩ := ro
      obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp ho
      have hosS := Exprs.reflectCasesList?_safe_of_nil hE
        (Exprs.reflectCases?_safe_of_fieldValues hE es (Exprs.elementValues_isSome_mem es hes)) hos
      obtain ⟨houtC, houtO⟩ := reflectOuts_safe hosS
      rw [hro] at houtC houtO
      exact ⟨reflectCombine_safe houtC (fun xs v hxs hv => by
        split at hv
        · cases hv
          exact ⟨ReflectValue.typeArgsSafeSlots_of_safe xs hxs, rfl⟩
        · cases hv) hcs, houtO⟩
  all_goals first
    | (simp [Expr.fieldValueOf?] at h; done)
    | (rw [Expr.reflectCases?_leaf rfl] at ho; exact reflectTermOut?_safe hE ho)
termination_by structural e

/-- 欄の位置の値を持つ式の列の各要素の写しは、どの案内でも安全である。 -/
theorem Exprs.reflectCases?_safe_of_fieldValues (hE : E.Safe S) :
    (es : Exprs) → (∀ e ∈ es.reflectList, e.fieldValueOf?.isSome = true) →
    ∀ e ∈ es.reflectList, ∀ g o, e.reflectCases? B E path g = some o → ReflectSlotOut.Safe S o
  | .nil, _ => fun e he => by simp [Exprs.reflectList] at he
  | .cons x rest, h => by
      intro e he
      simp only [Exprs.reflectList, List.mem_cons] at he
      rcases he with heq | he
      · rw [heq]
        exact Expr.reflectCases?_safe_of_fieldValue hE x (h x (by simp [Exprs.reflectList]))
      · exact Exprs.reflectCases?_safe_of_fieldValues hE rest
          (fun e' he' => h e' (by simp [Exprs.reflectList, he'])) e he
termination_by structural es _ => es
end

/-- 式の値（`valueOf?`）を持つ式の写しは、どの案内でも安全である。 -/
theorem Expr.reflectCases?_safe_of_value (hE : E.Safe S) {e : Expr} (h : e.valueOf?.isSome = true) (g : Guide)
    {o : ReflectSlotOut} (ho : e.reflectCases? B E path g = some o) : ReflectSlotOut.Safe S o := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
  exact Expr.reflectCases?_safe_of_fieldValue hE e (by simp [Expr.fieldValueOf_of_valueOf hv]) g o ho

/-- 括弧の層の案内で包んだ式の写しは、括弧を外した式の写しである。 -/
theorem Expr.reflectCases?_parenGuide (e : Expr) (gt : Guide) :
    e.reflectCases? B E path (e.reflectParenGuide gt) = (PredicateCalls.stripParens e).reflectCases? B E path gt := by
  cases e
  case paren x =>
    have ih := Expr.reflectCases?_parenGuide x gt
    simp only [Expr.reflectParenGuide, PredicateCalls.stripParens]
    rw [← ih]
    conv => lhs; unfold Expr.reflectCases?
    simp [Check.Guide.reflectChildren, Check.Guide.reflectPeel, reflectChild]
  all_goals rfl
termination_by structural e

end ValueSafe

/-! ## 内部の述語の呼出しを含む呼出しの組 -/

namespace ReflectChecker

/-- 内部の述語の呼出しの規則（`E_PredicateCall`）: 結果の型の位置は真偽値に対応し、値でない引数は式の値を持つ。 -/
def PredicateCallSpec (K : ReflectChecker) : Prop :=
  ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {ts : List Ty} {effs : List Eff} {rs : List RangeIx}
    {labels : List (Option String)} {positions : List Nat} {args : Exprs} {a : Ty} {ε : Eff} {h : Hints} {gs : List Guide},
    a.Support (· ∈ q.formation.atoms) → h.Support q.formation.atoms →
    K.checkExprAt q rows Δ C Γ Φ R p path (.call (.primName "String.charactersIn" ts effs rs) labels positions args) a ε
      (.node .E_PredicateCall h gs) = true →
    SlotCompatible (.fixed .boolean) a.reflectSlot ∧
      ∀ e ∈ args.reflectList, e.argValueOf?.isSome = false → e.valueOf?.isSome = true

/-- 欄の経路の内部の述語の呼出しの規則（`E_PredicateProject`）: `String.charactersIn` の呼出しでは、結果の型の位置は
真偽値に対応し、値でない引数は仮引数の位置 `0` にあって、括弧を外した式が子の案内と型の案内の位置 `1` で通る。 -/
def PredicateProjectSpec (K : ReflectChecker) : Prop :=
  ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {ts : List Ty} {effs : List Eff} {rs : List RangeIx}
    {labels : List (Option String)} {positions : List Nat} {args : Exprs} {a : Ty} {ε : Eff} {h : Hints} {gt : Guide},
    a.Support (· ∈ q.formation.atoms) → h.Support q.formation.atoms →
    K.checkExprAt q rows Δ C Γ Φ R p path (.call (.primName "String.charactersIn" ts effs rs) labels positions args) a ε
      (.node .E_PredicateProject h [gt]) = true →
    SlotCompatible (.fixed .boolean) a.reflectSlot ∧
      ∀ (i : Nat) (e : Expr), args.reflectList[i]? = some e → e.argValueOf?.isSome = false →
        positions[i]? = some 0 ∧
        K.checkExprAt q rows Δ C Γ Φ R .other (child path 0) (PredicateCalls.stripParens e) (h.ty 1) Eff.empty gt = true

/-- 判定の呼出しを解決した本体を検査する検査器の組の、呼出しの組。`CallSpec` の内部の述語の規則で呼出しが通らない
ことに替えて、内部の述語の二つの規則の分解の事実を持つ。 -/
structure CallSpecResolved (K : ReflectChecker) : Prop where
  types_nil : K.TypesNilSpec
  types_cons : K.TypesConsSpec
  callDirect_inv : K.CallDirectSpec
  callValues_inv : K.CallValuesSpec
  callExternal : K.CallExternalSpec
  predicateCall_inv : K.PredicateCallSpec
  predicateProject_inv : K.PredicateProjectSpec

end ReflectChecker

section CallResolved

private theorem guideSupport_one' {s : List Atom} {r : Rule} {h : Hints} {g1 : Guide}
    (hs : (Guide.node r h [g1]).Support s) : h.Support s ∧ g1.Support s := by
  simp only [Check.Guide.Support, Check.GuidesSupport] at hs
  exact ⟨hs.1, hs.2.1⟩

private theorem guideSupport_hints' {s : List Atom} {r : Rule} {h : Hints} {gs : List Guide}
    (hs : (Guide.node r h gs).Support s) : h.Support s := by
  simp only [Check.Guide.Support] at hs
  exact hs.1

private theorem stripParens_support' {q B} (e : Expr) (h : CheckSource.ExprSupport q B e) :
    CheckSource.ExprSupport q B (PredicateCalls.stripParens e) := by
  cases e <;> try exact h
  case paren e => exact stripParens_support' e h
termination_by structural e

private theorem stripParens_reflectOk {Renv : ReflectEnv} {tail : Bool} (e : Expr) (h : e.reflectOk Renv tail = true) :
    (PredicateCalls.stripParens e).reflectOk Renv tail = true := by
  cases e <;> try exact h
  case paren e =>
    simp only [Expr.reflectOk] at h
    exact stripParens_reflectOk e h
termination_by structural e

private theorem exprsSupport_get {q B} : (es : Exprs) → CheckSource.ExprsSupport q B es →
    ∀ e ∈ es.reflectList, CheckSource.ExprSupport q B e
  | .nil, _ => fun e he => by simp [Exprs.reflectList] at he
  | .cons x rest, h => by
      intro e he
      simp only [Exprs.reflectList, List.mem_cons] at he
      simp only [CheckSource.ExprsSupport] at h
      rcases he with rfl | he
      · exact h.1
      · exact exprsSupport_get rest h.2 e he

variable {S : List SortSlot} {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred}

/-- 内部の述語に替わった `String.charactersIn` の引数の列の写しは、値でない引数の写しが各々の案内で安全なら安全である。 -/
theorem Exprs.reflectCasesList?_safe_predicate (hE : E.Safe S) (gt : Guide) :
    (positions : List Nat) → (es : Exprs) → (plans : List ReflectArgPlan) → ReflectArgPlan.Safe S plans →
    (∀ (i : Nat) (e : Expr), es.reflectList[i]? = some e → e.argValueOf?.isSome = false →
      plans[i]?.getD .translate = .translate → ∀ o,
      e.reflectCases? B E path (if positions[i]? = some 0 then e.reflectParenGuide gt else .unknown) = some o →
      ReflectSlotOut.Safe S o) →
    ∀ os, es.reflectCasesList? B E path true plans (es.reflectPredicateArgsGuide gt positions) = some os →
      ∀ o ∈ os, ReflectSlotOut.Safe S o
  | _, .nil, plans, _, _, os, h => by
      unfold Exprs.reflectCasesList? at h
      obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.mp h
      subst he
      intro o ho; cases ho
  | positions, .cons e rest, plans, hp, H, os, h => by
      have hhead : ∀ o, ((match ReflectArgPlan.headOf plans with
          | .fixed t a => some { cases := reflectTermCases .truth (some t, a) }
          | .translate => reflectTermOut? E e : Option ReflectSlotOut)) = some o → ReflectSlotOut.Safe S o := by
        intro o ho
        cases hh : ReflectArgPlan.headOf plans with
        | fixed t a =>
          rw [hh] at ho; cases ho
          exact ⟨reflectTermCases_safe (S := S) (g := .truth) True.intro (hp.headOf hh), fun _ hb => by cases hb⟩
        | translate => rw [hh] at ho; exact reflectTermOut?_safe hE ho
      have hplan0 : ReflectArgPlan.headOf plans = .translate → plans[0]?.getD .translate = .translate := by
        intro hh; cases plans <;> simp_all [ReflectArgPlan.headOf]
      have Htail : ∀ (i : Nat) (e' : Expr), rest.reflectList[i]? = some e' → e'.argValueOf?.isSome = false →
          plans.tail[i]?.getD .translate = .translate → ∀ o,
          e'.reflectCases? B E path (if positions.tail[i]? = some 0 then e'.reflectParenGuide gt else .unknown) =
            some o → ReflectSlotOut.Safe S o := by
        intro i e' he' hv hpl o ho
        refine H (i + 1) e' (by simpa [Exprs.reflectList] using he') hv ?_ o ?_
        · cases plans <;> simp_all
        · cases positions with
          | nil => simpa using ho
          | cons k ks => exact ho
      cases hv : e.argValueOf?.isSome with
      | true =>
        have hg : (Exprs.cons e rest).reflectPredicateArgsGuide gt positions =
            rest.reflectPredicateArgsGuide gt positions.tail := by
          cases positions <;> simp [Exprs.reflectPredicateArgsGuide, hv]
        rw [hg] at h
        unfold Exprs.reflectCasesList? at h
        simp only [Bool.true_and, hv, ↓reduceIte] at h
        obtain ⟨o, ho, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨os', hos, rfl⟩ := Option.map_eq_some_iff.mp h
        have hrest := Exprs.reflectCasesList?_safe_predicate hE gt positions.tail rest plans.tail hp.tail Htail os' hos
        intro o' ho'
        rcases List.mem_cons.mp ho' with heq | ho'
        · rw [heq]; exact hhead o ho
        · exact hrest o' ho'
      | false =>
        have hg : (Exprs.cons e rest).reflectPredicateArgsGuide gt positions =
            .node .Types_cons {} [if positions[0]? = some 0 then e.reflectParenGuide gt else .unknown,
              rest.reflectPredicateArgsGuide gt positions.tail] := by
          cases positions with
          | nil => simp [Exprs.reflectPredicateArgsGuide, hv]
          | cons k ks =>
            simp only [Exprs.reflectPredicateArgsGuide, hv, Bool.false_eq_true, ↓reduceIte, List.getElem?_cons_zero,
              Option.some.injEq, List.tail_cons]
            congr 2
            by_cases hk : k = 0 <;> simp [hk]
        rw [hg] at h
        unfold Exprs.reflectCasesList? at h
        simp only [Bool.true_and, hv, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨gs, hgs, h⟩ := Option.bind_eq_some_iff.mp h
        simp [Check.Guide.reflectChildren, Check.Guide.reflectPeel] at hgs
        subst hgs
        obtain ⟨o, ho, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨os', hos, rfl⟩ := Option.map_eq_some_iff.mp h
        have hrest := Exprs.reflectCasesList?_safe_predicate hE gt positions.tail rest plans.tail hp.tail Htail os'
          (by simpa [reflectChild] using hos)
        have hO : ReflectSlotOut.Safe S o := by
          cases hh : ReflectArgPlan.headOf plans with
          | fixed t a =>
            rw [hh] at ho; cases ho
            exact ⟨reflectTermCases_safe (S := S) (g := .truth) True.intro (hp.headOf hh), fun _ hb => by cases hb⟩
          | translate =>
            rw [hh] at ho
            exact H 0 e (by simp [Exprs.reflectList]) hv (hplan0 hh) o (by simpa [reflectChild] using ho)
        intro o' ho'
        rcases List.mem_cons.mp ho' with heq | ho'
        · rw [heq]; exact hO
        · exact hrest o' ho'

/-- 呼出しの式の、層を外した案内についての言明（判定の呼出しを解決した本体を検査する検査器の組の版）。引数の列の言明と、
引数の括弧を外した式の言明を前提とする。 -/
theorem Expr.reflectTypedAtFor_callResolved {K : ReflectChecker} (hK : K.CoreSpec) (hC : K.CallSpecResolved)
    {Renv : ReflectEnv} {f : Expr} {labels : List (Option String)} {positions : List Nat}
    {args : Exprs} (hargs : args.ReflectTypedFor K S B Renv)
    (hstrip : ∀ e ∈ args.reflectList, (PredicateCalls.stripParens e).ReflectTypedFor K S B Renv)
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path' : List Nat} {a : Ty} {ε : Eff} {g : Guide}
    (hp : g.reflectPeel = g) :
    Expr.ReflectTypedAtFor K S B Renv (.call f labels positions args) q rows Δ C Γ Φ R p path' a ε E path g := by
  intro o hD hV hE hok hsup hes hpath hc ho
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨os, hos, hout⟩ := Option.bind_eq_some_iff.mp ho
  have hargsS : CheckSource.ExprsSupport q.formation q.B args := hes.2
  have hokArgs := Expr.reflectOk_call_args hok
  have hfinish : (∀ o' ∈ os, ReflectSlotOut.Safe S o') →
      (∀ s, CalleeRetSort q f s → (∀ k, s ≠ .target k) → SlotCompatible (.fixed s) a.reflectSlot) →
      CalleeSlotAt q f a → ReflectTypedResult S a o :=
    fun hosS hslot hfun => reflectCallOut?_typedResult hD hpath hosS hslot hfun hout
  have hfx : (∃ fn ts effs rs, f = .funName fn ts effs rs) ∨ (∃ b ts effs rs, f = .primName b ts effs rs) := by
    cases f <;> first | exact .inl ⟨_, _, _, _, rfl⟩ | exact .inr ⟨_, _, _, _, rfl⟩ |
      (simp [reflectCallOut?] at hout)
  -- 内部の述語の二つの規則: 結果は `String.charactersIn` の写しで、真偽値の位置に対応する。
  have hpred : ∀ {ts effs rs}, f = .primName "String.charactersIn" ts effs rs →
      SlotCompatible (.fixed .boolean) a.reflectSlot → (∀ o' ∈ os, ReflectSlotOut.Safe S o') →
      ReflectTypedResult S a o := by
    intro ts effs rs hf hslot hosS
    subst hf
    obtain ⟨hsafe, hat⟩ := reflectCallOut?_charactersIn hpath hosS hout
    refine ⟨hsafe, fun c hc => ?_⟩
    rw [ErasedTy.reflectSlot_erase, hat c hc]
    exact hslot
  rcases reflectCallGuide?_cases hgs with hd | ⟨_, hv, rfl⟩ | ⟨ts, effs, rs, hh, rfl, hpc, rfl⟩ |
      ⟨ts, effs, rs, hh, gt, rfl, hpc, rfl⟩
  · rcases Check.Guide.reflectChildren_eq_some hd with hu | ⟨r, hh, hr, hn, hl⟩
    · rw [hp] at hu
      subst hu
      rw [hK.unknown.1] at hc
      cases hc
    · rw [hp] at hn
      subst hn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · obtain ⟨ga, rfl, hta, hslot, hfun⟩ := hC.callDirect_inv hsup.ty (guideSupport_hints' hsup.guide) hc
        have hgS := guideSupport_one' hsup.guide
        have hosS := Exprs.reflectCasesList?_safe_of_reflectTypedFor_call hC.types_cons (skipValues := true) hargs hD
          hV hE hpath hsup.ctx hsup.ret hsup.input (Ty.SupportList.iff.mp (hgS.1.tys 0)) hgS.2 hargsS hokArgs
          (by simpa using hta) hos
        exact hfinish hosS hslot hfun
      · rw [hC.callExternal (.inl rfl) hfx] at hc
        cases hc
  · obtain ⟨gv, hgv⟩ := Option.isSome_iff_exists.mp hv
    rcases Check.Guide.reflectChildren_eq_some hgv with hu | ⟨r, hh, hr, hn, hl⟩
    · rw [hp] at hu
      subst hu
      rw [hK.unknown.1] at hc
      cases hc
    · rw [hp] at hn
      subst hn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · have hgS := guideSupport_hints' hsup.guide
        obtain ⟨_, ⟨vs, hvals⟩, hslot, hfun⟩ := hC.callValues_inv hsup.ty hgS hc
        obtain ⟨_, _, hvs⟩ := callValues_eq_some hvals
        have hev := Exprs.evaluated_of_values args hvs
        have hemp : ({} : Hints).Support q.formation.atoms :=
          ⟨Ty.SupportList.iff.mpr (by simp), by simp, by simp, by simp, by simp, by simp, by simp⟩
        have hosS := Exprs.reflectCasesList?_safe_of_reflectTypedFor_call hC.types_cons (skipValues := true) (as := [])
          (path' := child path' 0) (rows := rows) (Δ := Δ) (C := C) (Φ := Φ) (ε := ε) hargs hD hV hE hpath
          hsup.ctx hsup.ret hsup.input (by simp)
          (by simp only [reflectChild, List.getElem?_cons_zero, Option.getD_some, Check.Guide.Support,
            Check.GuidesSupport]; exact ⟨hemp, trivial⟩) hargsS hokArgs
          (by simpa [hev, reflectChild] using (hC.types_nil (q := q) (rows := rows) (Δ := Δ) (C := C) (Γ := Γ)
            (Φ := Φ) (R := R) (path := child path' 0) (ε := ε) (h := {}))) hos
        exact hfinish hosS hslot hfun
      · rw [hC.callExternal (.inr rfl) hfx] at hc
        cases hc
  · rw [hp] at hpc
    subst hpc
    obtain ⟨hslot, hval⟩ := hC.predicateCall_inv hsup.ty (guideSupport_hints' hsup.guide) hc
    refine hpred rfl hslot ?_
    refine Exprs.reflectCasesList?_safe_predicate hE .unknown positions args _ (reflectArgPlans_safe S _ _ _) ?_ os
      (by simpa [reflectChild] using hos)
    intro i e he hv _ o' ho'
    exact Expr.reflectCases?_safe_of_value hE (hval e (List.mem_of_getElem? he) hv) _ ho'
  · rw [hp] at hpc
    subst hpc
    have hgS := guideSupport_one' hsup.guide
    obtain ⟨hslot, hproj⟩ := hC.predicateProject_inv hsup.ty hgS.1 hc
    refine hpred rfl hslot ?_
    refine Exprs.reflectCasesList?_safe_predicate hE gt positions args _ (reflectArgPlans_safe S _ _ _) ?_ os
      (by simpa [reflectChild] using hos)
    intro i e he hv hpl o' ho'
    obtain ⟨hpos, hce⟩ := hproj i e he hv
    rw [hpos] at ho'
    simp only [↓reduceIte] at ho'
    rw [Expr.reflectCases?_parenGuide] at ho'
    have hmem := List.mem_of_getElem? he
    exact (hstrip e hmem q rows Δ C Γ Φ R .other (child path' 0) (hh.ty 1) Eff.empty E path gt o' hD hV hE
      (stripParens_reflectOk e (hokArgs i e he hpl))
      ⟨hsup.ctx, hsup.ret, hgS.1.ty 1, hgS.2, hsup.input⟩
      (stripParens_support' e (exprsSupport_get args hargsS e hmem)) hpath hce ho').1

end CallResolved

/-! ## 判定の呼出しを解決した本体の言明の組み上げ -/

/-- 規則ごとの分解の事実の束の、判定の呼出しを解決した本体を検査する検査器の組の版。呼出しの組だけが
`ReflectChecker.CallSpecResolved` に替わる。 -/
structure ReflectChecker.SpecResolved (K : ReflectChecker) : Prop where
  core : K.CoreSpec
  control : K.ControlSpec
  block : K.BlockSpec
  ops : K.OpSpec
  call : K.CallSpecResolved
  leaf : K.LeafSpec
  literal : K.LiteralSpec
  short : K.ShortSpec
  branch : K.BranchSpec
  pat : K.PatSpec
  arms : K.ArmsSpec
  data : K.DataSpec
  pipe : K.PipeSpec

/-- 括弧でない式では、括弧を外した式の言明は式の言明である。 -/
theorem Expr.ReflectTypedWithPipeFor.withStrip {K : ReflectChecker} {S : List SortSlot} {B : ReflectBodyEnv}
    {Renv : ReflectEnv} {e : Expr} (hs : PredicateCalls.stripParens e = e) (h : e.ReflectTypedWithPipeFor K S B Renv) :
    e.ReflectTypedWithPipeFor K S B Renv ∧ (PredicateCalls.stripParens e).ReflectTypedFor K S B Renv :=
  ⟨h, by rw [hs]; exact h.1⟩

/-- 呼出しの式の言明（判定の呼出しを解決した本体を検査する検査器の組の版）。 -/
theorem Expr.ReflectTypedFor.callResolved {K : ReflectChecker} (hK : K.CoreSpec) (hC : K.CallSpecResolved)
    {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {f : Expr} {labels : List (Option String)}
    {positions : List Nat} {args : Exprs} (hargs : args.ReflectTypedFor K S B Renv)
    (hstrip : ∀ e ∈ args.reflectList, (PredicateCalls.stripParens e).ReflectTypedFor K S B Renv) :
    (Expr.call f labels positions args).ReflectTypedFor K S B Renv := by
  intro q rows Δ C Γ Φ R p path' a ε E path g
  exact Expr.ReflectTypedAtFor.of_peeled hK (Expr.reflectReadsPeeled_call B f labels positions args)
    (fun a ε g hp => Expr.reflectTypedAtFor_callResolved hK hC hargs hstrip hp) g a ε

section AssembleResolved

variable {K : ReflectChecker} {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv}

mutual
  /-- 式の帰納法の結論（式の言明とパイプの右辺の子の言明）を、全ての式について示す。 -/
  theorem Expr.reflectTypedResolvedFor_of (hK : K.SpecResolved) : (e : Expr) →
      e.ReflectTypedWithPipeFor K S B Renv ∧ (PredicateCalls.stripParens e).ReflectTypedFor K S B Renv
    | .local i => Expr.ReflectTypedWithPipeFor.withStrip rfl (Expr.ReflectTypedWithPipeFor.of_typed (Expr.ReflectTypedFor.local hK.core hK.leaf i)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h))
    | .builderOp .. => Expr.ReflectTypedWithPipeFor.withStrip rfl (Expr.ReflectTypedWithPipeFor.of_none (fun _ _ _ => rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h))
    | .constE _ body => Expr.ReflectTypedWithPipeFor.withStrip rfl (Expr.ReflectTypedWithPipeFor.of_typed
        (Expr.ReflectTypedFor.constE hK.core hK.control (Expr.reflectTypedResolvedFor_of hK body).1.1)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h))
    | .funName .. => Expr.ReflectTypedWithPipeFor.withStrip rfl (Expr.ReflectTypedWithPipeFor.of_none (fun _ _ _ => rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h))
    | .funDicts .. => Expr.ReflectTypedWithPipeFor.withStrip rfl (Expr.ReflectTypedWithPipeFor.of_none (fun _ _ _ => rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h))
    | .methName .. => Expr.ReflectTypedWithPipeFor.withStrip rfl (Expr.ReflectTypedWithPipeFor.of_none (fun _ _ _ => rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h))
    | .primName .. => Expr.ReflectTypedWithPipeFor.withStrip rfl (Expr.ReflectTypedWithPipeFor.of_none (fun _ _ _ => rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h))
    | .opName .. => Expr.ReflectTypedWithPipeFor.withStrip rfl (Expr.ReflectTypedWithPipeFor.of_none (fun _ _ _ => rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h))
    | .opDicts .. => Expr.ReflectTypedWithPipeFor.withStrip rfl (Expr.ReflectTypedWithPipeFor.of_none (fun _ _ _ => rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h))
    | .raise .. => Expr.ReflectTypedWithPipeFor.withStrip rfl (Expr.ReflectTypedWithPipeFor.of_none (fun _ _ _ => rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h))
    | .handleFail .. => Expr.ReflectTypedWithPipeFor.withStrip rfl (Expr.ReflectTypedWithPipeFor.of_none (fun _ _ _ => rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h))
    | .nullCon _ _ => Expr.ReflectTypedWithPipeFor.withStrip rfl (Expr.ReflectTypedWithPipeFor.of_typed (Expr.ReflectTypedFor.nullCon hK.core hK.literal.nullCon_inv)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h))
    | .conValue .. => Expr.ReflectTypedWithPipeFor.withStrip rfl (Expr.ReflectTypedWithPipeFor.of_none (fun _ _ _ => rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h))
    | .literal _ => Expr.ReflectTypedWithPipeFor.withStrip rfl (Expr.ReflectTypedWithPipeFor.of_typed (Expr.ReflectTypedFor.leaf hK.core hK.literal.leaf_inv rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h))
    | .negInt _ => Expr.ReflectTypedWithPipeFor.withStrip rfl (Expr.ReflectTypedWithPipeFor.of_typed (Expr.ReflectTypedFor.leaf hK.core hK.literal.leaf_inv rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h))
    | .negFloat _ => Expr.ReflectTypedWithPipeFor.withStrip rfl (Expr.ReflectTypedWithPipeFor.of_typed (Expr.ReflectTypedFor.leaf hK.core hK.literal.leaf_inv rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h))
    | .negDecimal _ _ => Expr.ReflectTypedWithPipeFor.withStrip rfl (Expr.ReflectTypedWithPipeFor.of_typed (Expr.ReflectTypedFor.leaf hK.core hK.literal.leaf_inv rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h))
    | .negInteger8 _ => Expr.ReflectTypedWithPipeFor.withStrip rfl (Expr.ReflectTypedWithPipeFor.of_typed (Expr.ReflectTypedFor.leaf hK.core hK.literal.leaf_inv rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h))
    | .negInteger16 _ => Expr.ReflectTypedWithPipeFor.withStrip rfl (Expr.ReflectTypedWithPipeFor.of_typed (Expr.ReflectTypedFor.leaf hK.core hK.literal.leaf_inv rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h))
    | .negInteger32 _ => Expr.ReflectTypedWithPipeFor.withStrip rfl (Expr.ReflectTypedWithPipeFor.of_typed (Expr.ReflectTypedFor.leaf hK.core hK.literal.leaf_inv rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h))
    | .negFloat32 _ => Expr.ReflectTypedWithPipeFor.withStrip rfl (Expr.ReflectTypedWithPipeFor.of_typed (Expr.ReflectTypedFor.leaf hK.core hK.literal.leaf_inv rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h))
    | .unit => Expr.ReflectTypedWithPipeFor.withStrip rfl (Expr.ReflectTypedWithPipeFor.of_typed (Expr.ReflectTypedFor.leaf hK.core hK.literal.leaf_inv rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h))
    | .paren x => ⟨Expr.ReflectTypedWithPipeFor.of_typed (Expr.ReflectTypedFor.paren hK.core (Expr.reflectTypedResolvedFor_of hK x).1.1)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h), (Expr.reflectTypedResolvedFor_of hK x).2⟩
    | .block b => Expr.ReflectTypedWithPipeFor.withStrip rfl (Expr.ReflectTypedWithPipeFor.of_typed (Expr.ReflectTypedFor.block hK.core (Block.reflectTypedResolvedFor_of hK b))
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h))
    | .conCall _ _ args => Expr.ReflectTypedWithPipeFor.withStrip rfl (Expr.ReflectTypedWithPipeFor.conCall
        (Expr.ReflectTypedFor.conCall hK.core hK.call.types_cons hK.data.conCall_inv (Exprs.reflectTypedResolvedFor_of hK args)) (Exprs.reflectTypedResolvedFor_of hK args))
    | .record _ _ _ args => Expr.ReflectTypedWithPipeFor.withStrip rfl (Expr.ReflectTypedWithPipeFor.of_typed
        (Expr.ReflectTypedFor.record hK.core hK.call.types_cons hK.data.record_inv (Exprs.reflectTypedResolvedFor_of hK args))
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h))
    | .recordUpdate _ _ _ _ base args => Expr.ReflectTypedWithPipeFor.withStrip rfl (Expr.ReflectTypedWithPipeFor.of_typed
        (Expr.ReflectTypedFor.recordUpdate hK.core hK.call.types_cons hK.data.recordUpdate_inv (Expr.reflectTypedResolvedFor_of hK base).1.1 (Exprs.reflectTypedResolvedFor_of hK args))
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h))
    | .call _ _ _ args => Expr.ReflectTypedWithPipeFor.withStrip rfl (Expr.ReflectTypedWithPipeFor.call
        (Expr.ReflectTypedFor.callResolved hK.core hK.call (Exprs.reflectTypedResolvedFor_of hK args)
          (Exprs.reflectTypedResolvedFor_strip_of hK args)) (Exprs.reflectTypedResolvedFor_of hK args))
    | .pipe l rhs => Expr.ReflectTypedWithPipeFor.withStrip rfl (Expr.ReflectTypedWithPipeFor.of_typed
        (Expr.ReflectTypedFor.pipe hK.core hK.call.types_cons hK.pipe (Expr.reflectTypedResolvedFor_of hK l).1.1 (Expr.reflectTypedResolvedFor_of hK rhs).1.2)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h))
    | .partialCall .. => Expr.ReflectTypedWithPipeFor.withStrip rfl (Expr.ReflectTypedWithPipeFor.of_none (fun _ _ _ => rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h))
    | .partialCon .. => Expr.ReflectTypedWithPipeFor.withStrip rfl (Expr.ReflectTypedWithPipeFor.of_none (fun _ _ _ => rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h))
    | .binary op t l r => Expr.ReflectTypedWithPipeFor.withStrip rfl (Expr.ReflectTypedWithPipeFor.of_typed
        (Expr.ReflectTypedFor.binary hK.core hK.ops (Expr.reflectTypedResolvedFor_of hK l).1.1 (Expr.reflectTypedResolvedFor_of hK r).1.1)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h))
    | .neg t x => Expr.ReflectTypedWithPipeFor.withStrip rfl (Expr.ReflectTypedWithPipeFor.of_typed (Expr.ReflectTypedFor.neg hK.core hK.ops (Expr.reflectTypedResolvedFor_of hK x).1.1)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h))
    | .not x => Expr.ReflectTypedWithPipeFor.withStrip rfl (Expr.ReflectTypedWithPipeFor.of_typed (Expr.ReflectTypedFor.not hK.core hK.control (Expr.reflectTypedResolvedFor_of hK x).1.1)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h))
    | .and l r => Expr.ReflectTypedWithPipeFor.withStrip rfl (Expr.ReflectTypedWithPipeFor.of_typed
        (Expr.ReflectTypedFor.and hK.core hK.leaf hK.short (Expr.reflectTypedResolvedFor_of hK l).1.1 (Expr.reflectTypedResolvedFor_of hK r).1.1)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h))
    | .or l r => Expr.ReflectTypedWithPipeFor.withStrip rfl (Expr.ReflectTypedWithPipeFor.of_typed
        (Expr.ReflectTypedFor.or hK.core hK.leaf hK.short (Expr.reflectTypedResolvedFor_of hK l).1.1 (Expr.reflectTypedResolvedFor_of hK r).1.1)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h))
    | .list _ es => Expr.ReflectTypedWithPipeFor.withStrip rfl (Expr.ReflectTypedWithPipeFor.of_typed (Expr.ReflectTypedFor.list hK.core hK.call.types_cons hK.data.list_inv (Exprs.reflectTypedResolvedFor_of hK es))
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h))
    | .listSpread .. => Expr.ReflectTypedWithPipeFor.withStrip rfl (Expr.ReflectTypedWithPipeFor.of_none (fun _ _ _ => rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h))
    | .interpolation .. => Expr.ReflectTypedWithPipeFor.withStrip rfl (Expr.ReflectTypedWithPipeFor.of_none (fun _ _ _ => rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h))
    | .lam .. => Expr.ReflectTypedWithPipeFor.withStrip rfl (Expr.ReflectTypedWithPipeFor.of_none (fun _ _ _ => rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h))
    | .ite c yes no => Expr.ReflectTypedWithPipeFor.withStrip rfl (Expr.ReflectTypedWithPipeFor.of_typed
        (Expr.ReflectTypedFor.ite hK.core hK.control (Expr.reflectTypedResolvedFor_of hK c).1.1 (Block.reflectTypedResolvedFor_of hK yes)
          (Block.reflectTypedResolvedFor_of hK no))
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h))
    | .elseIf c yes no => Expr.ReflectTypedWithPipeFor.withStrip rfl (Expr.ReflectTypedWithPipeFor.of_typed
        (Expr.ReflectTypedFor.elseIf hK.core hK.branch (Expr.reflectTypedResolvedFor_of hK c).1.1 (Block.reflectTypedResolvedFor_of hK yes)
          (Expr.reflectTypedResolvedFor_of hK no).1.1)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h))
    | .ifOnly c yes => Expr.ReflectTypedWithPipeFor.withStrip rfl (Expr.ReflectTypedWithPipeFor.of_typed
        (Expr.ReflectTypedFor.ifOnly hK.core hK.branch (Expr.reflectTypedResolvedFor_of hK c).1.1 (Block.reflectTypedResolvedFor_of hK yes))
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h))
    | .matchE _ s arms => Expr.ReflectTypedWithPipeFor.withStrip rfl (Expr.ReflectTypedWithPipeFor.of_typed
        (Expr.ReflectTypedFor.matchE hK.core hK.arms (Expr.reflectTypedResolvedFor_of hK s).1.1 (Arms.reflectTypedResolvedFor_of hK arms))
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h))
    | .returnE _ x => Expr.ReflectTypedWithPipeFor.withStrip rfl (Expr.ReflectTypedWithPipeFor.of_typed
        (Expr.ReflectTypedFor.returnE hK.core hK.control (Expr.reflectTypedResolvedFor_of hK x).1.1)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h))
    | .tryResult .. => Expr.ReflectTypedWithPipeFor.withStrip rfl (Expr.ReflectTypedWithPipeFor.of_none (fun _ _ _ => rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h))
    | .tryOption .. => Expr.ReflectTypedWithPipeFor.withStrip rfl (Expr.ReflectTypedWithPipeFor.of_none (fun _ _ _ => rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h))
    | .tryResultDie .. => Expr.ReflectTypedWithPipeFor.withStrip rfl (Expr.ReflectTypedWithPipeFor.of_none (fun _ _ _ => rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h))
    | .tryOptionDie .. => Expr.ReflectTypedWithPipeFor.withStrip rfl (Expr.ReflectTypedWithPipeFor.of_none (fun _ _ _ => rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h))
    | .withE .. => Expr.ReflectTypedWithPipeFor.withStrip rfl (Expr.ReflectTypedWithPipeFor.of_none (fun _ _ _ => rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h))
    | .lazyE .. => Expr.ReflectTypedWithPipeFor.withStrip rfl (Expr.ReflectTypedWithPipeFor.of_none (fun _ _ _ => rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h))
    | .handleE .. => Expr.ReflectTypedWithPipeFor.withStrip rfl (Expr.ReflectTypedWithPipeFor.of_none (fun _ _ _ => rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h))
    | .resume .. => Expr.ReflectTypedWithPipeFor.withStrip rfl (Expr.ReflectTypedWithPipeFor.of_none (fun _ _ _ => rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h))
    | .externalName .. => Expr.ReflectTypedWithPipeFor.withStrip rfl (Expr.ReflectTypedWithPipeFor.of_none (fun _ _ _ => rfl)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h))
  termination_by structural e => e

  /-- 式の列の言明を、全ての式の列について示す。 -/
  theorem Exprs.reflectTypedResolvedFor_of (hK : K.SpecResolved) : (es : Exprs) → es.ReflectTypedFor K S B Renv
    | .nil => Exprs.ReflectTypedFor.nil
    | .cons e rest => Exprs.ReflectTypedFor.cons (Expr.reflectTypedResolvedFor_of hK e).1.1 (Exprs.reflectTypedResolvedFor_of hK rest)
  termination_by structural es => es

  /-- 式の列の各要素の括弧を外した式の言明を示す。 -/
  theorem Exprs.reflectTypedResolvedFor_strip_of (hK : K.SpecResolved) : (es : Exprs) →
      ∀ e ∈ es.reflectList, (PredicateCalls.stripParens e).ReflectTypedFor K S B Renv
    | .nil => fun e he => by simp [Exprs.reflectList] at he
    | .cons x rest => fun e he => by
        simp only [Exprs.reflectList, List.mem_cons] at he
        rcases he with heq | he
        · rw [heq]; exact (Expr.reflectTypedResolvedFor_of hK x).2
        · exact Exprs.reflectTypedResolvedFor_strip_of hK rest e he
  termination_by structural es => es

  /-- 腕の列の言明を、全ての腕の列について示す。 -/
  theorem Arms.reflectTypedResolvedFor_of (hK : K.SpecResolved) : (arms : Arms) → arms.ReflectTypedFor K S B Renv
    | .nil => Arms.ReflectTypedFor.nil
    | .cons _ none body rest => Arms.ReflectTypedFor.cons_plain hK.arms (Block.reflectTypedResolvedFor_of hK body) (Arms.reflectTypedResolvedFor_of hK rest)
    | .cons _ (some ge) body rest => Arms.ReflectTypedFor.cons_guarded hK.arms (Expr.reflectTypedResolvedFor_of hK ge).1.1
        (Block.reflectTypedResolvedFor_of hK body) (Arms.reflectTypedResolvedFor_of hK rest)
  termination_by structural arms => arms

  /-- ブロックの言明を、全てのブロックについて示す。 -/
  theorem Block.reflectTypedResolvedFor_of (hK : K.SpecResolved) : (b : Block) → b.ReflectTypedFor K S B Renv
    | .builderBind _ _ => Block.ReflectTypedFor.builderBind
    | .empty => Block.ReflectTypedFor.empty hK.core hK.block
    | .last e => Block.ReflectTypedFor.last hK.core (Expr.reflectTypedResolvedFor_of hK e).1.1
    | .lastBind _ _ e => Block.ReflectTypedFor.lastBind hK.core hK.block (Expr.reflectTypedResolvedFor_of hK e).1.1
    | .lastDiscard e => Block.ReflectTypedFor.lastDiscard hK.core hK.block (Expr.reflectTypedResolvedFor_of hK e).1.1
    | .bind _ _ e rest => Block.ReflectTypedFor.bind hK.core hK.block (Expr.reflectTypedResolvedFor_of hK e).1.1 (Block.reflectTypedResolvedFor_of hK rest)
    | .discard e rest => Block.ReflectTypedFor.discard hK.core hK.block (Expr.reflectTypedResolvedFor_of hK e).1.1 (Block.reflectTypedResolvedFor_of hK rest)
    | .seq e rest => Block.ReflectTypedFor.seq hK.core hK.branch (Expr.reflectTypedResolvedFor_of hK e).1.1 (Block.reflectTypedResolvedFor_of hK rest)
    | .lastPat _ _ _ e => Block.ReflectTypedFor.lastPat hK.core hK.pat (Expr.reflectTypedResolvedFor_of hK e).1.1
    | .bindPat _ _ _ e rest => Block.ReflectTypedFor.bindPat hK.core hK.pat (Expr.reflectTypedResolvedFor_of hK e).1.1
        (Block.reflectTypedResolvedFor_of hK rest)
  termination_by structural b => b
end


end AssembleResolved

/-- 組み上げのブロックの言明（判定の呼出しを解決した本体を検査する検査器の組の版）。 -/
theorem Block.reflectTypedResolvedFor {K : ReflectChecker} (hK : K.SpecResolved) {S : List SortSlot}
    {B : ReflectBodyEnv} {Renv : ReflectEnv} (b : Block) : b.ReflectTypedFor K S B Renv :=
  Block.reflectTypedResolvedFor_of hK b

/-- 検査器の組 `K` の規則ごとの分解の事実の束から、解決してから検査する検査器の組 `K.resolved r` の束を得る。内部の述語の
二つの規則の分解の事実（`hpc`・`hpp`）は、解決の関数と `K` の内部の述語の規則から別に示す。 -/
theorem ReflectChecker.resolved_specResolved {K : ReflectChecker}
    {r : PrimName → List (Option String) → List Nat → Exprs → Expr} (hr : PredicateCalls.ResolverShape r)
    (hP : K.PartialCallSpec) (hX : K.CallExternalSpec) (hK : K.Spec)
    (hpc : (K.resolved r).PredicateCallSpec) (hpp : (K.resolved r).PredicateProjectSpec) :
    (K.resolved r).SpecResolved where
  core := ReflectChecker.resolved_coreSpec hK.core
  control := ReflectChecker.resolved_controlSpec hK.control
  block := ReflectChecker.resolved_blockSpec hK.block
  ops := ReflectChecker.resolved_opSpec hK.ops
  call :=
    { types_nil := ReflectChecker.resolved_typesNil hK.call.types_nil
      types_cons := ReflectChecker.resolved_typesCons hK.call.types_cons
      callDirect_inv := ReflectChecker.resolved_callDirect hr hP hK.call.callDirect_inv
      callValues_inv := ReflectChecker.resolved_callValues hr hP hK.call.callValues_inv
      callExternal := ReflectChecker.resolved_callExternal hr hP hX
      predicateCall_inv := hpc
      predicateProject_inv := hpp }
  leaf := ReflectChecker.resolved_leafSpec hK.leaf
  literal := ReflectChecker.resolved_literalSpec hK.literal
  short := ReflectChecker.resolved_shortSpec hK.short
  branch := ReflectChecker.resolved_branchSpec hK.branch
  pat := ReflectChecker.resolved_patSpec hK.pat
  arms := ReflectChecker.resolved_armsSpec hK.arms
  data := ReflectChecker.resolved_dataSpec hK.data
  pipe := ReflectChecker.resolved_pipeSpec hr hP hK.pipe

/-! ## 型付けの準備の解決の関数についての、内部の述語の二つの規則の欄 -/

section ResolvedPredicate

variable {r : PrimName → List (Option String) → List Nat → Exprs → Expr}

theorem PredicateCalls.resolveExprWith_primCall (r : PrimName → List (Option String) → List Nat → Exprs → Expr)
    (name : PrimName) (ts : List Ty) (effs : List Eff) (rs : List RangeIx) (labels : List (Option String))
    (positions : List Nat) (args : Exprs) :
    PredicateCalls.resolveExprWith r (.call (.primName name ts effs rs) labels positions args) =
      if ts = [] ∧ effs = [] ∧ rs = [] then r name labels positions (PredicateCalls.resolveExprsWith r args)
      else .call (.primName name ts effs rs) labels positions (PredicateCalls.resolveExprsWith r args) := by
  cases ts <;> cases effs <;> cases rs <;> first | rfl | simp [PredicateCalls.resolveExprWith]

theorem PredicateCalls.stripParens_valueOf (e : Expr) :
    (PredicateCalls.stripParens e).valueOf? = e.valueOf? := by
  cases e
  case paren x =>
    simp only [PredicateCalls.stripParens, Expr.valueOf?]
    exact PredicateCalls.stripParens_valueOf x
  all_goals rfl
termination_by structural e

theorem PredicateCalls.argValueOf_of_stripParens_literal {e : Expr} {l : Literal}
    (h : PredicateCalls.stripParens e = .literal l) : e.argValueOf?.isSome = true := by
  cases e
  case paren x =>
    simp only [PredicateCalls.stripParens] at h
    simp only [Expr.argValueOf?]
    exact PredicateCalls.argValueOf_of_stripParens_literal h
  case literal l' => simp [Expr.argValueOf?, Expr.valueOf?]
  all_goals simp [PredicateCalls.stripParens] at h
termination_by structural e

theorem PredicateCalls.resolve_stripParens (hr : PredicateCalls.ResolverShape r) (e : Expr) :
    PredicateCalls.stripParens (PredicateCalls.resolveExprWith r e) =
      PredicateCalls.resolveExprWith r (PredicateCalls.stripParens e) := by
  cases e
  case paren x =>
    simp only [PredicateCalls.resolveExprWith, PredicateCalls.stripParens]
    exact PredicateCalls.resolve_stripParens hr x
  case call f labels positions args =>
    have hs : PredicateCalls.stripParens (.call f labels positions args) = .call f labels positions args := rfl
    rw [hs]
    rcases PredicateCalls.resolveExprWith_call_cases hr f labels positions args with h | ⟨f', names, hs, ret, eff, h⟩ <;>
      rw [h] <;> rfl
  all_goals first | rfl | (rename_i msg; cases msg <;> rfl)
termination_by structural e

theorem PredicateCalls.resolveExprsWith_reflectList (r : PrimName → List (Option String) → List Nat → Exprs → Expr) :
    (es : Exprs) → (PredicateCalls.resolveExprsWith r es).reflectList = es.reflectList.map (PredicateCalls.resolveExprWith r)
  | .nil => rfl
  | .cons e rest => by
      simp only [PredicateCalls.resolveExprsWith, Exprs.reflectList, List.map_cons]
      rw [PredicateCalls.resolveExprsWith_reflectList r rest]

theorem PredicateCalls.expressions_eq_reflectList : (es : Exprs) → PredicateCalls.expressions es = es.reflectList
  | .nil => rfl
  | .cons e rest => by
      simp only [PredicateCalls.expressions, Exprs.reflectList]
      rw [PredicateCalls.expressions_eq_reflectList rest]

theorem Exprs.length_eq_reflectList : (es : Exprs) → es.length = es.reflectList.length
  | .nil => rfl
  | .cons e rest => by
      simp only [Exprs.length, Exprs.reflectList, List.length_cons]
      rw [Exprs.length_eq_reflectList rest]

/-- 型付けの準備の解決の関数が `String.charactersIn` の呼出しを穴を持つ呼出しに替えるとき: 位置の列は三つの仮引数の
並べ替えで、宣言の順に並べて括弧を外した引数の列は、対象と文字のリテラル二つである。結果の型は真偽値の篩で、穴は、
対象を値とする一つの穴か、対象を欄の経路の元にする二つの穴である。 -/
theorem PredicateProjectionCalls.resolveCall_charactersIn {rows : PredicateProjectionCalls.Rows} {p : Program}
    {labels : List (Option String)} {positions : List Nat} {args : Exprs} {f : Expr} {names : List String}
    {hs : HoleArgs} {ret : Ty} {eff : Eff}
    (h : PredicateProjectionCalls.resolveCall rows p "String.charactersIn" labels positions args =
      .partialCall f names hs ret eff) :
    ∃ lo hi target, positions.Perm (List.range 3) ∧ args.reflectList.length = 3 ∧
      (recordFields 3 positions args.reflectList .unit).map PredicateCalls.stripParens =
        [target, .literal (.character lo), .literal (.character hi)] ∧
      ret.reflectSlot = .fixed .boolean ∧
      (hs = .expr none 0 (PredicateCalls.stripParens target) .nil ∨
        ∃ root, hs = .expr none 0 root (.expr none 1 target .nil)) := by
  unfold PredicateProjectionCalls.resolveCall at h
  rw [show PredicateCalls.apiOfName "String.charactersIn" = some .characters from rfl] at h
  dsimp only at h
  split at h
  · rename_i hok
    obtain ⟨⟨_, _, _, hperm, _⟩, hargs⟩ := hok
    have hperm' : positions.Perm (List.range 3) := by simpa [PredicateResponse.API.inputs] using hperm
    have hlen : args.reflectList.length = 3 := by
      rw [← Exprs.length_eq_reflectList]; simpa [PredicateResponse.API.inputs] using hargs
    rw [PredicateCalls.expressions_eq_reflectList] at h
    split at h
    · cases h
    · rename_i entry target hid
      have hspec := PredicateCalls.identify_spec hid
      simp only [PredicateResponse.API.inputs, List.length_cons, List.length_nil] at hspec
      generalize hL : (recordFields 3 positions args.reflectList Expr.unit).map PredicateCalls.stripParens = L at hspec
      cases hspec with
      | characters lo hi target =>
        refine ⟨lo, hi, target, hperm', hlen, rfl, ?_⟩
        cases hres : PredicateProjectionCalls.resolve rows p (.characters lo hi) target with
        | some e' =>
          rw [hres] at h
          simp only [Option.orElse, Option.getD_some] at h
          obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := PredicateProjectionCalls.resolve_spec hres
          unfold PredicateProjectionCalls.encodedCall at h
          cases h
          exact ⟨rfl, .inr ⟨_, rfl⟩⟩
        | none =>
          rw [hres] at h
          simp only [Option.orElse] at h
          cases hk : PredicateProjectionCalls.scalarName rows (.characters lo hi) with
          | none => rw [hk] at h; cases h
          | some key =>
            rw [hk] at h
            simp only [Option.bind_some] at h
            cases hrc : PredicateCalls.resolvedCall key (.characters lo hi) target with
            | none => rw [hrc] at h; cases h
            | some e' =>
              rw [hrc] at h
              simp only [Option.getD_some] at h
              subst h
              unfold PredicateCalls.resolvedCall at hrc
              obtain ⟨v, _, hrc⟩ := Option.bind_eq_some_iff.mp hrc
              obtain ⟨t, _, hrc⟩ := Option.bind_eq_some_iff.mp hrc
              cases hrc
              exact ⟨rfl, .inl rfl⟩
  · cases h

/-- 解決した `String.charactersIn` の呼出しの、値でない引数は仮引数の位置 `0` にあり、解決して括弧を外すと対象である。 -/
theorem PredicateProjectionCalls.resolvedCharactersIn_args {rows : PredicateProjectionCalls.Rows} {p : Program}
    {labels : List (Option String)} {positions : List Nat} {args : Exprs} {f : Expr} {names : List String}
    {hs : HoleArgs} {ret : Ty} {eff : Eff}
    (h : PredicateProjectionCalls.resolveCall rows p "String.charactersIn" labels positions
      (PredicateCalls.resolveExprsWith (PredicateProjectionCalls.resolveCall rows p) args) =
      .partialCall f names hs ret eff) :
    ∃ target, ret.reflectSlot = .fixed .boolean ∧
      (hs = .expr none 0 (PredicateCalls.stripParens target) .nil ∨
        ∃ root, hs = .expr none 0 root (.expr none 1 target .nil)) ∧
      ∀ (i : Nat) (e : Expr), args.reflectList[i]? = some e → e.argValueOf?.isSome = false →
        positions[i]? = some 0 ∧
        PredicateCalls.stripParens (PredicateCalls.resolveExprWith (PredicateProjectionCalls.resolveCall rows p) e) =
          target := by
  have hr := PredicateProjectionCalls.resolveCall_shape rows p
  obtain ⟨lo, hi, target, hperm, hlen, hmap, hret, hhs⟩ := PredicateProjectionCalls.resolveCall_charactersIn h
  refine ⟨target, hret, hhs, ?_⟩
  intro i e he hv
  rw [PredicateCalls.resolveExprsWith_reflectList] at hlen hmap
  have hlen' : args.reflectList.length = 3 := by simpa using hlen
  have hplen : positions.length = 3 := by rw [hperm.length_eq, List.length_range]
  have hi : i < 3 := by
    have := (List.getElem?_eq_some_iff.mp he).1
    omega
  have hip : i < positions.length := by omega
  have hsel := recordFields_getElem (n := 3) (vs := args.reflectList.map (PredicateCalls.resolveExprWith
    (PredicateProjectionCalls.resolveCall rows p))) Expr.unit hperm (by simp [hlen', hplen]) hip
  have hei : (args.reflectList.map (PredicateCalls.resolveExprWith (PredicateProjectionCalls.resolveCall rows p)))[i]'
      (by simp; omega) = PredicateCalls.resolveExprWith (PredicateProjectionCalls.resolveCall rows p) e := by
    simp only [List.getElem_map]
    rw [(List.getElem?_eq_some_iff.mp he).2]
  rw [hei] at hsel
  have hsel2 := congrArg (Option.map PredicateCalls.stripParens) hsel
  rw [← List.getElem?_map, hmap] at hsel2
  simp only [Option.map_some] at hsel2
  have hk : positions[i] < 3 := List.mem_range.mp (hperm.mem_iff.mp (List.getElem_mem hip))
  have hpi : positions[i]? = some positions[i] := List.getElem?_eq_getElem hip
  have hval : (PredicateCalls.resolveExprWith (PredicateProjectionCalls.resolveCall rows p) e).argValueOf?.isSome =
      false := by rw [PredicateCalls.resolveExprWith_argValueOf hr]; exact hv
  rcases (by omega : positions[i] = 0 ∨ positions[i] = 1 ∨ positions[i] = 2) with h0 | h1 | h2
  · rw [h0] at hsel2
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hsel2
    exact ⟨by rw [hpi, h0], hsel2.symm⟩
  · rw [h1] at hsel2
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hsel2
    have := PredicateCalls.argValueOf_of_stripParens_literal hsel2.symm
    rw [hval] at this; cases this
  · rw [h2] at hsel2
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hsel2
    have := PredicateCalls.argValueOf_of_stripParens_literal hsel2.symm
    rw [hval] at this; cases this

/-- 内部の述語の二つの規則の分解の事実（検査器の組 `K` の側）: 穴を持つ呼出しを受けるときの穴の形、結果の型の位置、
欄の経路の子の検査と、呼出しの式を断ること。 -/
structure ReflectChecker.PredicateRuleSpec (K : ReflectChecker) : Prop where
  call_inv : ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred}
    {R : Option Ty} {p : Position} {path : List Nat} {f : Expr} {names : List String} {hs : HoleArgs} {ret : Ty}
    {eff : Eff} {a : Ty} {ε : Eff} {h : Hints} {gs : List Guide},
    K.checkExprAt q rows Δ C Γ Φ R p path (.partialCall f names hs ret eff) a ε (.node .E_PredicateCall h gs) = true →
    ∃ target, hs = .expr none 0 target .nil ∧ target.valueOf?.isSome = true ∧ a.reflectSlot = ret.reflectSlot
  project_inv : ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred}
    {R : Option Ty} {p : Position} {path : List Nat} {f : Expr} {names : List String} {hs : HoleArgs} {ret : Ty}
    {eff : Eff} {a : Ty} {ε : Eff} {h : Hints} {gt : Guide},
    K.checkExprAt q rows Δ C Γ Φ R p path (.partialCall f names hs ret eff) a ε
      (.node .E_PredicateProject h [gt]) = true →
    ∃ root source, hs = .expr none 0 root (.expr none 1 source .nil) ∧ a.reflectSlot = ret.reflectSlot ∧
      K.checkExprAt q rows Δ C Γ Φ R .other (child path 0) source (h.ty 1) Eff.empty gt = true
  call_other : ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred}
    {R : Option Ty} {p : Position} {path : List Nat} {f : Expr} {labels : List (Option String)} {positions : List Nat}
    {args : Exprs} {a : Ty} {ε : Eff} {r : Rule} {h : Hints} {gs : List Guide},
    (r = .E_PredicateCall ∨ r = .E_PredicateProject) →
    K.checkExprAt q rows Δ C Γ Φ R p path (.call f labels positions args) a ε (.node r h gs) = false

theorem ReflectChecker.resolved_predicateCall {K : ReflectChecker} (hK : K.PredicateRuleSpec)
    (rows : PredicateProjectionCalls.Rows) (prog : Program) :
    (K.resolved (PredicateProjectionCalls.resolveCall rows prog)).PredicateCallSpec := by
  intro q rws Δ C Γ Φ R pos path ts effs rs labels positions args a ε h gs _ _ hc
  have hr := PredicateProjectionCalls.resolveCall_shape rows prog
  change K.checkExprAt q rws Δ C Γ Φ R pos path (PredicateCalls.resolveExprWith
    (PredicateProjectionCalls.resolveCall rows prog) (.call (.primName "String.charactersIn" ts effs rs) labels positions
      args)) a ε (.node .E_PredicateCall h gs) = true at hc
  rw [PredicateCalls.resolveExprWith_primCall] at hc
  split at hc
  · rename_i hemp
    obtain ⟨rfl, rfl, rfl⟩ := hemp
    rcases hr "String.charactersIn" labels positions (PredicateCalls.resolveExprsWith
        (PredicateProjectionCalls.resolveCall rows prog) args) with he | ⟨f, names, hs, ret, eff, he⟩
    · rw [he, hK.call_other (.inl rfl)] at hc
      cases hc
    · rw [he] at hc
      obtain ⟨target', hhs, hval, hslot⟩ := hK.call_inv hc
      obtain ⟨target, hret, hhs2, hargs⟩ := PredicateProjectionCalls.resolvedCharactersIn_args he
      refine ⟨fun _ => by rw [hslot, hret], ?_⟩
      have ht : target' = PredicateCalls.stripParens target := by
        rcases hhs2 with h1 | ⟨root, h2⟩
        · rw [hhs] at h1; cases h1; rfl
        · rw [hhs] at h2; cases h2
      intro e hmem hv
      obtain ⟨i, he'⟩ := List.mem_iff_getElem?.mp hmem
      obtain ⟨_, hst⟩ := hargs i e he' hv
      rw [← (PredicateCalls.resolveExprWith_values hr e).1, ← PredicateCalls.stripParens_valueOf, hst,
        ← PredicateCalls.stripParens_valueOf, ← ht]
      exact hval
  · rw [hK.call_other (.inl rfl)] at hc
    cases hc

theorem ReflectChecker.resolved_predicateProject {K : ReflectChecker} (hK : K.PredicateRuleSpec)
    (rows : PredicateProjectionCalls.Rows) (prog : Program) :
    (K.resolved (PredicateProjectionCalls.resolveCall rows prog)).PredicateProjectSpec := by
  intro q rws Δ C Γ Φ R pos path ts effs rs labels positions args a ε h gt _ _ hc
  have hr := PredicateProjectionCalls.resolveCall_shape rows prog
  change K.checkExprAt q rws Δ C Γ Φ R pos path (PredicateCalls.resolveExprWith
    (PredicateProjectionCalls.resolveCall rows prog) (.call (.primName "String.charactersIn" ts effs rs) labels positions
      args)) a ε (.node .E_PredicateProject h [gt]) = true at hc
  rw [PredicateCalls.resolveExprWith_primCall] at hc
  split at hc
  · rename_i hemp
    obtain ⟨rfl, rfl, rfl⟩ := hemp
    rcases hr "String.charactersIn" labels positions (PredicateCalls.resolveExprsWith
        (PredicateProjectionCalls.resolveCall rows prog) args) with he | ⟨f, names, hs, ret, eff, he⟩
    · rw [he, hK.call_other (.inr rfl)] at hc
      cases hc
    · rw [he] at hc
      obtain ⟨root, source, hhs, hslot, hsrc⟩ := hK.project_inv hc
      obtain ⟨target, hret, hhs2, hargs⟩ := PredicateProjectionCalls.resolvedCharactersIn_args he
      refine ⟨fun _ => by rw [hslot, hret], ?_⟩
      have ht : source = target := by
        rcases hhs2 with h1 | ⟨root', h2⟩
        · rw [hhs] at h1; cases h1
        · rw [hhs] at h2; cases h2; rfl
      intro i e he' hv
      obtain ⟨hpos, hst⟩ := hargs i e he' hv
      refine ⟨hpos, ?_⟩
      show K.checkExprAt q rws Δ C Γ Φ R .other (child path 0)
        (PredicateCalls.resolveExprWith (PredicateProjectionCalls.resolveCall rows prog) (PredicateCalls.stripParens e))
        (h.ty 1) Eff.empty gt = true
      rw [← PredicateCalls.resolve_stripParens hr, hst, ← ht]
      exact hsrc
  · rw [hK.call_other (.inr rfl)] at hc
    cases hc

section RuleInv
variable {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred}
    {R : Option Ty} {p : Position} {path : List Nat} {f : Expr} {names : List String} {hs : HoleArgs} {ret : Ty}
    {eff : Eff} {a : Ty} {ε : Eff} {h : Hints}

theorem Check.checkExprAt_predicateCall_partial {gs : List Guide}
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.partialCall f names hs ret eff) a ε
      (.node .E_PredicateCall h gs) = true) :
    ∃ target, hs = .expr none 0 target .nil ∧ target.valueOf?.isSome = true ∧ a.reflectSlot = ret.reflectSlot := by
  rw [Check.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · rename_i _ _ b tys effs' ranges target ret' eff' heq
    simp only [Expr.partialCall.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := heq
    split at hc
    · rename_i v t hv _
      simp only [allChecks, resultEq, CheckCompare.rawTyEq, Bool.and_eq_true, and_true] at hc
      exact ⟨target, rfl, by simp [hv], tyEqWith_reflectSlot _ _ _ hc.1.1⟩
    · cases hc
  · cases hc

theorem Check.checkExprAt_predicateProject_partial {gt : Guide}
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.partialCall f names hs ret eff) a ε
      (.node .E_PredicateProject h [gt]) = true) :
    ∃ root source, hs = .expr none 0 root (.expr none 1 source .nil) ∧ a.reflectSlot = ret.reflectSlot ∧
      Check.checkExprAt q rows Δ C Γ Φ R .other (child path 0) source (h.ty 1) Eff.empty gt = true := by
  rw [Check.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · rename_i _ _ b tys effs' ranges root source ret' eff' gs heq hgs
    simp only [Expr.partialCall.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := heq
    simp only [List.cons.injEq, and_true] at hgs
    subst hgs
    split at hc
    · rename_i v t hv _
      simp only [allChecks, resultEq, CheckCompare.rawTyEq, Bool.and_eq_true, and_true] at hc
      exact ⟨root, source, rfl, tyEqWith_reflectSlot _ _ _ hc.1.1, hc.2.1⟩
    · cases hc
  · cases hc
theorem CheckOpen.checkExprAt_predicateCall_partial {gs : List Guide}
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.partialCall f names hs ret eff) a ε
      (.node .E_PredicateCall h gs) = true) :
    ∃ target, hs = .expr none 0 target .nil ∧ target.valueOf?.isSome = true ∧ a.reflectSlot = ret.reflectSlot := by
  rw [CheckOpen.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · rename_i _ _ b tys effs' ranges target ret' eff' heq
    simp only [Expr.partialCall.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := heq
    split at hc
    · rename_i v t hv _
      simp only [allChecks, resultEq, CheckCompare.rawTyEq, Bool.and_eq_true, and_true] at hc
      exact ⟨target, rfl, by simp [hv], tyEqWith_reflectSlot _ _ _ hc.1.1⟩
    · cases hc
  · cases hc

theorem CheckOpen.checkExprAt_predicateProject_partial {gt : Guide}
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.partialCall f names hs ret eff) a ε
      (.node .E_PredicateProject h [gt]) = true) :
    ∃ root source, hs = .expr none 0 root (.expr none 1 source .nil) ∧ a.reflectSlot = ret.reflectSlot ∧
      CheckOpen.checkExprAt q rows Δ C Γ Φ R .other (child path 0) source (h.ty 1) Eff.empty gt = true := by
  rw [CheckOpen.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · rename_i _ _ b tys effs' ranges root source ret' eff' gs heq hgs
    simp only [Expr.partialCall.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := heq
    simp only [List.cons.injEq, and_true] at hgs
    subst hgs
    split at hc
    · rename_i v t hv _
      simp only [allChecks, resultEq, CheckCompare.rawTyEq, Bool.and_eq_true, and_true] at hc
      exact ⟨root, source, rfl, tyEqWith_reflectSlot _ _ _ hc.1.1, hc.2.1⟩
    · cases hc
  · cases hc

theorem Check.reflectChecker_predicateRuleSpec : Check.reflectChecker.PredicateRuleSpec where
  call_inv := fun {q rows Δ C Γ Φ R p path f names hs ret eff a ε h gs} hc =>
    Check.checkExprAt_predicateCall_partial (q := q) (rows := rows) (Δ := Δ) (C := C) (Γ := Γ) (Φ := Φ) (R := R) (p := p)
      (path := path) (f := f) (names := names) (hs := hs) (ret := ret) (eff := eff) (a := a) (ε := ε) (h := h) (gs := gs) hc
  project_inv := fun {q rows Δ C Γ Φ R p path f names hs ret eff a ε h gt} hc =>
    Check.checkExprAt_predicateProject_partial (q := q) (rows := rows) (Δ := Δ) (C := C) (Γ := Γ) (Φ := Φ) (R := R) (p := p)
      (path := path) (f := f) (names := names) (hs := hs) (ret := ret) (eff := eff) (a := a) (ε := ε) (h := h) (gt := gt) hc
  call_other := fun hr => Check.reflectChecker_callOther.1 hr

theorem CheckOpen.reflectChecker_predicateRuleSpec : CheckOpen.reflectChecker.PredicateRuleSpec where
  call_inv := fun {q rows Δ C Γ Φ R p path f names hs ret eff a ε h gs} hc =>
    CheckOpen.checkExprAt_predicateCall_partial (q := q) (rows := rows) (Δ := Δ) (C := C) (Γ := Γ) (Φ := Φ) (R := R) (p := p)
      (path := path) (f := f) (names := names) (hs := hs) (ret := ret) (eff := eff) (a := a) (ε := ε) (h := h) (gs := gs) hc
  project_inv := fun {q rows Δ C Γ Φ R p path f names hs ret eff a ε h gt} hc =>
    CheckOpen.checkExprAt_predicateProject_partial (q := q) (rows := rows) (Δ := Δ) (C := C) (Γ := Γ) (Φ := Φ) (R := R) (p := p)
      (path := path) (f := f) (names := names) (hs := hs) (ret := ret) (eff := eff) (a := a) (ε := ε) (h := h) (gt := gt) hc
  call_other := fun hr => CheckOpen.reflectChecker_callOther.1 hr
end RuleInv

end ResolvedPredicate

/-- 閉じた経路の検査器の組を、型付けの準備の解決の関数で解決してから検査する組は、束 `SpecResolved` を満たす。 -/
theorem Check.reflectChecker_resolved_specResolved (rows : PredicateProjectionCalls.Rows) (prog : Program) :
    (Check.reflectChecker.resolved (PredicateProjectionCalls.resolveCall rows prog)).SpecResolved :=
  ReflectChecker.resolved_specResolved (PredicateProjectionCalls.resolveCall_shape rows prog)
    Check.reflectChecker_partialCallSpec Check.reflectChecker_callExternal Check.reflectChecker_spec
    (ReflectChecker.resolved_predicateCall Check.reflectChecker_predicateRuleSpec rows prog)
    (ReflectChecker.resolved_predicateProject Check.reflectChecker_predicateRuleSpec rows prog)

/-- 開いた経路の検査器の組を、型付けの準備の解決の関数で解決してから検査する組は、束 `SpecResolved` を満たす。 -/
theorem CheckOpen.reflectChecker_resolved_specResolved (rows : PredicateProjectionCalls.Rows) (prog : Program) :
    (CheckOpen.reflectChecker.resolved (PredicateProjectionCalls.resolveCall rows prog)).SpecResolved :=
  ReflectChecker.resolved_specResolved (PredicateProjectionCalls.resolveCall_shape rows prog)
    CheckOpen.reflectChecker_partialCallSpec CheckOpen.reflectChecker_callExternal CheckOpen.reflectChecker_spec
    (ReflectChecker.resolved_predicateCall CheckOpen.reflectChecker_predicateRuleSpec rows prog)
    (ReflectChecker.resolved_predicateProject CheckOpen.reflectChecker_predicateRuleSpec rows prog)

/-! ## 本体に判定の呼出しがある関数への統合の定理 -/

/-- 準備が判定の呼出しを解決するとき、元のプログラムの定義 `d` は、準備の後のプログラムで本体を解決した定義になる。 -/
theorem CheckPreparation.resolveProgram_defs {rows : PredicateProjectionCalls.Rows} {p : Program} {f : FunName}
    {d : Def} (hd : p.defs f = some d) :
    (CheckPreparation.resolveProgram rows p).defs f =
      some { d with body := PredicateProjectionCalls.resolveBlock rows p d.body } := by
  simp only [CheckPreparation.resolveProgram, hd, Option.map_some]

/-- プログラムの検査が成功すれば、元のプログラムの一覧にある定義の引数の名前と型の数は等しい（準備は恒等でなくてよい。
準備は定義の名前と引数を変えない）。 -/
theorem Program.def_names_length_of_original {q : Check.Input} {p : Program} {f : FunName} {i : Nat} {d : Def}
    (hc : CheckTables.checkProgram q p = .ok ()) (hi : q.defs.idxOf? f = some i) (hd : p.defs f = some d) :
    d.names.length = d.params.length := by
  have hi' : (CheckPreparation.prepare q p).input.defs.idxOf? f = some i := by
    rw [(CheckPreparation.prepare_input_parts q p).2.2]; exact hi
  rcases CheckPreparation.prepare_cases q p with he | ⟨rows, he⟩
  · exact Program.def_names_length_of_checkProgram hc hi' (by rw [he]; exact hd)
  · exact Program.def_names_length_of_checkProgram (d := { d with body := PredicateProjectionCalls.resolveBlock rows p d.body })
      hc hi' (by rw [he]; exact CheckPreparation.resolveProgram_defs hd)

/-- 一つの `@reflect` の関数の本体の写しの安全と結果の sort（閉じた経路と開いた経路の両方。準備は恒等でなくてよく、
準備で本体が変わってもよい）: プログラムの検査が通り、元のプログラムの `f` の定義が `d` で、その支持があり、`d`（辞書の
引数が無く、名前と引数の数が等しい）の本体が写しの断片にあり、関数 `f` の検査に使う入力（`Program.reflectFunInput`）での
本体の再検査の入力と写しの環境が対応すれば、`reflectGuideFor?` の案内で、元の本体の写しの場合は引数の表について安全で、
結果の型の位置にある。準備が判定の呼出しを解決したときは、案内は解決した本体の再検査の案内で、写しは元の本体を読む。
その対応は、解決してから検査する検査器の組の言明（`Block.reflectTypedResolvedFor`）で取る。解決は定義の署名を変えないので、
検査の支持は元の定義の支持から得る。 -/
theorem Program.reflectBodyOut?_typed_of_resolved_any {q : Check.Input} {p : Program} {f : FunName} {i : Nat}
    {d : Def} {formation : CheckFormation.Input} {U : ReflectUniverse} {Renv : ReflectEnv}
    (hc : CheckTables.checkProgram q p = .ok ())
    (hi : q.defs.idxOf? f = some i) (hd : p.defs f = some d)
    (hs : CheckDeclarations.DefSupport q d)
    (hq : q.formation.Sound q.D.core)
    (hdict : d.dictParams = []) (hlen : d.names.length = d.params.length)
    (hagree : ReflectInputsAgree (CheckDeclarations.definitionInput (p.reflectFunInput q f) d)
      (p.reflectBodyEnv formation U f) (p.reflectTermEnv d) Renv)
    (hok : d.body.reflectOk Renv true = true) :
    ∃ g, p.reflectGuideFor? q f = some g ∧ ∀ out, p.reflectBodyOut? formation U f d g = some out →
      ∃ o, d.body.reflectCases? (p.reflectBodyEnv formation U f) (p.reflectTermEnv d) [] g = some o ∧
        ReflectTypedResult (ReflectTermEnv.paramTable d.params) d.ret o ∧ o.observed? = some out := by
  rcases CheckPreparation.prepare_cases q p with he | ⟨rows, he⟩
  · have hd2 : (CheckPreparation.prepare q p).program.defs f = some d := by rw [he]; exact hd
    exact Program.reflectBodyOut?_typed_of_prepared_any hc hi hd2 hs hq hdict hlen hagree hok
  · have hd' : (CheckPreparation.prepare q p).program.defs f =
        some { d with body := PredicateProjectionCalls.resolveBlock rows p d.body } := by
      rw [he]; exact CheckPreparation.resolveProgram_defs hd
    obtain ⟨hf, hD, hdefs⟩ := CheckPreparation.prepare_input_parts q p
    have hi' : (CheckPreparation.prepare q p).input.defs.idxOf? f = some i := by rw [hdefs]; exact hi
    have hs0 := hs.prepare (p := p)
    have hq' : (CheckPreparation.prepare q p).input.formation.Sound (CheckPreparation.prepare q p).input.D.core := by
      rw [hf, hD]; exact hq
    have htel := Def.tel_of_noDicts hdict
    have hV : ReflectVisibleLocalsAgree (telBodyEnd [] [] d.toFunDecl.tel).1 (p.reflectTermEnv d).locals := by
      exact (ReflectLocalsAgree.params p d hdict hlen).visible
    have hret : (telBodyEnd [] [] d.toFunDecl.tel).2.2.1 = d.ret := by
      rw [htel]
      exact telBodyEnd_signatureTel_ret _ _ _ _ _ _
    by_cases hclosed : d.rangeParams = [] ∧
        RangeClauseSource.block (PredicateProjectionCalls.resolveBlock rows p d.body) = false
    · obtain ⟨g, hg, hr⟩ := Program.reflectGuideFor?_of_checkProgram hc hi' hd' hclosed.1 hclosed.2
      have hsup := CheckSupportForReflection.of_defSupport
        (q := CheckDeclarations.definitionInput (p.reflectFunInput q f) d) ⟨hs0.signature, CheckDeclarations.definitionInput_blockSupport.mpr hs0.body⟩ ⟨hq'.ctors, hq'.fields⟩
        (Program.reflectGuideFor?_support hg)
      refine ⟨g, hg, fun out hout => ?_⟩
      unfold Program.reflectBodyOut? at hout
      split at hout
      · cases hout
      · obtain ⟨o, ho, hobs⟩ := Option.bind_eq_some_iff.mp hout
        refine ⟨o, ho, ?_, hobs⟩
        have h1 := Block.reflectTypedResolvedFor (Check.reflectChecker_resolved_specResolved rows p) d.body
          _ _ _ _ _ _ _ _ _ _ _ _ _ _ o hagree hV
          (Program.reflectTermEnv_safe p d) (by simpa using hok) hsup (CheckDeclarations.definitionInput_blockSupport.mpr hs0.body) (fun x hx => by cases hx) hr ho
        rw [hret] at h1
        exact h1
    · obtain ⟨g, hg, hr⟩ := Program.reflectGuideFor?_of_checkProgram_open hc hi' hd' hclosed
      have hbody : Check.BlockSupport (CheckOpenDeclarations.definitionInput (p.reflectFunInput q f) d) d.body :=
        CheckOpenDeclarations.definitionInput_blockSupport.mpr hs0.body
      have hsup := CheckSupportForReflection.of_defSupport
        (q := CheckOpenDeclarations.definitionInput (p.reflectFunInput q f) d) ⟨hs0.signature, hbody⟩
        ⟨hq'.ctors, hq'.fields⟩ (Program.reflectGuideFor?_support hg)
      refine ⟨g, hg, fun out hout => ?_⟩
      unfold Program.reflectBodyOut? at hout
      split at hout
      · cases hout
      · obtain ⟨o, ho, hobs⟩ := Option.bind_eq_some_iff.mp hout
        refine ⟨o, ho, ?_, hobs⟩
        have h1 := Block.reflectTypedResolvedFor (CheckOpen.reflectChecker_resolved_specResolved rows p) d.body
          _ _ _ _ _ _ _ _ _ _ _ _ _ _ o (ReflectInputsAgree.definitionInput_open hagree) hV
          (Program.reflectTermEnv_safe p d) (by simpa using hok) hsup hbody
          (fun x hx => by cases hx) hr ho
        rw [hret] at h1
        exact h1

/-- 本体の写しの言明の、写しの結果の系（準備で本体が変わってもよい形、閉じた経路と開いた経路の両方）:
`Program.reflectBodyOut?_typed_of_resolved_any` の仮定の下で、本体の写しの結果は結果の型の位置について
`ReflectOut.SafeAt` を満たす。 -/
theorem Program.reflectBodyOut?_safe_of_resolved_any {q : Check.Input} {p : Program} {f : FunName} {i : Nat}
    {d : Def} {formation : CheckFormation.Input} {U : ReflectUniverse} {Renv : ReflectEnv}
    (hc : CheckTables.checkProgram q p = .ok ())
    (hi : q.defs.idxOf? f = some i) (hd : p.defs f = some d)
    (hs : CheckDeclarations.DefSupport q d)
    (hq : q.formation.Sound q.D.core)
    (hdict : d.dictParams = []) (hlen : d.names.length = d.params.length)
    (hagree : ReflectInputsAgree (CheckDeclarations.definitionInput (p.reflectFunInput q f) d)
      (p.reflectBodyEnv formation U f) (p.reflectTermEnv d) Renv)
    (hok : d.body.reflectOk Renv true = true) :
    ∃ g, p.reflectGuideFor? q f = some g ∧ ∀ out, p.reflectBodyOut? formation U f d g = some out →
      out.SafeAt (ReflectTermEnv.paramTable d.params) d.ret.reflectSlot := by
  obtain ⟨g, hg, h⟩ :=
    Program.reflectBodyOut?_typed_of_resolved_any hc hi hd hs hq hdict hlen hagree hok
  refine ⟨g, hg, fun out hout => ?_⟩
  obtain ⟨o, _, ht, hobs⟩ := h out hout
  have ha : d.ret.reflectSlot ≠ .unobserved := by
    intro hu
    unfold Program.reflectBodyOut? at hout
    simp [hu] at hout
  exact ht.observed_safeAt ha hobs

/-! ## 実入口の検査からの系 -/

/-- 本体の写しの言明の表層の入口の系（準備で本体が変わってもよい形）: プログラムの検査と `@reflect` の実入口の検査が
通り、`f` の元の定義 `d` の支持があり、`Program.reflectBodyOut?_typed_of_entry_prepared_any` の残りの前提を満たせば、
`reflectNames` の関数（閉じた経路と開いた経路の両方）の本体の写しの場合は、引数の表について安全で、結果の型の位置に
ある。準備の後も定義が同じことは求めない。本体の再検査の入力と写しの環境の対応は、関数 `f` の検査に使う入力についての
対応（`ReflectInputsAgree.of_program_reflectFunInput`）をそのまま使う。 -/
theorem Program.reflectBodyOut?_typed_of_entry_resolved_any {q : Check.Input} {p : Program} {f : FunName} {i : Nat}
    {d : Def} {U : ReflectUniverse}
    (hc : CheckTables.checkProgram q p = .ok ())
    (hi : q.defs.idxOf? f = some i) (hd : p.defs f = some d)
    (hs : CheckDeclarations.DefSupport q d) (hq : q.formation.Sound q.D.core)
    (hentry : p.reflectEntryOk q = true) (hf : f ∈ p.reflectNames)
    (hcomplete : CheckVariance.CtorsComplete q.D.core q.ctorNames) (hcons : q.D.cons = p.cons)
    (hlook : ∀ g x, p.lookupFun Def.toFunDecl (@accessorDecl) testerDecl g = some x → q.D.funs g = some x)
    (hwiden : ∀ g, g ∈ reflectWideningNames → p.reflectFunKind g = none →
      ∀ d' : FunDecl, q.D.funs g = some d' → d'.ret.reflectSlot = .fixed .integer)
    (hprim : ReflectPrimInputsAgree q) (hops : ReflectOpInputsAgree q) :
    ∃ g, p.reflectGuideFor? q f = some g ∧ ∀ out, p.reflectBodyOut? q.formation U f d g = some out →
      ∃ o, d.body.reflectCases? (p.reflectBodyEnv q.formation U f) (p.reflectTermEnv d) [] g = some o ∧
        ReflectTypedResult (ReflectTermEnv.paramTable d.params) d.ret o ∧ o.observed? = some out := by
  obtain ⟨_, hdict, hok⟩ := Program.reflectEntryOk_def_ok hentry hf hd
  exact Program.reflectBodyOut?_typed_of_resolved_any hc hi hd hs hq hdict
    (Program.def_names_length_of_original hc hi hd)
    (ReflectInputsAgree.of_program_reflectFunInput (U := U) hcons hlook hwiden hprim hops
      (Program.reflectKinds_of_checkProgram hc hcomplete hcons hentry)) hok

/-- 本体の写しの言明の、写しの結果の系（表層の入口、準備で本体が変わってもよい形、閉じた経路と開いた経路の両方）:
`Program.reflectBodyOut?_typed_of_entry_resolved_any` の仮定の下で、本体の写しの結果は結果の型の位置について
`ReflectOut.SafeAt` を満たす。 -/
theorem Program.reflectBodyOut?_safe_of_entry_resolved_any {q : Check.Input} {p : Program} {f : FunName} {i : Nat}
    {d : Def} {U : ReflectUniverse}
    (hc : CheckTables.checkProgram q p = .ok ())
    (hi : q.defs.idxOf? f = some i) (hd : p.defs f = some d)
    (hs : CheckDeclarations.DefSupport q d) (hq : q.formation.Sound q.D.core)
    (hentry : p.reflectEntryOk q = true) (hf : f ∈ p.reflectNames)
    (hcomplete : CheckVariance.CtorsComplete q.D.core q.ctorNames) (hcons : q.D.cons = p.cons)
    (hlook : ∀ g x, p.lookupFun Def.toFunDecl (@accessorDecl) testerDecl g = some x → q.D.funs g = some x)
    (hwiden : ∀ g, g ∈ reflectWideningNames → p.reflectFunKind g = none →
      ∀ d' : FunDecl, q.D.funs g = some d' → d'.ret.reflectSlot = .fixed .integer)
    (hprim : ReflectPrimInputsAgree q) (hops : ReflectOpInputsAgree q) :
    ∃ g, p.reflectGuideFor? q f = some g ∧ ∀ out, p.reflectBodyOut? q.formation U f d g = some out →
      out.SafeAt (ReflectTermEnv.paramTable d.params) d.ret.reflectSlot := by
  obtain ⟨_, hdict, hok⟩ := Program.reflectEntryOk_def_ok hentry hf hd
  exact Program.reflectBodyOut?_safe_of_resolved_any hc hi hd hs hq hdict
    (Program.def_names_length_of_original hc hi hd)
    (ReflectInputsAgree.of_program_reflectFunInput (U := U) hcons hlook hwiden hprim hops
      (Program.reflectKinds_of_checkProgram hc hcomplete hcons hentry)) hok

/-! ## 定義の表の行 -/

/-- 定義の表（`Program.reflectDefsWith`）の行は、`reflectNames` の関数の行（`Program.reflectDefRow?`）である。 -/
theorem Program.reflectDefsWith_mem {formation : CheckFormation.Input} {guideOf : FunName → Option Check.Guide}
    {p : Program} {U : ReflectUniverse} {R : ReflectEnv} {choice : FunName → Option DefaultMeasureChoice}
    {f : FunName} {r : LogicDef} (h : (f, r) ∈ p.reflectDefsWith formation guideOf U R choice) :
    f ∈ p.reflectNames ∧ p.reflectDefRow? formation guideOf U R choice f = some r := by
  unfold Program.reflectDefsWith at h
  obtain ⟨⟨f', row⟩, hmem, hrow⟩ := List.mem_filterMap.mp h
  obtain ⟨f0, hf, hpair⟩ := List.mem_map.mp hmem
  simp only [Prod.mk.injEq] at hpair
  obtain ⟨hx, hrowdef⟩ := hpair
  subst hx
  subst hrowdef
  cases hr : p.reflectDefRow? formation guideOf U R choice f0 with
  | none => rw [hr] at hrow; cases hrow
  | some r' =>
    rw [hr] at hrow
    simp only [Option.bind_some] at hrow
    split at hrow
    · simp only [Option.some.injEq, Prod.mk.injEq] at hrow
      obtain ⟨hx, hrr⟩ := hrow
      subst hx
      subst hrr
      exact ⟨hf, hr⟩
    · cases hrow

/-- 実入口の定義の表（`Program.reflectDefs`）の行の出所: 行の名前は `reflectNames` にあり、行はその関数の実入口の行である。 -/
theorem Program.reflectDefRow?_of_mem_reflectDefs {q : Check.Input} {p : Program} {f : FunName} {r : LogicDef}
    (h : (f, r) ∈ p.reflectDefs q) :
    f ∈ p.reflectNames ∧ p.reflectDefRow? q.formation (p.reflectGuideFor? q) (.ofInput q) (.ofProgramWithWidening p)
      q.reflectMeasures f = some r :=
  Program.reflectDefsWith_mem h

/-- 実入口の案内がある関数は、型付けの入力の定義の名前の列に位置を持つ。 -/
theorem Program.idxOf?_of_reflectGuideFor? {q : Check.Input} {p : Program} {f : FunName} {g : Check.Guide}
    (hg : p.reflectGuideFor? q f = some g) : ∃ i, q.defs.idxOf? f = some i := by
  unfold Program.reflectGuideFor? at hg
  cases hix : (CheckPreparation.prepare q p).input.defs.idxOf? f with
  | none => simp [hix] at hg
  | some i => exact ⟨i, by rw [← (CheckPreparation.prepare_input_parts q p).2.2]; exact hix⟩

/-- 定義の表の行の写しの結果（閉じた経路と開いた経路の両方。準備で本体が変わってもよい）: プログラムの検査と `@reflect` の
実入口の検査が通り、`reflectNames` の関数の定義の支持があり、`Program.reflectBodyOut?_safe_of_entry_resolved_any` の残りの
前提を満たせば、実入口の定義の表（`Program.reflectDefs`）の各行は、元のプログラムの定義 `d` の本体の写しの結果 `out` から
作られ（行の節は `out` の場合の guard と項、行の停止の義務は `out` の停止の義務の範囲を消したもの）、`out` は引数の表に
ついて安全で、結果の型の位置にある。 -/
theorem Program.reflectDefs_out_safe_of_entry {q : Check.Input} {p : Program}
    (hc : CheckTables.checkProgram q p = .ok ())
    (hs : ∀ f d, f ∈ p.reflectNames → p.defs f = some d → CheckDeclarations.DefSupport q d)
    (hq : q.formation.Sound q.D.core)
    (hentry : p.reflectEntryOk q = true)
    (hcomplete : CheckVariance.CtorsComplete q.D.core q.ctorNames) (hcons : q.D.cons = p.cons)
    (hlook : ∀ g x, p.lookupFun Def.toFunDecl (@accessorDecl) testerDecl g = some x → q.D.funs g = some x)
    (hwiden : ∀ g, g ∈ reflectWideningNames → p.reflectFunKind g = none →
      ∀ d' : FunDecl, q.D.funs g = some d' → d'.ret.reflectSlot = .fixed .integer)
    (hprim : ReflectPrimInputsAgree q) (hops : ReflectOpInputsAgree q) :
    ∀ f r, (f, r) ∈ p.reflectDefs q → ∃ (d : Def) (out : ReflectOut), p.defs f = some d ∧
      r.clauses = out.cases.map (fun (g, t, _) => ⟨g, t⟩) ∧
      r.obligations = out.obligations.map MetricObligation.eraseRanges ∧
      out.SafeAt (ReflectTermEnv.paramTable d.params) d.ret.reflectSlot := by
  intro f r hm
  obtain ⟨hf, hr⟩ := Program.reflectDefRow?_of_mem_reflectDefs hm
  unfold Program.reflectDefRow? at hr
  split at hr
  · cases hr
  · obtain ⟨d, hd, hr⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨sig, _, hr⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨m, _, hr⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨g, hg, hr⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨out, hout, hr⟩ := Option.map_eq_some_iff.mp hr
    obtain ⟨i, hi⟩ := Program.idxOf?_of_reflectGuideFor? hg
    obtain ⟨g', hg', hsafe⟩ := Program.reflectBodyOut?_safe_of_entry_resolved_any (U := .ofInput q) hc hi hd
      (hs _ _ hf hd) hq hentry hf hcomplete hcons hlook hwiden hprim hops
    rw [hg] at hg'
    cases hg'
    subst hr
    exact ⟨d, out, hd, rfl, rfl, hsafe out hout⟩

end Benitoite.Release.Refinement.Surface
