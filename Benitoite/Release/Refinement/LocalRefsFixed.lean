import Benitoite.Release.Refinement.LocalResolve
import Benitoite.Release.Refinement.RangeCode

/-! # 局所の解決で動かない参照の構文の述語

`Comp.resolveLocals ρ m = m` を、構文の述語 `Comp.RefsFixed ρ m`（各 `builderOp` の参照が、束縛の下で
持ち上げた `ρ` で動かない）で表す。範囲の写像は局所の参照を変えないので、述語は範囲の写像で保たれ、
写像から戻せる。範囲を束縛する節（`Clause.mk` の `nranges`）の本体は全ての具体化 `body.instR us` で
型付けられるので、具体化した本体の性質から元の本体の性質を得るのに使う。
-/
namespace Benitoite.Release.Refinement
noncomputable section

mutual
  def Val.RefsFixed (ρ : Nat → LocalRef) : Val → Prop
    | .lam _ params body => Comp.RefsFixed (upLocalSubst params.length ρ) body
    | .dependentLam t body => Comp.RefsFixed (upLocalSubst (telBinders t) ρ) body
    | .con _ _ args => Val.RefsFixedList ρ args
    | .list elems => Val.RefsFixedList ρ elems
    | .mapV ks vs => Val.RefsFixedList ρ ks ∧ Val.RefsFixedList ρ vs
    | .setV elems => Val.RefsFixedList ρ elems
    | .dict _ _ args _ => Val.RefsFixedList ρ args
    | .super v _ => Val.RefsFixed ρ v
    | .var _ | .const _ | .fnRef .. | .prim .. | .closure .. | .op .. | .raise .. | .loc _ | .bytesV _ |
      .externalRef .. | .externalHandle .. | .pathBases _ | .scopePattern _ | .checkedAt .. | .atError _ |
      .checked _ | .checkedRequest .. => True

  def Val.RefsFixedList (ρ : Nat → LocalRef) : List Val → Prop
    | [] => True
    | v :: vs => Val.RefsFixed ρ v ∧ Val.RefsFixedList ρ vs

  def Comp.RefsFixed (ρ : Nat → LocalRef) : Comp → Prop
    | .builderLet _ body => Comp.RefsFixed (upLocalSubst 1 ρ) body
    | .builderOp _ _ r args => r.subst ρ = r ∧ Val.RefsFixedList ρ args
    | .ret v => Val.RefsFixed ρ v
    | .letIn m n => Comp.RefsFixed ρ m ∧ Comp.RefsFixed (upLocalSubst 1 ρ) n
    | .app f args => Val.RefsFixed ρ f ∧ Val.RefsFixedList ρ args
    | .ite v m n => Val.RefsFixed ρ v ∧ Comp.RefsFixed ρ m ∧ Comp.RefsFixed ρ n
    | .match v arms => Val.RefsFixed ρ v ∧ Arm.RefsFixedList ρ arms
    | .lazyC m => Comp.RefsFixed ρ m
    | .escape v => Val.RefsFixed ρ v
    | .use v m => Val.RefsFixed ρ v ∧ Comp.RefsFixed ρ m
    | .handle m cs => Comp.RefsFixed ρ m ∧ Clause.RefsFixedList ρ cs
    | .resume k v => Val.RefsFixed ρ k ∧ Val.RefsFixed ρ v
    | .externalCall _ _ args => Val.RefsFixedList ρ args
    | .issuePathBases _ => True
    | .checkAt _ _ _ bs p v _ =>
        (match bs with | none => True | some b => Val.RefsFixed ρ b) ∧ Val.RefsFixed ρ p ∧ Val.RefsFixed ρ v
    | .meth d _ _ _ args _ => Val.RefsFixed ρ d ∧ Val.RefsFixedList ρ args

  def Arm.RefsFixedList (ρ : Nat → LocalRef) : List Arm → Prop
    | [] => True
    | .mk alts none m :: arms =>
        Comp.RefsFixed (upLocalSubst (Benitoite.Release.Arm.bindersOf alts) ρ) m ∧ Arm.RefsFixedList ρ arms
    | .mk alts (some g) m :: arms =>
        Comp.RefsFixed (upLocalSubst (Benitoite.Release.Arm.bindersOf alts) ρ) g ∧
        Comp.RefsFixed (upLocalSubst (Benitoite.Release.Arm.bindersOf alts) ρ) m ∧ Arm.RefsFixedList ρ arms

  def Clause.RefsFixedList (ρ : Nat → LocalRef) : List Clause → Prop
    | [] => True
    | .mk _ n _ m _ :: cs => Comp.RefsFixed (upLocalSubst (n + 1) ρ) m ∧ Clause.RefsFixedList ρ cs
    | .fail _ m :: cs => Comp.RefsFixed (upLocalSubst 2 ρ) m ∧ Clause.RefsFixedList ρ cs
end

/-! ## 述語から等式へ -/

mutual
  theorem Val.RefsFixed.resolve {ρ : Nat → LocalRef} : ∀ {v : Val}, v.RefsFixed ρ → v.resolveLocals ρ = v
    | .lam _ _ body, h => by simp only [Val.resolveLocals, Comp.RefsFixed.resolve (m := body) h]
    | .dependentLam _ body, h => by simp only [Val.resolveLocals, Comp.RefsFixed.resolve (m := body) h]
    | .con _ _ args, h => by simp only [Val.resolveLocals, Val.RefsFixedList.resolve (vs := args) h]
    | .list elems, h => by simp only [Val.resolveLocals, Val.RefsFixedList.resolve (vs := elems) h]
    | .mapV ks vs, h => by
      simp only [Val.resolveLocals, Val.RefsFixedList.resolve (vs := ks) h.1, Val.RefsFixedList.resolve (vs := vs) h.2]
    | .setV elems, h => by simp only [Val.resolveLocals, Val.RefsFixedList.resolve (vs := elems) h]
    | .dict _ _ args _, h => by simp only [Val.resolveLocals, Val.RefsFixedList.resolve (vs := args) h]
    | .super v _, h => by simp only [Val.resolveLocals, Val.RefsFixed.resolve (v := v) h]
    | .var _, _ | .const _, _ | .fnRef .., _ | .prim .., _ | .closure .., _ | .op .., _ | .raise .., _ |
      .loc _, _ | .bytesV _, _ | .externalRef .., _ | .externalHandle .., _ | .pathBases _, _ |
      .scopePattern _, _ | .checkedAt .., _ | .atError _, _ | .checked _, _ | .checkedRequest .., _ => by
      simp only [Val.resolveLocals]

  theorem Val.RefsFixedList.resolve {ρ : Nat → LocalRef} :
      ∀ {vs : List Val}, Val.RefsFixedList ρ vs → Val.resolveLocalsList ρ vs = vs
    | [], _ => rfl
    | v :: vs, h => by
      simp only [Val.resolveLocalsList, Val.RefsFixed.resolve (v := v) h.1, Val.RefsFixedList.resolve (vs := vs) h.2]

  theorem Comp.RefsFixed.resolve {ρ : Nat → LocalRef} : ∀ {m : Comp}, m.RefsFixed ρ → m.resolveLocals ρ = m
    | .builderLet _ body, h => by simp only [Comp.resolveLocals, Comp.RefsFixed.resolve (m := body) h]
    | .builderOp _ _ r args, h => by
      simp only [Comp.resolveLocals, h.1, Val.RefsFixedList.resolve (vs := args) h.2]
    | .ret v, h => by simp only [Comp.resolveLocals, Val.RefsFixed.resolve (v := v) h]
    | .letIn m n, h => by
      simp only [Comp.resolveLocals, Comp.RefsFixed.resolve (m := m) h.1, Comp.RefsFixed.resolve (m := n) h.2]
    | .app f args, h => by
      simp only [Comp.resolveLocals, Val.RefsFixed.resolve (v := f) h.1, Val.RefsFixedList.resolve (vs := args) h.2]
    | .ite v m n, h => by
      simp only [Comp.resolveLocals, Val.RefsFixed.resolve (v := v) h.1, Comp.RefsFixed.resolve (m := m) h.2.1,
        Comp.RefsFixed.resolve (m := n) h.2.2]
    | .match v arms, h => by
      simp only [Comp.resolveLocals, Val.RefsFixed.resolve (v := v) h.1, Arm.RefsFixedList.resolve (arms := arms) h.2]
    | .lazyC m, h => by simp only [Comp.resolveLocals, Comp.RefsFixed.resolve (m := m) h]
    | .escape v, h => by simp only [Comp.resolveLocals, Val.RefsFixed.resolve (v := v) h]
    | .use v m, h => by
      simp only [Comp.resolveLocals, Val.RefsFixed.resolve (v := v) h.1, Comp.RefsFixed.resolve (m := m) h.2]
    | .handle m cs, h => by
      simp only [Comp.resolveLocals, Comp.RefsFixed.resolve (m := m) h.1, Clause.RefsFixedList.resolve (cs := cs) h.2]
    | .resume k v, h => by
      simp only [Comp.resolveLocals, Val.RefsFixed.resolve (v := k) h.1, Val.RefsFixed.resolve (v := v) h.2]
    | .externalCall _ _ args, h => by simp only [Comp.resolveLocals, Val.RefsFixedList.resolve (vs := args) h]
    | .issuePathBases _, _ => by simp only [Comp.resolveLocals]
    | .checkAt _ _ _ none p v _, h => by
      simp only [Comp.resolveLocals, Val.RefsFixed.resolve (v := p) h.2.1, Val.RefsFixed.resolve (v := v) h.2.2]
    | .checkAt _ _ _ (some b) p v _, h => by
      simp only [Comp.resolveLocals, Val.RefsFixed.resolve (v := b) h.1, Val.RefsFixed.resolve (v := p) h.2.1,
        Val.RefsFixed.resolve (v := v) h.2.2]
    | .meth d _ _ _ args _, h => by
      simp only [Comp.resolveLocals, Val.RefsFixed.resolve (v := d) h.1, Val.RefsFixedList.resolve (vs := args) h.2]

  theorem Arm.RefsFixedList.resolve {ρ : Nat → LocalRef} :
      ∀ {arms : List Arm}, Arm.RefsFixedList ρ arms → Arm.resolveLocalsList ρ arms = arms
    | [], _ => rfl
    | .mk _ none m :: arms, h => by
      simp only [Arm.resolveLocalsList, Comp.RefsFixed.resolve (m := m) h.1, Arm.RefsFixedList.resolve (arms := arms) h.2]
    | .mk _ (some g) m :: arms, h => by
      simp only [Arm.resolveLocalsList, Comp.RefsFixed.resolve (m := g) h.1, Comp.RefsFixed.resolve (m := m) h.2.1,
        Arm.RefsFixedList.resolve (arms := arms) h.2.2]

  theorem Clause.RefsFixedList.resolve {ρ : Nat → LocalRef} :
      ∀ {cs : List Clause}, Clause.RefsFixedList ρ cs → Clause.resolveLocalsList ρ cs = cs
    | [], _ => rfl
    | .mk _ _ _ m _ :: cs, h => by
      simp only [Clause.resolveLocalsList, Comp.RefsFixed.resolve (m := m) h.1, Clause.RefsFixedList.resolve (cs := cs) h.2]
    | .fail _ m :: cs, h => by
      simp only [Clause.resolveLocalsList, Comp.RefsFixed.resolve (m := m) h.1, Clause.RefsFixedList.resolve (cs := cs) h.2]
end

/-! ## 等式から述語へ -/

mutual
  theorem Val.RefsFixed.of_resolve {ρ : Nat → LocalRef} : ∀ {v : Val}, v.resolveLocals ρ = v → v.RefsFixed ρ
    | .lam _ _ body, h => by
      simp only [Val.resolveLocals, Val.lam.injEq, true_and] at h
      exact Comp.RefsFixed.of_resolve (m := body) h
    | .dependentLam _ body, h => by
      simp only [Val.resolveLocals, Val.dependentLam.injEq, true_and] at h
      exact Comp.RefsFixed.of_resolve (m := body) h
    | .con _ _ args, h => by
      simp only [Val.resolveLocals, Val.con.injEq, true_and] at h
      exact Val.RefsFixedList.of_resolve (vs := args) h
    | .list elems, h => by
      simp only [Val.resolveLocals, Val.list.injEq] at h
      exact Val.RefsFixedList.of_resolve (vs := elems) h
    | .mapV ks vs, h => by
      simp only [Val.resolveLocals, Val.mapV.injEq] at h
      exact ⟨Val.RefsFixedList.of_resolve (vs := ks) h.1, Val.RefsFixedList.of_resolve (vs := vs) h.2⟩
    | .setV elems, h => by
      simp only [Val.resolveLocals, Val.setV.injEq] at h
      exact Val.RefsFixedList.of_resolve (vs := elems) h
    | .dict _ _ args _, h => by
      simp only [Val.resolveLocals, Val.dict.injEq, true_and, and_true] at h
      exact Val.RefsFixedList.of_resolve (vs := args) h
    | .super v _, h => by
      simp only [Val.resolveLocals, Val.super.injEq, and_true] at h
      exact Val.RefsFixed.of_resolve (v := v) h
    | .var _, _ | .const _, _ | .fnRef .., _ | .prim .., _ | .closure .., _ | .op .., _ | .raise .., _ |
      .loc _, _ | .bytesV _, _ | .externalRef .., _ | .externalHandle .., _ | .pathBases _, _ |
      .scopePattern _, _ | .checkedAt .., _ | .atError _, _ | .checked _, _ | .checkedRequest .., _ => trivial

  theorem Val.RefsFixedList.of_resolve {ρ : Nat → LocalRef} :
      ∀ {vs : List Val}, Val.resolveLocalsList ρ vs = vs → Val.RefsFixedList ρ vs
    | [], _ => trivial
    | v :: vs, h => by
      simp only [Val.resolveLocalsList, List.cons.injEq] at h
      exact ⟨Val.RefsFixed.of_resolve (v := v) h.1, Val.RefsFixedList.of_resolve (vs := vs) h.2⟩

  theorem Comp.RefsFixed.of_resolve {ρ : Nat → LocalRef} : ∀ {m : Comp}, m.resolveLocals ρ = m → m.RefsFixed ρ
    | .builderLet _ body, h => by
      simp only [Comp.resolveLocals, Comp.builderLet.injEq, true_and] at h
      exact Comp.RefsFixed.of_resolve (m := body) h
    | .builderOp _ _ r args, h => by
      simp only [Comp.resolveLocals, Comp.builderOp.injEq, true_and] at h
      exact ⟨h.1, Val.RefsFixedList.of_resolve (vs := args) h.2⟩
    | .ret v, h => by
      simp only [Comp.resolveLocals, Comp.ret.injEq] at h
      exact Val.RefsFixed.of_resolve (v := v) h
    | .letIn m n, h => by
      simp only [Comp.resolveLocals, Comp.letIn.injEq] at h
      exact ⟨Comp.RefsFixed.of_resolve (m := m) h.1, Comp.RefsFixed.of_resolve (m := n) h.2⟩
    | .app f args, h => by
      simp only [Comp.resolveLocals, Comp.app.injEq] at h
      exact ⟨Val.RefsFixed.of_resolve (v := f) h.1, Val.RefsFixedList.of_resolve (vs := args) h.2⟩
    | .ite v m n, h => by
      simp only [Comp.resolveLocals, Comp.ite.injEq] at h
      exact ⟨Val.RefsFixed.of_resolve (v := v) h.1, Comp.RefsFixed.of_resolve (m := m) h.2.1,
        Comp.RefsFixed.of_resolve (m := n) h.2.2⟩
    | .match v arms, h => by
      simp only [Comp.resolveLocals, Comp.match.injEq] at h
      exact ⟨Val.RefsFixed.of_resolve (v := v) h.1, Arm.RefsFixedList.of_resolve (arms := arms) h.2⟩
    | .lazyC m, h => by
      simp only [Comp.resolveLocals, Comp.lazyC.injEq] at h
      exact Comp.RefsFixed.of_resolve (m := m) h
    | .escape v, h => by
      simp only [Comp.resolveLocals, Comp.escape.injEq] at h
      exact Val.RefsFixed.of_resolve (v := v) h
    | .use v m, h => by
      simp only [Comp.resolveLocals, Comp.use.injEq] at h
      exact ⟨Val.RefsFixed.of_resolve (v := v) h.1, Comp.RefsFixed.of_resolve (m := m) h.2⟩
    | .handle m cs, h => by
      simp only [Comp.resolveLocals, Comp.handle.injEq] at h
      exact ⟨Comp.RefsFixed.of_resolve (m := m) h.1, Clause.RefsFixedList.of_resolve (cs := cs) h.2⟩
    | .resume k v, h => by
      simp only [Comp.resolveLocals, Comp.resume.injEq] at h
      exact ⟨Val.RefsFixed.of_resolve (v := k) h.1, Val.RefsFixed.of_resolve (v := v) h.2⟩
    | .externalCall _ _ args, h => by
      simp only [Comp.resolveLocals, Comp.externalCall.injEq, true_and] at h
      exact Val.RefsFixedList.of_resolve (vs := args) h
    | .issuePathBases _, _ => trivial
    | .checkAt _ _ _ none p v _, h => by
      simp only [Comp.resolveLocals, Comp.checkAt.injEq, true_and, and_true] at h
      exact ⟨trivial, Val.RefsFixed.of_resolve (v := p) h.1, Val.RefsFixed.of_resolve (v := v) h.2⟩
    | .checkAt _ _ _ (some b) p v _, h => by
      simp only [Comp.resolveLocals, Comp.checkAt.injEq, Option.some.injEq, true_and, and_true] at h
      exact ⟨Val.RefsFixed.of_resolve (v := b) h.1, Val.RefsFixed.of_resolve (v := p) h.2.1,
        Val.RefsFixed.of_resolve (v := v) h.2.2⟩
    | .meth d _ _ _ args _, h => by
      simp only [Comp.resolveLocals, Comp.meth.injEq, true_and, and_true] at h
      exact ⟨Val.RefsFixed.of_resolve (v := d) h.1, Val.RefsFixedList.of_resolve (vs := args) h.2⟩

  theorem Arm.RefsFixedList.of_resolve {ρ : Nat → LocalRef} :
      ∀ {arms : List Arm}, Arm.resolveLocalsList ρ arms = arms → Arm.RefsFixedList ρ arms
    | [], _ => trivial
    | .mk _ none m :: arms, h => by
      simp only [Arm.resolveLocalsList, List.cons.injEq, Arm.mk.injEq, true_and] at h
      exact ⟨Comp.RefsFixed.of_resolve (m := m) h.1, Arm.RefsFixedList.of_resolve (arms := arms) h.2⟩
    | .mk _ (some g) m :: arms, h => by
      simp only [Arm.resolveLocalsList, List.cons.injEq, Arm.mk.injEq, Option.some.injEq, true_and] at h
      exact ⟨Comp.RefsFixed.of_resolve (m := g) h.1.1, Comp.RefsFixed.of_resolve (m := m) h.1.2,
        Arm.RefsFixedList.of_resolve (arms := arms) h.2⟩

  theorem Clause.RefsFixedList.of_resolve {ρ : Nat → LocalRef} :
      ∀ {cs : List Clause}, Clause.resolveLocalsList ρ cs = cs → Clause.RefsFixedList ρ cs
    | [], _ => trivial
    | .mk _ _ _ m _ :: cs, h => by
      simp only [Clause.resolveLocalsList, List.cons.injEq, Clause.mk.injEq, true_and, and_true] at h
      exact ⟨Comp.RefsFixed.of_resolve (m := m) h.1, Clause.RefsFixedList.of_resolve (cs := cs) h.2⟩
    | .fail _ m :: cs, h => by
      simp only [Clause.resolveLocalsList, List.cons.injEq, Clause.fail.injEq, true_and] at h
      exact ⟨Comp.RefsFixed.of_resolve (m := m) h.1, Clause.RefsFixedList.of_resolve (cs := cs) h.2⟩
end

/-! ## 範囲の写像は述語を保ち、写像から戻せる -/

private theorem telBinders_mapRanges (t : Tel) (ρ : Nat → RangeIx) :
    telBinders (Tel.mapRanges ρ t) = telBinders t := by
  cases t with
  | done a e => rfl
  | param n a t =>
    simp only [Tel.mapRanges, Tel.rawMapRanges, Tel.norm, telBinders]
    exact congrArg (· + 1) (telBinders_mapRanges t ρ)

mutual
  theorem Val.refsFixed_mapRangesN {ρ : Nat → LocalRef} (ρr : Nat → RangeIx) :
      ∀ (v : Val), (v.mapRangesN ρr).RefsFixed ρ ↔ v.RefsFixed ρ
    | .lam _ ps body => by
      simp only [Val.mapRangesN, Val.RefsFixed, List.length_map]; exact Comp.refsFixed_mapRangesN ρr body
    | .dependentLam t body => by
      simp only [Val.mapRangesN, Val.RefsFixed, telBinders_mapRanges]; exact Comp.refsFixed_mapRangesN ρr body
    | .con _ _ args => by simp only [Val.mapRangesN, Val.RefsFixed]; exact Val.refsFixedList_mapRangesN ρr args
    | .list elems => by simp only [Val.mapRangesN, Val.RefsFixed]; exact Val.refsFixedList_mapRangesN ρr elems
    | .mapV ks vs => by
      simp only [Val.mapRangesN, Val.RefsFixed]
      exact and_congr (Val.refsFixedList_mapRangesN ρr ks) (Val.refsFixedList_mapRangesN ρr vs)
    | .setV elems => by simp only [Val.mapRangesN, Val.RefsFixed]; exact Val.refsFixedList_mapRangesN ρr elems
    | .dict _ _ args _ => by simp only [Val.mapRangesN, Val.RefsFixed]; exact Val.refsFixedList_mapRangesN ρr args
    | .super v _ => by simp only [Val.mapRangesN, Val.RefsFixed]; exact Val.refsFixed_mapRangesN ρr v
    | .var _ | .const _ | .fnRef .. | .prim .. | .closure .. | .op .. | .raise .. | .loc _ | .bytesV _ |
      .externalRef .. | .externalHandle .. | .pathBases _ | .scopePattern _ | .checkedAt .. | .atError _ |
      .checked _ | .checkedRequest .. => by simp only [Val.mapRangesN, Val.RefsFixed]

  theorem Val.refsFixedList_mapRangesN {ρ : Nat → LocalRef} (ρr : Nat → RangeIx) :
      ∀ (vs : List Val), Val.RefsFixedList ρ (Val.mapRangesListN ρr vs) ↔ Val.RefsFixedList ρ vs
    | [] => Iff.rfl
    | v :: vs => by
      simp only [Val.mapRangesListN, Val.RefsFixedList]
      exact and_congr (Val.refsFixed_mapRangesN ρr v) (Val.refsFixedList_mapRangesN ρr vs)

  theorem Comp.refsFixed_mapRangesN {ρ : Nat → LocalRef} (ρr : Nat → RangeIx) :
      ∀ (m : Comp), (m.mapRangesN ρr).RefsFixed ρ ↔ m.RefsFixed ρ
    | .builderLet _ body => by simp only [Comp.mapRangesN, Comp.RefsFixed]; exact Comp.refsFixed_mapRangesN ρr body
    | .builderOp _ _ _ args => by
      simp only [Comp.mapRangesN, Comp.RefsFixed]; exact and_congr Iff.rfl (Val.refsFixedList_mapRangesN ρr args)
    | .ret v => by simp only [Comp.mapRangesN, Comp.RefsFixed]; exact Val.refsFixed_mapRangesN ρr v
    | .letIn m n => by
      simp only [Comp.mapRangesN, Comp.RefsFixed]
      exact and_congr (Comp.refsFixed_mapRangesN ρr m) (Comp.refsFixed_mapRangesN ρr n)
    | .app f args => by
      simp only [Comp.mapRangesN, Comp.RefsFixed]
      exact and_congr (Val.refsFixed_mapRangesN ρr f) (Val.refsFixedList_mapRangesN ρr args)
    | .ite v m n => by
      simp only [Comp.mapRangesN, Comp.RefsFixed]
      exact and_congr (Val.refsFixed_mapRangesN ρr v)
        (and_congr (Comp.refsFixed_mapRangesN ρr m) (Comp.refsFixed_mapRangesN ρr n))
    | .match v arms => by
      simp only [Comp.mapRangesN, Comp.RefsFixed]
      exact and_congr (Val.refsFixed_mapRangesN ρr v) (Arm.refsFixedList_mapRangesN ρr arms)
    | .lazyC m => by simp only [Comp.mapRangesN, Comp.RefsFixed]; exact Comp.refsFixed_mapRangesN ρr m
    | .escape v => by simp only [Comp.mapRangesN, Comp.RefsFixed]; exact Val.refsFixed_mapRangesN ρr v
    | .use v m => by
      simp only [Comp.mapRangesN, Comp.RefsFixed]
      exact and_congr (Val.refsFixed_mapRangesN ρr v) (Comp.refsFixed_mapRangesN ρr m)
    | .handle m cs => by
      simp only [Comp.mapRangesN, Comp.RefsFixed]
      exact and_congr (Comp.refsFixed_mapRangesN ρr m) (Clause.refsFixedList_mapRangesN ρr cs)
    | .resume k v => by
      simp only [Comp.mapRangesN, Comp.RefsFixed]
      exact and_congr (Val.refsFixed_mapRangesN ρr k) (Val.refsFixed_mapRangesN ρr v)
    | .externalCall _ _ args => by
      simp only [Comp.mapRangesN, Comp.RefsFixed]; exact Val.refsFixedList_mapRangesN ρr args
    | .issuePathBases _ => by simp only [Comp.mapRangesN, Comp.RefsFixed]
    | .checkAt _ _ _ none p v _ => by
      simp only [Comp.mapRangesN, Comp.RefsFixed]
      exact and_congr Iff.rfl (and_congr (Val.refsFixed_mapRangesN ρr p) (Val.refsFixed_mapRangesN ρr v))
    | .checkAt _ _ _ (some b) p v _ => by
      simp only [Comp.mapRangesN, Comp.RefsFixed]
      exact and_congr (Val.refsFixed_mapRangesN ρr b)
        (and_congr (Val.refsFixed_mapRangesN ρr p) (Val.refsFixed_mapRangesN ρr v))
    | .meth d _ _ _ args _ => by
      simp only [Comp.mapRangesN, Comp.RefsFixed]
      exact and_congr (Val.refsFixed_mapRangesN ρr d) (Val.refsFixedList_mapRangesN ρr args)

  theorem Arm.refsFixedList_mapRangesN {ρ : Nat → LocalRef} (ρr : Nat → RangeIx) :
      ∀ (arms : List Arm), Arm.RefsFixedList ρ (Arm.mapRangesListN ρr arms) ↔ Arm.RefsFixedList ρ arms
    | [] => Iff.rfl
    | .mk _ none m :: arms => by
      simp only [Arm.mapRangesListN, Arm.RefsFixedList]
      exact and_congr (Comp.refsFixed_mapRangesN ρr m) (Arm.refsFixedList_mapRangesN ρr arms)
    | .mk _ (some g) m :: arms => by
      simp only [Arm.mapRangesListN, Arm.RefsFixedList]
      exact and_congr (Comp.refsFixed_mapRangesN ρr g)
        (and_congr (Comp.refsFixed_mapRangesN ρr m) (Arm.refsFixedList_mapRangesN ρr arms))

  theorem Clause.refsFixedList_mapRangesN {ρ : Nat → LocalRef} (ρr : Nat → RangeIx) :
      ∀ (cs : List Clause), Clause.RefsFixedList ρ (Clause.mapRangesListN ρr cs) ↔ Clause.RefsFixedList ρ cs
    | [] => Iff.rfl
    | .mk _ _ _ m _ :: cs => by
      simp only [Clause.mapRangesListN, Clause.RefsFixedList]
      exact and_congr (Comp.refsFixed_mapRangesN _ m) (Clause.refsFixedList_mapRangesN ρr cs)
    | .fail _ m :: cs => by
      simp only [Clause.mapRangesListN, Clause.RefsFixedList]
      exact and_congr (Comp.refsFixed_mapRangesN ρr m) (Clause.refsFixedList_mapRangesN ρr cs)
end

/-- 反映: 範囲で具体化した計算が局所の解決で動かなければ、元の計算も動かない。範囲を束縛する節の
本体は具体化した形でだけ型付くので、`HasTypeCQ.resolve_id` の結論を元の本体へ戻すのに使う。 -/
theorem Comp.resolveLocals_eq_of_instR {ρ : Nat → LocalRef} {m : Comp} (us : List RangeExpr)
    (h : (m.instR us).resolveLocals ρ = m.instR us) : m.resolveLocals ρ = m := by
  apply Comp.RefsFixed.resolve
  have hf := Comp.RefsFixed.of_resolve h
  cases us with
  | nil => simpa only [Comp.instR_nil] using hf
  | cons u us =>
    simp only [Comp.instR, Comp.substR] at hf
    exact (Comp.refsFixed_mapRangesN _ m).mp hf

end
end Benitoite.Release.Refinement
