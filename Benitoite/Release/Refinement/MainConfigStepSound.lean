import Benitoite.Release.Refinement.MainStepSound

/-! # 資源表を含む構成の実行関数とその健全性

設計書 01-12「Properties to verify」の実行関数 `step` を、資源表を含む構成 `Config` の上に広げる。組込みの呼出しと
自動解放の枠では、現在の資源表を受け取る選択関数が、`ConfigStep` と同じ状態付きの応答表
`Builtins.StatefulResponses` の関係から応答を一つ選ぶ。それ以外の状態では、資源表を保ったまま従前の実行関数
`step` を一段進める。この場合の `step` は IO の応答と解放の結果を読む分岐を通らない（`configStep_ordinary`）。

型が付いた構成について、実行関数が返す遷移が `ConfigStep` の遷移であること（計算から関係への向き）を示す。
関係のすべての遷移を実行関数が返すこと（逆向き）は述べない。
-/
namespace Benitoite.Release.Refinement
noncomputable section

/-! ## 状態付きの選択関数と選択の条件 -/

/-- 状態付きの選択関数。どの関数も現在の資源表を受け取り、応答と終点の資源表を返す。 -/
structure StatefulOracle where
  /-- 明示 close と要求取得の応答。値または停止、観測する解放の失敗、終点の資源表の組を返す。 -/
  resource : PrimName → List Ty → List Eff → List RangeExpr → List Val → ResourceState →
    Outcome × Option ErrKind × ResourceState
  /-- 外部の IO の応答。応答、観測の対象、終点の資源表の組を返す。 -/
  io : PrimName → List Ty → List Eff → List Val → ResourceState →
    Outcome × List Scope.Domain.Target × ResourceState
  /-- 自動解放の応答と終点の資源表。 -/
  release : Val → ResourceState → ReleaseOutcome × ResourceState

/-- 構成の実行関数が選ぶ応答・新しい場所の条件。資源表を読む三つの応答は、`ConfigStep` が読む同じ応答表の関係に
同じ始点の表で応答があるとき、その一つを選ぶ。外部呼出しと新しい場所の条件は `StepSelection` と同じである。 -/
structure ConfigStepSelection (B : Builtins) (reply : Builtins.StatefulResponses) (oracle : StatefulOracle)
    (externalOracle : ExternalOracle) (fresh : Store → Nat) : Prop where
  resource : ∀ b ts es rs ws R out err R', reply.resourceResponse b ts es rs ws R out err R' →
    reply.resourceResponse b ts es rs ws R (oracle.resource b ts es rs ws R).1
      (oracle.resource b ts es rs ws R).2.1 (oracle.resource b ts es rs ws R).2.2
  io : ∀ b ts es ws R out obs R', reply.ioResponse b ts es ws R out obs R' →
    reply.ioResponse b ts es ws R (oracle.io b ts es ws R).1 (oracle.io b ts es ws R).2.1
      (oracle.io b ts es ws R).2.2
  release : ∀ v R out R', reply.releaseResponse v R out R' →
    reply.releaseResponse v R (oracle.release v R).1 (oracle.release v R).2
  external : ∀ f ts ws o obs, B.externalResponse f ts ws o obs →
    B.externalResponse f ts ws (externalOracle f ts ws).1 (externalOracle f ts ws).2
  fresh : ∀ μ : Store, (∃ n, ∀ l, n ≤ l → μ l = none) → μ (fresh μ) = none

/-! ## 構成の実行関数 -/

/-- 従前の実行関数に渡す IO の応答。構成の実行関数は組込みの呼出しを自分で扱うので、この値を読む分岐を通らない。 -/
def unreadOracle : Oracle := fun _ _ _ _ => (.err "unread", [])

/-- 従前の実行関数に渡す解放の結果。構成の実行関数は自動解放の枠を自分で扱うので、この値を読む分岐を通らない。 -/
def unreadRelease : Val → Option ErrKind := fun _ => none

/-- 状態の一段に、変わらない資源表を添える。 -/
def liftStep (R : ResourceState) : Option Event × State → Option Event × Config
  | (l, s') => (l, (s', R))

/-- 自動解放の応答から一段を作る。事象は解放を始めたときだけ出し、失敗があれば `err` の状態へ移る。 -/
def releaseConfig (v : Val) (choice : ReleaseOutcome × ResourceState) (ok : State) (err : ErrKind → State) :
    Option Event × Config :=
  let next : State := match choice.1 with
    | .released none | .alreadyClosed => ok
    | .released (some r) | .invalid r => err r
  (choice.1.event v, (next, choice.2))

/-- 組込みの適用の一段。純粋な組込みは δ、IO と終了は節か状態付きの IO の応答、明示 close と要求取得は
状態付きの資源の応答で進める。ストアと起点を扱う組込みは資源表を保つ。 -/
def configPrim (B : Builtins) (oracle : StatefulOracle) (fresh : Store → Nat) (q : Closure)
    (b : PrimName) (ts : List Ty) (es : List Eff) (ixs : List RangeIx) (ws : List Val)
    (k : Cont) (μ : Store) (R : ResourceState) : Option (Option Event × Config) :=
  match closedRanges ixs with
  | none => none
  | some rs =>
    match B.sig b with
    | none => none
    | some s =>
      match s.kind with
      | .pure =>
        match ResourceOperation.lookup b with
        | some _ => none
        | none =>
          match B.delta b (Ty.normTys ts) (es.map Eff.norm) rs ws with
          | some (.val v) => some (none, (.run (Closure.pure (.ret v)) k μ, R))
          | some (.err r) => some (none, (.error [r] k μ, R))
          | _ => none
      | .io | .exit =>
        match splitHandler (.prim b) k with
        | some (k1, hcap, h, k2) =>
          match findClause h (.prim b) with
          | some c =>
            let κ := fresh μ
            some (none, (.run (Closure.mk (hcap.extendMany (ws ++ [.loc κ])) (c.body.substTy ts []))
              (.drop κ :: k2) (μ.set κ (.cont (k1 ++ [.handleF hcap h]))), R))
          | none => none
        | none =>
          match s.kind, oracle.io b (Ty.normTys ts) (es.map Eff.norm) ws R with
          | .io, (.val v, obs, R') => some (some (.io b ws (.val v) obs), (.run (Closure.pure (.ret v)) k μ, R'))
          | _, (.err r, obs, R') => some (some (.io b ws (.err r) obs), (.error [r] k μ, R'))
          | .exit, (.exit n, obs, R') => some (some (.io b ws (.exit n) obs), (.exit n [] k μ, R'))
          | _, _ => none
      | .resourceClose =>
        match ResourceOperation.lookup b with
        | some (.call (.close kind)) =>
          match ws with
          | [arg] =>
            match oracle.resource b (Ty.normTys ts) (es.map Eff.norm) rs [arg] R with
            | (.val v, relErr, R') =>
              some ((ResourceFunction.close kind).event arg relErr, (.run (Closure.pure (.ret v)) k μ, R'))
            | (.err r, relErr, R') =>
              some ((ResourceFunction.close kind).event arg relErr, (.error [r] k μ, R'))
            | (.exit _, _, _) => none
          | _ => none
        | _ => none
      | .resourceRequest =>
        match ResourceOperation.lookup b with
        | some (.call .request) =>
          match oracle.resource b (Ty.normTys ts) (es.map Eff.norm) rs ws R with
          | (.val v, none, R') => some (none, (.run (Closure.pure (.ret v)) k μ, R'))
          | (.err r, none, R') => some (none, (.error [r] k μ, R'))
          | _ => none
        | _ => none
      | .pathBases =>
        if ts.isEmpty && es.isEmpty && rs.isEmpty && ws.isEmpty then
          some (none, (.run (.mk q.capture (.issuePathBases b)) k μ, R))
        else none
      | .refNew =>
        match ws with
        | [v] =>
          let l := fresh μ
          some (none, (.run (Closure.pure (.ret (.loc l))) k (μ.set l (.val v)), R))
        | _ => none
      | .refGet =>
        match ws with
        | [.loc l] =>
          match μ l with
          | some (.val v) => some (none, (.run (Closure.pure (.ret v)) k μ, R))
          | _ => none
        | _ => none
      | .refSet =>
        match ws with
        | [.loc l, v] => some (none, (.run (Closure.pure (.ret (.const .unit))) k (μ.set l (.val v)), R))
        | _ => none
      | .refUpdate =>
        match ws with
        | [.loc l, f] =>
          some (none, (.run (Closure.pure (.letIn (.app (.prim B.refGet ts [] []) [.loc l])
            (.letIn (.app (f.rename (· + 1)) [.var 0])
              (.app (.prim B.refSet ts [] []) [.loc l, .var 0])))) k μ, R))
        | _ => none
      | .force =>
        match ws with
        | [.loc l] =>
          match μ l with
          | some (.done v) => some (none, (.run (Closure.pure (.ret v)) k μ, R))
          | some (.thunk m) => some (none, (.run m (.update l :: k) μ, R))
          | _ => none
        | _ => none

/-- run の状態の一段。組込みの適用と、値か脱出を自動解放の枠へ返す場合を状態付きで扱う。 -/
def configRun (P : Program) (B : Builtins) (σ : PathEnv) (oracle : StatefulOracle)
    (externalOracle : ExternalOracle) (fresh : Store → Nat) (q : Closure) :
    Comp → Cont → Store → ResourceState → Option (Option Event × Config)
  | .app (.prim b ts es ixs) ws, k, μ, R => configPrim B oracle fresh q b ts es ixs ws k μ R
  | .ret w, .release v :: k, μ, R =>
    some (releaseConfig v (oracle.release v R) (.run (Closure.pure (.ret w)) k μ) (fun r => .error [r] k μ))
  | .escape w, .release v :: k, μ, R =>
    some (releaseConfig v (oracle.release v R) (.run (Closure.pure (.escape w)) k μ) (fun r => .error [r] k μ))
  | c, k, μ, R => (stepRun P B σ unreadOracle externalOracle unreadRelease fresh q c k μ).map (liftStep R)

/-- 構成の実行関数。σ は固定し、資源表を読む応答は `oracle` が選ぶ。 -/
def configStep (P : Program) (B : Builtins) (σ : PathEnv) (oracle : StatefulOracle)
    (externalOracle : ExternalOracle) (fresh : Store → Nat) : Config → Option (Option Event × Config)
  | (.run q k μ, R) => configRun P B σ oracle externalOracle fresh q q.view k μ R
  | (.error rs (.release v :: k) μ, R) =>
    some (releaseConfig v (oracle.release v R) (.error rs k μ) (fun r => .error (rs ++ [r]) k μ))
  | (.exit n rs (.release v :: k) μ, R) =>
    some (releaseConfig v (oracle.release v R) (.exit n rs k μ) (fun r => .exit n (rs ++ [r]) k μ))
  | (s, R) => (step P B σ unreadOracle externalOracle unreadRelease fresh s).map (liftStep R)

/-- 資源表によらない状態では、構成の実行関数は従前の実行関数の一段に資源表を添えたものであり、
従前の実行関数に渡す IO の応答と解放の結果のどちらも読まない。 -/
theorem configStep_ordinary {P B σ oracle externalOracle fresh s R}
    (h : s.ResourceIndependent) (o : Oracle) (r : Val → Option ErrKind) :
    configStep P B σ oracle externalOracle fresh (s, R) =
      (step P B σ o externalOracle r fresh s).map (liftStep R) := by
  cases s with
  | run q k μ =>
    simp only [State.ResourceIndependent] at h
    show configRun P B σ oracle externalOracle fresh q q.view k μ R =
      (stepRun P B σ o externalOracle r fresh q q.view k μ).map (liftStep R)
    generalize q.view = c at h ⊢
    cases c
    case app f ws =>
      cases f
      case prim => exact False.elim h
      case raise t e => rcases ws with _ | ⟨w, _ | ⟨w', ws⟩⟩ <;> rfl
      all_goals rfl
    case builderOp kind op ref args => cases ref <;> rfl
    case ret w =>
      cases k with
      | nil => rfl
      | cons fr k =>
        cases fr
        case release => exact False.elim h
        case guardF =>
          cases w
          all_goals try rfl
          rename_i c
          cases c
          all_goals try rfl
          rename_i bv
          cases bv <;> rfl
        all_goals rfl
    case escape w =>
      cases k with
      | nil => rfl
      | cons fr k =>
        cases fr
        case release => exact False.elim h
        all_goals rfl
    case ite v m n =>
      cases v
      all_goals try rfl
      rename_i c
      cases c
      all_goals try rfl
      rename_i bv
      cases bv <;> rfl
    case meth v m ss es ws ranges => cases v <;> rfl
    case resume w v => cases w <;> rfl
    all_goals rfl
  | matchRun v cap arms next k μ => rfl
  | error rs k μ =>
    cases k with
    | nil => rfl
    | cons fr k =>
      cases fr
      case release => exact False.elim h
      all_goals rfl
  | exit n rs k μ =>
    cases k with
    | nil => rfl
    | cons fr k =>
      cases fr
      case release => exact False.elim h
      all_goals rfl

/-! ## 計算から関係への向き -/

/-- 構成の選択の条件から、従前の実行関数の選択の条件を作る。IO と解放には従前の表から選ぶ関数を使う。
資源表によらない状態の一段は、これらを読まない（`configStep_ordinary`）。 -/
theorem ConfigStepSelection.legacy {B reply oracle externalOracle fresh}
    (h : ConfigStepSelection B reply oracle externalOracle fresh) :
    StepSelection B B.selectOracle externalOracle B.selectRelease fresh where
  io _ _ _ _ o obs hr := Builtins.selectOracle_response ⟨o, obs, hr⟩
  external := h.external
  release _ r hr := Builtins.selectRelease_response ⟨r, hr⟩
  fresh := h.fresh

/-- 組込みの適用で、構成の実行関数が返す遷移は構成の遷移である。 -/
private theorem ConfigTyE.prim_step_sound {P B σ Eb reply oracle externalOracle fresh q b ts es ixs ws k μ R l c'}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.StatefulCoreAssumptions P reply)
    (hsel : ConfigStepSelection B reply oracle externalOracle fresh)
    (h : ConfigTyE P B σ Eb (.run q k μ, R)) (hv : q.view = .app (.prim b ts es ixs) ws)
    (hstep : configPrim B oracle fresh q b ts es ixs ws k μ R = some (l, c')) :
    ConfigStep P B σ reply (.run q k μ, R) l c' := by
  have hstateRanges := h.1.rangesClosed
  obtain ⟨Ψ, Rt, a, b0, e, e1, hs, hq, _, _, _, hcl, _, _⟩ := h.1
  have hfresh : μ (fresh μ) = none := hsel.fresh μ hs.finite
  have contract := hB.statefulResponses
  cases hrs : closedRanges ixs with
  | none => simp [configPrim, hrs] at hstep
  | some rs =>
    obtain rfl := (closedRanges_eq_some ixs rs).mp hrs
    cases hsig : B.sig b with
    | none => simp [configPrim, hsig] at hstep
    | some sg =>
      obtain ⟨r, ef, hargs, _, _⟩ := hq.primitive_view_inputs (hranges := hstateRanges.1) hP hPB
        hB.toCoreAssumptions hs.wf hs.sorted hs.declared hcl hv hsig
      cases hkind : sg.kind with
      | pure =>
        simp only [configPrim, closedRanges_fixed, hsig, hkind] at hstep
        cases hl : ResourceOperation.lookup b with
        | some op => simp [hl] at hstep
        | none =>
          simp only [hl] at hstep
          cases hd : B.delta b (Ty.normTys ts) (es.map Eff.norm) rs ws with
          | none => simp [hd, -Ty.normTys_eq_map] at hstep
          | some o =>
            cases o with
            | val v =>
              simp only [hd, Option.some.injEq, Prod.mk.injEq] at hstep
              obtain ⟨rfl, rfl⟩ := hstep
              exact .E_Prim hv hsig hkind hl hd
            | err rr =>
              simp only [hd, Option.some.injEq, Prod.mk.injEq] at hstep
              obtain ⟨rfl, rfl⟩ := hstep
              exact .E_Err hv hsig hkind hl hd
            | exit n => simp [hd, -Ty.normTys_eq_map] at hstep
      | io | exit =>
        have ioKind : sg.kind = .io ∨ sg.kind = .exit := by simp [hkind]
        simp only [configPrim, closedRanges_fixed, hsig, hkind] at hstep
        cases hsp : splitHandler (.prim b) k with
        | some x =>
          obtain ⟨k1, hcap, cs, k2⟩ := x
          simp only [hsp] at hstep
          cases hc : findClause cs (.prim b) with
          | none => simp [hc] at hstep
          | some c =>
            simp only [hc, Option.some.injEq, Prod.mk.injEq] at hstep
            obtain ⟨rfl, rfl⟩ := hstep
            exact .E_OpPrim hv hsig ioKind (splitHandler_split hsp) hc hfresh
        | none =>
          have hno := splitHandler_noHandler hsp
          simp only [hsp] at hstep
          obtain ⟨out0, obs0, R0, hex⟩ := contract.io_exists Ψ b sg _ _ rs ws r ef R trivial hsig ioKind
            hargs h.2
          have hresp := hsel.io _ _ _ _ _ _ _ _ hex
          generalize oracle.io b (Ty.normTys ts) (es.map Eff.norm) ws R = choice at hresp hstep
          obtain ⟨out, obs, R'⟩ := choice
          cases out with
          -- io と exit の二つの区分で同じ証明を使う。区分と応答が合わない場合は実行関数が none を返すので、
          -- 仮定 `none = some _` の矛盾で閉じる。
          | val v =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hstep
            first
              | (simp at hstep; done)
              | (obtain ⟨rfl, rfl⟩ := hstep; exact .E_IO hv hsig hkind hno hresp)
          | err rr =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hstep
            obtain ⟨rfl, rfl⟩ := hstep
            exact .E_IOErr hv hsig ioKind hno hresp
          | exit n =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hstep
            first
              | (simp at hstep; done)
              | (obtain ⟨rfl, rfl⟩ := hstep; exact .E_Exit hv hsig hkind hno hresp)
      | resourceClose =>
        cases hl : ResourceOperation.lookup b with
        | none => simp [configPrim, hsig, hkind, hl] at hstep
        | some op =>
          cases op with
          | io op => simp [configPrim, hsig, hkind, hl] at hstep
          | call fn =>
            cases fn with
            | request => simp [configPrim, hsig, hkind, hl] at hstep
            | close kind =>
              rcases ws with _ | ⟨arg, _ | ⟨arg', ws⟩⟩
              · simp [configPrim, hsig, hkind, hl] at hstep
              · simp only [configPrim, closedRanges_fixed, hsig, hkind, hl] at hstep
                obtain ⟨out0, err0, R0, hex⟩ := contract.resource_exists Ψ b sg _ _ rs [arg] r ef R
                  (.close kind) trivial hsig hl hargs h.2
                have hresp := hsel.resource _ _ _ _ _ _ _ _ _ hex
                generalize oracle.resource b (Ty.normTys ts) (es.map Eff.norm) rs [arg] R = choice
                  at hresp hstep
                obtain ⟨out, relErr, R'⟩ := choice
                cases out with
                | val v =>
                  simp only [Option.some.injEq, Prod.mk.injEq] at hstep
                  obtain ⟨rfl, rfl⟩ := hstep
                  exact .E_ResourceClose hv hsig hkind hl hresp
                | err rr =>
                  simp only [Option.some.injEq, Prod.mk.injEq] at hstep
                  obtain ⟨rfl, rfl⟩ := hstep
                  exact .E_ResourceCloseErr hv hsig hkind hl hresp
                | exit n => simp at hstep
              · simp [configPrim, hsig, hkind, hl] at hstep
      | resourceRequest =>
        cases hl : ResourceOperation.lookup b with
        | none => simp [configPrim, hsig, hkind, hl] at hstep
        | some op =>
          cases op with
          | io op => simp [configPrim, hsig, hkind, hl] at hstep
          | call fn =>
            cases fn with
            | close kind => simp [configPrim, hsig, hkind, hl] at hstep
            | request =>
              simp only [configPrim, closedRanges_fixed, hsig, hkind, hl] at hstep
              obtain ⟨out0, err0, R0, hex⟩ := contract.resource_exists Ψ b sg _ _ rs ws r ef R
                .request trivial hsig hl hargs h.2
              have hresp := hsel.resource _ _ _ _ _ _ _ _ _ hex
              generalize oracle.resource b (Ty.normTys ts) (es.map Eff.norm) rs ws R = choice at hresp hstep
              obtain ⟨out, relErr, R'⟩ := choice
              obtain ⟨⟨fn, found, valid⟩, _⟩ := contract.resource_valid Ψ b sg _ _ rs ws r ef R out relErr R'
                trivial hsig hargs h.2 hresp
              rw [hl] at found
              have same := ResourceOperation.call.inj (Option.some.inj found)
              subst fn
              obtain ⟨rfl, rfl, _⟩ := valid.request_result
              cases out with
              | val v =>
                simp only [Option.some.injEq, Prod.mk.injEq] at hstep
                obtain ⟨rfl, rfl⟩ := hstep
                exact .E_ResourceRequest hv hsig hkind hl hresp
              | err rr =>
                simp only [Option.some.injEq, Prod.mk.injEq] at hstep
                obtain ⟨rfl, rfl⟩ := hstep
                exact .E_ResourceRequestErr hv hsig hkind hl hresp
              | exit n => simp at hstep
      | pathBases =>
        simp only [configPrim, closedRanges_fixed, hsig, hkind] at hstep
        split at hstep
        · rename_i hemp
          simp only [Bool.and_eq_true, List.isEmpty_iff] at hemp
          obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := hemp
          simp only [Option.some.injEq, Prod.mk.injEq] at hstep
          obtain ⟨rfl, rfl⟩ := hstep
          exact .E_InternalPrim hv hsig (by rw [hkind]; exact True.intro) (.E_PathBasesApply hv hsig hkind)
        · simp at hstep
      | refNew =>
        rcases ws with _ | ⟨w, _ | ⟨w', ws⟩⟩
        · simp [configPrim, hsig, hkind] at hstep
        · simp only [configPrim, closedRanges_fixed, hsig, hkind, Option.some.injEq, Prod.mk.injEq] at hstep
          obtain ⟨rfl, rfl⟩ := hstep
          exact .E_InternalPrim hv hsig (by rw [hkind]; exact True.intro) (.E_RefNew hv hsig hkind hfresh)
        · simp [configPrim, hsig, hkind] at hstep
      | refGet =>
        rcases ws with _ | ⟨w, _ | ⟨w', ws⟩⟩
        · simp [configPrim, hsig, hkind] at hstep
        · cases w
          all_goals try (simp [configPrim, hsig, hkind] at hstep; done)
          rename_i l0
          simp only [configPrim, closedRanges_fixed, hsig, hkind] at hstep
          cases hc : μ l0 with
          | none => simp [hc] at hstep
          | some cell =>
            cases cell with
            | val v =>
              simp only [hc, Option.some.injEq, Prod.mk.injEq] at hstep
              obtain ⟨rfl, rfl⟩ := hstep
              exact .E_InternalPrim hv hsig (by rw [hkind]; exact True.intro) (.E_RefGet hv hsig hkind hc)
            | _ => simp [hc] at hstep
        · simp [configPrim, hsig, hkind] at hstep
      | refSet =>
        rcases ws with _ | ⟨w, _ | ⟨v, _ | ⟨w', ws⟩⟩⟩
        · simp [configPrim, hsig, hkind] at hstep
        · simp [configPrim, hsig, hkind] at hstep
        · cases w
          all_goals try (simp [configPrim, hsig, hkind] at hstep; done)
          simp only [configPrim, closedRanges_fixed, hsig, hkind, Option.some.injEq, Prod.mk.injEq] at hstep
          obtain ⟨rfl, rfl⟩ := hstep
          exact .E_InternalPrim hv hsig (by rw [hkind]; exact True.intro) (.E_RefSet hv hsig hkind)
        · simp [configPrim, hsig, hkind] at hstep
      | refUpdate =>
        rcases ws with _ | ⟨w, _ | ⟨v, _ | ⟨w', ws⟩⟩⟩
        · simp [configPrim, hsig, hkind] at hstep
        · simp [configPrim, hsig, hkind] at hstep
        · cases w
          all_goals try (simp [configPrim, hsig, hkind] at hstep; done)
          simp only [configPrim, closedRanges_fixed, hsig, hkind, Option.some.injEq, Prod.mk.injEq] at hstep
          obtain ⟨rfl, rfl⟩ := hstep
          exact .E_InternalPrim hv hsig (by rw [hkind]; exact True.intro) (.E_RefUpdate hv hsig hkind)
        · simp [configPrim, hsig, hkind] at hstep
      | force =>
        rcases ws with _ | ⟨w, _ | ⟨w', ws⟩⟩
        · simp [configPrim, hsig, hkind] at hstep
        · cases w
          all_goals try (simp [configPrim, hsig, hkind] at hstep; done)
          rename_i l0
          simp only [configPrim, closedRanges_fixed, hsig, hkind] at hstep
          cases hc : μ l0 with
          | none => simp [hc] at hstep
          | some cell =>
            cases cell with
            | done v =>
              simp only [hc, Option.some.injEq, Prod.mk.injEq] at hstep
              obtain ⟨rfl, rfl⟩ := hstep
              exact .E_InternalPrim hv hsig (by rw [hkind]; exact True.intro) (.E_ForceDone hv hsig hkind hc)
            | thunk m =>
              simp only [hc, Option.some.injEq, Prod.mk.injEq] at hstep
              obtain ⟨rfl, rfl⟩ := hstep
              exact .E_InternalPrim hv hsig (by rw [hkind]; exact True.intro) (.E_Force hv hsig hkind hc)
            | _ => simp [hc] at hstep
        · simp [configPrim, hsig, hkind] at hstep

/-- 実行関数の健全性。型が付いた構成について、選択の条件を満たす構成の実行関数が返す遷移は、同じ応答表の
構成の遷移である。 -/
theorem ConfigTyE.step_sound {P B σ Eb reply oracle externalOracle fresh c l c'}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.StatefulCoreAssumptions P reply)
    (hsel : ConfigStepSelection B reply oracle externalOracle fresh)
    (h : ConfigTyE P B σ Eb c)
    (hstep : configStep P B σ oracle externalOracle fresh c = some (l, c')) :
    ConfigStep P B σ reply c l c' := by
  obtain ⟨s, R⟩ := c
  by_cases ind : s.ResourceIndependent
  · rw [configStep_ordinary ind B.selectOracle B.selectRelease] at hstep
    obtain ⟨⟨l0, s'⟩, hs, he⟩ := Option.map_eq_some_iff.mp hstep
    simp only [liftStep, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact .E_Ordinary ind (StateTyE.step_sound hP hPB hB.toCoreAssumptions hsel.legacy h.1 hs)
  · cases s with
    | run q k μ =>
      change configRun P B σ oracle externalOracle fresh q q.view k μ R = some (l, c') at hstep
      simp only [State.ResourceIndependent] at ind
      generalize hv : q.view = c at ind hstep
      cases c
      case app f ws =>
        cases f
        case prim b ts es ixs => exact ConfigTyE.prim_step_sound hP hPB hB hsel h hv hstep
        all_goals exact (ind trivial).elim
      case ret w =>
        cases k with
        | nil => exact (ind trivial).elim
        | cons fr k =>
          cases fr
          case release v =>
            obtain ⟨_, _, _, _, _, _, _, _, _, cont, _⟩ := h.1
            obtain ⟨out0, R0, hex⟩ := cont.stateful_release_response_exists hB h.2
            have hr := hsel.release v R out0 R0 hex
            change some (releaseConfig v (oracle.release v R) (.run (Closure.pure (.ret w)) k μ)
              (fun r => .error [r] k μ)) = some (l, c') at hstep
            generalize oracle.release v R = choice at hr hstep
            obtain ⟨out, R'⟩ := choice
            simp only [Option.some.injEq, releaseConfig, Prod.mk.injEq] at hstep
            obtain ⟨rfl, rfl⟩ := hstep
            cases out with
            | released err => cases err <;> exact .E_Release hv hr
            | alreadyClosed => exact .E_Release hv hr
            | invalid err => exact .E_Release hv hr
          all_goals exact (ind trivial).elim
      case escape w =>
        cases k with
        | nil => exact (ind trivial).elim
        | cons fr k =>
          cases fr
          case release v =>
            obtain ⟨_, _, _, _, _, _, _, _, _, cont, _⟩ := h.1
            obtain ⟨out0, R0, hex⟩ := cont.stateful_release_response_exists hB h.2
            have hr := hsel.release v R out0 R0 hex
            change some (releaseConfig v (oracle.release v R) (.run (Closure.pure (.escape w)) k μ)
              (fun r => .error [r] k μ)) = some (l, c') at hstep
            generalize oracle.release v R = choice at hr hstep
            obtain ⟨out, R'⟩ := choice
            simp only [Option.some.injEq, releaseConfig, Prod.mk.injEq] at hstep
            obtain ⟨rfl, rfl⟩ := hstep
            cases out with
            | released err => cases err <;> exact .E_EscRel hv hr
            | alreadyClosed => exact .E_EscRel hv hr
            | invalid err => exact .E_EscRel hv hr
          all_goals exact (ind trivial).elim
      all_goals exact (ind trivial).elim
    | matchRun v cap arms next k μ => exact (ind trivial).elim
    | error rs k μ =>
      cases k with
      | nil => exact (ind trivial).elim
      | cons fr k =>
        cases fr
        case release v =>
          obtain ⟨_, _, _, _, _, _, cont, _⟩ := h.1
          obtain ⟨out0, R0, hex⟩ := cont.stateful_release_response_exists hB h.2
          have hr := hsel.release v R out0 R0 hex
          change some (releaseConfig v (oracle.release v R) (.error rs k μ)
            (fun r => .error (rs ++ [r]) k μ)) = some (l, c') at hstep
          generalize oracle.release v R = choice at hr hstep
          obtain ⟨out, R'⟩ := choice
          simp only [Option.some.injEq, releaseConfig, Prod.mk.injEq] at hstep
          obtain ⟨rfl, rfl⟩ := hstep
          cases out with
          | released err => cases err <;> exact .E_ErrRel hr
          | alreadyClosed => exact .E_ErrRel hr
          | invalid err => exact .E_ErrRel hr
        all_goals exact (ind trivial).elim
    | exit n rs k μ =>
      cases k with
      | nil => exact (ind trivial).elim
      | cons fr k =>
        cases fr
        case release v =>
          obtain ⟨_, _, _, _, _, _, cont, _⟩ := h.1
          obtain ⟨out0, R0, hex⟩ := cont.stateful_release_response_exists hB h.2
          have hr := hsel.release v R out0 R0 hex
          change some (releaseConfig v (oracle.release v R) (.exit n rs k μ)
            (fun r => .exit n (rs ++ [r]) k μ)) = some (l, c') at hstep
          generalize oracle.release v R = choice at hr hstep
          obtain ⟨out, R'⟩ := choice
          simp only [Option.some.injEq, releaseConfig, Prod.mk.injEq] at hstep
          obtain ⟨rfl, rfl⟩ := hstep
          cases out with
          | released err => cases err <;> exact .E_ExitRel hr
          | alreadyClosed => exact .E_ExitRel hr
          | invalid err => exact .E_ExitRel hr
        all_goals exact (ind trivial).elim

/-- 構成の実行関数の健全性の言明。型が付いた構成について、選択の条件を満たす構成の実行関数が返す遷移は、
同じ応答表の構成の遷移である。 -/
def ConfigStepSoundStatement (P : Program) (B : Builtins) (σ : PathEnv) (reply : Builtins.StatefulResponses)
    (oracle : StatefulOracle) (externalOracle : ExternalOracle) (fresh : Store → Nat) : Prop :=
  P.WellFormed → P.WellTyped B → B.StatefulCoreAssumptions P reply →
    ConfigStepSelection B reply oracle externalOracle fresh →
    ∀ c l c', ConfigTy P B σ c → configStep P B σ oracle externalOracle fresh c = some (l, c') →
      ConfigStep P B σ reply c l c'

/-- 構成の型付けから末尾効果を固定した型付けを取り出し、`ConfigTyE.step_sound` を適用する。 -/
theorem config_step_sound (P : Program) (B : Builtins) (σ : PathEnv) (reply : Builtins.StatefulResponses)
    (oracle : StatefulOracle) (externalOracle : ExternalOracle) (fresh : Store → Nat) :
    ConfigStepSoundStatement P B σ reply oracle externalOracle fresh := by
  intro hP hPB hB hsel c l c' hc hstep
  obtain ⟨⟨_, Eb, _, typed⟩, wf⟩ := hc
  exact ConfigTyE.step_sound hP hPB hB hsel ⟨typed, wf⟩ hstep

/-! ## 応答表から選ぶ関数 -/

/-- 資源の応答があるときだけ、その一つを選ぶ。応答のない入力では任意の既定値を返す。 -/
def Builtins.StatefulResponses.selectResource (reply : Builtins.StatefulResponses) :
    PrimName → List Ty → List Eff → List RangeExpr → List Val → ResourceState →
      Outcome × Option ErrKind × ResourceState := by
  classical
  exact fun b ts es rs ws R =>
    if h : ∃ out err R', reply.resourceResponse b ts es rs ws R out err R' then
      ⟨Classical.choose h, Classical.choose (Classical.choose_spec h),
        Classical.choose (Classical.choose_spec (Classical.choose_spec h))⟩
    else ⟨.err "NoResponse", none, R⟩

/-- IO の応答があるときだけ、その一つを選ぶ。応答のない入力では任意の既定値を返す。 -/
def Builtins.StatefulResponses.selectIO (reply : Builtins.StatefulResponses) :
    PrimName → List Ty → List Eff → List Val → ResourceState →
      Outcome × List Scope.Domain.Target × ResourceState := by
  classical
  exact fun b ts es ws R =>
    if h : ∃ out obs R', reply.ioResponse b ts es ws R out obs R' then
      ⟨Classical.choose h, Classical.choose (Classical.choose_spec h),
        Classical.choose (Classical.choose_spec (Classical.choose_spec h))⟩
    else ⟨.err "NoResponse", [], R⟩

/-- 自動解放の応答があるときだけ、その一つを選ぶ。応答のない入力では任意の既定値を返す。 -/
def Builtins.StatefulResponses.selectReleaseOutcome (reply : Builtins.StatefulResponses) :
    Val → ResourceState → ReleaseOutcome × ResourceState := by
  classical
  exact fun v R =>
    if h : ∃ out R', reply.releaseResponse v R out R' then
      ⟨Classical.choose h, Classical.choose (Classical.choose_spec h)⟩
    else ⟨.alreadyClosed, R⟩

/-- 同じ応答表から選ぶ状態付きの選択関数。 -/
def Builtins.StatefulResponses.select (reply : Builtins.StatefulResponses) : StatefulOracle where
  resource := reply.selectResource
  io := reply.selectIO
  release := reply.selectReleaseOutcome

theorem Builtins.StatefulResponses.selectResource_response {reply : Builtins.StatefulResponses}
    {b ts es rs ws R} (h : ∃ out err R', reply.resourceResponse b ts es rs ws R out err R') :
    reply.resourceResponse b ts es rs ws R (reply.selectResource b ts es rs ws R).1
      (reply.selectResource b ts es rs ws R).2.1 (reply.selectResource b ts es rs ws R).2.2 := by
  simp only [Builtins.StatefulResponses.selectResource, dite_eq_left h]
  exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))

theorem Builtins.StatefulResponses.selectIO_response {reply : Builtins.StatefulResponses}
    {b ts es ws R} (h : ∃ out obs R', reply.ioResponse b ts es ws R out obs R') :
    reply.ioResponse b ts es ws R (reply.selectIO b ts es ws R).1
      (reply.selectIO b ts es ws R).2.1 (reply.selectIO b ts es ws R).2.2 := by
  simp only [Builtins.StatefulResponses.selectIO, dite_eq_left h]
  exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))

theorem Builtins.StatefulResponses.selectReleaseOutcome_response {reply : Builtins.StatefulResponses}
    {v R} (h : ∃ out R', reply.releaseResponse v R out R') :
    reply.releaseResponse v R (reply.selectReleaseOutcome v R).1 (reply.selectReleaseOutcome v R).2 := by
  simp only [Builtins.StatefulResponses.selectReleaseOutcome, dite_eq_left h]
  exact Classical.choose_spec (Classical.choose_spec h)

/-- 同じ応答表から選ぶ関数、外部の応答の選択、空の場所の選択は、構成の選択の条件を満たす。 -/
theorem Builtins.StatefulResponses.select_selection (B : Builtins) (reply : Builtins.StatefulResponses) :
    ConfigStepSelection B reply reply.select B.selectExternal Store.selectFresh where
  resource _ _ _ _ _ _ out err R' hr := Builtins.StatefulResponses.selectResource_response ⟨out, err, R', hr⟩
  io _ _ _ _ _ out obs R' hr := Builtins.StatefulResponses.selectIO_response ⟨out, obs, R', hr⟩
  release _ _ out R' hr := Builtins.StatefulResponses.selectReleaseOutcome_response ⟨out, R', hr⟩
  external := (Builtins.selected_stepSelection B).external
  fresh := (Builtins.selected_stepSelection B).fresh

/-- 同じ応答表から選ぶ構成の実行関数の健全性。 -/
theorem config_step_sound_selected (P : Program) (B : Builtins) (σ : PathEnv)
    (reply : Builtins.StatefulResponses) :
    ∀ c l c', P.WellFormed → P.WellTyped B → B.StatefulCoreAssumptions P reply → ConfigTy P B σ c →
      configStep P B σ reply.select B.selectExternal Store.selectFresh c = some (l, c') →
      ConfigStep P B σ reply c l c' :=
  fun c l c' hP hPB hB hc hstep =>
    config_step_sound P B σ reply reply.select B.selectExternal Store.selectFresh hP hPB hB
      (Builtins.StatefulResponses.select_selection B reply) c l c' hc hstep

/-! ## 状態付きの葉で選択が成功すること -/

/-- 型付きの構成の組込みの呼出しのうち、純粋・IO・終了・明示 close・要求取得の区分では、選択の条件を満たす
構成の実行関数が遷移を返し、その遷移は同じ応答表の構成の遷移である。IO と終了は、処理する節がない場合に限る。 -/
theorem ConfigTyE.selected_primitive_step {P B σ Eb reply oracle externalOracle fresh q b ts es rs ws k μ R sg}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.StatefulCoreAssumptions P reply)
    (hsel : ConfigStepSelection B reply oracle externalOracle fresh)
    (h : ConfigTyE P B σ Eb (.run q k μ, R))
    (hv : q.view = .app (.prim b ts es (List.map RangeIx.fixed rs)) ws) (hsig : B.sig b = some sg)
    (hk : sg.kind = .pure ∨ sg.kind = .io ∨ sg.kind = .exit ∨ sg.kind = .resourceClose ∨
      sg.kind = .resourceRequest)
    (hn : NoHandler k (.prim b)) :
    ∃ l c', configStep P B σ oracle externalOracle fresh (.run q k μ, R) = some (l, c') ∧
      ConfigStep P B σ reply (.run q k μ, R) l c' := by
  suffices hsome : ∃ l c', configStep P B σ oracle externalOracle fresh (.run q k μ, R) = some (l, c') by
    obtain ⟨l, c', e⟩ := hsome
    exact ⟨l, c', e, h.step_sound hP hPB hB hsel e⟩
  have hstateRanges := h.1.rangesClosed
  obtain ⟨Ψ, Rt, a, b0, e, e1, hs, hq, _, _, _, hcl, _, _⟩ := h.1
  obtain ⟨r, ef, hargs, _, _⟩ := hq.primitive_view_inputs (hranges := hstateRanges.1) hP hPB
    hB.toCoreAssumptions hs.wf hs.sorted hs.declared hcl hv hsig
  have contract := hB.statefulResponses
  have dispatch := hB.resource_kind b sg hsig
  show ∃ l c', configRun P B σ oracle externalOracle fresh q q.view k μ R = some (l, c')
  rw [hv]
  rcases hk with kind | kind | kind | kind | kind
  · have key : ResourceOperation.lookup b = none := by
      cases key : ResourceOperation.lookup b with
      | none => rfl
      | some op =>
        rw [key] at dispatch
        cases op with
        | call fn => cases fn <;> simp [ResourceFunction.kind, kind] at dispatch
        | io op => simp [kind] at dispatch
    obtain ⟨out, response, noExit, _⟩ := hB.delta_typed Ψ b sg _ _ rs ws r ef hsig kind hargs
    cases out with
    | val v =>
      refine ⟨none, (.run (Closure.pure (.ret v)) k μ, R), ?_⟩
      simp only [configRun, configPrim, closedRanges_fixed, hsig, kind, key, response]
    | err rr =>
      refine ⟨none, (.error [rr] k μ, R), ?_⟩
      simp only [configRun, configPrim, closedRanges_fixed, hsig, kind, key, response]
    | exit n => exact (noExit n rfl).elim
  · obtain ⟨out0, obs0, R0, hex⟩ := contract.io_exists Ψ b sg _ _ rs ws r ef R trivial hsig (.inl kind)
      hargs h.2
    have hresp := hsel.io _ _ _ _ _ _ _ _ hex
    generalize ho : oracle.io b (Ty.normTys ts) (es.map Eff.norm) ws R = choice at hresp
    obtain ⟨out, obs, R'⟩ := choice
    obtain ⟨classified, _⟩ := contract.io_valid Ψ b sg _ _ rs ws r ef R out obs R' trivial hsig hargs h.2 hresp
    cases out with
    | val v =>
      refine ⟨some (.io b ws (.val v) obs), (.run (Closure.pure (.ret v)) k μ, R'), ?_⟩
      simp only [configRun, configPrim, closedRanges_fixed, hsig, kind, hn.splitHandler_none, ho]
    | err rr =>
      refine ⟨some (.io b ws (.err rr) obs), (.error [rr] k μ, R'), ?_⟩
      simp only [configRun, configPrim, closedRanges_fixed, hsig, kind, hn.splitHandler_none, ho]
    | exit n =>
      rcases classified with ⟨_, noExit⟩ | ⟨exitKind, _⟩
      · exact (noExit n rfl).elim
      · rw [kind] at exitKind
        cases exitKind
  · obtain ⟨out0, obs0, R0, hex⟩ := contract.io_exists Ψ b sg _ _ rs ws r ef R trivial hsig (.inr kind)
      hargs h.2
    have hresp := hsel.io _ _ _ _ _ _ _ _ hex
    generalize ho : oracle.io b (Ty.normTys ts) (es.map Eff.norm) ws R = choice at hresp
    obtain ⟨out, obs, R'⟩ := choice
    obtain ⟨classified, _⟩ := contract.io_valid Ψ b sg _ _ rs ws r ef R out obs R' trivial hsig hargs h.2 hresp
    cases out with
    | val v =>
      rcases classified with ⟨ioKind, _⟩ | ⟨_, noValue⟩
      · rw [kind] at ioKind
        cases ioKind
      · exact (noValue v rfl).elim
    | err rr =>
      refine ⟨some (.io b ws (.err rr) obs), (.error [rr] k μ, R'), ?_⟩
      simp only [configRun, configPrim, closedRanges_fixed, hsig, kind, hn.splitHandler_none, ho]
    | exit n =>
      refine ⟨some (.io b ws (.exit n) obs), (.exit n [] k μ, R'), ?_⟩
      simp only [configRun, configPrim, closedRanges_fixed, hsig, kind, hn.splitHandler_none, ho]
  · have key : ∃ resource, ResourceOperation.lookup b = some (.call (.close resource)) := by
      cases key : ResourceOperation.lookup b with
      | none => rw [key] at dispatch; exact (dispatch.1 kind).elim
      | some op =>
        rw [key] at dispatch
        cases op with
        | io op => simp [kind] at dispatch
        | call fn =>
          cases fn with
          | close resource => exact ⟨resource, rfl⟩
          | request => simp [ResourceFunction.kind, kind] at dispatch
    obtain ⟨resource, key⟩ := key
    obtain ⟨out0, err0, R0, hex⟩ := contract.resource_exists Ψ b sg _ _ rs ws r ef R
      (.close resource) trivial hsig key hargs h.2
    have hresp := hsel.resource _ _ _ _ _ _ _ _ _ hex
    generalize ho : oracle.resource b (Ty.normTys ts) (es.map Eff.norm) rs ws R = choice at hresp
    obtain ⟨out, relErr, R'⟩ := choice
    obtain ⟨⟨fn, found, valid⟩, _⟩ := contract.resource_valid Ψ b sg _ _ rs ws r ef R out relErr R'
      trivial hsig hargs h.2 hresp
    rw [key] at found
    have same := ResourceOperation.call.inj (Option.some.inj found)
    subst fn
    obtain ⟨arg, rfl, noExit⟩ := valid.close_args
    cases out with
    | val v =>
      refine ⟨(ResourceFunction.close resource).event arg relErr, (.run (Closure.pure (.ret v)) k μ, R'), ?_⟩
      simp only [configRun, configPrim, closedRanges_fixed, hsig, kind, key, ho]
    | err rr =>
      refine ⟨(ResourceFunction.close resource).event arg relErr, (.error [rr] k μ, R'), ?_⟩
      simp only [configRun, configPrim, closedRanges_fixed, hsig, kind, key, ho]
    | exit n => exact (noExit n rfl).elim
  · have key : ResourceOperation.lookup b = some (.call .request) := by
      cases key : ResourceOperation.lookup b with
      | none => rw [key] at dispatch; exact (dispatch.2 kind).elim
      | some op =>
        rw [key] at dispatch
        cases op with
        | io op => simp [kind] at dispatch
        | call fn =>
          cases fn with
          | close resource => simp [ResourceFunction.kind, kind] at dispatch
          | request => rfl
    obtain ⟨out0, err0, R0, hex⟩ := contract.resource_exists Ψ b sg _ _ rs ws r ef R
      .request trivial hsig key hargs h.2
    have hresp := hsel.resource _ _ _ _ _ _ _ _ _ hex
    generalize ho : oracle.resource b (Ty.normTys ts) (es.map Eff.norm) rs ws R = choice at hresp
    obtain ⟨out, relErr, R'⟩ := choice
    obtain ⟨⟨fn, found, valid⟩, _⟩ := contract.resource_valid Ψ b sg _ _ rs ws r ef R out relErr R'
      trivial hsig hargs h.2 hresp
    rw [key] at found
    have same := ResourceOperation.call.inj (Option.some.inj found)
    subst fn
    obtain ⟨rfl, _, noExit⟩ := valid.request_result
    cases out with
    | val v =>
      refine ⟨none, (.run (Closure.pure (.ret v)) k μ, R'), ?_⟩
      simp only [configRun, configPrim, closedRanges_fixed, hsig, kind, key, ho]
    | err rr =>
      refine ⟨none, (.error [rr] k μ, R'), ?_⟩
      simp only [configRun, configPrim, closedRanges_fixed, hsig, kind, key, ho]
    | exit n => exact (noExit n rfl).elim

end
end Benitoite.Release.Refinement
