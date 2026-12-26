import Benitoite.Release.Refinement.Surface.CheckInput
import Benitoite.Release.Refinement.Surface.CheckDiagnostics
import Benitoite.Release.Refinement.Surface.CheckPropositional
import Benitoite.Release.Refinement.Surface.CheckStructural
import Benitoite.Release.Refinement.Surface.CheckValueBinding
import Benitoite.Release.Refinement.Surface.CheckOpenRangeSupport

/-!
# ソースと署名からの検査用証明書の構成

型と値の構造から、部分型・辞書・実引数の有限な候補を作る。
候補には型付けや含意の証明を格納せず、検査の成功は独立の再検査で判定する
（設計書 01-12「Surface checking and acceptance with refinements」）。
-/
namespace Benitoite.Release.Refinement.Surface.CheckInfer
open CheckSubtyping CheckArguments CheckCompare

/-- 交換の証明書だけを読む。規則の木や中間の型・効果の表は持たない。 -/
structure Certificates where
  logic : List Nat → Nat → Option ExchangeCertificate := fun _ _ => none
  /-- 内部の候補の選択。交換の入力の欄ではなく、検査を省く意味も持たない。 -/
  bindingMode : CheckValueBinding.BindingMode := .related
  /-- 結果の値の置換だけを外したA2Lの候補を再生する内部の選択。 -/
  closeValues : Bool := true
  /-- 演算子だけを旧計算へ戻す内部の候補。交換の欄・信頼条件ではない。 -/
  operatorRelations : Bool := true
  formation : Option (CheckFormation.Input × Refinement.Program) := none
  /-- 自動探索の上限。実入口では現在の宣言を検査する入力から設定する。 -/
  searchLimit : Nat := 4096
  /-- 定数の初期値を検査しているときだけ、宣言元で選んだ製品の上限を保持する。 -/
  constantProductionLimit : Option Nat := none

def Certificates.forInput (certs : Certificates) (q : Check.Input) : Certificates :=
  { certs with formation := some (q.formation, q.D.core), searchLimit := q.proofSteps }

/-- 明示された証明書を優先し、省略時は現在の上限で自動探索する。 -/
def logicProof (certs : Certificates) (Φ : List Pred) (path : List Nat) (index : Nat)
    (goal : Pred) : LogicCertificate :=
  let raw : LogicCertificate := match certs.logic path index with
    | some proof => {certificate := proof.certificate, actions := proof.actions}
    | none => CheckPropositional.automatic certs.searchLimit Φ goal
  { raw with
    query := some ⟨path, Φ, goal⟩
    formation := certs.formation
    constantLimits := certs.constantProductionLimit.map (·, certs.searchLimit) }

/-- 診断も、証明書の発生箇所の値の文脈と宣言を使う。 -/
def logicProofAt (certs : Certificates) (Γ : Ctx) (Φ : List Pred) (path : List Nat) (index : Nat)
    (goal : Pred) : LogicCertificate :=
  (logicProof certs Φ path index goal).inContext Γ Φ goal

mutual
  private def tyNodes : Ty → Nat
    | .data _ ts | .tapp _ ts | .external _ ts => 1 + typesNodes ts
    | .list a | .reference a | .lazy a | .set a | .dict _ a | .refined a _ => 1 + tyNodes a
    | .fn _ ps a e => 1 + typesNodes ps + tyNodes a + effNodes e
    | .cont a b e => 1 + tyNodes a + tyNodes b + effNodes e
    | .map a b => 1 + tyNodes a + tyNodes b
    | .dependentFn t => 1 + telNodes t
    | _ => 1
  private def typesNodes : List Ty → Nat
    | [] => 1
    | a :: as => 1 + tyNodes a + typesNodes as
  private def telNodes : Tel → Nat
    | .done a e => 1 + tyNodes a + effNodes e
    | .param _ a t => 1 + tyNodes a + telNodes t
  private def effNodes : Eff → Nat
    | .mk _ fs => 1 + typesNodes fs
end

mutual
  private theorem tyNodes_shiftV (a : Ty) (k c : Nat) : tyNodes (a.shiftV k c) = tyNodes a := by
    cases a <;> simp only [Ty.shiftV, tyNodes]
    all_goals first | rfl | skip
    case data | tapp | external => rw [typesNodes_shiftV]
    case list | reference | lazy | set | dict | refined => rw [tyNodes_shiftV]
    case fn => rw [typesNodes_shiftV, tyNodes_shiftV, effNodes_shiftV]
    case cont => rw [tyNodes_shiftV, tyNodes_shiftV, effNodes_shiftV]
    case map => rw [tyNodes_shiftV, tyNodes_shiftV]
    case dependentFn => rw [telNodes_shiftV]
  private theorem typesNodes_shiftV (as : List Ty) (k c : Nat) :
      typesNodes (shiftVTys k c as) = typesNodes as := by
    cases as with
    | nil => rfl
    | cons a as => simp only [shiftVTys, typesNodes, tyNodes_shiftV, typesNodes_shiftV]
  private theorem telNodes_shiftV (t : Tel) (k c : Nat) : telNodes (t.shiftV k c) = telNodes t := by
    cases t with
    | done a e => simp only [Tel.shiftV, telNodes, tyNodes_shiftV, effNodes_shiftV]
    | param n a t => simp only [Tel.shiftV, telNodes, tyNodes_shiftV, telNodes_shiftV]
  private theorem effNodes_shiftV (e : Eff) (k c : Nat) : effNodes (e.shiftV k c) = effNodes e := by
    cases e with
    | mk atoms fs => simp only [Eff.shiftV, effNodes, typesNodes_shiftV]
end

private theorem typesNodes_pos (as : List Ty) : 1 ≤ typesNodes as := by
  cases as <;> simp only [typesNodes] <;> omega

private theorem toTel_nodes (names : List String) (ps : List Ty) (r : Ty) (e : Eff) :
    telNodes (Ty.toTel names ps r e) ≤ typesNodes ps + tyNodes r + effNodes e := by
  induction names generalizing ps r e with
  | nil =>
      simp only [Ty.toTel, telNodes]
      have hp := typesNodes_pos ps
      omega
  | cons name names ih =>
      cases ps with
      | nil => simp only [Ty.toTel, telNodes, typesNodes]; omega
      | cons a ps =>
          simp only [Ty.toTel, telNodes, typesNodes]
          have hh := ih (shiftVTys 1 0 ps) (r.shiftV 1 0) (e.shiftV 1 0)
          simp only [typesNodes_shiftV, tyNodes_shiftV, effNodes_shiftV] at hh
          omega

private def leWeight (a b : Ty) : Nat := 3 * (tyNodes a + tyNodes b) + 2
private def functionWeight (t u : Tel) : Nat := 3 * (telNodes t + telNodes u) + 1
private def telescopeWeight (t u : Tel) : Nat := 3 * (telNodes t + telNodes u)
private def argumentsWeight (as bs : List Ty) : Nat := 3 * (typesNodes as + typesNodes bs)

mutual
  private def leFuel (q : Check.Input) (certs : Certificates) (Γ : Ctx) (Φ : List Pred)
      (path : List Nat) (index : Nat) :
      (fuel : Nat) → (a b : Ty) → leWeight a b < fuel → LeCertificate
    | 0, _, _, h => False.elim (Nat.not_lt_zero _ h)
    | n+1, a, b, h =>
      if rawTyEq q.formation.atoms a b then .refl a else
      if normTyEq q.formation.atoms a b then .convert a b else
      match ha : a, hb : b with
      | .refined x p, .refined y r =>
          .refine (leFuel q certs Γ Φ (path ++ [0]) 0 n x y (by
            simp_all only [leWeight, tyNodes] <;> omega)) p r
            (logicProofAt certs (Γ.extend x) (p :: assumptionsWith q.reading Γ Φ x) path index r)
      | .refined x p, b =>
          .trans (.forget x p) (leFuel q certs Γ Φ (path ++ [0]) 0 n x b (by
            simp_all only [leWeight, tyNodes] <;> omega))
      | a, .refined y r =>
          .trans (leFuel q certs Γ Φ (path ++ [0]) 0 n a y (by
            simp_all only [leWeight, tyNodes] <;> omega))
            (.introduce y r (logicProofAt certs (Γ.extend y) (assumptionsWith q.reading Γ Φ y) path index r))
      | .list x, .list y => .list (leFuel q certs Γ Φ path index n x y (by
          simp_all only [leWeight, tyNodes] <;> omega))
      | .lazy x, .lazy y => .lazy (leFuel q certs Γ Φ path index n x y (by
          simp_all only [leWeight, tyNodes] <;> omega))
      | .map k x, .map l y =>
          if normTyEq q.formation.atoms k l then
            .trans (.mapValue k (leFuel q certs Γ Φ path index n x y (by
              simp_all only [leWeight, tyNodes] <;> omega)))
              (.convert (.map k y) (.map l y))
          else .convert a b
      | .scoped o k x, .scoped p l y =>
          if decide (o = p ∧ k = l) then .scoped o k x y else .convert a b
      | .scoped o k x, .opaque p y =>
          if decide (o = p) then .trans (.scopedForget o k x) (.convert (.opaque o x) (.opaque p y))
          else .convert a b
      | .data d xs, .data e ys =>
          if decide (d = e) then
            .data d (argumentsFuel q certs Γ Φ path index n (q.D.core.varianceFor d xs.length) xs ys (by
              simp_all only [leWeight, argumentsWeight, tyNodes] <;> omega))
          else .convert a b
      | .fn ns ps r e, .fn ms qs t f =>
          if decide (ns = ms) && tysEq q.formation.atoms ps qs && rawTyEq q.formation.atoms r t then
            .trans (.fnEffect ns ps r e f) (.convert (.fn ns ps r f) b)
          else functionFuel q certs Γ Φ path index n a b (Ty.toTel ns ps r e) (Ty.toTel ms qs t f) (by
            have hl := toTel_nodes ns ps r e
            have hr := toTel_nodes ms qs t f
            simp_all only [leWeight, functionWeight, tyNodes] <;> omega)
      | .dependentFn t, .dependentFn u => functionFuel q certs Γ Φ path index n a b t u (by
          simp_all only [leWeight, functionWeight, tyNodes] <;> omega)
      | .fn ns ps r e, .dependentFn t => functionFuel q certs Γ Φ path index n a b (Ty.toTel ns ps r e) t (by
          have hl := toTel_nodes ns ps r e
          simp_all only [leWeight, functionWeight, tyNodes] <;> omega)
      | .dependentFn t, .fn ns ps r e => functionFuel q certs Γ Φ path index n a b t (Ty.toTel ns ps r e) (by
          have hr := toTel_nodes ns ps r e
          simp_all only [leWeight, functionWeight, tyNodes] <;> omega)
      | _, _ => .convert a b
  termination_by structural fuel _ _ _ => fuel

  private def functionFuel (q : Check.Input) (certs : Certificates) (Γ : Ctx) (Φ : List Pred)
      (path : List Nat) (index : Nat) :
      (fuel : Nat) → Ty → Ty → (t u : Tel) → functionWeight t u < fuel → LeCertificate
    | 0, _, _, _, _, h => False.elim (Nat.not_lt_zero _ h)
    | n+1, a, b, t, u, h =>
      match telescopeFuel q certs Γ Φ path index n t u (by
        simp_all only [functionWeight, telescopeWeight] <;> omega) with
      | none => .convert a b
      | some c => .trans (.convert a (.dependentFn t))
          (.trans (.dependentFn (.tail (.refl t) c)) (.convert (.dependentFn u) b))
  termination_by structural fuel _ _ _ _ _ => fuel

  private def telescopeFuel (q : Check.Input) (certs : Certificates) (Γ : Ctx) (Φ : List Pred)
      (path : List Nat) (index : Nat) :
      (fuel : Nat) → (t u : Tel) → telescopeWeight t u < fuel → Option TelCertificate
    | 0, _, _, h => False.elim (Nat.not_lt_zero _ h)
    | n+1, .done a e, .done b f, h => some (.done (leFuel q certs Γ Φ path index n a b (by
        simp_all only [leWeight, telescopeWeight, telNodes] <;> omega)) e f)
    | n+1, .param name a rest, .param other b tail, h =>
        if name = other then do
          let cs ← telescopeFuel q certs (Γ.extend b) (Φ.map Pred.lift) (path ++ [1]) 0 n rest tail (by
            simp_all only [telescopeWeight, telNodes] <;> omega)
          pure (.param name (leFuel q certs Γ Φ (path ++ [0]) index n b a (by
            simp_all only [leWeight, telescopeWeight, telNodes] <;> omega)) cs)
        else none
    | _+1, _, _, _ => none
  termination_by structural fuel _ _ _ => fuel

  private def argumentsFuel (q : Check.Input) (certs : Certificates) (Γ : Ctx) (Φ : List Pred)
      (path : List Nat) (index : Nat) :
      (fuel : Nat) → List Variance → (as bs : List Ty) → argumentsWeight as bs < fuel → TypeArgsCertificate
    | 0, _, _, _, h => False.elim (Nat.not_lt_zero _ h)
    | _+1, [], [], [], _ => .nil
    | n+1, .covariant :: ks, a :: as, b :: bs, h =>
        .covariant (leFuel q certs Γ Φ (path ++ [0]) index n a b (by
          simp_all only [leWeight, argumentsWeight, typesNodes] <;> omega))
          (argumentsFuel q certs Γ Φ (path ++ [1]) 0 n ks as bs (by
            simp_all only [argumentsWeight, typesNodes] <;> omega))
    | n+1, .contravariant :: ks, a :: as, b :: bs, h =>
        .contravariant (leFuel q certs Γ Φ (path ++ [0]) index n b a (by
          simp_all only [leWeight, argumentsWeight, typesNodes] <;> omega))
          (argumentsFuel q certs Γ Φ (path ++ [1]) 0 n ks as bs (by
            simp_all only [argumentsWeight, typesNodes] <;> omega))
    | n+1, .invariant :: ks, a :: as, b :: bs, h =>
        .invariant a b (argumentsFuel q certs Γ Φ (path ++ [1]) 0 n ks as bs (by
          simp_all only [argumentsWeight, typesNodes] <;> omega))
    | _+1, _, _, _, _ => .nil
  termination_by structural fuel _ _ _ _ => fuel
end

/-- 型の有限な構造から部分型の候補を作り、含意の位置で交換の証明書を読む。
型の節数から十分な再帰の深さを導き、各再帰でその十分性を保つ。打切りによる拒否は生じない。 -/
def inferLe (q : Check.Input) (certs : Certificates) (Γ : Ctx) (Φ : List Pred)
    (path : List Nat) (index : Nat) (source target : Ty) : LeCertificate :=
  leFuel q certs Γ Φ path index (4 * (tyNodes source + tyNodes target + 1)) source target (by
    simp only [leWeight]
    omega)

private def BinaryQueries (root : List Nat) (cs : List LogicCertificate) : Prop :=
  ∀ c ∈ cs, ∃ tail, (∀ i ∈ tail, i = 0 ∨ i = 1) ∧
    c.query.map (·.path) = some (root ++ tail)

private theorem binaryQueries_nil (path : List Nat) : BinaryQueries path [] := by
  simp [BinaryQueries]

private theorem binaryQueries_append (path : List Nat) (cs ds : List LogicCertificate) :
    BinaryQueries path (cs ++ ds) ↔ BinaryQueries path cs ∧ BinaryQueries path ds := by
  simp only [BinaryQueries, List.mem_append]
  constructor
  · intro h
    exact ⟨fun c hc => h c (.inl hc), fun c hc => h c (.inr hc)⟩
  · rintro ⟨hc, hd⟩ c (h | h)
    · exact hc c h
    · exact hd c h

private theorem binaryQueries_cons {root : List Nat} {c : LogicCertificate}
    {cs : List LogicCertificate} (hc : BinaryQueries root [c]) (hs : BinaryQueries root cs) :
    BinaryQueries root (c :: cs) :=
  (binaryQueries_append root [c] cs).2 ⟨hc, hs⟩

private theorem binaryQueries_child {path : List Nat} {cs : List LogicCertificate} {i : Nat}
    (hi : i = 0 ∨ i = 1) (h : BinaryQueries (path ++ [i]) cs) : BinaryQueries path cs := by
  intro c hc
  obtain ⟨tail, ht, hq⟩ := h c hc
  refine ⟨i :: tail, ?_, by simpa only [List.append_assoc, List.singleton_append] using hq⟩
  simp only [List.mem_cons]
  rintro j (rfl | hj)
  · exact hi
  · exact ht j hj

private theorem binaryQueries_proof (certs : Certificates) (Γ : Ctx) (Φ : List Pred) (root : List Nat)
    (index : Nat) (goal : Pred) : BinaryQueries root [logicProofAt certs Γ Φ root index goal] := by
  intro c hc
  simp only [List.mem_singleton] at hc
  subst c
  exact ⟨[], by simp, by simp [logicProofAt, LogicCertificate.inContext, logicProof]⟩

open CheckDiagnostics in
private theorem fuel_binary_queries (q : Check.Input) (certs : Certificates) (fuel : Nat) :
    (∀ Γ Φ p j a b h, BinaryQueries p (leQueries (leFuel q certs Γ Φ p j fuel a b h))) ∧
    (∀ Γ Φ p j a b t u h, BinaryQueries p
      (leQueries (functionFuel q certs Γ Φ p j fuel a b t u h))) ∧
    (∀ Γ Φ p j t u h c, telescopeFuel q certs Γ Φ p j fuel t u h = some c →
      BinaryQueries p (telQueries c)) ∧
    (∀ Γ Φ p j ks as bs h, BinaryQueries p
      (typeArgumentsQueries (argumentsFuel q certs Γ Φ p j fuel ks as bs h))) := by
  induction fuel with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro Γ Φ p j a b h; omega
    · intro Γ Φ p j a b t u h; omega
    · intro Γ Φ p j t u h; omega
    · intro Γ Φ p j ks as bs h; omega
  | succ fuel ih =>
    obtain ⟨le, fn, tel, args⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro Γ Φ p j a b bound
      rw [leFuel.eq_def]
      split
      · omega
      · rename_i n h n_eq hproof
        have hn : n = fuel := by omega
        subst n
        split
        · exact binaryQueries_nil _
        split
        · exact binaryQueries_nil _
        split
        all_goals
          try split
          try simp only [leQueries, List.nil_append, List.append_nil,
            binaryQueries_append, binaryQueries_nil, true_and, and_true]
        all_goals first
          | exact binaryQueries_nil _
          | apply binaryQueries_cons
            · apply binaryQueries_proof
            · apply binaryQueries_child (i := 0) (.inl rfl)
              apply le
          | constructor
            · apply binaryQueries_child (i := 0) (.inl rfl)
              apply le
            · apply binaryQueries_proof
          | exact binaryQueries_child (i := 0) (.inl rfl) (le _ _ _ _ _ _ _)
          | exact le _ _ _ _ _ _ _
          | exact fn _ _ _ _ _ _ _ _ _
          | exact args _ _ _ _ _ _ _ _
    · intro Γ Φ p j a b t u bound
      rw [functionFuel.eq_2]
      split
      · exact binaryQueries_nil _
      · rename_i he
        simpa only [leQueries, closureQueries, List.nil_append, List.append_nil] using
          tel _ _ _ _ _ _ _ _ he
    · intro Γ Φ p j t u bound c hc
      cases t <;> cases u
      all_goals simp only [telescopeFuel] at hc
      · cases hc
        exact le _ _ _ _ _ _ _
      · cases hc
      · cases hc
      · split at hc
        · rename_i name a rest other b tail namesEq
          obtain ⟨restCert, he, eq⟩ := (Option.bind_eq_some_iff.mp hc)
          cases eq
          exact (binaryQueries_append ..).2
            ⟨binaryQueries_child (i := 0) (.inl rfl) (le _ _ _ _ _ _ _),
             binaryQueries_child (i := 1) (.inr rfl) (tel _ _ _ _ _ _ _ _ he)⟩
        · cases hc
    · intro Γ Φ p j ks as bs bound
      cases ks with
      | nil =>
        cases as <;> cases bs <;> simp only [argumentsFuel, typeArgumentsQueries, binaryQueries_nil]
      | cons k ks =>
        cases as <;> cases bs <;> try
          simp only [argumentsFuel, typeArgumentsQueries, binaryQueries_nil]
        cases k
        all_goals simp only [argumentsFuel, typeArgumentsQueries, binaryQueries_append]
        all_goals first
          | exact ⟨binaryQueries_child (i := 0) (.inl rfl) (le _ _ _ _ _ _ _),
                   binaryQueries_child (i := 1) (.inr rfl) (args _ _ _ _ _ _ _ _)⟩
          | exact binaryQueries_child (i := 1) (.inr rfl) (args _ _ _ _ _ _ _ _)

/-- 部分型の推論が作る全ての問い合わせは、起点から型の子 0・1 だけをたどる。 -/
theorem inferLe_binary_queries (q : Check.Input) (certs : Certificates) (Γ : Ctx)
    (Φ : List Pred) (root : List Nat) (index : Nat) (a b : Ty) :
    ∀ c ∈ CheckDiagnostics.leQueries (inferLe q certs Γ Φ root index a b),
      ∃ tail, (∀ i ∈ tail, i = 0 ∨ i = 1) ∧ c.query.map (·.path) = some (root ++ tail) :=
  (fuel_binary_queries q certs _).1 Γ Φ root index a b _

mutual
  /-- 辞書の宣言と局所の文脈から、その型と検査の案内を計算する。 -/
  def inferDict (q : Check.Input) (C : TypeCtx) (Γ : Ctx) (path : List Nat) :
      DictEv → Option (Ty × DictGuide)
    | .local i => do
        let a ← (Γ[i]?).join
        pure (a, .local)
    | .clause scope i depth => do
        guard (i < scope.dictCount)
        let a ← (Γ[depth + scope.slot i]?).join
        pure (a, .clause)
    | .impl i ts ds xs => do
        let id ← q.D.impls i
        let gs ← inferDicts q C Γ (path ++ [0]) ds
        -- 範囲パラメータを持つ実装の対象型は、辞書の範囲の列で置き換える（OpenSurface.ImplSig.targetOpen）。
        let target := CheckOpenArguments.openRangeTy q.formation xs id.target
        pure (.dict id.cls (CheckFormation.substTy q.formation ts [] target), .impl gs)
    | .super d s => do
        let (.dict owner a, g) ← inferDict q C Γ (path ++ [0]) d | none
        pure (.dict s a, .super owner a g)
  termination_by d => sizeOf d
  decreasing_by all_goals (simp_wf <;> omega)

  def inferDicts (q : Check.Input) (C : TypeCtx) (Γ : Ctx) (path : List Nat) :
      List DictEv → Option (List DictGuide)
    | [] => some []
    | d :: ds => do
        let (_, g) ← inferDict q C Γ (path ++ [0]) d
        let gs ← inferDicts q C Γ (path ++ [1]) ds
        pure (g :: gs)
  termination_by ds => sizeOf ds
  decreasing_by all_goals (simp_wf <;> omega)
end

/-- メソッドの頭だけが辞書の所有クラスと対象型を必要とする。 -/
def inferHeadGuide (q : Check.Input) (C : TypeCtx) (Γ : Ctx) (path : List Nat) : Expr → Option HeadGuide
  | .methName d _ _ _ _ _ _ _ _ _ => do
      let (.dict owner target, dg) ← inferDict q C Γ path d | none
      pure (.method owner target dg)
  | _ => some .plain

mutual
  private def valueDictionary (k : Nat) : Val → Option DictEv
    | .var j => if k ≤ j then some (.local (j-k)) else none
    -- 範囲の列は値の束縛に依らないので、そのまま辞書の根拠へ戻す（`DictEv.toVal` の逆）。
    | .dict i ts vs rs => do
        let ds ← valuesDictionaries k vs
        pure (.impl i (ts.map (fun a => a.renameValues (unshiftValue k 0))) ds rs)
    | .super d c => do
        let d ← valueDictionary k d
        pure (.super d c)
    | _ => none
  termination_by v => sizeOf v
  decreasing_by all_goals (simp_wf <;> omega)

  private def valuesDictionaries (k : Nat) : List Val → Option (List DictEv)
    | [] => some []
    | v :: vs => do
        let d ← valueDictionary k v
        let ds ← valuesDictionaries k vs
        pure (d :: ds)
  termination_by vs => sizeOf vs
  decreasing_by all_goals (simp_wf <;> omega)
end

local notation "elementValuePath!" root:arg => root ++ [0]
local notation "elementTypePath!" root:arg => root ++ [2]
-- 欄を持つ構成子の値の欄の列の開始位置。値の位置の子 0（篩の芯・リストの要素の列）と別の子 1 に置き、
-- 同じ位置の値がどの枝を取るかに依らず、欄の問い合わせの鍵をリストの要素の鍵と分ける。
local notation "fieldListPath!" root:arg => root ++ [1]
-- record の値の全体の篩の証明の番号。値の位置の篩の証明（番号 0）と分ける。
local notation "recordValueIndex!" => 1

mutual
  /-- 値の実引数の型を計算し、必要なら同じ値について篩を導入する候補を作る。 -/
  def inferArg (q : Check.Input) (certs : Certificates) (C : TypeCtx) (Γ0 : Ctx) (k : Nat)
      (Γ : Ctx) (Φ : List Pred) (path : List Nat) (v : Val) (expected : Ty) : Option (Ty × ArgGuide) := do
    match expected with
    | .refined base p =>
        let (actual, guide) ← inferArg q certs C Γ0 k Γ Φ (path ++ [0]) v base
        let some sort := actual.sort? | none
        let some t := v.toTerm? | none
        pure (.refined actual p, .refine actual p sort
          (logicProofAt certs Γ (Γ.factsWith q.reading ++ Φ) path 0 (p.open t)) guide)
    | _ => match v with
      | .var j => do
          let a ← (Γ[j]?).join
          pure (a, ArgGuide.var)
      | .const c => pure (c.type, ArgGuide.const)
      | .con c ts [] => do
          let cd ← q.D.cons c
          pure (.data cd.data ts, ArgGuide.con)
      | .con c ts (w :: ws) => do
          let cd ← q.D.cons c
          let gs ← inferFields q certs C Γ0 k Γ Φ (fieldListPath! path) (w :: ws)
            (cd.args.map (CheckFormation.substTy q.formation ts []))
          -- record の全体の篩の証明は、同じ値の位置の番号 1 に置く（篩の証明は番号 0、欄は子 1 の下）。
          let record := (q.D.records c).map fun rd =>
            logicProofAt certs Γ (Γ.factsWith q.reading ++ Φ) path recordValueIndex!
              ((rd.refinement c).open (.dataValue c (Val.toTermSlots (w :: ws))))
          pure (.data cd.data ts, ArgGuide.conFields record gs)
      | .list vs => do
          let .list a := expected | none
          let gs ← inferElems q certs C Γ0 k Γ Φ (path ++ [0]) vs a
          pure (.list a, .list gs)
      | _ => do
          let d ← valueDictionary k v
          let (a, dg) ← inferDict q C Γ0 path d
          pure (a.shiftV k 0, .dictionary d a dg)
  termination_by (sizeOf v, sizeOf expected)
  decreasing_by all_goals (simp_wf <;> omega)

  def inferElems (q : Check.Input) (certs : Certificates) (C : TypeCtx) (Γ0 : Ctx) (k : Nat)
      (Γ : Ctx) (Φ : List Pred) (path : List Nat) : List Val → Ty → Option (List ElemGuide)
    | [], _ => some []
    | v :: vs, a => do
        let (b, g) ← inferArg q certs C Γ0 k Γ Φ (elementValuePath! path) v a
        let gs ← inferElems q certs C Γ0 k Γ Φ (path ++ [1]) vs a
        pure (.mk b g (inferLe q certs Γ Φ (elementTypePath! path) 1 b a) :: gs)
  termination_by vs a => (sizeOf vs, sizeOf a)
  decreasing_by all_goals (simp_wf <;> omega)

  /-- 欄を持つ構成子の値の各欄を、型引数で具体化した欄の型に対して推論する。
  i 番目の欄の値と型の比較は、リストの要素と同じく `path/1^i/0` と `(path/1^i/2, 1)` に置く。 -/
  private def inferFields (q : Check.Input) (certs : Certificates) (C : TypeCtx) (Γ0 : Ctx) (k : Nat)
      (Γ : Ctx) (Φ : List Pred) (path : List Nat) : List Val → List Ty → Option (List ElemGuide)
    | [], [] => some []
    | v :: vs, a :: as => do
        let (b, g) ← inferArg q certs C Γ0 k Γ Φ (elementValuePath! path) v a
        let gs ← inferFields q certs C Γ0 k Γ Φ (path ++ [1]) vs as
        pure (.mk b g (inferLe q certs Γ Φ (elementTypePath! path) 1 b a) :: gs)
    | _, _ => none
  termination_by vs as => (sizeOf vs, sizeOf as)
  decreasing_by all_goals (simp_wf <;> omega)
end

/-- 実引数の部分型の義務（推論した実引数の型から期待型への包含）の位置。
値の位置（`path ++ [1]`）と残りの実引数（`path ++ [2]`）のどちらとも別の子 3 に置く。
呼び出しや演算子の規則は、同じ `path` に結果を期待型へ渡す部分型の義務を番号 0 で置くので、
実引数の義務を `path` に置くと二つの問い合わせが同じ鍵になり、一つの証明書で両方を閉じられない
（設計書 01-12「Finite guides and independent checking」）。 -/
def argumentObligation (path : List Nat) : List Nat := path ++ [3]

/-- 位置ごとの期待型に対し、値の実引数と部分型の候補を並べる。 -/
def inferValsTys (q : Check.Input) (certs : Certificates) (C : TypeCtx) (Γ0 : Ctx) (k : Nat)
    (Γ : Ctx) (Φ : List Pred) (path : List Nat) : List Val → List Ty → Option (List ElemGuide)
  | [], [] => some []
  | v :: vs, a :: as => do
      let (b, g) ← inferArg q certs C Γ0 k Γ Φ (path ++ [1]) v a
      let gs ← inferValsTys q certs C Γ0 k Γ Φ (path ++ [2]) vs as
      pure (.mk b g (inferLe q certs Γ Φ (argumentObligation path) 0 b a) :: gs)
  | _, _ => none

/-- 実引数を宣言順に具体化し、依存列の末尾の型と効果も計算する。 -/
def inferValsTel (q : Check.Input) (certs : Certificates) (C : TypeCtx) (Γ0 : Ctx) (k : Nat)
    (Γ : Ctx) (Φ : List Pred) (path : List Nat) : List Val → Tel → Option (Ty × Eff × List ElemGuide)
  | [], .done a e => some (a, e, [])
  | v :: vs, .param _ a rest => do
      let (b, g) ← inferArg q certs C Γ0 k Γ Φ (path ++ [1]) v a
      let (r, e, gs) ← inferValsTel q certs C Γ0 k Γ Φ (path ++ [2]) vs
        (CheckFormation.bindValueTel q.formation v rest)
      pure (r, e, .mk b g (inferLe q certs Γ Φ (argumentObligation path) 0 b a) :: gs)
  | _, _ => none

/-- 実引数の列を `path ++ [2]` で下りた i 番目の実引数の値の位置（`inferArg` の位置）。 -/
def argumentValuePath (path : List Nat) (i : Nat) : List Nat := path ++ List.replicate i 2 ++ [1]

/-- i 番目の実引数の部分型の義務の位置。 -/
def argumentObligationPath (path : List Nat) (i : Nat) : List Nat :=
  argumentObligation (path ++ List.replicate i 2)

private theorem replicate_two_cons_eq {i j a b : Nat} {s t : List Nat} (ha : a ≠ 2) (hb : b ≠ 2)
    (h : List.replicate i 2 ++ a :: s = List.replicate j 2 ++ b :: t) : i = j ∧ a = b ∧ s = t := by
  induction i generalizing j with
  | zero =>
      cases j with
      | zero =>
          rw [List.replicate_zero, List.nil_append, List.nil_append] at h
          exact ⟨rfl, List.cons.inj h⟩
      | succ j =>
          rw [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append] at h
          exact absurd (List.cons.inj h).1 ha
  | succ i ih =>
      cases j with
      | zero =>
          rw [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append] at h
          exact absurd (List.cons.inj h).1.symm hb
      | succ j =>
          rw [List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append] at h
          obtain ⟨hij, rest⟩ := ih (List.cons.inj h).2
          exact ⟨by omega, rest⟩

private theorem argumentObligation_tail (path : List Nat) (i : Nat) (s : List Nat) :
    argumentObligationPath path i ++ s = path ++ (List.replicate i 2 ++ 3 :: s) := by
  simp only [argumentObligationPath, argumentObligation, List.append_assoc, List.singleton_append]

/-- 実引数の部分型の義務の位置とその下の位置は、どの実引数の値の位置とその下の位置とも重ならない。 -/
theorem argumentObligation_ne_value (path : List Nat) (i j : Nat) (s t : List Nat) :
    argumentObligationPath path i ++ s ≠ argumentValuePath path j ++ t := by
  intro h
  rw [argumentObligation_tail] at h
  simp only [argumentValuePath, List.append_assoc, List.singleton_append] at h
  exact absurd (replicate_two_cons_eq (by decide) (by decide) (List.append_cancel_left h)).2.1 (by decide)

/-- 別の実引数の部分型の義務は、その下の位置まで含めて重ならない。 -/
theorem argumentObligation_injective (path : List Nat) {i j : Nat} (hij : i ≠ j) (s t : List Nat) :
    argumentObligationPath path i ++ s ≠ argumentObligationPath path j ++ t := by
  intro h
  rw [argumentObligation_tail, argumentObligation_tail] at h
  exact hij (replicate_two_cons_eq (by decide) (by decide) (List.append_cancel_left h)).1

/-- 実引数の部分型の義務とその下の位置は、規則の位置から 2・3 以外の子へ下りた位置
（式の子 0・1、外側の値の閉じ方の子 18）とその下の位置と重ならない。 -/
theorem argumentObligation_ne_child (path : List Nat) (i : Nat) (s t : List Nat) {d : Nat}
    (h2 : d ≠ 2) (h3 : d ≠ 3) : argumentObligationPath path i ++ s ≠ path ++ d :: t := by
  intro h
  rw [argumentObligation_tail] at h
  have h' := List.append_cancel_left h
  cases i with
  | zero =>
      rw [List.replicate_zero, List.nil_append] at h'
      exact h3 (List.cons.inj h').1.symm
  | succ i =>
      rw [List.replicate_succ, List.cons_append] at h'
      exact h2 (List.cons.inj h').1.symm

/-- 実引数の部分型の義務とその下の位置は、規則の位置そのものと、そこから子 0・1 だけで下りる位置
（同じ位置に根を持つ部分型の義務の内側の層・型引数・関数型の位置。`inferLe` が下りる子は 0 と 1 だけである）
と重ならない。 -/
theorem argumentObligation_ne_binary (path : List Nat) (i : Nat) (s t : List Nat)
    (ht : ∀ d ∈ t, d = 0 ∨ d = 1) : argumentObligationPath path i ++ s ≠ path ++ t := by
  intro h
  rw [argumentObligation_tail] at h
  have h' := List.append_cancel_left h
  have h3 : 3 ∈ t := by rw [← h']; simp
  rcases ht 3 h3 with h0 | h1 <;> omega

/-- 異なる役割の子を選んだ位置は、その下の比較を含めて一致しない。 -/
theorem certificateChildren_ne (path : List Nat) {i j : Nat} (hij : i ≠ j)
    (left right : List Nat) : Check.child path i ++ left ≠ Check.child path j ++ right := by
  intro eq
  simp only [Check.child, List.append_assoc, List.singleton_append] at eq
  exact hij (List.cons.inj (List.append_cancel_left eq)).1

/-- 構築の篩は位置自身、外側の型の比較は子 20 とその下にある。 -/
theorem recordCertificate_ne_coercion (path rest : List Nat) :
    path ≠ path ++ 20 :: rest := by
  intro eq
  have lengths := congrArg List.length eq
  simp only [List.length_append, List.length_cons] at lengths
  omega

/-- リスト値の要素の篩と型の比較は、芯の下まで別の位置を使う。 -/
theorem elementCertificates_ne (path value type : List Nat) :
    (elementValuePath! path) ++ value ≠ (elementTypePath! path) ++ type :=
  certificateChildren_ne path (i := 0) (j := 2) (by decide) value type

/-- 欄を持つ構成子の値の欄の列（子 1）は、同じ値の位置の篩の芯とリストの要素の列（子 0）と、
その下の位置まで含めて重ならない。 -/
theorem fieldCertificates_ne (path fields other : List Nat) :
    (fieldListPath! path) ++ fields ≠ (path ++ [0]) ++ other :=
  certificateChildren_ne path (i := 1) (j := 0) (by decide) fields other

/-- record の値の全体の篩の証明（値の位置の番号 1）は、同じ位置の篩の証明（番号 0）と別の鍵であり、
欄の列（子 1）とその下の位置とも重ならない。 -/
theorem recordValueCertificate_ne (path fields : List Nat) :
    (path, recordValueIndex!) ≠ (path, 0) ∧ path ≠ (fieldListPath! path) ++ fields := by
  refine ⟨by simp, ?_⟩
  intro eq
  have lengths := congrArg List.length eq
  simp only [List.length_append, List.length_cons, List.length_nil] at lengths
  omega

/-- 二つの実引数列を持つ規則では、どちらの列の値と型の義務も交わらない。 -/
theorem argumentLists_ne (path first second : List Nat) :
    path ++ 22 :: first ≠ path ++ 23 :: second := by
  simpa only [Check.child, List.append_assoc, List.singleton_append] using
    certificateChildren_ne path (i := 22) (j := 23) (by decide) first second

/-- 逆方向の合流と、順方向で型の子をたどった葉の鍵は交わらない。 -/
theorem reverseJoin_ne_forward (path forward reverse : List Nat)
    (binary : ∀ i ∈ forward, i = 0 ∨ i = 1) :
    path ++ 19 :: reverse ≠ path ++ forward := by
  intro eq
  have tail := List.append_cancel_left eq
  have h := binary 19 (tail ▸ List.mem_cons_self ..)
  omega

/-- 自己を読まない篩付きの `Unit{u | q↑}` から、外側の文脈の番号で書いた事実 q を取り出す。
取り出した q は、検査器が型の比較で確かめ直す。 -/
def unitFact? : Ty → Option Pred
  | .refined (.base .unit) r =>
      if decide (r.VarsIn (fun i => 0 < i)) then some (predBind (fun i => some (.var (i - 1))) r) else none
  | _ => none

/-- 型 `Unit{u | q}` の事実を後ろの文へ渡す文の種類。処理系が事実を置く文（else の無い if、else if の連なり、
match）に限り、篩付きの `Unit` を返す呼び出しの文などからは事実を渡さない。 -/
def _root_.Benitoite.Release.Refinement.Surface.Expr.passesFacts : Expr → Bool
  | .ifOnly _ _ | .elseIf _ _ _ | .matchE _ _ _ => true
  | _ => false

/-- 条件の枝の事実の証明書の番号（条件の規則の位置で読む）。`outer` は外側の事実の数、`width` は条件の型が
真の枝へ足しうる事実の数の上限（篩の連言の数、条件の and の事実の数）、`i` は外側の事実を含む採否前の候補の列での
位置である。真の枝は 1 から振り、偽の枝は真の枝が使いうる番号（1 から `outer + width`）の後から振る。
`width` が 1 以下なら偽の枝は `outer + 2` から始まり、事実を一つだけ足す条件の番号は変わらない。
偽の枝の始まりを外側の事実の数だけで決めると、真の枝が事実を二つ以上足すときに二つの枝の問い合わせが
同じ番号になり、一つの証明書で両方を閉じられない（設計書 01-12「Finite guides and independent checking」）。 -/
def factIndex (outer width : Nat) (value : Bool) (i : Nat) : Nat :=
  1 + (if value then 0 else outer + max width 1) + i

/-- 枝の事実の番号は 0（条件の型から `Boolean` への部分型の番号）を使わない。 -/
theorem factIndex_ne_zero (outer width : Nat) (value : Bool) (i : Nat) :
    factIndex outer width value i ≠ 0 := by
  simp only [factIndex]; omega

/-- 同じ枝の別の事実は別の番号を持つ。 -/
theorem factIndex_injective {outer width : Nat} {value : Bool} {i j : Nat}
    (h : factIndex outer width value i = factIndex outer width value j) : i = j := by
  simp only [factIndex] at h; omega

/-- 真の枝の事実の列が外側の事実と高々 `width` 個の事実から成るなら、真の枝の番号は偽の枝のどの番号とも
一致しない。 -/
theorem factIndex_true_ne_false {outer width i : Nat} (hi : i < outer + width) (j : Nat) :
    factIndex outer width true i ≠ factIndex outer width false j := by
  simp only [factIndex, if_true, Bool.false_eq_true, if_false]; omega

/-- 真の枝の追加候補の番号は、採否にかかわらず偽の枝の番号と一致しない。 -/
theorem factIndex_candidate_true_ne_false {outer width i : Nat} (hi : i < width) (j : Nat) :
    factIndex outer width true (outer + i) ≠ factIndex outer width false j :=
  factIndex_true_ne_false (by omega) j

/-- 一歩ごとに高々一つを足す畳み込みの長さ。枝の事実の列の長さの上限に使う。 -/
theorem foldl_length_le_succ {α β : Type} (f : List α → β → List α)
    (hf : ∀ acc x, (f acc x).length ≤ acc.length + 1) :
    ∀ (xs : List β) (init : List α), (xs.foldl f init).length ≤ init.length + xs.length
  | [], init => by simp
  | x :: xs, init => by
      have h := foldl_length_le_succ f hf xs (f init x)
      have hx := hf init x
      simp only [List.foldl_cons, List.length_cons]
      omega


mutual
  private def binderRoutes (q : Check.Input) (pattern : Pat) (type : Ty)
      (route : List FieldRef) (raw : Nat) : List (Nat × List FieldRef × Ty) :=
    match pattern with
    | .var => [(raw, route, type)]
    | .con c ps => match q.D.cons c, (type.normWith q.formation.atoms).core with
      | some cd, .data owner ts =>
          if cd.data = owner ∧ cd.ntys = ts.length then
            binderRoutesList q c cd.data ts ps cd.args route raw 0
          else []
      | _, _ => []
    | _ => []
  termination_by sizeOf pattern
  decreasing_by all_goals (simp_wf <;> omega)

  private def binderRoutesList (q : Check.Input) (constructor : ConName) (owner : DataName) (ts : List Ty) :
      List Pat → List Ty → List FieldRef → Nat → Nat → List (Nat × List FieldRef × Ty)
    | [], _, _, _, _ => []
    | p :: ps, a :: as, route, raw, position =>
        let type := CheckFormation.substTy q.formation ts [] a
        let here := match type.sort? with
          | none => []
          | some sort => binderRoutes q p type (route ++ [⟨owner, constructor, position, sort⟩]) raw
        here ++ binderRoutesList q constructor owner ts ps as route (raw + p.binders) (position + 1)
    | _, _, _, _, _ => []
  termination_by ps _ _ _ _ => sizeOf ps
  decreasing_by all_goals (simp_wf <;> omega)
end

/-- 単一の構成子のパターンから、値・測度・構成子の判定に使う束縛の経路を計算する。 -/
def inferFieldLinks (q : Check.Input) (alts : List Alt) (scrutineeType : Ty) : List FieldLink :=
  match alts with
  | [alt@⟨.con _ _, _⟩] =>
      (binderRoutes q alt.pat scrutineeType [] 0).flatMap fun (raw, route, type) =>
        if route.isEmpty then [] else
        match alt.slots.zipIdx.find? (fun (i, _) => decide (i = raw)), type.sort? with
        | some (_, slot), some s =>
            let cs := match type.core with | .data d _ => q.formation.ctors d | _ => []
            let m := match s with
              | .list => some .listLength | .bytes => some .bytesLength
              | .map => some .mapSize | .set => some .setSize | _ => none
            if decide (FieldRelation.Valid s cs m) then [⟨slot, raw, route, m, cs, none, .integer, none⟩] else []
        | _, _ => []
  | [alt@⟨.list before rest after, _⟩] =>
      match (scrutineeType.normWith q.formation.atoms).core with
      | .list elem =>
          if before.length + after.length = 0 then []
          else
            let slotFor (raw : Nat) : Option Nat :=
              match alt.slots.zipIdx.find? (fun (i, _) => decide (i = raw)) with
              | some (_, slot) => some slot
              | none => none
            let elemNorm := elem.normWith q.formation.atoms
            let elemCore := elemNorm.core
            let cs := match elemCore with | .data d _ => q.formation.ctors d | _ => []
            let elemData := match elemCore with
              | .data d args =>
                  some (d, ErasedTyList.ofList
                    (args.map fun a => Ty.erase (a.normWith q.formation.atoms)))
              | _ => none
            let elemLink (raw : Nat) (idx : ListIndex) : List FieldLink :=
              match slotFor raw, elemNorm.sort? with
              | some slot, some s =>
                  if decide (FieldRelation.Valid s cs none) then
                    [⟨slot, raw, [], none, cs, some (.element idx), s, elemData⟩]
                  else []
              | _, _ => []
            let beforeLinks := (List.range before.length).flatMap fun i =>
              match (before[i]? : Option Pat) with
              | some .var => elemLink (Pat.bindersList (before.take i)) (.front i)
              | _ => []
            let restLinks := match rest with
              | some .bind =>
                  match slotFor (Pat.bindersList before) with
                  | some slot =>
                      [⟨slot, Pat.bindersList before, [], none, [],
                        some (.rest before.length after.length), .list, none⟩]
                  | none => []
              | _ => []
            let afterLinks := (List.range after.length).flatMap fun j =>
              match (after[j]? : Option Pat) with
              | some .var =>
                  let raw := Pat.bindersList before + (rest.map ListRest.binders).getD 0 +
                    Pat.bindersList (after.take j)
                  elemLink raw (.back (after.length - j))
              | _ => []
            beforeLinks ++ restLinks ++ afterLinks
      | _ => []
  | _ => []

end Benitoite.Release.Refinement.Surface.CheckInfer
