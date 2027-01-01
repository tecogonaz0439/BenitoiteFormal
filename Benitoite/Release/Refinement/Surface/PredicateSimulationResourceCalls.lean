import Benitoite.Release.Refinement.Surface.PredicateSimulationConfigReplies
import Benitoite.Release.Refinement.StandardModelCoreBodies

/-! # 明示 close と要求取得の応答の対応の導出

`ResourceCallsAgree` を、資源関数の署名の形・状態付きの応答の契約・標準の宣言の含有から導く。仮定は足さない。

* 両側の引数の一致。資源関数の引数は不透明な型一つなので、対応先の引数の型付けから元の引数も同じ値である
  （`held_input_equal`）。
* close の結果の名前の不在。`Result.Ok(())` は名前を持たない。`Result.Error(v)` の `v` は、結果の型
  `Result[Unit, e]` の第二引数（不透明な型）を保持する型を持つので、定数か検査済みの値であり、組込み名を持たない。
* 要求取得の結果の名前の不在。結果は資源表の Exchange の行が保持する要求であり、`ResourceWF` が
  `Benitoite.Network.Http.Request` に型付ける。この record の欄は文字列・`Pair[String, String]` の列・バイト列だけで
  あり、標準の宣言の含有（`StandardModel.Includes`）から、利用者のプログラムがこの二つの data 型に構成子を足せないこと
  を使う（設計書 07-04「Assumptions of the formalization」）。 -/
namespace Benitoite.Release.Refinement.Surface.PredicateSimulation
open PredicateGeneratedNames
noncomputable section

/-! ## 型の芯の保持と基本型の部分型 -/

/-- 部分型の上側が資源の型の値を保持する型なら、下側も同じ名前の値を保持する型である。 -/
theorem leq_holds_source {P Γ Φ a b o k ix} (h : Ty.LeQ P L A Γ Φ a b) (hb : b.Holds o k ix) :
    ∃ k' jx, a.Holds o k' jx := by
  match h with
  | .refl => exact ⟨k, ix, hb⟩
  | .convert he => exact ⟨k, ix, by simpa only [Ty.Holds, he] using hb⟩
  | .trans h g =>
    obtain ⟨k1, j1, hm⟩ := leq_holds_source g hb
    exact leq_holds_source h hm
  | .forget | .introduce .. => exact ⟨k, ix, by simpa only [Ty.holds_refined] using hb⟩
  | .refine h .. =>
    obtain ⟨k1, j1, hm⟩ := leq_holds_source h (by simpa only [Ty.holds_refined] using hb)
    exact ⟨k1, j1, by simpa only [Ty.holds_refined] using hm⟩
  | .scoped _ =>
    rcases hb with hb | hb
    · simp only [Ty.norm, Ty.core, Ty.scoped.injEq] at hb
      obtain ⟨rfl, rfl, rfl⟩ := hb
      exact ⟨_, _, Or.inl rfl⟩
    · cases hb
  | .scoped_forget =>
    rcases hb with hb | hb
    · cases hb
    · simp only [Ty.norm, Ty.core, Ty.opaque.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact ⟨_, _, Or.inl rfl⟩
  | .data _ | .fn_effect _ | .list _ | .lazy _ | .map_value _ _ => rcases hb with hb | hb <;> cases hb
  | .dependentFn _ =>
    rcases hb with hb | hb
    all_goals simp only [Ty.norm, Ty.core_foldFn] at hb
    all_goals unfold Ty.foldFn at hb
    all_goals split at hb <;> cases hb

/-- 部分型の両側で、基本型の芯は同じである（`CanonicalValues` の同名の非公開の補題と同じ証明）。 -/
theorem leq_base_core_iff {P Γ Φ a b tag} (h : Ty.LeQ P L A Γ Φ a b) :
    a.norm.core = .base tag ↔ b.norm.core = .base tag := by
  match h with
  | .refl => rfl
  | .convert he => rw [he]
  | .trans h g => exact (leq_base_core_iff h).trans (leq_base_core_iff g)
  | .forget | .introduce .. => simp only [Ty.refined_norm_core]
  | .refine h .. => simpa only [Ty.refined_norm_core] using leq_base_core_iff h
  | .fn_effect .. | .list .. | .lazy .. | .map_value .. | .scoped .. |
      .scoped_forget | .data .. => simp [Ty.norm, Ty.core]
  | .dependentFn .. =>
    simp only [Ty.norm, Ty.core_foldFn]
    unfold Ty.foldFn
    split <;> split <;> simp

/-- 型引数の比較は、どの変性でも同じ位置の基本型の芯を保つ。 -/
theorem typeArgsLe_base {P : Refinement.Program} {Γ : Ctx} {Φ : List Pred} {tag : BaseTy} :
    ∀ (i : Nat) {vs : List Variance} {as bs : List Ty} {a : Ty}, TypeArgsLe P L A Γ Φ vs as bs → as[i]? = some a →
      ∃ b, bs[i]? = some b ∧ (a.norm.core = .base tag ↔ b.norm.core = .base tag) := by
  intro i
  induction i with
  | zero =>
    intro vs as bs a h ha
    cases h with
    | nil => simp at ha
    | covariant_cons le _ =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
      subst ha
      exact ⟨_, rfl, leq_base_core_iff le⟩
    | contravariant_cons le _ =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
      subst ha
      exact ⟨_, rfl, (leq_base_core_iff le).symm⟩
    | invariant_cons he _ =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
      subst ha
      exact ⟨_, rfl, by rw [he]⟩
  | succ i ih =>
    intro vs as bs a h ha
    cases h with
    | nil => simp at ha
    | covariant_cons _ rest =>
      simpa only [List.getElem?_cons_succ] using ih rest (by simpa only [List.getElem?_cons_succ] using ha)
    | contravariant_cons _ rest =>
      simpa only [List.getElem?_cons_succ] using ih rest (by simpa only [List.getElem?_cons_succ] using ha)
    | invariant_cons _ rest =>
      simpa only [List.getElem?_cons_succ] using ih rest (by simpa only [List.getElem?_cons_succ] using ha)

/-- 型引数の比較は、どの変性でも、上側の位置が資源の型を保持すれば下側の位置も同じ名前を保持する。 -/
theorem typeArgsLe_holds {P : Refinement.Program} {Γ : Ctx} {Φ : List Pred} :
    ∀ (i : Nat) {vs : List Variance} {as bs : List Ty} {a b : Ty} {o k ix}, TypeArgsLe P L A Γ Φ vs as bs →
      as[i]? = some a → bs[i]? = some b → b.Holds o k ix → ∃ k' jx, a.Holds o k' jx := by
  intro i
  induction i with
  | zero =>
    intro vs as bs a b o k ix h ha hb held
    cases h with
    | nil => simp at ha
    | covariant_cons le _ =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ha hb
      subst ha hb
      exact leq_holds_source le held
    | contravariant_cons le _ =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ha hb
      subst ha hb
      obtain ⟨jx, forward, _⟩ := le.holds held
      exact ⟨k, jx, forward⟩
    | invariant_cons he _ =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ha hb
      subst ha hb
      refine ⟨k, ix, ?_⟩
      rw [← Ty.holds_norm, he, Ty.holds_norm]
      exact held
  | succ i ih =>
    intro vs as bs a b o k ix h ha hb held
    cases h with
    | nil => simp at ha
    | covariant_cons _ rest =>
      exact ih rest (by simpa only [List.getElem?_cons_succ] using ha) (by simpa only [List.getElem?_cons_succ] using hb) held
    | contravariant_cons _ rest =>
      exact ih rest (by simpa only [List.getElem?_cons_succ] using ha) (by simpa only [List.getElem?_cons_succ] using hb) held
    | invariant_cons _ rest =>
      exact ih rest (by simpa only [List.getElem?_cons_succ] using ha) (by simpa only [List.getElem?_cons_succ] using hb) held

/-! ## 値の名前の不在 -/

/-- 資源の型を保持する型の値は、定数か検査済みの値であり、組込み名を持たない。 -/
theorem held_value_avoid {P B Ψ Q keys v a o k ix}
    (typed : HasTypeVQ P B Ψ Q [] [] [] v a) (held : a.Holds o k ix) : ValueAvoid keys v := by
  rcases typed.canonical_held held with ⟨o', payload, rfl⟩ | ⟨target, rfl⟩ |
    ⟨target, request, rfl⟩ | ⟨r, snapshot, target, request, rfl⟩
  · exact ValueAvoid.constant _ _
  · exact NamesAvoid.nil _
  · obtain ⟨_,_,_,_,_,_,_,ground,_,_,_,_⟩ := typed.inv_checkedRequest rfl
    exact (ground_value_noMint (keys := keys) ground :)
  · obtain ⟨_,_,_,witness,_,_⟩ := typed.inv_checkedAt rfl
    cases witness with
    | plain _ _ _ _ => exact NamesAvoid.nil _
    | request _ _ _ ground _ _ => exact (ground_value_noMint (keys := keys) ground :)

private theorem subst_tvar_zero (t0 t1 : Ty) : (Ty.tvar 0).subst [t0, t1] [] = t0.norm := by
  simp [Ty.subst, Ty.substAt, substTypeAt, Ty.bind, Ty.rawBind, typeEnvAt, shiftTypes_zero]

private theorem subst_tvar_one (t0 t1 : Ty) : (Ty.tvar 1).subst [t0, t1] [] = t1.norm := by
  simp [Ty.subst, Ty.substAt, substTypeAt, Ty.bind, Ty.rawBind, typeEnvAt, shiftTypes_zero]

/-- `Result.Error(v)` の値は、結果の型の第二引数が資源の型を保持するなら、組込み名を持たない。 -/
theorem close_error_avoid {externals P B Ψ keys ts v a err lx}
    (includes : StandardModel.Includes externals P)
    (shape : a.norm.core = .data "Result" [.base .unit, .opaque err lx])
    (typed : HasTypeV P B Ψ [] [] [] (.con "Result.Error" ts [v]) a) :
    ValueAvoid keys (.con "Result.Error" ts [v]) := by
  obtain ⟨cd, hc, hn, _, _, hs, us, hT, _, _, hu⟩ := typed.inv_con rfl
  have standard : (StandardModel.program externals).cons "Result.Error" = some ⟨"Result", 2, [.tvar 1]⟩ := rfl
  have same : cd = ⟨"Result", 2, [.tvar 1]⟩ := Option.some.inj (hc.symm.trans (includes.extends_.cons _ _ standard))
  subst same
  obtain ⟨-, rfl⟩ := Ty.data.inj (shape.symm.trans hT)
  match ts, hn, hs, hu with
  | [t0, t1], _, hs, hu =>
    obtain ⟨k', jx, held⟩ := typeArgsLe_holds 1 hu (a := t1.norm) rfl rfl
      (show (Ty.opaque err lx).Holds err .path lx from Or.inr rfl)
    cases hs with
    | cons hv _ =>
      have field : ((Ty.tvar 1).subst [t0, t1] []).Holds err k' jx := by
        rw [subst_tvar_one]
        exact held
      exact ValueAvoid.con (ValuesAvoid.cons.mpr ⟨held_value_avoid hv field, ValuesAvoid.nil _⟩) _ _

/-- 文字列の型の値は定数である。 -/
private theorem string_value_avoid {P B Ψ keys v t} (typed : HasTypeV P B Ψ [] [] [] v t)
    (core : t.norm.core = .base .string) : ValueAvoid keys v := by
  obtain ⟨c, rfl, _, _⟩ := typed.canonical_scalar core
  exact ValueAvoid.constant _ _

/-- `Pair[String, String]` の芯を持つ型の値は、組込み名を持たない。利用者のプログラムは `Pair` に構成子を足せない。 -/
theorem pair_value_avoid {externals P B Ψ keys w b bs} (includes : StandardModel.Includes externals P)
    (typed : HasTypeV P B Ψ [] [] [] w b) (core : b.norm.core = .data "Pair" bs)
    (strings : ∀ t ∈ bs, t.norm.core = .base .string) : ValueAvoid keys w := by
  rcases typed.canonical_data core with ⟨c, ts, vs, rfl⟩ | ⟨detail, rfl⟩
  · obtain ⟨cd, hc, hn, _, _, hs, us, hT, _, _, hu⟩ := typed.inv_con rfl
    obtain ⟨owner, rfl⟩ := Ty.data.inj (core.symm.trans hT)
    have standard : (StandardModel.program externals).cons "Pair.Pair" = some ⟨"Pair", 2, [.tvar 0, .tvar 1]⟩ := rfl
    have old := includes.extends_.consData hc owner.symm (Or.inl ⟨"Pair.Pair", _, standard, rfl⟩)
    have member := StandardModel.data_only (externals := externals) "Pair" ["Pair.Pair"] (by decide) old owner.symm
    simp only [List.mem_singleton] at member
    subst member
    have same : cd = ⟨"Pair", 2, [.tvar 0, .tvar 1]⟩ := Option.some.inj (old.symm.trans standard)
    subst same
    match ts, hn, hs, hu with
    | [t0, t1], _, hs, hu =>
      obtain ⟨b0, at0, iff0⟩ := typeArgsLe_base (tag := .string) 0 hu (a := t0.norm) rfl
      obtain ⟨b1, at1, iff1⟩ := typeArgsLe_base (tag := .string) 1 hu (a := t1.norm) rfl
      have s0 := iff0.mpr (strings b0 (List.mem_of_getElem? at0))
      have s1 := iff1.mpr (strings b1 (List.mem_of_getElem? at1))
      simp only [List.map_cons, List.map_nil] at hs
      cases hs with
      | cons h0 hs =>
        cases hs with
        | cons h1 hs =>
          cases hs
          rw [subst_tvar_zero] at h0
          rw [subst_tvar_one] at h1
          exact ValueAvoid.con (ValuesAvoid.cons.mpr ⟨string_value_avoid h0 s0,
            ValuesAvoid.cons.mpr ⟨string_value_avoid h1 s1, ValuesAvoid.nil _⟩⟩) _ _
  · obtain ⟨shape, declared, hT⟩ := typed.inv_atError rfl
    rw [core, declared.standard.1] at hT
    simp [atErrorType, Ty.norm, Ty.core] at hT

private theorem closed_string (ts : List Ty) : ((Ty.base .string).subst ts []).norm.core = .base .string := by
  simp [Ty.subst, Ty.substAt, substTypeAt, Ty.bind, Ty.rawBind, Ty.norm]

private theorem closed_bytes (ts : List Ty) : (Ty.bytes.subst ts []).norm.core = .bytes := by
  simp [Ty.subst, Ty.substAt, substTypeAt, Ty.bind, Ty.rawBind, Ty.norm]

private theorem closed_pairs (ts : List Ty) :
    (Ty.list (.data "Pair" [.base .string, .base .string])).subst ts [] =
      .list (.data "Pair" [.base .string, .base .string]) := by
  simp [Ty.subst, Ty.substAt, substTypeAt, Ty.bind, Ty.rawBind, rawBindTys, Ty.norm, Ty.normTys]

/-- `List[Pair[String, String]]` の値は、組込み名を持たない。 -/
private theorem pairs_value_avoid {externals P B Ψ keys v} (includes : StandardModel.Includes externals P)
    (typed : HasTypeV P B Ψ [] [] [] v (.list (.data "Pair" [.base .string, .base .string]))) :
    ValueAvoid keys v := by
  obtain ⟨vs, b, rfl, each, _, _, le⟩ := typed.canonical_list rfl
  obtain ⟨as, core, args⟩ := le.dataCore_source
    (show (Ty.data "Pair" [.base .string, .base .string]).norm.core = .data "Pair" [.base .string, .base .string]
      from rfl)
  apply ValueAvoid.list
  intro w member
  apply pair_value_avoid includes (each.member member) core
  intro t mem
  obtain ⟨i, at_i⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨s, at_s, iff⟩ := typeArgsLe_base (tag := .string) i args at_i
  have string : s = .base .string := by
    have listed := List.mem_of_getElem? at_s
    simpa using listed
  subst string
  exact iff.mpr rfl

/-- `Benitoite.Network.Http.Request` の値は、組込み名を持たない。この record の欄は文字列・`Pair[String, String]` の列・
バイト列だけであり、利用者のプログラムはこの data 型と `Pair` に構成子を足せない。 -/
theorem request_value_avoid {externals P B Ψ keys v} (includes : StandardModel.Includes externals P)
    (typed : HasTypeV P B Ψ [] [] [] v (.data "Benitoite.Network.Http.Request" [])) : ValueAvoid keys v := by
  have core : (Ty.data "Benitoite.Network.Http.Request" []).norm.core = .data "Benitoite.Network.Http.Request" [] := rfl
  rcases typed.canonical_data core with ⟨c, ts, vs, rfl⟩ | ⟨detail, rfl⟩
  · obtain ⟨cd, hc, _, _, _, hs, us, hT, _⟩ := typed.inv_con rfl
    obtain ⟨owner, -⟩ := Ty.data.inj (core.symm.trans hT)
    have standard : (StandardModel.program externals).cons "Benitoite.Network.Http.Request" =
        some ⟨"Benitoite.Network.Http.Request", 0, [.base .string, .base .string,
          .list (.data "Pair" [.base .string, .base .string]), .list (.data "Pair" [.base .string, .base .string]),
          .bytes]⟩ := rfl
    have old := includes.extends_.consData hc owner.symm (Or.inl ⟨_, _, standard, rfl⟩)
    have member := StandardModel.data_only (externals := externals) "Benitoite.Network.Http.Request"
      ["Benitoite.Network.Http.Request"] (by decide) old owner.symm
    simp only [List.mem_singleton] at member
    subst member
    have same := Option.some.inj (old.symm.trans standard)
    subst same
    simp only [List.map_cons, List.map_nil] at hs
    cases hs with
    | cons h0 hs =>
    cases hs with
    | cons h1 hs =>
    cases hs with
    | cons h2 hs =>
    cases hs with
    | cons h3 hs =>
    cases hs with
    | cons h4 hs =>
    cases hs
    rw [closed_pairs] at h2 h3
    obtain ⟨bytes, rfl⟩ := h4.canonical_bytes (closed_bytes _)
    exact ValueAvoid.con (ValuesAvoid.cons.mpr ⟨string_value_avoid h0 (closed_string _),
      ValuesAvoid.cons.mpr ⟨string_value_avoid h1 (closed_string _),
      ValuesAvoid.cons.mpr ⟨pairs_value_avoid includes h2,
      ValuesAvoid.cons.mpr ⟨pairs_value_avoid includes h3,
      ValuesAvoid.cons.mpr ⟨ValueAvoid.bytes bytes, ValuesAvoid.nil _⟩⟩⟩⟩⟩) _ _
  · obtain ⟨shape, declared, hT⟩ := typed.inv_atError rfl
    rw [core, declared.standard.1] at hT
    simp [atErrorType, Ty.norm, Ty.core] at hT

/-! ## 資源関数の引数と結果の型 -/

/-- 引数が一つの資源関数の署名の具体化。引数の不透明な型の名前と、結果の `Result[Unit, e]` の形を保つ。 -/
theorem resource_tel_shape (n : String) (o : OpaqueName) (ix : RangeIx) (ret : Ty) (eff : Eff)
    (rs : List RangeExpr) (ts : List Ty) (es : List Eff) :
    ∃ jx r e, instantiatedTel (Tel.instR rs (signatureTel [n] [.opaque o ix] ret eff)) ts es =
      .param n (.opaque o jx) (.done r e) ∧
      ∀ err kx, ret = .data "Result" [.base .unit, .opaque err kx] →
        ∃ lx, r = .data "Result" [.base .unit, .opaque err lx] := by
  simp only [signatureTel, instantiatedTel, Tel.instR, Tel.substRAt, Tel.mapRanges, Tel.rawMapRanges,
    Tel.norm, Tel.bind, Tel.rawBind, Ty.rawMapRanges, Ty.norm, Ty.rawBind]
  refine ⟨_, _, _, rfl, ?_⟩
  intro err kx same
  subst same
  simp only [Ty.rawMapRanges, mapRangesTys, Ty.norm, Ty.normTys, Ty.rawBind, rawBindTys]
  exact ⟨_, rfl⟩

/-- 引数が不透明な型一つの資源関数の型付きの引数は一つで、その型は同じ名前の不透明な型である。結果の注釈は、
署名の結果が `Result[Unit, e]` なら同じ形の芯を持つ。 -/
theorem resource_args {P B Ψ b sg ts es rs ws a e n o ix}
    (names : sg.names = [n]) (params : sg.params = [.opaque o ix])
    (args : BuiltinArgs P B Ψ b sg ts es rs ws a e) :
    ∃ w jx, ws = [w] ∧ HasTypeV P B Ψ [] [] [] w (.opaque o jx) ∧
      ∀ err kx, sg.ret = .data "Result" [.base .unit, .opaque err kx] →
        ∃ lx, a.norm.core = .data "Result" [.base .unit, .opaque err lx] := by
  have tel : sg.tel = signatureTel [n] [.opaque o ix] sg.ret sg.eff := by
    simp only [PrimSig.tel, names, params]
  obtain ⟨jx, r, e', shape, retShape⟩ := resource_tel_shape n o ix sg.ret sg.eff rs ts es
  have applied := args.arguments
  rw [tel, shape] at applied
  cases applied with
  | param _ head tail =>
    rw [Tel.bind_done] at tail
    cases tail with
    | done _ =>
      refine ⟨_, jx, rfl, head, ?_⟩
      intro err kx same
      obtain ⟨lx, rfl⟩ := retShape err kx same
      simp only [Ty.bind, Ty.rawBind, rawBindTys, Ty.norm, Ty.normTys, Ty.core]
      exact ⟨_, rfl⟩

/-! ## 導出 -/

/-- 資源関数（明示 close と要求取得）の署名の形。引数は不透明な型一つであり、close の結果は `Result[Unit, e]` で
`e` は不透明な型である。 -/
structure ResourceFunctionShape (s : PrimSig) : Prop where
  argument : ∃ n o ix, s.names = [n] ∧ s.params = [.opaque o ix]
  closeResult : s.kind = .resourceClose → ∃ e ix, s.ret = .data "Result" [.base .unit, .opaque e ix]

/-- 資源関数の署名の形、状態付きの応答の契約、標準の宣言の含有から、明示 close と要求取得の応答の対応を得る。 -/
theorem ResourceCallsAgree.of_shapes {source rows Q D reply externals}
    (stateful : D.StatefulCoreAssumptions Q reply) (includes : StandardModel.Includes externals Q)
    (shapes : ∀ b sg, D.sig b = some sg → (sg.kind = .resourceClose ∨ sg.kind = .resourceRequest) →
      ResourceFunctionShape sg) :
    ResourceCallsAgree source rows Q D reply := by
  intro keys b sg ts es rs xs ys R out err R' Ψ a e sig kind args wf related _ response
  have shape := shapes b sg sig kind
  obtain ⟨n, o, ix, names, params⟩ := shape.argument
  obtain ⟨y, jx, rfl, typed, result⟩ := resource_args names params args
  cases related with
  | cons head tail =>
    cases tail
    have same := held_input_equal typed (show (Ty.opaque o jx).Holds o .path jx from Or.inr rfl) head
    subst same
    have response' := response.elim id id
    refine ⟨rfl, ?_⟩
    obtain ⟨⟨fn, key, fnResponse⟩, outTyped, _⟩ :=
      stateful.statefulResponses.resource_valid Ψ b sg ts es rs _ a e R out err R' trivial sig args wf response'
    have kindEq := stateful.resource_kind b sg sig
    rw [key] at kindEq
    cases fn with
    | close k =>
      rcases fnResponse.close_outcome with ⟨ts', rfl⟩ | ⟨ts', v, rfl⟩ | ⟨r, rfl⟩
      · exact ValueAvoid.con (ValuesAvoid.cons.mpr ⟨ValueAvoid.constant _ _, ValuesAvoid.nil _⟩) _ _
      · obtain ⟨err', kx, ret⟩ := shape.closeResult kindEq
        obtain ⟨lx, core⟩ := result err' kx ret
        exact close_error_avoid includes core outTyped.1
      · trivial
    | request =>
      rcases fnResponse.request_outcome with ⟨id, entry, request, phase, found, contents, rfl⟩ | ⟨r, rfl⟩
      · have formed := wf.2 id entry found
        obtain ⟨_, _, _, rest⟩ := formed
        rw [contents] at rest
        exact request_value_avoid includes rest.1
      · trivial

end
end Benitoite.Release.Refinement.Surface.PredicateSimulation
