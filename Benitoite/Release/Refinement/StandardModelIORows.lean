import Benitoite.Release.Refinement.StandardModelCollectionRows

/-! # 合成表の範囲付きの純粋な行・IOの行・終了の行

範囲付きのパスと要求の六つの純粋な行と、範囲付きのファイルとHTTPの七つのIOの行は、既存の任意の
P/Bの応答の補題（ScopeResponse・ScopedIOResponse）から、行の環境の表の同じlookup・同じBuiltinArgs・同じ
IO応答の関係の応答を得る（`StandardModel.IORowOn`。合成表の契約は `IORow`）。範囲を持たない File.readTextは、ModelTargetsのモデルの同じ
応答の関係を合成表で読む。新しいIOの意味は定義しない。 -/
namespace Benitoite.Release.Refinement.StandardModel
noncomputable section

/-- 名前 `b` のIO・終了の応答の契約。`io_typed`・`io_kind`・`io_exists` と
`TargetAgreement.io_target` の欄を一つの名前へ制限したもの。 -/
def IORowOn (P : Program) (B : Builtins) (b : PrimName) : Prop :=
  ∀ Ψ sg ts es rs ws a e, B.sig b = some sg →
    BuiltinArgs P B Ψ b sg ts es rs ws a e →
    (∀ out obs, B.ioResponse b ts es ws out obs →
      Outcome.Typed P B Ψ out a ∧ AdequateResult ws out ∧
      ((sg.kind = .io ∧ ∀ n, out ≠ .exit n) ∨ (sg.kind = .exit ∧ ∀ v, out ≠ .val v)) ∧
      Scope.Signature.ShapeTargets Val.target? (sg.shapeAt ws) ws obs) ∧
    ∃ out obs, B.ioResponse b ts es ws out obs

/-- 合成表の名前 `b` のIO・終了の応答の契約。 -/
abbrev IORow (P : Program) (b : PrimName) : Prop := IORowOn P (builtins P) b

private theorem io_row_of {B : Builtins} [RowLookup B] {row : Primitive} {ts es ws out obs}
    (h : B.ioResponse row.name ts es ws out obs) :
    row.provider.ioResponse row.name ts es ws out obs :=
  (RowLookup.io row ts es ws out obs).mp h

private theorem io_row_to {B : Builtins} [RowLookup B] {row : Primitive} {ts es ws out obs}
    (h : row.provider.ioResponse row.name ts es ws out obs) :
    B.ioResponse row.name ts es ws out obs :=
  (RowLookup.io row ts es ws out obs).mpr h

private theorem valKind_eq {B : Builtins} [RowLookup B] (o : OpaqueName) :
    B.valKind o = signatureBase.valKind o := by rw [RowLookup.valKind (B := B)]

private theorem valContent_eq {B : Builtins} [RowLookup B] (o : OpaqueName) :
    B.valContent o = signatureBase.valContent o := by rw [RowLookup.valContent (B := B)]

/-- 範囲付きのファイルの六行とHttp.sendInの行。応答の関係は出典のモデルの同じ範囲付きIOの関係である。 -/
theorem IORow.scoped {P : Program} {B : Builtins} [env : RowEnv P B] (row : Primitive) (op : ScopedIOResponse.Operation)
    (hname : row.name = op.name) (hsig : row.signatureWith B.sat = op.signature)
    (hprovider : ∀ ts es ws out obs, row.provider.ioResponse op.name ts es ws out obs ↔
      ScopedIOResponse.ioResponse op.name ts es ws out obs) :
    IORowOn P B row.name := by
  intro Ψ sg ts es rs ws a e lookup args
  cases Option.some.inj (lookup.symm.trans (RowLookup.sig row))
  rw [hname, hsig] at args
  have kind : op.signature.kind = .io ∨ op.signature.kind = .exit := by cases op <;> exact Or.inl rfl
  have response := ScopedIOResponse.response env.http.file op.lookup kind (valKind_eq _) (valKind_eq _)
    (valContent_eq _) ⟨valKind_eq _, valContent_eq _⟩ (fun _ => ScopedIOResponse.hasResponse_of_http env.http)
    ⟨valKind_eq _, valContent_eq _⟩ args
  rw [hsig]
  refine ⟨fun out obs h => ?_, ?_⟩
  · have hr := (hprovider ts es ws out obs).mp (hname ▸ io_row_of h)
    obtain ⟨typed, adequate, nonexit, targets⟩ := response.1 out obs hr
    exact ⟨typed, adequate, Or.inl ⟨by cases op <;> rfl, nonexit⟩, targets⟩
  · obtain ⟨out, obs, hr⟩ := response.2
    exact ⟨out, obs, io_row_to (hname ▸ (hprovider ts es ws out obs).mpr hr)⟩

private theorem targets_scoped (op : ScopedIOResponse.Operation) (send : op ≠ .send)
    (ts es ws out obs) :
    ModelTargets.ioResponse op.name ts es ws out obs ↔ ScopedIOResponse.ioResponse op.name ts es ws out obs := by
  constructor
  · rintro (⟨op', _, hn, hr⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩)
    · exact hn ▸ hr
    all_goals cases op <;> simp [ScopedIOResponse.Operation.name] at hn
  · intro hr
    exact Or.inl ⟨op, send, rfl, hr⟩

private theorem http_scoped (ts es ws out obs) :
    ModelHttp.ioResponse ScopedIOResponse.Operation.send.name ts es ws out obs ↔
      ScopedIOResponse.ioResponse ScopedIOResponse.Operation.send.name ts es ws out obs :=
  ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩

/-- 範囲を持たない出力・終了・読取りの署名では、型付きの結果は署名の結果の型である。 -/
private theorem legacy_result {P B Ψ b sg ts es rs ws a e}
    (form : sg = ModelTargets.printSig ∨ sg = ModelTargets.exitSig ∨ sg = ModelTargets.readTextSig)
    (args : BuiltinArgs P B Ψ b sg ts es rs ws a e) : a = sg.ret := by
  have nt : sg.tparams = [] := by rcases form with rfl | rfl | rfl <;> rfl
  have ne : sg.neffs = 0 := by rcases form with rfl | rfl | rfl <;> rfl
  have nr : sg.rkinds = [] := by rcases form with rfl | rfl | rfl <;> rfl
  have ts0 : ts = [] := List.length_eq_zero_iff.mp (args.admissible.typeCount.trans (by rw [nt]; rfl))
  have es0 : es = [] := List.length_eq_zero_iff.mp (args.admissible.rowCount.trans ne)
  have rs0 : rs = [] := List.length_eq_zero_iff.mp (args.ranges.1.trans (by rw [nr]; rfl))
  subst ts; subst es; subst rs
  have instantiated : instantiatedTel (Tel.instR [] sg.tel) [] [] =
      Ty.toTel sg.names sg.params sg.ret sg.eff := by
    have atoms (l : EffName) : mapRangeAtoms (rangeAt 0 [])
        (fun a => decide (a = .name l .top)) = (fun a => decide (a = .name l .top)) := by
      funext a
      simp [mapRangeAtoms,mapAtomRanges,mapIx,rangeAt,eq_comm]
    rcases form with rfl | rfl | rfl
    all_goals simp [ModelTargets.printSig,ModelTargets.exitSig,ModelTargets.readTextSig,
      ScopeSignatures.unscopedIO,PrimSig.tel,signatureTel,
      instantiatedTel,Tel.instR,Tel.substRAt,Tel.mapRanges,Tel.rawMapRanges,
      Ty.rawMapRanges,Eff.rawMapRanges,Tel.bind,Tel.rawBind,Ty.rawBind,Eff.rawBind,
      Tel.norm,Ty.norm,Ty.normTys,Ty.toTel,Ty.shiftV,Eff.shiftV,Eff.norm,Eff.single,
      typeEnvAt,SubstEnv.up,substAtoms_nil,instAtoms_nil,rowFails,mapIx,RangeIx.inst,
      atoms]
  have names : NamesWF sg.names sg.params := by
    rcases form with rfl | rfl | rfl <;>
      simp [ModelTargets.printSig,ModelTargets.exitSig,ModelTargets.readTextSig,ScopeSignatures.unscopedIO,NamesWF]
  have normalized : sg.ret.norm = sg.ret := by rcases form with rfl | rfl | rfl <;> rfl
  have values := args.arguments
  rw [instantiated] at values
  exact args.result.2.symm.trans ((values.toTelValues names).2.1.trans normalized)

private theorem read_safe {P B Ψ out ws} (hp : ScopeDeclarations.HasFile P)
    (kind : B.valKind "IOError" = none) (content : B.valContent "IOError" = none)
    (h : ScopedIOResponse.Reply .text out) :
    Outcome.Typed P B Ψ out ModelTargets.readTextSig.ret ∧ AdequateResult ws out ∧
      ∀ n, out ≠ .exit n := by
  have ha : Ty.Annotation P [] [] (.base .string) := ⟨trivial,trivial,trivial⟩
  have he := (ScopeDelta.checked_annotation (P := P) "IOError" (.absolute .top) ⟨trivial,trivial⟩).1
  have oa : Ordinary (Ty.base .string) := by intro b c d h; cases h
  have oe : Ordinary (Ty.opaque "IOError" .top) := by intro b c d h; cases h
  cases h with
  | ok payload =>
    cases payload with
    | text text =>
      have safe := ScopeDelta.result_safe (B := B) (Ψ := Ψ) (ws := ws) hp true ha he trivial trivial
        rfl rfl oa oe (v := .const (.string text)) (.V_Const trivial) trivial (by intro σ _ _; trivial)
      exact ⟨safe.1,safe.2.1,safe.2.2.2⟩
  | error id =>
    have safe := ScopeDelta.result_safe (B := B) (Ψ := Ψ) (ws := ws) hp false ha he trivial trivial
      rfl rfl oa oe (v := .const (.opaque "IOError" id)) (.V_Const ⟨kind,content⟩) trivial (by intro σ _ _; trivial)
    exact ⟨safe.1,safe.2.1,safe.2.2.2⟩
  | err reason => exact ⟨trivial,by intro σ _ _; trivial,by intro n; simp⟩

private theorem readObs_kind (ws : List Val) :
    ∀ t ∈ ModelTargets.readObs ws, t.kind = .path := by
  intro t ht
  unfold ModelTargets.readObs at ht
  split at ht
  · split at ht
    · simp only [List.mem_singleton] at ht
      subst t
      rfl
    · cases ht
  · cases ht

/-- Topの対象の読取りの行。応答はModelTargetsのモデルの同じ関係（文字列か誤りの結果、解析できた
パスの観測）である。 -/
theorem IORow.readText {P : Program} {B : Builtins} [env : RowEnv P B] : IORowOn P B Primitive.p160.name := by
  intro Ψ sg ts es rs ws a e lookup args
  cases Option.some.inj (lookup.symm.trans (RowLookup.sig Primitive.p160))
  have result := legacy_result (Or.inr (Or.inr rfl)) args
  refine ⟨fun out obs h => ?_,
    ⟨_, ModelTargets.readObs ws, io_row_to (Or.inr (Or.inr (Or.inr ⟨rfl, .error 0, rfl⟩)))⟩⟩
  rcases io_row_of h with ⟨op, _, hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨_, reply, rfl⟩
  · cases op <;> exact absurd hn (by decide)
  · exact absurd hn (by decide)
  · exact absurd hn (by decide)
  · rw [result]
    obtain ⟨typed, adequate, nonexit⟩ := read_safe (B := B) (Ψ := Ψ) (ws := ws) env.http.file (valKind_eq _) (valContent_eq _) reply
    refine ⟨typed, adequate, Or.inl ⟨rfl, nonexit⟩, readObs_kind ws⟩

/-- 合成表のIO の全8行（範囲付きのファイル六行・Http.sendIn・File.readText）。 -/
def Primitive.io : Primitive → Bool
  | .p157 | .p158 | .p159 | .p160 | .p161 | .p162 | .p163 | .p187 => true
  | _ => false

/-- IO の全8行の全BuiltinArgsと全応答は、合成表の同じIO応答の関係で型付き・適格で、対象の
条件を満たし、応答が少なくとも一つある。 -/
theorem io_rows_of {P : Program} {B : Builtins} [RowEnv P B] (row : Primitive)
    (io : row.io = true) : IORowOn P B row.name := by
  cases row
  case p157 => exact IORow.scoped .p157 .appendBytes rfl rfl (targets_scoped _ (by decide))
  case p158 => exact IORow.scoped .p158 .appendText rfl rfl (targets_scoped _ (by decide))
  case p159 => exact IORow.scoped .p159 .readBytes rfl rfl (targets_scoped _ (by decide))
  case p160 => exact IORow.readText
  case p161 => exact IORow.scoped .p161 .readText rfl rfl (targets_scoped _ (by decide))
  case p162 => exact IORow.scoped .p162 .writeBytes rfl rfl (targets_scoped _ (by decide))
  case p163 => exact IORow.scoped .p163 .writeText rfl rfl (targets_scoped _ (by decide))
  case p187 => exact IORow.scoped .p187 .send rfl rfl http_scoped
  all_goals cases io

theorem io_rows (externals : List (ExternalKey × ExternalDecl)) (row : Primitive)
    (io : row.io = true) : IORow (program externals) row.name :=
  io_rows_of row io

/-! ## 範囲付きのパスと要求の六つの純粋な行と内部の %List.getFront・List.getFront -/

/-- 範囲付きのパスと要求の検査・値の取り出し・明示の拡大の行。δは同じScopeResponseのδである。 -/
theorem PureRow.scope {P : Program} {B : Builtins} [env : RowEnv P B] (row : Primitive) (sg : PrimSig)
    (hentry : ScopeSignatures.entries.lookup row.name = some sg) (hsig : row.signatureWith B.sat = sg)
    (kind : sg.kind = .pure)
    (hprovider : row.provider.delta = ScopeResponse.delta)
    (hrow : row.readsKeys = false := by decide) :
    PureRowOn P B row.name := by
  refine PureRow.of_row (hrow := hrow) row (fun Ψ ts es rs ws a e args => ?_)
  rw [hsig] at args
  have ha : B.admitsR = signatureBase.admitsR := RowLookup.admitsR
  obtain ⟨out, delta, nonexit, typed, adequate, _⟩ := ScopeResponse.response env.http
    hentry kind (valKind_eq _) (valContent_eq _) (valKind_eq _) (valContent_eq _)
    (fun _ _ h => ScopeResponse.widen_admitted (Or.inl rfl) (by rw [ha] at h; exact h))
    (fun _ _ h => ScopeResponse.widen_admitted (Or.inr rfl) (by rw [ha] at h; exact h)) args
  rw [hprovider]
  exact ⟨out, delta, typed, adequate, nonexit⟩

/-- 安全な入口の本体が呼ぶ内部の列の前からの取得の行。δは同じ %List.getFront のδである。 -/
theorem PureRow.front {P : Program} {B : Builtins} [RowLookup B] : PureRowOn P B Primitive.p377.name :=
  PureRow.of_response (hrow := by decide) .p377 (delta := StandardSafe.frontDelta) rfl rfl (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ _ args => StandardSafe.front_response args)

/-- 標準ライブラリ本体が使う登録からも、同じ取得の応答を得る。 -/
theorem PureRow.namedFront {P : Program} {B : Builtins} [RowLookup B] : PureRowOn P B Primitive.p460.name :=
  PureRow.of_response (hrow := by decide) .p460 (delta := StandardSafe.namedFrontBuiltins.delta) rfl rfl
    (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ _ args => StandardSafe.front_response_at args)

/-- 標準のソースが宣言する非公開の `List.getFront` の行。署名とδは %List.getFront と同じである。 -/
theorem PureRow.frontSource {P : Program} {B : Builtins} [RowLookup B] :
    PureRowOn P B Primitive.p460.name :=
  PureRow.namedFront

/-- 純粋な所属・文字集合・Float 分類の行。 -/
theorem PureRow.predicate {P B} [RowLookup B] (row : Primitive) (api : PredicateResponse.API)
    (hn : row.name = api.name) (hs : row.signatureWith B.sat = api.signature)
    (hd : row.provider.delta = api.delta) (hk : row.readsKeys = false := by decide) :
    PureRowOn P B row.name := by
  refine PureRow.of_response (hrow := hk) row hn hs (fun _ _ _ _ => by rw [hd]) ?_
  intro Ψ ts es rs ws a e args
  exact PredicateResponse.response api args

/-- 一般の検査は、同じプログラムの誤りの宣言で Result の両側を型付ける。 -/
theorem PureRow.check {P B} [env : RowEnv P B] : PureRowOn P B Primitive.p392.name :=
  PureRow.of_response (hrow := by decide) .p392 rfl rfl (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ _ args => RefinementCheck.response env.check checkExpectedText args)

/-- 範囲付きの純粋な行、前からの取得、純粋な判定と一般の検査。 -/
def Primitive.scopePure : Primitive → Bool
  | .p459 | .p185 | .p186 | .p188 | .p281 | .p282 | .p283 | .p377 | .p460 | .p378 | .p379 | .p380 | .p381 | .p382 | .p383 | .p384 | .p385 | .p386 | .p387 | .p388 | .p389 | .p390 | .p391 | .p392 => true
  | _ => false

theorem scope_rows_of {P : Program} {B : Builtins} [RowEnv P B] (row : Primitive)
    (pure : row.scopePure = true) : PureRowOn P B row.name := by
  cases row
  case p185 => exact PureRow.scope .p185 _ rfl rfl rfl rfl
  case p186 => exact PureRow.scope .p186 _ rfl rfl rfl rfl
  case p188 => exact PureRow.scope .p188 _ rfl rfl rfl rfl
  case p459 => exact PureRow.scope .p459 _ rfl rfl rfl rfl
  case p281 => exact PureRow.scope .p281 _ rfl rfl rfl rfl
  case p282 => exact PureRow.scope .p282 _ rfl rfl rfl rfl
  case p283 => exact PureRow.scope .p283 _ rfl rfl rfl rfl
  case p377 => exact PureRow.front
  case p460 => exact PureRow.namedFront
  case p378 => exact PureRow.predicate .p378 (.path) rfl rfl rfl
  case p379 => exact PureRow.predicate .p379 (.host) rfl rfl rfl
  case p380 => exact PureRow.predicate .p380 (.characters) rfl rfl rfl
  case p381 => exact PureRow.predicate .p381 (.floating .binary64 .finite) rfl rfl rfl
  case p382 => exact PureRow.predicate .p382 (.floating .binary64 .infinite) rfl rfl rfl
  case p383 => exact PureRow.predicate .p383 (.floating .binary64 .positiveInfinity) rfl rfl rfl
  case p384 => exact PureRow.predicate .p384 (.floating .binary64 .negativeInfinity) rfl rfl rfl
  case p385 => exact PureRow.predicate .p385 (.floating .binary64 .positiveZero) rfl rfl rfl
  case p386 => exact PureRow.predicate .p386 (.floating .binary64 .negativeZero) rfl rfl rfl
  case p387 => exact PureRow.predicate .p387 (.floating .binary32 .finite) rfl rfl rfl
  case p388 => exact PureRow.predicate .p388 (.floating .binary32 .positiveInfinity) rfl rfl rfl
  case p389 => exact PureRow.predicate .p389 (.floating .binary32 .negativeInfinity) rfl rfl rfl
  case p390 => exact PureRow.predicate .p390 (.floating .binary32 .positiveZero) rfl rfl rfl
  case p391 => exact PureRow.predicate .p391 (.floating .binary32 .negativeZero) rfl rfl rfl
  case p392 => exact PureRow.check
  all_goals cases pure

theorem scope_rows (externals : List (ExternalKey × ExternalDecl)) (row : Primitive)
    (pure : row.scopePure = true) : PureRow (program externals) row.name :=
  scope_rows_of row pure

end
end Benitoite.Release.Refinement.StandardModel
