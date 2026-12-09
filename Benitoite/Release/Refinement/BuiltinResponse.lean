import Benitoite.Release.Refinement.NormalizedApplication
import Benitoite.Release.Refinement.TelTyping
import Benitoite.Release.Refinement.ExternalResponse
import Benitoite.Release.Refinement.Adequate
import Benitoite.Release.Refinement.RangeResponse

/-! # 組込み応答の型付き入力と保持値の適格性 -/
namespace Benitoite.Release.Refinement

/-- 資源表はストアと独立である。保持する要求は閉じた値で、どの有効な起点でも使える。 -/
def ResourceEntry.WellFormed (P : Program) (B : Builtins) (id : Nat) (entry : ResourceEntry) : Prop :=
  entry.issued = .opaque entry.contents.kind.opaqueName id ∧
  B.isResource entry.contents.kind.opaqueName = true ∧ ConstOK B entry.issued ∧
  match entry.contents with
  | .reader | .writer none => True
  | .writer (some failure) => ConstOK B (.opaque "IOError" failure.errorId)
  | .listener port => 0 < port.toNat
  | .exchange request _ =>
      HasTypeV P B StoreTy.empty [] [] [] request (.data "Benitoite.Network.Http.Request" []) ∧
      request.Ground ∧ request.RangesScoped 0 ∧ (∀ σ, σ.Valid → request.Adequate σ)

/-- 表は有限で、解放済みも含めた各行の発行値と内容が整形式である。 -/
def ResourceWF (P : Program) (B : Builtins) (resources : ResourceState) : Prop :=
  (∃ bound, ∀ id, bound ≤ id → resources id = none) ∧
  ∀ id entry, resources id = some entry → entry.WellFormed P B id

/-- 開始時の空資源表はどの宣言・組込み表の下でも整形式である。 -/
theorem ResourceWF.empty (P : Program) (B : Builtins) : ResourceWF P B ResourceState.empty := by
  refine ⟨⟨0, fun _ _ => rfl⟩, ?_⟩
  intro id entry h
  cases h

/-- 遷移が更新する一行。ほかの鍵は元の表を引く。 -/
def ResourceState.set (R : ResourceState) (id : Nat) (entry : ResourceEntry) : ResourceState :=
  fun key => if key = id then some entry else R key

/-- 値の型名、表の鍵、行の種別を照合する。開閉は呼出しごとの条件で確かめる。 -/
def ResourceState.EntryFor (R : ResourceState) (kind : ResourceKind) (v : Val)
    (id : Nat) (entry : ResourceEntry) : Prop :=
  v = .const (.opaque kind.opaqueName id) ∧ R id = some entry ∧ entry.contents.kind = kind

private def ResourceState.OpenEntry (R : ResourceState) (kind : ResourceKind)
    (vs : List Val) (id : Nat) (entry : ResourceEntry) : Prop :=
  ∃ v, vs[0]? = some v ∧ R.EntryFor kind v id entry ∧ entry.status = .open

/-- 発行済みの開いた行に対する解放の結果。Writer は先行書込失敗の理由を返す。 -/
private def ResourceContents.CloseError (contents : ResourceContents) (error : Option ErrKind) : Prop :=
  match contents with
  | .reader => error = none
  | .writer (some failure) => error = some failure.reason
  | .writer none | .listener _ | .exchange _ _ => error = none ∨ ∃ reason, error = some reason

/-- 明示 close と自動解放が共有する開閉の関係。既解放の行を含めて発行の記録を保つ。 -/
inductive ResourceState.Close (R : ResourceState) (kind : ResourceKind) (v : Val) :
    ReleaseOutcome → ResourceState → Prop
  | opened {id entry error} :
      R.EntryFor kind v id entry → entry.status = .open → entry.contents.CloseError error →
      Close R kind v (.released error) (R.set id { entry with status := .closed })
  | closed {id entry} :
      R.EntryFor kind v id entry → entry.status = .closed →
      Close R kind v .alreadyClosed R
  | invalid {error} :
      (∀ id entry, ¬ R.EntryFor kind v id entry) →
      Close R kind v (.invalid error) R

/-- 自動解放の事象は、そこで解放を始めた場合に一件である。 -/
def ReleaseOutcome.event (v : Val) : ReleaseOutcome → Option Event
  | .released error => some (.release v error)
  | .alreadyClosed | .invalid _ => none

/-- 資源表を読む普通の関数。 -/
inductive ResourceFunction where
  | close (kind : ResourceKind)
  | request

/-- 明示 close の応答は再呼出しや停止でも一件を観測する。 -/
def ResourceFunction.event (fn : ResourceFunction) (v : Val) (error : Option ErrKind) : Option Event :=
  match fn with
  | .close _ => some (.release v error)
  | .request => none

/-- 資源を使う IO を、資源表に対する操作で分類する。 -/
inductive ResourceIO where
  | openReader | readReader | openWriter | writeWriter | listen | listenerPort | accept | respond

inductive ResourceOperation where
  | io (op : ResourceIO)
  | call (fn : ResourceFunction)

/-- 静的な分類と実行時の応答契約が読む資源関連の正規鍵。 -/
def ResourceOperation.entries : List (PrimName × ResourceOperation) :=
  [("File.openReader", .io .openReader), ("File.readLine", .io .readReader),
   ("File.closeReader", .call (.close .reader)), ("File.readChunk", .io .readReader),
   ("File.openWriter", .io .openWriter), ("File.write", .io .writeWriter),
   ("File.writeLine", .io .writeWriter), ("File.writeChunk", .io .writeWriter),
   ("File.closeWriter", .call (.close .writer)), ("Http.listen", .io .listen),
   ("Http.listenerPort", .io .listenerPort), ("Http.accept", .io .accept),
   ("Http.respond", .io .respond), ("Network.Http.requestOf", .call .request),
   ("Network.Http.closeListener", .call (.close .listener)),
   ("Network.Http.closeExchange", .call (.close .exchange))]

def ResourceOperation.lookup (name : PrimName) : Option ResourceOperation :=
  ResourceOperation.entries.lookup name

private def Outcome.Stops (out : Outcome) : Prop := ∃ error, out = .err error

private def Outcome.ResultError (out : Outcome) : Prop :=
  ∃ ts v, out = .val (.con "Result.Error" ts [v])

private def Outcome.CloseValue (out : Outcome) (error : Option ErrKind) : Prop :=
  match error with
  | none => ∃ ts, out = .val (.con "Result.Ok" ts [.const .unit])
  | some _ => out.ResultError

/-- 対応する成功値が指す未発行の ID を一つだけ登録する。失敗時は表を保持する。 -/
private def ResourceState.Creation (R : ResourceState) (kind : ResourceKind)
    (contents : ResourceContents → Prop) (out : Outcome) (R' : ResourceState) : Prop :=
  (∃ id data ts, R id = none ∧ data.kind = kind ∧ contents data ∧
    out = .val (.con "Result.Ok" ts [.const (.opaque kind.opaqueName id)]) ∧
    R' = R.set id ⟨.opaque kind.opaqueName id, .open, data⟩) ∨
  ((out.ResultError ∨ out.Stops) ∧ R' = R)

private def ResourceState.InvalidUse (R : ResourceState) (kind : ResourceKind)
    (ws : List Val) (out : Outcome) (R' : ResourceState) : Prop :=
  (∀ id entry, ¬ R.OpenEntry kind ws id entry) ∧ out.Stops ∧ R' = R

/-- 普通の資源関数の実行区分。解放する資源の種別は正規鍵で定まる。 -/
def ResourceFunction.kind : ResourceFunction → PrimKind
  | .close _ => .resourceClose
  | .request => .resourceRequest

/-- 普通の資源関数の応答が、操作した資源と観測する解放結果に対応する条件。 -/
def ResourceFunction.Response (fn : ResourceFunction) (ws : List Val)
    (R : ResourceState) (out : Outcome) (relErr : Option ErrKind) (R' : ResourceState) : Prop :=
  match fn with
  | .close kind =>
      ∃ v result, ws = [v] ∧ R.Close kind v result R' ∧
        match result with
        | .released error => relErr = error ∧ (out.CloseValue error ∨ out.Stops)
        | .alreadyClosed => relErr = none ∧ (out.CloseValue none ∨ out.Stops)
        | .invalid error => relErr = some error ∧ out = .err error
  | .request =>
      relErr = none ∧ R' = R ∧
        ((∃ id entry request phase, R.OpenEntry .exchange ws id entry ∧
          entry.contents = .exchange request phase ∧ out = .val request) ∨
          R.InvalidUse .exchange ws out R')

/-- 明示 close は引数を一つ取り、値または実行時エラーを返す。 -/
theorem ResourceFunction.Response.close_args {kind ws R out err R'}
    (h : (ResourceFunction.close kind).Response ws R out err R') :
    ∃ arg, ws = [arg] ∧ ∀ n, out ≠ .exit n := by
  obtain ⟨arg, result, same, _, resultOk⟩ := h
  refine ⟨arg, same, ?_⟩
  intro n hn
  subst out
  cases result with
  | released error =>
    cases error <;> simp [Outcome.CloseValue, Outcome.ResultError, Outcome.Stops] at resultOk
  | alreadyClosed => simp [Outcome.CloseValue, Outcome.Stops] at resultOk
  | invalid error => simp at resultOk

/-- 明示 close の結果は、`Result.Ok(())`、一つの値を持つ `Result.Error`、実行時エラーのどれかである。 -/
theorem ResourceFunction.Response.close_outcome {kind ws R out err R'}
    (h : (ResourceFunction.close kind).Response ws R out err R') :
    (∃ ts, out = .val (.con "Result.Ok" ts [.const .unit])) ∨
      (∃ ts v, out = .val (.con "Result.Error" ts [v])) ∨ ∃ r, out = .err r := by
  obtain ⟨_, result, _, _, resultOk⟩ := h
  have value : ∀ {error : Option ErrKind}, out.CloseValue error ∨ out.Stops →
      (∃ ts, out = .val (.con "Result.Ok" ts [.const .unit])) ∨
        (∃ ts v, out = .val (.con "Result.Error" ts [v])) ∨ ∃ r, out = .err r := by
    intro error shaped
    rcases shaped with closed | ⟨r, rfl⟩
    · cases error with
      | none => exact .inl closed
      | some _ => exact .inr (.inl closed)
    · exact .inr (.inr ⟨r, rfl⟩)
  cases result with
  | released error => exact value resultOk.2
  | alreadyClosed => exact value resultOk.2
  | invalid error => exact .inr (.inr ⟨error, resultOk.2⟩)

/-- 要求取得の正常な結果は、資源表の開いた Exchange の行が保持する要求である。 -/
theorem ResourceFunction.Response.request_outcome {ws R out err R'}
    (h : ResourceFunction.request.Response ws R out err R') :
    (∃ id entry request phase, R id = some entry ∧ entry.contents = .exchange request phase ∧
      out = .val request) ∨ ∃ r, out = .err r := by
  obtain ⟨_, _, result⟩ := h
  rcases result with ⟨id, entry, request, phase, ⟨_, _, ⟨_, found, _⟩, _⟩, contents, rfl⟩ | ⟨_, ⟨r, rfl⟩, _⟩
  · exact .inl ⟨id, entry, request, phase, found, contents, rfl⟩
  · exact .inr ⟨r, rfl⟩

/-- 要求取得は解放の結果を持たず、資源表を保ち、値または実行時エラーを返す。 -/
theorem ResourceFunction.Response.request_result {ws R out err R'}
    (h : ResourceFunction.request.Response ws R out err R') :
    err = none ∧ R' = R ∧ ∀ n, out ≠ .exit n := by
  obtain ⟨noneErr, same, result⟩ := h
  refine ⟨noneErr, same, ?_⟩
  intro n hn
  subst out
  rcases result with ⟨_, _, _, _, _, _, result⟩ | ⟨_, result, _⟩
  · cases result
  · simp [Outcome.Stops] at result

private def ResourceState.WriterResponse (R : ResourceState) (ws : List Val)
    (out : Outcome) (R' : ResourceState) : Prop :=
  R.InvalidUse .writer ws out R' ∨
    ∃ id entry failure, R.OpenEntry .writer ws id entry ∧ entry.contents = .writer failure ∧
      match failure with
      | some previous =>
          R' = R ∧ ((∃ ts, out = .val (.con "Result.Error" ts [.const (.opaque "IOError" previous.errorId)])) ∨
            out.Stops)
      | none =>
          (R' = R ∧ (out.CloseValue none ∨ out.Stops)) ∨
          (∃ saved, R' = R.set id { entry with contents := .writer (some saved) } ∧
            ((∃ ts, out = .val (.con "Result.Error" ts [.const (.opaque "IOError" saved.errorId)])) ∨
              out.Stops))

/-- IO の応答ごとに、書き換えられる行と、読み出す結果を定める。 -/
def ResourceIO.Response (op : ResourceIO) (ws : List Val)
    (R : ResourceState) (out : Outcome) (R' : ResourceState) : Prop :=
  match op with
  | .openReader => R.Creation .reader (· = .reader) out R'
  | .readReader =>
      R' = R ∧ ((∃ id entry, R.OpenEntry .reader ws id entry) ∨ out.Stops)
  | .openWriter => R.Creation .writer (· = .writer none) out R'
  | .writeWriter => R.WriterResponse ws out R'
  | .listen => R.Creation .listener (fun data => ∃ port, data = .listener port) out R'
  | .listenerPort =>
      R' = R ∧ (R.InvalidUse .listener ws out R' ∨
        ∃ id entry port n, R.OpenEntry .listener ws id entry ∧ entry.contents = .listener port ∧
          out = .val (.const (.integer n)) ∧ n.toInt = Int.ofNat port.toNat)
  | .accept =>
      R.InvalidUse .listener ws out R' ∨
        ((∃ id entry, R.OpenEntry .listener ws id entry) ∧
          R.Creation .exchange (fun data => ∃ req, data = .exchange req .awaitingResponse) out R')
  | .respond =>
      (out.Stops ∧ R' = R) ∨
        ∃ id entry req, R.OpenEntry .exchange ws id entry ∧
          entry.contents = .exchange req .awaitingResponse ∧
          R' = R.set id { entry with contents := .exchange req .responded } ∧
          (out.CloseValue none ∨ out.ResultError ∨ out.Stops)

/-- 自動解放では Exchange の解放失敗を停止にしない。 -/
private def ReleaseOutcome.automatic (kind : ResourceKind) (out : ReleaseOutcome) : ReleaseOutcome :=
  match kind, out with
  | .exchange, .released _ => .released none
  | _, out => out

/-- 四資源の解放と、従前の資源の状態を保持する解放。 -/
def Builtins.AutomaticRelease (B : Builtins) (o : OpaqueName) (v : Val) (R : ResourceState)
    (out : ReleaseOutcome) (R' : ResourceState) : Prop :=
  (∃ (kind : ResourceKind) (result : ReleaseOutcome), o = kind.opaqueName ∧
    R.Close kind v result R' ∧ out = result.automatic kind) ∨
  ((∀ kind : ResourceKind, o ≠ kind.opaqueName) ∧ R' = R ∧
    ∃ error, out = .released error ∧ B.releaseResponse v error)

structure BuiltinArgs (P : Program) (B : Builtins) (Ψ : StoreTy) (b : PrimName) (sg : PrimSig)
    (ts : List Ty) (es : List Eff) (rs : List RangeExpr) (ws : List Val) (a : Ty) (e : Eff) : Prop where
  admissible : PrimitiveAdmissible [] 0 sg Qempty ts es
  ranges : B.RangeAdmissible b sg rs
  signature : SignatureInstance P [] [] (Tel.instR rs sg.tel) (sg.tparams.map TParamDecl.kind) ts es
  arguments : HasTypeTelArgsQ P B Ψ Qempty [] [] [] ws
    (instantiatedTel (Tel.instR rs sg.tel) ts es) a e
  ground : ∀ w ∈ ws, w.Ground
  types : ∀ t ∈ ts, t.WF 0 0 0 ∧ t.Canonical
  rows : ∀ e ∈ es, Eff.WF 0 0 0 e ∧ e.Canonical
  result : a.WF 0 0 0 ∧ a.Canonical
  effect : Eff.WF 0 0 0 e ∧ e.Canonical

/-- 終端の効果も、その注釈から範囲の整形式を取り出せる。 -/
theorem HasTypeTelArgsQ.effect_wf {P B Ψ Q C Γ Φ ws t a e}
    (h : HasTypeTelArgsQ P B Ψ Q C Γ Φ ws t a e) : e.WF 0 C.length Γ.length := by
  match h with
  | .done ha => exact ha.wf.2.1
  | .param _ _ hs => exact hs.effect_wf

/-- 生の組込み値の導出から、遷移が読む正規化した引数の契約を作る。 -/
theorem BuiltinArgs.normalized {P B Ψ b sg ts es rs ws a e}
    (ha : PrimitiveAdmissible [] 0 sg Qempty ts es)
    (hr : B.RangeAdmissible b sg rs)
    (hs : SignatureInstance P [] [] (Tel.instR rs sg.tel) (sg.tparams.map TParamDecl.kind) ts es)
    (hw : HasTypeTelArgsQ P B Ψ Qempty [] [] [] ws (instantiatedTel (Tel.instR rs sg.tel) ts es) a e)
    (hg : ∀ w ∈ ws, w.Ground) :
    BuiltinArgs P B Ψ b sg (Ty.normTys ts) (es.map Eff.norm) rs ws a e := by
  have hn := hw.normal (Tel.norm_idem _)
  refine ⟨ha.norm,hr,hs.norm_images,?_,hg,?_,?_,⟨hw.resultAnnotation.wf,hn.1⟩,⟨hw.effect_wf,hn.2⟩⟩
  · rw [instantiatedTel_norm_images]; exact hw
  · intro t ht
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (by simpa only [Ty.normTys_eq_map] using ht)
    exact ⟨Ty.wf_norm (ha.typeScope u hu).1,Ty.norm_idem _⟩
  · intro e he
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
    exact ⟨Eff.wf_norm (ha.rowScope f hf),Eff.norm_idem _⟩

structure Builtins.ResponseAssumptions (P : Program) (B : Builtins) : Prop where
  delta_typed : ∀ Ψ b sg ts es rs ws a e,
    B.sig b = some sg → sg.kind = .pure → BuiltinArgs P B Ψ b sg ts es rs ws a e →
    ∃ out, B.delta b ts es rs ws = some out ∧ (∀ n, out ≠ .exit n) ∧
      Outcome.Typed P B Ψ out a ∧ AdequateResult ws out
  io_typed : ∀ Ψ b sg ts es rs ws a e out obs,
    B.sig b = some sg → (sg.kind = .io ∨ sg.kind = .exit) →
    BuiltinArgs P B Ψ b sg ts es rs ws a e → B.ioResponse b ts es ws out obs →
    Outcome.Typed P B Ψ out a ∧ AdequateResult ws out
  io_kind : ∀ Ψ b sg ts es rs ws a e out obs,
    B.sig b = some sg → BuiltinArgs P B Ψ b sg ts es rs ws a e →
    B.ioResponse b ts es ws out obs →
    (sg.kind = .io ∧ ∀ n, out ≠ .exit n) ∨ (sg.kind = .exit ∧ ∀ v, out ≠ .val v)
  io_exists : ∀ Ψ b sg ts es rs ws a e,
    B.sig b = some sg → (sg.kind = .io ∨ sg.kind = .exit) →
    BuiltinArgs P B Ψ b sg ts es rs ws a e →
    ∃ out obs, B.ioResponse b ts es ws out obs

/-- 型付きの入力から生じた同じ正常応答だけに要求する、実行用の値の範囲閉性。 -/
structure Builtins.NormalRangeAssumptions (P : Program) (B : Builtins) : Prop where
  delta_ranges : ∀ Ψ b sg ts es rs ws a e v,
    B.sig b = some sg → sg.kind = .pure → BuiltinArgs P B Ψ b sg ts es rs ws a e →
    Val.RangesScopedList 0 ws → B.delta b ts es rs ws = some (.val v) → v.RangesScoped 0
  io_ranges : ∀ Ψ b sg ts es rs ws a e v obs,
    B.sig b = some sg → sg.kind = .io → BuiltinArgs P B Ψ b sg ts es rs ws a e →
    Val.RangesScopedList 0 ws → B.ioResponse b ts es ws (.val v) obs → v.RangesScoped 0

def PrimSig.shapeAt (sg : PrimSig) (ws : List Val) : Scope.Signature.IOShape :=
  match sg.shape with
  | .single k p => if ((ws[p]?).bind Val.target?).isSome then .single k p else .topTargeted k
  | shape => shape

structure Builtins.TargetAgreement (P : Program) (B : Builtins) : Prop where
  io_target : ∀ Ψ b sg ts es rs ws a e out obs,
    B.sig b = some sg → (sg.kind = .io ∨ sg.kind = .exit) →
    BuiltinArgs P B Ψ b sg ts es rs ws a e → B.ioResponse b ts es ws out obs →
    Scope.Signature.ShapeTargets Val.target? (sg.shapeAt ws) ws obs

/-- 正常な応答について、閉じた引数から閉じた範囲を持つ結果を得る。 -/
def Outcome.RangesPreserved (ws : List Val) (out : Outcome) : Prop :=
  ∀ v, Val.RangesScopedList 0 ws → out = .val v → v.RangesScoped 0

/-- 仮定側または合成側の名前・資源型に制限した、状態付き応答の契約。
`R` ごとに応答の存在を求め、応答が複数ある場合もそのすべてに結果と表の条件を課す。 -/
structure Builtins.StatefulResponseContract (names : PrimName → Prop) (resources : OpaqueName → Prop)
    (P : Program) (B : Builtins) (reply : Builtins.StatefulResponses) : Prop where
  resource_exists : ∀ Ψ b sg ts es rs ws a e R fn,
    names b → B.sig b = some sg → ResourceOperation.lookup b = some (.call fn) →
    BuiltinArgs P B Ψ b sg ts es rs ws a e → ResourceWF P B R →
    ∃ out err R', reply.resourceResponse b ts es rs ws R out err R'
  resource_valid : ∀ Ψ b sg ts es rs ws a e R out err R',
    names b → B.sig b = some sg → BuiltinArgs P B Ψ b sg ts es rs ws a e → ResourceWF P B R →
    reply.resourceResponse b ts es rs ws R out err R' →
    (∃ fn, ResourceOperation.lookup b = some (.call fn) ∧ fn.Response ws R out err R') ∧
    Outcome.Typed P B Ψ out a ∧ AdequateResult ws out ∧ out.RangesPreserved ws ∧ ResourceWF P B R'
  io_exists : ∀ Ψ b sg ts es rs ws a e R,
    names b → B.sig b = some sg → (sg.kind = .io ∨ sg.kind = .exit) →
    BuiltinArgs P B Ψ b sg ts es rs ws a e → ResourceWF P B R →
    ∃ out obs R', reply.ioResponse b ts es ws R out obs R'
  io_valid : ∀ Ψ b sg ts es rs ws a e R out obs R',
    names b → B.sig b = some sg → BuiltinArgs P B Ψ b sg ts es rs ws a e → ResourceWF P B R →
    reply.ioResponse b ts es ws R out obs R' →
    ((sg.kind = .io ∧ ∀ n, out ≠ .exit n) ∨ (sg.kind = .exit ∧ ∀ v, out ≠ .val v)) ∧
    Outcome.Typed P B Ψ out a ∧ AdequateResult ws out ∧ out.RangesPreserved ws ∧
    Scope.Signature.ShapeTargets Val.target? (sg.shapeAt ws) ws obs ∧ ResourceWF P B R' ∧
    (match ResourceOperation.lookup b with
     | some (.io op) => sg.kind = .io ∧ op.Response ws R out R'
     | some (.call _) => False
     | none => R' = R)
  release_exists : ∀ Ψ v o R,
    resources o → HasTypeV P B Ψ [] [] [] v (.opaque o (.fixed .top)) →
    B.isResource o = true → ResourceWF P B R →
    ∃ out R', reply.releaseResponse v R out R'
  release_valid : ∀ Ψ v o R out R',
    resources o → HasTypeV P B Ψ [] [] [] v (.opaque o (.fixed .top)) →
    B.isResource o = true → ResourceWF P B R → reply.releaseResponse v R out R' →
    B.AutomaticRelease o v R out R' ∧ ResourceWF P B R'

end Benitoite.Release.Refinement
