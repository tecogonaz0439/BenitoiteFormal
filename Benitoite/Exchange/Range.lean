import Lean
import Benitoite.Scope.Signature
import Benitoite.Scope.RangeCover
import Benitoite.Release.Refinement.Atoms

/-!
# 交換の固定範囲・範囲の位置・表のデータ

固定の範囲は採用定義 `Scope.Domain.Range` として読み書きする。記号付きの範囲と新しい判断の範囲の位置は
`Exchange.RefinedJson` が本モジュールの固定範囲の読者を共用する。範囲の欄は省略せず、未知の欄を拒否する
（設計書 07-04「Exchange format versions」）。
-/

namespace Benitoite.Exchange
open Lean Benitoite.Scope.Domain Benitoite.Scope.Signature

/-! ## 自然数・語・種類 -/

def encodeNat (n : Nat) : Json := toJson n

def decodeNat (j : Json) : Except String Nat := fromJson? j

theorem decodeNat_encodeNat (n : Nat) : decodeNat (encodeNat n) = .ok n := by
  simp [encodeNat, decodeNat, toJson, fromJson?, Json.getNat?, JsonNumber.fromNat]; rfl

def encodeWord (w : Word) : Json := .arr (w.map Json.str).toArray

def decodeWord : Json → Except String Word
  | .arr xs => xs.toList.mapM fun j => match j with
      | .str s => .ok s
      | _ => .error "expected a label string"
  | _ => .error "expected a label list"

theorem decodeWord_encodeWord (w : Word) : decodeWord (encodeWord w) = .ok w := by
  simp only [encodeWord, decodeWord]
  induction w with
  | nil => rfl
  | cons a w ih => simp [List.mapM_cons, ih]; rfl

def encodeKind : Kind → Json
  | .path => .str "path" | .host => .str "host" | .endpoint => .str "endpoint"

def decodeKind : Json → Except String Kind
  | .str "path" => .ok .path
  | .str "host" => .ok .host
  | .str "endpoint" => .ok .endpoint
  | _ => .error "unknown target kind"

theorem decodeKind_encodeKind (k : Kind) : decodeKind (encodeKind k) = .ok k := by
  cases k <;> rfl

instance : ToJson Kind := ⟨encodeKind⟩
instance : FromJson Kind := ⟨decodeKind⟩

def encodeFamily : Family → Json
  | .v4 => .str "v4" | .v6 => .str "v6"

def decodeFamily : Json → Except String Family
  | .str "v4" => .ok .v4
  | .str "v6" => .ok .v6
  | _ => .error "unknown address family"

theorem decodeFamily_encodeFamily (f : Family) : decodeFamily (encodeFamily f) = .ok f := by
  cases f <;> rfl

/-! ## 対象の領域のパターン -/

def encodeIPAddr (a : IPAddr) : Json :=
  Json.mkObj [("family", encodeFamily a.family), ("bits", encodeNat a.bits.val)]

/-- 値がアドレス族の幅に収まらない入力は誤りにする（黙って切り詰めない）。 -/
def decodeIPAddr (j : Json) : Except String IPAddr := do
  let f ← decodeFamily (← j.getObjVal? "family")
  let n ← decodeNat (← j.getObjVal? "bits")
  if h : n < 2 ^ f.width then return ⟨f, ⟨n, h⟩⟩ else throw "IP address outside its family width"

theorem decodeIPAddr_encodeIPAddr (a : IPAddr) : decodeIPAddr (encodeIPAddr a) = .ok a := by
  obtain ⟨f, n, h⟩ := a
  show (do
    let f' ← decodeFamily (encodeFamily f)
    let n' ← decodeNat (encodeNat n)
    if h : n' < 2 ^ f'.width then (pure ⟨f', ⟨n', h⟩⟩ : Except String IPAddr)
    else throw "IP address outside its family width") = _
  rw [decodeFamily_encodeFamily, decodeNat_encodeNat]
  simp only [bind, Except.bind, pure, Except.pure, h, dite_true]

def encodeCIDR (c : CIDR) : Json :=
  Json.mkObj [("family", encodeFamily c.family), ("network", encodeNat c.network.val),
    ("prefixLen", encodeNat c.prefixLen)]

def decodeCIDR (j : Json) : Except String CIDR := do
  let f ← decodeFamily (← j.getObjVal? "family")
  let n ← decodeNat (← j.getObjVal? "network")
  let k ← decodeNat (← j.getObjVal? "prefixLen")
  if h : n < 2 ^ f.width then return ⟨f, ⟨n, h⟩, k⟩ else throw "CIDR network outside its family width"

theorem decodeCIDR_encodeCIDR (c : CIDR) : decodeCIDR (encodeCIDR c) = .ok c := by
  obtain ⟨f, ⟨n, h⟩, k⟩ := c
  show (do
    let f' ← decodeFamily (encodeFamily f)
    let n' ← decodeNat (encodeNat n)
    let k' ← decodeNat (encodeNat k)
    if h : n' < 2 ^ f'.width then (pure ⟨f', ⟨n', h⟩, k'⟩ : Except String CIDR)
    else throw "CIDR network outside its family width") = _
  rw [decodeFamily_encodeFamily, decodeNat_encodeNat, decodeNat_encodeNat]
  simp only [bind, Except.bind, pure, Except.pure, h, dite_true]

def encodePathPattern : PathPattern → Json
  | .exact w => Json.mkObj [("exact", encodeWord w)]
  | .tree w => Json.mkObj [("tree", encodeWord w)]

def decodePathPattern (j : Json) : Except String PathPattern := do
  if let .ok w := j.getObjVal? "exact" then return .exact (← decodeWord w)
  if let .ok w := j.getObjVal? "tree" then return .tree (← decodeWord w)
  throw "unknown path pattern"

theorem decodePathPattern_encode (p : PathPattern) :
    decodePathPattern (encodePathPattern p) = .ok p := by
  cases p with
  | exact w =>
    show (do let x ← decodeWord (encodeWord w); pure (PathPattern.exact x)) = _
    rw [decodeWord_encodeWord]; rfl
  | tree w =>
    show (do let x ← decodeWord (encodeWord w); pure (PathPattern.tree x)) = _
    rw [decodeWord_encodeWord]; rfl

def encodeNamePattern : NamePattern → Json
  | .exact w => Json.mkObj [("exact", encodeWord w)]
  | .one w => Json.mkObj [("one", encodeWord w)]
  | .many w => Json.mkObj [("many", encodeWord w)]

def decodeNamePattern (j : Json) : Except String NamePattern := do
  if let .ok w := j.getObjVal? "exact" then return .exact (← decodeWord w)
  if let .ok w := j.getObjVal? "one" then return .one (← decodeWord w)
  if let .ok w := j.getObjVal? "many" then return .many (← decodeWord w)
  throw "unknown host name pattern"

theorem decodeNamePattern_encode (p : NamePattern) :
    decodeNamePattern (encodeNamePattern p) = .ok p := by
  cases p with
  | exact w =>
    show (do let x ← decodeWord (encodeWord w); pure (NamePattern.exact x)) = _
    rw [decodeWord_encodeWord]; rfl
  | one w =>
    show (do let x ← decodeWord (encodeWord w); pure (NamePattern.one x)) = _
    rw [decodeWord_encodeWord]; rfl
  | many w =>
    show (do let x ← decodeWord (encodeWord w); pure (NamePattern.many x)) = _
    rw [decodeWord_encodeWord]; rfl

def encodeIPPattern : IPPattern → Json
  | .exact a => Json.mkObj [("exact", encodeIPAddr a)]
  | .cidr c => Json.mkObj [("cidr", encodeCIDR c)]

def decodeIPPattern (j : Json) : Except String IPPattern := do
  if let .ok a := j.getObjVal? "exact" then return .exact (← decodeIPAddr a)
  if let .ok c := j.getObjVal? "cidr" then return .cidr (← decodeCIDR c)
  throw "unknown IP pattern"

theorem decodeIPPattern_encode (p : IPPattern) : decodeIPPattern (encodeIPPattern p) = .ok p := by
  cases p with
  | exact a =>
    show (do let x ← decodeIPAddr (encodeIPAddr a); pure (IPPattern.exact x)) = _
    rw [decodeIPAddr_encodeIPAddr]; rfl
  | cidr c =>
    show (do let x ← decodeCIDR (encodeCIDR c); pure (IPPattern.cidr x)) = _
    rw [decodeCIDR_encodeCIDR]; rfl

def encodeHostPattern : HostPattern → Json
  | .name p => Json.mkObj [("name", encodeNamePattern p)]
  | .ip p => Json.mkObj [("ip", encodeIPPattern p)]

def decodeHostPattern (j : Json) : Except String HostPattern := do
  if let .ok p := j.getObjVal? "name" then return .name (← decodeNamePattern p)
  if let .ok p := j.getObjVal? "ip" then return .ip (← decodeIPPattern p)
  throw "unknown host pattern"

theorem decodeHostPattern_encode (p : HostPattern) :
    decodeHostPattern (encodeHostPattern p) = .ok p := by
  cases p with
  | name q =>
    show (do let x ← decodeNamePattern (encodeNamePattern q); pure (HostPattern.name x)) = _
    rw [decodeNamePattern_encode]; rfl
  | ip q =>
    show (do let x ← decodeIPPattern (encodeIPPattern q); pure (HostPattern.ip x)) = _
    rw [decodeIPPattern_encode]; rfl

def encodePort (p : Port) : Json := encodeNat p.val

/-- 65535 を超えるポートは誤りにする（黙って切り詰めない）。 -/
def decodePort (j : Json) : Except String Port := do
  let n ← decodeNat j
  if h : n < 65536 then return ⟨n, h⟩ else throw "port outside 0..65535"

theorem decodePort_encodePort (p : Port) : decodePort (encodePort p) = .ok p := by
  obtain ⟨n, h⟩ := p
  show (do
    let n' ← decodeNat (encodeNat n)
    if h : n' < 65536 then (pure ⟨n', h⟩ : Except String Port) else throw "port outside 0..65535") = _
  rw [decodeNat_encodeNat]
  simp only [bind, Except.bind, pure, Except.pure, h, dite_true]

def encodeEndpointPattern (e : EndpointPattern) : Json :=
  Json.mkObj [("host", encodeHostPattern e.host),
    ("ports", Json.mkObj [("lo", encodePort e.ports.lo), ("hi", encodePort e.ports.hi)])]

def decodeEndpointPattern (j : Json) : Except String EndpointPattern := do
  let h ← decodeHostPattern (← j.getObjVal? "host")
  let ps ← j.getObjVal? "ports"
  return ⟨h, ⟨← decodePort (← ps.getObjVal? "lo"), ← decodePort (← ps.getObjVal? "hi")⟩⟩

theorem decodeEndpointPattern_encode (e : EndpointPattern) :
    decodeEndpointPattern (encodeEndpointPattern e) = .ok e := by
  obtain ⟨h, ⟨lo, hi⟩⟩ := e
  show (do
    let h' ← decodeHostPattern (encodeHostPattern h)
    let lo' ← decodePort (encodePort lo)
    let hi' ← decodePort (encodePort hi)
    pure (⟨h', ⟨lo', hi'⟩⟩ : EndpointPattern)) = _
  rw [decodeHostPattern_encode, decodePort_encodePort, decodePort_encodePort]; rfl

/-! ## 範囲と範囲の位置 -/

/-- 範囲の交換の形。Top は文字列 `"top"`、ほかは種類の名前を鍵に持つ一つの欄の対象である。 -/
def encodeRange : Range → Json
  | .top => .str "top"
  | .path p => Json.mkObj [("path", encodePathPattern p)]
  | .host p => Json.mkObj [("host", encodeHostPattern p)]
  | .endpoint p => Json.mkObj [("endpoint", encodeEndpointPattern p)]

def decodeRange (j : Json) : Except String Range := do
  if let .str "top" := j then return .top
  if let .ok p := j.getObjVal? "path" then return .path (← decodePathPattern p)
  if let .ok p := j.getObjVal? "host" then return .host (← decodeHostPattern p)
  if let .ok p := j.getObjVal? "endpoint" then return .endpoint (← decodeEndpointPattern p)
  throw "unknown range"

/-- 範囲の書き出しと読み込みの往復は元の範囲に戻る。 -/
theorem decodeRange_encodeRange (r : Range) : decodeRange (encodeRange r) = .ok r := by
  cases r with
  | top => rfl
  | path p =>
    show (do let x ← decodePathPattern (encodePathPattern p); pure (Range.path x)) = _
    rw [decodePathPattern_encode]; rfl
  | host p =>
    show (do let x ← decodeHostPattern (encodeHostPattern p); pure (Range.host x)) = _
    rw [decodeHostPattern_encode]; rfl
  | endpoint p =>
    show (do let x ← decodeEndpointPattern (encodeEndpointPattern p); pure (Range.endpoint x)) = _
    rw [decodeEndpointPattern_encode]; rfl

/-- 範囲の位置の交換の形。`{"fixed": 範囲}` か `{"rvar": 番号}`。`rvar` は組み込みの表の署名にだけ現れ、
範囲変数の番号の上限は、それを読む宣言の範囲パラメータの個数である。 -/
def encodeIx : Ix → Json
  | .fixed r => Json.mkObj [("fixed", encodeRange r)]
  | .rvar i => Json.mkObj [("rvar", encodeNat i)]

def decodeIx (j : Json) : Except String Ix := do
  if let .ok r := j.getObjVal? "fixed" then return .fixed (← decodeRange r)
  if let .ok i := j.getObjVal? "rvar" then return .rvar (← decodeNat i)
  throw "unknown range position"

theorem decodeIx_encodeIx (ix : Ix) : decodeIx (encodeIx ix) = .ok ix := by
  cases ix with
  | fixed r =>
    show (do let x ← decodeRange (encodeRange r); pure (Ix.fixed x)) = _
    rw [decodeRange_encodeRange]; rfl
  | rvar i =>
    show (do let x ← decodeNat (encodeNat i); pure (Ix.rvar x)) = _
    rw [decodeNat_encodeNat]; rfl

/-- 読み込みで欄の余りや別の綴りを残さない（書き戻した形と一致しない入力は誤りにする）。 -/
def decodeRangeStrict (j : Json) : Except String Range := do
  let r ← decodeRange j
  if encodeRange r != j then throw "noncanonical range fields"
  return r

def decodeIxStrict (j : Json) : Except String Ix := do
  let ix ← decodeIx j
  if encodeIx ix != j then throw "noncanonical range position fields"
  return ix

def encodeRanges (rs : List Range) : Json := .arr (rs.map encodeRange).toArray

def decodeRanges : Json → Except String (List Range)
  | .arr xs => xs.toList.mapM decodeRangeStrict
  | _ => .error "expected a range list"

instance : ToJson Range := ⟨encodeRange⟩
instance : FromJson Range := ⟨decodeRangeStrict⟩
instance : ToJson Ix := ⟨encodeIx⟩
instance : FromJson Ix := ⟨decodeIxStrict⟩

/-! ## 固定範囲を持つ名前の原子と不透明型の本体 -/

/-- 名前の原子の本体 `{"value": 名前, "ix": 範囲の位置}`（新版）。 -/
def encodeNameBody (l : String) (ix : Ix) : Json :=
  Json.mkObj [("value", .str l), ("ix", encodeIx ix)]

/-- 本体の内容を読む。欄の余りの拒否（書き戻した形との一致）は読み込みの側（`decodeAtom`）が別に行う。 -/
def decodeNameBody (o : Json) : Except String (String × Ix) := do
  let l ← o.getObjValAs? String "value"
  let ix ← decodeIx (← o.getObjVal? "ix")
  return (l, ix)

/-- 不透明型の本体 `{"name": 名前, "ix": 範囲の位置}`（新版）。 -/
def encodeOpaqueBody (n : String) (ix : Ix) : Json :=
  Json.mkObj [("name", .str n), ("ix", encodeIx ix)]

def decodeOpaqueBody (o : Json) : Except String (String × Ix) := do
  let n ← o.getObjValAs? String "name"
  let ix ← decodeIx (← o.getObjVal? "ix")
  return (n, ix)

/-! ## 署名の IO の形と表のデータ -/

def encodeIOShape : IOShape → Json
  | .untargeted => .str "untargeted"
  | .topTargeted k => Json.mkObj [("topTargeted", Json.mkObj [("kind", encodeKind k)])]
  | .single k p => Json.mkObj [("single", Json.mkObj [("kind", encodeKind k), ("position", encodeNat p)])]

def decodeIOShape (j : Json) : Except String IOShape := do
  if let .str "untargeted" := j then return .untargeted
  if let .ok o := j.getObjVal? "topTargeted" then return .topTargeted (← decodeKind (← o.getObjVal? "kind"))
  if let .ok o := j.getObjVal? "single" then
    return .single (← decodeKind (← o.getObjVal? "kind")) (← decodeNat (← o.getObjVal? "position"))
  throw "unknown IO shape"

theorem decodeIOShape_encode (s : IOShape) : decodeIOShape (encodeIOShape s) = .ok s := by
  cases s with
  | untargeted => rfl
  | topTargeted k => cases k <;> rfl
  | single k p =>
    show (do
      let k' ← decodeKind (encodeKind k)
      let p' ← decodeNat (encodeNat p)
      pure (IOShape.single k' p')) = _
    rw [decodeKind_encodeKind, decodeNat_encodeNat]; rfl

instance : ToJson IOShape := ⟨encodeIOShape⟩
instance : FromJson IOShape := ⟨fun j => do
  let s ← decodeIOShape j
  if encodeIOShape s != j then throw "noncanonical IO shape fields"
  return s⟩

/-- 範囲の具体化の制約の交換の形（表のデータ `admitsR` の有限の記述）。`any` は種類と個数の合う全ての列を許し
（種類・個数・正規形は `Builtins.RangeAdmissible` の側が確かめる）、`covers i j` は j 番目の範囲が i 番目の範囲を
覆う列だけを許す（明示拡大の被覆）。表にない項目は Top の列だけを許す（`Builtins.admitsR` の既定）。 -/
inductive AdmitsRule where
  | any
  | covers (inner outer : Nat)
  deriving DecidableEq, Repr

def encodeAdmitsRule : AdmitsRule → Json
  | .any => .str "any"
  | .covers i j => Json.mkObj [("covers", Json.mkObj [("inner", encodeNat i), ("outer", encodeNat j)])]

def decodeAdmitsRule (j : Json) : Except String AdmitsRule := do
  if let .str "any" := j then return .any
  if let .ok o := j.getObjVal? "covers" then
    return .covers (← decodeNat (← o.getObjVal? "inner")) (← decodeNat (← o.getObjVal? "outer"))
  throw "unknown range admission rule"

instance : ToJson AdmitsRule := ⟨encodeAdmitsRule⟩
instance : FromJson AdmitsRule := ⟨fun j => do
  let r ← decodeAdmitsRule j
  if encodeAdmitsRule r != j then throw "noncanonical range admission fields"
  return r⟩

/-- 核の記号付き範囲の被覆を、既存の有限な path・絶対範囲の判定で計算する。 -/
def rangeExprCovers (outer inner : Benitoite.Release.Refinement.RangeExpr) : Bool :=
  (outer == .top) || match outer, inner with
  | .absolute r, .absolute s => r.covers? s
  | .based b p, .based c q => (b == c) && p.covers? q
  | .secrets, .secrets => true
  | _, _ => false

theorem rangeExprCovers_spec (outer inner : Benitoite.Release.Refinement.RangeExpr) :
    rangeExprCovers outer inner = true ↔ outer.Covers inner := by
  cases outer <;> cases inner <;>
    simp [rangeExprCovers, Benitoite.Release.Refinement.RangeExpr.Covers,
      Range.Covers, Range.covers?_spec, PathPattern.covers?_spec]

/-- 規則が許す範囲の列。 -/
def AdmitsRule.Holds : AdmitsRule → List Benitoite.Release.Refinement.RangeExpr → Prop
  | .any, _ => True
  | .covers i j, rs => ∃ r s, rs[i]? = some r ∧ rs[j]? = some s ∧ s.Covers r

/-- 規則の判定。 -/
def AdmitsRule.check : AdmitsRule → List Benitoite.Release.Refinement.RangeExpr → Bool
  | .any, _ => true
  | .covers i j, rs => match rs[i]?, rs[j]? with
    | some r, some s => rangeExprCovers s r
    | _, _ => false

theorem AdmitsRule.check_sound {a : AdmitsRule} {rs : List Benitoite.Release.Refinement.RangeExpr} (h : a.check rs = true) : a.Holds rs := by
  cases a with
  | any => trivial
  | covers i j =>
    simp only [AdmitsRule.check] at h
    cases hi : rs[i]? with
    | none => simp [hi] at h
    | some r =>
      cases hj : rs[j]? with
      | none => simp [hi, hj] at h
      | some s =>
        simp only [hi, hj] at h
        exact ⟨r, s, hi, hj, (rangeExprCovers_spec s r).mp h⟩

/-- 名前ごとの種類（`effKind`・`valKind` の有限の表）。 -/
structure KindEntry where
  name : String
  kind : Kind
  deriving ToJson, FromJson

/-- 組み込みの関数ごとの範囲の具体化の制約（`admitsR` の有限の表）。 -/
structure AdmitsEntry where
  name : String
  rule : AdmitsRule
  deriving ToJson, FromJson

/-- 有限の表の先頭の項目を引く。同じ名前の重複は `readBuiltins` が拒否する。 -/
def KindEntry.lookup (xs : List KindEntry) (n : String) : Option Kind :=
  (xs.find? (·.name == n)).map (·.kind)

/-- 表の `admitsR`: 名前の項目の規則が許す列。項目のない名前は何も許さない（Top の列は `RangeAdmissible` が許す）。 -/
def AdmitsEntry.admitsR (xs : List AdmitsEntry) (b : String) (rs : List Benitoite.Release.Refinement.RangeExpr) : Prop :=
  match xs.find? (·.name == b) with
  | some e => e.rule.Holds rs
  | none => False

/-- 表の `admitsR` の判定（検査の入力 `admitsRDec`）。 -/
def AdmitsEntry.admitsRDec (xs : List AdmitsEntry) (b : String) (rs : List Benitoite.Release.Refinement.RangeExpr) : Bool :=
  match xs.find? (·.name == b) with
  | some e => e.rule.check rs
  | none => false

/-- 判定は表の `admitsR` と合う（`CheckRanges.AdmitsRDecSound` の内容）。 -/
theorem AdmitsEntry.admitsRDec_sound {xs : List AdmitsEntry} {b : String} {rs : List Benitoite.Release.Refinement.RangeExpr}
    (h : AdmitsEntry.admitsRDec xs b rs = true) : AdmitsEntry.admitsR xs b rs := by
  unfold AdmitsEntry.admitsRDec at h
  unfold AdmitsEntry.admitsR
  cases hf : xs.find? (·.name == b) with
  | none => simp [hf] at h
  | some e => simp only [hf] at h ⊢; exact AdmitsRule.check_sound h

end Benitoite.Exchange
