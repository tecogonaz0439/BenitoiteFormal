import Lean.Data.Json

namespace Benitoite.Interval.Exchange
open Lean

/- Json.parseは同じ欄の後の値を残す。重複を消す前に拒否するため、文字列と数値の
トークンは既存のJSON読者を使い、容器の読み取りだけをここで定める。 -/
namespace UniqueJson
open Std.Internal.Parsec Std.Internal.Parsec.String

mutual
  private partial def value : Parser Json := do
    let c ← peek!
    if c == '{' then
      skip; ws
      if (← peek!) == '}' then
        skip; ws
        return Json.mkObj []
      object []
    else if c == '[' then
      skip; ws
      if (← peek!) == ']' then
        skip; ws
        return .arr #[]
      array #[]
    else
      Json.Parser.anyCore

  private partial def object (fields : List (String × Json)) : Parser Json := do
    Json.Parser.lookahead (· == '"') "object key"
    skip
    let key ← Json.Parser.str
    if fields.any (·.1 == key) then fail s!"duplicate JSON field: {key}"
    ws
    Json.Parser.lookahead (· == ':') ":"
    skip; ws
    let item ← value
    let fields := (key, item) :: fields
    let c ← any
    if c == '}' then
      ws
      return Json.mkObj fields.reverse
    else if c == ',' then
      ws
      object fields
    else fail "expected ',' or '}'"

  private partial def array (items : Array Json) : Parser Json := do
    let item ← value
    let c ← any
    if c == ']' then
      ws
      return .arr (items.push item)
    else if c == ',' then
      ws
      array (items.push item)
    else fail "expected ',' or ']'"
end

/-- 生のJSONのすべての容器で重複欄を検査する入口。 -/
def parse (raw : String) : Except String Json :=
  (do ws; let j ← value; eof; pure j : Parser Json).run raw
end UniqueJson

end Benitoite.Interval.Exchange
