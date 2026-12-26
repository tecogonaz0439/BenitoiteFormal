/-
Pure Lean 4 SHA-256 (FIPS 180-4) with constant-memory streaming file hashing.
Eliminates external `sha256sum` subprocess overhead and macOS/Linux differences.
-/

namespace FormalCore.Crypto.Sha256

private def kTable : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

@[inline] private def rotr (x : UInt32) (n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

@[inline] private def readBE32 (bs : ByteArray) (off : Nat) : UInt32 :=
  let b0 := (bs.get! off).toUInt32
  let b1 := (bs.get! (off + 1)).toUInt32
  let b2 := (bs.get! (off + 2)).toUInt32
  let b3 := (bs.get! (off + 3)).toUInt32
  (b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3

structure State where
  h0 : UInt32 := 0x6a09e667
  h1 : UInt32 := 0xbb67ae85
  h2 : UInt32 := 0x3c6ef372
  h3 : UInt32 := 0xa54ff53a
  h4 : UInt32 := 0x510e527f
  h5 : UInt32 := 0x9b05688c
  h6 : UInt32 := 0x1f83d9ab
  h7 : UInt32 := 0x5be0cd19
  buf : ByteArray := ByteArray.emptyWithCapacity 64
  totalBytes : UInt64 := 0

def init : State := {}

private def compressBlock (st : State) (bs : ByteArray) (off : Nat) : State := Id.run do
  let mut w : Array UInt32 := Array.replicate 64 0
  for i in [:16] do
    w := w.set! i (readBE32 bs (off + i * 4))
  for i in [16:64] do
    let w15 := w[i - 15]!
    let w2 := w[i - 2]!
    let s0 := (rotr w15 7) ^^^ (rotr w15 18) ^^^ (w15 >>> 3)
    let s1 := (rotr w2 17) ^^^ (rotr w2 19) ^^^ (w2 >>> 10)
    w := w.set! i (w[i - 16]! + s0 + w[i - 7]! + s1)
  let mut a := st.h0
  let mut b := st.h1
  let mut c := st.h2
  let mut d := st.h3
  let mut e := st.h4
  let mut f := st.h5
  let mut g := st.h6
  let mut h := st.h7
  for i in [:64] do
    let S1 := (rotr e 6) ^^^ (rotr e 11) ^^^ (rotr e 25)
    let ch := (e &&& f) ^^^ ((~~~e) &&& g)
    let temp1 := h + S1 + ch + kTable[i]! + w[i]!
    let S0 := (rotr a 2) ^^^ (rotr a 13) ^^^ (rotr a 22)
    let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
    let temp2 := S0 + maj
    h := g
    g := f
    f := e
    e := d + temp1
    d := c
    c := b
    b := a
    a := temp1 + temp2
  return { st with
    h0 := st.h0 + a, h1 := st.h1 + b, h2 := st.h2 + c, h3 := st.h3 + d,
    h4 := st.h4 + e, h5 := st.h5 + f, h6 := st.h6 + g, h7 := st.h7 + h }

def update (st : State) (chunk : ByteArray) : State := Id.run do
  let n := chunk.size
  if n == 0 then return st
  let mut s := { st with totalBytes := st.totalBytes + n.toUInt64 }
  let mut pos := 0
  if s.buf.size > 0 then
    let need := 64 - s.buf.size
    if n < need then
      return { s with buf := s.buf ++ chunk }
    let block := s.buf ++ chunk.extract 0 need
    s := compressBlock { s with buf := ByteArray.emptyWithCapacity 64 } block 0
    pos := need
  while pos + 64 <= n do
    s := compressBlock s chunk pos
    pos := pos + 64
  if pos < n then
    s := { s with buf := chunk.extract pos n }
  return s

private def hexDigit (n : UInt32) : Char :=
  let v := (n &&& 0xf).toNat
  if v < 10 then Char.ofNat ('0'.toNat + v)
  else Char.ofNat ('a'.toNat + (v - 10))

private def u32ToHex (x : UInt32) : String := Id.run do
  let mut cs : Array Char := Array.mkEmpty 8
  for i in [:8] do
    let shift : UInt32 := ((7 - i) * 4).toUInt32
    cs := cs.push (hexDigit (x >>> shift))
  return String.ofList cs.toList

def finishHex (st : State) : String := Id.run do
  let bitLen : UInt64 := st.totalBytes * 8
  let mut pad := ByteArray.emptyWithCapacity 72
  pad := pad.push 0x80
  let rem := (st.buf.size + 1) % 64
  let zeros := if rem <= 56 then 56 - rem else 120 - rem
  for _ in [:zeros] do
    pad := pad.push 0x00
  for i in [:8] do
    let shift : UInt64 := ((7 - i) * 8).toUInt64
    pad := pad.push ((bitLen >>> shift).toUInt8)
  let s := update st pad
  return u32ToHex s.h0 ++ u32ToHex s.h1 ++ u32ToHex s.h2 ++ u32ToHex s.h3 ++
         u32ToHex s.h4 ++ u32ToHex s.h5 ++ u32ToHex s.h6 ++ u32ToHex s.h7

def hashBytes (bs : ByteArray) : String :=
  finishHex (update init bs)

def hashString (s : String) : String :=
  hashBytes s.toUTF8

private def isHex64 (s : String) : Bool :=
  s.length == 64 && s.toList.all fun c =>
    ('0' <= c && c <= '9') || ('a' <= c && c <= 'f')

private def fastOsSha256 (path : System.FilePath) : IO (Option String) := do
  for (cmd, args) in [("/usr/bin/shasum", #["-a", "256", "--", path.toString]),
                      ("/usr/bin/sha256sum", #["--", path.toString])] do
    if (← System.FilePath.mk cmd |>.pathExists) then
      try
        let out ← IO.Process.output { cmd := cmd, args := args }
        if out.exitCode == 0 then
          let tok := (out.stdout.splitOn " ").headD "" |>.trimAscii.toString.toLower
          if isHex64 tok then return some tok
      catch _ => pure ()
  return none

/-- Pure-Lean constant-memory streaming file hash returning `(byteSize, sha256Hex)`. -/
def hashFilePureLean (path : System.FilePath) : IO (Nat × String) := do
  let h ← IO.FS.Handle.mk path .read
  let mut st := init
  let mut total : Nat := 0
  repeat do
    let chunk ← h.read 65536
    if chunk.isEmpty then break
    total := total + chunk.size
    st := update st chunk
  return (total, finishHex st)

/-- Constant-memory streaming file hash returning `(byteSize, sha256Hex)`.
    Uses absolute-path OS `shasum`/`sha256sum` for files >= 1 MiB (verifying file size did not
    change between pre- and post-hash metadata checks), falling back to `hashFilePureLean`. -/
def hashFile (path : System.FilePath) : IO (Nat × String) := do
  let mdBefore ← path.metadata
  let szBefore := mdBefore.byteSize.toNat
  if szBefore >= 1048576 then
    if let some hex ← fastOsSha256 path then
      let mdAfter ← path.metadata
      let szAfter := mdAfter.byteSize.toNat
      if szAfter != szBefore then
        throw (IO.userError s!"file size changed during SHA-256 hashing of {path}: {szBefore} -> {szAfter}")
      return (szAfter, hex)
  hashFilePureLean path

end FormalCore.Crypto.Sha256
