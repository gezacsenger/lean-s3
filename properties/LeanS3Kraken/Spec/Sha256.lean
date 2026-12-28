module

/-
SHA-256 (FIPS 180-4) as a Lean function.
-/

@[expose] public section

namespace LeanS3Kraken.Spec

abbrev Word := BitVec 32

/-- 64 round constants. -/
def k256 : Array Word := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

/-- IV (section 5.3.3). -/
def initState : Array Word := #[
  0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
  0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

/-- Rotate right by a `Nat` amount; BitVec's `<<<` / `>>>` take a `Nat`. -/
@[inline] def ror (w : Word) (n : Nat) : Word :=
  (w >>> n) ||| (w <<< (32 - n))

/-- One compression step, written on an 8-tuple (no Vector indexing gotchas). -/
def step (a b c d e f g h : Word) (kw : Word) :
    Word × Word × Word × Word × Word × Word × Word × Word :=
  let s1 := ror e 6 ^^^ ror e 11 ^^^ ror e 25
  let ch := (e &&& f) ^^^ ((~~~ e) &&& g)
  let t1 := h + s1 + ch + kw
  let s0 := ror a 2 ^^^ ror a 13 ^^^ ror a 22
  let mj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
  let t2 := s0 + mj
  (t1 + t2, a, b, c, d + t1, e, f, g)

/-- The 64-word message schedule of a 64-byte block. -/
def schedule (block : Array UInt8) : Array Word :=
  let byte (i : Nat) : Word := BitVec.ofNat 32 block[i]!.toNat
  let first := (List.range 16).map fun i =>
    (byte (4*i) <<< 24) ||| (byte (4*i+1) <<< 16) ||| (byte (4*i+2) <<< 8) ||| byte (4*i+3)
  (List.range 48).foldl (fun w i =>
    let w15 := w[i + 1]!
    let w2 := w[i + 14]!
    let s0 := ror w15 7 ^^^ ror w15 18 ^^^ (w15 >>> 3)
    let s1 := ror w2 17 ^^^ ror w2 19 ^^^ (w2 >>> 10)
    w.push (w[i]! + s0 + w[i + 9]! + s1)) first.toArray

/-- Process one 64-byte block. -/
def transform (st : Array Word) (block : Array UInt8) : Array Word :=
  let w := schedule block
  let (a, b, c, d, e, f, g, h) := (List.range 64).foldl
    (fun (a, b, c, d, e, f, g, h) i => step a b c d e f g h (w[i]! + k256[i]!))
    (st[0]!, st[1]!, st[2]!, st[3]!, st[4]!, st[5]!, st[6]!, st[7]!)
  #[st[0]! + a, st[1]! + b, st[2]! + c, st[3]! + d,
    st[4]! + e, st[5]! + f, st[6]! + g, st[7]! + h]

/-- Encode a `Nat` as 8 big-endian bytes.  Used by `pad` to append the
    message's bit-length to the last block. -/
def natToBytesBE8 (n : Nat) : List UInt8 :=
  [ ((n >>> 56) &&& 0xff).toUInt8,
    ((n >>> 48) &&& 0xff).toUInt8,
    ((n >>> 40) &&& 0xff).toUInt8,
    ((n >>> 32) &&& 0xff).toUInt8,
    ((n >>> 24) &&& 0xff).toUInt8,
    ((n >>> 16) &&& 0xff).toUInt8,
    ((n >>>  8) &&& 0xff).toUInt8,
    ( n         &&& 0xff).toUInt8 ]

/-- SHA-256 padding.

    - Split the message into 64-byte full blocks and a `rem`-byte tail (`rem < 64`).
    - Build final block(s) from the tail + `0x80` + zero-fill + 8-byte BE bit-length:
      • if `rem < 56`: one final 64-byte block
      • else:          two final 64-byte blocks (bit-length lives in the second)
-/
def pad (msg : List UInt8) : List (Array UInt8) :=
  let n       := msg.length
  let nFull   := n / 64
  let rem     := n % 64
  let fullBlocks : List (Array UInt8) :=
    (List.range nFull).map (fun i => ((msg.drop (64*i)).take 64).toArray)
  let tail    := msg.drop (64 * nFull)
  let bitsBE  := natToBytesBE8 (n * 8)
  if rem < 56 then
    let zeros := List.replicate (56 - rem - 1) 0
    let block := tail ++ [0x80] ++ zeros ++ bitsBE
    fullBlocks ++ [block.toArray]
  else
    let zeros1 := List.replicate (64 - rem - 1) 0
    let block1 := tail ++ [0x80] ++ zeros1
    let block2 := List.replicate 56 0 ++ bitsBE
    fullBlocks ++ [block1.toArray, block2.toArray]

/-- Serialise one 32-bit word big-endian. -/
def wordToBytesBE (w : Word) : List UInt8 :=
  [ ((w >>> 24).toNat.toUInt8),
    ((w >>> 16).toNat.toUInt8),
    ((w >>>  8).toNat.toUInt8),
    (w.toNat.toUInt8) ]

/-- Top-level SHA-256: pad, fold `transform`, big-endian serialise state. -/
def sha256 (msg : List UInt8) : List UInt8 :=
  let blocks := pad msg
  let final := blocks.foldl transform initState
  (List.range 8).flatMap (fun j => wordToBytesBE final[j]!)

end LeanS3Kraken.Spec
