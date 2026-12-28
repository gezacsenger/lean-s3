module

/-
Lean model of `readRangeNative` in `csrc/transport.c`, the client's only GET:
the request it sends, and what it does with the response.
-/
public import LeanS3Kraken.Assumptions.AwsS3Contract
public import LeanS3Kraken.Assumptions.Transport

@[expose] public section

namespace LeanS3Kraken.Implementation

open LeanS3Kraken.Spec
open LeanS3Kraken.Assumptions

/-- Arguments of `readRange`, with the inclusive range the C derives from them:
    `first = position`, `last = position + cap - 1`. -/
structure RangeInput where
  bucket : List UInt8
  key    : List UInt8
  region : List UInt8
  first  : Nat
  last   : Nat
deriving Repr

/-- `readRange(bucket, key, position, dst)` with `cap` bytes of room in `dst`. -/
def readRangeInput (bucket key region : List UInt8) (position cap : Nat) : RangeInput :=
  { bucket, key, region, first := position, last := position + cap - 1 }

/-- The request on the wire. `signing` stands for the `x-amz-*` and
    `Authorization` headers, which the GET theorem does not depend on: a wrong
    signature gets the request rejected, not answered with other bytes. -/
def buildRangeRequest (inp : RangeInput) (signing : List (List UInt8 × List UInt8)) : HttpRequest :=
  { method  := ascii "GET"
    host    := inp.bucket ++ (ascii ".s3." ++ inp.region ++ ascii ".amazonaws.com")
    path    := 0x2F :: encodeBytes inp.key
    query   := []
    headers := signing ++ [(hdrRange, rangeHeaderBytes inp.first inp.last)]
    body    := [] }

/-- The request carries the caller's range, provided the signing headers do not
    include a `Range` of their own. -/
theorem buildRange_header (inp : RangeInput) (signing : List (List UInt8 × List UInt8))
    (h : ∀ p ∈ signing, p.1 ≠ hdrRange) :
    headerLookup (buildRangeRequest inp signing).headers hdrRange
      = some (rangeHeaderBytes inp.first inp.last) := by
  have : signing.find? (fun p => p.1 = hdrRange) = none := by
    simpa [List.find?_eq_none] using h
  simp [buildRangeRequest, headerLookup, List.find?_append, this]

/-- The URL `build_url` makes when no endpoint is given. -/
def objectUrl (bucket key region : List UInt8) : List UInt8 :=
  ascii "https://" ++ (bucket ++ (ascii ".s3." ++ region ++ ascii ".amazonaws.com") ++ 0x2F :: encodeBytes key)

/-- The `Range` line handed to libcurl. -/
def rangeLine (first last : Nat) : List UInt8 := ascii "Range: " ++ rangeHeaderBytes first last

private theorem hostByte_ne {b : UInt8} (h : hostByte b = true) : (b != 0x2F) = true := by
  rw [bne_iff_ne]; rintro rfl; revert h; decide

private theorem takeWhile_all {p : UInt8 → Bool} : ∀ {a : List UInt8} (_ : ∀ x ∈ a, p x = true) (b : List UInt8),
    (a ++ b).takeWhile p = a ++ b.takeWhile p ∧ (a ++ b).dropWhile p = b.dropWhile p
  | [], _, _ => ⟨rfl, rfl⟩
  | x :: a, h, b => by
    have := takeWhile_all (a := a) (fun y hy => h y (List.mem_cons_of_mem _ hy)) b
    simp [h x List.mem_cons_self, this]

/-- What libcurl sends for that URL. -/
theorem curlRequest_lines {bucket region : List UInt8} (hb : bucket.all hostByte) (hr : region.all hostByte)
    (key : List UInt8) (lines : List (List UInt8)) :
    curlRequest (objectUrl bucket key region) lines =
      some { method := ascii "GET", host := bucket ++ (ascii ".s3." ++ region ++ ascii ".amazonaws.com")
             path := 0x2F :: encodeBytes key, query := [], headers := lines.map parseHeader, body := [] } := by
  have hh : ∀ x ∈ bucket ++ (ascii ".s3." ++ region ++ ascii ".amazonaws.com"), hostByte x = true := by
    intro x hx
    simp only [List.mem_append] at hx
    rcases hx with hx | (hx | hx) | hx
    · exact List.all_eq_true.mp hb x hx
    · revert x; decide
    · exact List.all_eq_true.mp hr x hx
    · revert x; decide
  have hp : ∀ x ∈ (0x2F :: encodeBytes key), (x != 0x3F && x != 0x23) = true := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · decide
    · simp [encodeBytes_clean key x hx]
  have h1 := takeWhile_all (p := (· != 0x2F)) (fun x hx => hostByte_ne (hh x hx)) (0x2F :: encodeBytes key)
  have h2 := takeWhile_all (p := fun b => b != 0x3F && b != 0x23) hp []
  simp only [List.append_nil, List.takeWhile_nil, List.dropWhile_nil] at h2
  have h3 : (objectUrl bucket key region).drop 8 =
      bucket ++ (ascii ".s3." ++ region ++ ascii ".amazonaws.com") ++ 0x2F :: encodeBytes key :=
    List.drop_left (l₁ := ascii "https://")
  have h4 : (ascii "https://").isPrefixOf (objectUrl bucket key region) = true :=
    List.isPrefixOf_iff_prefix.mpr (List.prefix_append _ _)
  have e2F : ((0x2F : UInt8) != 0x2F) = false := by decide
  have h6 := h1.1; have h7 := h1.2
  simp only [List.takeWhile_cons, List.dropWhile_cons, e2F, Bool.false_eq_true, ite_false, List.append_nil] at h6 h7
  unfold curlRequest
  simp only [h3, h4, h6, h7, h2.1, h2.2, Bool.true_and]
  rw [ite_eq_left (List.all_eq_true.mpr hh)]

/-- For that URL and that `Range` line, libcurl sends the model's request. -/
theorem curlRequest_objectUrl {bucket region : List UInt8} (hb : bucket.all hostByte) (hr : region.all hostByte)
    (key : List UInt8) (position cap : Nat) (lines : List (List UInt8)) :
    curlRequest (objectUrl bucket key region) (lines ++ [rangeLine position (position + cap - 1)]) =
      some (buildRangeRequest (readRangeInput bucket key region position cap) (lines.map parseHeader)) := by
  have h5 : parseHeader (rangeLine position (position + cap - 1)) =
      (hdrRange, rangeHeaderBytes position (position + cap - 1)) := by
    have e : ∀ v : List UInt8, parseHeader (ascii "Range: " ++ (ascii "bytes=" ++ v)) = (hdrRange, ascii "bytes=" ++ v) := by
      intro v
      have e1 : ascii "Range: " = [0x52, 0x61, 0x6E, 0x67, 0x65, 0x3A, 0x20] := by decide
      have e2 : ascii "bytes=" = [0x62, 0x79, 0x74, 0x65, 0x73, 0x3D] := by decide
      have e3 : hdrRange = [0x72, 0x61, 0x6E, 0x67, 0x65] := by decide
      rw [e1, e2, e3]
      simp [parseHeader, lower]
    simpa [rangeLine, rangeHeaderBytes, List.append_assoc] using e (natToBytes position ++ 0x2D :: natToBytes (position + cap - 1))
  rw [curlRequest_lines hb hr]
  simp [buildRangeRequest, readRangeInput, h5]

/-- The `Range` line fits the 64-byte buffer it is written to. -/
theorem rangeLine_bound {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    (rangeLine a b).length ≤ 63 ∧ 0 ∉ rangeLine a b := by
  obtain ⟨a1, a2⟩ := natToBytes_bound ha
  obtain ⟨b1, b2⟩ := natToBytes_bound hb
  have e1 : (ascii "Range: ").length = 7 ∧ 0 ∉ ascii "Range: " := by decide
  have e2 : (ascii "bytes=").length = 6 ∧ 0 ∉ ascii "bytes=" := by decide
  constructor
  · simp only [rangeLine, rangeHeaderBytes, List.length_append, List.length_cons]; omega
  · simp only [rangeLine, rangeHeaderBytes, List.mem_append, List.mem_cons, not_or]
    exact ⟨e1.2, ⟨e2.2, a2⟩, by decide, b2⟩

/-- What one libcurl write callback does to the bytes received so far: append
    the chunk, cut off at the buffer's capacity. `Refinement.sink_write_correct`
    proves that the compiled `sink_write` computes this. -/
def sinkStep (cap : Nat) (acc chunk : List UInt8) : List UInt8 :=
  acc ++ chunk.take (cap - acc.length)

/-- `dst`'s first `sink.len` bytes after all callbacks. -/
def receive (cap : Nat) (chunks : List (List UInt8)) : List UInt8 :=
  chunks.foldl (sinkStep cap) []

inductive ReadResult where
  | returned (bytes : List UInt8)
  | threw (status : Nat)
deriving Repr

/-- The status check after the transfer. -/
def finishRead (status : Nat) (bytes : List UInt8) : ReadResult :=
  if status = 206 then .returned bytes else .threw status

end LeanS3Kraken.Implementation
