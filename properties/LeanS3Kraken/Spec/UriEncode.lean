module

/-
Spec for `pure_uri_encode_path` — RFC 3986 unreserved + `/`, everything else
percent-encoded uppercase.
-/

@[expose] public section

namespace LeanS3Kraken.Spec

/-- RFC 3986 "unreserved" alphabet, plus `/` which S3 paths keep. -/
def isUnreserved (b : UInt8) : Bool :=
  (b ≥ 0x30 ∧ b ≤ 0x39) ∨   -- 0-9
  (b ≥ 0x41 ∧ b ≤ 0x5A) ∨   -- A-Z
  (b ≥ 0x61 ∧ b ≤ 0x7A) ∨   -- a-z
   b = 0x2D ∨ b = 0x2E ∨ b = 0x5F ∨ b = 0x7E ∨  -- - . _ ~
   b = 0x2F                                     -- /

/-- Uppercase hex digit for 0..15. -/
def hexDigitUpper (n : UInt8) : UInt8 :=
  if n < 10 then n + 0x30 else n + 0x37

/-- Encode one byte: unreserved passes through, everything else becomes `%HH`. -/
def encodeByte (b : UInt8) : List UInt8 :=
  if isUnreserved b then [b]
  else [0x25, hexDigitUpper (b >>> 4), hexDigitUpper (b &&& 0x0F)]

/-- Reference spec: fold over input bytes.  The refinement theorem will
    relate the shipped C's output buffer contents to this result. -/
def encodeBytes (input : List UInt8) : List UInt8 :=
  input.flatMap encodeByte

theorem encodeBytes_nil : encodeBytes [] = [] := by
  simp [encodeBytes]

private def hexVal (d : UInt8) : UInt8 := if d < 0x3A then d - 0x30 else d - 0x37

private theorem unreserved_ne_percent : ∀ b : UInt8, isUnreserved b = true → b ≠ 0x25 := by
  intro b h e; subst e; revert h; decide

set_option maxRecDepth 20000 in
private theorem hexVal_encode (b : UInt8) :
    hexVal (hexDigitUpper (b >>> 4)) * 16 + hexVal (hexDigitUpper (b &&& 0x0F)) = b := by
  have h : ∀ n : Fin 256, let b := UInt8.ofNat n.val
      hexVal (hexDigitUpper (b >>> 4)) * 16 + hexVal (hexDigitUpper (b &&& 0x0F)) = b := by decide
  have := h ⟨b.toNat, b.toNat_lt⟩
  simpa using this

/-- Different keys have different encodings, so an encoded path names one key. -/
theorem encodeBytes_injective : ∀ {a b : List UInt8}, encodeBytes a = encodeBytes b → a = b
  | [], [], _ => rfl
  | [], y :: ys, h => by
    simp only [encodeBytes, List.flatMap_nil, List.flatMap_cons, encodeByte] at h
    split at h <;> simp at h
  | x :: xs, [], h => by
    simp only [encodeBytes, List.flatMap_nil, List.flatMap_cons, encodeByte] at h
    split at h <;> simp at h
  | x :: xs, y :: ys, h => by
    have ih := @encodeBytes_injective xs ys
    simp only [encodeBytes, List.flatMap_cons, encodeByte] at h ih
    split at h <;> split at h <;>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
    · obtain ⟨rfl, h⟩ := h; rw [ih h]
    · exact absurd h.1 (unreserved_ne_percent x ‹_›)
    · exact absurd h.1.symm (unreserved_ne_percent y ‹_›)
    · obtain ⟨-, h1, h2, h⟩ := h
      have : x = y := by rw [← hexVal_encode x, ← hexVal_encode y, h1, h2]
      rw [this, ih h]

private theorem encodeByte_clean (b : UInt8) : ∀ c ∈ encodeByte b, c ≠ 0x3F ∧ c ≠ 0x23 ∧ c ≠ 0 := by
  have h : ∀ n : Fin 256, ∀ c ∈ encodeByte (UInt8.ofNat n.val), c ≠ 0x3F ∧ c ≠ 0x23 ∧ c ≠ 0 := by
    decide +kernel
  simpa using h ⟨b.toNat, b.toNat_lt⟩

/-- An encoded key has no `?`, `#` or zero byte. -/
theorem encodeBytes_clean (key : List UInt8) :
    ∀ c ∈ encodeBytes key, c ≠ 0x3F ∧ c ≠ 0x23 ∧ c ≠ 0 := by
  intro c hc
  obtain ⟨b, -, hb⟩ := List.mem_flatMap.mp hc
  exact encodeByte_clean b c hb

end LeanS3Kraken.Spec
