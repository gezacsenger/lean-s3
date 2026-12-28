module

/-
Shared byte-level HTTP types for the data-integrity proof stack.

These are deliberately minimal — just enough to express:
  * the request an S3 client puts on the wire
  * the response AWS S3 returns
  * how a URL decomposes into method + host + path + query
  * which headers are signed and what their names are
-/
public import LeanS3Kraken.Spec.UriEncode
public import LeanS3Kraken.Spec.Sha256
public import LeanS3Kraken.Spec.SignRequest

@[expose] public section

namespace LeanS3Kraken.Spec

/-- An HTTP request as it travels between the client and AWS S3.
    Headers are `(name, value)` pairs of raw bytes; order matters for the
    canonical request, which is why we use a `List`, not a `HashMap`. -/
structure HttpRequest where
  method  : List UInt8                 -- "GET" | "HEAD" | "PUT" | "DELETE"
  host    : List UInt8                 -- e.g. "bucket.s3.eu-west-2.amazonaws.com"
  path    : List UInt8                 -- already percent-encoded
  query   : List UInt8                 -- "" | "k1=v1&k2=v2"
  headers : List (List UInt8 × List UInt8)
  body    : List UInt8
deriving Repr

/-- An HTTP response as it comes back from S3. Status 200 = full-body OK,
    206 = partial content (ranged GET), 4xx/5xx = error. -/
structure HttpResponse where
  status  : Nat
  headers : List (List UInt8 × List UInt8)
  body    : List UInt8
deriving Repr

/-- The S3 service's abstract state: which object bytes live at each (bucket, key). -/
structure S3State where
  objects : List UInt8 → List UInt8 → Option (List UInt8)  -- bucket, key ↦ bytes

/-- A byte-exact slice. Used for ranged GET exactness. -/
def sliceBytes (bs : List UInt8) (first last : Nat) : List UInt8 :=
  (bs.drop first).take (last + 1 - first)

/-- Lookup a header by case-sensitive name. -/
def headerLookup (hs : List (List UInt8 × List UInt8))
    (name : List UInt8) : Option (List UInt8) :=
  (hs.find? (fun h => h.fst = name)).map (fun h => h.snd)

/-- The three signed-header keys the data-integrity proofs mention. -/
def hdrContentSha256 : List UInt8 :=
  "x-amz-content-sha256".toList.map (fun c => c.toUInt8)
def hdrAuthorization : List UInt8 :=
  "authorization".toList.map (fun c => c.toUInt8)
def hdrRange : List UInt8 :=
  "range".toList.map (fun c => c.toUInt8)
def hdrContentRange : List UInt8 :=
  "content-range".toList.map (fun c => c.toUInt8)

/-- Decimal digits of `n`. -/
def natToBytes (n : Nat) : List UInt8 := ascii (toString n)

/-- The value of a `Range: bytes=FIRST-LAST` header. -/
def rangeHeaderBytes (first last : Nat) : List UInt8 :=
  ascii "bytes=" ++ natToBytes first ++ 0x2D :: natToBytes last

private theorem digit_facts (c : Char) (h : c.isDigit) :
    Char.ofNat c.toUInt8.toNat = c ∧ c.toUInt8 ≠ 0x2D := by
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 : 48 ≤ c.toNat := h.1
  have h2 : c.toNat ≤ 57 := h.2
  have h3 : c.toUInt8.toNat = c.toNat := by
    simp only [Char.toUInt8, UInt32.toNat_toUInt8]
    exact Nat.mod_eq_of_lt (by have : c.val.toNat = c.toNat := rfl; omega)
  refine ⟨by rw [h3]; exact Char.ofNat_toNat c, fun e => ?_⟩
  rw [e] at h3
  have : (0x2D : UInt8).toNat = 45 := rfl
  omega

private theorem mem_digits {n : Nat} {c : Char} (h : c ∈ (toString n).toList) : c.isDigit := by
  have e : (toString n).toList = Nat.toDigits 10 n := Nat.toList_repr
  rw [e] at h
  exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) h

theorem dash_not_mem_natToBytes (n : Nat) : (0x2D : UInt8) ∉ natToBytes n := by
  intro h
  obtain ⟨c, hc, e⟩ := List.mem_map.mp h
  exact (digit_facts c (mem_digits hc)).2 e

/-- Decimal digits are not zero bytes, and a number below `2 ^ 63` has at most 19. -/
theorem natToBytes_bound {n : Nat} (h : n < 2 ^ 63) :
    (natToBytes n).length ≤ 19 ∧ 0 ∉ natToBytes n := by
  have e : (toString n).toList = Nat.toDigits 10 n := Nat.toList_repr
  constructor
  · rw [natToBytes, ascii, List.length_map, e, Nat.length_toDigits_le_iff (by decide) (by decide)]
    omega
  · intro h0
    obtain ⟨c, hc, e0⟩ := List.mem_map.mp h0
    have hd := mem_digits hc
    simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at hd
    have h1 : 48 ≤ c.toNat := hd.1
    have h2 : c.toNat ≤ 57 := hd.2
    have h3 : c.toUInt8.toNat = c.toNat := by
      simp only [Char.toUInt8, UInt32.toNat_toUInt8]
      exact Nat.mod_eq_of_lt (by have : c.val.toNat = c.toNat := rfl; omega)
    rw [e0] at h3
    simp at h3; omega

theorem natToBytes_injective {m n : Nat} (h : natToBytes m = natToBytes n) : m = n := by
  have back : ∀ k, (natToBytes k).map (fun b => Char.ofNat b.toNat) = Nat.toDigits 10 k := by
    intro k
    have e : (toString k).toList = Nat.toDigits 10 k := Nat.toList_repr
    rw [natToBytes, ascii, List.map_map, ← e]
    conv => rhs; rw [← List.map_id (toString k).toList]
    exact List.map_congr_left fun c hc => (digit_facts c (mem_digits hc)).1
  have := congrArg (Nat.ofDigitChars 10 · 0) ((back m).symm.trans ((congrArg _ h).trans (back n)))
  simpa using this

private theorem split_at {d : UInt8} : ∀ {a a' b b' : List UInt8}, d ∉ a → d ∉ a' →
    a ++ d :: b = a' ++ d :: b' → a = a' ∧ b = b'
  | [], [], _, _, _, _, h => ⟨rfl, by simpa using h⟩
  | [], x :: _, _, _, _, h', h => by simp at h h'; exact absurd h.1 h'.1
  | x :: _, [], _, _, h', _, h => by simp at h h'; exact absurd h.1.symm h'.1
  | x :: xs, y :: ys, _, _, h1, h2, h => by
    simp only [List.cons_append, List.cons.injEq, List.mem_cons, not_or] at h h1 h2
    obtain ⟨e1, e2⟩ := split_at h1.2 h2.2 h.2
    exact ⟨by rw [h.1, e1], e2⟩

/-- A Range header value names one range. -/
theorem rangeHeaderBytes_injective {f l f' l' : Nat}
    (h : rangeHeaderBytes f l = rangeHeaderBytes f' l') : f = f' ∧ l = l' := by
  simp only [rangeHeaderBytes, List.append_assoc] at h
  obtain ⟨h1, h2⟩ := split_at (dash_not_mem_natToBytes f) (dash_not_mem_natToBytes f')
    (List.append_cancel_left h)
  exact ⟨natToBytes_injective h1, natToBytes_injective h2⟩

end LeanS3Kraken.Spec
