module

/-
The property a caller of `readRange` relies on: if it returns, the bytes in
the buffer are the bytes of the object that was asked for.
-/
public import LeanS3Kraken.Implementation.GetRequest
public import LeanS3Kraken.Assumptions.Transport

@[expose] public section

namespace LeanS3Kraken.Properties

open LeanS3Kraken.Spec
open LeanS3Kraken.Implementation
open LeanS3Kraken.Assumptions

private theorem foldl_sinkStep (cap : Nat) : ∀ (chunks : List (List UInt8)) (acc : List UInt8),
    acc.length ≤ cap →
    chunks.foldl (sinkStep cap) acc = acc ++ chunks.flatten.take (cap - acc.length)
  | [], acc, _ => by simp
  | c :: cs, acc, h => by
    have hl : (sinkStep cap acc c).length ≤ cap := by simp [sinkStep]; omega
    rw [List.foldl_cons, foldl_sinkStep cap cs _ hl]
    simp only [sinkStep, List.flatten_cons, List.take_append, List.append_assoc,
      List.length_append, List.length_take]
    congr 3
    omega

/-- However libcurl splits the body, the buffer ends up holding its first `cap` bytes. -/
theorem receive_eq_take (cap : Nat) (chunks : List (List UInt8)) :
    receive cap chunks = chunks.flatten.take cap := by
  simpa [receive] using foldl_sinkStep cap chunks [] (Nat.zero_le _)

/-- A returned read had status 206; every other status throws. -/
theorem returned_status {status : Nat} {bytes out : List UInt8}
    (h : finishRead status bytes = .returned out) : status = 206 ∧ out = bytes := by
  unfold finishRead at h
  split at h
  · exact ⟨‹_›, (ReadResult.returned.inj h).symm⟩
  · cases h

/-- **`readRange` returns the right bytes.** If `readRange(bucket, key, position, dst)`
    returns, the object exists and the returned bytes are its bytes from `position` on,
    as many as fit in `dst` or as the object has left. -/
theorem readRange_exact {region : List UInt8} {serve : Service} (s3 : S3Contract region serve)
    (st : S3State) (bucket key : List UInt8) (position cap : Nat) (hcap : 0 < cap)
    (signing : List (List UInt8 × List UInt8)) (hsign : ∀ p ∈ signing, p.1 ≠ hdrRange)
    (resp : HttpResponse)
    (hresp : resp = (serve st
      (buildRangeRequest (readRangeInput bucket key region position cap) signing)).1)
    (chunks : List (List UInt8)) (curl : CurlDelivers resp chunks)
    (out : List UInt8) (hret : finishRead resp.status (receive cap chunks) = .returned out) :
    ∃ bs, st.objects bucket key = some bs ∧ out = (bs.drop position).take cap := by
  subst hresp
  obtain ⟨hs, rfl⟩ := returned_status hret
  obtain ⟨bs, hobj, hbody⟩ := s3.partial_content st _ bucket key position (position + cap - 1)
    rfl ⟨rfl, rfl⟩ (buildRange_header _ signing hsign) hs
  refine ⟨bs, hobj, ?_⟩
  rw [receive_eq_take, curl, hbody, sliceBytes, show position + cap - 1 + 1 - position = cap by omega,
    List.take_take, Nat.min_self]

/-- The hypotheses of `readRange_exact` are met by a working service: against
    `refServe`, reading an existing object returns. -/
theorem readRange_returns {region : List UInt8} (st : S3State) (bucket key bs : List UInt8)
    (position cap : Nat) (signing : List (List UInt8 × List UInt8))
    (hsign : ∀ p ∈ signing, p.1 ≠ hdrRange) (hobj : st.objects bucket key = some bs)
    (resp : HttpResponse)
    (hresp : resp = (refServe region st
      (buildRangeRequest (readRangeInput bucket key region position cap) signing)).1)
    (chunks : List (List UInt8)) (_curl : CurlDelivers resp chunks) :
    ∃ out, finishRead resp.status (receive cap chunks) = .returned out := by
  have hs : resp.status = 206 := by
    rw [hresp, refServe_get (bucket := bucket) (key := key) rfl ⟨rfl, rfl⟩
      (buildRange_header _ signing hsign), hobj]
  exact ⟨_, by rw [finishRead, ite_eq_left hs]⟩

end LeanS3Kraken.Properties
