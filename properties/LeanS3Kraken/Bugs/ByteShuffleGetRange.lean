module

/-
Demo: a client that swaps the ends of the Range header is proved wrong.

`buildRangeRequestSwapped` is `buildRangeRequest` with `first` and `last` swapped. It is a
made-up bug, to show that the theorem can tell a wrong client from a right one.
`buildRange_header_swapped_wrong` proves that `buildRange_header`, which holds of the real
request, is false for it: asked for bytes 0 to 1, it sends `bytes=1-0`.
-/
public import LeanS3Kraken.Implementation.GetRequest
public meta import LeanS3Kraken.Implementation.GetRequest

public section

namespace LeanS3Kraken.Bugs

open LeanS3Kraken.Spec
open LeanS3Kraken.Implementation

/-- The buggy `buildRangeRequest`: the Range header carries
    `bytes=LAST-FIRST` instead of `bytes=FIRST-LAST`. Every other field is
    identical to the correct client. -/
def buildRangeRequestSwapped (inp : RangeInput)
    (signing : List (List UInt8 × List UInt8)) : HttpRequest :=
  buildRangeRequest { inp with first := inp.last, last := inp.first } signing

/-- At `(first=0, last=1)` the swapped header differs from the correct one. -/
theorem rangeHeaderBytes_shuffle_witness :
    rangeHeaderBytes 0 1 ≠ rangeHeaderBytes 1 0 := by
  intro h
  exact absurd (rangeHeaderBytes_injective h) (by decide)

/-- `buildRange_header` is false for the swapped request. -/
theorem buildRange_header_swapped_wrong :
    ¬ ∀ (inp : RangeInput) (signing : List (List UInt8 × List UInt8)), (∀ p ∈ signing, p.1 ≠ hdrRange) →
      headerLookup (buildRangeRequestSwapped inp signing).headers hdrRange
        = some (rangeHeaderBytes inp.first inp.last) := by
  intro h
  have wrong := h (readRangeInput [] [] [] 0 2) [] (by simp)
  rw [buildRangeRequestSwapped, buildRange_header _ [] (by simp)] at wrong
  exact rangeHeaderBytes_shuffle_witness (Option.some.inj wrong).symm

end LeanS3Kraken.Bugs
