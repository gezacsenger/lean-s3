module

/-
A ranged GET names the object the caller asked for, and no other.
-/
public import LeanS3Kraken.Implementation.GetRequest

public section

namespace LeanS3Kraken.Properties

open LeanS3Kraken.Spec
open LeanS3Kraken.Implementation
open LeanS3Kraken.Assumptions

theorem range_addressedTo (inp : RangeInput) (signing : List (List UInt8 × List UInt8)) :
    AddressedTo inp.region (buildRangeRequest inp signing) inp.bucket inp.key :=
  ⟨rfl, rfl⟩

theorem range_target_authenticity (inp : RangeInput) (signing : List (List UInt8 × List UInt8))
    (bucket key : List UInt8) :
    AddressedTo inp.region (buildRangeRequest inp signing) bucket key ↔
      bucket = inp.bucket ∧ key = inp.key :=
  ⟨fun h => h.unique (range_addressedTo inp signing),
   fun ⟨h, h'⟩ => h ▸ h' ▸ range_addressedTo inp signing⟩

end LeanS3Kraken.Properties
