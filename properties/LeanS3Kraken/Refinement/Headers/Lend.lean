module
import all Kraken.Separation
import Kraken.SeparationTactics
import all Kraken.Mem
public import LeanS3Kraken.Refinement.Headers.Contracts
open Std.ExtHashMap
@[expose] public section
namespace LeanS3Kraken.Refinement
open LeanS3Kraken.Assumptions Kraken.X64.Stack
/-- Memory that is only read can be lent to a function that wants exactly the string. -/
theorem Holds.lend {M : Mem 64 → Prop} {p : BitVec 64} {bs : List UInt8} (h : Holds M p bs) {R : Mem 64 → Prop} {m : Mem 64} (hm : (M ⋆ R) m) :
    ∃ X : Mem 64 → Prop, (Eq (bs.At p) ⋆ (X ⋆ R)) m ∧ ∀ (R' : Mem 64 → Prop) (m' : Mem 64), (Eq (bs.At p) ⋆ (X ⋆ R')) m' → (M ⋆ R') m' := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := hm
  obtain ⟨a, b, hu', hd', ha, _⟩ := h.2 m1 h1
  refine ⟨Eq b, ?_, ?_⟩
  · rw [← sep_assoc]
    exact ⟨m1, m2, hu, hd, ⟨a, b, hu', hd', ha, rfl⟩, h2⟩
  · intro R' m' hm'
    rw [← sep_assoc] at hm'
    refine sep_mono ?_ (fun _ h => h) hm'
    rintro x ⟨a', b', hu'', _, ha', hb'⟩
    have : x = m1 := by rw [← hu'', ← hu', ← ha', ← ha, ← hb']
    exact this ▸ h1


theorem Creds.elim {p : BitVec 64} {access secret token : List UInt8} {hv : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Creds p access secret token hv ⋆ R) m) : ∃ p1 p2 p3 : List UInt8, (access ++ 0 :: p1).length = 128 ∧ (secret ++ 0 :: p2).length = 128 ∧
      (token ++ 0 :: p3).length = 5120 ∧ ((Eq ((access ++ 0 :: p1).At p) ⋆ (Eq ((secret ++ 0 :: p2).At (p + 0x80#64)) ⋆ (Eq ((token ++ 0 :: p3).At (p + 0x100#64)) ⋆
      (Eq ((Int.toBytes 4 hv.toInt).At (p + 0x1500#64)) ⋆ Owned 12 (p + 0x1504#64))))) ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ⟨p1, p2, p3, h1, h2, h3, h4⟩, h5⟩ := hm
  exact ⟨p1, p2, p3, h1, h2, h3, m1, m2, hu, hd, h4, h5⟩

end LeanS3Kraken.Refinement
