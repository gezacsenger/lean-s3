module

/-
Straight stretches of `add_field`, `pure_sign_result_free` and `sign_and_apply_headers`.
`hd_N` runs the code from the `N`th directive of the linked program to the next call,
branch or address load.
-/
import Kraken.SeparationTactics
import Kraken.Tactics
import Kraken.X64.Parser
import Kraken.X64.Sep
import Std.Tactic.BVDecide
public import LeanS3Kraken.Refinement.Headers.Stages

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Parser Kraken.X64.Stack Kraken.X64.SysV Std.ExtHashMap

@[expose] public section

namespace LeanS3Kraken.Refinement

open LeanS3Kraken.Spec LeanS3Kraken.Implementation LeanS3Kraken.Assumptions

set_option maxRecDepth 8000 in
/-- Parts of the frame `sign_and_apply_headers` does not touch. -/
def HGaps (S : BitVec 64) : Mem 64 → Prop := Owned 8 S ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x1c0#64) ⋆ (Owned 8 (S + 0x3710#64))))

/-- The frame of `sign_and_apply_headers`. `S` is the stack pointer after its prologue. -/
theorem headers_frame (d : Nat) (S : BitVec 64) (hd : d ≤ 2 ^ 33) : Reserve (d + 0x3750) (S + 0x3748#64) =
    Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (HGaps S ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 56 (S + 0x20#64) ⋆ (Owned 8 (S + 0x58#64) ⋆ (Owned 8 (S + 0x60#64) ⋆ (Owned 8 (S + 0x68#64) ⋆ (Owned 8 (S + 0x70#64) ⋆ (Owned 8 (S + 0x78#64) ⋆ (Owned 8 (S + 0x80#64) ⋆ (Owned 8 (S + 0x88#64) ⋆ (Owned 8 (S + 0x90#64) ⋆ (Owned 8 (S + 0x98#64) ⋆ (Owned 8 (S + 0xa0#64) ⋆ (Owned 8 (S + 0xa8#64) ⋆ (Owned 8 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xb8#64) ⋆ (Owned 256 (S + 0xc0#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (Owned 1 (S + 0x1d0#64) ⋆ (Owned 8191 (S + 0x1d1#64) ⋆ (Owned 16 (S + 0x21d0#64) ⋆ (Owned 32 (S + 0x21e0#64) ⋆ (Owned 5392 (S + 0x2200#64) ⋆ (Owned 8 (S + 0x3718#64) ⋆ (Owned 8 (S + 0x3720#64) ⋆ (Owned 8 (S + 0x3728#64) ⋆ (Owned 8 (S + 0x3730#64) ⋆ (Owned 8 (S + 0x3738#64) ⋆ (Owned 8 (S + 0x3740#64)))))))))))))))))))))))))))))))) := by
  have a0 : S + 0x3748#64 - BitVec.ofNat 64 (d + 0x3750) = S - 8#64 - BitVec.ofNat 64 d := by
    rw [BitVec.ofNat_add]; bv_omega
  have a1 : S - 8#64 - BitVec.ofNat 64 d + BitVec.ofNat 64 d = S - 8#64 := BitVec.sub_add_cancel _ _
  have a2 : S - 8#64 + BitVec.ofNat 64 8 = S := BitVec.sub_add_cancel _ _
  have b (x y n : Nat) (h : x + n = y) : S + BitVec.ofNat 64 x + BitVec.ofNat 64 n = S + BitVec.ofNat 64 y := by
    subst h; rw [BitVec.add_assoc, BitVec.ofNat_add]
  show Owned (d + 0x3750) _ = _
  rw [a0, Owned.split d 0x3750 _ (by omega), a1,
    show Owned 0x3750 (S - 8#64) = Owned (8 + (8 + (8 + (8 + (8 + (56 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (256 + (8 + (8 + (1 + (8191 + (16 + (32 + (5392 + (8 + (8 + (8 + (8 + (8 + (8 + 8))))))))))))))))))))))))))))))))) (S - 8#64) from rfl,
    Owned.split 8 _ _ (by omega),
    a2,
    Owned.split 8 _ _ (by omega),
    Owned.split 8 _ _ (by omega),
    b 0x8 0x10 8 rfl,
    Owned.split 8 _ _ (by omega),
    b 0x10 0x18 8 rfl,
    Owned.split 8 _ _ (by omega),
    b 0x18 0x20 8 rfl,
    Owned.split 56 _ _ (by omega),
    b 0x20 0x58 56 rfl,
    Owned.split 8 _ _ (by omega),
    b 0x58 0x60 8 rfl,
    Owned.split 8 _ _ (by omega),
    b 0x60 0x68 8 rfl,
    Owned.split 8 _ _ (by omega),
    b 0x68 0x70 8 rfl,
    Owned.split 8 _ _ (by omega),
    b 0x70 0x78 8 rfl,
    Owned.split 8 _ _ (by omega),
    b 0x78 0x80 8 rfl,
    Owned.split 8 _ _ (by omega),
    b 0x80 0x88 8 rfl,
    Owned.split 8 _ _ (by omega),
    b 0x88 0x90 8 rfl,
    Owned.split 8 _ _ (by omega),
    b 0x90 0x98 8 rfl,
    Owned.split 8 _ _ (by omega),
    b 0x98 0xa0 8 rfl,
    Owned.split 8 _ _ (by omega),
    b 0xa0 0xa8 8 rfl,
    Owned.split 8 _ _ (by omega),
    b 0xa8 0xb0 8 rfl,
    Owned.split 8 _ _ (by omega),
    b 0xb0 0xb8 8 rfl,
    Owned.split 8 _ _ (by omega),
    b 0xb8 0xc0 8 rfl,
    Owned.split 256 _ _ (by omega),
    b 0xc0 0x1c0 256 rfl,
    Owned.split 8 _ _ (by omega),
    b 0x1c0 0x1c8 8 rfl,
    Owned.split 8 _ _ (by omega),
    b 0x1c8 0x1d0 8 rfl,
    Owned.split 1 _ _ (by omega),
    b 0x1d0 0x1d1 1 rfl,
    Owned.split 8191 _ _ (by omega),
    b 0x1d1 0x21d0 8191 rfl,
    Owned.split 16 _ _ (by omega),
    b 0x21d0 0x21e0 16 rfl,
    Owned.split 32 _ _ (by omega),
    b 0x21e0 0x2200 32 rfl,
    Owned.split 5392 _ _ (by omega),
    b 0x2200 0x3710 5392 rfl,
    Owned.split 8 _ _ (by omega),
    b 0x3710 0x3718 8 rfl,
    Owned.split 8 _ _ (by omega),
    b 0x3718 0x3720 8 rfl,
    Owned.split 8 _ _ (by omega),
    b 0x3720 0x3728 8 rfl,
    Owned.split 8 _ _ (by omega),
    b 0x3728 0x3730 8 rfl,
    Owned.split 8 _ _ (by omega),
    b 0x3730 0x3738 8 rfl,
    Owned.split 8 _ _ (by omega),
    b 0x3738 0x3740 8 rfl]
  simp only [Reserve, HGaps]
  ac_rfl

theorem creds_join (S : BitVec 64) : Owned 0x1510 (S + 0x2200#64) = Owned 128 (S + 0x2200#64) ⋆ (Owned 128 (S + 0x2280#64) ⋆ (Owned 5120 (S + 0x2300#64) ⋆ (Owned 4 (S + 0x3700#64) ⋆ (Owned 12 (S + 0x3704#64))))) := by
  have b (x y n : Nat) (h : x + n = y) : S + BitVec.ofNat 64 x + BitVec.ofNat 64 n = S + BitVec.ofNat 64 y := by
    subst h; rw [BitVec.add_assoc, BitVec.ofNat_add]
  rw [show Owned 0x1510 (S + 0x2200#64) = Owned (128 + (128 + (5120 + (4 + 12)))) (S + 0x2200#64) from rfl, Owned.split 128 _ _ (by omega), b 0x2200 0x2280 128 rfl,
    Owned.split 128 _ _ (by omega), b 0x2280 0x2300 128 rfl, Owned.split 5120 _ _ (by omega), b 0x2300 0x3700 5120 rfl, Owned.split 4 _ _ (by omega), b 0x3700 0x3704 4 rfl]

theorem encoded_nonzero (key : List UInt8) : 0 ∉ encodeBytes key := by
  have h : ∀ b : BitVec 8, 0 ∉ encodeByte (UInt8.ofNat b.toNat) := by decide +kernel
  intro hm
  obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp hm
  exact h c.toBitVec (by simpa using hc)

theorem host_nonzero {b r : List UInt8} (hb : 0 ∉ b) (hr : 0 ∉ r) : 0 ∉ hostName b r := by
  have h1 : (0 : UInt8) ∉ ascii ".s3." := by decide
  have h2 : (0 : UInt8) ∉ ascii ".amazonaws.com" := by decide
  simp only [hostName, List.mem_append, not_or]; exact ⟨⟨⟨hb, h1⟩, hr⟩, h2⟩

/-- The pointers in the request lead to what is to be signed. -/
theorem header_fields (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] {w : World} (lit : HeaderLiterals w ext) (M : Mem 64 → Prop)
    (S mp bk rg sh tk : BitVec 64) (method bucket key region sha ts access secret token p1 p2 p3 p4 p5 q1 q2 : List UInt8) (T : Option (List UInt8))
    (hmp : Str w M mp method) (hbk : 0 ∉ bucket) (hrg : Str w M rg region) (hsh : Str w M sh sha) (hts : 0 ∉ ts)
    (ha : 0 ∉ access) (hs : 0 ∉ secret) (ht : 0 ∉ token) (hS : S + 0x2300#64 ≠ 0#64)
    (hT : (tk = 0#64 ∧ T = none) ∨ (tk = S + 0x2300#64 ∧ T = some token))
    (h1 : (access ++ 0 :: p1).length = 128) (h2 : (secret ++ 0 :: p2).length = 128) (h3 : (token ++ 0 :: p3).length = 5120)
    (h4 : (0x2F :: encodeBytes key ++ 0 :: p4).length = 0x2000) (h5 : (hostName bucket region ++ 0 :: p5).length = 256)
    (h6 : (ts ++ 0 :: q1).length = 32) (h7 : (ts.take 8 ++ 0 :: q2).length = 16) :
    Fields w (M ⋆ (Eq ((hostName bucket region ++ 0 :: p5).At (S + 0xc0#64)) ⋆ (Eq ((0x2F :: encodeBytes key ++ 0 :: p4).At (S + 0x1d0#64)) ⋆ (Eq ((ts ++ 0 :: q1).At (S + 0x21e0#64)) ⋆ (Eq ((ts.take 8 ++ 0 :: q2).At (S + 0x21d0#64)) ⋆ (Eq ((access ++ 0 :: p1).At (S + 0x2200#64)) ⋆ (Eq ((secret ++ 0 :: p2).At (S + 0x2280#64)) ⋆ (Eq ((token ++ 0 :: p3).At (S + 0x2300#64)))))))))) (reqPtrs ext S mp rg sh tk)
      (objectInput method bucket key region sha ts access secret (T.getD [])) where
  method := by rw [show (M ⋆ (Eq ((hostName bucket region ++ 0 :: p5).At (S + 0xc0#64)) ⋆ (Eq ((0x2F :: encodeBytes key ++ 0 :: p4).At (S + 0x1d0#64)) ⋆ (Eq ((ts ++ 0 :: q1).At (S + 0x21e0#64)) ⋆ (Eq ((ts.take 8 ++ 0 :: q2).At (S + 0x21d0#64)) ⋆ (Eq ((access ++ 0 :: p1).At (S + 0x2200#64)) ⋆ (Eq ((secret ++ 0 :: p2).At (S + 0x2280#64)) ⋆ (Eq ((token ++ 0 :: p3).At (S + 0x2300#64)))))))))) = M ⋆ (Eq ((hostName bucket region ++ 0 :: p5).At (S + 0xc0#64)) ⋆ (Eq ((0x2F :: encodeBytes key ++ 0 :: p4).At (S + 0x1d0#64)) ⋆ (Eq ((ts ++ 0 :: q1).At (S + 0x21e0#64)) ⋆ (Eq ((ts.take 8 ++ 0 :: q2).At (S + 0x21d0#64)) ⋆ (Eq ((access ++ 0 :: p1).At (S + 0x2200#64)) ⋆ (Eq ((secret ++ 0 :: p2).At (S + 0x2280#64)) ⋆ (Eq ((token ++ 0 :: p3).At (S + 0x2300#64))))))))) from rfl]; exact hmp.frame _
  host := by rw [show (M ⋆ (Eq ((hostName bucket region ++ 0 :: p5).At (S + 0xc0#64)) ⋆ (Eq ((0x2F :: encodeBytes key ++ 0 :: p4).At (S + 0x1d0#64)) ⋆ (Eq ((ts ++ 0 :: q1).At (S + 0x21e0#64)) ⋆ (Eq ((ts.take 8 ++ 0 :: q2).At (S + 0x21d0#64)) ⋆ (Eq ((access ++ 0 :: p1).At (S + 0x2200#64)) ⋆ (Eq ((secret ++ 0 :: p2).At (S + 0x2280#64)) ⋆ (Eq ((token ++ 0 :: p3).At (S + 0x2300#64)))))))))) = (M ⋆ (Eq ((0x2F :: encodeBytes key ++ 0 :: p4).At (S + 0x1d0#64)) ⋆ (Eq ((ts ++ 0 :: q1).At (S + 0x21e0#64)) ⋆ (Eq ((ts.take 8 ++ 0 :: q2).At (S + 0x21d0#64)) ⋆ (Eq ((access ++ 0 :: p1).At (S + 0x2200#64)) ⋆ (Eq ((secret ++ 0 :: p2).At (S + 0x2280#64)) ⋆ (Eq ((token ++ 0 :: p3).At (S + 0x2300#64))))))))) ⋆ Eq ((hostName bucket region ++ 0 :: p5).At (S + 0xc0#64)) from by ac_rfl]; exact str_buf w _ _ _ _ (host_nonzero hbk hrg.1) (by rw [h5]; decide)
  path := by rw [show (M ⋆ (Eq ((hostName bucket region ++ 0 :: p5).At (S + 0xc0#64)) ⋆ (Eq ((0x2F :: encodeBytes key ++ 0 :: p4).At (S + 0x1d0#64)) ⋆ (Eq ((ts ++ 0 :: q1).At (S + 0x21e0#64)) ⋆ (Eq ((ts.take 8 ++ 0 :: q2).At (S + 0x21d0#64)) ⋆ (Eq ((access ++ 0 :: p1).At (S + 0x2200#64)) ⋆ (Eq ((secret ++ 0 :: p2).At (S + 0x2280#64)) ⋆ (Eq ((token ++ 0 :: p3).At (S + 0x2300#64)))))))))) = (M ⋆ (Eq ((hostName bucket region ++ 0 :: p5).At (S + 0xc0#64)) ⋆ (Eq ((ts ++ 0 :: q1).At (S + 0x21e0#64)) ⋆ (Eq ((ts.take 8 ++ 0 :: q2).At (S + 0x21d0#64)) ⋆ (Eq ((access ++ 0 :: p1).At (S + 0x2200#64)) ⋆ (Eq ((secret ++ 0 :: p2).At (S + 0x2280#64)) ⋆ (Eq ((token ++ 0 :: p3).At (S + 0x2300#64))))))))) ⋆ Eq ((0x2F :: encodeBytes key ++ 0 :: p4).At (S + 0x1d0#64)) from by ac_rfl]; exact str_buf w _ _ _ _ (by simp only [List.mem_cons, not_or]; exact ⟨by decide, encoded_nonzero key⟩) (by rw [h4]; decide)
  query := .const _ lit.noQuery (by show 0 ∉ ([] : List UInt8); simp)
  amzDate := by rw [show (M ⋆ (Eq ((hostName bucket region ++ 0 :: p5).At (S + 0xc0#64)) ⋆ (Eq ((0x2F :: encodeBytes key ++ 0 :: p4).At (S + 0x1d0#64)) ⋆ (Eq ((ts ++ 0 :: q1).At (S + 0x21e0#64)) ⋆ (Eq ((ts.take 8 ++ 0 :: q2).At (S + 0x21d0#64)) ⋆ (Eq ((access ++ 0 :: p1).At (S + 0x2200#64)) ⋆ (Eq ((secret ++ 0 :: p2).At (S + 0x2280#64)) ⋆ (Eq ((token ++ 0 :: p3).At (S + 0x2300#64)))))))))) = (M ⋆ (Eq ((hostName bucket region ++ 0 :: p5).At (S + 0xc0#64)) ⋆ (Eq ((0x2F :: encodeBytes key ++ 0 :: p4).At (S + 0x1d0#64)) ⋆ (Eq ((ts.take 8 ++ 0 :: q2).At (S + 0x21d0#64)) ⋆ (Eq ((access ++ 0 :: p1).At (S + 0x2200#64)) ⋆ (Eq ((secret ++ 0 :: p2).At (S + 0x2280#64)) ⋆ (Eq ((token ++ 0 :: p3).At (S + 0x2300#64))))))))) ⋆ Eq ((ts ++ 0 :: q1).At (S + 0x21e0#64)) from by ac_rfl]; exact str_buf w _ _ _ _ hts (by rw [h6]; decide)
  dateStamp := by rw [show (M ⋆ (Eq ((hostName bucket region ++ 0 :: p5).At (S + 0xc0#64)) ⋆ (Eq ((0x2F :: encodeBytes key ++ 0 :: p4).At (S + 0x1d0#64)) ⋆ (Eq ((ts ++ 0 :: q1).At (S + 0x21e0#64)) ⋆ (Eq ((ts.take 8 ++ 0 :: q2).At (S + 0x21d0#64)) ⋆ (Eq ((access ++ 0 :: p1).At (S + 0x2200#64)) ⋆ (Eq ((secret ++ 0 :: p2).At (S + 0x2280#64)) ⋆ (Eq ((token ++ 0 :: p3).At (S + 0x2300#64)))))))))) = (M ⋆ (Eq ((hostName bucket region ++ 0 :: p5).At (S + 0xc0#64)) ⋆ (Eq ((0x2F :: encodeBytes key ++ 0 :: p4).At (S + 0x1d0#64)) ⋆ (Eq ((ts ++ 0 :: q1).At (S + 0x21e0#64)) ⋆ (Eq ((access ++ 0 :: p1).At (S + 0x2200#64)) ⋆ (Eq ((secret ++ 0 :: p2).At (S + 0x2280#64)) ⋆ (Eq ((token ++ 0 :: p3).At (S + 0x2300#64))))))))) ⋆ Eq ((ts.take 8 ++ 0 :: q2).At (S + 0x21d0#64)) from by ac_rfl]; exact str_buf w _ _ _ _ (fun h => hts (List.mem_of_mem_take h)) (by rw [h7]; decide)
  region := by rw [show (M ⋆ (Eq ((hostName bucket region ++ 0 :: p5).At (S + 0xc0#64)) ⋆ (Eq ((0x2F :: encodeBytes key ++ 0 :: p4).At (S + 0x1d0#64)) ⋆ (Eq ((ts ++ 0 :: q1).At (S + 0x21e0#64)) ⋆ (Eq ((ts.take 8 ++ 0 :: q2).At (S + 0x21d0#64)) ⋆ (Eq ((access ++ 0 :: p1).At (S + 0x2200#64)) ⋆ (Eq ((secret ++ 0 :: p2).At (S + 0x2280#64)) ⋆ (Eq ((token ++ 0 :: p3).At (S + 0x2300#64)))))))))) = M ⋆ (Eq ((hostName bucket region ++ 0 :: p5).At (S + 0xc0#64)) ⋆ (Eq ((0x2F :: encodeBytes key ++ 0 :: p4).At (S + 0x1d0#64)) ⋆ (Eq ((ts ++ 0 :: q1).At (S + 0x21e0#64)) ⋆ (Eq ((ts.take 8 ++ 0 :: q2).At (S + 0x21d0#64)) ⋆ (Eq ((access ++ 0 :: p1).At (S + 0x2200#64)) ⋆ (Eq ((secret ++ 0 :: p2).At (S + 0x2280#64)) ⋆ (Eq ((token ++ 0 :: p3).At (S + 0x2300#64))))))))) from rfl]; exact hrg.frame _
  service := .const _ lit.service (by show 0 ∉ ascii "s3"; decide)
  accessKey := by rw [show (M ⋆ (Eq ((hostName bucket region ++ 0 :: p5).At (S + 0xc0#64)) ⋆ (Eq ((0x2F :: encodeBytes key ++ 0 :: p4).At (S + 0x1d0#64)) ⋆ (Eq ((ts ++ 0 :: q1).At (S + 0x21e0#64)) ⋆ (Eq ((ts.take 8 ++ 0 :: q2).At (S + 0x21d0#64)) ⋆ (Eq ((access ++ 0 :: p1).At (S + 0x2200#64)) ⋆ (Eq ((secret ++ 0 :: p2).At (S + 0x2280#64)) ⋆ (Eq ((token ++ 0 :: p3).At (S + 0x2300#64)))))))))) = (M ⋆ (Eq ((hostName bucket region ++ 0 :: p5).At (S + 0xc0#64)) ⋆ (Eq ((0x2F :: encodeBytes key ++ 0 :: p4).At (S + 0x1d0#64)) ⋆ (Eq ((ts ++ 0 :: q1).At (S + 0x21e0#64)) ⋆ (Eq ((ts.take 8 ++ 0 :: q2).At (S + 0x21d0#64)) ⋆ (Eq ((secret ++ 0 :: p2).At (S + 0x2280#64)) ⋆ (Eq ((token ++ 0 :: p3).At (S + 0x2300#64))))))))) ⋆ Eq ((access ++ 0 :: p1).At (S + 0x2200#64)) from by ac_rfl]; exact str_buf w _ _ _ _ ha (by rw [h1]; decide)
  secretKey := by rw [show (M ⋆ (Eq ((hostName bucket region ++ 0 :: p5).At (S + 0xc0#64)) ⋆ (Eq ((0x2F :: encodeBytes key ++ 0 :: p4).At (S + 0x1d0#64)) ⋆ (Eq ((ts ++ 0 :: q1).At (S + 0x21e0#64)) ⋆ (Eq ((ts.take 8 ++ 0 :: q2).At (S + 0x21d0#64)) ⋆ (Eq ((access ++ 0 :: p1).At (S + 0x2200#64)) ⋆ (Eq ((secret ++ 0 :: p2).At (S + 0x2280#64)) ⋆ (Eq ((token ++ 0 :: p3).At (S + 0x2300#64)))))))))) = (M ⋆ (Eq ((hostName bucket region ++ 0 :: p5).At (S + 0xc0#64)) ⋆ (Eq ((0x2F :: encodeBytes key ++ 0 :: p4).At (S + 0x1d0#64)) ⋆ (Eq ((ts ++ 0 :: q1).At (S + 0x21e0#64)) ⋆ (Eq ((ts.take 8 ++ 0 :: q2).At (S + 0x21d0#64)) ⋆ (Eq ((access ++ 0 :: p1).At (S + 0x2200#64)) ⋆ (Eq ((token ++ 0 :: p3).At (S + 0x2300#64))))))))) ⋆ Eq ((secret ++ 0 :: p2).At (S + 0x2280#64)) from by ac_rfl]; exact str_buf w _ _ _ _ hs (by rw [h2]; decide)
  sessionToken := by
    rcases hT with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
    · refine .inr ⟨hS, ht, ?_⟩
      show Holds _ (S + 0x2300#64) (token ++ [0])
      rw [show (M ⋆ (Eq ((hostName bucket region ++ 0 :: p5).At (S + 0xc0#64)) ⋆ (Eq ((0x2F :: encodeBytes key ++ 0 :: p4).At (S + 0x1d0#64)) ⋆ (Eq ((ts ++ 0 :: q1).At (S + 0x21e0#64)) ⋆ (Eq ((ts.take 8 ++ 0 :: q2).At (S + 0x21d0#64)) ⋆ (Eq ((access ++ 0 :: p1).At (S + 0x2200#64)) ⋆ (Eq ((secret ++ 0 :: p2).At (S + 0x2280#64)) ⋆ (Eq ((token ++ 0 :: p3).At (S + 0x2300#64)))))))))) = (M ⋆ (Eq ((hostName bucket region ++ 0 :: p5).At (S + 0xc0#64)) ⋆ (Eq ((0x2F :: encodeBytes key ++ 0 :: p4).At (S + 0x1d0#64)) ⋆ (Eq ((ts ++ 0 :: q1).At (S + 0x21e0#64)) ⋆ (Eq ((ts.take 8 ++ 0 :: q2).At (S + 0x21d0#64)) ⋆ (Eq ((access ++ 0 :: p1).At (S + 0x2200#64)) ⋆ (Eq ((secret ++ 0 :: p2).At (S + 0x2280#64))))))))) ⋆ Eq ((token ++ 0 :: p3).At (S + 0x2300#64)) from by ac_rfl, show token ++ 0 :: p3 = (token ++ [0]) ++ p3 from by simp]
      exact holds_buf _ _ _ _ (by simp at h3 ⊢; omega)
  payloadHash := by rw [show (M ⋆ (Eq ((hostName bucket region ++ 0 :: p5).At (S + 0xc0#64)) ⋆ (Eq ((0x2F :: encodeBytes key ++ 0 :: p4).At (S + 0x1d0#64)) ⋆ (Eq ((ts ++ 0 :: q1).At (S + 0x21e0#64)) ⋆ (Eq ((ts.take 8 ++ 0 :: q2).At (S + 0x21d0#64)) ⋆ (Eq ((access ++ 0 :: p1).At (S + 0x2200#64)) ⋆ (Eq ((secret ++ 0 :: p2).At (S + 0x2280#64)) ⋆ (Eq ((token ++ 0 :: p3).At (S + 0x2300#64)))))))))) = M ⋆ (Eq ((hostName bucket region ++ 0 :: p5).At (S + 0xc0#64)) ⋆ (Eq ((0x2F :: encodeBytes key ++ 0 :: p4).At (S + 0x1d0#64)) ⋆ (Eq ((ts ++ 0 :: q1).At (S + 0x21e0#64)) ⋆ (Eq ((ts.take 8 ++ 0 :: q2).At (S + 0x21d0#64)) ⋆ (Eq ((access ++ 0 :: p1).At (S + 0x2200#64)) ⋆ (Eq ((secret ++ 0 :: p2).At (S + 0x2280#64)) ⋆ (Eq ((token ++ 0 :: p3).At (S + 0x2300#64))))))))) from rfl]; exact hsh.frame _


end LeanS3Kraken.Refinement
