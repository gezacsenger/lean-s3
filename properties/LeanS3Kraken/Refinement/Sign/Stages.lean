module

/-
`pure_sign_request` in stages, each from one point of the code to the next: the header
lines, the canonical request and its hash, the string to sign, the key buffer, the chain of
HMACs, and the header value. Every check that can fail leads to `return -1`.
-/
import Kraken.SeparationTactics
import Kraken.Tactics
import Kraken.X64.Parser
import Kraken.X64.Sep
import Std.Tactic.BVDecide
public import LeanS3Kraken.Refinement.Sign.StepsBefore
public import LeanS3Kraken.Refinement.Sign.StepsAfter

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Parser Kraken.X64.Stack Kraken.X64.SysV Std.ExtHashMap

@[expose] public section

namespace LeanS3Kraken.Refinement

open LeanS3Kraken.Spec LeanS3Kraken.Implementation LeanS3Kraken.Assumptions

/-- The stack below the frame: the place of a return address, and what the callees may use. -/
def Low (e : Nat) (S : BitVec 64) : Mem 64 → Prop := Owned 8 (S - 8#64) ⋆ Reserve (e + 32) (S - 8#64)

theorem low_open (e : Nat) (S : BitVec 64) (he : e ≤ 2 ^ 32) : Low e S =
    Owned 8 (S - 8#64) ⋆ (Owned 8 (S - 16#64) ⋆ (Owned 8 (S - 24#64) ⋆ (Owned 8 (S - 32#64) ⋆ (Owned 8 (S - 40#64) ⋆ Reserve e (S - 40#64))))) := by
  rw [Low, reserve_split e S he]

theorem reserve_two (e : Nat) (S : BitVec 64) (he : e ≤ 2 ^ 32) : Reserve (e + 16) (S - 24#64) =
    Owned 8 (S - 32#64) ⋆ (Owned 8 (S - 40#64) ⋆ Reserve e (S - 40#64)) := by
  have h := reserve16 e (S - 24#64) (by omega)
  rw [show S - 24#64 - 16#64 = S - 40#64 from by bv_omega, show S - 24#64 - 8#64 = S - 32#64 from by bv_omega] at h
  rw [h]; ac_rfl

theorem sub_add (S x y z : BitVec 64) (h : y - x = z) : S - x + y = S + z := by subst h; bv_omega
theorem sub_sub' (S x y z : BitVec 64) (h : x + y = z) : S - x - y = S - z := by subst h; bv_omega
theorem sub_addl (S x y z : BitVec 64) (h : x - y = z) : S - x + y = S - z := by subst h; bv_omega

/-- The parts of the frame no variable uses. -/
def Gaps (S : BitVec 64) : Mem 64 → Prop := Owned 15 (S + 0x61#64) ⋆ (Owned 15 (S + 0x411#64) ⋆ Owned 8 (S + 0xa520#64))

/-- The local variables: `h`, `sig_hex`, `sig`, `k2`, `k1`, `secret_with_prefix`, `sts`,
    `creq_hash`, `creq`, `signed_hdr`, `cheaders`. -/
theorem locals (S : BitVec 64) : Owned 0xa528 S =
    Owned 32 S ⋆ (Owned 65 (S + 0x20#64) ⋆ (Owned 32 (S + 0x70#64) ⋆ (Owned 32 (S + 0x90#64) ⋆ (Owned 32 (S + 0xb0#64) ⋆
    (Owned 256 (S + 0xd0#64) ⋆ (Owned 512 (S + 0x1d0#64) ⋆ (Owned 65 (S + 0x3d0#64) ⋆ (Owned 32768 (S + 0x420#64) ⋆
    (Owned 256 (S + 0x8420#64) ⋆ (Owned 8192 (S + 0x8520#64) ⋆ Gaps S)))))))))) := by
  have b (x y n : Nat) (h : x + n = y) : S + BitVec.ofNat 64 x + BitVec.ofNat 64 n = S + BitVec.ofNat 64 y := by
    subst h; rw [BitVec.add_assoc, BitVec.ofNat_add]
  rw [show Owned 0xa528 S = Owned (32 + (65 + (15 + (32 + (32 + (32 + (256 + (512 + (65 + (15 + (32768 + (256 + (8192 + 8))))))))))))) S from rfl,
    Owned.split 32 _ _ (by omega), Owned.split 65 _ _ (by omega), b 0x20 0x61 65 rfl, Owned.split 15 _ _ (by omega), b 0x61 0x70 15 rfl,
    Owned.split 32 _ _ (by omega), b 0x70 0x90 32 rfl, Owned.split 32 _ _ (by omega), b 0x90 0xb0 32 rfl,
    Owned.split 32 _ _ (by omega), b 0xb0 0xd0 32 rfl, Owned.split 256 _ _ (by omega), b 0xd0 0x1d0 256 rfl,
    Owned.split 512 _ _ (by omega), b 0x1d0 0x3d0 512 rfl, Owned.split 65 _ _ (by omega), b 0x3d0 0x411 65 rfl,
    Owned.split 15 _ _ (by omega), b 0x411 0x420 15 rfl, Owned.split 32768 _ _ (by omega), b 0x420 0x8420 32768 rfl,
    Owned.split 256 _ _ (by omega), b 0x8420 0x8520 256 rfl, Owned.split 8192 _ _ (by omega), b 0x8520 0xa520 8192 rfl, Gaps]
  ac_rfl

/-- A string at the start of a buffer. -/
theorem str_buf (w : World) (M : Mem 64 → Prop) (p : BitVec 64) (s pad : List UInt8) (h0 : 0 ∉ s) (hl : (s ++ 0 :: pad).length ≤ 2 ^ 64) :
    Str w (M ⋆ Eq ((s ++ 0 :: pad).At p)) p s := by
  refine ⟨h0, .inr ?_⟩
  have e : s ++ 0 :: pad = (s ++ [0]) ++ pad := by simp
  have := holds_self p (s ++ 0 :: pad) M hl
  rw [e] at this ⊢
  exact this.take

/-- A string at the start of a buffer, without its terminator. -/
theorem holds_buf (M : Mem 64 → Prop) (p : BitVec 64) (s pad : List UInt8) (hl : (s ++ pad).length ≤ 2 ^ 64) :
    Holds (M ⋆ Eq ((s ++ pad).At p)) p s :=
  (holds_self p (s ++ pad) M hl).take

theorem small_neg (x : BitVec 32) (h : x.toInt < 0) : 2 ^ 31 ≤ x.toNat := by
  rw [BitVec.toInt_eq_toNat_cond] at h; split at h <;> omega

/-- What the checks after `snprintf` establish. -/
theorem fitted {F : Prop} {r : BitVec 32} {text out : List UInt8} {n : Nat} (hn : 0 < n) (hn' : n ≤ 2 ^ 31) (h : ¬n - 1 < r.toNat)
    (ho : (r.toInt < 0 ∧ (F ∨ 2 ^ 31 ≤ text.length)) ∨ (text.length < 2 ^ 31 ∧ r = .ofNat 32 text.length ∧ ∃ pad, out = text.take (n - 1) ++ 0 :: pad)) :
    text.length < n ∧ r = .ofNat 32 text.length ∧ ∃ pad, out = text ++ 0 :: pad := by
  rcases ho with ⟨ho, -⟩ | ⟨h1, h2, pad, h3⟩
  · have := small_neg r ho; omega
  · have : r.toNat = text.length := by rw [h2]; simp; omega
    exact ⟨by omega, h2, pad, by rw [h3, List.take_of_length_le (by omega)]⟩

/-- What a failed check means: `snprintf` failed, or the text is too long for the buffer. -/
theorem unfitted {F : Prop} {r : BitVec 32} {text out : List UInt8} {n : Nat} (hn' : n ≤ 2 ^ 31) (h : n - 1 < r.toNat)
    (ho : (r.toInt < 0 ∧ (F ∨ 2 ^ 31 ≤ text.length)) ∨ (text.length < 2 ^ 31 ∧ r = .ofNat 32 text.length ∧ ∃ pad, out = text.take (n - 1) ++ 0 :: pad)) :
    F ∨ n ≤ text.length := by
  rcases ho with ⟨-, ho⟩ | ⟨h1, h2, -⟩
  · exact ho.imp_right (by omega)
  · have : r.toNat = text.length := by rw [h2]; simp; omega
    exact .inr (by omega)

theorem trunc32 (n : Nat) (r : BitVec 32) (h : r = .ofNat 32 n) : (r.setWidth 64).setWidth 32 = .ofNat 32 n := by
  subst h; apply BitVec.eq_of_toNat_eq; simp

/-- `signed_hdr` is written in pieces. -/
theorem short_split (S : BitVec 64) : Owned 256 (S + 0x8420#64) =
    Owned 8 (S + 0x8420#64) ⋆ (Owned 8 (S + 0x8428#64) ⋆ (Owned 8 (S + 0x8430#64) ⋆ (Owned 8 (S + 0x8438#64) ⋆ (Owned 4 (S + 0x8440#64) ⋆ (Owned 1 (S + 0x8444#64) ⋆ (Owned 219 (S + 0x8445#64))))))) := by
  have b (x y n : Nat) (h : x + n = y) : S + BitVec.ofNat 64 x + BitVec.ofNat 64 n = S + BitVec.ofNat 64 y := by
    subst h; rw [BitVec.add_assoc, BitVec.ofNat_add]
  rw [show Owned 256 (S + 0x8420#64) = Owned (8 + (8 + (8 + (8 + (4 + (1 + 219)))))) (S + 0x8420#64) from rfl,
    Owned.split 8 _ _ (by omega), b 0x8420 0x8428 8 rfl, Owned.split 8 _ _ (by omega), b 0x8428 0x8430 8 rfl, Owned.split 8 _ _ (by omega), b 0x8430 0x8438 8 rfl, Owned.split 8 _ _ (by omega), b 0x8438 0x8440 8 rfl, Owned.split 4 _ _ (by omega), b 0x8440 0x8444 4 rfl, Owned.split 1 _ _ (by omega), b 0x8444 0x8445 1 rfl]
theorem short_join (S : BitVec 64) (pad : List UInt8) (hp : pad.length = 219) :
    Word 0x612d783b74736f68#64 (S + 0x8420#64) ⋆ (Word 0x65746e6f632d7a6d#64 (S + 0x8428#64) ⋆ (Word 0x35326168732d746e#64 (S + 0x8430#64) ⋆ (Word 0x2d7a6d612d783b36#64 (S + 0x8438#64) ⋆ (Eq ((Int.toBytes 4 (0x65746164#32).toInt).At (S + 0x8440#64)) ⋆ (Eq ((Int.toBytes 1 (0x0#8).toInt).At (S + 0x8444#64)) ⋆ (Eq (pad.At (S + 0x8445#64)))))))) =
    Eq ((ascii "host;x-amz-content-sha256;x-amz-date" ++ 0 :: pad).At (S + 0x8420#64)) := by
  have e : ascii "host;x-amz-content-sha256;x-amz-date" ++ 0 :: pad =
      Int.toBytes 8 (0x612d783b74736f68#64).toInt ++ (Int.toBytes 8 (0x65746e6f632d7a6d#64).toInt ++ (Int.toBytes 8 (0x35326168732d746e#64).toInt ++ (Int.toBytes 8 (0x2d7a6d612d783b36#64).toInt ++ (Int.toBytes 4 (0x65746164#32).toInt ++ (Int.toBytes 1 (0x0#8).toInt ++ (pad)))))) := by
    have : ascii "host;x-amz-content-sha256;x-amz-date" ++ [0] =
      Int.toBytes 8 (0x612d783b74736f68#64).toInt ++ (Int.toBytes 8 (0x65746e6f632d7a6d#64).toInt ++ (Int.toBytes 8 (0x35326168732d746e#64).toInt ++ (Int.toBytes 8 (0x2d7a6d612d783b36#64).toInt ++ (Int.toBytes 4 (0x65746164#32).toInt ++ (Int.toBytes 1 (0x0#8).toInt))))) := by decide +kernel
    rw [show ∀ l : List UInt8, l ++ 0 :: pad = (l ++ [0]) ++ pad from fun l => by simp, this]; simp only [List.append_assoc]
  rw [e, Mem.At_append_sep _ _ _ (by simp [Int.toBytes_length, hp]), Mem.At_append_sep _ _ _ (by simp [Int.toBytes_length, hp]), Mem.At_append_sep _ _ _ (by simp [Int.toBytes_length, hp]), Mem.At_append_sep _ _ _ (by simp [Int.toBytes_length, hp]), Mem.At_append_sep _ _ _ (by simp [Int.toBytes_length, hp]), Mem.At_append_sep _ _ _ (by simp [Int.toBytes_length, hp])]
  simp only [Int.toBytes_length, BitVec.add_assoc]
  rfl

/-- `signed_hdr` is written in pieces. -/
theorem long_split (S : BitVec 64) : Owned 256 (S + 0x8420#64) =
    Owned 8 (S + 0x8420#64) ⋆ (Owned 8 (S + 0x8428#64) ⋆ (Owned 8 (S + 0x8430#64) ⋆ (Owned 8 (S + 0x8438#64) ⋆ (Owned 8 (S + 0x8440#64) ⋆ (Owned 8 (S + 0x8448#64) ⋆ (Owned 8 (S + 0x8450#64) ⋆ (Owned 2 (S + 0x8458#64) ⋆ (Owned 198 (S + 0x845a#64))))))))) := by
  have b (x y n : Nat) (h : x + n = y) : S + BitVec.ofNat 64 x + BitVec.ofNat 64 n = S + BitVec.ofNat 64 y := by
    subst h; rw [BitVec.add_assoc, BitVec.ofNat_add]
  rw [show Owned 256 (S + 0x8420#64) = Owned (8 + (8 + (8 + (8 + (8 + (8 + (8 + (2 + 198)))))))) (S + 0x8420#64) from rfl,
    Owned.split 8 _ _ (by omega), b 0x8420 0x8428 8 rfl, Owned.split 8 _ _ (by omega), b 0x8428 0x8430 8 rfl, Owned.split 8 _ _ (by omega), b 0x8430 0x8438 8 rfl, Owned.split 8 _ _ (by omega), b 0x8438 0x8440 8 rfl, Owned.split 8 _ _ (by omega), b 0x8440 0x8448 8 rfl, Owned.split 8 _ _ (by omega), b 0x8448 0x8450 8 rfl, Owned.split 8 _ _ (by omega), b 0x8450 0x8458 8 rfl, Owned.split 2 _ _ (by omega), b 0x8458 0x845a 2 rfl]
theorem long_join (S : BitVec 64) (pad : List UInt8) (hp : pad.length = 198) :
    Word 0x612d783b74736f68#64 (S + 0x8420#64) ⋆ (Word 0x65746e6f632d7a6d#64 (S + 0x8428#64) ⋆ (Word 0x35326168732d746e#64 (S + 0x8430#64) ⋆ (Word 0x2d7a6d612d783b36#64 (S + 0x8438#64) ⋆ (Word 0x612d783b65746164#64 (S + 0x8440#64) ⋆ (Word 0x72756365732d7a6d#64 (S + 0x8448#64) ⋆ (Word 0x656b6f742d797469#64 (S + 0x8450#64) ⋆ (Eq ((Int.toBytes 2 (0x6e#16).toInt).At (S + 0x8458#64)) ⋆ (Eq (pad.At (S + 0x845a#64)))))))))) =
    Eq ((ascii "host;x-amz-content-sha256;x-amz-date;x-amz-security-token" ++ 0 :: pad).At (S + 0x8420#64)) := by
  have e : ascii "host;x-amz-content-sha256;x-amz-date;x-amz-security-token" ++ 0 :: pad =
      Int.toBytes 8 (0x612d783b74736f68#64).toInt ++ (Int.toBytes 8 (0x65746e6f632d7a6d#64).toInt ++ (Int.toBytes 8 (0x35326168732d746e#64).toInt ++ (Int.toBytes 8 (0x2d7a6d612d783b36#64).toInt ++ (Int.toBytes 8 (0x612d783b65746164#64).toInt ++ (Int.toBytes 8 (0x72756365732d7a6d#64).toInt ++ (Int.toBytes 8 (0x656b6f742d797469#64).toInt ++ (Int.toBytes 2 (0x6e#16).toInt ++ (pad)))))))) := by
    have : ascii "host;x-amz-content-sha256;x-amz-date;x-amz-security-token" ++ [0] =
      Int.toBytes 8 (0x612d783b74736f68#64).toInt ++ (Int.toBytes 8 (0x65746e6f632d7a6d#64).toInt ++ (Int.toBytes 8 (0x35326168732d746e#64).toInt ++ (Int.toBytes 8 (0x2d7a6d612d783b36#64).toInt ++ (Int.toBytes 8 (0x612d783b65746164#64).toInt ++ (Int.toBytes 8 (0x72756365732d7a6d#64).toInt ++ (Int.toBytes 8 (0x656b6f742d797469#64).toInt ++ (Int.toBytes 2 (0x6e#16).toInt))))))) := by decide +kernel
    rw [show ∀ l : List UInt8, l ++ 0 :: pad = (l ++ [0]) ++ pad from fun l => by simp, this]; simp only [List.append_assoc]
  rw [e, Mem.At_append_sep _ _ _ (by simp [Int.toBytes_length, hp]), Mem.At_append_sep _ _ _ (by simp [Int.toBytes_length, hp]), Mem.At_append_sep _ _ _ (by simp [Int.toBytes_length, hp]), Mem.At_append_sep _ _ _ (by simp [Int.toBytes_length, hp]), Mem.At_append_sep _ _ _ (by simp [Int.toBytes_length, hp]), Mem.At_append_sep _ _ _ (by simp [Int.toBytes_length, hp]), Mem.At_append_sep _ _ _ (by simp [Int.toBytes_length, hp]), Mem.At_append_sep _ _ _ (by simp [Int.toBytes_length, hp])]
  simp only [Int.toBytes_length, BitVec.add_assoc]
  rfl

/-- `call_fn` with the address of the return address named. -/
theorem call_at {ext : Program} [WellFormedLayout (readRangeAsm ++ ext)] {lib : Mem 64 → Prop} {d : Nat} {a : Int64}
    {Pre : MachineData → (Mem 64 → Prop) → Prop} {Post : MachineData → MachineData → (Mem 64 → Prop) → Prop}
    (hf : FnAt ext lib d a Pre Post) {u : MachineData} (S A : BitVec 64) {ra : Int64} {P R : Mem 64 → Prop}
    {post : MachineState → Prop} (hA : S - 8#64 = A)
    (hal : S.toNat % 16 = 0) (hr : u.regs.rsp.toBitVec = A) (hdf : u.df = false) (hP : Pre u P)
    (hm : u.dmem =⋆ Word ra.toBitVec A ⋆ (Reserve d A ⋆ (P ⋆ (lib ⋆ R))))
    (hk : ∀ s Q, Post u s Q → SavedRegs u s → s.df = false → s.regs.rsp.toBitVec = S →
      (s.dmem =⋆ Owned 8 A ⋆ (Reserve d A ⋆ (Q ⋆ (lib ⋆ R)))) → Runs ext s ra post) :
    Runs ext u a post := by
  subst hA; exact call_fn hf hal hr hdf hP hm hk

theorem align_sub (S x : BitVec 64) (h : S.toNat % 16 = 0) (hx : x.toNat % 16 = 0) : (S - x).toNat % 16 = 0 := by bv_omega

/-- What `snprintf` returned and wrote. -/
abbrev Printed (F : Prop) (r : BitVec 64) (text out : List UInt8) (n : Nat) : Prop :=
  ((r.setWidth 32).toInt < 0 ∧ (F ∨ 2 ^ 31 ≤ text.length)) ∨
    (text.length < 2 ^ 31 ∧ r.setWidth 32 = .ofNat 32 text.length ∧ ∃ pad, out = text.take (n - 1) ++ 0 :: pad)

theorem ren_lit (a : List UInt8) (h : 0x25 ∉ a) (f : List UInt8) (as : List (List UInt8)) (text : List UInt8)
    (ht : render f as = some text) : render (a ++ f) as = some (a ++ text) := by
  induction a with
  | nil => exact ht
  | cons c a ih =>
    have hc : c ≠ 0x25 := fun e => h (by simp [e])
    have := ih (fun e => h (by simp [e]))
    show render (c :: (a ++ f)) as = _
    rw [render.eq_def]; split <;> simp_all
theorem ren_arg (a : List UInt8) (f : List UInt8) (as : List (List UInt8)) (text : List UInt8)
    (ht : render f as = some text) : render (0x25 :: 0x73 :: f) (a :: as) = some (a ++ text) := by
  rw [render, ht]; rfl
theorem ren_nil : render [] [] = some [] := rfl

theorem ren_headers (h p d : List UInt8) : render (ascii "host:%s\nx-amz-content-sha256:%s\nx-amz-date:%s\n") [h, p, d] =
    some (ascii "host:" ++ h ++ ascii "\nx-amz-content-sha256:" ++ p ++ ascii "\nx-amz-date:" ++ d ++ [] ++ ascii "\n") := by
  rw [show ascii "host:%s\nx-amz-content-sha256:%s\nx-amz-date:%s\n" = ascii "host:" ++ 0x25 :: 0x73 :: (ascii "\nx-amz-content-sha256:" ++
    0x25 :: 0x73 :: (ascii "\nx-amz-date:" ++ 0x25 :: 0x73 :: (ascii "\n" ++ []))) from by decide +kernel]
  rw [ren_lit _ (by decide) _ _ _ (ren_arg _ _ _ _ (ren_lit _ (by decide) _ _ _ (ren_arg _ _ _ _ (ren_lit _ (by decide) _ _ _ (ren_arg _ _ _ _ (ren_lit _ (by decide) _ _ _ ren_nil))))))]
  simp only [List.append_assoc, List.append_nil, List.nil_append]
theorem ren_headers_token (h p d s : List UInt8) : render (ascii "host:%s\nx-amz-content-sha256:%s\nx-amz-date:%s\nx-amz-security-token:%s\n") [h, p, d, s] =
    some (ascii "host:" ++ h ++ ascii "\nx-amz-content-sha256:" ++ p ++ ascii "\nx-amz-date:" ++ d ++ (ascii "\nx-amz-security-token:" ++ s) ++ ascii "\n") := by
  rw [show ascii "host:%s\nx-amz-content-sha256:%s\nx-amz-date:%s\nx-amz-security-token:%s\n" = ascii "host:" ++ 0x25 :: 0x73 :: (ascii "\nx-amz-content-sha256:" ++
    0x25 :: 0x73 :: (ascii "\nx-amz-date:" ++ 0x25 :: 0x73 :: (ascii "\nx-amz-security-token:" ++ 0x25 :: 0x73 :: (ascii "\n" ++ [])))) from by decide +kernel]
  rw [ren_lit _ (by decide) _ _ _ (ren_arg _ _ _ _ (ren_lit _ (by decide) _ _ _ (ren_arg _ _ _ _ (ren_lit _ (by decide) _ _ _ (ren_arg _ _ _ _ (ren_lit _ (by decide) _ _ _ (ren_arg _ _ _ _ (ren_lit _ (by decide) _ _ _ ren_nil))))))))]
  simp only [List.append_assoc, List.append_nil]

theorem hex_nonzero (bs : List UInt8) : 0 ∉ bytesToHexLower bs := by
  have h1 : ∀ x : BitVec 8, hexLower (UInt8.ofNat (x.toNat / 16)) ≠ 0 := by decide +kernel
  have h2 : ∀ x : BitVec 8, hexLower (UInt8.ofNat (x.toNat % 16)) ≠ 0 := by decide +kernel
  intro h
  obtain ⟨b, _, hb⟩ := List.mem_flatMap.mp h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  exact hb.elim (fun e => h1 b.toBitVec e.symm) (fun e => h2 b.toBitVec e.symm)

theorem token_nonzero {w : World} {M : Mem 64 → Prop} {f : Nat → BitVec 64} {i : SignInput} (fld : Fields w M f i) : 0 ∉ i.sessionToken := by
  rcases fld.sessionToken with ⟨_, h⟩ | ⟨_, h, _⟩
  · rw [h]; simp
  · exact h
theorem headers_nonzero {w : World} {M : Mem 64 → Prop} {f : Nat → BitVec 64} {i : SignInput} (fld : Fields w M f i) : 0 ∉ canonicalHeaders i := by
  have h1 := fld.host.1; have h2 := fld.payloadHash.1; have h3 := fld.amzDate.1; have h4 := token_nonzero fld
  have a1 : (0 : UInt8) ∉ ascii "host:" := by decide
  have a2 : (0 : UInt8) ∉ ascii "\nx-amz-content-sha256:" := by decide
  have a3 : (0 : UInt8) ∉ ascii "\nx-amz-date:" := by decide
  have a4 : (0 : UInt8) ∉ ascii "\nx-amz-security-token:" := by decide
  have a5 : (0 : UInt8) ∉ ascii "\n" := by decide
  rw [canonicalHeaders]
  split <;> simp only [List.mem_append, not_or, List.not_mem_nil, not_false_eq_true, and_true] <;> simp_all only [not_false_eq_true, and_self]
theorem signed_nonzero (i : SignInput) : 0 ∉ signedHeaders i := by
  rw [signedHeaders]; split <;> decide

theorem ren_request (m p q h s d : List UInt8) : render (ascii "%s\n%s\n%s\n%s\n%s\n%s") [m, p, q, h, s, d] =
    some (m ++ ascii "\n" ++ p ++ ascii "\n" ++ q ++ ascii "\n" ++ h ++ ascii "\n" ++ s ++ ascii "\n" ++ d) := by
  rw [show ascii "%s\n%s\n%s\n%s\n%s\n%s" = 0x25 :: 0x73 :: (ascii "\n" ++ 0x25 :: 0x73 :: (ascii "\n" ++ 0x25 :: 0x73 :: (ascii "\n" ++
    0x25 :: 0x73 :: (ascii "\n" ++ 0x25 :: 0x73 :: (ascii "\n" ++ 0x25 :: 0x73 :: []))))) from by decide +kernel]
  rw [ren_arg _ _ _ _ (ren_lit _ (by decide) _ _ _ (ren_arg _ _ _ _ (ren_lit _ (by decide) _ _ _ (ren_arg _ _ _ _ (ren_lit _ (by decide) _ _ _
    (ren_arg _ _ _ _ (ren_lit _ (by decide) _ _ _ (ren_arg _ _ _ _ (ren_lit _ (by decide) _ _ _ (ren_arg _ _ _ _ ren_nil))))))))))]
  simp only [List.append_assoc, List.append_nil]
theorem ren_sign (a d r s h : List UInt8) : render (ascii "AWS4-HMAC-SHA256\n%s\n%s/%s/%s/aws4_request\n%s") [a, d, r, s, h] =
    some (ascii "AWS4-HMAC-SHA256\n" ++ a ++ ascii "\n" ++ (d ++ ascii "/" ++ r ++ ascii "/" ++ s ++ ascii "/aws4_request") ++ ascii "\n" ++ h) := by
  rw [show ascii "AWS4-HMAC-SHA256\n%s\n%s/%s/%s/aws4_request\n%s" = ascii "AWS4-HMAC-SHA256\n" ++ 0x25 :: 0x73 :: (ascii "\n" ++ 0x25 :: 0x73 :: (ascii "/" ++
    0x25 :: 0x73 :: (ascii "/" ++ 0x25 :: 0x73 :: (ascii "/aws4_request\n" ++ 0x25 :: 0x73 :: [])))) from by decide +kernel]
  rw [ren_lit _ (by decide) _ _ _ (ren_arg _ _ _ _ (ren_lit _ (by decide) _ _ _ (ren_arg _ _ _ _ (ren_lit _ (by decide) _ _ _ (ren_arg _ _ _ _
    (ren_lit _ (by decide) _ _ _ (ren_arg _ _ _ _ (ren_lit _ (by decide) _ _ _ (ren_arg _ _ _ _ ren_nil)))))))))]
  rw [show ascii "/aws4_request\n" = ascii "/aws4_request" ++ ascii "\n" from by decide +kernel]
  simp only [List.append_assoc, List.append_nil]

theorem len32 {r : BitVec 64} {n : Nat} (h : r.toNat = n) : ((r.setWidth 32).setWidth 64).setWidth 32 = .ofNat 32 n := by
  subst h; apply BitVec.eq_of_toNat_eq; simp
theorem len4 {r : BitVec 64} {n : Nat} (h : r.toNat = n) : (((r + 0x4#64).setWidth 32).setWidth 64).setWidth 32 = .ofNat 32 (4 + n) := by
  subst h; apply BitVec.eq_of_toNat_eq; simp; omega
theorem sign_short {i : SignInput} (h : (stringToSign i).length < 512) : i.dateStamp.length < 512 ∧ i.region.length < 512 ∧ i.service.length < 512 := by
  simp only [stringToSign, credentialScope, List.length_append] at h; omega
/-- The key buffer: four bytes, the secret, and the rest. -/
theorem key_split (S : BitVec 64) (n : Nat) (h : n ≤ 252) : Owned 256 (S + 0xd0#64) =
    Owned 4 (S + 0xd0#64) ⋆ (Owned n (S + 0xd4#64) ⋆ Owned (252 - n) (S + 0xd4#64 + .ofNat 64 n)) := by
  rw [← Owned.split n (252 - n) _ (by omega), show n + (252 - n) = 252 from by omega, show (256 : Nat) = 4 + 252 from rfl, Owned.split 4 252 _ (by omega),
    show S + 0xd0#64 + BitVec.ofNat 64 4 = S + 0xd4#64 from by rw [BitVec.add_assoc]; rfl]
theorem key_join (S : BitVec 64) (s pad : List UInt8) (h : s.length ≤ 252) (hp : pad.length = 252 - s.length) :
    Eq ((Int.toBytes 4 (0x34535741#32).toInt).At (S + 0xd0#64)) ⋆ (Eq (s.At (S + 0xd4#64)) ⋆ Eq (pad.At (S + 0xd4#64 + .ofNat 64 s.length))) =
    Eq (((ascii "AWS4" ++ s) ++ pad).At (S + 0xd0#64)) := by
  rw [List.append_assoc, show ascii "AWS4" = Int.toBytes 4 (0x34535741#32).toInt from by decide +kernel,
    Mem.At_append_sep _ _ _ (by simp [Int.toBytes_length]; omega), Mem.At_append_sep _ _ _ (by omega), Int.toBytes_length,
    show S + 0xd0#64 + BitVec.ofNat 64 4 = S + 0xd4#64 from by rw [BitVec.add_assoc]; rfl]

theorem sts_nonzero {w : World} {M : Mem 64 → Prop} {f : Nat → BitVec 64} {i : SignInput} (fld : Fields w M f i) : 0 ∉ stringToSign i := by
  have h1 := fld.amzDate.1; have h2 := fld.dateStamp.1; have h3 := fld.region.1; have h4 := fld.service.1
  have h5 := hex_nonzero (sha256 (canonicalRequest i))
  have a1 : (0 : UInt8) ∉ ascii "AWS4-HMAC-SHA256\n" := by decide
  have a2 : (0 : UInt8) ∉ ascii "\n" := by decide
  have a3 : (0 : UInt8) ∉ ascii "/" := by decide
  have a4 : (0 : UInt8) ∉ ascii "/aws4_request" := by decide
  simp only [stringToSign, credentialScope, List.mem_append, not_or]
  simp_all only [not_false_eq_true, and_self]

theorem ren_auth (a d r s h g : List UInt8) :
    render (ascii "AWS4-HMAC-SHA256 Credential=%s/%s/%s/%s/aws4_request, SignedHeaders=%s, Signature=%s") [a, d, r, s, h, g] =
    some (ascii "AWS4-HMAC-SHA256 Credential=" ++ a ++ ascii "/" ++ (d ++ ascii "/" ++ r ++ ascii "/" ++ s ++ ascii "/aws4_request") ++
      ascii ", SignedHeaders=" ++ h ++ ascii ", Signature=" ++ g) := by
  rw [show ascii "AWS4-HMAC-SHA256 Credential=%s/%s/%s/%s/aws4_request, SignedHeaders=%s, Signature=%s" = ascii "AWS4-HMAC-SHA256 Credential=" ++ 0x25 :: 0x73 :: (ascii "/" ++
    0x25 :: 0x73 :: (ascii "/" ++ 0x25 :: 0x73 :: (ascii "/" ++ 0x25 :: 0x73 :: (ascii "/aws4_request, SignedHeaders=" ++ 0x25 :: 0x73 :: (ascii ", Signature=" ++
    0x25 :: 0x73 :: []))))) from by decide +kernel]
  rw [ren_lit _ (by decide) _ _ _ (ren_arg _ _ _ _ (ren_lit _ (by decide) _ _ _ (ren_arg _ _ _ _ (ren_lit _ (by decide) _ _ _ (ren_arg _ _ _ _
    (ren_lit _ (by decide) _ _ _ (ren_arg _ _ _ _ (ren_lit _ (by decide) _ _ _ (ren_arg _ _ _ _ (ren_lit _ (by decide) _ _ _ (ren_arg _ _ _ _ ren_nil)))))))))))]
  rw [show ascii "/aws4_request, SignedHeaders=" = ascii "/aws4_request" ++ ascii ", SignedHeaders=" from by decide +kernel]
  simp only [List.append_assoc, List.append_nil]

/-- The signed headers, without a session token. -/
theorem headers_plain (ext : Program) [WellFormedLayout (readRangeAsm ++ Signer ext)] {w : World} {e : Nat} (he : e ≤ 2 ^ 32)
    (o : OutsideSign w (Signer ext) e) (lit : SignLiterals w ext) (t : MachineData) (S q bp x12 out x14 x15 : BitVec 64)
    (f : Nat → BitVec 64) (i : SignInput) (M : Mem 64 → Prop) (fld : Fields w M f i) (K : Mem 64 → Prop) (post : MachineState → Prop)
    (hal : S.toNat % 16 = 0) (hdf : t.df = false) (hs : t.regs.rsp.toBitVec = S)
    (hcs : CS t q bp x12 out x14 x15) (hnil : i.sessionToken = [])
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Owned 256 (S + 0x8420#64) ⋆ (Owned 8192 (S + 0x8520#64) ⋆ (Request q f ⋆ (M ⋆ (w.lib ⋆ (K))))))))
    (hk : ∀ (u : MachineData) (ch pad : List UInt8), CS u q bp x12 out x14 x15 → u.df = false → u.regs.rsp.toBitVec = S →
      ch.length = 8192 → Printed w.Fails u.regs.rax.toBitVec (canonicalHeaders i) ch 8192 → (signedHeaders i ++ 0 :: pad).length = 256 →
      (u.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Eq ((signedHeaders i ++ 0 :: pad).At (S + 0x8420#64)) ⋆ (Eq (ch.At (S + 0x8520#64)) ⋆ (Request q f ⋆ (M ⋆ (w.lib ⋆ (K)))))))) → Runs (Signer ext) u (pcAt (Signer ext) 389) post) :
    Runs (Signer ext) t (pcAt (Signer ext) 370) post := by
  refine sg_370 ext t S q bp x12 out x14 x15 f (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Owned 256 (S + 0x8420#64) ⋆ (Owned 8192 (S + 0x8520#64) ⋆ (M ⋆ (w.lib ⋆ (K))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t1 hcs hdu hs a1rax a1rdi a1rsi a1rdx a1rcx a1r8 a1r9 hm
  replace hdf := hdu.trans hdf
  refine sg_375 ext t1 _ ?_
  intro t2 hcg hdu hs2 a2rax a2rdi a2rsi a2rcx a2r8 a2r9 a2rdx hmu
  replace hdf := hdu.trans hdf
  replace hcs := hcg _ _ _ _ _ _ hcs
  rw [← hmu] at hm
  replace a2rdi := (congrArg UInt64.toBitVec a2rdi).trans a1rdi
  replace a2rcx := (congrArg UInt64.toBitVec a2rcx).trans a1rcx
  replace a2r8 := (congrArg UInt64.toBitVec a2r8).trans a1r8
  replace a2r9 := (congrArg UInt64.toBitVec a2r9).trans a1r9
  replace hs := (congrArg UInt64.toBitVec hs2).trans hs
  refine sg_376 ext t2 S q bp x12 out x14 x15 (Request q f ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Owned 256 (S + 0x8420#64) ⋆ (Owned 8192 (S + 0x8520#64) ⋆ (M ⋆ (w.lib ⋆ (K))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t3 hcs hdu hs a3rax a3rdi a3rsi a3rdx a3rcx a3r8 a3r9 hm
  replace hdf := hdu.trans hdf
  rw [a2rdi] at a3rdi
  rw [a2rdx] at a3rdx
  rw [a2rcx] at a3rcx
  rw [a2r8] at a3r8
  rw [a2r9] at a3r9
  have hren : render (ascii "host:%s\nx-amz-content-sha256:%s\nx-amz-date:%s\n") ([(f 1, i.host), (f 11, i.payloadHash), (f 4, i.amzDate)].map (·.2)) = some (canonicalHeaders i) := by
    rw [canonicalHeaders, if_pos hnil]; exact ren_headers _ _ _
  have hstr : ∀ a ∈ [(f 1, i.host), (f 11, i.payloadHash), (f 4, i.amzDate)], Str w M a.1 a.2 := by
    simp only [List.forall_mem_cons]; exact ⟨fld.host, fld.payloadHash, fld.amzDate, by simp⟩
  replace hm := mem_perm (Q := Word ((pcAt (Signer ext) 379).toBitVec) (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ ((Owned 8192 (S + 0x8520#64) ⋆ (M)) ⋆ (w.lib ⋆ (Request q f ⋆ (Owned 256 (S + 0x8420#64) ⋆ (K))))))) hm (by ac_rfl)
  refine call_at (P := Owned 8192 (S + 0x8520#64) ⋆ (M)) (R := Request q f ⋆ (Owned 256 (S + 0x8420#64) ⋆ (K))) (FnAt.more_stack (o.snprintf M 8192 _ _ [(f 1, i.host), (f 11, i.payloadHash), (f 4, i.amzDate)] [] (by decide) (by decide) hren hstr) 32 (by omega)) S (S - 8#64) rfl hal hs hdf (⟨a3rsi, by rw [a3rdx]; exact lit.headers, a3rax, by rw [a3rcx, a3r8, a3r9]; rfl, by rw [a3rdi]; simp only [Pushed, emp_sep]⟩) hm ?_
  intro t4 Q hQ hsv hdf hs hm
  replace hcs := hcs.saved hsv
  clear hsv
  obtain ⟨ch, hcl, hpr, hQ⟩ := hQ
  rw [a3rdi] at hQ
  simp only [List.length_cons, List.length_nil, Popped, emp_sep] at hQ
  rw [hQ] at hm
  replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Request q f ⋆ (Owned 256 (S + 0x8420#64) ⋆ (K ⋆ (Eq (ch.At (S + 0x8520#64)) ⋆ (M)))))))) hm (by ac_rfl)
  replace hm := mem_perm (Q := Owned 8 (S + 0x8420#64) ⋆ (Owned 8 (S + 0x8428#64) ⋆ (Owned 8 (S + 0x8430#64) ⋆ (Owned 8 (S + 0x8438#64) ⋆ (Owned 4 (S + 0x8440#64) ⋆ (Owned 1 (S + 0x8444#64) ⋆ (Owned 219 (S + 0x8445#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Request q f ⋆ (K ⋆ (Eq (ch.At (S + 0x8520#64)) ⋆ (M)))))))))))))) hm (by rw [short_split]; ac_rfl)
  refine sg_379 ext t4 S q bp x12 out x14 x15 (Owned 219 (S + 0x8445#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Request q f ⋆ (K ⋆ (Eq (ch.At (S + 0x8520#64)) ⋆ (M)))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t5 hcs hdu hs a5rax a5rdi a5rsi a5rdx a5rcx a5r8 a5r9 hm
  replace hdf := hdu.trans hdf
  obtain ⟨pad, hpl, hm⟩ := Owned.elim (mem_perm (Q := Owned 219 (S + 0x8445#64) ⋆ (Eq ((Int.toBytes 1 (0x0#8).toInt).At (S + 0x8444#64)) ⋆ (Eq ((Int.toBytes 4 (0x65746164#32).toInt).At (S + 0x8440#64)) ⋆ (Word 0x2d7a6d612d783b36#64 (S + 0x8438#64) ⋆ (Word 0x35326168732d746e#64 (S + 0x8430#64) ⋆ (Word 0x65746e6f632d7a6d#64 (S + 0x8428#64) ⋆ (Word 0x612d783b74736f68#64 (S + 0x8420#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Request q f ⋆ (K ⋆ (Eq (ch.At (S + 0x8520#64)) ⋆ (M)))))))))))))) hm (by ac_rfl))
  have hsh : signedHeaders i = ascii "host;x-amz-content-sha256;x-amz-date" := by rw [signedHeaders, if_pos hnil]
  replace hm := mem_perm (Q := Eq ((signedHeaders i ++ 0 :: pad).At (S + 0x8420#64)) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Request q f ⋆ (K ⋆ (Eq (ch.At (S + 0x8520#64)) ⋆ (M)))))))) hm (by rw [hsh, ← short_join S pad hpl]; ac_rfl)
  refine hk t5 ch pad hcs hdf hs hcl (by rw [a5rax]; exact hpr) (by rw [hsh]; simp [hpl]; decide) (mem_perm hm (by ac_rfl))

/-- The signed headers, with a session token. -/
theorem headers_token (ext : Program) [WellFormedLayout (readRangeAsm ++ Signer ext)] {w : World} {e : Nat} (he : e ≤ 2 ^ 32)
    (o : OutsideSign w (Signer ext) e) (lit : SignLiterals w ext) (t : MachineData) (S q bp x12 out x14 x15 : BitVec 64)
    (f : Nat → BitVec 64) (i : SignInput) (M : Mem 64 → Prop) (fld : Fields w M f i) (K : Mem 64 → Prop) (post : MachineState → Prop)
    (hal : S.toNat % 16 = 0) (hdf : t.df = false) (hs : t.regs.rsp.toBitVec = S)
    (hcs : CS t q bp x12 out x14 x15)
    (hdi : t.regs.rdi.toBitVec = q) (hax : t.regs.rax.toBitVec = f 10) (hnil : i.sessionToken ≠ []) (htok : 0 ∉ i.sessionToken)
    (hhold : Holds M (f 10) (i.sessionToken ++ [0]))
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Owned 256 (S + 0x8420#64) ⋆ (Owned 8192 (S + 0x8520#64) ⋆ (Request q f ⋆ (M ⋆ (w.lib ⋆ (K))))))))
    (hk : ∀ (u : MachineData) (ch pad : List UInt8), CS u q bp x12 out x14 x15 → u.df = false → u.regs.rsp.toBitVec = S →
      ch.length = 8192 → Printed w.Fails u.regs.rax.toBitVec (canonicalHeaders i) ch 8192 → (signedHeaders i ++ 0 :: pad).length = 256 →
      (u.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Eq ((signedHeaders i ++ 0 :: pad).At (S + 0x8420#64)) ⋆ (Eq (ch.At (S + 0x8520#64)) ⋆ (Request q f ⋆ (M ⋆ (w.lib ⋆ (K)))))))) → Runs (Signer ext) u (pcAt (Signer ext) 389) post) :
    Runs (Signer ext) t (pcAt (Signer ext) 524) post := by
  have n0 : S - 16#64 - 8#64 = S - 24#64 := sub_sub' _ _ _ _ rfl
  have n1 : S - 16#64 + 0x8430#64 = S + 0x8420#64 := sub_add _ _ _ _ rfl
  have n2 : S - 16#64 + 0x8438#64 = S + 0x8428#64 := sub_add _ _ _ _ rfl
  have n3 : S - 16#64 + 0x8440#64 = S + 0x8430#64 := sub_add _ _ _ _ rfl
  have n4 : S - 16#64 + 0x8448#64 = S + 0x8438#64 := sub_add _ _ _ _ rfl
  have n5 : S - 16#64 + 0x8450#64 = S + 0x8440#64 := sub_add _ _ _ _ rfl
  have n6 : S - 16#64 + 0x8458#64 = S + 0x8448#64 := sub_add _ _ _ _ rfl
  have n7 : S - 16#64 + 0x8460#64 = S + 0x8450#64 := sub_add _ _ _ _ rfl
  have n8 : S - 16#64 + 0x8468#64 = S + 0x8458#64 := sub_add _ _ _ _ rfl
  have n9 : S - 16#64 + 0x10#64 = S := BitVec.sub_add_cancel _ _
  replace hm := mem_perm (Q := Owned 8 (S - 16#64) ⋆ (Owned 8 (S - 24#64) ⋆ (Owned 8 (S - 32#64) ⋆ (Owned 8 (S - 40#64) ⋆ (Reserve e (S - 40#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Owned 256 (S + 0x8420#64) ⋆ (Owned 8192 (S + 0x8520#64) ⋆ (Request q f ⋆ (M ⋆ (w.lib ⋆ (K)))))))))))) hm (by rw [reserve_split e S he]; ac_rfl)
  refine sg_524 ext t S q bp x12 out x14 x15 f (Owned 8 (S - 24#64) ⋆ (Owned 8 (S - 32#64) ⋆ (Owned 8 (S - 40#64) ⋆ (Reserve e (S - 40#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Owned 256 (S + 0x8420#64) ⋆ (Owned 8192 (S + 0x8520#64) ⋆ (M ⋆ (w.lib ⋆ (K)))))))))) _ hs hcs hdi (mem_perm hm (by ac_rfl)) ?_
  intro t1 hcs hdu hs a1rax a1rdi a1rsi a1rdx a1rcx a1r8 a1r9 hm
  replace hdf := hdu.trans hdf
  rw [hax] at a1rax
  rw [hax] at hm
  refine sg_531 ext t1 _ ?_
  intro t2 hcg hdu hs2 a2rax a2rdi a2rsi a2rcx a2r8 a2r9 a2rdx hmu
  replace hdf := hdu.trans hdf
  replace hcs := hcg _ _ _ _ _ _ hcs
  rw [← hmu] at hm
  replace a2rax := (congrArg UInt64.toBitVec a2rax).trans a1rax
  replace a2rdi := (congrArg UInt64.toBitVec a2rdi).trans a1rdi
  replace a2rcx := (congrArg UInt64.toBitVec a2rcx).trans a1rcx
  replace a2r8 := (congrArg UInt64.toBitVec a2r8).trans a1r8
  replace a2r9 := (congrArg UInt64.toBitVec a2r9).trans a1r9
  replace hs := (congrArg UInt64.toBitVec hs2).trans hs
  refine sg_532 ext t2 S q bp x12 out x14 x15 (Word (f 10) (S - 16#64) ⋆ (Request q f ⋆ (Owned 8 (S - 32#64) ⋆ (Owned 8 (S - 40#64) ⋆ (Reserve e (S - 40#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Owned 256 (S + 0x8420#64) ⋆ (Owned 8192 (S + 0x8520#64) ⋆ (M ⋆ (w.lib ⋆ (K))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t3 hcs hdu hs a3rax a3rdi a3rsi a3rdx a3rcx a3r8 a3r9 hm
  replace hdf := hdu.trans hdf
  rw [a2rdi] at a3rdi
  rw [a2rdx] at a3rdx
  rw [a2rcx] at a3rcx
  rw [a2r8] at a3r8
  rw [a2r9] at a3r9
  replace hm := mem_perm (Q := Reserve (e + 16) (S - 24#64) ⋆ (Word ((pcAt (Signer ext) 535).toBitVec) (S - 24#64) ⋆ (Word (f 10) (S - 16#64) ⋆ (Request q f ⋆ (Owned 8 (S - 8#64) ⋆ (Owned 256 (S + 0x8420#64) ⋆ (Owned 8192 (S + 0x8520#64) ⋆ (M ⋆ (w.lib ⋆ (K)))))))))) hm (by rw [reserve_two e S he]; ac_rfl)
  have hren : render (ascii "host:%s\nx-amz-content-sha256:%s\nx-amz-date:%s\nx-amz-security-token:%s\n") ([(f 1, i.host), (f 11, i.payloadHash), (f 4, i.amzDate), (f 10, i.sessionToken)].map (·.2)) = some (canonicalHeaders i) := by
    rw [canonicalHeaders, if_neg hnil]; exact ren_headers_token _ _ _ _
  have hstr : ∀ a ∈ [(f 1, i.host), (f 11, i.payloadHash), (f 4, i.amzDate), (f 10, i.sessionToken)], Str w M a.1 a.2 := by
    simp only [List.forall_mem_cons]; exact ⟨fld.host, fld.payloadHash, fld.amzDate, ⟨htok, .inr hhold⟩, by simp⟩
  have npa : S - 24#64 + 8#64 = S - 16#64 := sub_addl _ _ _ _ rfl
  have hrs := hs
  replace hm := mem_perm (Q := Word ((pcAt (Signer ext) 535).toBitVec) (S - 24#64) ⋆ (Reserve (e + 16) (S - 24#64) ⋆ ((Owned 8192 (S + 0x8520#64) ⋆ (Word (f 10) (S - 16#64) ⋆ (M))) ⋆ (w.lib ⋆ (Request q f ⋆ (Owned 8 (S - 8#64) ⋆ (Owned 256 (S + 0x8420#64) ⋆ (K)))))))) hm (by ac_rfl)
  refine call_at (P := Owned 8192 (S + 0x8520#64) ⋆ (Word (f 10) (S - 16#64) ⋆ (M))) (R := Request q f ⋆ (Owned 8 (S - 8#64) ⋆ (Owned 256 (S + 0x8420#64) ⋆ (K)))) (FnAt.more_stack (o.snprintf M 8192 _ _ [(f 1, i.host), (f 11, i.payloadHash), (f 4, i.amzDate), (f 10, i.sessionToken)] [f 10] (by decide) (by decide) hren hstr) 16 (by omega)) (S - 16#64) (S - 24#64) n0 (align_sub S _ hal (by decide)) hs hdf (⟨a3rsi, by rw [a3rdx]; exact lit.headersToken, a3rax, by rw [a3rcx, a3r8, a3r9]; rfl, by rw [a3rdi, hs, npa]; simp only [Pushed, sep_emp]⟩) hm ?_
  intro t4 Q hQ hsv hdf hs hm
  replace hcs := hcs.saved hsv
  clear hsv
  obtain ⟨ch, hcl, hpr, hQ⟩ := hQ
  rw [a3rdi, hrs, npa] at hQ
  simp only [List.length_cons, List.length_nil, Popped, sep_emp] at hQ
  rw [hQ] at hm
  replace hm := mem_perm (Q := Owned 8 (S - 24#64) ⋆ (Reserve (e + 16) (S - 24#64) ⋆ (w.lib ⋆ (Request q f ⋆ (Owned 8 (S - 8#64) ⋆ (Owned 256 (S + 0x8420#64) ⋆ (K ⋆ (Eq (ch.At (S + 0x8520#64)) ⋆ (Owned 8 (S - 16#64) ⋆ (M)))))))))) hm (by ac_rfl)
  replace hm := mem_perm (Q := Owned 8 (S + 0x8420#64) ⋆ (Owned 8 (S + 0x8428#64) ⋆ (Owned 8 (S + 0x8430#64) ⋆ (Owned 8 (S + 0x8438#64) ⋆ (Owned 8 (S + 0x8440#64) ⋆ (Owned 8 (S + 0x8448#64) ⋆ (Owned 8 (S + 0x8450#64) ⋆ (Owned 2 (S + 0x8458#64) ⋆ (Owned 198 (S + 0x845a#64) ⋆ (Owned 8 (S - 24#64) ⋆ (Reserve (e + 16) (S - 24#64) ⋆ (w.lib ⋆ (Request q f ⋆ (Owned 8 (S - 8#64) ⋆ (K ⋆ (Eq (ch.At (S + 0x8520#64)) ⋆ (Owned 8 (S - 16#64) ⋆ (M)))))))))))))))))) hm (by rw [long_split]; ac_rfl)
  replace hm := mem_perm (Q := Reserve e (S - 40#64) ⋆ (Owned 8 (S - 32#64) ⋆ (Owned 8 (S - 40#64) ⋆ (Owned 8 (S + 0x8420#64) ⋆ (Owned 8 (S + 0x8428#64) ⋆ (Owned 8 (S + 0x8430#64) ⋆ (Owned 8 (S + 0x8438#64) ⋆ (Owned 8 (S + 0x8440#64) ⋆ (Owned 8 (S + 0x8448#64) ⋆ (Owned 8 (S + 0x8450#64) ⋆ (Owned 2 (S + 0x8458#64) ⋆ (Owned 198 (S + 0x845a#64) ⋆ (Owned 8 (S - 24#64) ⋆ (w.lib ⋆ (Request q f ⋆ (Owned 8 (S - 8#64) ⋆ (K ⋆ (Eq (ch.At (S + 0x8520#64)) ⋆ (Owned 8 (S - 16#64) ⋆ (M)))))))))))))))))))) hm (by rw [reserve_two e S he]; ac_rfl)
  refine sg_535 ext t4 (S - 16#64) q bp x12 out x14 x15 (Reserve e (S - 40#64) ⋆ (Owned 8 (S - 32#64) ⋆ (Owned 8 (S - 40#64) ⋆ (Owned 198 (S + 0x845a#64) ⋆ (Owned 8 (S - 24#64) ⋆ (w.lib ⋆ (Request q f ⋆ (Owned 8 (S - 8#64) ⋆ (K ⋆ (Eq (ch.At (S + 0x8520#64)) ⋆ (Owned 8 (S - 16#64) ⋆ (M)))))))))))) _ hs hcs (mem_perm hm (by rw [n1, n2, n3, n4, n5, n6, n7, n8]; ac_rfl)) ?_
  intro t5 hcs hdu hs a5rax a5rdi a5rsi a5rdx a5rcx a5r8 a5r9 hm
  replace hdf := hdu.trans hdf
  rw [n9] at hs
  rw [n1] at hm
  rw [n2] at hm
  rw [n3] at hm
  rw [n4] at hm
  rw [n5] at hm
  rw [n6] at hm
  rw [n7] at hm
  rw [n8] at hm
  obtain ⟨pad, hpl, hm⟩ := Owned.elim (mem_perm (Q := Owned 198 (S + 0x845a#64) ⋆ (Eq ((Int.toBytes 2 (0x6e#16).toInt).At (S + 0x8458#64)) ⋆ (Word 0x656b6f742d797469#64 (S + 0x8450#64) ⋆ (Word 0x72756365732d7a6d#64 (S + 0x8448#64) ⋆ (Word 0x612d783b65746164#64 (S + 0x8440#64) ⋆ (Word 0x2d7a6d612d783b36#64 (S + 0x8438#64) ⋆ (Word 0x35326168732d746e#64 (S + 0x8430#64) ⋆ (Word 0x65746e6f632d7a6d#64 (S + 0x8428#64) ⋆ (Word 0x612d783b74736f68#64 (S + 0x8420#64) ⋆ (Reserve e (S - 40#64) ⋆ (Owned 8 (S - 32#64) ⋆ (Owned 8 (S - 40#64) ⋆ (Owned 8 (S - 24#64) ⋆ (w.lib ⋆ (Request q f ⋆ (Owned 8 (S - 8#64) ⋆ (K ⋆ (Eq (ch.At (S + 0x8520#64)) ⋆ (Owned 8 (S - 16#64) ⋆ (M)))))))))))))))))))) hm (by ac_rfl))
  have hsh : signedHeaders i = ascii "host;x-amz-content-sha256;x-amz-date;x-amz-security-token" := by rw [signedHeaders, if_neg hnil]
  replace hm := mem_perm (Q := Eq ((signedHeaders i ++ 0 :: pad).At (S + 0x8420#64)) ⋆ (Reserve e (S - 40#64) ⋆ (Owned 8 (S - 32#64) ⋆ (Owned 8 (S - 40#64) ⋆ (Owned 8 (S - 24#64) ⋆ (w.lib ⋆ (Request q f ⋆ (Owned 8 (S - 8#64) ⋆ (K ⋆ (Eq (ch.At (S + 0x8520#64)) ⋆ (Owned 8 (S - 16#64) ⋆ (M)))))))))))) hm (by rw [hsh, ← long_join S pad hpl]; ac_rfl)
  replace hm := mem_perm (Q := Reserve (e + 32) (S - 8#64) ⋆ (Eq ((signedHeaders i ++ 0 :: pad).At (S + 0x8420#64)) ⋆ (w.lib ⋆ (Request q f ⋆ (Owned 8 (S - 8#64) ⋆ (K ⋆ (Eq (ch.At (S + 0x8520#64)) ⋆ (M)))))))) hm (by rw [reserve_split e S he]; ac_rfl)
  refine hk t5 ch pad hcs hdf hs hcl (by rw [a5rax]; exact hpr) (by rw [hsh]; simp [hpl]; decide) (mem_perm hm (by ac_rfl))

/-- The canonical request, and its hash in hex. -/
theorem request_hash (ext : Program) [WellFormedLayout (readRangeAsm ++ Signer ext)] {w : World} {e : Nat} (he : e ≤ 2 ^ 32)
    (o : OutsideSign w (Signer ext) e) (lit : SignLiterals w ext) (t : MachineData) (S q bp x12 out x14 x15 : BitVec 64)
    (f : Nat → BitVec 64) (i : SignInput) (M : Mem 64 → Prop) (fld : Fields w M f i) (K : Mem 64 → Prop) (post : MachineState → Prop)
    (hal : S.toNat % 16 = 0) (hdf : t.df = false) (hs : t.regs.rsp.toBitVec = S)
    (hcs : CS t q bp x12 out x14 x15) (ch pad : List UInt8) (hcl : ch.length = 8192) (hpr : Printed w.Fails t.regs.rax.toBitVec (canonicalHeaders i) ch 8192)
    (hsl : (signedHeaders i ++ 0 :: pad).length = 256)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Owned 32 S ⋆ (Owned 65 (S + 0x3d0#64) ⋆ (Owned 32768 (S + 0x420#64) ⋆ (Eq ((signedHeaders i ++ 0 :: pad).At (S + 0x8420#64)) ⋆ (Eq (ch.At (S + 0x8520#64)) ⋆ (Request q f ⋆ (M ⋆ (w.lib ⋆ (K)))))))))))
    (hf : ∀ u : MachineData, u.df = false → u.regs.rsp.toBitVec = S → u.regs.rax.toBitVec = 0xffffffff#64 → w.Fails ∨ ¬ Fits i →
      (u.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Owned 32 S ⋆ (Owned 65 (S + 0x3d0#64) ⋆ (Owned 32768 (S + 0x420#64) ⋆ (Owned 256 (S + 0x8420#64) ⋆ (Owned 8192 (S + 0x8520#64) ⋆ (Request q f ⋆ (M ⋆ (w.lib ⋆ (K))))))))))) → Runs (Signer ext) u (pcAt (Signer ext) 515) post)
    (hk : ∀ u : MachineData, CS u q (S + 0x3d0#64) S out x14 x15 → u.df = false → u.regs.rsp.toBitVec = S →
      (u.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Owned 32 S ⋆ (Eq ((bytesToHexLower (sha256 (canonicalRequest i)) ++ [0]).At (S + 0x3d0#64)) ⋆ (Owned 32768 (S + 0x420#64) ⋆ (Eq ((signedHeaders i ++ 0 :: pad).At (S + 0x8420#64)) ⋆ (Owned 8192 (S + 0x8520#64) ⋆ (Request q f ⋆ (M ⋆ (w.lib ⋆ (K))))))))))) → Runs (Signer ext) u (pcAt (Signer ext) 419) post) :
    Runs (Signer ext) t (pcAt (Signer ext) 389) post := by
  have n0 : S - 16#64 + 0x8430#64 = S + 0x8420#64 := sub_add _ _ _ _ rfl
  have n1 : S - 16#64 - 8#64 = S - 24#64 := sub_sub' _ _ _ _ rfl
  have n2 : S - 24#64 + 0x8538#64 = S + 0x8520#64 := sub_add _ _ _ _ rfl
  have n3 : S - 24#64 - 8#64 = S - 32#64 := sub_sub' _ _ _ _ rfl
  have n4 : S - 32#64 - 8#64 = S - 40#64 := sub_sub' _ _ _ _ rfl
  refine sg_389 ext t S q bp x12 out x14 x15 (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Owned 32 S ⋆ (Owned 65 (S + 0x3d0#64) ⋆ (Owned 32768 (S + 0x420#64) ⋆ (Eq ((signedHeaders i ++ 0 :: pad).At (S + 0x8420#64)) ⋆ (Eq (ch.At (S + 0x8520#64)) ⋆ (Request q f ⋆ (M ⋆ (w.lib ⋆ (K))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t1 hcs hdu hs a1rax a1rdi a1rsi a1rdx a1rcx a1r8 a1r9 hm
  replace hdf := hdu.trans hdf
  split
  all_goals rename_i hc
  · skip
    refine sg_557 ext t1 S q bp x12 out x14 x15 (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Owned 32 S ⋆ (Owned 65 (S + 0x3d0#64) ⋆ (Owned 32768 (S + 0x420#64) ⋆ (Eq ((signedHeaders i ++ 0 :: pad).At (S + 0x8420#64)) ⋆ (Eq (ch.At (S + 0x8520#64)) ⋆ (Request q f ⋆ (M ⋆ (w.lib ⋆ (K))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
    intro t2 hcs hdu hs a2rax a2rdi a2rsi a2rdx a2rcx a2r8 a2r9 hm
    replace hdf := hdu.trans hdf
    replace hm := Owned.intro (n := 8192) (mem_perm (Q := Eq (ch.At (S + 0x8520#64)) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Owned 32 S ⋆ (Owned 65 (S + 0x3d0#64) ⋆ (Owned 32768 (S + 0x420#64) ⋆ (Eq ((signedHeaders i ++ 0 :: pad).At (S + 0x8420#64)) ⋆ (Request q f ⋆ (M ⋆ (w.lib ⋆ (K))))))))))) hm (by ac_rfl)) (hcl)
    replace hm := Owned.intro (n := 256) (mem_perm (Q := Eq ((signedHeaders i ++ 0 :: pad).At (S + 0x8420#64)) ⋆ (Owned 8192 (S + 0x8520#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Owned 32 S ⋆ (Owned 65 (S + 0x3d0#64) ⋆ (Owned 32768 (S + 0x420#64) ⋆ (Request q f ⋆ (M ⋆ (w.lib ⋆ (K))))))))))) hm (by ac_rfl)) (hsl)
    exact hf t2 hdf hs a2rax ((unfitted (n := 8192) (by decide) hc hpr).imp_right fun h g => absurd g.headers (Nat.not_lt.mpr h)) (mem_perm hm (by ac_rfl))
  obtain ⟨hl1, _, pad2, rfl⟩ := fitted (n := 8192) (by decide) (by decide) hc hpr
  replace hm := mem_perm (Q := Owned 8 (S - 16#64) ⋆ (Owned 8 (S - 24#64) ⋆ (Owned 8 (S - 32#64) ⋆ (Owned 8 (S - 40#64) ⋆ (Reserve e (S - 40#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Owned 32 S ⋆ (Owned 65 (S + 0x3d0#64) ⋆ (Owned 32768 (S + 0x420#64) ⋆ (Eq ((signedHeaders i ++ 0 :: pad).At (S + 0x8420#64)) ⋆ (Eq ((canonicalHeaders i ++ 0 :: pad2).At (S + 0x8520#64)) ⋆ (Request q f ⋆ (M ⋆ (w.lib ⋆ (K))))))))))))))) hm (by rw [reserve_split e S he]; ac_rfl)
  refine sg_392 ext t1 S q bp x12 out x14 x15 f (Owned 8 (S - 24#64) ⋆ (Owned 8 (S - 32#64) ⋆ (Owned 8 (S - 40#64) ⋆ (Reserve e (S - 40#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Owned 32 S ⋆ (Owned 65 (S + 0x3d0#64) ⋆ (Owned 32768 (S + 0x420#64) ⋆ (Eq ((signedHeaders i ++ 0 :: pad).At (S + 0x8420#64)) ⋆ (Eq ((canonicalHeaders i ++ 0 :: pad2).At (S + 0x8520#64)) ⋆ (M ⋆ (w.lib ⋆ (K))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t3 hcs hdu hs a3rax a3rdi a3rsi a3rdx a3rcx a3r8 a3r9 hm
  replace hdf := hdu.trans hdf
  rw [a1rax] at a3rax
  refine sg_395 ext t3 _ ?_
  intro t4 hcg hdu hs2 a4rdi a4rsi a4rdx a4rcx a4r8 a4r9 a4rax hmu
  replace hdf := hdu.trans hdf
  replace hcs := hcg _ _ _ _ _ _ hcs
  rw [← hmu] at hm
  replace a4rdi := (congrArg UInt64.toBitVec a4rdi).trans a3rdi
  rw [hs] at a4rax
  rw [n0] at a4rax
  replace hs := (congrArg UInt64.toBitVec hs2).trans hs
  refine sg_396 ext t4 (S - 16#64) q bp x12 out x14 x15 (Word (f 11) (S - 16#64) ⋆ (Request q f ⋆ (Owned 8 (S - 32#64) ⋆ (Owned 8 (S - 40#64) ⋆ (Reserve e (S - 40#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Owned 32 S ⋆ (Owned 65 (S + 0x3d0#64) ⋆ (Owned 32768 (S + 0x420#64) ⋆ (Eq ((signedHeaders i ++ 0 :: pad).At (S + 0x8420#64)) ⋆ (Eq ((canonicalHeaders i ++ 0 :: pad2).At (S + 0x8520#64)) ⋆ (M ⋆ (w.lib ⋆ (K)))))))))))))) _ hs hcs (mem_perm hm (by rw [n1]; ac_rfl)) ?_
  intro t5 hcs hdu hs a5rax a5rdi a5rsi a5rdx a5rcx a5r8 a5r9 hm
  replace hdf := hdu.trans hdf
  rw [n1] at hs
  rw [a4rax] at a5rax
  rw [a4rdi] at a5rdi
  rw [a4rax] at hm
  rw [n1] at hm
  refine sg_397 ext t5 _ ?_
  intro t6 hcg hdu hs2 a6rdi a6rsi a6rdx a6rcx a6r8 a6r9 a6rax hmu
  replace hdf := hdu.trans hdf
  replace hcs := hcg _ _ _ _ _ _ hcs
  rw [← hmu] at hm
  replace a6rdi := (congrArg UInt64.toBitVec a6rdi).trans a5rdi
  rw [hs] at a6rax
  rw [n2] at a6rax
  replace hs := (congrArg UInt64.toBitVec hs2).trans hs
  refine sg_398 ext t6 (S - 24#64) q bp x12 out x14 x15 f (Word (S + 0x8420#64) (S - 24#64) ⋆ (Word (f 11) (S - 16#64) ⋆ (Owned 8 (S - 40#64) ⋆ (Reserve e (S - 40#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Owned 32 S ⋆ (Owned 65 (S + 0x3d0#64) ⋆ (Owned 32768 (S + 0x420#64) ⋆ (Eq ((signedHeaders i ++ 0 :: pad).At (S + 0x8420#64)) ⋆ (Eq ((canonicalHeaders i ++ 0 :: pad2).At (S + 0x8520#64)) ⋆ (M ⋆ (w.lib ⋆ (K))))))))))))) _ hs hcs (mem_perm hm (by rw [n3]; ac_rfl)) ?_
  intro t7 hcs hdu hs a7rax a7rdi a7rsi a7rdx a7rcx a7r8 a7r9 hm
  replace hdf := hdu.trans hdf
  rw [n3] at hs
  rw [a6rax] at a7rax
  rw [a6rdi] at a7rdi
  rw [a6rax] at hm
  rw [n3] at hm
  refine sg_402 ext t7 _ ?_
  intro t8 hcg hdu hs2 a8rax a8rdi a8rsi a8rcx a8r8 a8r9 a8rdx hmu
  replace hdf := hdu.trans hdf
  replace hcs := hcg _ _ _ _ _ _ hcs
  rw [← hmu] at hm
  replace a8rax := (congrArg UInt64.toBitVec a8rax).trans a7rax
  replace a8rdi := (congrArg UInt64.toBitVec a8rdi).trans a7rdi
  replace a8rcx := (congrArg UInt64.toBitVec a8rcx).trans a7rcx
  replace a8r8 := (congrArg UInt64.toBitVec a8r8).trans a7r8
  replace a8r9 := (congrArg UInt64.toBitVec a8r9).trans a7r9
  replace hs := (congrArg UInt64.toBitVec hs2).trans hs
  refine sg_403 ext t8 S q bp x12 out x14 x15 (Word (S + 0x8520#64) (S - 32#64) ⋆ (Request q f ⋆ (Word (S + 0x8420#64) (S - 24#64) ⋆ (Word (f 11) (S - 16#64) ⋆ (Reserve e (S - 40#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Owned 32 S ⋆ (Owned 65 (S + 0x3d0#64) ⋆ (Owned 32768 (S + 0x420#64) ⋆ (Eq ((signedHeaders i ++ 0 :: pad).At (S + 0x8420#64)) ⋆ (Eq ((canonicalHeaders i ++ 0 :: pad2).At (S + 0x8520#64)) ⋆ (M ⋆ (w.lib ⋆ (K)))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t9 hcs hdu hs a9rax a9rdi a9rsi a9rdx a9rcx a9r8 a9r9 hm
  replace hdf := hdu.trans hdf
  rw [a8rdi] at a9rdi
  rw [a8rdx] at a9rdx
  rw [a8rcx] at a9rcx
  rw [a8r8] at a9r8
  rw [a8r9] at a9r9
  have hren : render (ascii "%s\n%s\n%s\n%s\n%s\n%s") ([(f 0, i.method), (f 2, i.path), (f 3, i.query), (S + 0x8520#64, canonicalHeaders i), (S + 0x8420#64, signedHeaders i), (f 11, i.payloadHash)].map (·.2)) = some (canonicalRequest i) := ren_request _ _ _ _ _ _
  have hstr : ∀ a ∈ [(f 0, i.method), (f 2, i.path), (f 3, i.query), (S + 0x8520#64, canonicalHeaders i), (S + 0x8420#64, signedHeaders i), (f 11, i.payloadHash)], Str w ((M ⋆ Eq ((canonicalHeaders i ++ 0 :: pad2).At (S + 0x8520#64))) ⋆ Eq ((signedHeaders i ++ 0 :: pad).At (S + 0x8420#64))) a.1 a.2 := by
    simp only [List.forall_mem_cons]
    exact ⟨(fld.method.frame _).frame _, (fld.path.frame _).frame _, (fld.query.frame _).frame _, (str_buf w M _ _ _ (headers_nonzero fld) (by rw [hcl]; decide)).frame _, str_buf w _ _ _ _ (signed_nonzero i) (by rw [hsl]; decide), (fld.payloadHash.frame _).frame _, by simp⟩
  have np1 : S - 40#64 + 8#64 = S - 32#64 := sub_addl _ _ _ _ rfl
  have np2 : S - 32#64 + 8#64 = S - 24#64 := sub_addl _ _ _ _ rfl
  have np3 : S - 24#64 + 8#64 = S - 16#64 := sub_addl _ _ _ _ rfl
  have hrs := hs
  replace hm := mem_perm (Q := Word ((pcAt (Signer ext) 406).toBitVec) (S - 40#64) ⋆ (Reserve e (S - 40#64) ⋆ ((Owned 32768 (S + 0x420#64) ⋆ (Word (S + 0x8520#64) (S - 32#64) ⋆ (Word (S + 0x8420#64) (S - 24#64) ⋆ (Word (f 11) (S - 16#64) ⋆ (M ⋆ (Eq ((canonicalHeaders i ++ 0 :: pad2).At (S + 0x8520#64)) ⋆ (Eq ((signedHeaders i ++ 0 :: pad).At (S + 0x8420#64))))))))) ⋆ (w.lib ⋆ (Request q f ⋆ (Owned 8 (S - 8#64) ⋆ (Owned 32 S ⋆ (Owned 65 (S + 0x3d0#64) ⋆ (K))))))))) hm (by ac_rfl)
  refine call_at (P := Owned 32768 (S + 0x420#64) ⋆ (Word (S + 0x8520#64) (S - 32#64) ⋆ (Word (S + 0x8420#64) (S - 24#64) ⋆ (Word (f 11) (S - 16#64) ⋆ (M ⋆ (Eq ((canonicalHeaders i ++ 0 :: pad2).At (S + 0x8520#64)) ⋆ (Eq ((signedHeaders i ++ 0 :: pad).At (S + 0x8420#64))))))))) (R := Request q f ⋆ (Owned 8 (S - 8#64) ⋆ (Owned 32 S ⋆ (Owned 65 (S + 0x3d0#64) ⋆ (K))))) (o.snprintf ((M ⋆ Eq ((canonicalHeaders i ++ 0 :: pad2).At (S + 0x8520#64))) ⋆ Eq ((signedHeaders i ++ 0 :: pad).At (S + 0x8420#64))) 32768 _ _ [(f 0, i.method), (f 2, i.path), (f 3, i.query), (S + 0x8520#64, canonicalHeaders i), (S + 0x8420#64, signedHeaders i), (f 11, i.payloadHash)] [S + 0x8520#64, S + 0x8420#64, f 11] (by decide) (by decide) hren hstr) (S - 32#64) (S - 40#64) n4 (align_sub S _ hal (by decide)) hs hdf (⟨a9rsi, by rw [a9rdx]; exact lit.request, a9rax, by rw [a9rcx, a9r8, a9r9]; rfl, by rw [a9rdi, hs, np1]; simp only [Pushed, sep_emp, np2, np3, sep_assoc]⟩) hm ?_
  intro t10 Q hQ hsv hdf hs hm
  replace hcs := hcs.saved hsv
  clear hsv
  obtain ⟨cr, hcr, hpr, hQ⟩ := hQ
  rw [a9rdi, hrs, np1] at hQ
  simp only [List.length_cons, List.length_nil, Popped, sep_emp, np2, np3, sep_assoc] at hQ
  rw [hQ] at hm
  replace hm := mem_perm (Q := Owned 8 (S - 40#64) ⋆ (Reserve e (S - 40#64) ⋆ (w.lib ⋆ (Request q f ⋆ (Owned 8 (S - 8#64) ⋆ (Owned 32 S ⋆ (Owned 65 (S + 0x3d0#64) ⋆ (K ⋆ (Eq (cr.At (S + 0x420#64)) ⋆ (Owned 8 (S - 32#64) ⋆ (Owned 8 (S - 24#64) ⋆ (Owned 8 (S - 16#64) ⋆ (M ⋆ (Eq ((canonicalHeaders i ++ 0 :: pad2).At (S + 0x8520#64)) ⋆ (Eq ((signedHeaders i ++ 0 :: pad).At (S + 0x8420#64))))))))))))))))) hm (by ac_rfl)
  replace hm := mem_perm (Q := Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Request q f ⋆ (Owned 8 (S - 8#64) ⋆ (Owned 32 S ⋆ (Owned 65 (S + 0x3d0#64) ⋆ (K ⋆ (Eq (cr.At (S + 0x420#64)) ⋆ (M ⋆ (Eq ((canonicalHeaders i ++ 0 :: pad2).At (S + 0x8520#64)) ⋆ (Eq ((signedHeaders i ++ 0 :: pad).At (S + 0x8420#64))))))))))))) hm (by rw [reserve_split e S he]; ac_rfl)
  refine sg_406 ext t10 S q bp x12 out x14 x15 (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Request q f ⋆ (Owned 8 (S - 8#64) ⋆ (Owned 32 S ⋆ (Owned 65 (S + 0x3d0#64) ⋆ (K ⋆ (Eq (cr.At (S + 0x420#64)) ⋆ (M ⋆ (Eq ((canonicalHeaders i ++ 0 :: pad2).At (S + 0x8520#64)) ⋆ (Eq ((signedHeaders i ++ 0 :: pad).At (S + 0x8420#64))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t11 hcs hdu hs a11rax a11rdi a11rsi a11rdx a11rcx a11r8 a11r9 hm
  replace hdf := hdu.trans hdf
  replace hm := Owned.intro (n := 8192) (mem_perm (Q := Eq ((canonicalHeaders i ++ 0 :: pad2).At (S + 0x8520#64)) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Request q f ⋆ (Owned 8 (S - 8#64) ⋆ (Owned 32 S ⋆ (Owned 65 (S + 0x3d0#64) ⋆ (K ⋆ (Eq (cr.At (S + 0x420#64)) ⋆ (M ⋆ (Eq ((signedHeaders i ++ 0 :: pad).At (S + 0x8420#64))))))))))))) hm (by ac_rfl)) (hcl)
  split
  all_goals rename_i hc
  · skip
    refine sg_560 ext t11 S q bp x12 out x14 x15 (Owned 8192 (S + 0x8520#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Request q f ⋆ (Owned 8 (S - 8#64) ⋆ (Owned 32 S ⋆ (Owned 65 (S + 0x3d0#64) ⋆ (K ⋆ (Eq (cr.At (S + 0x420#64)) ⋆ (M ⋆ (Eq ((signedHeaders i ++ 0 :: pad).At (S + 0x8420#64))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
    intro t12 hcs hdu hs a12rax a12rdi a12rsi a12rdx a12rcx a12r8 a12r9 hm
    replace hdf := hdu.trans hdf
    rw [a11rdx] at a12rdx
    replace hm := Owned.intro (n := 256) (mem_perm (Q := Eq ((signedHeaders i ++ 0 :: pad).At (S + 0x8420#64)) ⋆ (Owned 8192 (S + 0x8520#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Request q f ⋆ (Owned 8 (S - 8#64) ⋆ (Owned 32 S ⋆ (Owned 65 (S + 0x3d0#64) ⋆ (K ⋆ (Eq (cr.At (S + 0x420#64)) ⋆ (M))))))))))) hm (by ac_rfl)) (hsl)
    replace hm := Owned.intro (n := 32768) (mem_perm (Q := Eq (cr.At (S + 0x420#64)) ⋆ (Owned 256 (S + 0x8420#64) ⋆ (Owned 8192 (S + 0x8520#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Request q f ⋆ (Owned 8 (S - 8#64) ⋆ (Owned 32 S ⋆ (Owned 65 (S + 0x3d0#64) ⋆ (K ⋆ (M))))))))))) hm (by ac_rfl)) (hcr)
    exact hf t12 hdf hs a12rax ((unfitted (n := 32768) (by decide) hc hpr).imp_right fun h g => absurd g.request (Nat.not_lt.mpr h)) (mem_perm hm (by ac_rfl))
  obtain ⟨hl2, hax, pad3, rfl⟩ := fitted (n := 32768) (by decide) (by decide) hc hpr
  refine sg_410 ext t11 S q bp x12 out x14 x15 (Owned 8192 (S + 0x8520#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Request q f ⋆ (Owned 32 S ⋆ (Owned 65 (S + 0x3d0#64) ⋆ (K ⋆ (Eq ((canonicalRequest i ++ 0 :: pad3).At (S + 0x420#64)) ⋆ (M ⋆ (Eq ((signedHeaders i ++ 0 :: pad).At (S + 0x8420#64)))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t13 hcs hdu hs a13rax a13rdi a13rsi a13rdx a13rcx a13r8 a13r9 hm
  replace hdf := hdu.trans hdf
  rw [a11rax] at a13rax
  rw [a11rdx] at a13rdx
  replace hm := mem_perm (Q := Word ((pcAt (Signer ext) 414).toBitVec) (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ ((Owned 32 S ⋆ (M ⋆ (Eq ((canonicalRequest i ++ 0 :: pad3).At (S + 0x420#64))))) ⋆ (w.lib ⋆ (Owned 8192 (S + 0x8520#64) ⋆ (Request q f ⋆ (Owned 65 (S + 0x3d0#64) ⋆ (K ⋆ (Eq ((signedHeaders i ++ 0 :: pad).At (S + 0x8420#64))))))))))) hm (by ac_rfl)
  refine call_at (P := Owned 32 S ⋆ (M ⋆ (Eq ((canonicalRequest i ++ 0 :: pad3).At (S + 0x420#64))))) (R := Owned 8192 (S + 0x8520#64) ⋆ (Request q f ⋆ (Owned 65 (S + 0x3d0#64) ⋆ (K ⋆ (Eq ((signedHeaders i ++ 0 :: pad).At (S + 0x8420#64))))))) (FnAt.more_stack (o.sha256 (M ⋆ Eq ((canonicalRequest i ++ 0 :: pad3).At (S + 0x420#64))) (canonicalRequest i) (by omega)) 32 (by omega)) S (S - 8#64) rfl hal hs hdf (⟨by rw [a13rsi]; exact holds_buf M _ _ _ (by rw [hcr]; decide), by rw [a13rdx]; exact trunc32 _ _ hax, by rw [a13rdi]⟩) hm ?_
  intro t14 Q hQ hsv hdf hs hm
  replace hcs := hcs.saved hsv
  clear hsv
  rw [a13rdi] at hQ
  rw [hQ] at hm
  replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Owned 8192 (S + 0x8520#64) ⋆ (Request q f ⋆ (Owned 65 (S + 0x3d0#64) ⋆ (K ⋆ (Eq ((signedHeaders i ++ 0 :: pad).At (S + 0x8420#64)) ⋆ (Eq ((sha256 (canonicalRequest i)).At S) ⋆ (M ⋆ (Eq ((canonicalRequest i ++ 0 :: pad3).At (S + 0x420#64))))))))))))) hm (by ac_rfl)
  refine sg_414 ext t14 S q bp S out x14 x15 (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Owned 8192 (S + 0x8520#64) ⋆ (Request q f ⋆ (Owned 65 (S + 0x3d0#64) ⋆ (K ⋆ (Eq ((signedHeaders i ++ 0 :: pad).At (S + 0x8420#64)) ⋆ (Eq ((sha256 (canonicalRequest i)).At S) ⋆ (M ⋆ (Eq ((canonicalRequest i ++ 0 :: pad3).At (S + 0x420#64)))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t15 hcs hdu hs a15rax a15rdi a15rsi a15rdx a15rcx a15r8 a15r9 hm
  replace hdf := hdu.trans hdf
  have hx := hex_encode_correct (pureSignRequestAsm ++ ext) w (e + 32) lit.digits (sha256 (canonicalRequest i)) (by rw [sha256_length]; decide) (by rw [sha256_length]; decide)
  rw [hex_entry] at hx
  replace hm := mem_perm (Q := Word ((pcAt (Signer ext) 419).toBitVec) (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ ((Eq ((sha256 (canonicalRequest i)).At S) ⋆ (Owned 65 (S + 0x3d0#64))) ⋆ (w.lib ⋆ (Owned 8192 (S + 0x8520#64) ⋆ (Request q f ⋆ (K ⋆ (Eq ((signedHeaders i ++ 0 :: pad).At (S + 0x8420#64)) ⋆ (M ⋆ (Eq ((canonicalRequest i ++ 0 :: pad3).At (S + 0x420#64)))))))))))) hm (by ac_rfl)
  refine call_at (P := Eq ((sha256 (canonicalRequest i)).At S) ⋆ (Owned 65 (S + 0x3d0#64))) (R := Owned 8192 (S + 0x8520#64) ⋆ (Request q f ⋆ (K ⋆ (Eq ((signedHeaders i ++ 0 :: pad).At (S + 0x8420#64)) ⋆ (M ⋆ (Eq ((canonicalRequest i ++ 0 :: pad3).At (S + 0x420#64)))))))) (hx) S (S - 8#64) rfl hal hs hdf (⟨by rw [a15rsi, sha256_length], by rw [a15rdi, a15rdx, sha256_length]⟩) hm ?_
  intro t16 Q hQ hsv hdf hs hm
  replace hcs := hcs.saved hsv
  clear hsv
  rw [a15rdi, a15rdx] at hQ
  rw [hQ] at hm
  replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Owned 8192 (S + 0x8520#64) ⋆ (Request q f ⋆ (K ⋆ (Eq ((signedHeaders i ++ 0 :: pad).At (S + 0x8420#64)) ⋆ (M ⋆ (Eq ((canonicalRequest i ++ 0 :: pad3).At (S + 0x420#64)) ⋆ (Eq ((sha256 (canonicalRequest i)).At S) ⋆ (Eq ((bytesToHexLower (sha256 (canonicalRequest i)) ++ [0]).At (S + 0x3d0#64))))))))))))) hm (by ac_rfl)
  replace hm := Owned.intro (n := 32) (mem_perm (Q := Eq ((sha256 (canonicalRequest i)).At S) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Owned 8192 (S + 0x8520#64) ⋆ (Request q f ⋆ (K ⋆ (Eq ((signedHeaders i ++ 0 :: pad).At (S + 0x8420#64)) ⋆ (M ⋆ (Eq ((canonicalRequest i ++ 0 :: pad3).At (S + 0x420#64)) ⋆ (Eq ((bytesToHexLower (sha256 (canonicalRequest i)) ++ [0]).At (S + 0x3d0#64))))))))))))) hm (by ac_rfl)) (sha256_length _)
  replace hm := Owned.intro (n := 32768) (mem_perm (Q := Eq ((canonicalRequest i ++ 0 :: pad3).At (S + 0x420#64)) ⋆ (Owned 32 S ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Owned 8192 (S + 0x8520#64) ⋆ (Request q f ⋆ (K ⋆ (Eq ((signedHeaders i ++ 0 :: pad).At (S + 0x8420#64)) ⋆ (M ⋆ (Eq ((bytesToHexLower (sha256 (canonicalRequest i)) ++ [0]).At (S + 0x3d0#64))))))))))))) hm (by ac_rfl)) (hcr)
  exact hk t16 hcs hdf hs (mem_perm hm (by ac_rfl))

/-- The string to sign. -/
theorem string_to_sign (ext : Program) [WellFormedLayout (readRangeAsm ++ Signer ext)] {w : World} {e : Nat} (he : e ≤ 2 ^ 32)
    (o : OutsideSign w (Signer ext) e) (lit : SignLiterals w ext) (t : MachineData) (S q bp x12 out x14 x15 : BitVec 64)
    (f : Nat → BitVec 64) (i : SignInput) (M : Mem 64 → Prop) (fld : Fields w M f i) (K : Mem 64 → Prop) (post : MachineState → Prop)
    (hal : S.toNat % 16 = 0) (hdf : t.df = false) (hs : t.regs.rsp.toBitVec = S)
    (hcs : CS t q (S + 0x3d0#64) x12 out x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Owned 512 (S + 0x1d0#64) ⋆ (Eq ((bytesToHexLower (sha256 (canonicalRequest i)) ++ [0]).At (S + 0x3d0#64)) ⋆ (Request q f ⋆ (M ⋆ (w.lib ⋆ (K))))))))
    (hf : ∀ u : MachineData, u.df = false → u.regs.rsp.toBitVec = S → u.regs.rax.toBitVec = 0xffffffff#64 → w.Fails ∨ ¬ Fits i →
      (u.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Owned 512 (S + 0x1d0#64) ⋆ (Owned 65 (S + 0x3d0#64) ⋆ (Request q f ⋆ (M ⋆ (w.lib ⋆ (K)))))))) → Runs (Signer ext) u (pcAt (Signer ext) 515) post)
    (hk : ∀ (u : MachineData) (n : BitVec 64) (pad3 : List UInt8), CS u q (S + 0x3d0#64) n out x14 x15 → n.setWidth 32 = .ofNat 32 (stringToSign i).length →
      u.df = false → u.regs.rsp.toBitVec = S → (stringToSign i).length < 512 → (stringToSign i ++ 0 :: pad3).length = 512 →
      (u.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Eq ((stringToSign i ++ 0 :: pad3).At (S + 0x1d0#64)) ⋆ (Owned 65 (S + 0x3d0#64) ⋆ (Request q f ⋆ (M ⋆ (w.lib ⋆ (K)))))))) → Runs (Signer ext) u (pcAt (Signer ext) 433) post) :
    Runs (Signer ext) t (pcAt (Signer ext) 419) post := by
  have n0 : S - 16#64 - 8#64 = S - 24#64 := sub_sub' _ _ _ _ rfl
  replace hm := mem_perm (Q := Owned 8 (S - 16#64) ⋆ (Owned 8 (S - 24#64) ⋆ (Owned 8 (S - 32#64) ⋆ (Owned 8 (S - 40#64) ⋆ (Reserve e (S - 40#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Owned 512 (S + 0x1d0#64) ⋆ (Eq ((bytesToHexLower (sha256 (canonicalRequest i)) ++ [0]).At (S + 0x3d0#64)) ⋆ (Request q f ⋆ (M ⋆ (w.lib ⋆ (K)))))))))))) hm (by rw [reserve_split e S he]; ac_rfl)
  refine sg_419 ext t S q (S + 0x3d0#64) x12 out x14 x15 f (Owned 8 (S - 24#64) ⋆ (Owned 8 (S - 32#64) ⋆ (Owned 8 (S - 40#64) ⋆ (Reserve e (S - 40#64) ⋆ (Owned 512 (S + 0x1d0#64) ⋆ (Eq ((bytesToHexLower (sha256 (canonicalRequest i)) ++ [0]).At (S + 0x3d0#64)) ⋆ (M ⋆ (w.lib ⋆ (K))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t1 hcs hdu hs a1rax a1rdi a1rsi a1rdx a1rcx a1r8 a1r9 hm
  replace hdf := hdu.trans hdf
  refine sg_425 ext t1 _ ?_
  intro t2 hcg hdu hs2 a2rax a2rdi a2rsi a2rcx a2r8 a2r9 a2rdx hmu
  replace hdf := hdu.trans hdf
  replace hcs := hcg _ _ _ _ _ _ hcs
  rw [← hmu] at hm
  replace a2rdi := (congrArg UInt64.toBitVec a2rdi).trans a1rdi
  replace a2rcx := (congrArg UInt64.toBitVec a2rcx).trans a1rcx
  replace a2r8 := (congrArg UInt64.toBitVec a2r8).trans a1r8
  replace a2r9 := (congrArg UInt64.toBitVec a2r9).trans a1r9
  replace hs := (congrArg UInt64.toBitVec hs2).trans hs
  refine sg_426 ext t2 S q (S + 0x3d0#64) x12 out x14 x15 (Word (f 7) (S - 16#64) ⋆ (Word (S + 0x3d0#64) (S - 8#64) ⋆ (Request q f ⋆ (Owned 8 (S - 32#64) ⋆ (Owned 8 (S - 40#64) ⋆ (Reserve e (S - 40#64) ⋆ (Owned 512 (S + 0x1d0#64) ⋆ (Eq ((bytesToHexLower (sha256 (canonicalRequest i)) ++ [0]).At (S + 0x3d0#64)) ⋆ (M ⋆ (w.lib ⋆ (K))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t3 hcs hdu hs a3rax a3rdi a3rsi a3rdx a3rcx a3r8 a3r9 hm
  replace hdf := hdu.trans hdf
  rw [a2rdi] at a3rdi
  rw [a2rdx] at a3rdx
  rw [a2rcx] at a3rcx
  rw [a2r8] at a3r8
  rw [a2r9] at a3r9
  replace hm := mem_perm (Q := Reserve (e + 16) (S - 24#64) ⋆ (Word ((pcAt (Signer ext) 429).toBitVec) (S - 24#64) ⋆ (Word (f 7) (S - 16#64) ⋆ (Word (S + 0x3d0#64) (S - 8#64) ⋆ (Request q f ⋆ (Owned 512 (S + 0x1d0#64) ⋆ (Eq ((bytesToHexLower (sha256 (canonicalRequest i)) ++ [0]).At (S + 0x3d0#64)) ⋆ (M ⋆ (w.lib ⋆ (K)))))))))) hm (by rw [reserve_two e S he]; ac_rfl)
  have hren : render (ascii "AWS4-HMAC-SHA256\n%s\n%s/%s/%s/aws4_request\n%s") ([(f 4, i.amzDate), (f 5, i.dateStamp), (f 6, i.region), (f 7, i.service), (S + 0x3d0#64, bytesToHexLower (sha256 (canonicalRequest i)))].map (·.2)) = some (stringToSign i) := ren_sign _ _ _ _ _
  have hstr : ∀ a ∈ [(f 4, i.amzDate), (f 5, i.dateStamp), (f 6, i.region), (f 7, i.service), (S + 0x3d0#64, bytesToHexLower (sha256 (canonicalRequest i)))], Str w (M ⋆ Eq ((bytesToHexLower (sha256 (canonicalRequest i)) ++ [0]).At (S + 0x3d0#64))) a.1 a.2 := by
    simp only [List.forall_mem_cons]
    exact ⟨fld.amzDate.frame _, fld.dateStamp.frame _, fld.region.frame _, fld.service.frame _, str_buf w M _ _ [] (hex_nonzero _) (by simp [hex_length, sha256_length]), by simp⟩
  have np2 : S - 24#64 + 8#64 = S - 16#64 := sub_addl _ _ _ _ rfl
  have np3 : S - 16#64 + 8#64 = S - 8#64 := sub_addl _ _ _ _ rfl
  have hrs := hs
  replace hm := mem_perm (Q := Word ((pcAt (Signer ext) 429).toBitVec) (S - 24#64) ⋆ (Reserve (e + 16) (S - 24#64) ⋆ ((Owned 512 (S + 0x1d0#64) ⋆ (Word (f 7) (S - 16#64) ⋆ (Word (S + 0x3d0#64) (S - 8#64) ⋆ (M ⋆ (Eq ((bytesToHexLower (sha256 (canonicalRequest i)) ++ [0]).At (S + 0x3d0#64))))))) ⋆ (w.lib ⋆ (Request q f ⋆ (K)))))) hm (by ac_rfl)
  refine call_at (P := Owned 512 (S + 0x1d0#64) ⋆ (Word (f 7) (S - 16#64) ⋆ (Word (S + 0x3d0#64) (S - 8#64) ⋆ (M ⋆ (Eq ((bytesToHexLower (sha256 (canonicalRequest i)) ++ [0]).At (S + 0x3d0#64))))))) (R := Request q f ⋆ (K)) (FnAt.more_stack (o.snprintf (M ⋆ Eq ((bytesToHexLower (sha256 (canonicalRequest i)) ++ [0]).At (S + 0x3d0#64))) 512 _ _ [(f 4, i.amzDate), (f 5, i.dateStamp), (f 6, i.region), (f 7, i.service), (S + 0x3d0#64, bytesToHexLower (sha256 (canonicalRequest i)))] [f 7, S + 0x3d0#64] (by decide) (by decide) hren hstr) 16 (by omega)) (S - 16#64) (S - 24#64) n0 (align_sub S _ hal (by decide)) hs hdf (⟨a3rsi, by rw [a3rdx]; exact lit.toSign, a3rax, by rw [a3rcx, a3r8, a3r9]; rfl, by rw [a3rdi, hs, np2]; simp only [Pushed, sep_emp, np3, sep_assoc]⟩) hm ?_
  intro t4 Q hQ hsv hdf hs hm
  replace hcs := hcs.saved hsv
  clear hsv
  obtain ⟨st, hst, hpr, hQ⟩ := hQ
  rw [a3rdi, hrs, np2] at hQ
  simp only [List.length_cons, List.length_nil, Popped, sep_emp, np3, sep_assoc] at hQ
  rw [hQ] at hm
  replace hm := mem_perm (Q := Owned 8 (S - 24#64) ⋆ (Reserve (e + 16) (S - 24#64) ⋆ (w.lib ⋆ (Request q f ⋆ (K ⋆ (Eq (st.At (S + 0x1d0#64)) ⋆ (Owned 8 (S - 16#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M ⋆ (Eq ((bytesToHexLower (sha256 (canonicalRequest i)) ++ [0]).At (S + 0x3d0#64)))))))))))) hm (by ac_rfl)
  replace hm := Owned.intro (n := 65) (mem_perm (Q := Eq ((bytesToHexLower (sha256 (canonicalRequest i)) ++ [0]).At (S + 0x3d0#64)) ⋆ (Owned 8 (S - 24#64) ⋆ (Reserve (e + 16) (S - 24#64) ⋆ (w.lib ⋆ (Request q f ⋆ (K ⋆ (Eq (st.At (S + 0x1d0#64)) ⋆ (Owned 8 (S - 16#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))))))))) hm (by ac_rfl)) (by simp [hex_length, sha256_length])
  replace hm := mem_perm (Q := Reserve e (S - 40#64) ⋆ (Owned 8 (S - 32#64) ⋆ (Owned 8 (S - 40#64) ⋆ (Owned 65 (S + 0x3d0#64) ⋆ (Owned 8 (S - 24#64) ⋆ (w.lib ⋆ (Request q f ⋆ (K ⋆ (Eq (st.At (S + 0x1d0#64)) ⋆ (Owned 8 (S - 16#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))))))))))) hm (by rw [reserve_two e S he]; ac_rfl)
  replace hm := mem_perm (Q := Reserve (e + 32) (S - 8#64) ⋆ (Owned 65 (S + 0x3d0#64) ⋆ (w.lib ⋆ (Request q f ⋆ (K ⋆ (Eq (st.At (S + 0x1d0#64)) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))))))) hm (by rw [reserve_split e S he]; ac_rfl)
  refine sg_429 ext t4 S q (S + 0x3d0#64) x12 out x14 x15 (Reserve (e + 32) (S - 8#64) ⋆ (Owned 65 (S + 0x3d0#64) ⋆ (w.lib ⋆ (Request q f ⋆ (K ⋆ (Eq (st.At (S + 0x1d0#64)) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t5 hcs hdu hs a5rax a5rdi a5rsi a5rdx a5rcx a5r8 a5r9 hm
  replace hdf := hdu.trans hdf
  split
  all_goals rename_i hc
  · skip
    refine sg_563 ext t5 S q (S + 0x3d0#64) ((t4.regs.rax.toBitVec.setWidth 32).setWidth 64) out x14 x15 (Reserve (e + 32) (S - 8#64) ⋆ (Owned 65 (S + 0x3d0#64) ⋆ (w.lib ⋆ (Request q f ⋆ (K ⋆ (Eq (st.At (S + 0x1d0#64)) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
    intro t6 hcs hdu hs a6rax a6rdi a6rsi a6rdx a6rcx a6r8 a6r9 hm
    replace hdf := hdu.trans hdf
    replace hm := Owned.intro (n := 512) (mem_perm (Q := Eq (st.At (S + 0x1d0#64)) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Owned 65 (S + 0x3d0#64) ⋆ (w.lib ⋆ (Request q f ⋆ (K ⋆ (Owned 8 (S - 8#64) ⋆ (M)))))))) hm (by ac_rfl)) (hst)
    exact hf t6 hdf hs a6rax ((unfitted (n := 512) (by decide) hc hpr).imp_right fun h g => absurd g.toSign (Nat.not_lt.mpr h)) (mem_perm hm (by ac_rfl))
  obtain ⟨hl2, hax, pad3, rfl⟩ := fitted (n := 512) (by decide) (by decide) hc hpr
  exact hk t5 _ pad3 hcs (trunc32 _ _ hax) hdf hs hl2 hst (mem_perm hm (by ac_rfl))

/-- `AWS4` and the secret key, side by side. -/
theorem secret_key (ext : Program) [WellFormedLayout (readRangeAsm ++ Signer ext)] {w : World} {e : Nat} (he : e ≤ 2 ^ 32)
    (o : OutsideSign w (Signer ext) e) (lit : SignLiterals w ext) (t : MachineData) (S q bp x12 out x14 x15 : BitVec 64)
    (f : Nat → BitVec 64) (i : SignInput) (M : Mem 64 → Prop) (fld : Fields w M f i) (K : Mem 64 → Prop) (post : MachineState → Prop)
    (hal : S.toNat % 16 = 0) (hdf : t.df = false) (hs : t.regs.rsp.toBitVec = S)
    (hcs : CS t q bp x12 out x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Owned 256 (S + 0xd0#64) ⋆ (Request q f ⋆ (M ⋆ (w.lib ⋆ (K)))))))
    (hf : ∀ u : MachineData, u.df = false → u.regs.rsp.toBitVec = S → u.regs.rax.toBitVec = 0xffffffff#64 → w.Fails ∨ ¬ Fits i →
      (u.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Owned 256 (S + 0xd0#64) ⋆ (Request q f ⋆ (M ⋆ (w.lib ⋆ (K))))))) → Runs (Signer ext) u (pcAt (Signer ext) 515) post)
    (hk : ∀ (u : MachineData) (n y : BitVec 64) (pad : List UInt8), CS u q n x12 out y (S + 0xd0#64) → n.toNat = i.secretKey.length → i.secretKey.length ≤ 252 →
      u.df = false → u.regs.rsp.toBitVec = S → ((ascii "AWS4" ++ i.secretKey) ++ pad).length = 256 →
      (u.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Eq (((ascii "AWS4" ++ i.secretKey) ++ pad).At (S + 0xd0#64)) ⋆ (Request q f ⋆ (M ⋆ (w.lib ⋆ (K))))))) → Runs (Signer ext) u (pcAt (Signer ext) 445) post) :
    Runs (Signer ext) t (pcAt (Signer ext) 433) post := by
  refine sg_433 ext t S q bp x12 out x14 x15 f (Reserve (e + 32) (S - 8#64) ⋆ (Owned 256 (S + 0xd0#64) ⋆ (M ⋆ (w.lib ⋆ (K))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t1 hcs hdu hs a1rax a1rdi a1rsi a1rdx a1rcx a1r8 a1r9 hm
  replace hdf := hdu.trans hdf
  replace hm := mem_perm (Q := Word ((pcAt (Signer ext) 436).toBitVec) (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ ((M) ⋆ (w.lib ⋆ (Request q f ⋆ (Owned 256 (S + 0xd0#64) ⋆ (K))))))) hm (by ac_rfl)
  refine call_at (P := M) (R := Request q f ⋆ (Owned 256 (S + 0xd0#64) ⋆ (K))) (FnAt.more_stack (o.strlen M i.secretKey) 32 (by omega)) S (S - 8#64) rfl hal hs hdf (⟨by rw [a1rdi]; exact fld.secretKey, rfl⟩) hm ?_
  intro t2 Q hQ hsv hdf hs hm
  replace hcs := hcs.saved hsv
  clear hsv
  obtain ⟨hsk, hQ⟩ := hQ
  rw [hQ] at hm
  replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Request q f ⋆ (Owned 256 (S + 0xd0#64) ⋆ (K ⋆ (M))))))) hm (by ac_rfl)
  refine sg_436 ext t2 S q bp x12 out (f 9) x15 (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Request q f ⋆ (Owned 256 (S + 0xd0#64) ⋆ (K ⋆ (M))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t3 hcs hdu hs a3rax a3rdi a3rsi a3rdx a3rcx a3r8 a3r9 hm
  replace hdf := hdu.trans hdf
  split
  all_goals rename_i hc
  · skip
    refine sg_566 ext t3 S q t2.regs.rax.toBitVec x12 out (f 9) x15 (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Request q f ⋆ (Owned 256 (S + 0xd0#64) ⋆ (K ⋆ (M))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
    intro t4 hcs hdu hs a4rax a4rdi a4rsi a4rdx a4rcx a4r8 a4r9 hm
    replace hdf := hdu.trans hdf
    exact hf t4 hdf hs a4rax (.inr fun g => absurd (hsk ▸ hc) (Nat.not_lt.mpr g.secret)) (mem_perm hm (by ac_rfl))
  have hle : i.secretKey.length ≤ 252 := by rw [← hsk]; exact Nat.not_lt.mp hc
  replace hm := mem_perm (Q := Owned 4 (S + 0xd0#64) ⋆ (Owned i.secretKey.length (S + 0xd4#64) ⋆ (Owned (252 - i.secretKey.length) (S + 0xd4#64 + .ofNat 64 i.secretKey.length) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Request q f ⋆ (K ⋆ (M))))))))) hm (by rw [key_split S _ hle]; ac_rfl)
  refine sg_439 ext t3 S q t2.regs.rax.toBitVec x12 out (f 9) x15 (Owned i.secretKey.length (S + 0xd4#64) ⋆ (Owned (252 - i.secretKey.length) (S + 0xd4#64 + .ofNat 64 i.secretKey.length) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Request q f ⋆ (K ⋆ (M))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t5 hcs hdu hs a5rax a5rdi a5rsi a5rdx a5rcx a5r8 a5r9 hm
  replace hdf := hdu.trans hdf
  rw [a3rax] at a5rax
  rw [a3rax] at a5rdx
  replace hm := mem_perm (Q := Word ((pcAt (Signer ext) 445).toBitVec) (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ ((Owned i.secretKey.length (S + 0xd4#64) ⋆ (M)) ⋆ (w.lib ⋆ (Eq ((Int.toBytes 4 (0x34535741#32).toInt).At (S + 0xd0#64)) ⋆ (Owned (252 - i.secretKey.length) (S + 0xd4#64 + .ofNat 64 i.secretKey.length) ⋆ (Request q f ⋆ (K)))))))) hm (by ac_rfl)
  refine call_at (P := Owned i.secretKey.length (S + 0xd4#64) ⋆ (M)) (R := Eq ((Int.toBytes 4 (0x34535741#32).toInt).At (S + 0xd0#64)) ⋆ (Owned (252 - i.secretKey.length) (S + 0xd4#64 + .ofNat 64 i.secretKey.length) ⋆ (Request q f ⋆ (K)))) (FnAt.more_stack (o.memcpy M i.secretKey) 32 (by omega)) S (S - 8#64) rfl hal hs hdf (⟨by rw [a5rsi]; exact fld.secretKey, by rw [a5rdx]; exact hsk, by rw [a5rdi]⟩) hm ?_
  intro t6 Q hQ hsv hdf hs hm
  replace hcs := hcs.saved hsv
  clear hsv
  rw [a5rdi] at hQ
  rw [hQ] at hm
  replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Eq ((Int.toBytes 4 (0x34535741#32).toInt).At (S + 0xd0#64)) ⋆ (Owned (252 - i.secretKey.length) (S + 0xd4#64 + .ofNat 64 i.secretKey.length) ⋆ (Request q f ⋆ (K ⋆ (Eq (i.secretKey.At (S + 0xd4#64)) ⋆ (M))))))))) hm (by ac_rfl)
  obtain ⟨pad, hpl, hm⟩ := Owned.elim (mem_perm (Q := Owned (252 - i.secretKey.length) (S + 0xd4#64 + .ofNat 64 i.secretKey.length) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Eq ((Int.toBytes 4 (0x34535741#32).toInt).At (S + 0xd0#64)) ⋆ (Request q f ⋆ (K ⋆ (Eq (i.secretKey.At (S + 0xd4#64)) ⋆ (M))))))))) hm (by ac_rfl))
  replace hm := mem_perm (Q := Eq (((ascii "AWS4" ++ i.secretKey) ++ pad).At (S + 0xd0#64)) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Request q f ⋆ (K ⋆ (M))))))) hm (by rw [← key_join S _ pad hle hpl]; ac_rfl)
  have ha : (ascii "AWS4").length = 4 := by decide
  exact hk t6 _ _ pad hcs hsk hle hdf hs (by simp only [List.length_append, hpl, ha]; omega) (mem_perm hm (by ac_rfl))

/-- The signing key and the signature. -/
theorem signature_hex (ext : Program) [WellFormedLayout (readRangeAsm ++ Signer ext)] {w : World} {e : Nat} (he : e ≤ 2 ^ 32)
    (o : OutsideSign w (Signer ext) e) (lit : SignLiterals w ext) (t : MachineData) (S q bp x12 out x14 x15 : BitVec 64)
    (f : Nat → BitVec 64) (i : SignInput) (M : Mem 64 → Prop) (fld : Fields w M f i) (K : Mem 64 → Prop) (post : MachineState → Prop)
    (hal : S.toNat % 16 = 0) (hdf : t.df = false) (hs : t.regs.rsp.toBitVec = S) (n m y : BitVec 64) (pad pad3 : List UInt8)
    (hcs : CS t q n m out y (S + 0xd0#64)) (hn : n.toNat = i.secretKey.length) (hle : i.secretKey.length ≤ 252)
    (hkl : ((ascii "AWS4" ++ i.secretKey) ++ pad).length = 256) (hm3 : (m).setWidth 32 = .ofNat 32 (stringToSign i).length)
    (hl2 : (stringToSign i).length < 512) (hst : (stringToSign i ++ 0 :: pad3).length = 512)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Owned 65 (S + 0x20#64) ⋆ (Owned 32 (S + 0x70#64) ⋆ (Owned 32 (S + 0x90#64) ⋆ (Owned 32 (S + 0xb0#64) ⋆ (Eq (((ascii "AWS4" ++ i.secretKey) ++ pad).At (S + 0xd0#64)) ⋆ (Eq ((stringToSign i ++ 0 :: pad3).At (S + 0x1d0#64)) ⋆ (Request q f ⋆ (M ⋆ (w.lib ⋆ (K))))))))))))
    (hk : ∀ (u : MachineData) (y1 y2 y3 y4 : BitVec 64), CS u q y1 y2 out y3 y4 → u.df = false → u.regs.rsp.toBitVec = S →
      (u.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Eq ((signature i ++ [0]).At (S + 0x20#64)) ⋆ (Owned 32 (S + 0x70#64) ⋆ (Owned 32 (S + 0x90#64) ⋆ (Owned 32 (S + 0xb0#64) ⋆ (Owned 256 (S + 0xd0#64) ⋆ (Owned 512 (S + 0x1d0#64) ⋆ (Request q f ⋆ (M ⋆ (w.lib ⋆ (K)))))))))))) → Runs (Signer ext) u (pcAt (Signer ext) 491) post) :
    Runs (Signer ext) t (pcAt (Signer ext) 445) post := by
  have ha : (ascii "AWS4").length = 4 := by decide
  obtain ⟨s1, s2, s3⟩ := sign_short hl2
  refine sg_445 ext t S q n m out y (S + 0xd0#64) f (Reserve (e + 32) (S - 8#64) ⋆ (Owned 65 (S + 0x20#64) ⋆ (Owned 32 (S + 0x70#64) ⋆ (Owned 32 (S + 0x90#64) ⋆ (Owned 32 (S + 0xb0#64) ⋆ (Eq (((ascii "AWS4" ++ i.secretKey) ++ pad).At (S + 0xd0#64)) ⋆ (Eq ((stringToSign i ++ 0 :: pad3).At (S + 0x1d0#64)) ⋆ (M ⋆ (w.lib ⋆ (K)))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t1 hcs hdu hs a1rax a1rdi a1rsi a1rdx a1rcx a1r8 a1r9 hm
  replace hdf := hdu.trans hdf
  replace hm := mem_perm (Q := Word ((pcAt (Signer ext) 448).toBitVec) (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ ((M) ⋆ (w.lib ⋆ (Request q f ⋆ (Owned 65 (S + 0x20#64) ⋆ (Owned 32 (S + 0x70#64) ⋆ (Owned 32 (S + 0x90#64) ⋆ (Owned 32 (S + 0xb0#64) ⋆ (Eq (((ascii "AWS4" ++ i.secretKey) ++ pad).At (S + 0xd0#64)) ⋆ (Eq ((stringToSign i ++ 0 :: pad3).At (S + 0x1d0#64)) ⋆ (K)))))))))))) hm (by ac_rfl)
  refine call_at (P := M) (R := Request q f ⋆ (Owned 65 (S + 0x20#64) ⋆ (Owned 32 (S + 0x70#64) ⋆ (Owned 32 (S + 0x90#64) ⋆ (Owned 32 (S + 0xb0#64) ⋆ (Eq (((ascii "AWS4" ++ i.secretKey) ++ pad).At (S + 0xd0#64)) ⋆ (Eq ((stringToSign i ++ 0 :: pad3).At (S + 0x1d0#64)) ⋆ (K)))))))) (FnAt.more_stack (o.strlen M i.dateStamp) 32 (by omega)) S (S - 8#64) rfl hal hs hdf (⟨by rw [a1rdi]; exact fld.dateStamp, rfl⟩) hm ?_
  intro t2 Q hQ hsv hdf hs hm
  replace hcs := hcs.saved hsv
  clear hsv
  obtain ⟨h1, hQ⟩ := hQ
  rw [hQ] at hm
  replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Request q f ⋆ (Owned 65 (S + 0x20#64) ⋆ (Owned 32 (S + 0x70#64) ⋆ (Owned 32 (S + 0x90#64) ⋆ (Owned 32 (S + 0xb0#64) ⋆ (Eq (((ascii "AWS4" ++ i.secretKey) ++ pad).At (S + 0xd0#64)) ⋆ (Eq ((stringToSign i ++ 0 :: pad3).At (S + 0x1d0#64)) ⋆ (K ⋆ (M)))))))))))) hm (by ac_rfl)
  refine sg_448 ext t2 S q n m out (f 5) (S + 0xd0#64) (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Request q f ⋆ (Owned 65 (S + 0x20#64) ⋆ (Owned 32 (S + 0x70#64) ⋆ (Owned 32 (S + 0x90#64) ⋆ (Owned 32 (S + 0xb0#64) ⋆ (Eq (((ascii "AWS4" ++ i.secretKey) ++ pad).At (S + 0xd0#64)) ⋆ (Eq ((stringToSign i ++ 0 :: pad3).At (S + 0x1d0#64)) ⋆ (K ⋆ (M))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t3 hcs hdu hs a3rax a3rdi a3rsi a3rdx a3rcx a3r8 a3r9 hm
  replace hdf := hdu.trans hdf
  replace hm := mem_perm (Q := Word ((pcAt (Signer ext) 455).toBitVec) (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ ((Owned 32 (S + 0xb0#64) ⋆ (M ⋆ (Eq (((ascii "AWS4" ++ i.secretKey) ++ pad).At (S + 0xd0#64))))) ⋆ (w.lib ⋆ (Request q f ⋆ (Owned 65 (S + 0x20#64) ⋆ (Owned 32 (S + 0x70#64) ⋆ (Owned 32 (S + 0x90#64) ⋆ (Eq ((stringToSign i ++ 0 :: pad3).At (S + 0x1d0#64)) ⋆ (K)))))))))) hm (by ac_rfl)
  refine call_at (P := Owned 32 (S + 0xb0#64) ⋆ (M ⋆ (Eq (((ascii "AWS4" ++ i.secretKey) ++ pad).At (S + 0xd0#64))))) (R := Request q f ⋆ (Owned 65 (S + 0x20#64) ⋆ (Owned 32 (S + 0x70#64) ⋆ (Owned 32 (S + 0x90#64) ⋆ (Eq ((stringToSign i ++ 0 :: pad3).At (S + 0x1d0#64)) ⋆ (K)))))) (FnAt.more_stack (o.hmac ((M ⋆ Eq (((ascii "AWS4" ++ i.secretKey) ++ pad).At (S + 0xd0#64)))) (ascii "AWS4" ++ i.secretKey) (i.dateStamp) (by simp [ha]; omega) (by omega)) 32 (by omega)) S (S - 8#64) rfl hal hs hdf (⟨by rw [a3rsi]; exact (holds_buf M _ _ _ (by rw [hkl]; decide)), by rw [a3rdx]; exact by rw [List.length_append, ha]; exact len4 hn, by rw [a3rcx]; exact fld.dateStamp.frame _, by rw [a3r8]; exact len32 h1, by rw [a3rdi]⟩) hm ?_
  intro t4 Q hQ hsv hdf hs hm
  replace hcs := hcs.saved hsv
  clear hsv
  rw [a3rdi] at hQ
  rw [hQ] at hm
  replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Request q f ⋆ (Owned 65 (S + 0x20#64) ⋆ (Owned 32 (S + 0x70#64) ⋆ (Owned 32 (S + 0x90#64) ⋆ (Eq ((stringToSign i ++ 0 :: pad3).At (S + 0x1d0#64)) ⋆ (K ⋆ (Eq ((hmac_sha256 (ascii "AWS4" ++ i.secretKey) (i.dateStamp)).At (S + 0xb0#64)) ⋆ (M ⋆ (Eq (((ascii "AWS4" ++ i.secretKey) ++ pad).At (S + 0xd0#64)))))))))))))) hm (by ac_rfl)
  replace hm := Owned.intro (n := 256) (mem_perm (Q := Eq (((ascii "AWS4" ++ i.secretKey) ++ pad).At (S + 0xd0#64)) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Request q f ⋆ (Owned 65 (S + 0x20#64) ⋆ (Owned 32 (S + 0x70#64) ⋆ (Owned 32 (S + 0x90#64) ⋆ (Eq ((stringToSign i ++ 0 :: pad3).At (S + 0x1d0#64)) ⋆ (K ⋆ (Eq ((hmac_sha256 (ascii "AWS4" ++ i.secretKey) (i.dateStamp)).At (S + 0xb0#64)) ⋆ (M)))))))))))) hm (by ac_rfl)) (hkl)
  refine sg_455 ext t4 S q (S + 0xb0#64) m out (f 5) (S + 0xd0#64) f (Owned 256 (S + 0xd0#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Owned 65 (S + 0x20#64) ⋆ (Owned 32 (S + 0x70#64) ⋆ (Owned 32 (S + 0x90#64) ⋆ (Eq ((stringToSign i ++ 0 :: pad3).At (S + 0x1d0#64)) ⋆ (K ⋆ (Eq ((hmac_sha256 (ascii "AWS4" ++ i.secretKey) (i.dateStamp)).At (S + 0xb0#64)) ⋆ (M)))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t5 hcs hdu hs a5rax a5rdi a5rsi a5rdx a5rcx a5r8 a5r9 hm
  replace hdf := hdu.trans hdf
  replace hm := mem_perm (Q := Word ((pcAt (Signer ext) 458).toBitVec) (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ ((M) ⋆ (w.lib ⋆ (Request q f ⋆ (Owned 256 (S + 0xd0#64) ⋆ (Owned 65 (S + 0x20#64) ⋆ (Owned 32 (S + 0x70#64) ⋆ (Owned 32 (S + 0x90#64) ⋆ (Eq ((stringToSign i ++ 0 :: pad3).At (S + 0x1d0#64)) ⋆ (K ⋆ (Eq ((hmac_sha256 (ascii "AWS4" ++ i.secretKey) (i.dateStamp)).At (S + 0xb0#64)))))))))))))) hm (by ac_rfl)
  refine call_at (P := M) (R := Request q f ⋆ (Owned 256 (S + 0xd0#64) ⋆ (Owned 65 (S + 0x20#64) ⋆ (Owned 32 (S + 0x70#64) ⋆ (Owned 32 (S + 0x90#64) ⋆ (Eq ((stringToSign i ++ 0 :: pad3).At (S + 0x1d0#64)) ⋆ (K ⋆ (Eq ((hmac_sha256 (ascii "AWS4" ++ i.secretKey) (i.dateStamp)).At (S + 0xb0#64)))))))))) (FnAt.more_stack (o.strlen M i.region) 32 (by omega)) S (S - 8#64) rfl hal hs hdf (⟨by rw [a5rdi]; exact fld.region, rfl⟩) hm ?_
  intro t6 Q hQ hsv hdf hs hm
  replace hcs := hcs.saved hsv
  clear hsv
  obtain ⟨h2, hQ⟩ := hQ
  rw [hQ] at hm
  replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Request q f ⋆ (Owned 256 (S + 0xd0#64) ⋆ (Owned 65 (S + 0x20#64) ⋆ (Owned 32 (S + 0x70#64) ⋆ (Owned 32 (S + 0x90#64) ⋆ (Eq ((stringToSign i ++ 0 :: pad3).At (S + 0x1d0#64)) ⋆ (K ⋆ (Eq ((hmac_sha256 (ascii "AWS4" ++ i.secretKey) (i.dateStamp)).At (S + 0xb0#64)) ⋆ (M)))))))))))) hm (by ac_rfl)
  refine sg_458 ext t6 S q (S + 0xb0#64) m out (f 5) (f 6) (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Request q f ⋆ (Owned 256 (S + 0xd0#64) ⋆ (Owned 65 (S + 0x20#64) ⋆ (Owned 32 (S + 0x70#64) ⋆ (Owned 32 (S + 0x90#64) ⋆ (Eq ((stringToSign i ++ 0 :: pad3).At (S + 0x1d0#64)) ⋆ (K ⋆ (Eq ((hmac_sha256 (ascii "AWS4" ++ i.secretKey) (i.dateStamp)).At (S + 0xb0#64)) ⋆ (M))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t7 hcs hdu hs a7rax a7rdi a7rsi a7rdx a7rcx a7r8 a7r9 hm
  replace hdf := hdu.trans hdf
  replace hm := mem_perm (Q := Word ((pcAt (Signer ext) 465).toBitVec) (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ ((Owned 32 (S + 0x90#64) ⋆ (M ⋆ (Eq ((hmac_sha256 (ascii "AWS4" ++ i.secretKey) (i.dateStamp)).At (S + 0xb0#64))))) ⋆ (w.lib ⋆ (Request q f ⋆ (Owned 256 (S + 0xd0#64) ⋆ (Owned 65 (S + 0x20#64) ⋆ (Owned 32 (S + 0x70#64) ⋆ (Eq ((stringToSign i ++ 0 :: pad3).At (S + 0x1d0#64)) ⋆ (K)))))))))) hm (by ac_rfl)
  refine call_at (P := Owned 32 (S + 0x90#64) ⋆ (M ⋆ (Eq ((hmac_sha256 (ascii "AWS4" ++ i.secretKey) (i.dateStamp)).At (S + 0xb0#64))))) (R := Request q f ⋆ (Owned 256 (S + 0xd0#64) ⋆ (Owned 65 (S + 0x20#64) ⋆ (Owned 32 (S + 0x70#64) ⋆ (Eq ((stringToSign i ++ 0 :: pad3).At (S + 0x1d0#64)) ⋆ (K)))))) (FnAt.more_stack (o.hmac ((M ⋆ Eq ((hmac_sha256 (ascii "AWS4" ++ i.secretKey) (i.dateStamp)).At (S + 0xb0#64)))) (hmac_sha256 (ascii "AWS4" ++ i.secretKey) (i.dateStamp)) (i.region) (by rw [hmac_length]; decide) (by omega)) 32 (by omega)) S (S - 8#64) rfl hal hs hdf (⟨by rw [a7rsi]; exact (holds_self _ _ _ (by rw [hmac_length]; decide)), by rw [a7rdx]; exact by rw [hmac_length]; rfl, by rw [a7rcx]; exact fld.region.frame _, by rw [a7r8]; exact len32 h2, by rw [a7rdi]⟩) hm ?_
  intro t8 Q hQ hsv hdf hs hm
  replace hcs := hcs.saved hsv
  clear hsv
  rw [a7rdi] at hQ
  rw [hQ] at hm
  replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Request q f ⋆ (Owned 256 (S + 0xd0#64) ⋆ (Owned 65 (S + 0x20#64) ⋆ (Owned 32 (S + 0x70#64) ⋆ (Eq ((stringToSign i ++ 0 :: pad3).At (S + 0x1d0#64)) ⋆ (K ⋆ (Eq ((hmac_sha256 (hmac_sha256 (ascii "AWS4" ++ i.secretKey) (i.dateStamp)) (i.region)).At (S + 0x90#64)) ⋆ (M ⋆ (Eq ((hmac_sha256 (ascii "AWS4" ++ i.secretKey) (i.dateStamp)).At (S + 0xb0#64)))))))))))))) hm (by ac_rfl)
  replace hm := Owned.intro (n := 32) (mem_perm (Q := Eq ((hmac_sha256 (ascii "AWS4" ++ i.secretKey) (i.dateStamp)).At (S + 0xb0#64)) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Request q f ⋆ (Owned 256 (S + 0xd0#64) ⋆ (Owned 65 (S + 0x20#64) ⋆ (Owned 32 (S + 0x70#64) ⋆ (Eq ((stringToSign i ++ 0 :: pad3).At (S + 0x1d0#64)) ⋆ (K ⋆ (Eq ((hmac_sha256 (hmac_sha256 (ascii "AWS4" ++ i.secretKey) (i.dateStamp)) (i.region)).At (S + 0x90#64)) ⋆ (M)))))))))))) hm (by ac_rfl)) (hmac_length _ _)
  refine sg_465 ext t8 S q (S + 0xb0#64) m out (S + 0x90#64) (f 6) f (Owned 32 (S + 0xb0#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Owned 256 (S + 0xd0#64) ⋆ (Owned 65 (S + 0x20#64) ⋆ (Owned 32 (S + 0x70#64) ⋆ (Eq ((stringToSign i ++ 0 :: pad3).At (S + 0x1d0#64)) ⋆ (K ⋆ (Eq ((hmac_sha256 (hmac_sha256 (ascii "AWS4" ++ i.secretKey) (i.dateStamp)) (i.region)).At (S + 0x90#64)) ⋆ (M)))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t9 hcs hdu hs a9rax a9rdi a9rsi a9rdx a9rcx a9r8 a9r9 hm
  replace hdf := hdu.trans hdf
  replace hm := mem_perm (Q := Word ((pcAt (Signer ext) 468).toBitVec) (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ ((M) ⋆ (w.lib ⋆ (Request q f ⋆ (Owned 32 (S + 0xb0#64) ⋆ (Owned 256 (S + 0xd0#64) ⋆ (Owned 65 (S + 0x20#64) ⋆ (Owned 32 (S + 0x70#64) ⋆ (Eq ((stringToSign i ++ 0 :: pad3).At (S + 0x1d0#64)) ⋆ (K ⋆ (Eq ((hmac_sha256 (hmac_sha256 (ascii "AWS4" ++ i.secretKey) (i.dateStamp)) (i.region)).At (S + 0x90#64)))))))))))))) hm (by ac_rfl)
  refine call_at (P := M) (R := Request q f ⋆ (Owned 32 (S + 0xb0#64) ⋆ (Owned 256 (S + 0xd0#64) ⋆ (Owned 65 (S + 0x20#64) ⋆ (Owned 32 (S + 0x70#64) ⋆ (Eq ((stringToSign i ++ 0 :: pad3).At (S + 0x1d0#64)) ⋆ (K ⋆ (Eq ((hmac_sha256 (hmac_sha256 (ascii "AWS4" ++ i.secretKey) (i.dateStamp)) (i.region)).At (S + 0x90#64)))))))))) (FnAt.more_stack (o.strlen M i.service) 32 (by omega)) S (S - 8#64) rfl hal hs hdf (⟨by rw [a9rdi]; exact fld.service, rfl⟩) hm ?_
  intro t10 Q hQ hsv hdf hs hm
  replace hcs := hcs.saved hsv
  clear hsv
  obtain ⟨h3, hQ⟩ := hQ
  rw [hQ] at hm
  replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Request q f ⋆ (Owned 32 (S + 0xb0#64) ⋆ (Owned 256 (S + 0xd0#64) ⋆ (Owned 65 (S + 0x20#64) ⋆ (Owned 32 (S + 0x70#64) ⋆ (Eq ((stringToSign i ++ 0 :: pad3).At (S + 0x1d0#64)) ⋆ (K ⋆ (Eq ((hmac_sha256 (hmac_sha256 (ascii "AWS4" ++ i.secretKey) (i.dateStamp)) (i.region)).At (S + 0x90#64)) ⋆ (M)))))))))))) hm (by ac_rfl)
  refine sg_468 ext t10 S q (S + 0xb0#64) m out (S + 0x90#64) (f 7) (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Request q f ⋆ (Owned 32 (S + 0xb0#64) ⋆ (Owned 256 (S + 0xd0#64) ⋆ (Owned 65 (S + 0x20#64) ⋆ (Owned 32 (S + 0x70#64) ⋆ (Eq ((stringToSign i ++ 0 :: pad3).At (S + 0x1d0#64)) ⋆ (K ⋆ (Eq ((hmac_sha256 (hmac_sha256 (ascii "AWS4" ++ i.secretKey) (i.dateStamp)) (i.region)).At (S + 0x90#64)) ⋆ (M))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t11 hcs hdu hs a11rax a11rdi a11rsi a11rdx a11rcx a11r8 a11r9 hm
  replace hdf := hdu.trans hdf
  replace hm := mem_perm (Q := Word ((pcAt (Signer ext) 474).toBitVec) (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ ((Owned 32 (S + 0xb0#64) ⋆ (M ⋆ (Eq ((hmac_sha256 (hmac_sha256 (ascii "AWS4" ++ i.secretKey) (i.dateStamp)) (i.region)).At (S + 0x90#64))))) ⋆ (w.lib ⋆ (Request q f ⋆ (Owned 256 (S + 0xd0#64) ⋆ (Owned 65 (S + 0x20#64) ⋆ (Owned 32 (S + 0x70#64) ⋆ (Eq ((stringToSign i ++ 0 :: pad3).At (S + 0x1d0#64)) ⋆ (K)))))))))) hm (by ac_rfl)
  refine call_at (P := Owned 32 (S + 0xb0#64) ⋆ (M ⋆ (Eq ((hmac_sha256 (hmac_sha256 (ascii "AWS4" ++ i.secretKey) (i.dateStamp)) (i.region)).At (S + 0x90#64))))) (R := Request q f ⋆ (Owned 256 (S + 0xd0#64) ⋆ (Owned 65 (S + 0x20#64) ⋆ (Owned 32 (S + 0x70#64) ⋆ (Eq ((stringToSign i ++ 0 :: pad3).At (S + 0x1d0#64)) ⋆ (K)))))) (FnAt.more_stack (o.hmac ((M ⋆ Eq ((hmac_sha256 (hmac_sha256 (ascii "AWS4" ++ i.secretKey) (i.dateStamp)) (i.region)).At (S + 0x90#64)))) (hmac_sha256 (hmac_sha256 (ascii "AWS4" ++ i.secretKey) (i.dateStamp)) (i.region)) (i.service) (by rw [hmac_length]; decide) (by omega)) 32 (by omega)) S (S - 8#64) rfl hal hs hdf (⟨by rw [a11rsi]; exact (holds_self _ _ _ (by rw [hmac_length]; decide)), by rw [a11rdx]; exact by rw [hmac_length]; rfl, by rw [a11rcx]; exact fld.service.frame _, by rw [a11r8]; exact len32 h3, by rw [a11rdi]⟩) hm ?_
  intro t12 Q hQ hsv hdf hs hm
  replace hcs := hcs.saved hsv
  clear hsv
  rw [a11rdi] at hQ
  rw [hQ] at hm
  replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Request q f ⋆ (Owned 256 (S + 0xd0#64) ⋆ (Owned 65 (S + 0x20#64) ⋆ (Owned 32 (S + 0x70#64) ⋆ (Eq ((stringToSign i ++ 0 :: pad3).At (S + 0x1d0#64)) ⋆ (K ⋆ (Eq ((hmac_sha256 (hmac_sha256 (hmac_sha256 (ascii "AWS4" ++ i.secretKey) (i.dateStamp)) (i.region)) (i.service)).At (S + 0xb0#64)) ⋆ (M ⋆ (Eq ((hmac_sha256 (hmac_sha256 (ascii "AWS4" ++ i.secretKey) (i.dateStamp)) (i.region)).At (S + 0x90#64)))))))))))))) hm (by ac_rfl)
  replace hm := Owned.intro (n := 32) (mem_perm (Q := Eq ((hmac_sha256 (hmac_sha256 (ascii "AWS4" ++ i.secretKey) (i.dateStamp)) (i.region)).At (S + 0x90#64)) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Request q f ⋆ (Owned 256 (S + 0xd0#64) ⋆ (Owned 65 (S + 0x20#64) ⋆ (Owned 32 (S + 0x70#64) ⋆ (Eq ((stringToSign i ++ 0 :: pad3).At (S + 0x1d0#64)) ⋆ (K ⋆ (Eq ((hmac_sha256 (hmac_sha256 (hmac_sha256 (ascii "AWS4" ++ i.secretKey) (i.dateStamp)) (i.region)) (i.service)).At (S + 0xb0#64)) ⋆ (M)))))))))))) hm (by ac_rfl)) (hmac_length _ _)
  refine sg_474 ext t12 S q (S + 0xb0#64) m out (S + 0x90#64) (f 7) (Owned 32 (S + 0x90#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Request q f ⋆ (Owned 256 (S + 0xd0#64) ⋆ (Owned 65 (S + 0x20#64) ⋆ (Owned 32 (S + 0x70#64) ⋆ (Eq ((stringToSign i ++ 0 :: pad3).At (S + 0x1d0#64)) ⋆ (K ⋆ (Eq ((hmac_sha256 (hmac_sha256 (hmac_sha256 (ascii "AWS4" ++ i.secretKey) (i.dateStamp)) (i.region)) (i.service)).At (S + 0xb0#64)) ⋆ (M)))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t13 hcs hdu hs a13rax a13rdi a13rsi a13rdx a13rcx a13r8 a13r9 hm
  replace hdf := hdu.trans hdf
  refine sg_475 ext t13 _ ?_
  intro t14 hcg hdu hs2 a14rax a14rdi a14rsi a14rdx a14r8 a14r9 a14rcx hmu
  replace hdf := hdu.trans hdf
  replace hcs := hcg _ _ _ _ _ _ hcs
  rw [← hmu] at hm
  replace a14r8 := (congrArg UInt64.toBitVec a14r8).trans a13r8
  replace hs := (congrArg UInt64.toBitVec hs2).trans hs
  refine sg_476 ext t14 S q (S + 0xb0#64) m out (S + 0x90#64) (f 7) (Owned 32 (S + 0x90#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Request q f ⋆ (Owned 256 (S + 0xd0#64) ⋆ (Owned 65 (S + 0x20#64) ⋆ (Owned 32 (S + 0x70#64) ⋆ (Eq ((stringToSign i ++ 0 :: pad3).At (S + 0x1d0#64)) ⋆ (K ⋆ (Eq ((hmac_sha256 (hmac_sha256 (hmac_sha256 (ascii "AWS4" ++ i.secretKey) (i.dateStamp)) (i.region)) (i.service)).At (S + 0xb0#64)) ⋆ (M))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t15 hcs hdu hs a15rax a15rdi a15rsi a15rdx a15rcx a15r8 a15r9 hm
  replace hdf := hdu.trans hdf
  rw [a14rcx] at a15rcx
  rw [a14r8] at a15r8
  have hterm : (ascii "aws4_request").length = 12 := by decide
  replace hm := mem_perm (Q := Word ((pcAt (Signer ext) 480).toBitVec) (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ ((Owned 32 (S + 0x90#64) ⋆ (M ⋆ (Eq ((hmac_sha256 (hmac_sha256 (hmac_sha256 (ascii "AWS4" ++ i.secretKey) (i.dateStamp)) (i.region)) (i.service)).At (S + 0xb0#64))))) ⋆ (w.lib ⋆ (Request q f ⋆ (Owned 256 (S + 0xd0#64) ⋆ (Owned 65 (S + 0x20#64) ⋆ (Owned 32 (S + 0x70#64) ⋆ (Eq ((stringToSign i ++ 0 :: pad3).At (S + 0x1d0#64)) ⋆ (K)))))))))) hm (by ac_rfl)
  refine call_at (P := Owned 32 (S + 0x90#64) ⋆ (M ⋆ (Eq ((hmac_sha256 (hmac_sha256 (hmac_sha256 (ascii "AWS4" ++ i.secretKey) (i.dateStamp)) (i.region)) (i.service)).At (S + 0xb0#64))))) (R := Request q f ⋆ (Owned 256 (S + 0xd0#64) ⋆ (Owned 65 (S + 0x20#64) ⋆ (Owned 32 (S + 0x70#64) ⋆ (Eq ((stringToSign i ++ 0 :: pad3).At (S + 0x1d0#64)) ⋆ (K)))))) (FnAt.more_stack (o.hmac ((M ⋆ Eq ((hmac_sha256 (hmac_sha256 (hmac_sha256 (ascii "AWS4" ++ i.secretKey) (i.dateStamp)) (i.region)) (i.service)).At (S + 0xb0#64)))) (hmac_sha256 (hmac_sha256 (hmac_sha256 (ascii "AWS4" ++ i.secretKey) (i.dateStamp)) (i.region)) (i.service)) (ascii "aws4_request") (by rw [hmac_length]; decide) (by omega)) 32 (by omega)) S (S - 8#64) rfl hal hs hdf (⟨by rw [a15rsi]; exact (holds_self _ _ _ (by rw [hmac_length]; decide)), by rw [a15rdx]; exact by rw [hmac_length]; rfl, by rw [a15rcx]; exact ⟨by decide, .inl lit.terminator⟩, by rw [a15r8]; exact by rw [hterm]; rfl, by rw [a15rdi]⟩) hm ?_
  intro t16 Q hQ hsv hdf hs hm
  replace hcs := hcs.saved hsv
  clear hsv
  rw [a15rdi] at hQ
  rw [hQ] at hm
  replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Request q f ⋆ (Owned 256 (S + 0xd0#64) ⋆ (Owned 65 (S + 0x20#64) ⋆ (Owned 32 (S + 0x70#64) ⋆ (Eq ((stringToSign i ++ 0 :: pad3).At (S + 0x1d0#64)) ⋆ (K ⋆ (Eq ((hmac_sha256 (hmac_sha256 (hmac_sha256 (hmac_sha256 (ascii "AWS4" ++ i.secretKey) (i.dateStamp)) (i.region)) (i.service)) (ascii "aws4_request")).At (S + 0x90#64)) ⋆ (M ⋆ (Eq ((hmac_sha256 (hmac_sha256 (hmac_sha256 (ascii "AWS4" ++ i.secretKey) (i.dateStamp)) (i.region)) (i.service)).At (S + 0xb0#64)))))))))))))) hm (by ac_rfl)
  replace hm := Owned.intro (n := 32) (mem_perm (Q := Eq ((hmac_sha256 (hmac_sha256 (hmac_sha256 (ascii "AWS4" ++ i.secretKey) (i.dateStamp)) (i.region)) (i.service)).At (S + 0xb0#64)) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Request q f ⋆ (Owned 256 (S + 0xd0#64) ⋆ (Owned 65 (S + 0x20#64) ⋆ (Owned 32 (S + 0x70#64) ⋆ (Eq ((stringToSign i ++ 0 :: pad3).At (S + 0x1d0#64)) ⋆ (K ⋆ (Eq ((hmac_sha256 (hmac_sha256 (hmac_sha256 (hmac_sha256 (ascii "AWS4" ++ i.secretKey) (i.dateStamp)) (i.region)) (i.service)) (ascii "aws4_request")).At (S + 0x90#64)) ⋆ (M)))))))))))) hm (by ac_rfl)) (hmac_length _ _)
  replace hm : _ =⋆ Owned 32 (S + 0xb0#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Request q f ⋆ (Owned 256 (S + 0xd0#64) ⋆ (Owned 65 (S + 0x20#64) ⋆ (Owned 32 (S + 0x70#64) ⋆ (Eq ((stringToSign i ++ 0 :: pad3).At (S + 0x1d0#64)) ⋆ (K ⋆ (Eq ((signingKey i).At (S + 0x90#64)) ⋆ (M))))))))))) := hm
  refine sg_480 ext t16 S q (S + 0xb0#64) m out (S + 0x90#64) (f 7) (Owned 32 (S + 0xb0#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Request q f ⋆ (Owned 256 (S + 0xd0#64) ⋆ (Owned 65 (S + 0x20#64) ⋆ (Owned 32 (S + 0x70#64) ⋆ (Eq ((stringToSign i ++ 0 :: pad3).At (S + 0x1d0#64)) ⋆ (K ⋆ (Eq ((signingKey i).At (S + 0x90#64)) ⋆ (M))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t17 hcs hdu hs a17rax a17rdi a17rsi a17rdx a17rcx a17r8 a17r9 hm
  replace hdf := hdu.trans hdf
  have hskl : (signingKey i).length = 32 := hmac_length _ _
  replace hm := mem_perm (Q := Word ((pcAt (Signer ext) 487).toBitVec) (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ ((Owned 32 (S + 0x70#64) ⋆ (M ⋆ (Eq ((signingKey i).At (S + 0x90#64)) ⋆ (Eq ((stringToSign i ++ 0 :: pad3).At (S + 0x1d0#64)))))) ⋆ (w.lib ⋆ (Owned 32 (S + 0xb0#64) ⋆ (Request q f ⋆ (Owned 256 (S + 0xd0#64) ⋆ (Owned 65 (S + 0x20#64) ⋆ (K))))))))) hm (by ac_rfl)
  refine call_at (P := Owned 32 (S + 0x70#64) ⋆ (M ⋆ (Eq ((signingKey i).At (S + 0x90#64)) ⋆ (Eq ((stringToSign i ++ 0 :: pad3).At (S + 0x1d0#64)))))) (R := Owned 32 (S + 0xb0#64) ⋆ (Request q f ⋆ (Owned 256 (S + 0xd0#64) ⋆ (Owned 65 (S + 0x20#64) ⋆ (K))))) (FnAt.more_stack (o.hmac ((M ⋆ Eq ((signingKey i).At (S + 0x90#64))) ⋆ Eq ((stringToSign i ++ 0 :: pad3).At (S + 0x1d0#64))) (signingKey i) (stringToSign i) (by rw [hskl]; decide) (by omega)) 32 (by omega)) S (S - 8#64) rfl hal hs hdf (⟨by rw [a17rsi]; exact (holds_self _ _ _ (by rw [hskl]; decide)).frame _, by rw [a17rdx]; exact by rw [hskl]; rfl, by rw [a17rcx]; exact str_buf w _ _ _ _ (sts_nonzero fld) (by rw [hst]; decide), by rw [a17r8]; exact trunc32 _ _ hm3, by rw [a17rdi]; simp only [sep_assoc]⟩) hm ?_
  intro t18 Q hQ hsv hdf hs hm
  replace hcs := hcs.saved hsv
  clear hsv
  rw [a17rdi] at hQ
  simp only [sep_assoc] at hQ
  rw [hQ] at hm
  replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Owned 32 (S + 0xb0#64) ⋆ (Request q f ⋆ (Owned 256 (S + 0xd0#64) ⋆ (Owned 65 (S + 0x20#64) ⋆ (K ⋆ (Eq ((hmac_sha256 (signingKey i) (stringToSign i)).At (S + 0x70#64)) ⋆ (M ⋆ (Eq ((signingKey i).At (S + 0x90#64)) ⋆ (Eq ((stringToSign i ++ 0 :: pad3).At (S + 0x1d0#64)))))))))))))) hm (by ac_rfl)
  replace hm := Owned.intro (n := 32) (mem_perm (Q := Eq ((signingKey i).At (S + 0x90#64)) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Owned 32 (S + 0xb0#64) ⋆ (Request q f ⋆ (Owned 256 (S + 0xd0#64) ⋆ (Owned 65 (S + 0x20#64) ⋆ (K ⋆ (Eq ((hmac_sha256 (signingKey i) (stringToSign i)).At (S + 0x70#64)) ⋆ (M ⋆ (Eq ((stringToSign i ++ 0 :: pad3).At (S + 0x1d0#64)))))))))))))) hm (by ac_rfl)) (hskl)
  replace hm := Owned.intro (n := 512) (mem_perm (Q := Eq ((stringToSign i ++ 0 :: pad3).At (S + 0x1d0#64)) ⋆ (Owned 32 (S + 0x90#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Owned 32 (S + 0xb0#64) ⋆ (Request q f ⋆ (Owned 256 (S + 0xd0#64) ⋆ (Owned 65 (S + 0x20#64) ⋆ (K ⋆ (Eq ((hmac_sha256 (signingKey i) (stringToSign i)).At (S + 0x70#64)) ⋆ (M)))))))))))) hm (by ac_rfl)) (hst)
  refine sg_487 ext t18 S q (S + 0x70#64) m out (S + 0x90#64) (f 7) (Owned 512 (S + 0x1d0#64) ⋆ (Owned 32 (S + 0x90#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Owned 32 (S + 0xb0#64) ⋆ (Request q f ⋆ (Owned 256 (S + 0xd0#64) ⋆ (Owned 65 (S + 0x20#64) ⋆ (K ⋆ (Eq ((hmac_sha256 (signingKey i) (stringToSign i)).At (S + 0x70#64)) ⋆ (M))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t19 hcs hdu hs a19rax a19rdi a19rsi a19rdx a19rcx a19r8 a19r9 hm
  replace hdf := hdu.trans hdf
  have hx := hex_encode_correct (pureSignRequestAsm ++ ext) w (e + 32) lit.digits (hmac_sha256 (signingKey i) (stringToSign i)) (by rw [hmac_length]; decide) (by rw [hmac_length]; decide)
  rw [hex_entry] at hx
  replace hm := mem_perm (Q := Word ((pcAt (Signer ext) 491).toBitVec) (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ ((Eq ((hmac_sha256 (signingKey i) (stringToSign i)).At (S + 0x70#64)) ⋆ (Owned 65 (S + 0x20#64))) ⋆ (w.lib ⋆ (Owned 512 (S + 0x1d0#64) ⋆ (Owned 32 (S + 0x90#64) ⋆ (Owned 32 (S + 0xb0#64) ⋆ (Request q f ⋆ (Owned 256 (S + 0xd0#64) ⋆ (K ⋆ (M))))))))))) hm (by ac_rfl)
  refine call_at (P := Eq ((hmac_sha256 (signingKey i) (stringToSign i)).At (S + 0x70#64)) ⋆ (Owned 65 (S + 0x20#64))) (R := Owned 512 (S + 0x1d0#64) ⋆ (Owned 32 (S + 0x90#64) ⋆ (Owned 32 (S + 0xb0#64) ⋆ (Request q f ⋆ (Owned 256 (S + 0xd0#64) ⋆ (K ⋆ (M))))))) (hx) S (S - 8#64) rfl hal hs hdf (⟨by rw [a19rsi, hmac_length], by rw [a19rdi, a19rdx, hmac_length]⟩) hm ?_
  intro t20 Q hQ hsv hdf hs hm
  replace hcs := hcs.saved hsv
  clear hsv
  rw [a19rdi, a19rdx] at hQ
  rw [hQ] at hm
  replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Owned 512 (S + 0x1d0#64) ⋆ (Owned 32 (S + 0x90#64) ⋆ (Owned 32 (S + 0xb0#64) ⋆ (Request q f ⋆ (Owned 256 (S + 0xd0#64) ⋆ (K ⋆ (M ⋆ (Eq ((hmac_sha256 (signingKey i) (stringToSign i)).At (S + 0x70#64)) ⋆ (Eq ((signature i ++ [0]).At (S + 0x20#64)))))))))))))) hm (by ac_rfl)
  replace hm := Owned.intro (n := 32) (mem_perm (Q := Eq ((hmac_sha256 (signingKey i) (stringToSign i)).At (S + 0x70#64)) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Owned 512 (S + 0x1d0#64) ⋆ (Owned 32 (S + 0x90#64) ⋆ (Owned 32 (S + 0xb0#64) ⋆ (Request q f ⋆ (Owned 256 (S + 0xd0#64) ⋆ (K ⋆ (M ⋆ (Eq ((signature i ++ [0]).At (S + 0x20#64)))))))))))))) hm (by ac_rfl)) (hmac_length _ _)
  exact hk t20 _ _ _ _ hcs hdf hs (mem_perm hm (by ac_rfl))

/-- The header, in a new block. -/
theorem authorization (ext : Program) [WellFormedLayout (readRangeAsm ++ Signer ext)] {w : World} {e : Nat} (he : e ≤ 2 ^ 32)
    (o : OutsideSign w (Signer ext) e) (lit : SignLiterals w ext) (t : MachineData) (S q bp x12 out x14 x15 : BitVec 64)
    (f : Nat → BitVec 64) (i : SignInput) (M : Mem 64 → Prop) (fld : Fields w M f i) (K : Mem 64 → Prop) (post : MachineState → Prop)
    (hal : S.toNat % 16 = 0) (hdf : t.df = false) (hs : t.regs.rsp.toBitVec = S) (old y1 y2 y3 y4 : BitVec 64) (pad : List UInt8)
    (hcs : CS t q y1 y2 out y3 y4) (hsl : (signedHeaders i ++ 0 :: pad).length = 256)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Eq ((signature i ++ [0]).At (S + 0x20#64)) ⋆ (Eq ((signedHeaders i ++ 0 :: pad).At (S + 0x8420#64)) ⋆ (Word old out ⋆ (Request q f ⋆ (M ⋆ (w.lib ⋆ (K)))))))))
    (hf : ∀ u : MachineData, u.df = false → u.regs.rsp.toBitVec = S → u.regs.rax.toBitVec = 0xffffffff#64 → w.Fails ∨ ¬ Fits i →
      (u.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Owned 65 (S + 0x20#64) ⋆ (Owned 256 (S + 0x8420#64) ⋆ (Word old out ⋆ (Request q f ⋆ (M ⋆ (w.lib ⋆ (K))))))))) → Runs (Signer ext) u (pcAt (Signer ext) 515) post)
    (hk : ∀ (u : MachineData) (p : BitVec 64) (pad3 : List UInt8), u.df = false → u.regs.rsp.toBitVec = S → u.regs.rax.toBitVec = 0#64 → p ≠ 0#64 →
      ((pureSignRequest i).authorization ++ 0 :: pad3).length = 1024 →
      (u.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Owned 65 (S + 0x20#64) ⋆ (Owned 256 (S + 0x8420#64) ⋆ (Word p out ⋆ (Eq (((pureSignRequest i).authorization ++ 0 :: pad3).At p) ⋆ (w.Alloc p 1024 ⋆ (Request q f ⋆ (M ⋆ (w.lib ⋆ (K))))))))))) → Runs (Signer ext) u (pcAt (Signer ext) 515) post) :
    Runs (Signer ext) t (pcAt (Signer ext) 491) post := by
  have n0 : S - 8#64 - 8#64 = S - 16#64 := sub_sub' _ _ _ _ rfl
  have n1 : S - 8#64 + 0x28#64 = S + 0x20#64 := sub_add _ _ _ _ rfl
  have n2 : S - 16#64 + 0x8430#64 = S + 0x8420#64 := sub_add _ _ _ _ rfl
  have n3 : S - 16#64 - 8#64 = S - 24#64 := sub_sub' _ _ _ _ rfl
  have n4 : S - 16#64 - 16#64 = S - 32#64 := sub_sub' _ _ _ _ rfl
  have n5 : S - 32#64 - 8#64 = S - 40#64 := sub_sub' _ _ _ _ rfl
  refine sg_491 ext t S q y1 y2 out y3 y4 (Reserve (e + 32) (S - 8#64) ⋆ (Eq ((signature i ++ [0]).At (S + 0x20#64)) ⋆ (Eq ((signedHeaders i ++ 0 :: pad).At (S + 0x8420#64)) ⋆ (Word old out ⋆ (Request q f ⋆ (M ⋆ (w.lib ⋆ (K)))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t1 hcs hdu hs a1rax a1rdi a1rsi a1rdx a1rcx a1r8 a1r9 hm
  replace hdf := hdu.trans hdf
  replace hm := mem_perm (Q := Word ((pcAt (Signer ext) 493).toBitVec) (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ ((emp) ⋆ (w.lib ⋆ (Eq ((signature i ++ [0]).At (S + 0x20#64)) ⋆ (Eq ((signedHeaders i ++ 0 :: pad).At (S + 0x8420#64)) ⋆ (Word old out ⋆ (Request q f ⋆ (M ⋆ (K)))))))))) hm (by rw [emp_sep]; ac_rfl)
  refine call_at (P := emp) (R := Eq ((signature i ++ [0]).At (S + 0x20#64)) ⋆ (Eq ((signedHeaders i ++ 0 :: pad).At (S + 0x8420#64)) ⋆ (Word old out ⋆ (Request q f ⋆ (M ⋆ (K)))))) (FnAt.more_stack (o.malloc 1024 (by decide)) 32 (by omega)) S (S - 8#64) rfl hal hs hdf (⟨a1rdi, rfl⟩) hm ?_
  intro t2 Q hQ hsv hdf hs hm
  replace hcs := hcs.saved hsv
  clear hsv
  rcases hQ with ⟨hp, hfails, hQ⟩ | ⟨hp, hQ⟩
  · skip
    rw [hQ] at hm
    rw [emp_sep] at hm
    replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Eq ((signature i ++ [0]).At (S + 0x20#64)) ⋆ (Eq ((signedHeaders i ++ 0 :: pad).At (S + 0x8420#64)) ⋆ (Word old out ⋆ (Request q f ⋆ (M ⋆ (K))))))))) hm (by ac_rfl)
    refine sg_493 ext t2 S q y1 y2 out y3 y4 (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Eq ((signature i ++ [0]).At (S + 0x20#64)) ⋆ (Eq ((signedHeaders i ++ 0 :: pad).At (S + 0x8420#64)) ⋆ (Word old out ⋆ (Request q f ⋆ (M ⋆ (K))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
    intro t3 hcs hdu hs a3rax a3rdi a3rsi a3rdx a3rcx a3r8 a3r9 hm
    replace hdf := hdu.trans hdf
    split
    all_goals rename_i hc
    rotate_left
    · exact absurd hp hc
    refine sg_569 ext t3 S q t2.regs.rax.toBitVec y2 out y3 y4 (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Eq ((signature i ++ [0]).At (S + 0x20#64)) ⋆ (Eq ((signedHeaders i ++ 0 :: pad).At (S + 0x8420#64)) ⋆ (Word old out ⋆ (Request q f ⋆ (M ⋆ (K))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
    intro t4 hcs hdu hs a4rax a4rdi a4rsi a4rdx a4rcx a4r8 a4r9 hm
    replace hdf := hdu.trans hdf
    replace hm := Owned.intro (n := 256) (mem_perm (Q := Eq ((signedHeaders i ++ 0 :: pad).At (S + 0x8420#64)) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Eq ((signature i ++ [0]).At (S + 0x20#64)) ⋆ (Word old out ⋆ (Request q f ⋆ (M ⋆ (K))))))))) hm (by ac_rfl)) (hsl)
    replace hm := Owned.intro (n := 65) (mem_perm (Q := Eq ((signature i ++ [0]).At (S + 0x20#64)) ⋆ (Owned 256 (S + 0x8420#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Word old out ⋆ (Request q f ⋆ (M ⋆ (K))))))))) hm (by ac_rfl)) (by simp [signature, hex_length, hmac_length])
    exact hf t4 hdf hs a4rax (.inl hfails) (mem_perm hm (by ac_rfl))
  rw [hQ] at hm
  replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Eq ((signature i ++ [0]).At (S + 0x20#64)) ⋆ (Eq ((signedHeaders i ++ 0 :: pad).At (S + 0x8420#64)) ⋆ (Word old out ⋆ (Request q f ⋆ (M ⋆ (K ⋆ (Owned 1024 t2.regs.rax.toBitVec ⋆ (w.Alloc t2.regs.rax.toBitVec 1024))))))))))) hm (by ac_rfl)
  refine sg_493 ext t2 S q y1 y2 out y3 y4 (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Eq ((signature i ++ [0]).At (S + 0x20#64)) ⋆ (Eq ((signedHeaders i ++ 0 :: pad).At (S + 0x8420#64)) ⋆ (Word old out ⋆ (Request q f ⋆ (M ⋆ (K ⋆ (Owned 1024 t2.regs.rax.toBitVec ⋆ (w.Alloc t2.regs.rax.toBitVec 1024))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t5 hcs hdu hs a5rax a5rdi a5rsi a5rdx a5rcx a5r8 a5r9 hm
  replace hdf := hdu.trans hdf
  split
  all_goals rename_i hc
  · exact absurd hc hp
  obtain ⟨p, hpe⟩ : ∃ p, p = t2.regs.rax.toBitVec := ⟨_, rfl⟩
  rw [← hpe] at hm hp hcs
  replace hm := mem_perm (Q := Owned 8 (S - 16#64) ⋆ (Owned 8 (S - 24#64) ⋆ (Owned 8 (S - 32#64) ⋆ (Owned 8 (S - 40#64) ⋆ (Reserve e (S - 40#64) ⋆ (Owned 8 (S - 8#64) ⋆ (w.lib ⋆ (Eq ((signature i ++ [0]).At (S + 0x20#64)) ⋆ (Eq ((signedHeaders i ++ 0 :: pad).At (S + 0x8420#64)) ⋆ (Word old out ⋆ (Request q f ⋆ (M ⋆ (K ⋆ (Owned 1024 p ⋆ (w.Alloc p 1024))))))))))))))) hm (by rw [reserve_split e S he]; ac_rfl)
  refine sg_496 ext t5 S q p y2 out y3 y4 f (Owned 8 (S - 16#64) ⋆ (Owned 8 (S - 24#64) ⋆ (Owned 8 (S - 32#64) ⋆ (Owned 8 (S - 40#64) ⋆ (Reserve e (S - 40#64) ⋆ (Owned 8 (S - 8#64) ⋆ (w.lib ⋆ (Eq ((signature i ++ [0]).At (S + 0x20#64)) ⋆ (Eq ((signedHeaders i ++ 0 :: pad).At (S + 0x8420#64)) ⋆ (Word old out ⋆ (M ⋆ (K ⋆ (Owned 1024 p ⋆ (w.Alloc p 1024)))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t6 hcs hdu hs a6rax a6rdi a6rsi a6rdx a6rcx a6r8 a6r9 hm
  replace hdf := hdu.trans hdf
  refine sg_498 ext t6 (S - 8#64) q p y2 out y3 y4 (Request q f ⋆ (Owned 8 (S - 24#64) ⋆ (Owned 8 (S - 32#64) ⋆ (Owned 8 (S - 40#64) ⋆ (Reserve e (S - 40#64) ⋆ (Owned 8 (S - 8#64) ⋆ (w.lib ⋆ (Eq ((signature i ++ [0]).At (S + 0x20#64)) ⋆ (Eq ((signedHeaders i ++ 0 :: pad).At (S + 0x8420#64)) ⋆ (Word old out ⋆ (M ⋆ (K ⋆ (Owned 1024 p ⋆ (w.Alloc p 1024)))))))))))))) _ hs hcs (mem_perm hm (by rw [n0]; ac_rfl)) ?_
  intro t7 hcs hdu hs a7rax a7rdi a7rsi a7rdx a7rcx a7r8 a7r9 hm
  replace hdf := hdu.trans hdf
  rw [n0] at hs
  rw [n1] at a7rax
  rw [a6rcx] at a7rcx
  rw [n0] at hm
  rw [n1] at hm
  refine sg_500 ext t7 _ ?_
  intro t8 hcg hdu hs2 a8rdi a8rsi a8rdx a8rcx a8r8 a8r9 a8rax hmu
  replace hdf := hdu.trans hdf
  replace hcs := hcg _ _ _ _ _ _ hcs
  rw [← hmu] at hm
  replace a8rcx := (congrArg UInt64.toBitVec a8rcx).trans a7rcx
  rw [hs] at a8rax
  rw [n2] at a8rax
  replace hs := (congrArg UInt64.toBitVec hs2).trans hs
  refine sg_501 ext t8 (S - 16#64) q p y2 out y3 y4 f (Word (S + 0x20#64) (S - 16#64) ⋆ (Owned 8 (S - 40#64) ⋆ (Reserve e (S - 40#64) ⋆ (Owned 8 (S - 8#64) ⋆ (w.lib ⋆ (Eq ((signature i ++ [0]).At (S + 0x20#64)) ⋆ (Eq ((signedHeaders i ++ 0 :: pad).At (S + 0x8420#64)) ⋆ (Word old out ⋆ (M ⋆ (K ⋆ (Owned 1024 p ⋆ (w.Alloc p 1024)))))))))))) _ hs hcs (mem_perm hm (by rw [n3, n4]; ac_rfl)) ?_
  intro t9 hcs hdu hs a9rax a9rdi a9rsi a9rdx a9rcx a9r8 a9r9 hm
  replace hdf := hdu.trans hdf
  rw [n4] at hs
  rw [a8rax] at a9rax
  rw [a8rcx] at a9rcx
  rw [a8rax] at hm
  rw [n3] at hm
  rw [n4] at hm
  refine sg_505 ext t9 _ ?_
  intro t10 hcg hdu hs2 a10rax a10rdi a10rsi a10rcx a10r8 a10r9 a10rdx hmu
  replace hdf := hdu.trans hdf
  replace hcs := hcg _ _ _ _ _ _ hcs
  rw [← hmu] at hm
  replace a10rax := (congrArg UInt64.toBitVec a10rax).trans a9rax
  replace a10rcx := (congrArg UInt64.toBitVec a10rcx).trans a9rcx
  replace a10r8 := (congrArg UInt64.toBitVec a10r8).trans a9r8
  replace a10r9 := (congrArg UInt64.toBitVec a10r9).trans a9r9
  replace hs := (congrArg UInt64.toBitVec hs2).trans hs
  refine sg_506 ext t10 S q p y2 out y3 y4 (Word (f 7) (S - 32#64) ⋆ (Word (S + 0x8420#64) (S - 24#64) ⋆ (Request q f ⋆ (Word (S + 0x20#64) (S - 16#64) ⋆ (Reserve e (S - 40#64) ⋆ (Owned 8 (S - 8#64) ⋆ (w.lib ⋆ (Eq ((signature i ++ [0]).At (S + 0x20#64)) ⋆ (Eq ((signedHeaders i ++ 0 :: pad).At (S + 0x8420#64)) ⋆ (Word old out ⋆ (M ⋆ (K ⋆ (Owned 1024 p ⋆ (w.Alloc p 1024)))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t11 hcs hdu hs a11rax a11rdi a11rsi a11rdx a11rcx a11r8 a11r9 hm
  replace hdf := hdu.trans hdf
  rw [a10rdx] at a11rdx
  rw [a10rcx] at a11rcx
  rw [a10r8] at a11r8
  rw [a10r9] at a11r9
  have hren : render (ascii "AWS4-HMAC-SHA256 Credential=%s/%s/%s/%s/aws4_request, SignedHeaders=%s, Signature=%s") ([(f 8, i.accessKey), (f 5, i.dateStamp), (f 6, i.region), (f 7, i.service), (S + 0x8420#64, signedHeaders i), (S + 0x20#64, signature i)].map (·.2)) = some (pureSignRequest i).authorization := ren_auth _ _ _ _ _ _
  have hstr : ∀ a ∈ [(f 8, i.accessKey), (f 5, i.dateStamp), (f 6, i.region), (f 7, i.service), (S + 0x8420#64, signedHeaders i), (S + 0x20#64, signature i)], Str w ((M ⋆ Eq ((signedHeaders i ++ 0 :: pad).At (S + 0x8420#64))) ⋆ Eq ((signature i ++ [0]).At (S + 0x20#64))) a.1 a.2 := by
    simp only [List.forall_mem_cons]
    exact ⟨(fld.accessKey.frame _).frame _, (fld.dateStamp.frame _).frame _, (fld.region.frame _).frame _, (fld.service.frame _).frame _, (str_buf w M _ _ _ (signed_nonzero i) (by rw [hsl]; decide)).frame _, str_buf w _ _ _ [] (hex_nonzero _) (by simp [signature, hex_length, hmac_length]), by simp⟩
  have np1 : S - 40#64 + 8#64 = S - 32#64 := sub_addl _ _ _ _ rfl
  have np2 : S - 32#64 + 8#64 = S - 24#64 := sub_addl _ _ _ _ rfl
  have np3 : S - 24#64 + 8#64 = S - 16#64 := sub_addl _ _ _ _ rfl
  have hrs := hs
  replace hm := mem_perm (Q := Word ((pcAt (Signer ext) 510).toBitVec) (S - 40#64) ⋆ (Reserve e (S - 40#64) ⋆ ((Owned 1024 p ⋆ (Word (f 7) (S - 32#64) ⋆ (Word (S + 0x8420#64) (S - 24#64) ⋆ (Word (S + 0x20#64) (S - 16#64) ⋆ (M ⋆ (Eq ((signedHeaders i ++ 0 :: pad).At (S + 0x8420#64)) ⋆ (Eq ((signature i ++ [0]).At (S + 0x20#64))))))))) ⋆ (w.lib ⋆ (Request q f ⋆ (Owned 8 (S - 8#64) ⋆ (Word old out ⋆ (K ⋆ (w.Alloc p 1024))))))))) hm (by ac_rfl)
  refine call_at (P := Owned 1024 p ⋆ (Word (f 7) (S - 32#64) ⋆ (Word (S + 0x8420#64) (S - 24#64) ⋆ (Word (S + 0x20#64) (S - 16#64) ⋆ (M ⋆ (Eq ((signedHeaders i ++ 0 :: pad).At (S + 0x8420#64)) ⋆ (Eq ((signature i ++ [0]).At (S + 0x20#64))))))))) (R := Request q f ⋆ (Owned 8 (S - 8#64) ⋆ (Word old out ⋆ (K ⋆ (w.Alloc p 1024))))) (o.snprintf ((M ⋆ Eq ((signedHeaders i ++ 0 :: pad).At (S + 0x8420#64))) ⋆ Eq ((signature i ++ [0]).At (S + 0x20#64))) 1024 _ _ [(f 8, i.accessKey), (f 5, i.dateStamp), (f 6, i.region), (f 7, i.service), (S + 0x8420#64, signedHeaders i), (S + 0x20#64, signature i)] [f 7, S + 0x8420#64, S + 0x20#64] (by decide) (by decide) hren hstr) (S - 32#64) (S - 40#64) n5 (align_sub S _ hal (by decide)) hs hdf (⟨a11rsi, by rw [a11rdx]; exact lit.authorization, a11rax, by rw [a11rcx, a11r8, a11r9]; rfl, by rw [a11rdi, hs, np1]; simp only [Pushed, sep_emp, np2, np3, sep_assoc]⟩) hm ?_
  intro t12 Q hQ hsv hdf hs hm
  replace hcs := hcs.saved hsv
  clear hsv
  obtain ⟨au, hau, hpr, hQ⟩ := hQ
  rw [a11rdi, hrs, np1] at hQ
  simp only [List.length_cons, List.length_nil, Popped, sep_emp, np2, np3, sep_assoc] at hQ
  rw [hQ] at hm
  replace hm := mem_perm (Q := Owned 8 (S - 40#64) ⋆ (Reserve e (S - 40#64) ⋆ (w.lib ⋆ (Request q f ⋆ (Owned 8 (S - 8#64) ⋆ (Word old out ⋆ (K ⋆ (w.Alloc p 1024 ⋆ (Eq (au.At p) ⋆ (Owned 8 (S - 32#64) ⋆ (Owned 8 (S - 24#64) ⋆ (Owned 8 (S - 16#64) ⋆ (M ⋆ (Eq ((signedHeaders i ++ 0 :: pad).At (S + 0x8420#64)) ⋆ (Eq ((signature i ++ [0]).At (S + 0x20#64))))))))))))))))) hm (by ac_rfl)
  replace hm := mem_perm (Q := Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Request q f ⋆ (Owned 8 (S - 8#64) ⋆ (Word old out ⋆ (K ⋆ (w.Alloc p 1024 ⋆ (Eq (au.At p) ⋆ (M ⋆ (Eq ((signedHeaders i ++ 0 :: pad).At (S + 0x8420#64)) ⋆ (Eq ((signature i ++ [0]).At (S + 0x20#64))))))))))))) hm (by rw [reserve_split e S he]; ac_rfl)
  replace hm := Owned.intro (n := 256) (mem_perm (Q := Eq ((signedHeaders i ++ 0 :: pad).At (S + 0x8420#64)) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Request q f ⋆ (Owned 8 (S - 8#64) ⋆ (Word old out ⋆ (K ⋆ (w.Alloc p 1024 ⋆ (Eq (au.At p) ⋆ (M ⋆ (Eq ((signature i ++ [0]).At (S + 0x20#64))))))))))))) hm (by ac_rfl)) (hsl)
  replace hm := Owned.intro (n := 65) (mem_perm (Q := Eq ((signature i ++ [0]).At (S + 0x20#64)) ⋆ (Owned 256 (S + 0x8420#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Request q f ⋆ (Owned 8 (S - 8#64) ⋆ (Word old out ⋆ (K ⋆ (w.Alloc p 1024 ⋆ (Eq (au.At p) ⋆ (M))))))))))) hm (by ac_rfl)) (by simp [signature, hex_length, hmac_length])
  refine sg_510 ext t12 S q p y2 out y3 y4 (Owned 65 (S + 0x20#64) ⋆ (Owned 256 (S + 0x8420#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Request q f ⋆ (Owned 8 (S - 8#64) ⋆ (Word old out ⋆ (K ⋆ (w.Alloc p 1024 ⋆ (Eq (au.At p) ⋆ (M))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t13 hcs hdu hs a13rax a13rdi a13rsi a13rdx a13rcx a13r8 a13r9 hm
  replace hdf := hdu.trans hdf
  split
  all_goals rename_i hc
  · skip
    refine sg_552 ext t13 S q p y2 out y3 y4 (Owned 65 (S + 0x20#64) ⋆ (Owned 256 (S + 0x8420#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Request q f ⋆ (Word old out ⋆ (K ⋆ (w.Alloc p 1024 ⋆ (Eq (au.At p) ⋆ (M)))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
    intro t14 hcs hdu hs a14rax a14rdi a14rsi a14rdx a14rcx a14r8 a14r9 hm
    replace hdf := hdu.trans hdf
    rw [a13rax] at a14rax
    replace hm : _ =⋆ Block w p ⋆ (Word ((pcAt (Signer ext) 555).toBitVec) (S - 8#64) ⋆ (Owned 65 (S + 0x20#64) ⋆ (Owned 256 (S + 0x8420#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Request q f ⋆ (Word old out ⋆ (K ⋆ (M))))))))) := sep_mono (fun _ hx => .inr ⟨au, by rw [hau]; exact hx⟩) (fun _ h => h) (mem_perm (Q := (Eq (au.At p) ⋆ w.Alloc p 1024) ⋆ (Word ((pcAt (Signer ext) 555).toBitVec) (S - 8#64) ⋆ (Owned 65 (S + 0x20#64) ⋆ (Owned 256 (S + 0x8420#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Request q f ⋆ (Word old out ⋆ (K ⋆ (M)))))))))) hm (by ac_rfl))
    replace hm := mem_perm (Q := Word ((pcAt (Signer ext) 555).toBitVec) (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ ((Block w p) ⋆ (w.lib ⋆ (Owned 65 (S + 0x20#64) ⋆ (Owned 256 (S + 0x8420#64) ⋆ (Request q f ⋆ (Word old out ⋆ (K ⋆ (M)))))))))) hm (by ac_rfl)
    refine call_at (P := Block w p) (R := Owned 65 (S + 0x20#64) ⋆ (Owned 256 (S + 0x8420#64) ⋆ (Request q f ⋆ (Word old out ⋆ (K ⋆ (M)))))) (FnAt.more_stack o.free 32 (by omega)) S (S - 8#64) rfl hal hs hdf (by rw [a14rdi]) hm ?_
    intro t15 Q hQ hsv hdf hs hm
    replace hcs := hcs.saved hsv
    clear hsv
    rw [hQ] at hm
    rw [emp_sep] at hm
    replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Owned 65 (S + 0x20#64) ⋆ (Owned 256 (S + 0x8420#64) ⋆ (Request q f ⋆ (Word old out ⋆ (K ⋆ (M))))))))) hm (by ac_rfl)
    refine sg_555 ext t15 S q p y2 out y3 y4 (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Owned 65 (S + 0x20#64) ⋆ (Owned 256 (S + 0x8420#64) ⋆ (Request q f ⋆ (Word old out ⋆ (K ⋆ (M))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
    intro t16 hcs hdu hs a16rax a16rdi a16rsi a16rdx a16rcx a16r8 a16r9 hm
    replace hdf := hdu.trans hdf
    exact hf t16 hdf hs a16rax ((unfitted (n := 1024) (by decide) hc hpr).imp_right fun h g => absurd g.authorization (Nat.not_lt.mpr h)) (mem_perm hm (by ac_rfl))
  obtain ⟨hl2, hax, pad3, rfl⟩ := fitted (n := 1024) (by decide) (by decide) hc hpr
  refine sg_513 ext t13 S q p y2 out y3 y4 old (Owned 65 (S + 0x20#64) ⋆ (Owned 256 (S + 0x8420#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Request q f ⋆ (Owned 8 (S - 8#64) ⋆ (K ⋆ (w.Alloc p 1024 ⋆ (Eq (((pureSignRequest i).authorization ++ 0 :: pad3).At p) ⋆ (M)))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t17 hcs hdu hs a17rax a17rdi a17rsi a17rdx a17rcx a17r8 a17r9 hm
  replace hdf := hdu.trans hdf
  exact hk t17 p pad3 hdf hs a17rax hp hau (mem_perm hm (by ac_rfl))

end LeanS3Kraken.Refinement
