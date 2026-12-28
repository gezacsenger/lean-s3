module

/-
The compiled signer, `pure_sign_request` in `csrc/sign_pure.c`, from entry to return.

`pure_sign_request_correct`: if it returns 0, the string it returns is the `Authorization`
value of `Spec/SignRequest.lean`. The assumptions are hypotheses, stated in
`Sign/Contracts.lean`: what libc and HACL* do, and where the constant strings are.
-/
import Kraken.SeparationTactics
import Kraken.Tactics
import Kraken.X64.Parser
import Kraken.X64.Sep
import Std.Tactic.BVDecide
public import LeanS3Kraken.Refinement.Sign.Stages

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Parser Kraken.X64.Stack Kraken.X64.SysV Std.ExtHashMap

@[expose] public section

namespace LeanS3Kraken.Refinement

open LeanS3Kraken.Spec LeanS3Kraken.Implementation LeanS3Kraken.Assumptions

/-- The stack `pure_sign_request` uses: `S` is the stack pointer after its prologue. -/
theorem sign_frame (e : Nat) (S : BitVec 64) (he : e ≤ 2 ^ 32) : Reserve (e + 0xa580) (S + 0xa558#64) =
    Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Owned 0xa528 S ⋆ (Owned 8 (S + 0xa528#64) ⋆ (Owned 8 (S + 0xa530#64) ⋆ (Owned 8 (S + 0xa538#64) ⋆ (Owned 8 (S + 0xa540#64) ⋆ (Owned 8 (S + 0xa548#64) ⋆ (Owned 8 (S + 0xa550#64))))))))) := by
  have a0 : S + 0xa558#64 - BitVec.ofNat 64 (e + 0xa580) = S - 8#64 - BitVec.ofNat 64 (e + 32) := by
    rw [BitVec.ofNat_add, BitVec.ofNat_add]; bv_omega
  have a1 : S - 8#64 - BitVec.ofNat 64 (e + 32) + BitVec.ofNat 64 (e + 32) = S - 8#64 := BitVec.sub_add_cancel _ _
  have a2 : S - 8#64 + BitVec.ofNat 64 8 = S := BitVec.sub_add_cancel _ _
  have b (x y n : Nat) (h : x + n = y) : S + BitVec.ofNat 64 x + BitVec.ofNat 64 n = S + BitVec.ofNat 64 y := by
    subst h; rw [BitVec.add_assoc, BitVec.ofNat_add]
  show Owned (e + 0xa580) _ = _
  rw [a0, show e + 0xa580 = (e + 32) + 0xa560 from by omega, Owned.split (e + 32) 0xa560 _ (by omega), a1,
    show Owned 0xa560 (S - 8#64) = Owned (8 + (0xa528 + (8 + (8 + (8 + (8 + (8 + 8))))))) (S - 8#64) from rfl,
    Owned.split 8 _ _ (by omega), a2, Owned.split 0xa528 _ S (by omega),
    Owned.split 8 _ _ (by omega), b 0xa528 0xa530 8 rfl, Owned.split 8 _ _ (by omega), b 0xa530 0xa538 8 rfl, Owned.split 8 _ _ (by omega), b 0xa538 0xa540 8 rfl, Owned.split 8 _ _ (by omega), b 0xa540 0xa548 8 rfl, Owned.split 8 _ _ (by omega), b 0xa548 0xa550 8 rfl]
  simp only [Reserve]
  ac_rfl

set_option maxRecDepth 8000 in
theorem sign_entry (ext : Program) [WellFormedLayout (readRangeAsm ++ Signer ext)] :
    entry (Signer ext) "pure_sign_request" = pcAt (Signer ext) 355 :=
  Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf (by rfl))

theorem keep_cs {t u : MachineData} {b bp x12 x13 x14 x15 : BitVec 64} (k : Keep t u) (h : CS t b bp x12 x13 x14 x15) : CS u b bp x12 x13 x14 x15 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨by rw [k.rbx, h1], by rw [k.rbp, h2], by rw [k.r12, h3], by rw [k.r13, h4], by rw [k.r14, h5], by rw [k.r15, h6]⟩

/-- What `pure_sign_request` leaves. It returns 0 and stores a pointer to a new block that
    starts with the `Authorization` value of the specification, or it returns -1 and stores
    nothing: a call failed, or a text does not fit its buffer. The argument and the strings are as before either way. -/
def SignResult (w : World) (i : SignInput) (f : Nat → BitVec 64) (M : Mem 64 → Prop) (old : BitVec 64)
    (t s : MachineData) (Q : Mem 64 → Prop) : Prop :=
  (∃ (p : BitVec 64) (pad : List UInt8), s.regs.rax.toBitVec.setWidth 32 = 0#32 ∧ p ≠ 0#64 ∧
    ((pureSignRequest i).authorization ++ 0 :: pad).length = 1024 ∧
    Q = Request t.regs.rdi.toBitVec f ⋆ (Word p t.regs.rsi.toBitVec ⋆
      ((Eq (((pureSignRequest i).authorization ++ 0 :: pad).At p) ⋆ w.Alloc p 1024) ⋆ M))) ∨
  (s.regs.rax.toBitVec.setWidth 32 = 0xffffffff#32 ∧ (w.Fails ∨ ¬ Fits i) ∧
    Q = Request t.regs.rdi.toBitVec f ⋆ (Word old t.regs.rsi.toBitVec ⋆ M))

/-- **The compiled `pure_sign_request` returns the AWS Signature Version 4 of its input**, or
    fails. The code is linked after `readRange`, `build_url`, the key encoder and `hex_encode`. -/
theorem pure_sign_request_correct (ext : Program) [WellFormedLayout (readRangeAsm ++ Signer ext)] (w : World) {e : Nat} (he : e ≤ 2 ^ 32)
    (o : OutsideSign w (Signer ext) e) (lit : SignLiterals w ext) :
    ∀ (i : SignInput) (f : Nat → BitVec 64) (M : Mem 64 → Prop) (old : BitVec 64), Fields w M f i →
      FnAt (Signer ext) w.lib (e + 0xa580) (entry (Signer ext) "pure_sign_request")
        (fun t P => P = Request t.regs.rdi.toBitVec f ⋆ (Word old t.regs.rsi.toBitVec ⋆ M))
        (SignResult w i f M old) := by
  intro i f M old fld t ra P R hP ⟨hal0, hdf, hm⟩
  subst hP
  rw [sign_entry]
  obtain ⟨S, hT⟩ : ∃ S, S = t.regs.rsp.toBitVec - 0xa558#64 := ⟨_, rfl⟩
  have hs : t.regs.rsp.toBitVec = S + 0xa558#64 := by rw [hT]; exact (BitVec.sub_add_cancel _ _).symm
  have hal : S.toNat % 16 = 0 := by
    replace hal0 : t.regs.rsp.toBitVec.toNat % 16 = 8 := hal0
    clear hm; bv_omega
  obtain ⟨q, hq⟩ : ∃ q, q = t.regs.rdi.toBitVec := ⟨_, rfl⟩
  obtain ⟨out, ho⟩ : ∃ out, out = t.regs.rsi.toBitVec := ⟨_, rfl⟩
  rw [hs, sign_frame e S he, locals S, ← hq, ← ho, show RetCell ra (S + 0xa558#64) = Word ra.toBitVec (S + 0xa558#64) from rfl] at hm
  clear hT
  -- the way out
  have leave : ∀ (u : MachineData) (Q : Mem 64 → Prop), u.df = false → u.regs.rsp.toBitVec = S →
      (∀ s : MachineData, s.regs.rax = u.regs.rax → SignResult w i f M old t s Q) → (u.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Owned 32 S ⋆ (Owned 65 (S + 0x20#64) ⋆ (Owned 32 (S + 0x70#64) ⋆ (Owned 32 (S + 0x90#64) ⋆ (Owned 32 (S + 0xb0#64) ⋆ (Owned 256 (S + 0xd0#64) ⋆ (Owned 512 (S + 0x1d0#64) ⋆ (Owned 65 (S + 0x3d0#64) ⋆ (Owned 32768 (S + 0x420#64) ⋆ (Owned 256 (S + 0x8420#64) ⋆ (Owned 8192 (S + 0x8520#64) ⋆ (Gaps S ⋆ (Q ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0xa528#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0xa530#64) ⋆ (Word t.regs.r12.toBitVec (S + 0xa538#64) ⋆ (Word t.regs.r13.toBitVec (S + 0xa540#64) ⋆ (Word t.regs.r14.toBitVec (S + 0xa548#64) ⋆ (Word t.regs.r15.toBitVec (S + 0xa550#64) ⋆ (Word ra.toBitVec (S + 0xa558#64) ⋆ (R)))))))))))))))))))))))) →
      Runs (Signer ext) u (pcAt (Signer ext) 515) fun st => st.pc = ra ∧ ∃ Q, SignResult w i f M old t st.data Q ∧
        SysV.Ret (e + 0xa580) (Q ⋆ (w.lib ⋆ R)) ra t st.data := by
    intro u Q hud hus hQ hum
    refine sg_515 ext u S t.regs.rbx.toBitVec t.regs.rbp.toBitVec t.regs.r12.toBitVec t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec ra
      (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Owned 32 S ⋆ (Owned 65 (S + 0x20#64) ⋆ (Owned 32 (S + 0x70#64) ⋆ (Owned 32 (S + 0x90#64) ⋆ (Owned 32 (S + 0xb0#64) ⋆ (Owned 256 (S + 0xd0#64) ⋆ (Owned 512 (S + 0x1d0#64) ⋆ (Owned 65 (S + 0x3d0#64) ⋆ (Owned 32768 (S + 0x420#64) ⋆ (Owned 256 (S + 0x8420#64) ⋆ (Owned 8192 (S + 0x8520#64) ⋆ (Gaps S ⋆ (Q ⋆ (w.lib ⋆ (R))))))))))))))))) _ hus (mem_perm hum (by ac_rfl)) ?_
    intro v hcv hdv hsv hax hmv
    refine ⟨rfl, Q, hQ v hax, ?_, hdv.trans hud, ?_, ?_⟩
    · show v.regs.rsp.toBitVec = _
      rw [hsv, hs]; exact (BitVec.add_assoc S 0xa558#64 8#64).symm
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hcv
      exact ⟨reg_ext h1, reg_ext h2, reg_ext h3, reg_ext h4, reg_ext h5, reg_ext h6⟩
    · rw [← hmv] at hum
      replace hum := word_owned (mem_perm (Q := Word t.regs.rbx.toBitVec (S + 0xa528#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Owned 32 S ⋆ (Owned 65 (S + 0x20#64) ⋆ (Owned 32 (S + 0x70#64) ⋆ (Owned 32 (S + 0x90#64) ⋆ (Owned 32 (S + 0xb0#64) ⋆ (Owned 256 (S + 0xd0#64) ⋆ (Owned 512 (S + 0x1d0#64) ⋆ (Owned 65 (S + 0x3d0#64) ⋆ (Owned 32768 (S + 0x420#64) ⋆ (Owned 256 (S + 0x8420#64) ⋆ (Owned 8192 (S + 0x8520#64) ⋆ (Gaps S ⋆ (Q ⋆ (w.lib ⋆ (Word t.regs.rbp.toBitVec (S + 0xa530#64) ⋆ (Word t.regs.r12.toBitVec (S + 0xa538#64) ⋆ (Word t.regs.r13.toBitVec (S + 0xa540#64) ⋆ (Word t.regs.r14.toBitVec (S + 0xa548#64) ⋆ (Word t.regs.r15.toBitVec (S + 0xa550#64) ⋆ (Word ra.toBitVec (S + 0xa558#64) ⋆ (R)))))))))))))))))))))))) hum (by ac_rfl))
      replace hum := word_owned (mem_perm (Q := Word t.regs.rbp.toBitVec (S + 0xa530#64) ⋆ (Owned 8 (S + 0xa528#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Owned 32 S ⋆ (Owned 65 (S + 0x20#64) ⋆ (Owned 32 (S + 0x70#64) ⋆ (Owned 32 (S + 0x90#64) ⋆ (Owned 32 (S + 0xb0#64) ⋆ (Owned 256 (S + 0xd0#64) ⋆ (Owned 512 (S + 0x1d0#64) ⋆ (Owned 65 (S + 0x3d0#64) ⋆ (Owned 32768 (S + 0x420#64) ⋆ (Owned 256 (S + 0x8420#64) ⋆ (Owned 8192 (S + 0x8520#64) ⋆ (Gaps S ⋆ (Q ⋆ (w.lib ⋆ (Word t.regs.r12.toBitVec (S + 0xa538#64) ⋆ (Word t.regs.r13.toBitVec (S + 0xa540#64) ⋆ (Word t.regs.r14.toBitVec (S + 0xa548#64) ⋆ (Word t.regs.r15.toBitVec (S + 0xa550#64) ⋆ (Word ra.toBitVec (S + 0xa558#64) ⋆ (R)))))))))))))))))))))))) hum (by ac_rfl))
      replace hum := word_owned (mem_perm (Q := Word t.regs.r12.toBitVec (S + 0xa538#64) ⋆ (Owned 8 (S + 0xa530#64) ⋆ (Owned 8 (S + 0xa528#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Owned 32 S ⋆ (Owned 65 (S + 0x20#64) ⋆ (Owned 32 (S + 0x70#64) ⋆ (Owned 32 (S + 0x90#64) ⋆ (Owned 32 (S + 0xb0#64) ⋆ (Owned 256 (S + 0xd0#64) ⋆ (Owned 512 (S + 0x1d0#64) ⋆ (Owned 65 (S + 0x3d0#64) ⋆ (Owned 32768 (S + 0x420#64) ⋆ (Owned 256 (S + 0x8420#64) ⋆ (Owned 8192 (S + 0x8520#64) ⋆ (Gaps S ⋆ (Q ⋆ (w.lib ⋆ (Word t.regs.r13.toBitVec (S + 0xa540#64) ⋆ (Word t.regs.r14.toBitVec (S + 0xa548#64) ⋆ (Word t.regs.r15.toBitVec (S + 0xa550#64) ⋆ (Word ra.toBitVec (S + 0xa558#64) ⋆ (R)))))))))))))))))))))))) hum (by ac_rfl))
      replace hum := word_owned (mem_perm (Q := Word t.regs.r13.toBitVec (S + 0xa540#64) ⋆ (Owned 8 (S + 0xa538#64) ⋆ (Owned 8 (S + 0xa530#64) ⋆ (Owned 8 (S + 0xa528#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Owned 32 S ⋆ (Owned 65 (S + 0x20#64) ⋆ (Owned 32 (S + 0x70#64) ⋆ (Owned 32 (S + 0x90#64) ⋆ (Owned 32 (S + 0xb0#64) ⋆ (Owned 256 (S + 0xd0#64) ⋆ (Owned 512 (S + 0x1d0#64) ⋆ (Owned 65 (S + 0x3d0#64) ⋆ (Owned 32768 (S + 0x420#64) ⋆ (Owned 256 (S + 0x8420#64) ⋆ (Owned 8192 (S + 0x8520#64) ⋆ (Gaps S ⋆ (Q ⋆ (w.lib ⋆ (Word t.regs.r14.toBitVec (S + 0xa548#64) ⋆ (Word t.regs.r15.toBitVec (S + 0xa550#64) ⋆ (Word ra.toBitVec (S + 0xa558#64) ⋆ (R)))))))))))))))))))))))) hum (by ac_rfl))
      replace hum := word_owned (mem_perm (Q := Word t.regs.r14.toBitVec (S + 0xa548#64) ⋆ (Owned 8 (S + 0xa540#64) ⋆ (Owned 8 (S + 0xa538#64) ⋆ (Owned 8 (S + 0xa530#64) ⋆ (Owned 8 (S + 0xa528#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Owned 32 S ⋆ (Owned 65 (S + 0x20#64) ⋆ (Owned 32 (S + 0x70#64) ⋆ (Owned 32 (S + 0x90#64) ⋆ (Owned 32 (S + 0xb0#64) ⋆ (Owned 256 (S + 0xd0#64) ⋆ (Owned 512 (S + 0x1d0#64) ⋆ (Owned 65 (S + 0x3d0#64) ⋆ (Owned 32768 (S + 0x420#64) ⋆ (Owned 256 (S + 0x8420#64) ⋆ (Owned 8192 (S + 0x8520#64) ⋆ (Gaps S ⋆ (Q ⋆ (w.lib ⋆ (Word t.regs.r15.toBitVec (S + 0xa550#64) ⋆ (Word ra.toBitVec (S + 0xa558#64) ⋆ (R)))))))))))))))))))))))) hum (by ac_rfl))
      replace hum := word_owned (mem_perm (Q := Word t.regs.r15.toBitVec (S + 0xa550#64) ⋆ (Owned 8 (S + 0xa548#64) ⋆ (Owned 8 (S + 0xa540#64) ⋆ (Owned 8 (S + 0xa538#64) ⋆ (Owned 8 (S + 0xa530#64) ⋆ (Owned 8 (S + 0xa528#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Owned 32 S ⋆ (Owned 65 (S + 0x20#64) ⋆ (Owned 32 (S + 0x70#64) ⋆ (Owned 32 (S + 0x90#64) ⋆ (Owned 32 (S + 0xb0#64) ⋆ (Owned 256 (S + 0xd0#64) ⋆ (Owned 512 (S + 0x1d0#64) ⋆ (Owned 65 (S + 0x3d0#64) ⋆ (Owned 32768 (S + 0x420#64) ⋆ (Owned 256 (S + 0x8420#64) ⋆ (Owned 8192 (S + 0x8520#64) ⋆ (Gaps S ⋆ (Q ⋆ (w.lib ⋆ (Word ra.toBitVec (S + 0xa558#64) ⋆ (R)))))))))))))))))))))))) hum (by ac_rfl))
      replace hum := word_owned (mem_perm (Q := Word ra.toBitVec (S + 0xa558#64) ⋆ (Owned 8 (S + 0xa550#64) ⋆ (Owned 8 (S + 0xa548#64) ⋆ (Owned 8 (S + 0xa540#64) ⋆ (Owned 8 (S + 0xa538#64) ⋆ (Owned 8 (S + 0xa530#64) ⋆ (Owned 8 (S + 0xa528#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Owned 32 S ⋆ (Owned 65 (S + 0x20#64) ⋆ (Owned 32 (S + 0x70#64) ⋆ (Owned 32 (S + 0x90#64) ⋆ (Owned 32 (S + 0xb0#64) ⋆ (Owned 256 (S + 0xd0#64) ⋆ (Owned 512 (S + 0x1d0#64) ⋆ (Owned 65 (S + 0x3d0#64) ⋆ (Owned 32768 (S + 0x420#64) ⋆ (Owned 256 (S + 0x8420#64) ⋆ (Owned 8192 (S + 0x8520#64) ⋆ (Gaps S ⋆ (Q ⋆ (w.lib ⋆ (R)))))))))))))))))))))))) hum (by ac_rfl))
      rw [hs, sign_frame e S he, locals S]
      exact mem_perm hum (by ac_rfl)
  have fail : ∀ u : MachineData, u.df = false → u.regs.rsp.toBitVec = S → u.regs.rax.toBitVec = 0xffffffff#64 → w.Fails ∨ ¬ Fits i →
      (u.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Owned 32 S ⋆ (Owned 65 (S + 0x20#64) ⋆ (Owned 32 (S + 0x70#64) ⋆ (Owned 32 (S + 0x90#64) ⋆ (Owned 32 (S + 0xb0#64) ⋆ (Owned 256 (S + 0xd0#64) ⋆ (Owned 512 (S + 0x1d0#64) ⋆ (Owned 65 (S + 0x3d0#64) ⋆ (Owned 32768 (S + 0x420#64) ⋆ (Owned 256 (S + 0x8420#64) ⋆ (Owned 8192 (S + 0x8520#64) ⋆ (Gaps S ⋆ (Request q f ⋆ (M ⋆ (Word old out ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0xa528#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0xa530#64) ⋆ (Word t.regs.r12.toBitVec (S + 0xa538#64) ⋆ (Word t.regs.r13.toBitVec (S + 0xa540#64) ⋆ (Word t.regs.r14.toBitVec (S + 0xa548#64) ⋆ (Word t.regs.r15.toBitVec (S + 0xa550#64) ⋆ (Word ra.toBitVec (S + 0xa558#64) ⋆ (R)))))))))))))))))))))))))) → Runs (Signer ext) u (pcAt (Signer ext) 515) fun st => st.pc = ra ∧ ∃ Q, SignResult w i f M old t st.data Q ∧
        SysV.Ret (e + 0xa580) (Q ⋆ (w.lib ⋆ R)) ra t st.data := by
    intro u hud hus hax hwhy hum
    refine leave u (Request q f ⋆ (Word old out ⋆ M)) hud hus (fun s hsr => .inr ⟨by rw [hsr, hax]; decide, hwhy, by rw [hq, ho]⟩) (mem_perm hum (by ac_rfl))
  have main : ∀ (u : MachineData) (bp x12 x14 x15 : BitVec 64) (ch pad : List UInt8), CS u q bp x12 out x14 x15 → u.df = false → u.regs.rsp.toBitVec = S →
      ch.length = 8192 → Printed w.Fails u.regs.rax.toBitVec (canonicalHeaders i) ch 8192 → (signedHeaders i ++ 0 :: pad).length = 256 →
      (u.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Owned 32 S ⋆ (Owned 65 (S + 0x20#64) ⋆ (Owned 32 (S + 0x70#64) ⋆ (Owned 32 (S + 0x90#64) ⋆ (Owned 32 (S + 0xb0#64) ⋆ (Owned 256 (S + 0xd0#64) ⋆ (Owned 512 (S + 0x1d0#64) ⋆ (Owned 65 (S + 0x3d0#64) ⋆ (Owned 32768 (S + 0x420#64) ⋆ (Eq ((signedHeaders i ++ 0 :: pad).At (S + 0x8420#64)) ⋆ (Eq (ch.At (S + 0x8520#64)) ⋆ (Gaps S ⋆ (Request q f ⋆ (M ⋆ (Word old out ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0xa528#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0xa530#64) ⋆ (Word t.regs.r12.toBitVec (S + 0xa538#64) ⋆ (Word t.regs.r13.toBitVec (S + 0xa540#64) ⋆ (Word t.regs.r14.toBitVec (S + 0xa548#64) ⋆ (Word t.regs.r15.toBitVec (S + 0xa550#64) ⋆ (Word ra.toBitVec (S + 0xa558#64) ⋆ (R)))))))))))))))))))))))))) → Runs (Signer ext) u (pcAt (Signer ext) 389) fun st => st.pc = ra ∧ ∃ Q, SignResult w i f M old t st.data Q ∧
        SysV.Ret (e + 0xa580) (Q ⋆ (w.lib ⋆ R)) ra t st.data := by
    intro u bp x12 x14 x15 ch pad hcs hdf hs hcl hpr hsl hm
    refine request_hash ext he o lit u S q bp x12 out x14 x15 f i M fld (Owned 65 (S + 0x20#64) ⋆ (Owned 32 (S + 0x70#64) ⋆ (Owned 32 (S + 0x90#64) ⋆ (Owned 32 (S + 0xb0#64) ⋆ (Owned 256 (S + 0xd0#64) ⋆ (Owned 512 (S + 0x1d0#64) ⋆ (Gaps S ⋆ (Word old out ⋆ (Word t.regs.rbx.toBitVec (S + 0xa528#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0xa530#64) ⋆ (Word t.regs.r12.toBitVec (S + 0xa538#64) ⋆ (Word t.regs.r13.toBitVec (S + 0xa540#64) ⋆ (Word t.regs.r14.toBitVec (S + 0xa548#64) ⋆ (Word t.regs.r15.toBitVec (S + 0xa550#64) ⋆ (Word ra.toBitVec (S + 0xa558#64) ⋆ (R)))))))))))))))) _ hal hdf hs hcs ch pad hcl hpr hsl (mem_perm hm (by ac_rfl))
      (fun u h1 h2 h3 hw hm => by
        exact fail u h1 h2 h3 hw (mem_perm hm (by ac_rfl))) ?_
    intro u hcs hdf hs hm
    refine string_to_sign ext he o lit u S q (S + 0x3d0#64) S out x14 x15 f i M fld (Owned 32 S ⋆ (Owned 65 (S + 0x20#64) ⋆ (Owned 32 (S + 0x70#64) ⋆ (Owned 32 (S + 0x90#64) ⋆ (Owned 32 (S + 0xb0#64) ⋆ (Owned 256 (S + 0xd0#64) ⋆ (Owned 32768 (S + 0x420#64) ⋆ (Eq ((signedHeaders i ++ 0 :: pad).At (S + 0x8420#64)) ⋆ (Owned 8192 (S + 0x8520#64) ⋆ (Gaps S ⋆ (Word old out ⋆ (Word t.regs.rbx.toBitVec (S + 0xa528#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0xa530#64) ⋆ (Word t.regs.r12.toBitVec (S + 0xa538#64) ⋆ (Word t.regs.r13.toBitVec (S + 0xa540#64) ⋆ (Word t.regs.r14.toBitVec (S + 0xa548#64) ⋆ (Word t.regs.r15.toBitVec (S + 0xa550#64) ⋆ (Word ra.toBitVec (S + 0xa558#64) ⋆ (R))))))))))))))))))) _ hal hdf hs hcs (mem_perm hm (by ac_rfl))
      (fun u h1 h2 h3 hw hm => by
        replace hm := Owned.intro (n := 256) (mem_perm (Q := Eq ((signedHeaders i ++ 0 :: pad).At (S + 0x8420#64)) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Owned 32 S ⋆ (Owned 65 (S + 0x20#64) ⋆ (Owned 32 (S + 0x70#64) ⋆ (Owned 32 (S + 0x90#64) ⋆ (Owned 32 (S + 0xb0#64) ⋆ (Owned 256 (S + 0xd0#64) ⋆ (Owned 512 (S + 0x1d0#64) ⋆ (Owned 65 (S + 0x3d0#64) ⋆ (Owned 32768 (S + 0x420#64) ⋆ (Owned 8192 (S + 0x8520#64) ⋆ (Gaps S ⋆ (Request q f ⋆ (M ⋆ (Word old out ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0xa528#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0xa530#64) ⋆ (Word t.regs.r12.toBitVec (S + 0xa538#64) ⋆ (Word t.regs.r13.toBitVec (S + 0xa540#64) ⋆ (Word t.regs.r14.toBitVec (S + 0xa548#64) ⋆ (Word t.regs.r15.toBitVec (S + 0xa550#64) ⋆ (Word ra.toBitVec (S + 0xa558#64) ⋆ (R)))))))))))))))))))))))))) hm (by ac_rfl)) (hsl)
        exact fail u h1 h2 h3 hw (mem_perm hm (by ac_rfl))) ?_
    intro u n pad3 hcs hn hdf hs hl2 hst hm
    refine secret_key ext he o lit u S q (S + 0x3d0#64) n out x14 x15 f i M fld (Owned 32 S ⋆ (Owned 65 (S + 0x20#64) ⋆ (Owned 32 (S + 0x70#64) ⋆ (Owned 32 (S + 0x90#64) ⋆ (Owned 32 (S + 0xb0#64) ⋆ (Eq ((stringToSign i ++ 0 :: pad3).At (S + 0x1d0#64)) ⋆ (Owned 65 (S + 0x3d0#64) ⋆ (Owned 32768 (S + 0x420#64) ⋆ (Eq ((signedHeaders i ++ 0 :: pad).At (S + 0x8420#64)) ⋆ (Owned 8192 (S + 0x8520#64) ⋆ (Gaps S ⋆ (Word old out ⋆ (Word t.regs.rbx.toBitVec (S + 0xa528#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0xa530#64) ⋆ (Word t.regs.r12.toBitVec (S + 0xa538#64) ⋆ (Word t.regs.r13.toBitVec (S + 0xa540#64) ⋆ (Word t.regs.r14.toBitVec (S + 0xa548#64) ⋆ (Word t.regs.r15.toBitVec (S + 0xa550#64) ⋆ (Word ra.toBitVec (S + 0xa558#64) ⋆ (R)))))))))))))))))))) _ hal hdf hs hcs (mem_perm hm (by ac_rfl))
      (fun u h1 h2 h3 hw hm => by
        replace hm := Owned.intro (n := 256) (mem_perm (Q := Eq ((signedHeaders i ++ 0 :: pad).At (S + 0x8420#64)) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Owned 32 S ⋆ (Owned 65 (S + 0x20#64) ⋆ (Owned 32 (S + 0x70#64) ⋆ (Owned 32 (S + 0x90#64) ⋆ (Owned 32 (S + 0xb0#64) ⋆ (Owned 256 (S + 0xd0#64) ⋆ (Eq ((stringToSign i ++ 0 :: pad3).At (S + 0x1d0#64)) ⋆ (Owned 65 (S + 0x3d0#64) ⋆ (Owned 32768 (S + 0x420#64) ⋆ (Owned 8192 (S + 0x8520#64) ⋆ (Gaps S ⋆ (Request q f ⋆ (M ⋆ (Word old out ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0xa528#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0xa530#64) ⋆ (Word t.regs.r12.toBitVec (S + 0xa538#64) ⋆ (Word t.regs.r13.toBitVec (S + 0xa540#64) ⋆ (Word t.regs.r14.toBitVec (S + 0xa548#64) ⋆ (Word t.regs.r15.toBitVec (S + 0xa550#64) ⋆ (Word ra.toBitVec (S + 0xa558#64) ⋆ (R)))))))))))))))))))))))))) hm (by ac_rfl)) (hsl)
        replace hm := Owned.intro (n := 512) (mem_perm (Q := Eq ((stringToSign i ++ 0 :: pad3).At (S + 0x1d0#64)) ⋆ (Owned 256 (S + 0x8420#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Owned 32 S ⋆ (Owned 65 (S + 0x20#64) ⋆ (Owned 32 (S + 0x70#64) ⋆ (Owned 32 (S + 0x90#64) ⋆ (Owned 32 (S + 0xb0#64) ⋆ (Owned 256 (S + 0xd0#64) ⋆ (Owned 65 (S + 0x3d0#64) ⋆ (Owned 32768 (S + 0x420#64) ⋆ (Owned 8192 (S + 0x8520#64) ⋆ (Gaps S ⋆ (Request q f ⋆ (M ⋆ (Word old out ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0xa528#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0xa530#64) ⋆ (Word t.regs.r12.toBitVec (S + 0xa538#64) ⋆ (Word t.regs.r13.toBitVec (S + 0xa540#64) ⋆ (Word t.regs.r14.toBitVec (S + 0xa548#64) ⋆ (Word t.regs.r15.toBitVec (S + 0xa550#64) ⋆ (Word ra.toBitVec (S + 0xa558#64) ⋆ (R)))))))))))))))))))))))))) hm (by ac_rfl)) (hst)
        exact fail u h1 h2 h3 hw (mem_perm hm (by ac_rfl))) ?_
    intro u n2 y pk hcs hn2 hle hdf hs hkl hm
    refine signature_hex ext he o lit u S q n2 n out y (S + 0xd0#64) f i M fld (Owned 32 S ⋆ (Owned 65 (S + 0x3d0#64) ⋆ (Owned 32768 (S + 0x420#64) ⋆ (Eq ((signedHeaders i ++ 0 :: pad).At (S + 0x8420#64)) ⋆ (Owned 8192 (S + 0x8520#64) ⋆ (Gaps S ⋆ (Word old out ⋆ (Word t.regs.rbx.toBitVec (S + 0xa528#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0xa530#64) ⋆ (Word t.regs.r12.toBitVec (S + 0xa538#64) ⋆ (Word t.regs.r13.toBitVec (S + 0xa540#64) ⋆ (Word t.regs.r14.toBitVec (S + 0xa548#64) ⋆ (Word t.regs.r15.toBitVec (S + 0xa550#64) ⋆ (Word ra.toBitVec (S + 0xa558#64) ⋆ (R))))))))))))))) _ hal hdf hs n2 n y pk pad3 hcs hn2 hle hkl hn hl2 hst (mem_perm hm (by ac_rfl)) ?_
    intro u y1 y2 y3 y4 hcs hdf hs hm
    refine authorization ext he o lit u S q y1 y2 out y3 y4 f i M fld (Owned 32 S ⋆ (Owned 32 (S + 0x70#64) ⋆ (Owned 32 (S + 0x90#64) ⋆ (Owned 32 (S + 0xb0#64) ⋆ (Owned 256 (S + 0xd0#64) ⋆ (Owned 512 (S + 0x1d0#64) ⋆ (Owned 65 (S + 0x3d0#64) ⋆ (Owned 32768 (S + 0x420#64) ⋆ (Owned 8192 (S + 0x8520#64) ⋆ (Gaps S ⋆ (Word t.regs.rbx.toBitVec (S + 0xa528#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0xa530#64) ⋆ (Word t.regs.r12.toBitVec (S + 0xa538#64) ⋆ (Word t.regs.r13.toBitVec (S + 0xa540#64) ⋆ (Word t.regs.r14.toBitVec (S + 0xa548#64) ⋆ (Word t.regs.r15.toBitVec (S + 0xa550#64) ⋆ (Word ra.toBitVec (S + 0xa558#64) ⋆ (R)))))))))))))))))) _ hal hdf hs old y1 y2 y3 y4 pad hcs hsl (mem_perm hm (by ac_rfl))
      (fun u h1 h2 h3 hw hm => by
        exact fail u h1 h2 h3 hw (mem_perm hm (by ac_rfl))) ?_
    intro u p pad4 hdf hs hax hp hau hm
    refine leave u (Request q f ⋆ (Word p out ⋆ ((Eq (((pureSignRequest i).authorization ++ 0 :: pad4).At p) ⋆ w.Alloc p 1024) ⋆ M))) hdf hs (fun s hsr => .inl ⟨p, pad4, by rw [hsr, hax]; decide, hp, hau, by rw [hq, ho]⟩) (mem_perm hm (by ac_rfl))
  refine sg_355 ext t S t.regs.rbx.toBitVec t.regs.rbp.toBitVec t.regs.r12.toBitVec t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec f (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Owned 32 S ⋆ (Owned 65 (S + 0x20#64) ⋆ (Owned 32 (S + 0x70#64) ⋆ (Owned 32 (S + 0x90#64) ⋆ (Owned 32 (S + 0xb0#64) ⋆ (Owned 256 (S + 0xd0#64) ⋆ (Owned 512 (S + 0x1d0#64) ⋆ (Owned 65 (S + 0x3d0#64) ⋆ (Owned 32768 (S + 0x420#64) ⋆ (Owned 256 (S + 0x8420#64) ⋆ (Owned 8192 (S + 0x8520#64) ⋆ (Gaps S ⋆ (Word old out ⋆ (M ⋆ (w.lib ⋆ (Word ra.toBitVec (S + 0xa558#64) ⋆ (R))))))))))))))))))) _ hs ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    (by rw [← hq]; exact mem_perm hm (by ac_rfl)) ?_
  intro u hcs hdu hs1 hax hdi _ _ _ _ _ hm1
  replace hdu := hdu.trans hdf
  rw [← hq] at hm1 hcs hdi
  rw [← ho] at hcs
  split
  · rename_i hz
    have hnil : i.sessionToken = [] := by
      rcases fld.sessionToken with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact absurd hz h
    refine headers_plain ext he o lit u S q _ _ out _ _ f i M fld (Owned 32 S ⋆ (Owned 65 (S + 0x20#64) ⋆ (Owned 32 (S + 0x70#64) ⋆ (Owned 32 (S + 0x90#64) ⋆ (Owned 32 (S + 0xb0#64) ⋆ (Owned 256 (S + 0xd0#64) ⋆ (Owned 512 (S + 0x1d0#64) ⋆ (Owned 65 (S + 0x3d0#64) ⋆ (Owned 32768 (S + 0x420#64) ⋆ (Gaps S ⋆ (Word old out ⋆ (Word t.regs.rbx.toBitVec (S + 0xa528#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0xa530#64) ⋆ (Word t.regs.r12.toBitVec (S + 0xa538#64) ⋆ (Word t.regs.r13.toBitVec (S + 0xa540#64) ⋆ (Word t.regs.r14.toBitVec (S + 0xa548#64) ⋆ (Word t.regs.r15.toBitVec (S + 0xa550#64) ⋆ (Word ra.toBitVec (S + 0xa558#64) ⋆ (R))))))))))))))))))) _ hal hdu hs1 hcs hnil (mem_perm hm1 (by ac_rfl)) ?_
    intro u ch pad hcs hdf hs hcl hpr hsl hm
    exact main u _ _ _ _ ch pad hcs hdf hs hcl hpr hsl (mem_perm hm (by ac_rfl))
  · rename_i hz
    rcases fld.sessionToken with ⟨h, _⟩ | ⟨_, htok, hhold⟩
    · exact absurd h hz
    obtain ⟨c, tl, hct⟩ : ∃ c tl, i.sessionToken ++ [0] = c :: tl := by
      cases i.sessionToken with
      | nil => exact ⟨_, _, rfl⟩
      | cons c tl => exact ⟨_, _, rfl⟩
    have hfirst : c = 0 ↔ i.sessionToken = [] := by
      cases h : i.sessionToken with
      | nil => rw [h] at hct; simp at hct; simp [hct.1]
      | cons d tl' =>
        rw [h] at hct htok; simp at hct htok
        simp [← hct.1]; exact fun e => htok.1 e.symm
    have hhead : Holds M (f 10) [c] := by
      have h := hhold
      rw [hct, show c :: tl = [c] ++ tl from rfl] at h
      exact h.take
    refine sg_368 ext u _ c ((fun _ => True) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Owned 32 S ⋆ (Owned 65 (S + 0x20#64) ⋆ (Owned 32 (S + 0x70#64) ⋆ (Owned 32 (S + 0x90#64) ⋆ (Owned 32 (S + 0xb0#64) ⋆ (Owned 256 (S + 0xd0#64) ⋆ (Owned 512 (S + 0x1d0#64) ⋆ (Owned 65 (S + 0x3d0#64) ⋆ (Owned 32768 (S + 0x420#64) ⋆ (Owned 256 (S + 0x8420#64) ⋆ (Owned 8192 (S + 0x8520#64) ⋆ (Gaps S ⋆ (Request q f ⋆ (Word old out ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0xa528#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0xa530#64) ⋆ (Word t.regs.r12.toBitVec (S + 0xa538#64) ⋆ (Word t.regs.r13.toBitVec (S + 0xa540#64) ⋆ (Word t.regs.r14.toBitVec (S + 0xa548#64) ⋆ (Word t.regs.r15.toBitVec (S + 0xa550#64) ⋆ (Word ra.toBitVec (S + 0xa558#64) ⋆ (R)))))))))))))))))))))))))) (by rw [hax]; exact holds_read hhead (mem_perm hm1 (by ac_rfl))) (fun hc v kv hv => ?_) (fun hc v kv hv => ?_)
    · have hnil := hfirst.mp hc
      have hcv := keep_cs kv hcs
      refine headers_plain ext he o lit v S q _ _ out _ _ f i M fld (Owned 32 S ⋆ (Owned 65 (S + 0x20#64) ⋆ (Owned 32 (S + 0x70#64) ⋆ (Owned 32 (S + 0x90#64) ⋆ (Owned 32 (S + 0xb0#64) ⋆ (Owned 256 (S + 0xd0#64) ⋆ (Owned 512 (S + 0x1d0#64) ⋆ (Owned 65 (S + 0x3d0#64) ⋆ (Owned 32768 (S + 0x420#64) ⋆ (Gaps S ⋆ (Word old out ⋆ (Word t.regs.rbx.toBitVec (S + 0xa528#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0xa530#64) ⋆ (Word t.regs.r12.toBitVec (S + 0xa538#64) ⋆ (Word t.regs.r13.toBitVec (S + 0xa540#64) ⋆ (Word t.regs.r14.toBitVec (S + 0xa548#64) ⋆ (Word t.regs.r15.toBitVec (S + 0xa550#64) ⋆ (Word ra.toBitVec (S + 0xa558#64) ⋆ (R))))))))))))))))))) _ hal (kv.df.trans hdu) ((congrArg UInt64.toBitVec kv.rsp).trans hs1) hcv hnil (mem_perm (kv.dmem ▸ hm1) (by ac_rfl)) ?_
      intro u ch pad hcs hdf hs hcl hpr hsl hm
      exact main u _ _ _ _ ch pad hcs hdf hs hcl hpr hsl (mem_perm hm (by ac_rfl))
    · have hnil := mt hfirst.mpr hc
      have hcv := keep_cs kv hcs
      refine headers_token ext he o lit v S q _ _ out _ _ f i M fld (Owned 32 S ⋆ (Owned 65 (S + 0x20#64) ⋆ (Owned 32 (S + 0x70#64) ⋆ (Owned 32 (S + 0x90#64) ⋆ (Owned 32 (S + 0xb0#64) ⋆ (Owned 256 (S + 0xd0#64) ⋆ (Owned 512 (S + 0x1d0#64) ⋆ (Owned 65 (S + 0x3d0#64) ⋆ (Owned 32768 (S + 0x420#64) ⋆ (Gaps S ⋆ (Word old out ⋆ (Word t.regs.rbx.toBitVec (S + 0xa528#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0xa530#64) ⋆ (Word t.regs.r12.toBitVec (S + 0xa538#64) ⋆ (Word t.regs.r13.toBitVec (S + 0xa540#64) ⋆ (Word t.regs.r14.toBitVec (S + 0xa548#64) ⋆ (Word t.regs.r15.toBitVec (S + 0xa550#64) ⋆ (Word ra.toBitVec (S + 0xa558#64) ⋆ (R))))))))))))))))))) _ hal (kv.df.trans hdu) ((congrArg UInt64.toBitVec kv.rsp).trans hs1) hcv ((congrArg UInt64.toBitVec kv.rdi).trans hdi) (by rw [hv]; exact hax) hnil htok hhold (mem_perm (kv.dmem ▸ hm1) (by ac_rfl)) ?_
      intro u ch pad hcs hdf hs hcl hpr hsl hm
      exact main u _ _ _ _ ch pad hcs hdf hs hcl hpr hsl (mem_perm hm (by ac_rfl))

end LeanS3Kraken.Refinement
