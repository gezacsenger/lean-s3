module

/-
Straight stretches of `pure_sign_request`, from the signing key to the end, and the token variant of the headers. `sg_N` runs the code from the `N`th directive of
the linked program to the next call or branch.
-/
import Kraken.SeparationTactics
import Kraken.Tactics
import Kraken.X64.Parser
import Kraken.X64.Sep
import Std.Tactic.BVDecide
public import LeanS3Kraken.Refinement.Sign.Contracts

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Parser Kraken.X64.Stack Kraken.X64.SysV Std.ExtHashMap

@[expose] public section

namespace LeanS3Kraken.Refinement

open LeanS3Kraken.Spec LeanS3Kraken.Implementation LeanS3Kraken.Assumptions

theorem sg_433 (ext : Program) [WellFormedLayout (readRangeAsm ++ Signer ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (f : Nat → BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Request b f ⋆ (Owned 8 (S - 8#64) ⋆ (M)))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 (f 9) x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = f 9 →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Signer ext) 436).toBitVec) (S - 8#64) ⋆ (Request b f ⋆ (M))) →
      Runs (Signer ext) u (entry (Signer ext) "strlen") post) :
    Runs (Signer ext) t (pcAt (Signer ext) 433) post := by
  obtain ⟨X9, hX9⟩ := req_9 b f
  have h1 := mem_perm (Q := Word (f 9) (b + 0x48#64) ⋆ (X9 ⋆ (Owned 8 (S - 8#64) ⋆ (M)))) hm (by rw [hX9]; ac_rfl)
  obtain ⟨bs2, hb2, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Request b f ⋆ (M))) hm (by ac_rfl))
  have h2 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb2⟩ ((pcAt (Signer ext) 436).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Signer ext) 436).toBitVec) (S - 8#64) ⋆ (Request b f ⋆ (M)) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h1
  case h_len => exact Int.toBytes_length 8 _
  kstep 2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem sg_436 (ext : Program) [WellFormedLayout (readRangeAsm ++ Signer ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ M)
    (hk : ∀ u : MachineData, CS u b t.regs.rax.toBitVec x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = t.regs.rdi.toBitVec →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ M) →
      if 0xfc < t.regs.rax.toBitVec.toNat then Runs (Signer ext) u (pcAt (Signer ext) 566) post else Runs (Signer ext) u (pcAt (Signer ext) 439) post) :
    Runs (Signer ext) t (pcAt (Signer ext) 436) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 3
  tactic =>
  refine all_ite (fun hc => ?_) (fun hc => ?_)
  · simp (config := { zetaDelta := true }) [wrap] at hc
    refine (ite_eq_left ((above64' 0xfc#64 _).mp hc)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)
  · simp (config := { zetaDelta := true }) [wrap] at hc
    refine (ite_eq_right (Nat.not_lt.mpr ((above64 0xfc#64 _).mp (Decidable.not_or_of_imp hc)))).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem sg_439 (ext : Program) [WellFormedLayout (readRangeAsm ++ Signer ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 4 (S + 0xd0#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 (S + 0xd0#64) →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = S + 0xd4#64 →
      u.regs.rsi.toBitVec = x14 →
      u.regs.rdx.toBitVec = t.regs.rax.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Signer ext) 445).toBitVec) (S - 8#64) ⋆ (Eq ((Int.toBytes 4 (0x34535741#32).toInt).At (S + 0xd0#64)) ⋆ (M))) →
      Runs (Signer ext) u (entry (Signer ext) "memcpy") post) :
    Runs (Signer ext) t (pcAt (Signer ext) 439) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 4 (S + 0xd0#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 4 _ _ _ ⟨hm, hb1⟩ (0x34535741#32).toInt
  replace hm : _ =⋆ Eq ((Int.toBytes 4 (0x34535741#32).toInt).At (S + 0xd0#64)) ⋆ (Owned 8 (S - 8#64) ⋆ (M)) := hm
  obtain ⟨bs2, hb2, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Eq ((Int.toBytes 4 (0x34535741#32).toInt).At (S + 0xd0#64)) ⋆ (M))) hm (by ac_rfl))
  have h2 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb2⟩ ((pcAt (Signer ext) 445).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Signer ext) 445).toBitVec) (S - 8#64) ⋆ (Eq ((Int.toBytes 4 (0x34535741#32).toInt).At (S + 0xd0#64)) ⋆ (M)) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h1
  case h_len => exact hb1
  kstep 4
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h2
  case h_len => exact hb2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem sg_445 (ext : Program) [WellFormedLayout (readRangeAsm ++ Signer ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (f : Nat → BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Request b f ⋆ (Owned 8 (S - 8#64) ⋆ (M)))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 (f 5) x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = f 5 →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Signer ext) 448).toBitVec) (S - 8#64) ⋆ (Request b f ⋆ (M))) →
      Runs (Signer ext) u (entry (Signer ext) "strlen") post) :
    Runs (Signer ext) t (pcAt (Signer ext) 445) post := by
  obtain ⟨X5, hX5⟩ := req_5 b f
  have h1 := mem_perm (Q := Word (f 5) (b + 0x28#64) ⋆ (X5 ⋆ (Owned 8 (S - 8#64) ⋆ (M)))) hm (by rw [hX5]; ac_rfl)
  obtain ⟨bs2, hb2, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Request b f ⋆ (M))) hm (by ac_rfl))
  have h2 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb2⟩ ((pcAt (Signer ext) 448).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Signer ext) 448).toBitVec) (S - 8#64) ⋆ (Request b f ⋆ (M)) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h1
  case h_len => exact Int.toBytes_length 8 _
  kstep 2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem sg_448 (ext : Program) [WellFormedLayout (readRangeAsm ++ Signer ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b (S + 0xb0#64) x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = S + 0xb0#64 →
      u.regs.rsi.toBitVec = x15 →
      u.regs.rdx.toBitVec = ((bp + 0x4#64).setWidth 32).setWidth 64 →
      u.regs.rcx.toBitVec = x14 →
      u.regs.r8.toBitVec = (t.regs.rax.toBitVec.setWidth 32).setWidth 64 →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Signer ext) 455).toBitVec) (S - 8#64) ⋆ (M)) →
      Runs (Signer ext) u (entry (Signer ext) "Hacl_HMAC_compute_sha2_256") post) :
    Runs (Signer ext) t (pcAt (Signer ext) 448) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Signer ext) 455).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Signer ext) 455).toBitVec) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 7
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem sg_455 (ext : Program) [WellFormedLayout (readRangeAsm ++ Signer ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (f : Nat → BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Request b f ⋆ (Owned 8 (S - 8#64) ⋆ (M)))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 (f 6) →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = f 6 →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Signer ext) 458).toBitVec) (S - 8#64) ⋆ (Request b f ⋆ (M))) →
      Runs (Signer ext) u (entry (Signer ext) "strlen") post) :
    Runs (Signer ext) t (pcAt (Signer ext) 455) post := by
  obtain ⟨X6, hX6⟩ := req_6 b f
  have h1 := mem_perm (Q := Word (f 6) (b + 0x30#64) ⋆ (X6 ⋆ (Owned 8 (S - 8#64) ⋆ (M)))) hm (by rw [hX6]; ac_rfl)
  obtain ⟨bs2, hb2, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Request b f ⋆ (M))) hm (by ac_rfl))
  have h2 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb2⟩ ((pcAt (Signer ext) 458).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Signer ext) 458).toBitVec) (S - 8#64) ⋆ (Request b f ⋆ (M)) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h1
  case h_len => exact Int.toBytes_length 8 _
  kstep 2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem sg_458 (ext : Program) [WellFormedLayout (readRangeAsm ++ Signer ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 (S + 0x90#64) x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = S + 0x90#64 →
      u.regs.rsi.toBitVec = bp →
      u.regs.rdx.toBitVec = 0x20#64 →
      u.regs.rcx.toBitVec = x15 →
      u.regs.r8.toBitVec = (t.regs.rax.toBitVec.setWidth 32).setWidth 64 →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Signer ext) 465).toBitVec) (S - 8#64) ⋆ (M)) →
      Runs (Signer ext) u (entry (Signer ext) "Hacl_HMAC_compute_sha2_256") post) :
    Runs (Signer ext) t (pcAt (Signer ext) 458) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Signer ext) 465).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Signer ext) 465).toBitVec) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 7
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem sg_465 (ext : Program) [WellFormedLayout (readRangeAsm ++ Signer ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (f : Nat → BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Request b f ⋆ (Owned 8 (S - 8#64) ⋆ (M)))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 (f 7) →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = f 7 →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Signer ext) 468).toBitVec) (S - 8#64) ⋆ (Request b f ⋆ (M))) →
      Runs (Signer ext) u (entry (Signer ext) "strlen") post) :
    Runs (Signer ext) t (pcAt (Signer ext) 465) post := by
  obtain ⟨X7, hX7⟩ := req_7 b f
  have h1 := mem_perm (Q := Word (f 7) (b + 0x38#64) ⋆ (X7 ⋆ (Owned 8 (S - 8#64) ⋆ (M)))) hm (by rw [hX7]; ac_rfl)
  obtain ⟨bs2, hb2, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Request b f ⋆ (M))) hm (by ac_rfl))
  have h2 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb2⟩ ((pcAt (Signer ext) 468).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Signer ext) 468).toBitVec) (S - 8#64) ⋆ (Request b f ⋆ (M)) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h1
  case h_len => exact Int.toBytes_length 8 _
  kstep 2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem sg_468 (ext : Program) [WellFormedLayout (readRangeAsm ++ Signer ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = bp →
      u.regs.rsi.toBitVec = x14 →
      u.regs.rdx.toBitVec = 0x20#64 →
      u.regs.rcx.toBitVec = x15 →
      u.regs.r8.toBitVec = (t.regs.rax.toBitVec.setWidth 32).setWidth 64 →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Signer ext) 474).toBitVec) (S - 8#64) ⋆ (M)) →
      Runs (Signer ext) u (entry (Signer ext) "Hacl_HMAC_compute_sha2_256") post) :
    Runs (Signer ext) t (pcAt (Signer ext) 468) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Signer ext) 474).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Signer ext) 474).toBitVec) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 6
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem sg_474 (ext : Program) [WellFormedLayout (readRangeAsm ++ Signer ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ M)
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = t.regs.rdi.toBitVec →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = 0xc#64 →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ M) →
      Runs (Signer ext) u (pcAt (Signer ext) 475) post) :
    Runs (Signer ext) t (pcAt (Signer ext) 474) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem sg_475 (ext : Program) [WellFormedLayout (readRangeAsm ++ Signer ext)] (t : MachineData)
    (post : MachineState → Prop)
    (hk : ∀ u : MachineData, (∀ b bp x12 x13 x14 x15, CS t b bp x12 x13 x14 x15 → CS u b bp x12 x13 x14 x15) → u.df = t.df →
      u.regs.rsp = t.regs.rsp → u.regs.rax = t.regs.rax → u.regs.rdi = t.regs.rdi → u.regs.rsi = t.regs.rsi → u.regs.rdx = t.regs.rdx → u.regs.r8 = t.regs.r8 → u.regs.r9 = t.regs.r9 →
      u.regs.rcx.toBitVec = (pcAt (Signer ext) 476).toBitVec + 0x587c#64 → u.dmem = t.dmem → Runs (Signer ext) u (pcAt (Signer ext) 476) post) :
    Runs (Signer ext) t (pcAt (Signer ext) 475) post := by
  sym =>
  kstep 1
  tactic =>
  refine load_rcx (t := t) fun v g1 g2 g3 krax krdi krsi krdx kr8 kr9 g4 g5 => hk v g1 g2 g3 krax krdi krsi krdx kr8 kr9 ?_ g5
  rw [g4]
  simp; try bv_omega

theorem sg_476 (ext : Program) [WellFormedLayout (readRangeAsm ++ Signer ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = x14 →
      u.regs.rsi.toBitVec = bp →
      u.regs.rdx.toBitVec = 0x20#64 →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Signer ext) 480).toBitVec) (S - 8#64) ⋆ (M)) →
      Runs (Signer ext) u (entry (Signer ext) "Hacl_HMAC_compute_sha2_256") post) :
    Runs (Signer ext) t (pcAt (Signer ext) 476) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Signer ext) 480).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Signer ext) 480).toBitVec) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 4
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem sg_480 (ext : Program) [WellFormedLayout (readRangeAsm ++ Signer ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b (S + 0x70#64) x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = S + 0x70#64 →
      u.regs.rsi.toBitVec = x14 →
      u.regs.rdx.toBitVec = 0x20#64 →
      u.regs.rcx.toBitVec = S + 0x1d0#64 →
      u.regs.r8.toBitVec = (x12.setWidth 32).setWidth 64 →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Signer ext) 487).toBitVec) (S - 8#64) ⋆ (M)) →
      Runs (Signer ext) u (entry (Signer ext) "Hacl_HMAC_compute_sha2_256") post) :
    Runs (Signer ext) t (pcAt (Signer ext) 480) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Signer ext) 487).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Signer ext) 487).toBitVec) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 7
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

set_option maxRecDepth 8000 in
theorem sg_487 (ext : Program) [WellFormedLayout (readRangeAsm ++ Signer ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = bp →
      u.regs.rsi.toBitVec = 0x20#64 →
      u.regs.rdx.toBitVec = S + 0x20#64 →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Signer ext) 491).toBitVec) (S - 8#64) ⋆ (M)) →
      Runs (Signer ext) u (pcAt (Signer ext) 334) post) :
    Runs (Signer ext) t (pcAt (Signer ext) 487) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Signer ext) 491).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Signer ext) 491).toBitVec) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 4
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem sg_491 (ext : Program) [WellFormedLayout (readRangeAsm ++ Signer ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = 0x400#64 →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Signer ext) 493).toBitVec) (S - 8#64) ⋆ (M)) →
      Runs (Signer ext) u (entry (Signer ext) "malloc") post) :
    Runs (Signer ext) t (pcAt (Signer ext) 491) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Signer ext) 493).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Signer ext) 493).toBitVec) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem sg_493 (ext : Program) [WellFormedLayout (readRangeAsm ++ Signer ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ M)
    (hk : ∀ u : MachineData, CS u b t.regs.rax.toBitVec x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = t.regs.rdi.toBitVec →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ M) →
      if t.regs.rax.toBitVec = 0#64 then Runs (Signer ext) u (pcAt (Signer ext) 569) post else Runs (Signer ext) u (pcAt (Signer ext) 496) post) :
    Runs (Signer ext) t (pcAt (Signer ext) 493) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 3
  tactic =>
  refine all_ite (fun hc => ?_) (fun hc => ?_)
  · simp (config := { zetaDelta := true }) [wrap, rt] at hc
    refine (ite_eq_left (by simpa using hc)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)
  · simp (config := { zetaDelta := true }) [wrap, rt] at hc
    refine (ite_eq_right (by simpa using hc)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem sg_496 (ext : Program) [WellFormedLayout (readRangeAsm ++ Signer ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (f : Nat → BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Request b f ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = t.regs.rdi.toBitVec →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = f 8 →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Request b f ⋆ (M)) →
      Runs (Signer ext) u (pcAt (Signer ext) 498) post) :
    Runs (Signer ext) t (pcAt (Signer ext) 496) post := by
  obtain ⟨X8, hX8⟩ := req_8 b f
  have h1 := mem_perm (Q := Word (f 8) (b + 0x40#64) ⋆ (X8 ⋆ (M))) hm (by rw [hX8]; ac_rfl)
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h1
  case h_len => exact Int.toBytes_length 8 _
  kstep 1
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem sg_498 (ext : Program) [WellFormedLayout (readRangeAsm ++ Signer ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = S + 0x28#64 →
      u.regs.rdi.toBitVec = t.regs.rdi.toBitVec →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word (S + 0x28#64) (S - 8#64) ⋆ (M)) →
      Runs (Signer ext) u (pcAt (Signer ext) 500) post) :
    Runs (Signer ext) t (pcAt (Signer ext) 498) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ (S + 0x28#64).toInt
  replace hm : _ =⋆ Word (S + 0x28#64) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt, -BitVec.toInt_add, wrapu]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt, -BitVec.toInt_add, wrapu] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt, -BitVec.toInt_add, wrapu]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt, -BitVec.toInt_add, wrapu]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt, -BitVec.toInt_add, wrapu]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem sg_500 (ext : Program) [WellFormedLayout (readRangeAsm ++ Signer ext)] (t : MachineData)
    (post : MachineState → Prop)
    (hk : ∀ u : MachineData, (∀ b bp x12 x13 x14 x15, CS t b bp x12 x13 x14 x15 → CS u b bp x12 x13 x14 x15) → u.df = t.df →
      u.regs.rsp = t.regs.rsp → u.regs.rdi = t.regs.rdi → u.regs.rsi = t.regs.rsi → u.regs.rdx = t.regs.rdx → u.regs.rcx = t.regs.rcx → u.regs.r8 = t.regs.r8 → u.regs.r9 = t.regs.r9 →
      u.regs.rax.toBitVec = t.regs.rsp.toBitVec + 0x8430#64 → u.dmem = t.dmem → Runs (Signer ext) u (pcAt (Signer ext) 501) post) :
    Runs (Signer ext) t (pcAt (Signer ext) 500) post := by
  sym =>
  kstep 1
  tactic =>
  refine load_rax (t := t) fun v g1 g2 g3 krdi krsi krdx krcx kr8 kr9 g4 g5 => hk v g1 g2 g3 krdi krsi krdx krcx kr8 kr9 ?_ g5
  rw [g4]
  simp; try bv_omega

theorem sg_501 (ext : Program) [WellFormedLayout (readRangeAsm ++ Signer ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (f : Nat → BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Request b f ⋆ (Owned 8 (S - 16#64) ⋆ (M))))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 16#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = t.regs.rdi.toBitVec →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = f 5 →
      u.regs.r9.toBitVec = f 6 →
      (u.dmem =⋆ Word (f 7) (S - 16#64) ⋆ (Word t.regs.rax.toBitVec (S - 8#64) ⋆ (Request b f ⋆ (M)))) →
      Runs (Signer ext) u (pcAt (Signer ext) 505) post) :
    Runs (Signer ext) t (pcAt (Signer ext) 501) post := by
  obtain ⟨X5, hX5⟩ := req_5 b f
  obtain ⟨X6, hX6⟩ := req_6 b f
  obtain ⟨X7, hX7⟩ := req_7 b f
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Request b f ⋆ (Owned 8 (S - 16#64) ⋆ (M)))) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ (t.regs.rax.toBitVec).toInt
  replace hm : _ =⋆ Word t.regs.rax.toBitVec (S - 8#64) ⋆ (Request b f ⋆ (Owned 8 (S - 16#64) ⋆ (M))) := hm
  have h2 := mem_perm (Q := Word (f 7) (b + 0x38#64) ⋆ (X7 ⋆ (Word t.regs.rax.toBitVec (S - 8#64) ⋆ (Owned 8 (S - 16#64) ⋆ (M))))) hm (by rw [hX7]; ac_rfl)
  obtain ⟨bs3, hb3, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 16#64) ⋆ (Word t.regs.rax.toBitVec (S - 8#64) ⋆ (Request b f ⋆ (M)))) hm (by ac_rfl))
  have h3 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb3⟩ (f 7).toInt
  replace hm : _ =⋆ Word (f 7) (S - 16#64) ⋆ (Word t.regs.rax.toBitVec (S - 8#64) ⋆ (Request b f ⋆ (M))) := hm
  have h4 := mem_perm (Q := Word (f 6) (b + 0x30#64) ⋆ (X6 ⋆ (Word (f 7) (S - 16#64) ⋆ (Word t.regs.rax.toBitVec (S - 8#64) ⋆ (M))))) hm (by rw [hX6]; ac_rfl)
  have h5 := mem_perm (Q := Word (f 5) (b + 0x28#64) ⋆ (X5 ⋆ (Word (f 7) (S - 16#64) ⋆ (Word t.regs.rax.toBitVec (S - 8#64) ⋆ (M))))) hm (by rw [hX5]; ac_rfl)
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt, BitVec.sub_sub]; exact h2
  case h_len => exact Int.toBytes_length 8 _
  kstep 0
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt, BitVec.sub_sub]; exact h3
  case h_len => exact hb3
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt, BitVec.sub_sub]; exact h4
  case h_len => exact Int.toBytes_length 8 _
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt, BitVec.sub_sub]; exact h5
  case h_len => exact Int.toBytes_length 8 _
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt, BitVec.sub_sub]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt, BitVec.sub_sub] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt, BitVec.sub_sub]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt, BitVec.sub_sub]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt, BitVec.sub_sub]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem sg_505 (ext : Program) [WellFormedLayout (readRangeAsm ++ Signer ext)] (t : MachineData)
    (post : MachineState → Prop)
    (hk : ∀ u : MachineData, (∀ b bp x12 x13 x14 x15, CS t b bp x12 x13 x14 x15 → CS u b bp x12 x13 x14 x15) → u.df = t.df →
      u.regs.rsp = t.regs.rsp → u.regs.rax = t.regs.rax → u.regs.rdi = t.regs.rdi → u.regs.rsi = t.regs.rsi → u.regs.rcx = t.regs.rcx → u.regs.r8 = t.regs.r8 → u.regs.r9 = t.regs.r9 →
      u.regs.rdx.toBitVec = (pcAt (Signer ext) 506).toBitVec + 0x596a#64 → u.dmem = t.dmem → Runs (Signer ext) u (pcAt (Signer ext) 506) post) :
    Runs (Signer ext) t (pcAt (Signer ext) 505) post := by
  sym =>
  kstep 1
  tactic =>
  refine load_rdx (t := t) fun v g1 g2 g3 krax krdi krsi krcx kr8 kr9 g4 g5 => hk v g1 g2 g3 krax krdi krsi krcx kr8 kr9 ?_ g5
  rw [g4]
  simp; try bv_omega

theorem sg_506 (ext : Program) [WellFormedLayout (readRangeAsm ++ Signer ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S - 32#64) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 40#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 40#64 →
      u.regs.rax.toBitVec = 0x0#64 →
      u.regs.rdi.toBitVec = bp →
      u.regs.rsi.toBitVec = 0x400#64 →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Signer ext) 510).toBitVec) (S - 40#64) ⋆ (M)) →
      Runs (Signer ext) u (entry (Signer ext) "snprintf") post) :
    Runs (Signer ext) t (pcAt (Signer ext) 506) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 40#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Signer ext) 510).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Signer ext) 510).toBitVec) (S - 40#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  sym =>
  kstep 4
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hs, wrap, rt, BitVec.sub_sub]; exact h1
  case h_len => exact hb1
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [hs, wrap, rt, BitVec.sub_sub]; done) | (simpa (config := { zetaDelta := true }) [hs, wrap, rt, BitVec.sub_sub] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [hs, wrap, rt, BitVec.sub_sub]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [hs, wrap, rt, BitVec.sub_sub]; omega) | (simp (config := { zetaDelta := true }) [hs, wrap, rt, BitVec.sub_sub]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem sg_510 (ext : Program) [WellFormedLayout (readRangeAsm ++ Signer ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S - 32#64) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ M)
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = t.regs.rdi.toBitVec →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ M) →
      if 0x3ff < (t.regs.rax.toBitVec.setWidth 32).toNat then Runs (Signer ext) u (pcAt (Signer ext) 552) post else Runs (Signer ext) u (pcAt (Signer ext) 513) post) :
    Runs (Signer ext) t (pcAt (Signer ext) 510) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  sym =>
  kstep 3
  tactic =>
  have hr : BitVec.ofNat 32 t.regs.rax.toNat = t.regs.rax.toBitVec.setWidth 32 := by
    apply BitVec.eq_of_toNat_eq; simp
  refine all_ite (fun hc => ?_) (fun hc => ?_)
  · simp (config := { zetaDelta := true }) [hr] at hc
    refine (ite_eq_left ((above32' 0x3ff#32 _).mp hc)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [hs, wrap, rt, BitVec.sub_sub]; done) | (simpa (config := { zetaDelta := true }) [hs, wrap, rt, BitVec.sub_sub] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [hs, wrap, rt, BitVec.sub_sub]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [hs, wrap, rt, BitVec.sub_sub]; omega) | (simp (config := { zetaDelta := true }) [hs, wrap, rt, BitVec.sub_sub]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)
  · simp (config := { zetaDelta := true }) [hr] at hc
    refine (ite_eq_right (Nat.not_lt.mpr ((above32 0x3ff#32 _).mp (Decidable.not_or_of_imp hc)))).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [hs, wrap, rt, BitVec.sub_sub]; done) | (simpa (config := { zetaDelta := true }) [hs, wrap, rt, BitVec.sub_sub] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [hs, wrap, rt, BitVec.sub_sub]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [hs, wrap, rt, BitVec.sub_sub]; omega) | (simp (config := { zetaDelta := true }) [hs, wrap, rt, BitVec.sub_sub]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem sg_513 (ext : Program) [WellFormedLayout (readRangeAsm ++ Signer ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 old : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Word old x13 ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S →
      u.regs.rax.toBitVec = 0x0#64 →
      u.regs.rdi.toBitVec = t.regs.rdi.toBitVec →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word bp x13 ⋆ (M)) →
      Runs (Signer ext) u (pcAt (Signer ext) 515) post) :
    Runs (Signer ext) t (pcAt (Signer ext) 513) post := by
  replace hm := mem_perm (Q := Word old x13 ⋆ (M)) hm (by ac_rfl)
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, Int.toBytes_length 8 _⟩ (bp).toInt
  replace hm : _ =⋆ Word bp x13 ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h1
  case h_len => exact Int.toBytes_length 8 _
  kstep 1
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

/-- The way out: the saved registers come back and the function returns. -/
theorem sg_515 (ext : Program) [WellFormedLayout (readRangeAsm ++ Signer ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (ra : Int64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S)
    (hm : t.dmem =⋆ Word b (S + 0xa528#64) ⋆ (Word bp (S + 0xa530#64) ⋆ (Word x12 (S + 0xa538#64) ⋆ (Word x13 (S + 0xa540#64) ⋆ (Word x14 (S + 0xa548#64) ⋆ (Word x15 (S + 0xa550#64) ⋆ (Word ra.toBitVec (S + 0xa558#64) ⋆ (M))))))))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 → u.df = t.df → u.regs.rsp.toBitVec = S + 0xa560#64 →
      u.regs.rax = t.regs.rax → u.dmem = t.dmem → post ⟨u, ra⟩) :
    Runs (Signer ext) t (pcAt (Signer ext) 515) post := by
  have h1 := mem_perm (Q := Word b (S + 0xa528#64) ⋆ (Word bp (S + 0xa530#64) ⋆ (Word x12 (S + 0xa538#64) ⋆ (Word x13 (S + 0xa540#64) ⋆ (Word x14 (S + 0xa548#64) ⋆ (Word x15 (S + 0xa550#64) ⋆ (Word ra.toBitVec (S + 0xa558#64) ⋆ (M)))))))) hm (by ac_rfl)
  have h2 := mem_perm (Q := Word bp (S + 0xa530#64) ⋆ (Word b (S + 0xa528#64) ⋆ (Word x12 (S + 0xa538#64) ⋆ (Word x13 (S + 0xa540#64) ⋆ (Word x14 (S + 0xa548#64) ⋆ (Word x15 (S + 0xa550#64) ⋆ (Word ra.toBitVec (S + 0xa558#64) ⋆ (M)))))))) hm (by ac_rfl)
  have h3 := mem_perm (Q := Word x12 (S + 0xa538#64) ⋆ (Word b (S + 0xa528#64) ⋆ (Word bp (S + 0xa530#64) ⋆ (Word x13 (S + 0xa540#64) ⋆ (Word x14 (S + 0xa548#64) ⋆ (Word x15 (S + 0xa550#64) ⋆ (Word ra.toBitVec (S + 0xa558#64) ⋆ (M)))))))) hm (by ac_rfl)
  have h4 := mem_perm (Q := Word x13 (S + 0xa540#64) ⋆ (Word b (S + 0xa528#64) ⋆ (Word bp (S + 0xa530#64) ⋆ (Word x12 (S + 0xa538#64) ⋆ (Word x14 (S + 0xa548#64) ⋆ (Word x15 (S + 0xa550#64) ⋆ (Word ra.toBitVec (S + 0xa558#64) ⋆ (M)))))))) hm (by ac_rfl)
  have h5 := mem_perm (Q := Word x14 (S + 0xa548#64) ⋆ (Word b (S + 0xa528#64) ⋆ (Word bp (S + 0xa530#64) ⋆ (Word x12 (S + 0xa538#64) ⋆ (Word x13 (S + 0xa540#64) ⋆ (Word x15 (S + 0xa550#64) ⋆ (Word ra.toBitVec (S + 0xa558#64) ⋆ (M)))))))) hm (by ac_rfl)
  have h6 := mem_perm (Q := Word x15 (S + 0xa550#64) ⋆ (Word b (S + 0xa528#64) ⋆ (Word bp (S + 0xa530#64) ⋆ (Word x12 (S + 0xa538#64) ⋆ (Word x13 (S + 0xa540#64) ⋆ (Word x14 (S + 0xa548#64) ⋆ (Word ra.toBitVec (S + 0xa558#64) ⋆ (M)))))))) hm (by ac_rfl)
  have h7 := mem_perm (Q := Word ra.toBitVec (S + 0xa558#64) ⋆ (Word b (S + 0xa528#64) ⋆ (Word bp (S + 0xa530#64) ⋆ (Word x12 (S + 0xa538#64) ⋆ (Word x13 (S + 0xa540#64) ⋆ (Word x14 (S + 0xa548#64) ⋆ (Word x15 (S + 0xa550#64) ⋆ (M)))))))) hm (by ac_rfl)
  subst hs
  sym =>
  kstep 2
  case h_mem => tactic => simp (config := { zetaDelta := true }) [fsteps, wrap, rt]; exact h1
  case h_len => exact Int.toBytes_length 8 _
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [fsteps, wrap, rt]; exact h2
  case h_len => exact Int.toBytes_length 8 _
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [fsteps, wrap, rt]; exact h3
  case h_len => exact Int.toBytes_length 8 _
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [fsteps, wrap, rt]; exact h4
  case h_len => exact Int.toBytes_length 8 _
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [fsteps, wrap, rt]; exact h5
  case h_len => exact Int.toBytes_length 8 _
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [fsteps, wrap, rt]; exact h6
  case h_len => exact Int.toBytes_length 8 _
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [fsteps, wrap, rt]; exact h7
  case h_len => exact Int.toBytes_length 8 _
  kstep 0
  tactic =>
  rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl ra.toBitVec, Int64.ofBitVec_toBitVec]
  refine .done _ (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ rfl rfl)
  all_goals simp (config := { zetaDelta := true }) [fsteps, wrap, rt]

theorem sg_524 (ext : Program) [WellFormedLayout (readRangeAsm ++ Signer ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (f : Nat → BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15) (hdi : t.regs.rdi.toBitVec = b)
    (hm : t.dmem =⋆ Request b f ⋆ (Owned 8 (S - 16#64) ⋆ (M)))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 16#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = S + 0x8520#64 →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = f 1 →
      u.regs.r8.toBitVec = f 11 →
      u.regs.r9.toBitVec = f 4 →
      (u.dmem =⋆ Word t.regs.rax.toBitVec (S - 16#64) ⋆ (Request b f ⋆ (M))) →
      Runs (Signer ext) u (pcAt (Signer ext) 531) post) :
    Runs (Signer ext) t (pcAt (Signer ext) 524) post := by
  obtain ⟨X1, hX1⟩ := req_1 b f
  obtain ⟨X4, hX4⟩ := req_4 b f
  obtain ⟨X11, hX11⟩ := req_11 b f
  have h1 := mem_perm (Q := Word (f 1) (b + 0x8#64) ⋆ (X1 ⋆ (Owned 8 (S - 16#64) ⋆ (M)))) hm (by rw [hX1]; ac_rfl)
  obtain ⟨bs2, hb2, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 16#64) ⋆ (Request b f ⋆ (M))) hm (by ac_rfl))
  have h2 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb2⟩ (t.regs.rax.toBitVec).toInt
  replace hm : _ =⋆ Word t.regs.rax.toBitVec (S - 16#64) ⋆ (Request b f ⋆ (M)) := hm
  have h3 := mem_perm (Q := Word (f 4) (b + 0x20#64) ⋆ (X4 ⋆ (Word t.regs.rax.toBitVec (S - 16#64) ⋆ (M)))) hm (by rw [hX4]; ac_rfl)
  have h4 := mem_perm (Q := Word (f 11) (b + 0x58#64) ⋆ (X11 ⋆ (Word t.regs.rax.toBitVec (S - 16#64) ⋆ (M)))) hm (by rw [hX11]; ac_rfl)
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hdi, wrap, rt, BitVec.sub_sub]; exact h1
  case h_len => exact Int.toBytes_length 8 _
  kstep 3
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hdi, wrap, rt, BitVec.sub_sub]; exact h2
  case h_len => exact hb2
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hdi, wrap, rt, BitVec.sub_sub]; exact h3
  case h_len => exact Int.toBytes_length 8 _
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hdi, wrap, rt, BitVec.sub_sub]; exact h4
  case h_len => exact Int.toBytes_length 8 _
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [hdi, wrap, rt, BitVec.sub_sub]; done) | (simpa (config := { zetaDelta := true }) [hdi, wrap, rt, BitVec.sub_sub] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [hdi, wrap, rt, BitVec.sub_sub]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [hdi, wrap, rt, BitVec.sub_sub]; omega) | (simp (config := { zetaDelta := true }) [hdi, wrap, rt, BitVec.sub_sub]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem sg_531 (ext : Program) [WellFormedLayout (readRangeAsm ++ Signer ext)] (t : MachineData)
    (post : MachineState → Prop)
    (hk : ∀ u : MachineData, (∀ b bp x12 x13 x14 x15, CS t b bp x12 x13 x14 x15 → CS u b bp x12 x13 x14 x15) → u.df = t.df →
      u.regs.rsp = t.regs.rsp → u.regs.rax = t.regs.rax → u.regs.rdi = t.regs.rdi → u.regs.rsi = t.regs.rsi → u.regs.rcx = t.regs.rcx → u.regs.r8 = t.regs.r8 → u.regs.r9 = t.regs.r9 →
      u.regs.rdx.toBitVec = (pcAt (Signer ext) 532).toBitVec + 0x5866#64 → u.dmem = t.dmem → Runs (Signer ext) u (pcAt (Signer ext) 532) post) :
    Runs (Signer ext) t (pcAt (Signer ext) 531) post := by
  sym =>
  kstep 1
  tactic =>
  refine load_rdx (t := t) fun v g1 g2 g3 krax krdi krsi krcx kr8 kr9 g4 g5 => hk v g1 g2 g3 krax krdi krsi krcx kr8 kr9 ?_ g5
  rw [g4]
  simp; try bv_omega

theorem sg_532 (ext : Program) [WellFormedLayout (readRangeAsm ++ Signer ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S - 16#64) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 24#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 24#64 →
      u.regs.rax.toBitVec = 0x0#64 →
      u.regs.rdi.toBitVec = t.regs.rdi.toBitVec →
      u.regs.rsi.toBitVec = 0x2000#64 →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Signer ext) 535).toBitVec) (S - 24#64) ⋆ (M)) →
      Runs (Signer ext) u (entry (Signer ext) "snprintf") post) :
    Runs (Signer ext) t (pcAt (Signer ext) 532) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 24#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Signer ext) 535).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Signer ext) 535).toBitVec) (S - 24#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  sym =>
  kstep 3
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hs, wrap, rt, BitVec.sub_sub]; exact h1
  case h_len => exact hb1
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [hs, wrap, rt, BitVec.sub_sub]; done) | (simpa (config := { zetaDelta := true }) [hs, wrap, rt, BitVec.sub_sub] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [hs, wrap, rt, BitVec.sub_sub]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [hs, wrap, rt, BitVec.sub_sub]; omega) | (simp (config := { zetaDelta := true }) [hs, wrap, rt, BitVec.sub_sub]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem sg_535 (ext : Program) [WellFormedLayout (readRangeAsm ++ Signer ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S + 0x8430#64) ⋆ (Owned 8 (S + 0x8438#64) ⋆ (Owned 8 (S + 0x8440#64) ⋆ (Owned 8 (S + 0x8448#64) ⋆ (Owned 8 (S + 0x8450#64) ⋆ (Owned 8 (S + 0x8458#64) ⋆ (Owned 8 (S + 0x8460#64) ⋆ (Owned 2 (S + 0x8468#64) ⋆ (M)))))))))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S + 0x10#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = 0x72756365732d7a6d#64 →
      u.regs.rsi.toBitVec = 0x612d783b65746164#64 →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = 0x656b6f742d797469#64 →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Eq ((Int.toBytes 2 (0x6e#16).toInt).At (S + 0x8468#64)) ⋆ (Word 0x656b6f742d797469#64 (S + 0x8460#64) ⋆ (Word 0x72756365732d7a6d#64 (S + 0x8458#64) ⋆ (Word 0x612d783b65746164#64 (S + 0x8450#64) ⋆ (Word 0x2d7a6d612d783b36#64 (S + 0x8448#64) ⋆ (Word 0x35326168732d746e#64 (S + 0x8440#64) ⋆ (Word 0x65746e6f632d7a6d#64 (S + 0x8438#64) ⋆ (Word 0x612d783b74736f68#64 (S + 0x8430#64) ⋆ (M))))))))) →
      Runs (Signer ext) u (pcAt (Signer ext) 389) post) :
    Runs (Signer ext) t (pcAt (Signer ext) 535) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x8430#64) ⋆ (Owned 8 (S + 0x8438#64) ⋆ (Owned 8 (S + 0x8440#64) ⋆ (Owned 8 (S + 0x8448#64) ⋆ (Owned 8 (S + 0x8450#64) ⋆ (Owned 8 (S + 0x8458#64) ⋆ (Owned 8 (S + 0x8460#64) ⋆ (Owned 2 (S + 0x8468#64) ⋆ (M))))))))) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ (0x612d783b74736f68#64).toInt
  replace hm : _ =⋆ Word 0x612d783b74736f68#64 (S + 0x8430#64) ⋆ (Owned 8 (S + 0x8438#64) ⋆ (Owned 8 (S + 0x8440#64) ⋆ (Owned 8 (S + 0x8448#64) ⋆ (Owned 8 (S + 0x8450#64) ⋆ (Owned 8 (S + 0x8458#64) ⋆ (Owned 8 (S + 0x8460#64) ⋆ (Owned 2 (S + 0x8468#64) ⋆ (M)))))))) := hm
  obtain ⟨bs2, hb2, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x8438#64) ⋆ (Word 0x612d783b74736f68#64 (S + 0x8430#64) ⋆ (Owned 8 (S + 0x8440#64) ⋆ (Owned 8 (S + 0x8448#64) ⋆ (Owned 8 (S + 0x8450#64) ⋆ (Owned 8 (S + 0x8458#64) ⋆ (Owned 8 (S + 0x8460#64) ⋆ (Owned 2 (S + 0x8468#64) ⋆ (M))))))))) hm (by ac_rfl))
  have h2 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb2⟩ (0x65746e6f632d7a6d#64).toInt
  replace hm : _ =⋆ Word 0x65746e6f632d7a6d#64 (S + 0x8438#64) ⋆ (Word 0x612d783b74736f68#64 (S + 0x8430#64) ⋆ (Owned 8 (S + 0x8440#64) ⋆ (Owned 8 (S + 0x8448#64) ⋆ (Owned 8 (S + 0x8450#64) ⋆ (Owned 8 (S + 0x8458#64) ⋆ (Owned 8 (S + 0x8460#64) ⋆ (Owned 2 (S + 0x8468#64) ⋆ (M)))))))) := hm
  obtain ⟨bs3, hb3, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x8440#64) ⋆ (Word 0x65746e6f632d7a6d#64 (S + 0x8438#64) ⋆ (Word 0x612d783b74736f68#64 (S + 0x8430#64) ⋆ (Owned 8 (S + 0x8448#64) ⋆ (Owned 8 (S + 0x8450#64) ⋆ (Owned 8 (S + 0x8458#64) ⋆ (Owned 8 (S + 0x8460#64) ⋆ (Owned 2 (S + 0x8468#64) ⋆ (M))))))))) hm (by ac_rfl))
  have h3 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb3⟩ (0x35326168732d746e#64).toInt
  replace hm : _ =⋆ Word 0x35326168732d746e#64 (S + 0x8440#64) ⋆ (Word 0x65746e6f632d7a6d#64 (S + 0x8438#64) ⋆ (Word 0x612d783b74736f68#64 (S + 0x8430#64) ⋆ (Owned 8 (S + 0x8448#64) ⋆ (Owned 8 (S + 0x8450#64) ⋆ (Owned 8 (S + 0x8458#64) ⋆ (Owned 8 (S + 0x8460#64) ⋆ (Owned 2 (S + 0x8468#64) ⋆ (M)))))))) := hm
  obtain ⟨bs4, hb4, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x8448#64) ⋆ (Word 0x35326168732d746e#64 (S + 0x8440#64) ⋆ (Word 0x65746e6f632d7a6d#64 (S + 0x8438#64) ⋆ (Word 0x612d783b74736f68#64 (S + 0x8430#64) ⋆ (Owned 8 (S + 0x8450#64) ⋆ (Owned 8 (S + 0x8458#64) ⋆ (Owned 8 (S + 0x8460#64) ⋆ (Owned 2 (S + 0x8468#64) ⋆ (M))))))))) hm (by ac_rfl))
  have h4 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb4⟩ (0x2d7a6d612d783b36#64).toInt
  replace hm : _ =⋆ Word 0x2d7a6d612d783b36#64 (S + 0x8448#64) ⋆ (Word 0x35326168732d746e#64 (S + 0x8440#64) ⋆ (Word 0x65746e6f632d7a6d#64 (S + 0x8438#64) ⋆ (Word 0x612d783b74736f68#64 (S + 0x8430#64) ⋆ (Owned 8 (S + 0x8450#64) ⋆ (Owned 8 (S + 0x8458#64) ⋆ (Owned 8 (S + 0x8460#64) ⋆ (Owned 2 (S + 0x8468#64) ⋆ (M)))))))) := hm
  obtain ⟨bs5, hb5, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x8450#64) ⋆ (Word 0x2d7a6d612d783b36#64 (S + 0x8448#64) ⋆ (Word 0x35326168732d746e#64 (S + 0x8440#64) ⋆ (Word 0x65746e6f632d7a6d#64 (S + 0x8438#64) ⋆ (Word 0x612d783b74736f68#64 (S + 0x8430#64) ⋆ (Owned 8 (S + 0x8458#64) ⋆ (Owned 8 (S + 0x8460#64) ⋆ (Owned 2 (S + 0x8468#64) ⋆ (M))))))))) hm (by ac_rfl))
  have h5 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb5⟩ (0x612d783b65746164#64).toInt
  replace hm : _ =⋆ Word 0x612d783b65746164#64 (S + 0x8450#64) ⋆ (Word 0x2d7a6d612d783b36#64 (S + 0x8448#64) ⋆ (Word 0x35326168732d746e#64 (S + 0x8440#64) ⋆ (Word 0x65746e6f632d7a6d#64 (S + 0x8438#64) ⋆ (Word 0x612d783b74736f68#64 (S + 0x8430#64) ⋆ (Owned 8 (S + 0x8458#64) ⋆ (Owned 8 (S + 0x8460#64) ⋆ (Owned 2 (S + 0x8468#64) ⋆ (M)))))))) := hm
  obtain ⟨bs6, hb6, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x8458#64) ⋆ (Word 0x612d783b65746164#64 (S + 0x8450#64) ⋆ (Word 0x2d7a6d612d783b36#64 (S + 0x8448#64) ⋆ (Word 0x35326168732d746e#64 (S + 0x8440#64) ⋆ (Word 0x65746e6f632d7a6d#64 (S + 0x8438#64) ⋆ (Word 0x612d783b74736f68#64 (S + 0x8430#64) ⋆ (Owned 8 (S + 0x8460#64) ⋆ (Owned 2 (S + 0x8468#64) ⋆ (M))))))))) hm (by ac_rfl))
  have h6 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb6⟩ (0x72756365732d7a6d#64).toInt
  replace hm : _ =⋆ Word 0x72756365732d7a6d#64 (S + 0x8458#64) ⋆ (Word 0x612d783b65746164#64 (S + 0x8450#64) ⋆ (Word 0x2d7a6d612d783b36#64 (S + 0x8448#64) ⋆ (Word 0x35326168732d746e#64 (S + 0x8440#64) ⋆ (Word 0x65746e6f632d7a6d#64 (S + 0x8438#64) ⋆ (Word 0x612d783b74736f68#64 (S + 0x8430#64) ⋆ (Owned 8 (S + 0x8460#64) ⋆ (Owned 2 (S + 0x8468#64) ⋆ (M)))))))) := hm
  obtain ⟨bs7, hb7, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x8460#64) ⋆ (Word 0x72756365732d7a6d#64 (S + 0x8458#64) ⋆ (Word 0x612d783b65746164#64 (S + 0x8450#64) ⋆ (Word 0x2d7a6d612d783b36#64 (S + 0x8448#64) ⋆ (Word 0x35326168732d746e#64 (S + 0x8440#64) ⋆ (Word 0x65746e6f632d7a6d#64 (S + 0x8438#64) ⋆ (Word 0x612d783b74736f68#64 (S + 0x8430#64) ⋆ (Owned 2 (S + 0x8468#64) ⋆ (M))))))))) hm (by ac_rfl))
  have h7 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb7⟩ (0x656b6f742d797469#64).toInt
  replace hm : _ =⋆ Word 0x656b6f742d797469#64 (S + 0x8460#64) ⋆ (Word 0x72756365732d7a6d#64 (S + 0x8458#64) ⋆ (Word 0x612d783b65746164#64 (S + 0x8450#64) ⋆ (Word 0x2d7a6d612d783b36#64 (S + 0x8448#64) ⋆ (Word 0x35326168732d746e#64 (S + 0x8440#64) ⋆ (Word 0x65746e6f632d7a6d#64 (S + 0x8438#64) ⋆ (Word 0x612d783b74736f68#64 (S + 0x8430#64) ⋆ (Owned 2 (S + 0x8468#64) ⋆ (M)))))))) := hm
  obtain ⟨bs8, hb8, hm⟩ := Owned.elim (mem_perm (Q := Owned 2 (S + 0x8468#64) ⋆ (Word 0x656b6f742d797469#64 (S + 0x8460#64) ⋆ (Word 0x72756365732d7a6d#64 (S + 0x8458#64) ⋆ (Word 0x612d783b65746164#64 (S + 0x8450#64) ⋆ (Word 0x2d7a6d612d783b36#64 (S + 0x8448#64) ⋆ (Word 0x35326168732d746e#64 (S + 0x8440#64) ⋆ (Word 0x65746e6f632d7a6d#64 (S + 0x8438#64) ⋆ (Word 0x612d783b74736f68#64 (S + 0x8430#64) ⋆ (M))))))))) hm (by ac_rfl))
  have h8 := hm
  replace hm := Mem.storeInt_sep _ 2 _ _ _ ⟨hm, hb8⟩ (0x6e#16).toInt
  replace hm : _ =⋆ Eq ((Int.toBytes 2 (0x6e#16).toInt).At (S + 0x8468#64)) ⋆ (Word 0x656b6f742d797469#64 (S + 0x8460#64) ⋆ (Word 0x72756365732d7a6d#64 (S + 0x8458#64) ⋆ (Word 0x612d783b65746164#64 (S + 0x8450#64) ⋆ (Word 0x2d7a6d612d783b36#64 (S + 0x8448#64) ⋆ (Word 0x35326168732d746e#64 (S + 0x8440#64) ⋆ (Word 0x65746e6f632d7a6d#64 (S + 0x8438#64) ⋆ (Word 0x612d783b74736f68#64 (S + 0x8430#64) ⋆ (M)))))))) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 3
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h1
  case h_len => exact hb1
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h2
  case h_len => exact hb2
  kstep 3
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h3
  case h_len => exact hb3
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h4
  case h_len => exact hb4
  kstep 3
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h5
  case h_len => exact hb5
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h6
  case h_len => exact hb6
  kstep 2
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h7
  case h_len => exact hb7
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h8
  case h_len => exact hb8
  kstep 2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem sg_552 (ext : Program) [WellFormedLayout (readRangeAsm ++ Signer ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = bp →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Signer ext) 555).toBitVec) (S - 8#64) ⋆ (M)) →
      Runs (Signer ext) u (entry (Signer ext) "free") post) :
    Runs (Signer ext) t (pcAt (Signer ext) 552) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Signer ext) 555).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Signer ext) 555).toBitVec) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem sg_555 (ext : Program) [WellFormedLayout (readRangeAsm ++ Signer ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ M)
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S →
      u.regs.rax.toBitVec = 0xffffffff#64 →
      u.regs.rdi.toBitVec = t.regs.rdi.toBitVec →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ M) →
      Runs (Signer ext) u (pcAt (Signer ext) 515) post) :
    Runs (Signer ext) t (pcAt (Signer ext) 555) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem sg_557 (ext : Program) [WellFormedLayout (readRangeAsm ++ Signer ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ M)
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S →
      u.regs.rax.toBitVec = 0xffffffff#64 →
      u.regs.rdi.toBitVec = t.regs.rdi.toBitVec →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ M) →
      Runs (Signer ext) u (pcAt (Signer ext) 515) post) :
    Runs (Signer ext) t (pcAt (Signer ext) 557) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem sg_560 (ext : Program) [WellFormedLayout (readRangeAsm ++ Signer ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ M)
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S →
      u.regs.rax.toBitVec = 0xffffffff#64 →
      u.regs.rdi.toBitVec = t.regs.rdi.toBitVec →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ M) →
      Runs (Signer ext) u (pcAt (Signer ext) 515) post) :
    Runs (Signer ext) t (pcAt (Signer ext) 560) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem sg_563 (ext : Program) [WellFormedLayout (readRangeAsm ++ Signer ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ M)
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S →
      u.regs.rax.toBitVec = 0xffffffff#64 →
      u.regs.rdi.toBitVec = t.regs.rdi.toBitVec →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ M) →
      Runs (Signer ext) u (pcAt (Signer ext) 515) post) :
    Runs (Signer ext) t (pcAt (Signer ext) 563) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem sg_566 (ext : Program) [WellFormedLayout (readRangeAsm ++ Signer ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ M)
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S →
      u.regs.rax.toBitVec = 0xffffffff#64 →
      u.regs.rdi.toBitVec = t.regs.rdi.toBitVec →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ M) →
      Runs (Signer ext) u (pcAt (Signer ext) 515) post) :
    Runs (Signer ext) t (pcAt (Signer ext) 566) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem sg_569 (ext : Program) [WellFormedLayout (readRangeAsm ++ Signer ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ M)
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S →
      u.regs.rax.toBitVec = 0xffffffff#64 →
      u.regs.rdi.toBitVec = t.regs.rdi.toBitVec →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ M) →
      Runs (Signer ext) u (pcAt (Signer ext) 515) post) :
    Runs (Signer ext) t (pcAt (Signer ext) 569) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

end LeanS3Kraken.Refinement
