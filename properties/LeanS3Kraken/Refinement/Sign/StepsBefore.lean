module

/-
Straight stretches of `pure_sign_request`, up to the check of the string to sign. `sg_N` runs the code from the `N`th directive of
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

theorem sg_355 (ext : Program) [WellFormedLayout (readRangeAsm ++ Signer ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (f : Nat → BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S + 0xa558#64) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S + 0xa550#64) ⋆ (Owned 8 (S + 0xa548#64) ⋆ (Owned 8 (S + 0xa540#64) ⋆ (Owned 8 (S + 0xa538#64) ⋆ (Owned 8 (S + 0xa530#64) ⋆ (Owned 8 (S + 0xa528#64) ⋆ (Request t.regs.rdi.toBitVec f ⋆ (M))))))))
    (hk : ∀ u : MachineData, CS u t.regs.rdi.toBitVec bp x12 t.regs.rsi.toBitVec x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S →
      u.regs.rax.toBitVec = f 10 →
      u.regs.rdi.toBitVec = t.regs.rdi.toBitVec →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word b (S + 0xa528#64) ⋆ (Word bp (S + 0xa530#64) ⋆ (Word x12 (S + 0xa538#64) ⋆ (Word x13 (S + 0xa540#64) ⋆ (Word x14 (S + 0xa548#64) ⋆ (Word x15 (S + 0xa550#64) ⋆ (Request t.regs.rdi.toBitVec f ⋆ (M)))))))) →
      if f 10 = 0#64 then Runs (Signer ext) u (pcAt (Signer ext) 370) post else Runs (Signer ext) u (pcAt (Signer ext) 368) post) :
    Runs (Signer ext) t (pcAt (Signer ext) 355) post := by
  obtain ⟨X10, hX10⟩ := req_10 t.regs.rdi.toBitVec f
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0xa550#64) ⋆ (Owned 8 (S + 0xa548#64) ⋆ (Owned 8 (S + 0xa540#64) ⋆ (Owned 8 (S + 0xa538#64) ⋆ (Owned 8 (S + 0xa530#64) ⋆ (Owned 8 (S + 0xa528#64) ⋆ (Request t.regs.rdi.toBitVec f ⋆ (M)))))))) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ (x15).toInt
  replace hm : _ =⋆ Word x15 (S + 0xa550#64) ⋆ (Owned 8 (S + 0xa548#64) ⋆ (Owned 8 (S + 0xa540#64) ⋆ (Owned 8 (S + 0xa538#64) ⋆ (Owned 8 (S + 0xa530#64) ⋆ (Owned 8 (S + 0xa528#64) ⋆ (Request t.regs.rdi.toBitVec f ⋆ (M))))))) := hm
  obtain ⟨bs2, hb2, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0xa548#64) ⋆ (Word x15 (S + 0xa550#64) ⋆ (Owned 8 (S + 0xa540#64) ⋆ (Owned 8 (S + 0xa538#64) ⋆ (Owned 8 (S + 0xa530#64) ⋆ (Owned 8 (S + 0xa528#64) ⋆ (Request t.regs.rdi.toBitVec f ⋆ (M)))))))) hm (by ac_rfl))
  have h2 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb2⟩ (x14).toInt
  replace hm : _ =⋆ Word x14 (S + 0xa548#64) ⋆ (Word x15 (S + 0xa550#64) ⋆ (Owned 8 (S + 0xa540#64) ⋆ (Owned 8 (S + 0xa538#64) ⋆ (Owned 8 (S + 0xa530#64) ⋆ (Owned 8 (S + 0xa528#64) ⋆ (Request t.regs.rdi.toBitVec f ⋆ (M))))))) := hm
  obtain ⟨bs3, hb3, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0xa540#64) ⋆ (Word x14 (S + 0xa548#64) ⋆ (Word x15 (S + 0xa550#64) ⋆ (Owned 8 (S + 0xa538#64) ⋆ (Owned 8 (S + 0xa530#64) ⋆ (Owned 8 (S + 0xa528#64) ⋆ (Request t.regs.rdi.toBitVec f ⋆ (M)))))))) hm (by ac_rfl))
  have h3 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb3⟩ (x13).toInt
  replace hm : _ =⋆ Word x13 (S + 0xa540#64) ⋆ (Word x14 (S + 0xa548#64) ⋆ (Word x15 (S + 0xa550#64) ⋆ (Owned 8 (S + 0xa538#64) ⋆ (Owned 8 (S + 0xa530#64) ⋆ (Owned 8 (S + 0xa528#64) ⋆ (Request t.regs.rdi.toBitVec f ⋆ (M))))))) := hm
  obtain ⟨bs4, hb4, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0xa538#64) ⋆ (Word x13 (S + 0xa540#64) ⋆ (Word x14 (S + 0xa548#64) ⋆ (Word x15 (S + 0xa550#64) ⋆ (Owned 8 (S + 0xa530#64) ⋆ (Owned 8 (S + 0xa528#64) ⋆ (Request t.regs.rdi.toBitVec f ⋆ (M)))))))) hm (by ac_rfl))
  have h4 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb4⟩ (x12).toInt
  replace hm : _ =⋆ Word x12 (S + 0xa538#64) ⋆ (Word x13 (S + 0xa540#64) ⋆ (Word x14 (S + 0xa548#64) ⋆ (Word x15 (S + 0xa550#64) ⋆ (Owned 8 (S + 0xa530#64) ⋆ (Owned 8 (S + 0xa528#64) ⋆ (Request t.regs.rdi.toBitVec f ⋆ (M))))))) := hm
  obtain ⟨bs5, hb5, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0xa530#64) ⋆ (Word x12 (S + 0xa538#64) ⋆ (Word x13 (S + 0xa540#64) ⋆ (Word x14 (S + 0xa548#64) ⋆ (Word x15 (S + 0xa550#64) ⋆ (Owned 8 (S + 0xa528#64) ⋆ (Request t.regs.rdi.toBitVec f ⋆ (M)))))))) hm (by ac_rfl))
  have h5 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb5⟩ (bp).toInt
  replace hm : _ =⋆ Word bp (S + 0xa530#64) ⋆ (Word x12 (S + 0xa538#64) ⋆ (Word x13 (S + 0xa540#64) ⋆ (Word x14 (S + 0xa548#64) ⋆ (Word x15 (S + 0xa550#64) ⋆ (Owned 8 (S + 0xa528#64) ⋆ (Request t.regs.rdi.toBitVec f ⋆ (M))))))) := hm
  obtain ⟨bs6, hb6, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0xa528#64) ⋆ (Word bp (S + 0xa530#64) ⋆ (Word x12 (S + 0xa538#64) ⋆ (Word x13 (S + 0xa540#64) ⋆ (Word x14 (S + 0xa548#64) ⋆ (Word x15 (S + 0xa550#64) ⋆ (Request t.regs.rdi.toBitVec f ⋆ (M)))))))) hm (by ac_rfl))
  have h6 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb6⟩ (b).toInt
  replace hm : _ =⋆ Word b (S + 0xa528#64) ⋆ (Word bp (S + 0xa530#64) ⋆ (Word x12 (S + 0xa538#64) ⋆ (Word x13 (S + 0xa540#64) ⋆ (Word x14 (S + 0xa548#64) ⋆ (Word x15 (S + 0xa550#64) ⋆ (Request t.regs.rdi.toBitVec f ⋆ (M))))))) := hm
  have h7 := mem_perm (Q := Word (f 10) (t.regs.rdi.toBitVec + 0x50#64) ⋆ (X10 ⋆ (Word b (S + 0xa528#64) ⋆ (Word bp (S + 0xa530#64) ⋆ (Word x12 (S + 0xa538#64) ⋆ (Word x13 (S + 0xa540#64) ⋆ (Word x14 (S + 0xa548#64) ⋆ (Word x15 (S + 0xa550#64) ⋆ (M))))))))) hm (by rw [hX10]; ac_rfl)
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hs, wrap, rt, fsteps]; exact h1
  case h_len => exact hb1
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hs, wrap, rt, fsteps]; exact h2
  case h_len => exact hb2
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hs, wrap, rt, fsteps]; exact h3
  case h_len => exact hb3
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hs, wrap, rt, fsteps]; exact h4
  case h_len => exact hb4
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hs, wrap, rt, fsteps]; exact h5
  case h_len => exact hb5
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hs, wrap, rt, fsteps]; exact h6
  case h_len => exact hb6
  kstep 4
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hs, wrap, rt, fsteps]; exact h7
  case h_len => exact Int.toBytes_length 8 _
  kstep 2
  tactic =>
  refine all_ite (fun hc => ?_) (fun hc => ?_)
  · simp (config := { zetaDelta := true }) [hs, wrap, rt, fsteps] at hc
    refine (ite_eq_left (by simpa using hc)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [hs, wrap, rt, fsteps]; done) | (simpa (config := { zetaDelta := true }) [hs, wrap, rt, fsteps] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [hs, wrap, rt, fsteps]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [hs, wrap, rt, fsteps]; omega) | (simp (config := { zetaDelta := true }) [hs, wrap, rt, fsteps]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)
  · simp (config := { zetaDelta := true }) [hs, wrap, rt, fsteps] at hc
    refine (ite_eq_right (by simpa using hc)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [hs, wrap, rt, fsteps]; done) | (simpa (config := { zetaDelta := true }) [hs, wrap, rt, fsteps] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [hs, wrap, rt, fsteps]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [hs, wrap, rt, fsteps]; omega) | (simp (config := { zetaDelta := true }) [hs, wrap, rt, fsteps]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

/-- Is the session token empty? -/
theorem sg_368 (ext : Program) [WellFormedLayout (readRangeAsm ++ Signer ext)] (t : MachineData) (post : MachineState → Prop)
    (c : UInt8) (M : Mem 64 → Prop) (hm : t.dmem =⋆ Eq ([c].At t.regs.rax.toBitVec) ⋆ M)
    (hy : c = 0 → ∀ u, Keep t u → u.regs.rax = t.regs.rax → Runs (Signer ext) u (pcAt (Signer ext) 370) post)
    (hn : c ≠ 0 → ∀ u, Keep t u → u.regs.rax = t.regs.rax → Runs (Signer ext) u (pcAt (Signer ext) 524) post) :
    Runs (Signer ext) t (pcAt (Signer ext) 368) post := by
  have hv : BitVec.ofNat 8 ((Int.ofBytes [c] % 256).toNat % 18446744073709551616) = c.toBitVec := by
    have := c.toNat_lt
    apply BitVec.eq_of_toNat_eq; simp [Int.ofBytes]; try omega
  have hz : BitVec.ofInt 8 (Int.ofBytes [c]) = c.toBitVec := by
    have := c.toNat_lt
    apply BitVec.eq_of_toNat_eq; simp [Int.ofBytes]; try omega
  have h0 : c.toBitVec = 0#8 ↔ c = 0 := UInt8.toBitVec_inj (b := 0)
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }); exact hm
  case h_len => exact rfl
  kstep 1
  tactic =>
  refine all_ite (fun hc => ?_) (fun hc => ?_)
  · simp (config := { zetaDelta := true }) [hv, hz, -BitVec.toNat_ofNat] at hc
    exact hn (fun e => hc (by simpa using h0.mpr e)) _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl
  · simp (config := { zetaDelta := true }) [hv, hz, -BitVec.toNat_ofNat] at hc
    exact hy (h0.mp (by simpa using hc)) _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl

theorem sg_370 (ext : Program) [WellFormedLayout (readRangeAsm ++ Signer ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (f : Nat → BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Request b f ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = S + 0x8520#64 →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = f 1 →
      u.regs.r8.toBitVec = f 11 →
      u.regs.r9.toBitVec = f 4 →
      (u.dmem =⋆ Request b f ⋆ (M)) →
      Runs (Signer ext) u (pcAt (Signer ext) 375) post) :
    Runs (Signer ext) t (pcAt (Signer ext) 370) post := by
  obtain ⟨X1, hX1⟩ := req_1 b f
  obtain ⟨X4, hX4⟩ := req_4 b f
  obtain ⟨X11, hX11⟩ := req_11 b f
  have h1 := mem_perm (Q := Word (f 1) (b + 0x8#64) ⋆ (X1 ⋆ (M))) hm (by rw [hX1]; ac_rfl)
  have h2 := mem_perm (Q := Word (f 4) (b + 0x20#64) ⋆ (X4 ⋆ (M))) hm (by rw [hX4]; ac_rfl)
  have h3 := mem_perm (Q := Word (f 11) (b + 0x58#64) ⋆ (X11 ⋆ (M))) hm (by rw [hX11]; ac_rfl)
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h1
  case h_len => exact Int.toBytes_length 8 _
  kstep 2
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h2
  case h_len => exact Int.toBytes_length 8 _
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h3
  case h_len => exact Int.toBytes_length 8 _
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem sg_375 (ext : Program) [WellFormedLayout (readRangeAsm ++ Signer ext)] (t : MachineData)
    (post : MachineState → Prop)
    (hk : ∀ u : MachineData, (∀ b bp x12 x13 x14 x15, CS t b bp x12 x13 x14 x15 → CS u b bp x12 x13 x14 x15) → u.df = t.df →
      u.regs.rsp = t.regs.rsp → u.regs.rax = t.regs.rax → u.regs.rdi = t.regs.rdi → u.regs.rsi = t.regs.rsi → u.regs.rcx = t.regs.rcx → u.regs.r8 = t.regs.r8 → u.regs.r9 = t.regs.r9 →
      u.regs.rdx.toBitVec = (pcAt (Signer ext) 376).toBitVec + 0x5b80#64 → u.dmem = t.dmem → Runs (Signer ext) u (pcAt (Signer ext) 376) post) :
    Runs (Signer ext) t (pcAt (Signer ext) 375) post := by
  sym =>
  kstep 1
  tactic =>
  refine load_rdx (t := t) fun v g1 g2 g3 krax krdi krsi krcx kr8 kr9 g4 g5 => hk v g1 g2 g3 krax krdi krsi krcx kr8 kr9 ?_ g5
  rw [g4]
  simp; try bv_omega

theorem sg_376 (ext : Program) [WellFormedLayout (readRangeAsm ++ Signer ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = 0x0#64 →
      u.regs.rdi.toBitVec = t.regs.rdi.toBitVec →
      u.regs.rsi.toBitVec = 0x2000#64 →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Signer ext) 379).toBitVec) (S - 8#64) ⋆ (M)) →
      Runs (Signer ext) u (entry (Signer ext) "snprintf") post) :
    Runs (Signer ext) t (pcAt (Signer ext) 376) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Signer ext) 379).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Signer ext) 379).toBitVec) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 3
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem sg_379 (ext : Program) [WellFormedLayout (readRangeAsm ++ Signer ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S + 0x8420#64) ⋆ (Owned 8 (S + 0x8428#64) ⋆ (Owned 8 (S + 0x8430#64) ⋆ (Owned 8 (S + 0x8438#64) ⋆ (Owned 4 (S + 0x8440#64) ⋆ (Owned 1 (S + 0x8444#64) ⋆ (M)))))))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = 0x2d7a6d612d783b36#64 →
      u.regs.rsi.toBitVec = 0x35326168732d746e#64 →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Eq ((Int.toBytes 1 (0x0#8).toInt).At (S + 0x8444#64)) ⋆ (Eq ((Int.toBytes 4 (0x65746164#32).toInt).At (S + 0x8440#64)) ⋆ (Word 0x2d7a6d612d783b36#64 (S + 0x8438#64) ⋆ (Word 0x35326168732d746e#64 (S + 0x8430#64) ⋆ (Word 0x65746e6f632d7a6d#64 (S + 0x8428#64) ⋆ (Word 0x612d783b74736f68#64 (S + 0x8420#64) ⋆ (M))))))) →
      Runs (Signer ext) u (pcAt (Signer ext) 389) post) :
    Runs (Signer ext) t (pcAt (Signer ext) 379) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x8420#64) ⋆ (Owned 8 (S + 0x8428#64) ⋆ (Owned 8 (S + 0x8430#64) ⋆ (Owned 8 (S + 0x8438#64) ⋆ (Owned 4 (S + 0x8440#64) ⋆ (Owned 1 (S + 0x8444#64) ⋆ (M))))))) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ (0x612d783b74736f68#64).toInt
  replace hm : _ =⋆ Word 0x612d783b74736f68#64 (S + 0x8420#64) ⋆ (Owned 8 (S + 0x8428#64) ⋆ (Owned 8 (S + 0x8430#64) ⋆ (Owned 8 (S + 0x8438#64) ⋆ (Owned 4 (S + 0x8440#64) ⋆ (Owned 1 (S + 0x8444#64) ⋆ (M)))))) := hm
  obtain ⟨bs2, hb2, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x8428#64) ⋆ (Word 0x612d783b74736f68#64 (S + 0x8420#64) ⋆ (Owned 8 (S + 0x8430#64) ⋆ (Owned 8 (S + 0x8438#64) ⋆ (Owned 4 (S + 0x8440#64) ⋆ (Owned 1 (S + 0x8444#64) ⋆ (M))))))) hm (by ac_rfl))
  have h2 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb2⟩ (0x65746e6f632d7a6d#64).toInt
  replace hm : _ =⋆ Word 0x65746e6f632d7a6d#64 (S + 0x8428#64) ⋆ (Word 0x612d783b74736f68#64 (S + 0x8420#64) ⋆ (Owned 8 (S + 0x8430#64) ⋆ (Owned 8 (S + 0x8438#64) ⋆ (Owned 4 (S + 0x8440#64) ⋆ (Owned 1 (S + 0x8444#64) ⋆ (M)))))) := hm
  obtain ⟨bs3, hb3, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x8430#64) ⋆ (Word 0x65746e6f632d7a6d#64 (S + 0x8428#64) ⋆ (Word 0x612d783b74736f68#64 (S + 0x8420#64) ⋆ (Owned 8 (S + 0x8438#64) ⋆ (Owned 4 (S + 0x8440#64) ⋆ (Owned 1 (S + 0x8444#64) ⋆ (M))))))) hm (by ac_rfl))
  have h3 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb3⟩ (0x35326168732d746e#64).toInt
  replace hm : _ =⋆ Word 0x35326168732d746e#64 (S + 0x8430#64) ⋆ (Word 0x65746e6f632d7a6d#64 (S + 0x8428#64) ⋆ (Word 0x612d783b74736f68#64 (S + 0x8420#64) ⋆ (Owned 8 (S + 0x8438#64) ⋆ (Owned 4 (S + 0x8440#64) ⋆ (Owned 1 (S + 0x8444#64) ⋆ (M)))))) := hm
  obtain ⟨bs4, hb4, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x8438#64) ⋆ (Word 0x35326168732d746e#64 (S + 0x8430#64) ⋆ (Word 0x65746e6f632d7a6d#64 (S + 0x8428#64) ⋆ (Word 0x612d783b74736f68#64 (S + 0x8420#64) ⋆ (Owned 4 (S + 0x8440#64) ⋆ (Owned 1 (S + 0x8444#64) ⋆ (M))))))) hm (by ac_rfl))
  have h4 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb4⟩ (0x2d7a6d612d783b36#64).toInt
  replace hm : _ =⋆ Word 0x2d7a6d612d783b36#64 (S + 0x8438#64) ⋆ (Word 0x35326168732d746e#64 (S + 0x8430#64) ⋆ (Word 0x65746e6f632d7a6d#64 (S + 0x8428#64) ⋆ (Word 0x612d783b74736f68#64 (S + 0x8420#64) ⋆ (Owned 4 (S + 0x8440#64) ⋆ (Owned 1 (S + 0x8444#64) ⋆ (M)))))) := hm
  obtain ⟨bs5, hb5, hm⟩ := Owned.elim (mem_perm (Q := Owned 4 (S + 0x8440#64) ⋆ (Word 0x2d7a6d612d783b36#64 (S + 0x8438#64) ⋆ (Word 0x35326168732d746e#64 (S + 0x8430#64) ⋆ (Word 0x65746e6f632d7a6d#64 (S + 0x8428#64) ⋆ (Word 0x612d783b74736f68#64 (S + 0x8420#64) ⋆ (Owned 1 (S + 0x8444#64) ⋆ (M))))))) hm (by ac_rfl))
  have h5 := hm
  replace hm := Mem.storeInt_sep _ 4 _ _ _ ⟨hm, hb5⟩ (0x65746164#32).toInt
  replace hm : _ =⋆ Eq ((Int.toBytes 4 (0x65746164#32).toInt).At (S + 0x8440#64)) ⋆ (Word 0x2d7a6d612d783b36#64 (S + 0x8438#64) ⋆ (Word 0x35326168732d746e#64 (S + 0x8430#64) ⋆ (Word 0x65746e6f632d7a6d#64 (S + 0x8428#64) ⋆ (Word 0x612d783b74736f68#64 (S + 0x8420#64) ⋆ (Owned 1 (S + 0x8444#64) ⋆ (M)))))) := hm
  obtain ⟨bs6, hb6, hm⟩ := Owned.elim (mem_perm (Q := Owned 1 (S + 0x8444#64) ⋆ (Eq ((Int.toBytes 4 (0x65746164#32).toInt).At (S + 0x8440#64)) ⋆ (Word 0x2d7a6d612d783b36#64 (S + 0x8438#64) ⋆ (Word 0x35326168732d746e#64 (S + 0x8430#64) ⋆ (Word 0x65746e6f632d7a6d#64 (S + 0x8428#64) ⋆ (Word 0x612d783b74736f68#64 (S + 0x8420#64) ⋆ (M))))))) hm (by ac_rfl))
  have h6 := hm
  replace hm := Mem.storeInt_sep _ 1 _ _ _ ⟨hm, hb6⟩ (0x0#8).toInt
  replace hm : _ =⋆ Eq ((Int.toBytes 1 (0x0#8).toInt).At (S + 0x8444#64)) ⋆ (Eq ((Int.toBytes 4 (0x65746164#32).toInt).At (S + 0x8440#64)) ⋆ (Word 0x2d7a6d612d783b36#64 (S + 0x8438#64) ⋆ (Word 0x35326168732d746e#64 (S + 0x8430#64) ⋆ (Word 0x65746e6f632d7a6d#64 (S + 0x8428#64) ⋆ (Word 0x612d783b74736f68#64 (S + 0x8420#64) ⋆ (M)))))) := hm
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
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h5
  case h_len => exact hb5
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h6
  case h_len => exact hb6
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem sg_389 (ext : Program) [WellFormedLayout (readRangeAsm ++ Signer ext)] (t : MachineData)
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
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ M) →
      if 0x1fff < (t.regs.rax.toBitVec.setWidth 32).toNat then Runs (Signer ext) u (pcAt (Signer ext) 557) post else Runs (Signer ext) u (pcAt (Signer ext) 392) post) :
    Runs (Signer ext) t (pcAt (Signer ext) 389) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  tactic =>
  have hr : BitVec.ofNat 32 t.regs.rax.toNat = t.regs.rax.toBitVec.setWidth 32 := by
    apply BitVec.eq_of_toNat_eq; simp
  refine all_ite (fun hc => ?_) (fun hc => ?_)
  · simp (config := { zetaDelta := true }) [hr] at hc
    refine (ite_eq_left ((above32' 0x1fff#32 _).mp hc)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)
  · simp (config := { zetaDelta := true }) [hr] at hc
    refine (ite_eq_right (Nat.not_lt.mpr ((above32 0x1fff#32 _).mp (Decidable.not_or_of_imp hc)))).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem sg_392 (ext : Program) [WellFormedLayout (readRangeAsm ++ Signer ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (f : Nat → BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Request b f ⋆ (Owned 8 (S - 16#64) ⋆ (M)))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 16#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = S + 0x420#64 →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word (f 11) (S - 16#64) ⋆ (Request b f ⋆ (M))) →
      Runs (Signer ext) u (pcAt (Signer ext) 395) post) :
    Runs (Signer ext) t (pcAt (Signer ext) 392) post := by
  obtain ⟨X11, hX11⟩ := req_11 b f
  have h1 := mem_perm (Q := Word (f 11) (b + 0x58#64) ⋆ (X11 ⋆ (Owned 8 (S - 16#64) ⋆ (M)))) hm (by rw [hX11]; ac_rfl)
  obtain ⟨bs2, hb2, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 16#64) ⋆ (Request b f ⋆ (M))) hm (by ac_rfl))
  have h2 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb2⟩ (f 11).toInt
  replace hm : _ =⋆ Word (f 11) (S - 16#64) ⋆ (Request b f ⋆ (M)) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 3
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt, BitVec.sub_sub]; exact h1
  case h_len => exact Int.toBytes_length 8 _
  kstep 0
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt, BitVec.sub_sub]; exact h2
  case h_len => exact hb2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt, BitVec.sub_sub]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt, BitVec.sub_sub] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt, BitVec.sub_sub]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt, BitVec.sub_sub]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt, BitVec.sub_sub]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem sg_395 (ext : Program) [WellFormedLayout (readRangeAsm ++ Signer ext)] (t : MachineData)
    (post : MachineState → Prop)
    (hk : ∀ u : MachineData, (∀ b bp x12 x13 x14 x15, CS t b bp x12 x13 x14 x15 → CS u b bp x12 x13 x14 x15) → u.df = t.df →
      u.regs.rsp = t.regs.rsp → u.regs.rdi = t.regs.rdi → u.regs.rsi = t.regs.rsi → u.regs.rdx = t.regs.rdx → u.regs.rcx = t.regs.rcx → u.regs.r8 = t.regs.r8 → u.regs.r9 = t.regs.r9 →
      u.regs.rax.toBitVec = t.regs.rsp.toBitVec + 0x8430#64 → u.dmem = t.dmem → Runs (Signer ext) u (pcAt (Signer ext) 396) post) :
    Runs (Signer ext) t (pcAt (Signer ext) 395) post := by
  sym =>
  kstep 1
  tactic =>
  refine load_rax (t := t) fun v g1 g2 g3 krdi krsi krdx krcx kr8 kr9 g4 g5 => hk v g1 g2 g3 krdi krsi krdx krcx kr8 kr9 ?_ g5
  rw [g4]
  simp; try bv_omega

theorem sg_396 (ext : Program) [WellFormedLayout (readRangeAsm ++ Signer ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = t.regs.rdi.toBitVec →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word t.regs.rax.toBitVec (S - 8#64) ⋆ (M)) →
      Runs (Signer ext) u (pcAt (Signer ext) 397) post) :
    Runs (Signer ext) t (pcAt (Signer ext) 396) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ (t.regs.rax.toBitVec).toInt
  replace hm : _ =⋆ Word t.regs.rax.toBitVec (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem sg_397 (ext : Program) [WellFormedLayout (readRangeAsm ++ Signer ext)] (t : MachineData)
    (post : MachineState → Prop)
    (hk : ∀ u : MachineData, (∀ b bp x12 x13 x14 x15, CS t b bp x12 x13 x14 x15 → CS u b bp x12 x13 x14 x15) → u.df = t.df →
      u.regs.rsp = t.regs.rsp → u.regs.rdi = t.regs.rdi → u.regs.rsi = t.regs.rsi → u.regs.rdx = t.regs.rdx → u.regs.rcx = t.regs.rcx → u.regs.r8 = t.regs.r8 → u.regs.r9 = t.regs.r9 →
      u.regs.rax.toBitVec = t.regs.rsp.toBitVec + 0x8538#64 → u.dmem = t.dmem → Runs (Signer ext) u (pcAt (Signer ext) 398) post) :
    Runs (Signer ext) t (pcAt (Signer ext) 397) post := by
  sym =>
  kstep 1
  tactic =>
  refine load_rax (t := t) fun v g1 g2 g3 krdi krsi krdx krcx kr8 kr9 g4 g5 => hk v g1 g2 g3 krdi krsi krdx krcx kr8 kr9 ?_ g5
  rw [g4]
  simp; try bv_omega

theorem sg_398 (ext : Program) [WellFormedLayout (readRangeAsm ++ Signer ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (f : Nat → BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Request b f ⋆ (M)))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = t.regs.rdi.toBitVec →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = f 0 →
      u.regs.r8.toBitVec = f 2 →
      u.regs.r9.toBitVec = f 3 →
      (u.dmem =⋆ Word t.regs.rax.toBitVec (S - 8#64) ⋆ (Request b f ⋆ (M))) →
      Runs (Signer ext) u (pcAt (Signer ext) 402) post) :
    Runs (Signer ext) t (pcAt (Signer ext) 398) post := by
  obtain ⟨X0, hX0⟩ := req_0 b f
  obtain ⟨X2, hX2⟩ := req_2 b f
  obtain ⟨X3, hX3⟩ := req_3 b f
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Request b f ⋆ (M))) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ (t.regs.rax.toBitVec).toInt
  replace hm : _ =⋆ Word t.regs.rax.toBitVec (S - 8#64) ⋆ (Request b f ⋆ (M)) := hm
  have h2 := mem_perm (Q := Word (f 3) (b + 0x18#64) ⋆ (X3 ⋆ (Word t.regs.rax.toBitVec (S - 8#64) ⋆ (M)))) hm (by rw [hX3]; ac_rfl)
  have h3 := mem_perm (Q := Word (f 2) (b + 0x10#64) ⋆ (X2 ⋆ (Word t.regs.rax.toBitVec (S - 8#64) ⋆ (M)))) hm (by rw [hX2]; ac_rfl)
  have h4 := mem_perm (Q := Word (f 0) b ⋆ (X0 ⋆ (Word t.regs.rax.toBitVec (S - 8#64) ⋆ (M)))) hm (by rw [hX0]; ac_rfl)
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h2
  case h_len => exact Int.toBytes_length 8 _
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h3
  case h_len => exact Int.toBytes_length 8 _
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h4
  case h_len => exact Int.toBytes_length 8 _
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem sg_402 (ext : Program) [WellFormedLayout (readRangeAsm ++ Signer ext)] (t : MachineData)
    (post : MachineState → Prop)
    (hk : ∀ u : MachineData, (∀ b bp x12 x13 x14 x15, CS t b bp x12 x13 x14 x15 → CS u b bp x12 x13 x14 x15) → u.df = t.df →
      u.regs.rsp = t.regs.rsp → u.regs.rax = t.regs.rax → u.regs.rdi = t.regs.rdi → u.regs.rsi = t.regs.rsi → u.regs.rcx = t.regs.rcx → u.regs.r8 = t.regs.r8 → u.regs.r9 = t.regs.r9 →
      u.regs.rdx.toBitVec = (pcAt (Signer ext) 403).toBitVec + 0x59b7#64 → u.dmem = t.dmem → Runs (Signer ext) u (pcAt (Signer ext) 403) post) :
    Runs (Signer ext) t (pcAt (Signer ext) 402) post := by
  sym =>
  kstep 1
  tactic =>
  refine load_rdx (t := t) fun v g1 g2 g3 krax krdi krsi krcx kr8 kr9 g4 g5 => hk v g1 g2 g3 krax krdi krsi krcx kr8 kr9 ?_ g5
  rw [g4]
  simp; try bv_omega

theorem sg_403 (ext : Program) [WellFormedLayout (readRangeAsm ++ Signer ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S - 32#64) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 40#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 40#64 →
      u.regs.rax.toBitVec = 0x0#64 →
      u.regs.rdi.toBitVec = t.regs.rdi.toBitVec →
      u.regs.rsi.toBitVec = 0x8000#64 →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Signer ext) 406).toBitVec) (S - 40#64) ⋆ (M)) →
      Runs (Signer ext) u (entry (Signer ext) "snprintf") post) :
    Runs (Signer ext) t (pcAt (Signer ext) 403) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 40#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Signer ext) 406).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Signer ext) 406).toBitVec) (S - 40#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  sym =>
  kstep 3
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hs, wrap, rt, BitVec.sub_sub]; exact h1
  case h_len => exact hb1
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [hs, wrap, rt, BitVec.sub_sub]; done) | (simpa (config := { zetaDelta := true }) [hs, wrap, rt, BitVec.sub_sub] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [hs, wrap, rt, BitVec.sub_sub]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [hs, wrap, rt, BitVec.sub_sub]; omega) | (simp (config := { zetaDelta := true }) [hs, wrap, rt, BitVec.sub_sub]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem sg_406 (ext : Program) [WellFormedLayout (readRangeAsm ++ Signer ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S - 32#64) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ M)
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = t.regs.rdi.toBitVec →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = (t.regs.rax.toBitVec.setWidth 32).setWidth 64 →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ M) →
      if 0x7fff < (t.regs.rax.toBitVec.setWidth 32).toNat then Runs (Signer ext) u (pcAt (Signer ext) 560) post else Runs (Signer ext) u (pcAt (Signer ext) 410) post) :
    Runs (Signer ext) t (pcAt (Signer ext) 406) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  sym =>
  kstep 4
  tactic =>
  have hr : BitVec.ofNat 32 t.regs.rax.toNat = t.regs.rax.toBitVec.setWidth 32 := by
    apply BitVec.eq_of_toNat_eq; simp
  refine all_ite (fun hc => ?_) (fun hc => ?_)
  · simp (config := { zetaDelta := true }) [hr] at hc
    refine (ite_eq_left ((above32' 0x7fff#32 _).mp hc)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [hs, wrap, rt, BitVec.sub_sub]; done) | (simpa (config := { zetaDelta := true }) [hs, wrap, rt, BitVec.sub_sub] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [hs, wrap, rt, BitVec.sub_sub]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [hs, wrap, rt, BitVec.sub_sub]; omega) | (simp (config := { zetaDelta := true }) [hs, wrap, rt, BitVec.sub_sub]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)
  · simp (config := { zetaDelta := true }) [hr] at hc
    refine (ite_eq_right (Nat.not_lt.mpr ((above32 0x7fff#32 _).mp (Decidable.not_or_of_imp hc)))).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [hs, wrap, rt, BitVec.sub_sub]; done) | (simpa (config := { zetaDelta := true }) [hs, wrap, rt, BitVec.sub_sub] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [hs, wrap, rt, BitVec.sub_sub]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [hs, wrap, rt, BitVec.sub_sub]; omega) | (simp (config := { zetaDelta := true }) [hs, wrap, rt, BitVec.sub_sub]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem sg_410 (ext : Program) [WellFormedLayout (readRangeAsm ++ Signer ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp S x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = S →
      u.regs.rsi.toBitVec = S + 0x420#64 →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Signer ext) 414).toBitVec) (S - 8#64) ⋆ (M)) →
      Runs (Signer ext) u (entry (Signer ext) "Hacl_Hash_SHA2_hash_256") post) :
    Runs (Signer ext) t (pcAt (Signer ext) 410) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Signer ext) 414).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Signer ext) 414).toBitVec) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 4
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

set_option maxRecDepth 8000 in
theorem sg_414 (ext : Program) [WellFormedLayout (readRangeAsm ++ Signer ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b (S + 0x3d0#64) x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = x12 →
      u.regs.rsi.toBitVec = 0x20#64 →
      u.regs.rdx.toBitVec = S + 0x3d0#64 →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Signer ext) 419).toBitVec) (S - 8#64) ⋆ (M)) →
      Runs (Signer ext) u (pcAt (Signer ext) 334) post) :
    Runs (Signer ext) t (pcAt (Signer ext) 414) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Signer ext) 419).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Signer ext) 419).toBitVec) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 5
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem sg_419 (ext : Program) [WellFormedLayout (readRangeAsm ++ Signer ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (f : Nat → BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Request b f ⋆ (Owned 8 (S - 8#64) ⋆ (Owned 8 (S - 16#64) ⋆ (M))))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 16#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = S + 0x1d0#64 →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = f 4 →
      u.regs.r8.toBitVec = f 5 →
      u.regs.r9.toBitVec = f 6 →
      (u.dmem =⋆ Word (f 7) (S - 16#64) ⋆ (Word bp (S - 8#64) ⋆ (Request b f ⋆ (M)))) →
      Runs (Signer ext) u (pcAt (Signer ext) 425) post) :
    Runs (Signer ext) t (pcAt (Signer ext) 419) post := by
  obtain ⟨X4, hX4⟩ := req_4 b f
  obtain ⟨X5, hX5⟩ := req_5 b f
  obtain ⟨X6, hX6⟩ := req_6 b f
  obtain ⟨X7, hX7⟩ := req_7 b f
  have h1 := mem_perm (Q := Word (f 4) (b + 0x20#64) ⋆ (X4 ⋆ (Owned 8 (S - 8#64) ⋆ (Owned 8 (S - 16#64) ⋆ (M))))) hm (by rw [hX4]; ac_rfl)
  obtain ⟨bs2, hb2, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Request b f ⋆ (Owned 8 (S - 16#64) ⋆ (M)))) hm (by ac_rfl))
  have h2 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb2⟩ (bp).toInt
  replace hm : _ =⋆ Word bp (S - 8#64) ⋆ (Request b f ⋆ (Owned 8 (S - 16#64) ⋆ (M))) := hm
  have h3 := mem_perm (Q := Word (f 7) (b + 0x38#64) ⋆ (X7 ⋆ (Word bp (S - 8#64) ⋆ (Owned 8 (S - 16#64) ⋆ (M))))) hm (by rw [hX7]; ac_rfl)
  obtain ⟨bs4, hb4, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 16#64) ⋆ (Word bp (S - 8#64) ⋆ (Request b f ⋆ (M)))) hm (by ac_rfl))
  have h4 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb4⟩ (f 7).toInt
  replace hm : _ =⋆ Word (f 7) (S - 16#64) ⋆ (Word bp (S - 8#64) ⋆ (Request b f ⋆ (M))) := hm
  have h5 := mem_perm (Q := Word (f 6) (b + 0x30#64) ⋆ (X6 ⋆ (Word (f 7) (S - 16#64) ⋆ (Word bp (S - 8#64) ⋆ (M))))) hm (by rw [hX6]; ac_rfl)
  have h6 := mem_perm (Q := Word (f 5) (b + 0x28#64) ⋆ (X5 ⋆ (Word (f 7) (S - 16#64) ⋆ (Word bp (S - 8#64) ⋆ (M))))) hm (by rw [hX5]; ac_rfl)
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt, BitVec.sub_sub]; exact h1
  case h_len => exact Int.toBytes_length 8 _
  kstep 2
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt, BitVec.sub_sub]; exact h3
  case h_len => exact Int.toBytes_length 8 _
  kstep 0
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt, BitVec.sub_sub]; exact h4
  case h_len => exact hb4
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt, BitVec.sub_sub]; exact h5
  case h_len => exact Int.toBytes_length 8 _
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt, BitVec.sub_sub]; exact h6
  case h_len => exact Int.toBytes_length 8 _
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt, BitVec.sub_sub]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt, BitVec.sub_sub] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt, BitVec.sub_sub]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt, BitVec.sub_sub]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt, BitVec.sub_sub]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem sg_425 (ext : Program) [WellFormedLayout (readRangeAsm ++ Signer ext)] (t : MachineData)
    (post : MachineState → Prop)
    (hk : ∀ u : MachineData, (∀ b bp x12 x13 x14 x15, CS t b bp x12 x13 x14 x15 → CS u b bp x12 x13 x14 x15) → u.df = t.df →
      u.regs.rsp = t.regs.rsp → u.regs.rax = t.regs.rax → u.regs.rdi = t.regs.rdi → u.regs.rsi = t.regs.rsi → u.regs.rcx = t.regs.rcx → u.regs.r8 = t.regs.r8 → u.regs.r9 = t.regs.r9 →
      u.regs.rdx.toBitVec = (pcAt (Signer ext) 426).toBitVec + 0x5a9e#64 → u.dmem = t.dmem → Runs (Signer ext) u (pcAt (Signer ext) 426) post) :
    Runs (Signer ext) t (pcAt (Signer ext) 425) post := by
  sym =>
  kstep 1
  tactic =>
  refine load_rdx (t := t) fun v g1 g2 g3 krax krdi krsi krcx kr8 kr9 g4 g5 => hk v g1 g2 g3 krax krdi krsi krcx kr8 kr9 ?_ g5
  rw [g4]
  simp; try bv_omega

theorem sg_426 (ext : Program) [WellFormedLayout (readRangeAsm ++ Signer ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S - 16#64) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 24#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 24#64 →
      u.regs.rax.toBitVec = 0x0#64 →
      u.regs.rdi.toBitVec = t.regs.rdi.toBitVec →
      u.regs.rsi.toBitVec = 0x200#64 →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Signer ext) 429).toBitVec) (S - 24#64) ⋆ (M)) →
      Runs (Signer ext) u (entry (Signer ext) "snprintf") post) :
    Runs (Signer ext) t (pcAt (Signer ext) 426) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 24#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Signer ext) 429).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Signer ext) 429).toBitVec) (S - 24#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  sym =>
  kstep 3
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hs, wrap, rt, BitVec.sub_sub]; exact h1
  case h_len => exact hb1
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [hs, wrap, rt, BitVec.sub_sub]; done) | (simpa (config := { zetaDelta := true }) [hs, wrap, rt, BitVec.sub_sub] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [hs, wrap, rt, BitVec.sub_sub]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [hs, wrap, rt, BitVec.sub_sub]; omega) | (simp (config := { zetaDelta := true }) [hs, wrap, rt, BitVec.sub_sub]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem sg_429 (ext : Program) [WellFormedLayout (readRangeAsm ++ Signer ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S - 16#64) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ M)
    (hk : ∀ u : MachineData, CS u b bp ((t.regs.rax.toBitVec.setWidth 32).setWidth 64) x13 x14 x15 →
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
      if 0x1ff < (t.regs.rax.toBitVec.setWidth 32).toNat then Runs (Signer ext) u (pcAt (Signer ext) 563) post else Runs (Signer ext) u (pcAt (Signer ext) 433) post) :
    Runs (Signer ext) t (pcAt (Signer ext) 429) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  sym =>
  kstep 4
  tactic =>
  have hr : BitVec.ofNat 32 t.regs.rax.toNat = t.regs.rax.toBitVec.setWidth 32 := by
    apply BitVec.eq_of_toNat_eq; simp
  refine all_ite (fun hc => ?_) (fun hc => ?_)
  · simp (config := { zetaDelta := true }) [hr] at hc
    refine (ite_eq_left ((above32' 0x1ff#32 _).mp hc)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [hs, wrap, rt, BitVec.sub_sub]; done) | (simpa (config := { zetaDelta := true }) [hs, wrap, rt, BitVec.sub_sub] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [hs, wrap, rt, BitVec.sub_sub]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [hs, wrap, rt, BitVec.sub_sub]; omega) | (simp (config := { zetaDelta := true }) [hs, wrap, rt, BitVec.sub_sub]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)
  · simp (config := { zetaDelta := true }) [hr] at hc
    refine (ite_eq_right (Nat.not_lt.mpr ((above32 0x1ff#32 _).mp (Decidable.not_or_of_imp hc)))).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [hs, wrap, rt, BitVec.sub_sub]; done) | (simpa (config := { zetaDelta := true }) [hs, wrap, rt, BitVec.sub_sub] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [hs, wrap, rt, BitVec.sub_sub]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [hs, wrap, rt, BitVec.sub_sub]; omega) | (simp (config := { zetaDelta := true }) [hs, wrap, rt, BitVec.sub_sub]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

end LeanS3Kraken.Refinement
