module

/-
Straight stretches of `jthrow`, `jstr`, `jarg` and `build_host`. `hd_N` runs the code from the
`N`th directive of the linked program to the next call, branch or address load.
-/
import Kraken.SeparationTactics
import Kraken.Tactics
import Kraken.X64.Parser
import Kraken.X64.Sep
import Std.Tactic.BVDecide
public import LeanS3Kraken.Refinement.Helpers.Contracts

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Parser Kraken.X64.Stack Kraken.X64.SysV Std.ExtHashMap

@[expose] public section

namespace LeanS3Kraken.Refinement

open LeanS3Kraken.Spec LeanS3Kraken.Implementation LeanS3Kraken.Assumptions

theorem psteps (r : BitVec 64) : r + 0x18#64 - 8#64 = r + 0x10#64 ∧
    r + 0x10#64 - 8#64 = r + 0x8#64 ∧
    r + 0x8#64 - 0x8#64 = r ∧
    0x8#64 + r = r + 0x8#64 ∧
    r + 0x10#64 + 8#64 = r + 0x18#64 ∧
    r + 0x8#64 + 8#64 = r + 0x10#64 ∧
    r + 0x18#64 + 8#64 = r + 0x20#64 ∧
    r + 0x8#64 + 16#64 = r + 0x18#64 ∧
    r + 0x8#64 + 24#64 = r + 0x20#64 ∧
    r + 0x10#64 + 16#64 = r + 0x20#64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_omega

theorem qsteps (r : BitVec 64) : r + 0x28#64 - 8#64 = r + 0x20#64 ∧
    r + 0x20#64 - 8#64 = r + 0x18#64 ∧
    r + 0x18#64 - 8#64 = r + 0x10#64 ∧
    r + 0x10#64 - 8#64 = r + 0x8#64 ∧
    r + 0x8#64 - 0x8#64 = r ∧
    0x8#64 + r = r + 0x8#64 ∧
    r + 0x20#64 + 8#64 = r + 0x28#64 ∧
    r + 0x18#64 + 8#64 = r + 0x20#64 ∧
    r + 0x10#64 + 8#64 = r + 0x18#64 ∧
    r + 0x8#64 + 8#64 = r + 0x10#64 ∧
    r + 0x28#64 + 8#64 = r + 0x30#64 ∧
    r + 0x8#64 + 16#64 = r + 0x18#64 ∧
    r + 0x8#64 + 24#64 = r + 0x20#64 ∧
    r + 0x8#64 + 32#64 = r + 0x28#64 ∧
    r + 0x8#64 + 40#64 = r + 0x30#64 ∧
    r + 0x10#64 + 16#64 = r + 0x20#64 ∧
    r + 0x10#64 + 24#64 = r + 0x28#64 ∧
    r + 0x10#64 + 32#64 = r + 0x30#64 ∧
    r + 0x18#64 + 16#64 = r + 0x28#64 ∧
    r + 0x18#64 + 24#64 = r + 0x30#64 ∧
    r + 0x20#64 + 16#64 = r + 0x30#64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_omega


theorem hd_787 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers ext))] (t : MachineData)
    (S b bp x12 x13 x14 x15 vrdi : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S + 0x18#64) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (Word vrdi t.regs.rdi.toBitVec ⋆ (M))))
    (hk : ∀ u : MachineData, CS u t.regs.rdi.toBitVec t.regs.rsi.toBitVec x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S →
      u.regs.rax.toBitVec = vrdi →
      u.regs.rdi.toBitVec = t.regs.rdi.toBitVec →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word b (S + 0x8#64) ⋆ (Word bp (S + 0x10#64) ⋆ (Word vrdi t.regs.rdi.toBitVec ⋆ (M)))) →
      Runs (Headers (Helpers ext)) u (pcAt (Headers (Helpers ext)) 794) post) :
    Runs (Headers (Helpers ext)) t (pcAt (Headers (Helpers ext)) 787) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (Word vrdi t.regs.rdi.toBitVec ⋆ (M)))) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ (bp).toInt
  replace hm : _ =⋆ Word bp (S + 0x10#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (Word vrdi t.regs.rdi.toBitVec ⋆ (M))) := hm
  obtain ⟨bs2, hb2, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x8#64) ⋆ (Word bp (S + 0x10#64) ⋆ (Word vrdi t.regs.rdi.toBitVec ⋆ (M)))) hm (by ac_rfl))
  have h2 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb2⟩ (b).toInt
  replace hm : _ =⋆ Word b (S + 0x8#64) ⋆ (Word bp (S + 0x10#64) ⋆ (Word vrdi t.regs.rdi.toBitVec ⋆ (M))) := hm
  have h3 := mem_perm (Q := Word vrdi t.regs.rdi.toBitVec ⋆ (Word b (S + 0x8#64) ⋆ (Word bp (S + 0x10#64) ⋆ (M)))) hm (by ac_rfl)
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hs, wrap, rt, psteps]; exact h1
  case h_len => exact hb1
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hs, wrap, rt, psteps]; exact h2
  case h_len => exact hb2
  kstep 4
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hs, wrap, rt, psteps]; exact h3
  case h_len => exact Int.toBytes_length 8 _
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [hs, wrap, rt, psteps]; done) | (simpa (config := { zetaDelta := true }) [hs, wrap, rt, psteps] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [hs, wrap, rt, psteps]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [hs, wrap, rt, psteps]; omega) | (simp (config := { zetaDelta := true }) [hs, wrap, rt, psteps]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_794 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers ext))] (t : MachineData)
    (post : MachineState → Prop)
    (hk : ∀ u : MachineData, (∀ b bp x12 x13 x14 x15, CS t b bp x12 x13 x14 x15 → CS u b bp x12 x13 x14 x15) → u.df = t.df →
      u.regs.rsp = t.regs.rsp → u.regs.rax = t.regs.rax → u.regs.rdi = t.regs.rdi → u.regs.rdx = t.regs.rdx → u.regs.rcx = t.regs.rcx → u.regs.r8 = t.regs.r8 → u.regs.r9 = t.regs.r9 →
      u.regs.rsi.toBitVec = (pcAt (Headers (Helpers ext)) 795).toBitVec + 0x50ee#64 → u.dmem = t.dmem → Runs (Headers (Helpers ext)) u (pcAt (Headers (Helpers ext)) 795) post) :
    Runs (Headers (Helpers ext)) t (pcAt (Headers (Helpers ext)) 794) post := by
  sym =>
  kstep 1
  tactic =>
  refine load_rsi (t := t) fun v g1 g2 g3 krax krdi krdx krcx kr8 kr9 g4 g5 => hk v g1 g2 g3 krax krdi krdx krcx kr8 kr9 ?_ g5
  rw [g4]
  simp; try bv_omega

theorem hd_795 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers ext))] (t : MachineData)
    (S b bp x12 x13 x14 x15 vrax___0x30 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Word vrax___0x30 (t.regs.rax.toBitVec + 0x30#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))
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
      (u.dmem =⋆ Word ((pcAt (Headers (Helpers ext)) 796).toBitVec) (S - 8#64) ⋆ (Word vrax___0x30 (t.regs.rax.toBitVec + 0x30#64) ⋆ (M))) →
      Runs (Headers (Helpers ext)) u (Int64.ofBitVec vrax___0x30) post) :
    Runs (Headers (Helpers ext)) t (pcAt (Headers (Helpers ext)) 795) post := by
  have h1 := mem_perm (Q := Word vrax___0x30 (t.regs.rax.toBitVec + 0x30#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))) hm (by ac_rfl)
  obtain ⟨bs2, hb2, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Word vrax___0x30 (t.regs.rax.toBitVec + 0x30#64) ⋆ (M))) hm (by ac_rfl))
  have h2 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb2⟩ ((pcAt (Headers (Helpers ext)) 796).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers (Helpers ext)) 796).toBitVec) (S - 8#64) ⋆ (Word vrax___0x30 (t.regs.rax.toBitVec + 0x30#64) ⋆ (M)) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h1
  case h_len => exact Int.toBytes_length 8 _
  kstep 0
  kstep 0
  tactic =>
  rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl vrax___0x30]
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_796 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers ext))] (t : MachineData)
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
      if t.regs.rax.toBitVec = 0#64 then Runs (Headers (Helpers ext)) u (pcAt (Headers (Helpers ext)) 803) post else Runs (Headers (Helpers ext)) u (pcAt (Headers (Helpers ext)) 798) post) :
    Runs (Headers (Helpers ext)) t (pcAt (Headers (Helpers ext)) 796) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  tactic =>
  refine all_ite (fun hc => ?_) (fun hc => ?_)
  · simp (config := { zetaDelta := true }) [wrap, rt] at hc
    refine (ite_eq_left (by simpa using hc)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)
  · simp (config := { zetaDelta := true }) [wrap, rt] at hc
    refine (ite_eq_right (by simpa using hc)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_798 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers ext))] (t : MachineData)
    (S b bp x12 x13 x14 x15 vb vvb___0x70 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Word vb b ⋆ (Word vvb___0x70 (vb + 0x70#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = vb →
      u.regs.rdi.toBitVec = b →
      u.regs.rsi.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdx.toBitVec = bp →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers (Helpers ext)) 803).toBitVec) (S - 8#64) ⋆ (Word vb b ⋆ (Word vvb___0x70 (vb + 0x70#64) ⋆ (M)))) →
      Runs (Headers (Helpers ext)) u (Int64.ofBitVec vvb___0x70) post) :
    Runs (Headers (Helpers ext)) t (pcAt (Headers (Helpers ext)) 798) post := by
  have h1 := mem_perm (Q := Word vb b ⋆ (Word vvb___0x70 (vb + 0x70#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))) hm (by ac_rfl)
  have h2 := mem_perm (Q := Word vvb___0x70 (vb + 0x70#64) ⋆ (Word vb b ⋆ (Owned 8 (S - 8#64) ⋆ (M)))) hm (by ac_rfl)
  obtain ⟨bs3, hb3, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Word vb b ⋆ (Word vvb___0x70 (vb + 0x70#64) ⋆ (M)))) hm (by ac_rfl))
  have h3 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb3⟩ ((pcAt (Headers (Helpers ext)) 803).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers (Helpers ext)) 803).toBitVec) (S - 8#64) ⋆ (Word vb b ⋆ (Word vvb___0x70 (vb + 0x70#64) ⋆ (M))) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h1
  case h_len => exact Int.toBytes_length 8 _
  kstep 3
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h2
  case h_len => exact Int.toBytes_length 8 _
  kstep 0
  kstep 0
  tactic =>
  rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl vvb___0x70]
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_803 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers ext))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (ra : Int64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hr12 : t.regs.r12.toBitVec = x12) (hr13 : t.regs.r13.toBitVec = x13) (hr14 : t.regs.r14.toBitVec = x14) (hr15 : t.regs.r15.toBitVec = x15)
    (hm : t.dmem =⋆ Word b (S + 0x8#64) ⋆ (Word bp (S + 0x10#64) ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (M))))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 → u.df = t.df → u.regs.rsp.toBitVec = S + 0x20#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec → u.dmem = t.dmem → post ⟨u, ra⟩) :
    Runs (Headers (Helpers ext)) t (pcAt (Headers (Helpers ext)) 803) post := by
  have h0 := mem_perm (Q := Word b (S + 0x8#64) ⋆ (Word bp (S + 0x10#64) ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (M)))) hm (by ac_rfl)
  have h1 := mem_perm (Q := Word bp (S + 0x10#64) ⋆ (Word b (S + 0x8#64) ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (M)))) hm (by ac_rfl)
  have h2 := mem_perm (Q := Word ra.toBitVec (S + 0x18#64) ⋆ (Word b (S + 0x8#64) ⋆ (Word bp (S + 0x10#64) ⋆ (M)))) hm (by ac_rfl)
  subst hs
  sym =>
  kstep 2
  case h_mem => tactic => simp (config := { zetaDelta := true }) [psteps, wrap, rt]; exact h0
  case h_len => exact Int.toBytes_length 8 _
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [psteps, wrap, rt]; exact h1
  case h_len => exact Int.toBytes_length 8 _
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [psteps, wrap, rt]; exact h2
  case h_len => exact Int.toBytes_length 8 _
  kstep 0
  tactic =>
  rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl ra.toBitVec, Int64.ofBitVec_toBitVec]
  refine .done _ (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ rfl)
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [psteps, wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [psteps, wrap, rt]; done) | (simp (config := { zetaDelta := true }) [psteps, wrap, rt]; bv_omega)

theorem hd_808 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers ext))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S + 0x28#64) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (M)))))
    (hk : ∀ u : MachineData, CS u b t.regs.rsi.toBitVec x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = t.regs.rdi.toBitVec →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word b (S + 0x8#64) ⋆ (Word bp (S + 0x10#64) ⋆ (Word x12 (S + 0x18#64) ⋆ (Word x13 (S + 0x20#64) ⋆ (M))))) →
      if t.regs.rsi.toBitVec = 0#64 then Runs (Headers (Helpers ext)) u (pcAt (Headers (Helpers ext)) 864) post else Runs (Headers (Helpers ext)) u (pcAt (Headers (Helpers ext)) 817) post) :
    Runs (Headers (Helpers ext)) t (pcAt (Headers (Helpers ext)) 808) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (M))))) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ (x13).toInt
  replace hm : _ =⋆ Word x13 (S + 0x20#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (M)))) := hm
  obtain ⟨bs2, hb2, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x18#64) ⋆ (Word x13 (S + 0x20#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (M))))) hm (by ac_rfl))
  have h2 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb2⟩ (x12).toInt
  replace hm : _ =⋆ Word x12 (S + 0x18#64) ⋆ (Word x13 (S + 0x20#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (M)))) := hm
  obtain ⟨bs3, hb3, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x10#64) ⋆ (Word x12 (S + 0x18#64) ⋆ (Word x13 (S + 0x20#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (M))))) hm (by ac_rfl))
  have h3 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb3⟩ (bp).toInt
  replace hm : _ =⋆ Word bp (S + 0x10#64) ⋆ (Word x12 (S + 0x18#64) ⋆ (Word x13 (S + 0x20#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (M)))) := hm
  obtain ⟨bs4, hb4, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x8#64) ⋆ (Word bp (S + 0x10#64) ⋆ (Word x12 (S + 0x18#64) ⋆ (Word x13 (S + 0x20#64) ⋆ (M))))) hm (by ac_rfl))
  have h4 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb4⟩ (b).toInt
  replace hm : _ =⋆ Word b (S + 0x8#64) ⋆ (Word bp (S + 0x10#64) ⋆ (Word x12 (S + 0x18#64) ⋆ (Word x13 (S + 0x20#64) ⋆ (M)))) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hs, wrap, rt, qsteps]; exact h1
  case h_len => exact hb1
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hs, wrap, rt, qsteps]; exact h2
  case h_len => exact hb2
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hs, wrap, rt, qsteps]; exact h3
  case h_len => exact hb3
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hs, wrap, rt, qsteps]; exact h4
  case h_len => exact hb4
  kstep 4
  tactic =>
  refine all_ite (fun hc => ?_) (fun hc => ?_)
  · simp (config := { zetaDelta := true }) [hs, wrap, rt, qsteps] at hc
    refine (ite_eq_left (by simpa using hc)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [hs, wrap, rt, qsteps]; done) | (simpa (config := { zetaDelta := true }) [hs, wrap, rt, qsteps] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [hs, wrap, rt, qsteps]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [hs, wrap, rt, qsteps]; omega) | (simp (config := { zetaDelta := true }) [hs, wrap, rt, qsteps]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)
  · simp (config := { zetaDelta := true }) [hs, wrap, rt, qsteps] at hc
    refine (ite_eq_right (by simpa using hc)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [hs, wrap, rt, qsteps]; done) | (simpa (config := { zetaDelta := true }) [hs, wrap, rt, qsteps] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [hs, wrap, rt, qsteps]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [hs, wrap, rt, qsteps]; omega) | (simp (config := { zetaDelta := true }) [hs, wrap, rt, qsteps]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_817 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers ext))] (t : MachineData)
    (S b bp x12 x13 x14 x15 vrdi vvrdi___0x720 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Word vrdi t.regs.rdi.toBitVec ⋆ (Word vvrdi___0x720 (vrdi + 0x720#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))))
    (hk : ∀ u : MachineData, CS u t.regs.rdi.toBitVec bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = vrdi →
      u.regs.rdi.toBitVec = t.regs.rdi.toBitVec →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers (Helpers ext)) 820).toBitVec) (S - 8#64) ⋆ (Word vrdi t.regs.rdi.toBitVec ⋆ (Word vvrdi___0x720 (vrdi + 0x720#64) ⋆ (M)))) →
      Runs (Headers (Helpers ext)) u (Int64.ofBitVec vvrdi___0x720) post) :
    Runs (Headers (Helpers ext)) t (pcAt (Headers (Helpers ext)) 817) post := by
  have h1 := mem_perm (Q := Word vrdi t.regs.rdi.toBitVec ⋆ (Word vvrdi___0x720 (vrdi + 0x720#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))) hm (by ac_rfl)
  have h2 := mem_perm (Q := Word vvrdi___0x720 (vrdi + 0x720#64) ⋆ (Word vrdi t.regs.rdi.toBitVec ⋆ (Owned 8 (S - 8#64) ⋆ (M)))) hm (by ac_rfl)
  obtain ⟨bs3, hb3, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Word vrdi t.regs.rdi.toBitVec ⋆ (Word vvrdi___0x720 (vrdi + 0x720#64) ⋆ (M)))) hm (by ac_rfl))
  have h3 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb3⟩ ((pcAt (Headers (Helpers ext)) 820).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers (Helpers ext)) 820).toBitVec) (S - 8#64) ⋆ (Word vrdi t.regs.rdi.toBitVec ⋆ (Word vvrdi___0x720 (vrdi + 0x720#64) ⋆ (M))) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h1
  case h_len => exact Int.toBytes_length 8 _
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h2
  case h_len => exact Int.toBytes_length 8 _
  kstep 0
  kstep 0
  tactic =>
  rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl vvrdi___0x720]
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_820 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers ext))] (t : MachineData)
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
      if t.regs.rax.toBitVec.setWidth 8 = 0#8 then Runs (Headers (Helpers ext)) u (pcAt (Headers (Helpers ext)) 822) post else Runs (Headers (Helpers ext)) u (pcAt (Headers (Helpers ext)) 867) post) :
    Runs (Headers (Helpers ext)) t (pcAt (Headers (Helpers ext)) 820) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  tactic =>
  have hr : BitVec.ofNat 8 t.regs.rax.toNat = t.regs.rax.toBitVec.setWidth 8 := by
    apply BitVec.eq_of_toNat_eq; simp
  refine all_ite (fun hc => ?_) (fun hc => ?_)
  · simp (config := { zetaDelta := true }) [hr] at hc
    refine (ite_eq_right (by simpa [hr] using hc)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)
  · simp (config := { zetaDelta := true }) [hr] at hc
    refine (ite_eq_left (by simpa [hr] using hc)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_822 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers ext))] (t : MachineData)
    (S b bp x12 x13 x14 x15 vb vvb___0x548 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Word vb b ⋆ (Word vvb___0x548 (vb + 0x548#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = vb →
      u.regs.rdi.toBitVec = b →
      u.regs.rsi.toBitVec = bp →
      u.regs.rdx.toBitVec = 0x0#64 →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers (Helpers ext)) 827).toBitVec) (S - 8#64) ⋆ (Word vb b ⋆ (Word vvb___0x548 (vb + 0x548#64) ⋆ (M)))) →
      Runs (Headers (Helpers ext)) u (Int64.ofBitVec vvb___0x548) post) :
    Runs (Headers (Helpers ext)) t (pcAt (Headers (Helpers ext)) 822) post := by
  have h1 := mem_perm (Q := Word vb b ⋆ (Word vvb___0x548 (vb + 0x548#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))) hm (by ac_rfl)
  have h2 := mem_perm (Q := Word vvb___0x548 (vb + 0x548#64) ⋆ (Word vb b ⋆ (Owned 8 (S - 8#64) ⋆ (M)))) hm (by ac_rfl)
  obtain ⟨bs3, hb3, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Word vb b ⋆ (Word vvb___0x548 (vb + 0x548#64) ⋆ (M)))) hm (by ac_rfl))
  have h3 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb3⟩ ((pcAt (Headers (Helpers ext)) 827).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers (Helpers ext)) 827).toBitVec) (S - 8#64) ⋆ (Word vb b ⋆ (Word vvb___0x548 (vb + 0x548#64) ⋆ (M))) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h1
  case h_len => exact Int.toBytes_length 8 _
  kstep 4
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h2
  case h_len => exact Int.toBytes_length 8 _
  kstep 0
  kstep 0
  tactic =>
  rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl vvb___0x548]
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_827 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers ext))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ M)
    (hk : ∀ u : MachineData, CS u b bp t.regs.rax.toBitVec x13 x14 x15 →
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
      if t.regs.rax.toBitVec = 0#64 then Runs (Headers (Helpers ext)) u (pcAt (Headers (Helpers ext)) 848) post else Runs (Headers (Helpers ext)) u (pcAt (Headers (Helpers ext)) 830) post) :
    Runs (Headers (Helpers ext)) t (pcAt (Headers (Helpers ext)) 827) post := by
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

theorem hd_830 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers ext))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = t.regs.rax.toBitVec →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers (Helpers ext)) 832).toBitVec) (S - 8#64) ⋆ (M)) →
      Runs (Headers (Helpers ext)) u (entry (Headers (Helpers ext)) "strdup") post) :
    Runs (Headers (Helpers ext)) t (pcAt (Headers (Helpers ext)) 830) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Headers (Helpers ext)) 832).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers (Helpers ext)) 832).toBitVec) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_832 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers ext))] (t : MachineData)
    (S b bp x12 x13 x14 x15 vb vvb___0x550 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Word vb b ⋆ (Word vvb___0x550 (vb + 0x550#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))))
    (hk : ∀ u : MachineData, CS u b bp x12 t.regs.rax.toBitVec x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = vb →
      u.regs.rdi.toBitVec = b →
      u.regs.rsi.toBitVec = bp →
      u.regs.rdx.toBitVec = x12 →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers (Helpers ext)) 838).toBitVec) (S - 8#64) ⋆ (Word vb b ⋆ (Word vvb___0x550 (vb + 0x550#64) ⋆ (M)))) →
      Runs (Headers (Helpers ext)) u (Int64.ofBitVec vvb___0x550) post) :
    Runs (Headers (Helpers ext)) t (pcAt (Headers (Helpers ext)) 832) post := by
  have h1 := mem_perm (Q := Word vb b ⋆ (Word vvb___0x550 (vb + 0x550#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))) hm (by ac_rfl)
  have h2 := mem_perm (Q := Word vvb___0x550 (vb + 0x550#64) ⋆ (Word vb b ⋆ (Owned 8 (S - 8#64) ⋆ (M)))) hm (by ac_rfl)
  obtain ⟨bs3, hb3, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Word vb b ⋆ (Word vvb___0x550 (vb + 0x550#64) ⋆ (M)))) hm (by ac_rfl))
  have h3 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb3⟩ ((pcAt (Headers (Helpers ext)) 838).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers (Helpers ext)) 838).toBitVec) (S - 8#64) ⋆ (Word vb b ⋆ (Word vvb___0x550 (vb + 0x550#64) ⋆ (M))) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h1
  case h_len => exact Int.toBytes_length 8 _
  kstep 4
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h2
  case h_len => exact Int.toBytes_length 8 _
  kstep 0
  kstep 0
  tactic =>
  rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl vvb___0x550]
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_838 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers ext))] (t : MachineData)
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
      if x13 = 0#64 then Runs (Headers (Helpers ext)) u (pcAt (Headers (Helpers ext)) 859) post else Runs (Headers (Helpers ext)) u (pcAt (Headers (Helpers ext)) 840) post) :
    Runs (Headers (Helpers ext)) t (pcAt (Headers (Helpers ext)) 838) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  tactic =>
  refine all_ite (fun hc => ?_) (fun hc => ?_)
  · simp (config := { zetaDelta := true }) [wrap, rt] at hc
    refine (ite_eq_left (by simpa using hc)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)
  · simp (config := { zetaDelta := true }) [wrap, rt] at hc
    refine (ite_eq_right (by simpa using hc)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_840 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers ext))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ M)
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S →
      u.regs.rax.toBitVec = x13 →
      u.regs.rdi.toBitVec = t.regs.rdi.toBitVec →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ M) →
      Runs (Headers (Helpers ext)) u (pcAt (Headers (Helpers ext)) 842) post) :
    Runs (Headers (Helpers ext)) t (pcAt (Headers (Helpers ext)) 840) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_842 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers ext))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (ra : Int64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hr14 : t.regs.r14.toBitVec = x14) (hr15 : t.regs.r15.toBitVec = x15)
    (hm : t.dmem =⋆ Word b (S + 0x8#64) ⋆ (Word bp (S + 0x10#64) ⋆ (Word x12 (S + 0x18#64) ⋆ (Word x13 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (M))))))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 → u.df = t.df → u.regs.rsp.toBitVec = S + 0x30#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec → u.dmem = t.dmem → post ⟨u, ra⟩) :
    Runs (Headers (Helpers ext)) t (pcAt (Headers (Helpers ext)) 842) post := by
  have h0 := mem_perm (Q := Word b (S + 0x8#64) ⋆ (Word bp (S + 0x10#64) ⋆ (Word x12 (S + 0x18#64) ⋆ (Word x13 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (M)))))) hm (by ac_rfl)
  have h1 := mem_perm (Q := Word bp (S + 0x10#64) ⋆ (Word b (S + 0x8#64) ⋆ (Word x12 (S + 0x18#64) ⋆ (Word x13 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (M)))))) hm (by ac_rfl)
  have h2 := mem_perm (Q := Word x12 (S + 0x18#64) ⋆ (Word b (S + 0x8#64) ⋆ (Word bp (S + 0x10#64) ⋆ (Word x13 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (M)))))) hm (by ac_rfl)
  have h3 := mem_perm (Q := Word x13 (S + 0x20#64) ⋆ (Word b (S + 0x8#64) ⋆ (Word bp (S + 0x10#64) ⋆ (Word x12 (S + 0x18#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (M)))))) hm (by ac_rfl)
  have h4 := mem_perm (Q := Word ra.toBitVec (S + 0x28#64) ⋆ (Word b (S + 0x8#64) ⋆ (Word bp (S + 0x10#64) ⋆ (Word x12 (S + 0x18#64) ⋆ (Word x13 (S + 0x20#64) ⋆ (M)))))) hm (by ac_rfl)
  subst hs
  sym =>
  kstep 2
  case h_mem => tactic => simp (config := { zetaDelta := true }) [qsteps, wrap, rt]; exact h0
  case h_len => exact Int.toBytes_length 8 _
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [qsteps, wrap, rt]; exact h1
  case h_len => exact Int.toBytes_length 8 _
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [qsteps, wrap, rt]; exact h2
  case h_len => exact Int.toBytes_length 8 _
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [qsteps, wrap, rt]; exact h3
  case h_len => exact Int.toBytes_length 8 _
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [qsteps, wrap, rt]; exact h4
  case h_len => exact Int.toBytes_length 8 _
  kstep 0
  tactic =>
  rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl ra.toBitVec, Int64.ofBitVec_toBitVec]
  refine .done _ (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ rfl)
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [qsteps, wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [qsteps, wrap, rt]; done) | (simp (config := { zetaDelta := true }) [qsteps, wrap, rt]; bv_omega)

theorem hd_848 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers ext))] (t : MachineData)
    (S b bp x12 x13 x14 x15 vb vvb___0x720 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Word vb b ⋆ (Word vvb___0x720 (vb + 0x720#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = vb →
      u.regs.rdi.toBitVec = b →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers (Helpers ext)) 852).toBitVec) (S - 8#64) ⋆ (Word vb b ⋆ (Word vvb___0x720 (vb + 0x720#64) ⋆ (M)))) →
      Runs (Headers (Helpers ext)) u (Int64.ofBitVec vvb___0x720) post) :
    Runs (Headers (Helpers ext)) t (pcAt (Headers (Helpers ext)) 848) post := by
  have h1 := mem_perm (Q := Word vb b ⋆ (Word vvb___0x720 (vb + 0x720#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))) hm (by ac_rfl)
  have h2 := mem_perm (Q := Word vvb___0x720 (vb + 0x720#64) ⋆ (Word vb b ⋆ (Owned 8 (S - 8#64) ⋆ (M)))) hm (by ac_rfl)
  obtain ⟨bs3, hb3, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Word vb b ⋆ (Word vvb___0x720 (vb + 0x720#64) ⋆ (M)))) hm (by ac_rfl))
  have h3 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb3⟩ ((pcAt (Headers (Helpers ext)) 852).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers (Helpers ext)) 852).toBitVec) (S - 8#64) ⋆ (Word vb b ⋆ (Word vvb___0x720 (vb + 0x720#64) ⋆ (M))) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h1
  case h_len => exact Int.toBytes_length 8 _
  kstep 2
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h2
  case h_len => exact Int.toBytes_length 8 _
  kstep 0
  kstep 0
  tactic =>
  rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl vvb___0x720]
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_852 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers ext))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ M)
    (hk : ∀ u : MachineData, CS u b bp x12 x12 x14 x15 →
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
      if t.regs.rax.toBitVec.setWidth 8 = 0#8 then Runs (Headers (Helpers ext)) u (pcAt (Headers (Helpers ext)) 855) post else Runs (Headers (Helpers ext)) u (pcAt (Headers (Helpers ext)) 840) post) :
    Runs (Headers (Helpers ext)) t (pcAt (Headers (Helpers ext)) 852) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 3
  tactic =>
  have hr : BitVec.ofNat 8 t.regs.rax.toNat = t.regs.rax.toBitVec.setWidth 8 := by
    apply BitVec.eq_of_toNat_eq; simp
  refine all_ite (fun hc => ?_) (fun hc => ?_)
  · simp (config := { zetaDelta := true }) [hr] at hc
    refine (ite_eq_right (by simpa [hr] using hc)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)
  · simp (config := { zetaDelta := true }) [hr] at hc
    refine (ite_eq_left (by simpa [hr] using hc)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_855 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers ext))] (t : MachineData)
    (post : MachineState → Prop)
    (hk : ∀ u : MachineData, (∀ b bp x12 x13 x14 x15, CS t b bp x12 x13 x14 x15 → CS u b bp x12 x13 x14 x15) → u.df = t.df →
      u.regs.rsp = t.regs.rsp → u.regs.rax = t.regs.rax → u.regs.rdi = t.regs.rdi → u.regs.rdx = t.regs.rdx → u.regs.rcx = t.regs.rcx → u.regs.r8 = t.regs.r8 → u.regs.r9 = t.regs.r9 →
      u.regs.rsi.toBitVec = (pcAt (Headers (Helpers ext)) 856).toBitVec + 0x5054#64 → u.dmem = t.dmem → Runs (Headers (Helpers ext)) u (pcAt (Headers (Helpers ext)) 856) post) :
    Runs (Headers (Helpers ext)) t (pcAt (Headers (Helpers ext)) 855) post := by
  sym =>
  kstep 1
  tactic =>
  refine load_rsi (t := t) fun v g1 g2 g3 krax krdi krdx krcx kr8 kr9 g4 g5 => hk v g1 g2 g3 krax krdi krdx krcx kr8 kr9 ?_ g5
  rw [g4]
  simp; try bv_omega

set_option maxRecDepth 8000 in
theorem hd_856 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers ext))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = b →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers (Helpers ext)) 858).toBitVec) (S - 8#64) ⋆ (M)) →
      Runs (Headers (Helpers ext)) u (pcAt (Headers (Helpers ext)) 787) post) :
    Runs (Headers (Helpers ext)) t (pcAt (Headers (Helpers ext)) 856) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Headers (Helpers ext)) 858).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers (Helpers ext)) 858).toBitVec) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_858 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers ext))] (t : MachineData)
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
      Runs (Headers (Helpers ext)) u (pcAt (Headers (Helpers ext)) 840) post) :
    Runs (Headers (Helpers ext)) t (pcAt (Headers (Helpers ext)) 858) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_859 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers ext))] (t : MachineData)
    (post : MachineState → Prop)
    (hk : ∀ u : MachineData, (∀ b bp x12 x13 x14 x15, CS t b bp x12 x13 x14 x15 → CS u b bp x12 x13 x14 x15) → u.df = t.df →
      u.regs.rsp = t.regs.rsp → u.regs.rax = t.regs.rax → u.regs.rdi = t.regs.rdi → u.regs.rdx = t.regs.rdx → u.regs.rcx = t.regs.rcx → u.regs.r8 = t.regs.r8 → u.regs.r9 = t.regs.r9 →
      u.regs.rsi.toBitVec = (pcAt (Headers (Helpers ext)) 861).toBitVec + 0x5043#64 → u.dmem = t.dmem → Runs (Headers (Helpers ext)) u (pcAt (Headers (Helpers ext)) 861) post) :
    Runs (Headers (Helpers ext)) t (pcAt (Headers (Helpers ext)) 859) post := by
  sym =>
  kstep 1
  tactic =>
  refine load_rsi (t := t) fun v g1 g2 g3 krax krdi krdx krcx kr8 kr9 g4 g5 => hk v g1 g2 g3 krax krdi krdx krcx kr8 kr9 ?_ g5
  rw [g4]
  simp; try bv_omega

set_option maxRecDepth 8000 in
theorem hd_861 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers ext))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = b →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers (Helpers ext)) 863).toBitVec) (S - 8#64) ⋆ (M)) →
      Runs (Headers (Helpers ext)) u (pcAt (Headers (Helpers ext)) 787) post) :
    Runs (Headers (Helpers ext)) t (pcAt (Headers (Helpers ext)) 861) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Headers (Helpers ext)) 863).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers (Helpers ext)) 863).toBitVec) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_863 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers ext))] (t : MachineData)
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
      Runs (Headers (Helpers ext)) u (pcAt (Headers (Helpers ext)) 840) post) :
    Runs (Headers (Helpers ext)) t (pcAt (Headers (Helpers ext)) 863) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_864 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers ext))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ M)
    (hk : ∀ u : MachineData, CS u b bp x12 t.regs.rsi.toBitVec x14 x15 →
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
      Runs (Headers (Helpers ext)) u (pcAt (Headers (Helpers ext)) 840) post) :
    Runs (Headers (Helpers ext)) t (pcAt (Headers (Helpers ext)) 864) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_867 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers ext))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ M)
    (hk : ∀ u : MachineData, CS u b bp x12 0x0#64 x14 x15 →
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
      Runs (Headers (Helpers ext)) u (pcAt (Headers (Helpers ext)) 840) post) :
    Runs (Headers (Helpers ext)) t (pcAt (Headers (Helpers ext)) 867) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_870 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers ext))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S + 0x18#64) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (M)))
    (hk : ∀ u : MachineData, CS u t.regs.rsi.toBitVec t.regs.rdi.toBitVec x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = t.regs.rdi.toBitVec →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word b (S + 0x8#64) ⋆ (Word bp (S + 0x10#64) ⋆ (M))) →
      if t.regs.rsi.toBitVec = 0#64 then Runs (Headers (Helpers ext)) u (pcAt (Headers (Helpers ext)) 886) post else Runs (Headers (Helpers ext)) u (pcAt (Headers (Helpers ext)) 878) post) :
    Runs (Headers (Helpers ext)) t (pcAt (Headers (Helpers ext)) 870) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (M))) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ (bp).toInt
  replace hm : _ =⋆ Word bp (S + 0x10#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (M)) := hm
  obtain ⟨bs2, hb2, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x8#64) ⋆ (Word bp (S + 0x10#64) ⋆ (M))) hm (by ac_rfl))
  have h2 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb2⟩ (b).toInt
  replace hm : _ =⋆ Word b (S + 0x8#64) ⋆ (Word bp (S + 0x10#64) ⋆ (M)) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hs, wrap, rt, psteps]; exact h1
  case h_len => exact hb1
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hs, wrap, rt, psteps]; exact h2
  case h_len => exact hb2
  kstep 5
  tactic =>
  refine all_ite (fun hc => ?_) (fun hc => ?_)
  · simp (config := { zetaDelta := true }) [hs, wrap, rt, psteps] at hc
    refine (ite_eq_left (by simpa using hc)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [hs, wrap, rt, psteps]; done) | (simpa (config := { zetaDelta := true }) [hs, wrap, rt, psteps] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [hs, wrap, rt, psteps]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [hs, wrap, rt, psteps]; omega) | (simp (config := { zetaDelta := true }) [hs, wrap, rt, psteps]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)
  · simp (config := { zetaDelta := true }) [hs, wrap, rt, psteps] at hc
    refine (ite_eq_right (by simpa using hc)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [hs, wrap, rt, psteps]; done) | (simpa (config := { zetaDelta := true }) [hs, wrap, rt, psteps] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [hs, wrap, rt, psteps]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [hs, wrap, rt, psteps]; omega) | (simp (config := { zetaDelta := true }) [hs, wrap, rt, psteps]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

set_option maxRecDepth 8000 in
theorem hd_878 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers ext))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = bp →
      u.regs.rsi.toBitVec = b →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers (Helpers ext)) 882).toBitVec) (S - 8#64) ⋆ (M)) →
      Runs (Headers (Helpers ext)) u (pcAt (Headers (Helpers ext)) 808) post) :
    Runs (Headers (Helpers ext)) t (pcAt (Headers (Helpers ext)) 878) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Headers (Helpers ext)) 882).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers (Helpers ext)) 882).toBitVec) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 3
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_882 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers ext))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (ra : Int64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hr12 : t.regs.r12.toBitVec = x12) (hr13 : t.regs.r13.toBitVec = x13) (hr14 : t.regs.r14.toBitVec = x14) (hr15 : t.regs.r15.toBitVec = x15)
    (hm : t.dmem =⋆ Word b (S + 0x8#64) ⋆ (Word bp (S + 0x10#64) ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (M))))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 → u.df = t.df → u.regs.rsp.toBitVec = S + 0x20#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec → u.dmem = t.dmem → post ⟨u, ra⟩) :
    Runs (Headers (Helpers ext)) t (pcAt (Headers (Helpers ext)) 882) post := by
  have h0 := mem_perm (Q := Word b (S + 0x8#64) ⋆ (Word bp (S + 0x10#64) ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (M)))) hm (by ac_rfl)
  have h1 := mem_perm (Q := Word bp (S + 0x10#64) ⋆ (Word b (S + 0x8#64) ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (M)))) hm (by ac_rfl)
  have h2 := mem_perm (Q := Word ra.toBitVec (S + 0x18#64) ⋆ (Word b (S + 0x8#64) ⋆ (Word bp (S + 0x10#64) ⋆ (M)))) hm (by ac_rfl)
  subst hs
  sym =>
  kstep 2
  case h_mem => tactic => simp (config := { zetaDelta := true }) [psteps, wrap, rt]; exact h0
  case h_len => exact Int.toBytes_length 8 _
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [psteps, wrap, rt]; exact h1
  case h_len => exact Int.toBytes_length 8 _
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [psteps, wrap, rt]; exact h2
  case h_len => exact Int.toBytes_length 8 _
  kstep 0
  tactic =>
  rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl ra.toBitVec, Int64.ofBitVec_toBitVec]
  refine .done _ (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ rfl)
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [psteps, wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [psteps, wrap, rt]; done) | (simp (config := { zetaDelta := true }) [psteps, wrap, rt]; bv_omega)

theorem hd_886 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers ext))] (t : MachineData)
    (S b bp x12 x13 x14 x15 vrdi vvrdi___0x720 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Word vrdi t.regs.rdi.toBitVec ⋆ (Word vvrdi___0x720 (vrdi + 0x720#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = vrdi →
      u.regs.rdi.toBitVec = t.regs.rdi.toBitVec →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers (Helpers ext)) 889).toBitVec) (S - 8#64) ⋆ (Word vrdi t.regs.rdi.toBitVec ⋆ (Word vvrdi___0x720 (vrdi + 0x720#64) ⋆ (M)))) →
      Runs (Headers (Helpers ext)) u (Int64.ofBitVec vvrdi___0x720) post) :
    Runs (Headers (Helpers ext)) t (pcAt (Headers (Helpers ext)) 886) post := by
  have h1 := mem_perm (Q := Word vrdi t.regs.rdi.toBitVec ⋆ (Word vvrdi___0x720 (vrdi + 0x720#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))) hm (by ac_rfl)
  have h2 := mem_perm (Q := Word vvrdi___0x720 (vrdi + 0x720#64) ⋆ (Word vrdi t.regs.rdi.toBitVec ⋆ (Owned 8 (S - 8#64) ⋆ (M)))) hm (by ac_rfl)
  obtain ⟨bs3, hb3, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Word vrdi t.regs.rdi.toBitVec ⋆ (Word vvrdi___0x720 (vrdi + 0x720#64) ⋆ (M)))) hm (by ac_rfl))
  have h3 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb3⟩ ((pcAt (Headers (Helpers ext)) 889).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers (Helpers ext)) 889).toBitVec) (S - 8#64) ⋆ (Word vrdi t.regs.rdi.toBitVec ⋆ (Word vvrdi___0x720 (vrdi + 0x720#64) ⋆ (M))) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h1
  case h_len => exact Int.toBytes_length 8 _
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h2
  case h_len => exact Int.toBytes_length 8 _
  kstep 0
  kstep 0
  tactic =>
  rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl vvrdi___0x720]
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_889 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers ext))] (t : MachineData)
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
      if t.regs.rax.toBitVec.setWidth 8 = 0#8 then Runs (Headers (Helpers ext)) u (pcAt (Headers (Helpers ext)) 891) post else Runs (Headers (Helpers ext)) u (pcAt (Headers (Helpers ext)) 878) post) :
    Runs (Headers (Helpers ext)) t (pcAt (Headers (Helpers ext)) 889) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  tactic =>
  have hr : BitVec.ofNat 8 t.regs.rax.toNat = t.regs.rax.toBitVec.setWidth 8 := by
    apply BitVec.eq_of_toNat_eq; simp
  refine all_ite (fun hc => ?_) (fun hc => ?_)
  · simp (config := { zetaDelta := true }) [hr] at hc
    refine (ite_eq_right (by simpa [hr] using hc)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)
  · simp (config := { zetaDelta := true }) [hr] at hc
    refine (ite_eq_left (by simpa [hr] using hc)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_891 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers ext))] (t : MachineData)
    (post : MachineState → Prop)
    (hk : ∀ u : MachineData, (∀ b bp x12 x13 x14 x15, CS t b bp x12 x13 x14 x15 → CS u b bp x12 x13 x14 x15) → u.df = t.df →
      u.regs.rsp = t.regs.rsp → u.regs.rax = t.regs.rax → u.regs.rdi = t.regs.rdi → u.regs.rdx = t.regs.rdx → u.regs.rcx = t.regs.rcx → u.regs.r8 = t.regs.r8 → u.regs.r9 = t.regs.r9 →
      u.regs.rsi.toBitVec = (pcAt (Headers (Helpers ext)) 892).toBitVec + 0x500c#64 → u.dmem = t.dmem → Runs (Headers (Helpers ext)) u (pcAt (Headers (Helpers ext)) 892) post) :
    Runs (Headers (Helpers ext)) t (pcAt (Headers (Helpers ext)) 891) post := by
  sym =>
  kstep 1
  tactic =>
  refine load_rsi (t := t) fun v g1 g2 g3 krax krdi krdx krcx kr8 kr9 g4 g5 => hk v g1 g2 g3 krax krdi krdx krcx kr8 kr9 ?_ g5
  rw [g4]
  simp; try bv_omega

set_option maxRecDepth 8000 in
theorem hd_892 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers ext))] (t : MachineData)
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
      (u.dmem =⋆ Word ((pcAt (Headers (Helpers ext)) 894).toBitVec) (S - 8#64) ⋆ (M)) →
      Runs (Headers (Helpers ext)) u (pcAt (Headers (Helpers ext)) 787) post) :
    Runs (Headers (Helpers ext)) t (pcAt (Headers (Helpers ext)) 892) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Headers (Helpers ext)) 894).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers (Helpers ext)) 894).toBitVec) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_894 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers ext))] (t : MachineData)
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
      Runs (Headers (Helpers ext)) u (pcAt (Headers (Helpers ext)) 878) post) :
    Runs (Headers (Helpers ext)) t (pcAt (Headers (Helpers ext)) 894) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_895 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers ext))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S + 0x18#64) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 S ⋆ (M))))
    (hk : ∀ u : MachineData, CS u b t.regs.rsi.toBitVec t.regs.rdi.toBitVec x13 x14 x15 → u.df = t.df →
      u.regs.rsp.toBitVec = S → u.regs.rcx = t.regs.rcx → u.regs.rdx = t.regs.rdx → u.regs.r8 = t.regs.r8 →
      (u.dmem =⋆ Word b S ⋆ (Word bp (S + 0x8#64) ⋆ (Word x12 (S + 0x10#64) ⋆ (M)))) →
      if t.regs.r8.toBitVec = 0#64 then Runs (Headers (Helpers ext)) u (pcAt (Headers (Helpers ext)) 919) post else Runs (Headers (Helpers ext)) u (pcAt (Headers (Helpers ext)) 903) post) :
    Runs (Headers (Helpers ext)) t (pcAt (Headers (Helpers ext)) 895) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim hm
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ (x12).toInt
  replace hm : _ =⋆ Word x12 (S + 0x10#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 S ⋆ (M))) := hm
  obtain ⟨bs2, hb2, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x8#64) ⋆ (Word x12 (S + 0x10#64) ⋆ (Owned 8 S ⋆ (M)))) hm (by ac_rfl))
  have h2 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb2⟩ (bp).toInt
  replace hm : _ =⋆ Word bp (S + 0x8#64) ⋆ (Word x12 (S + 0x10#64) ⋆ (Owned 8 S ⋆ (M))) := hm
  obtain ⟨bs3, hb3, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 S ⋆ (Word bp (S + 0x8#64) ⋆ (Word x12 (S + 0x10#64) ⋆ (M)))) hm (by ac_rfl))
  have h3 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb3⟩ (b).toInt
  replace hm : _ =⋆ Word b S ⋆ (Word bp (S + 0x8#64) ⋆ (Word x12 (S + 0x10#64) ⋆ (M))) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  have e0 : S + 0x8#64 - 8#64 = S := BitVec.add_sub_cancel _ _
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hs, psteps, wrap, rt]; exact h1
  case h_len => exact hb1
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hs, psteps, wrap, rt]; exact h2
  case h_len => exact hb2
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hs, psteps, e0, wrap, rt]; exact h3
  case h_len => exact hb3
  kstep 4
  tactic =>
  refine all_ite (fun hc => ?_) (fun hc => ?_)
  · refine (ite_eq_left (by simpa (config := { zetaDelta := true }) using hc)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ rfl rfl rfl ?_)
    all_goals first | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [hs, psteps, e0, wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [hs, psteps, e0, wrap, rt] using hm)
  · refine (ite_eq_right (by simpa (config := { zetaDelta := true }) using hc)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ rfl rfl rfl ?_)
    all_goals first | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [hs, psteps, e0, wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [hs, psteps, e0, wrap, rt] using hm)

/-- An empty endpoint counts as none. -/
theorem hd_903 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers ext))] (t : MachineData) (b bp x12 x13 x14 x15 : BitVec 64) (R : Mem 64 → Prop) (post : MachineState → Prop)
    (hcs : CS t b bp x12 x13 x14 x15) (hm : t.dmem =⋆ Eq (([0] : List UInt8).At t.regs.r8.toBitVec) ⋆ R)
    (hk : ∀ u : MachineData, CS u t.regs.r8.toBitVec bp x12 x13 x14 x15 → u.df = t.df → u.regs.rsp = t.regs.rsp →
      u.regs.rcx = t.regs.rcx → u.regs.rdx = t.regs.rdx → u.dmem = t.dmem → Runs (Headers (Helpers ext)) u (pcAt (Headers (Helpers ext)) 919) post) :
    Runs (Headers (Helpers ext)) t (pcAt (Headers (Helpers ext)) 903) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  sym =>
  kstep 2
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact hm
  case h_len => exact (rfl : ([0] : List UInt8).length = 1)
  kstep 1
  tactic =>
  refine all_ite (fun hc => ?_) (fun hc => ?_)
  · exact hk _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl
  · exfalso
    simp (config := { zetaDelta := true }) at hc
    exact hc (by decide)

theorem hd_919 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers ext))] (t : MachineData) (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15) (h0 : t.regs.rcx.toBitVec ≠ 0#64)
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 → u.df = t.df → u.regs.rsp.toBitVec = S →
      u.regs.r8.toBitVec = t.regs.rcx.toBitVec → u.regs.rcx.toBitVec = t.regs.rdx.toBitVec → u.dmem = t.dmem →
      Runs (Headers (Helpers ext)) u (pcAt (Headers (Helpers ext)) 924) post) :
    Runs (Headers (Helpers ext)) t (pcAt (Headers (Helpers ext)) 919) post := by
  sym =>
  kstep 4
  kstep 0
  tactic =>
  refine hk _ hcs rfl hs ?_ rfl rfl
  simp (config := { zetaDelta := true }) [h0]

theorem hd_924 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers ext))] (t : MachineData)
    (post : MachineState → Prop)
    (hk : ∀ u : MachineData, (∀ b bp x12 x13 x14 x15, CS t b bp x12 x13 x14 x15 → CS u b bp x12 x13 x14 x15) → u.df = t.df →
      u.regs.rsp = t.regs.rsp → u.regs.rax = t.regs.rax → u.regs.rdi = t.regs.rdi → u.regs.rsi = t.regs.rsi → u.regs.rcx = t.regs.rcx → u.regs.r8 = t.regs.r8 → u.regs.r9 = t.regs.r9 →
      u.regs.rdx.toBitVec = (pcAt (Headers (Helpers ext)) 925).toBitVec + 0x4fcd#64 → u.dmem = t.dmem → Runs (Headers (Helpers ext)) u (pcAt (Headers (Helpers ext)) 925) post) :
    Runs (Headers (Helpers ext)) t (pcAt (Headers (Helpers ext)) 924) post := by
  sym =>
  kstep 1
  tactic =>
  refine load_rdx (t := t) fun v g1 g2 g3 krax krdi krsi krcx kr8 kr9 g4 g5 => hk v g1 g2 g3 krax krdi krsi krcx kr8 kr9 ?_ g5
  rw [g4]
  simp; try bv_omega

theorem hd_925 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers ext))] (t : MachineData) (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15) (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 → u.df = t.df → u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rdi.toBitVec = x12 → u.regs.rsi.toBitVec = bp → u.regs.rax.toBitVec = 0#64 → u.regs.rdx = t.regs.rdx →
      u.regs.rcx = t.regs.rcx → u.regs.r8 = t.regs.r8 → u.regs.r9 = t.regs.r9 →
      (u.dmem =⋆ Word (pcAt (Headers (Helpers ext)) 929).toBitVec (S - 8#64) ⋆ (M)) → Runs (Headers (Helpers ext)) u (entry (Headers (Helpers ext)) "snprintf") post) :
    Runs (Headers (Helpers ext)) t (pcAt (Headers (Helpers ext)) 925) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim hm
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Headers (Helpers ext)) 929).toBitVec).toInt
  replace hm : _ =⋆ Word (pcAt (Headers (Helpers ext)) 929).toBitVec (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 4
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ rfl rfl rfl rfl ?_
  all_goals first | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm)

/-- The terminator goes in the last of the 256 bytes. -/
theorem hd_929 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers ext))] (t : MachineData) (S b x12 x13 x14 x15 : BitVec 64) (y : UInt8) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b 256#64 x12 x13 x14 x15) (hm : t.dmem =⋆ Eq ([y].At (x12 + 255#64)) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b 256#64 x12 x13 x14 x15 → u.df = t.df → u.regs.rsp.toBitVec = S →
      (u.dmem =⋆ Eq (([0] : List UInt8).At (x12 + 255#64)) ⋆ (M)) → Runs (Headers (Helpers ext)) u (pcAt (Headers (Helpers ext)) 931) post) :
    Runs (Headers (Helpers ext)) t (pcAt (Headers (Helpers ext)) 929) post := by
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 1 _ _ _ ⟨hm, rfl⟩ (0#8).toInt
  replace hm : _ =⋆ Eq (([0] : List UInt8).At (x12 + 255#64)) ⋆ (M) := hm
  have e : x12 + 256#64 + 18446744073709551615#64 = x12 + 255#64 := by bv_omega
  have hb := hcs.2.1
  have hx := hcs.2.2.1
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hb, hx, e, wrap, rt]; exact h1
  case h_len => exact rfl
  kstep 0
  tactic =>
  refine hk _ hcs rfl hs ?_
  simpa (config := { zetaDelta := true }) [hb, hx, e, wrap, rt] using hm

theorem hd_931 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers ext))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (ra : Int64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hr13 : t.regs.r13.toBitVec = x13) (hr14 : t.regs.r14.toBitVec = x14) (hr15 : t.regs.r15.toBitVec = x15)
    (hm : t.dmem =⋆ Word b S ⋆ (Word bp (S + 0x8#64) ⋆ (Word x12 (S + 0x10#64) ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (M)))))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 → u.df = t.df → u.regs.rsp.toBitVec = S + 0x20#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec → u.dmem = t.dmem → post ⟨u, ra⟩) :
    Runs (Headers (Helpers ext)) t (pcAt (Headers (Helpers ext)) 931) post := by
  have h0 := mem_perm (Q := Word b S ⋆ (Word bp (S + 0x8#64) ⋆ (Word x12 (S + 0x10#64) ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (M))))) hm (by ac_rfl)
  have h1 := mem_perm (Q := Word bp (S + 0x8#64) ⋆ (Word b S ⋆ (Word x12 (S + 0x10#64) ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (M))))) hm (by ac_rfl)
  have h2 := mem_perm (Q := Word x12 (S + 0x10#64) ⋆ (Word b S ⋆ (Word bp (S + 0x8#64) ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (M))))) hm (by ac_rfl)
  have h3 := mem_perm (Q := Word ra.toBitVec (S + 0x18#64) ⋆ (Word b S ⋆ (Word bp (S + 0x8#64) ⋆ (Word x12 (S + 0x10#64) ⋆ (M))))) hm (by ac_rfl)
  subst hs
  sym =>
  kstep 1
  kstep 1
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [psteps, wrap, rt]; exact h2
  case h_len => exact Int.toBytes_length 8 _
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [psteps, wrap, rt]; exact h3
  case h_len => exact Int.toBytes_length 8 _
  kstep 0
  tactic =>
  rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl ra.toBitVec, Int64.ofBitVec_toBitVec]
  refine .done _ (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ rfl)
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [psteps, wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [psteps, wrap, rt]; done) | (simp (config := { zetaDelta := true }) [psteps, wrap, rt]; bv_omega)

end LeanS3Kraken.Refinement
