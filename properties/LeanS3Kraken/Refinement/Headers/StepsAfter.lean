module

/-
Straight stretches of `sign_and_apply_headers` from the signing request on.
`hd_N` runs the code from the `N`th directive of the linked program to the next call,
branch or address load.
-/
import Kraken.SeparationTactics
import Kraken.Tactics
import Kraken.X64.Parser
import Kraken.X64.Sep
import Std.Tactic.BVDecide
public import LeanS3Kraken.Refinement.Headers.StepsBefore

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Parser Kraken.X64.Stack Kraken.X64.SysV Std.ExtHashMap

@[expose] public section

namespace LeanS3Kraken.Refinement

open LeanS3Kraken.Spec LeanS3Kraken.Implementation LeanS3Kraken.Assumptions

theorem hd_684 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S + 0x60#64) ⋆ (M))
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
      (u.dmem =⋆ Word x14 (S + 0x60#64) ⋆ (M)) →
      Runs (Headers ext) u (pcAt (Headers ext) 685) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 684) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x60#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ (x14).toInt
  replace hm : _ =⋆ Word x14 (S + 0x60#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h1
  case h_len => exact hb1
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_685 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ M)
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S →
      u.regs.rax.toBitVec = S + 0xc0#64 →
      u.regs.rdi.toBitVec = t.regs.rdi.toBitVec →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ M) →
      Runs (Headers ext) u (pcAt (Headers ext) 686) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 685) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_686 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S + 0x68#64) ⋆ (M))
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
      (u.dmem =⋆ Word t.regs.rax.toBitVec (S + 0x68#64) ⋆ (M)) →
      Runs (Headers ext) u (pcAt (Headers ext) 687) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 686) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x68#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ (t.regs.rax.toBitVec).toInt
  replace hm : _ =⋆ Word t.regs.rax.toBitVec (S + 0x68#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h1
  case h_len => exact hb1
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_687 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ M)
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S →
      u.regs.rax.toBitVec = S + 0x1d0#64 →
      u.regs.rdi.toBitVec = t.regs.rdi.toBitVec →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ M) →
      Runs (Headers ext) u (pcAt (Headers ext) 688) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 687) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_688 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S + 0x70#64) ⋆ (M))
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
      (u.dmem =⋆ Word t.regs.rax.toBitVec (S + 0x70#64) ⋆ (M)) →
      Runs (Headers ext) u (pcAt (Headers ext) 689) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 688) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x70#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ (t.regs.rax.toBitVec).toInt
  replace hm : _ =⋆ Word t.regs.rax.toBitVec (S + 0x70#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h1
  case h_len => exact hb1
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_689 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (post : MachineState → Prop)
    (hk : ∀ u : MachineData, (∀ b bp x12 x13 x14 x15, CS t b bp x12 x13 x14 x15 → CS u b bp x12 x13 x14 x15) → u.df = t.df →
      u.regs.rsp = t.regs.rsp → u.regs.rdi = t.regs.rdi → u.regs.rsi = t.regs.rsi → u.regs.rdx = t.regs.rdx → u.regs.rcx = t.regs.rcx → u.regs.r8 = t.regs.r8 → u.regs.r9 = t.regs.r9 →
      u.regs.rax.toBitVec = (pcAt (Headers ext) 690).toBitVec + 0x5449#64 → u.dmem = t.dmem → Runs (Headers ext) u (pcAt (Headers ext) 690) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 689) post := by
  sym =>
  kstep 1
  tactic =>
  refine load_rax (t := t) fun v g1 g2 g3 krdi krsi krdx krcx kr8 kr9 g4 g5 => hk v g1 g2 g3 krdi krsi krdx krcx kr8 kr9 ?_ g5
  rw [g4]
  simp; try bv_omega

theorem hd_690 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S + 0x78#64) ⋆ (M))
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
      (u.dmem =⋆ Word t.regs.rax.toBitVec (S + 0x78#64) ⋆ (M)) →
      Runs (Headers ext) u (pcAt (Headers ext) 691) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 690) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x78#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ (t.regs.rax.toBitVec).toInt
  replace hm : _ =⋆ Word t.regs.rax.toBitVec (S + 0x78#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h1
  case h_len => exact hb1
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_691 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ M)
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S →
      u.regs.rax.toBitVec = S + 0x21e0#64 →
      u.regs.rdi.toBitVec = t.regs.rdi.toBitVec →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ M) →
      Runs (Headers ext) u (pcAt (Headers ext) 692) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 691) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_692 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S + 0x80#64) ⋆ (M))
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
      (u.dmem =⋆ Word t.regs.rax.toBitVec (S + 0x80#64) ⋆ (M)) →
      Runs (Headers ext) u (pcAt (Headers ext) 693) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 692) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x80#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ (t.regs.rax.toBitVec).toInt
  replace hm : _ =⋆ Word t.regs.rax.toBitVec (S + 0x80#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h1
  case h_len => exact hb1
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_693 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ M)
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S →
      u.regs.rax.toBitVec = S + 0x21d0#64 →
      u.regs.rdi.toBitVec = t.regs.rdi.toBitVec →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ M) →
      Runs (Headers ext) u (pcAt (Headers ext) 694) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 693) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_694 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S + 0x88#64) ⋆ (M))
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
      (u.dmem =⋆ Word t.regs.rax.toBitVec (S + 0x88#64) ⋆ (M)) →
      Runs (Headers ext) u (pcAt (Headers ext) 695) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 694) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x88#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ (t.regs.rax.toBitVec).toInt
  replace hm : _ =⋆ Word t.regs.rax.toBitVec (S + 0x88#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h1
  case h_len => exact hb1
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_695 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 v0x2b50 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Word v0x2b50 (S + 0x3750#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S →
      u.regs.rax.toBitVec = v0x2b50 →
      u.regs.rdi.toBitVec = t.regs.rdi.toBitVec →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word v0x2b50 (S + 0x3750#64) ⋆ (M)) →
      Runs (Headers ext) u (pcAt (Headers ext) 696) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 695) post := by
  have h1 := mem_perm (Q := Word v0x2b50 (S + 0x3750#64) ⋆ (M)) hm (by ac_rfl)
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h1
  case h_len => exact Int.toBytes_length 8 _
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_696 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S + 0x90#64) ⋆ (M))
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
      (u.dmem =⋆ Word t.regs.rax.toBitVec (S + 0x90#64) ⋆ (M)) →
      Runs (Headers ext) u (pcAt (Headers ext) 697) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 696) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x90#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ (t.regs.rax.toBitVec).toInt
  replace hm : _ =⋆ Word t.regs.rax.toBitVec (S + 0x90#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h1
  case h_len => exact hb1
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_697 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (post : MachineState → Prop)
    (hk : ∀ u : MachineData, (∀ b bp x12 x13 x14 x15, CS t b bp x12 x13 x14 x15 → CS u b bp x12 x13 x14 x15) → u.df = t.df →
      u.regs.rsp = t.regs.rsp → u.regs.rdi = t.regs.rdi → u.regs.rsi = t.regs.rsi → u.regs.rdx = t.regs.rdx → u.regs.rcx = t.regs.rcx → u.regs.r8 = t.regs.r8 → u.regs.r9 = t.regs.r9 →
      u.regs.rax.toBitVec = (pcAt (Headers ext) 698).toBitVec + 0x5388#64 → u.dmem = t.dmem → Runs (Headers ext) u (pcAt (Headers ext) 698) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 697) post := by
  sym =>
  kstep 1
  tactic =>
  refine load_rax (t := t) fun v g1 g2 g3 krdi krsi krdx krcx kr8 kr9 g4 g5 => hk v g1 g2 g3 krdi krsi krdx krcx kr8 kr9 ?_ g5
  rw [g4]
  simp; try bv_omega

theorem hd_698 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S + 0x98#64) ⋆ (M))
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
      (u.dmem =⋆ Word t.regs.rax.toBitVec (S + 0x98#64) ⋆ (M)) →
      Runs (Headers ext) u (pcAt (Headers ext) 699) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 698) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x98#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ (t.regs.rax.toBitVec).toInt
  replace hm : _ =⋆ Word t.regs.rax.toBitVec (S + 0x98#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h1
  case h_len => exact hb1
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_699 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ M)
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S →
      u.regs.rax.toBitVec = S + 0x2200#64 →
      u.regs.rdi.toBitVec = t.regs.rdi.toBitVec →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ M) →
      Runs (Headers ext) u (pcAt (Headers ext) 700) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 699) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_700 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S + 0xa0#64) ⋆ (M))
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
      (u.dmem =⋆ Word t.regs.rax.toBitVec (S + 0xa0#64) ⋆ (M)) →
      Runs (Headers ext) u (pcAt (Headers ext) 701) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 700) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0xa0#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ (t.regs.rax.toBitVec).toInt
  replace hm : _ =⋆ Word t.regs.rax.toBitVec (S + 0xa0#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h1
  case h_len => exact hb1
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_701 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ M)
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S →
      u.regs.rax.toBitVec = S + 0x2280#64 →
      u.regs.rdi.toBitVec = t.regs.rdi.toBitVec →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ M) →
      Runs (Headers ext) u (pcAt (Headers ext) 702) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 701) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_702 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S + 0xa8#64) ⋆ (M))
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
      (u.dmem =⋆ Word t.regs.rax.toBitVec (S + 0xa8#64) ⋆ (M)) →
      Runs (Headers ext) u (pcAt (Headers ext) 703) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 702) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0xa8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ (t.regs.rax.toBitVec).toInt
  replace hm : _ =⋆ Word t.regs.rax.toBitVec (S + 0xa8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h1
  case h_len => exact hb1
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_703 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (h4 : BitVec 32) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Eq ((Int.toBytes 4 h4.toInt).At (S + 0x3700#64)) ⋆ (M))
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
      (u.dmem =⋆ Eq ((Int.toBytes 4 h4.toInt).At (S + 0x3700#64)) ⋆ (M)) →
      if h4 = 0#32 then Runs (Headers ext) u (pcAt (Headers ext) 706) post else Runs (Headers ext) u (pcAt (Headers ext) 705) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 703) post := by
  have h1 := mem_perm (Q := Eq ((Int.toBytes 4 h4.toInt).At (S + 0x3700#64)) ⋆ (M)) hm (by ac_rfl)
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h1
  case h_len => exact Int.toBytes_length 4 _
  kstep 1
  tactic =>
  refine all_ite (fun hc => ?_) (fun hc => ?_)
  · refine (ite_eq_left (by simpa (config := { zetaDelta := true }) [BitVec.ofInt_ofBytes_toBytes 32 4 rfl, wrap, rt] using hc)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)
  · refine (ite_eq_right (by simpa (config := { zetaDelta := true }) [BitVec.ofInt_ofBytes_toBytes 32 4 rfl, wrap, rt] using hc)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_705 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ M)
    (hk : ∀ u : MachineData, CS u (S + 0x2300#64) bp x12 x13 x14 x15 →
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
      Runs (Headers ext) u (pcAt (Headers ext) 706) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 705) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_706 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S + 0xb0#64) ⋆ (M))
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
      (u.dmem =⋆ Word b (S + 0xb0#64) ⋆ (M)) →
      Runs (Headers ext) u (pcAt (Headers ext) 708) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 706) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0xb0#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ (b).toInt
  replace hm : _ =⋆ Word b (S + 0xb0#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h1
  case h_len => exact hb1
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

set_option maxRecDepth 8000 in
theorem hd_708 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 v0x2b58 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Word v0x2b58 (S + 0x3758#64) ⋆ (Owned 8 (S + 0xb8#64) ⋆ (Owned 8 (S + 0x58#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = v0x2b58 →
      u.regs.rdi.toBitVec = S + 0x60#64 →
      u.regs.rsi.toBitVec = S + 0x58#64 →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers ext) 714).toBitVec) (S - 8#64) ⋆ (Word 0x0#64 (S + 0x58#64) ⋆ (Word v0x2b58 (S + 0xb8#64) ⋆ (Word v0x2b58 (S + 0x3758#64) ⋆ (M))))) →
      Runs (Headers ext) u (pcAt (Headers ext) 355) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 708) post := by
  have h1 := mem_perm (Q := Word v0x2b58 (S + 0x3758#64) ⋆ (Owned 8 (S + 0xb8#64) ⋆ (Owned 8 (S + 0x58#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))))) hm (by ac_rfl)
  obtain ⟨bs2, hb2, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0xb8#64) ⋆ (Word v0x2b58 (S + 0x3758#64) ⋆ (Owned 8 (S + 0x58#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))))) hm (by ac_rfl))
  have h2 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb2⟩ (v0x2b58).toInt
  replace hm : _ =⋆ Word v0x2b58 (S + 0xb8#64) ⋆ (Word v0x2b58 (S + 0x3758#64) ⋆ (Owned 8 (S + 0x58#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))) := hm
  obtain ⟨bs3, hb3, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x58#64) ⋆ (Word v0x2b58 (S + 0xb8#64) ⋆ (Word v0x2b58 (S + 0x3758#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))))) hm (by ac_rfl))
  have h3 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb3⟩ (0x0#64).toInt
  replace hm : _ =⋆ Word 0x0#64 (S + 0x58#64) ⋆ (Word v0x2b58 (S + 0xb8#64) ⋆ (Word v0x2b58 (S + 0x3758#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))) := hm
  obtain ⟨bs4, hb4, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Word 0x0#64 (S + 0x58#64) ⋆ (Word v0x2b58 (S + 0xb8#64) ⋆ (Word v0x2b58 (S + 0x3758#64) ⋆ (M))))) hm (by ac_rfl))
  have h4 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb4⟩ ((pcAt (Headers ext) 714).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers ext) 714).toBitVec) (S - 8#64) ⋆ (Word 0x0#64 (S + 0x58#64) ⋆ (Word v0x2b58 (S + 0xb8#64) ⋆ (Word v0x2b58 (S + 0x3758#64) ⋆ (M)))) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h1
  case h_len => exact Int.toBytes_length 8 _
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h2
  case h_len => exact hb2
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h3
  case h_len => exact hb3
  kstep 3
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h4
  case h_len => exact hb4
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_714 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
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
      if t.regs.rax.toBitVec.setWidth 32 = 0#32 then Runs (Headers ext) u (pcAt (Headers ext) 716) post else Runs (Headers ext) u (pcAt (Headers ext) 755) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 714) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  tactic =>
  have hr : BitVec.ofNat 32 t.regs.rax.toNat = t.regs.rax.toBitVec.setWidth 32 := by
    apply BitVec.eq_of_toNat_eq; simp
  refine all_ite (fun hc => ?_) (fun hc => ?_)
  · simp (config := { zetaDelta := true }) [hr] at hc
    refine (ite_eq_right (by simpa [hr] using hc)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)
  · simp (config := { zetaDelta := true }) [hr] at hc
    refine (ite_eq_left (by simpa [hr] using hc)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_716 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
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
      u.regs.rcx.toBitVec = S + 0x21e0#64 →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ M) →
      Runs (Headers ext) u (pcAt (Headers ext) 717) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 716) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_717 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (post : MachineState → Prop)
    (hk : ∀ u : MachineData, (∀ b bp x12 x13 x14 x15, CS t b bp x12 x13 x14 x15 → CS u b bp x12 x13 x14 x15) → u.df = t.df →
      u.regs.rsp = t.regs.rsp → u.regs.rax = t.regs.rax → u.regs.rdi = t.regs.rdi → u.regs.rsi = t.regs.rsi → u.regs.rcx = t.regs.rcx → u.regs.r8 = t.regs.r8 → u.regs.r9 = t.regs.r9 →
      u.regs.rdx.toBitVec = (pcAt (Headers ext) 718).toBitVec + 0x5327#64 → u.dmem = t.dmem → Runs (Headers ext) u (pcAt (Headers ext) 718) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 717) post := by
  sym =>
  kstep 1
  tactic =>
  refine load_rdx (t := t) fun v g1 g2 g3 krax krdi krsi krcx kr8 kr9 g4 g5 => hk v g1 g2 g3 krax krdi krsi krcx kr8 kr9 ?_ g5
  rw [g4]
  simp; try bv_omega

set_option maxRecDepth 8000 in
theorem hd_718 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = x12 →
      u.regs.rsi.toBitVec = x13 →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers ext) 721).toBitVec) (S - 8#64) ⋆ (M)) →
      Runs (Headers ext) u (pcAt (Headers ext) 572) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 718) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Headers ext) 721).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers ext) 721).toBitVec) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 3
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_721 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ M)
    (hk : ∀ u : MachineData, CS u 0xffffffff#64 bp x12 x13 x14 x15 →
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
      if t.regs.rax.toBitVec.setWidth 32 = 0#32 then Runs (Headers ext) u (pcAt (Headers ext) 761) post else Runs (Headers ext) u (pcAt (Headers ext) 724) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 721) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 3
  tactic =>
  have hr : BitVec.ofNat 32 t.regs.rax.toNat = t.regs.rax.toBitVec.setWidth 32 := by
    apply BitVec.eq_of_toNat_eq; simp
  refine all_ite (fun hc => ?_) (fun hc => ?_)
  · simp (config := { zetaDelta := true }) [hr] at hc
    refine (ite_eq_left (by simpa [hr] using hc)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)
  · simp (config := { zetaDelta := true }) [hr] at hc
    refine (ite_eq_right (by simpa [hr] using hc)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

set_option maxRecDepth 8000 in
theorem hd_724 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = S + 0x58#64 →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers ext) 727).toBitVec) (S - 8#64) ⋆ (M)) →
      Runs (Headers ext) u (pcAt (Headers ext) 611) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 724) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Headers ext) 727).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers ext) 727).toBitVec) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_727 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (ra : Int64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S)
    (hm : t.dmem =⋆ Word b (S + 0x3718#64) ⋆ (Word bp (S + 0x3720#64) ⋆ (Word x12 (S + 0x3728#64) ⋆ (Word x13 (S + 0x3730#64) ⋆ (Word x14 (S + 0x3738#64) ⋆ (Word x15 (S + 0x3740#64) ⋆ (Word ra.toBitVec (S + 0x3748#64) ⋆ (M))))))))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 → u.df = t.df → u.regs.rsp.toBitVec = S + 0x3750#64 →
      u.regs.rax.toBitVec = (t.regs.rbx.toBitVec.setWidth 32).setWidth 64 → u.dmem = t.dmem → post ⟨u, ra⟩) :
    Runs (Headers ext) t (pcAt (Headers ext) 727) post := by
  have h0 := mem_perm (Q := Word b (S + 0x3718#64) ⋆ (Word bp (S + 0x3720#64) ⋆ (Word x12 (S + 0x3728#64) ⋆ (Word x13 (S + 0x3730#64) ⋆ (Word x14 (S + 0x3738#64) ⋆ (Word x15 (S + 0x3740#64) ⋆ (Word ra.toBitVec (S + 0x3748#64) ⋆ (M)))))))) hm (by ac_rfl)
  have h1 := mem_perm (Q := Word bp (S + 0x3720#64) ⋆ (Word b (S + 0x3718#64) ⋆ (Word x12 (S + 0x3728#64) ⋆ (Word x13 (S + 0x3730#64) ⋆ (Word x14 (S + 0x3738#64) ⋆ (Word x15 (S + 0x3740#64) ⋆ (Word ra.toBitVec (S + 0x3748#64) ⋆ (M)))))))) hm (by ac_rfl)
  have h2 := mem_perm (Q := Word x12 (S + 0x3728#64) ⋆ (Word b (S + 0x3718#64) ⋆ (Word bp (S + 0x3720#64) ⋆ (Word x13 (S + 0x3730#64) ⋆ (Word x14 (S + 0x3738#64) ⋆ (Word x15 (S + 0x3740#64) ⋆ (Word ra.toBitVec (S + 0x3748#64) ⋆ (M)))))))) hm (by ac_rfl)
  have h3 := mem_perm (Q := Word x13 (S + 0x3730#64) ⋆ (Word b (S + 0x3718#64) ⋆ (Word bp (S + 0x3720#64) ⋆ (Word x12 (S + 0x3728#64) ⋆ (Word x14 (S + 0x3738#64) ⋆ (Word x15 (S + 0x3740#64) ⋆ (Word ra.toBitVec (S + 0x3748#64) ⋆ (M)))))))) hm (by ac_rfl)
  have h4 := mem_perm (Q := Word x14 (S + 0x3738#64) ⋆ (Word b (S + 0x3718#64) ⋆ (Word bp (S + 0x3720#64) ⋆ (Word x12 (S + 0x3728#64) ⋆ (Word x13 (S + 0x3730#64) ⋆ (Word x15 (S + 0x3740#64) ⋆ (Word ra.toBitVec (S + 0x3748#64) ⋆ (M)))))))) hm (by ac_rfl)
  have h5 := mem_perm (Q := Word x15 (S + 0x3740#64) ⋆ (Word b (S + 0x3718#64) ⋆ (Word bp (S + 0x3720#64) ⋆ (Word x12 (S + 0x3728#64) ⋆ (Word x13 (S + 0x3730#64) ⋆ (Word x14 (S + 0x3738#64) ⋆ (Word ra.toBitVec (S + 0x3748#64) ⋆ (M)))))))) hm (by ac_rfl)
  have h6 := mem_perm (Q := Word ra.toBitVec (S + 0x3748#64) ⋆ (Word b (S + 0x3718#64) ⋆ (Word bp (S + 0x3720#64) ⋆ (Word x12 (S + 0x3728#64) ⋆ (Word x13 (S + 0x3730#64) ⋆ (Word x14 (S + 0x3738#64) ⋆ (Word x15 (S + 0x3740#64) ⋆ (M)))))))) hm (by ac_rfl)
  subst hs
  sym =>
  kstep 3
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hsteps, wrap, rt]; exact h0
  case h_len => exact Int.toBytes_length 8 _
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hsteps, wrap, rt]; exact h1
  case h_len => exact Int.toBytes_length 8 _
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hsteps, wrap, rt]; exact h2
  case h_len => exact Int.toBytes_length 8 _
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hsteps, wrap, rt]; exact h3
  case h_len => exact Int.toBytes_length 8 _
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hsteps, wrap, rt]; exact h4
  case h_len => exact Int.toBytes_length 8 _
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hsteps, wrap, rt]; exact h5
  case h_len => exact Int.toBytes_length 8 _
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hsteps, wrap, rt]; exact h6
  case h_len => exact Int.toBytes_length 8 _
  kstep 0
  tactic =>
  rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl ra.toBitVec, Int64.ofBitVec_toBitVec]
  refine .done _ (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ rfl)
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [hsteps, wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [hsteps, wrap, rt]; done) | (simp (config := { zetaDelta := true }) [hsteps, wrap, rt]; bv_omega)

theorem hd_737 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = x12 →
      u.regs.rsi.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers ext) 741).toBitVec) (S - 8#64) ⋆ (M)) →
      Runs (Headers ext) u (entry (Headers ext) "jthrow") post) :
    Runs (Headers ext) t (pcAt (Headers ext) 737) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Headers ext) 741).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers ext) 741).toBitVec) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 3
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_741 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ M)
    (hk : ∀ u : MachineData, CS u 0xffffffff#64 bp x12 x13 x14 x15 →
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
      Runs (Headers ext) u (pcAt (Headers ext) 727) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 741) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_743 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (post : MachineState → Prop)
    (hk : ∀ u : MachineData, (∀ b bp x12 x13 x14 x15, CS t b bp x12 x13 x14 x15 → CS u b bp x12 x13 x14 x15) → u.df = t.df →
      u.regs.rsp = t.regs.rsp → u.regs.rax = t.regs.rax → u.regs.rdi = t.regs.rdi → u.regs.rdx = t.regs.rdx → u.regs.rcx = t.regs.rcx → u.regs.r8 = t.regs.r8 → u.regs.r9 = t.regs.r9 →
      u.regs.rsi.toBitVec = (pcAt (Headers ext) 745).toBitVec + 0x5290#64 → u.dmem = t.dmem → Runs (Headers ext) u (pcAt (Headers ext) 745) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 743) post := by
  sym =>
  kstep 1
  tactic =>
  refine load_rsi (t := t) fun v g1 g2 g3 krax krdi krdx krcx kr8 kr9 g4 g5 => hk v g1 g2 g3 krax krdi krdx krcx kr8 kr9 ?_ g5
  rw [g4]
  simp; try bv_omega

theorem hd_745 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = x12 →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers ext) 747).toBitVec) (S - 8#64) ⋆ (M)) →
      Runs (Headers ext) u (entry (Headers ext) "jthrow") post) :
    Runs (Headers ext) t (pcAt (Headers ext) 745) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Headers ext) 747).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers ext) 747).toBitVec) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_747 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ M)
    (hk : ∀ u : MachineData, CS u 0xffffffff#64 bp x12 x13 x14 x15 →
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
      Runs (Headers ext) u (pcAt (Headers ext) 727) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 747) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_749 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (post : MachineState → Prop)
    (hk : ∀ u : MachineData, (∀ b bp x12 x13 x14 x15, CS t b bp x12 x13 x14 x15 → CS u b bp x12 x13 x14 x15) → u.df = t.df →
      u.regs.rsp = t.regs.rsp → u.regs.rax = t.regs.rax → u.regs.rdi = t.regs.rdi → u.regs.rdx = t.regs.rdx → u.regs.rcx = t.regs.rcx → u.regs.r8 = t.regs.r8 → u.regs.r9 = t.regs.r9 →
      u.regs.rsi.toBitVec = (pcAt (Headers ext) 751).toBitVec + 0x528e#64 → u.dmem = t.dmem → Runs (Headers ext) u (pcAt (Headers ext) 751) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 749) post := by
  sym =>
  kstep 1
  tactic =>
  refine load_rsi (t := t) fun v g1 g2 g3 krax krdi krdx krcx kr8 kr9 g4 g5 => hk v g1 g2 g3 krax krdi krdx krcx kr8 kr9 ?_ g5
  rw [g4]
  simp; try bv_omega

theorem hd_751 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = x12 →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers ext) 753).toBitVec) (S - 8#64) ⋆ (M)) →
      Runs (Headers ext) u (entry (Headers ext) "jthrow") post) :
    Runs (Headers ext) t (pcAt (Headers ext) 751) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Headers ext) 753).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers ext) 753).toBitVec) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_753 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ M)
    (hk : ∀ u : MachineData, CS u 0xffffffff#64 bp x12 x13 x14 x15 →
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
      Runs (Headers ext) u (pcAt (Headers ext) 727) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 753) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_755 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (post : MachineState → Prop)
    (hk : ∀ u : MachineData, (∀ b bp x12 x13 x14 x15, CS t b bp x12 x13 x14 x15 → CS u b bp x12 x13 x14 x15) → u.df = t.df →
      u.regs.rsp = t.regs.rsp → u.regs.rax = t.regs.rax → u.regs.rdi = t.regs.rdi → u.regs.rdx = t.regs.rdx → u.regs.rcx = t.regs.rcx → u.regs.r8 = t.regs.r8 → u.regs.r9 = t.regs.r9 →
      u.regs.rsi.toBitVec = (pcAt (Headers ext) 757).toBitVec + 0x5297#64 → u.dmem = t.dmem → Runs (Headers ext) u (pcAt (Headers ext) 757) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 755) post := by
  sym =>
  kstep 1
  tactic =>
  refine load_rsi (t := t) fun v g1 g2 g3 krax krdi krdx krcx kr8 kr9 g4 g5 => hk v g1 g2 g3 krax krdi krdx krcx kr8 kr9 ?_ g5
  rw [g4]
  simp; try bv_omega

theorem hd_757 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = x12 →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers ext) 759).toBitVec) (S - 8#64) ⋆ (M)) →
      Runs (Headers ext) u (entry (Headers ext) "jthrow") post) :
    Runs (Headers ext) t (pcAt (Headers ext) 757) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Headers ext) 759).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers ext) 759).toBitVec) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_759 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ M)
    (hk : ∀ u : MachineData, CS u 0xffffffff#64 bp x12 x13 x14 x15 →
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
      Runs (Headers ext) u (pcAt (Headers ext) 727) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 759) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_761 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 v0x2b58 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Word v0x2b58 (S + 0x3758#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = t.regs.rdi.toBitVec →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = v0x2b58 →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word v0x2b58 (S + 0x3758#64) ⋆ (M)) →
      Runs (Headers ext) u (pcAt (Headers ext) 763) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 761) post := by
  have h1 := mem_perm (Q := Word v0x2b58 (S + 0x3758#64) ⋆ (M)) hm (by ac_rfl)
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h1
  case h_len => exact Int.toBytes_length 8 _
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_763 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (post : MachineState → Prop)
    (hk : ∀ u : MachineData, (∀ b bp x12 x13 x14 x15, CS t b bp x12 x13 x14 x15 → CS u b bp x12 x13 x14 x15) → u.df = t.df →
      u.regs.rsp = t.regs.rsp → u.regs.rax = t.regs.rax → u.regs.rdi = t.regs.rdi → u.regs.rsi = t.regs.rsi → u.regs.rcx = t.regs.rcx → u.regs.r8 = t.regs.r8 → u.regs.r9 = t.regs.r9 →
      u.regs.rdx.toBitVec = (pcAt (Headers ext) 764).toBitVec + 0x529d#64 → u.dmem = t.dmem → Runs (Headers ext) u (pcAt (Headers ext) 764) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 763) post := by
  sym =>
  kstep 1
  tactic =>
  refine load_rdx (t := t) fun v g1 g2 g3 krax krdi krsi krcx kr8 kr9 g4 g5 => hk v g1 g2 g3 krax krdi krsi krcx kr8 kr9 ?_ g5
  rw [g4]
  simp; try bv_omega

set_option maxRecDepth 8000 in
theorem hd_764 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = x12 →
      u.regs.rsi.toBitVec = x13 →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers ext) 767).toBitVec) (S - 8#64) ⋆ (M)) →
      Runs (Headers ext) u (pcAt (Headers ext) 572) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 764) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Headers ext) 767).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers ext) 767).toBitVec) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 3
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_767 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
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
      if t.regs.rax.toBitVec.setWidth 32 = 0#32 then Runs (Headers ext) u (pcAt (Headers ext) 769) post else Runs (Headers ext) u (pcAt (Headers ext) 724) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 767) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  tactic =>
  have hr : BitVec.ofNat 32 t.regs.rax.toNat = t.regs.rax.toBitVec.setWidth 32 := by
    apply BitVec.eq_of_toNat_eq; simp
  refine all_ite (fun hc => ?_) (fun hc => ?_)
  · simp (config := { zetaDelta := true }) [hr] at hc
    refine (ite_eq_right (by simpa [hr] using hc)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)
  · simp (config := { zetaDelta := true }) [hr] at hc
    refine (ite_eq_left (by simpa [hr] using hc)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_769 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (h4 : BitVec 32) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Eq ((Int.toBytes 4 h4.toInt).At (S + 0x3700#64)) ⋆ (M))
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
      (u.dmem =⋆ Eq ((Int.toBytes 4 h4.toInt).At (S + 0x3700#64)) ⋆ (M)) →
      if h4 = 0#32 then Runs (Headers ext) u (pcAt (Headers ext) 778) post else Runs (Headers ext) u (pcAt (Headers ext) 771) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 769) post := by
  have h1 := mem_perm (Q := Eq ((Int.toBytes 4 h4.toInt).At (S + 0x3700#64)) ⋆ (M)) hm (by ac_rfl)
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h1
  case h_len => exact Int.toBytes_length 4 _
  kstep 1
  tactic =>
  refine all_ite (fun hc => ?_) (fun hc => ?_)
  · refine (ite_eq_left (by simpa (config := { zetaDelta := true }) [BitVec.ofInt_ofBytes_toBytes 32 4 rfl, wrap, rt] using hc)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)
  · refine (ite_eq_right (by simpa (config := { zetaDelta := true }) [BitVec.ofInt_ofBytes_toBytes 32 4 rfl, wrap, rt] using hc)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_771 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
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
      u.regs.rcx.toBitVec = S + 0x2300#64 →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ M) →
      Runs (Headers ext) u (pcAt (Headers ext) 772) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 771) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_772 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (post : MachineState → Prop)
    (hk : ∀ u : MachineData, (∀ b bp x12 x13 x14 x15, CS t b bp x12 x13 x14 x15 → CS u b bp x12 x13 x14 x15) → u.df = t.df →
      u.regs.rsp = t.regs.rsp → u.regs.rax = t.regs.rax → u.regs.rdi = t.regs.rdi → u.regs.rsi = t.regs.rsi → u.regs.rcx = t.regs.rcx → u.regs.r8 = t.regs.r8 → u.regs.r9 = t.regs.r9 →
      u.regs.rdx.toBitVec = (pcAt (Headers ext) 773).toBitVec + 0x5286#64 → u.dmem = t.dmem → Runs (Headers ext) u (pcAt (Headers ext) 773) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 772) post := by
  sym =>
  kstep 1
  tactic =>
  refine load_rdx (t := t) fun v g1 g2 g3 krax krdi krsi krcx kr8 kr9 g4 g5 => hk v g1 g2 g3 krax krdi krsi krcx kr8 kr9 ?_ g5
  rw [g4]
  simp; try bv_omega

set_option maxRecDepth 8000 in
theorem hd_773 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = x12 →
      u.regs.rsi.toBitVec = x13 →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers ext) 776).toBitVec) (S - 8#64) ⋆ (M)) →
      Runs (Headers ext) u (pcAt (Headers ext) 572) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 773) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Headers ext) 776).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers ext) 776).toBitVec) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 3
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_776 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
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
      if t.regs.rax.toBitVec.setWidth 32 = 0#32 then Runs (Headers ext) u (pcAt (Headers ext) 778) post else Runs (Headers ext) u (pcAt (Headers ext) 724) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 776) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  tactic =>
  have hr : BitVec.ofNat 32 t.regs.rax.toNat = t.regs.rax.toBitVec.setWidth 32 := by
    apply BitVec.eq_of_toNat_eq; simp
  refine all_ite (fun hc => ?_) (fun hc => ?_)
  · simp (config := { zetaDelta := true }) [hr] at hc
    refine (ite_eq_right (by simpa [hr] using hc)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)
  · simp (config := { zetaDelta := true }) [hr] at hc
    refine (ite_eq_left (by simpa [hr] using hc)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_778 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 v0x58 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Word v0x58 (S + 0x58#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = t.regs.rdi.toBitVec →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = v0x58 →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word v0x58 (S + 0x58#64) ⋆ (M)) →
      Runs (Headers ext) u (pcAt (Headers ext) 780) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 778) post := by
  have h1 := mem_perm (Q := Word v0x58 (S + 0x58#64) ⋆ (M)) hm (by ac_rfl)
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h1
  case h_len => exact Int.toBytes_length 8 _
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_780 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (post : MachineState → Prop)
    (hk : ∀ u : MachineData, (∀ b bp x12 x13 x14 x15, CS t b bp x12 x13 x14 x15 → CS u b bp x12 x13 x14 x15) → u.df = t.df →
      u.regs.rsp = t.regs.rsp → u.regs.rax = t.regs.rax → u.regs.rdi = t.regs.rdi → u.regs.rsi = t.regs.rsi → u.regs.rcx = t.regs.rcx → u.regs.r8 = t.regs.r8 → u.regs.r9 = t.regs.r9 →
      u.regs.rdx.toBitVec = (pcAt (Headers ext) 781).toBitVec + 0x527c#64 → u.dmem = t.dmem → Runs (Headers ext) u (pcAt (Headers ext) 781) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 780) post := by
  sym =>
  kstep 1
  tactic =>
  refine load_rdx (t := t) fun v g1 g2 g3 krax krdi krsi krcx kr8 kr9 g4 g5 => hk v g1 g2 g3 krax krdi krsi krcx kr8 kr9 ?_ g5
  rw [g4]
  simp; try bv_omega

set_option maxRecDepth 8000 in
theorem hd_781 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = x12 →
      u.regs.rsi.toBitVec = x13 →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers ext) 784).toBitVec) (S - 8#64) ⋆ (M)) →
      Runs (Headers ext) u (pcAt (Headers ext) 572) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 781) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Headers ext) 784).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers ext) 784).toBitVec) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 3
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

/-- `neg` and `sbb` turn any nonzero result into -1. -/
theorem hd_784 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hk : ∀ u : MachineData, CS u (if t.regs.rax.toBitVec.setWidth 32 = 0#32 then 0#64 else 0xffffffff#64) bp x12 x13 x14 x15 →
      u.df = t.df → u.regs.rsp.toBitVec = S → u.dmem = t.dmem → Runs (Headers ext) u (pcAt (Headers ext) 724) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 784) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  have hr : BitVec.ofNat 32 t.regs.rax.toNat = t.regs.rax.toBitVec.setWidth 32 := by
    apply BitVec.eq_of_toNat_eq; simp
  sym =>
  kstep 3
  kstep 0
  tactic =>
  refine hk _ ⟨?_, rfl, rfl, rfl, rfl, rfl⟩ rfl hs rfl
  simp (config := { zetaDelta := true }) [hr]
  by_cases h : BitVec.setWidth 32 t.regs.rax.toBitVec = 0#32
  · simp [h]
  · rw [show (BitVec.setWidth 32 t.regs.rax.toBitVec != 0#32) = true from by simpa using h, ite_eq_right h]
    decide

end LeanS3Kraken.Refinement
