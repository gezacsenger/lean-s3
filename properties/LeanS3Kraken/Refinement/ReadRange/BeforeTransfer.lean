module

/-
The start of `readRange`: from its first instruction, through the transfer, to
`after_transfer`. The `Range` line and the URL are what libcurl is given.
-/
import Kraken.SeparationTactics
import Kraken.Tactics
import Kraken.X64.Parser
import Kraken.X64.Sep
import Std.Tactic.BVDecide
public import LeanS3Kraken.Refinement.ReadRange.AfterTransfer

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Parser Kraken.X64.Stack Kraken.X64.SysV Std.ExtHashMap

@[expose] public section

namespace LeanS3Kraken.Refinement

open LeanS3Kraken.Spec LeanS3Kraken.Implementation LeanS3Kraken.Assumptions

/-- After `rdx` is loaded with an address, forget how the address was computed.
    Otherwise Lean unfolds the layout of the whole program to compare states. -/
theorem set_rdx {ext : Program} [WellFormedLayout (readRangeAsm ++ ext)] {t : MachineData} {v : _} {pc : Int64}
    {post : MachineState → Prop}
    (h : ∀ u : MachineData, u.dmem = t.dmem → u.df = t.df → (∀ b bp x12 x13 x14 x15, CS t b bp x12 x13 x14 x15 → CS u b bp x12 x13 x14 x15) →
      u.regs.rsp = t.regs.rsp → u.regs.rdi = t.regs.rdi → u.regs.rcx = t.regs.rcx → u.regs.r8 = t.regs.r8 →
      u.regs.rdx = v → Runs ext u pc post) :
    Runs ext { t with regs := { t.regs with rdx := v } } pc post :=
  h _ rfl rfl (fun _ _ _ _ _ _ h => h) rfl rfl rfl rfl rfl

/-- The same for `r8`. -/
theorem set_r8 {ext : Program} [WellFormedLayout (readRangeAsm ++ ext)] {t : MachineData} {v : _} {pc : Int64}
    {post : MachineState → Prop}
    (h : ∀ u : MachineData, u.dmem = t.dmem → u.df = t.df → (∀ b bp x12 x13 x14 x15, CS t b bp x12 x13 x14 x15 → CS u b bp x12 x13 x14 x15) →
      u.regs.rsp = t.regs.rsp → u.regs.rdi = t.regs.rdi → u.regs.rcx = t.regs.rcx → u.regs.r8 = v → Runs ext u pc post) :
    Runs ext { t with regs := { t.regs with r8 := v } } pc post :=
  h _ rfl rfl (fun _ _ _ _ _ _ h => h) rfl rfl rfl rfl

theorem pos_cap {n : Nat} {cap : BitVec 64} (h : n = cap.toInt.toNat) (h0 : 0 < cap.toInt) :
    0 < n ∧ cap = BitVec.ofNat 64 n := by
  refine ⟨by omega, BitVec.eq_of_toNat_eq ?_⟩
  have := cap.isLt
  simp only [BitVec.toInt_eq_toNat_bmod, Int.bmod] at h h0
  rw [BitVec.toNat_ofNat]
  split at h <;> split at h0 <;> omega

theorem sub_add28 (r : UInt64) :
    BitVec.ofNat 64 ((18446744073709551600 + r.toNat) % 18446744073709551616) + 40#64 = r.toBitVec + 24#64 := by
  apply BitVec.eq_of_toNat_eq; simp; omega

private theorem from_0 (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 irdi irsi irdx ircx ir8 ir9 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S + 0x258#64) (hcs : CS t b bp x12 x13 x14 x15)
    (hirdi : t.regs.rdi.toBitVec = irdi)
    (hirsi : t.regs.rsi.toBitVec = irsi)
    (hirdx : t.regs.rdx.toBitVec = irdx)
    (hircx : t.regs.rcx.toBitVec = ircx)
    (hir8 : t.regs.r8.toBitVec = ir8)
    (hir9 : t.regs.r9.toBitVec = ir9)
    (hm : t.dmem =⋆ Owned 8 (S + 0x250#64) ⋆ (Owned 8 (S + 0x248#64) ⋆ (Owned 8 (S + 0x240#64) ⋆ (Owned 8 (S + 0x238#64) ⋆ (Owned 8 (S + 0x230#64) ⋆ (Owned 8 (S + 0x228#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))))))))
    (hk : ∀ u : MachineData, CS u irdi ircx x12 x13 x14 ir9 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rdi.toBitVec = irdi →
      u.regs.rsi.toBitVec = irdx →
      u.regs.rdx.toBitVec = irdx →
      u.regs.rcx.toBitVec = ircx →
      u.regs.r8.toBitVec = ir8 →
      u.regs.r9.toBitVec = ir9 →
      (u.dmem =⋆ RetCell (pcAt ext 14) (S - 8#64) ⋆ (Word ir8 (S + 0x10#64) ⋆ (Word b (S + 0x228#64) ⋆ (Word bp (S + 0x230#64) ⋆ (Word x12 (S + 0x238#64) ⋆ (Word x13 (S + 0x240#64) ⋆ (Word x14 (S + 0x248#64) ⋆ (Word x15 (S + 0x250#64) ⋆ (M))))))))) →
      Runs ext u (entry ext "jarg") post) :
    Runs ext t (pcAt ext 0) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x250#64) ⋆ (Owned 8 (S + 0x248#64) ⋆ (Owned 8 (S + 0x240#64) ⋆ (Owned 8 (S + 0x238#64) ⋆ (Owned 8 (S + 0x230#64) ⋆ (Owned 8 (S + 0x228#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))))))))) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ (x15).toInt
  replace hm : _ =⋆ Word x15 (S + 0x250#64) ⋆ (Owned 8 (S + 0x248#64) ⋆ (Owned 8 (S + 0x240#64) ⋆ (Owned 8 (S + 0x238#64) ⋆ (Owned 8 (S + 0x230#64) ⋆ (Owned 8 (S + 0x228#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))))))) := hm
  obtain ⟨bs2, hb2, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x248#64) ⋆ (Word x15 (S + 0x250#64) ⋆ (Owned 8 (S + 0x240#64) ⋆ (Owned 8 (S + 0x238#64) ⋆ (Owned 8 (S + 0x230#64) ⋆ (Owned 8 (S + 0x228#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))))))))) hm (by ac_rfl))
  have h2 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb2⟩ (x14).toInt
  replace hm : _ =⋆ Word x14 (S + 0x248#64) ⋆ (Word x15 (S + 0x250#64) ⋆ (Owned 8 (S + 0x240#64) ⋆ (Owned 8 (S + 0x238#64) ⋆ (Owned 8 (S + 0x230#64) ⋆ (Owned 8 (S + 0x228#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))))))) := hm
  obtain ⟨bs3, hb3, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x240#64) ⋆ (Word x14 (S + 0x248#64) ⋆ (Word x15 (S + 0x250#64) ⋆ (Owned 8 (S + 0x238#64) ⋆ (Owned 8 (S + 0x230#64) ⋆ (Owned 8 (S + 0x228#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))))))))) hm (by ac_rfl))
  have h3 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb3⟩ (x13).toInt
  replace hm : _ =⋆ Word x13 (S + 0x240#64) ⋆ (Word x14 (S + 0x248#64) ⋆ (Word x15 (S + 0x250#64) ⋆ (Owned 8 (S + 0x238#64) ⋆ (Owned 8 (S + 0x230#64) ⋆ (Owned 8 (S + 0x228#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))))))) := hm
  obtain ⟨bs4, hb4, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x238#64) ⋆ (Word x13 (S + 0x240#64) ⋆ (Word x14 (S + 0x248#64) ⋆ (Word x15 (S + 0x250#64) ⋆ (Owned 8 (S + 0x230#64) ⋆ (Owned 8 (S + 0x228#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))))))))) hm (by ac_rfl))
  have h4 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb4⟩ (x12).toInt
  replace hm : _ =⋆ Word x12 (S + 0x238#64) ⋆ (Word x13 (S + 0x240#64) ⋆ (Word x14 (S + 0x248#64) ⋆ (Word x15 (S + 0x250#64) ⋆ (Owned 8 (S + 0x230#64) ⋆ (Owned 8 (S + 0x228#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))))))) := hm
  obtain ⟨bs5, hb5, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x230#64) ⋆ (Word x12 (S + 0x238#64) ⋆ (Word x13 (S + 0x240#64) ⋆ (Word x14 (S + 0x248#64) ⋆ (Word x15 (S + 0x250#64) ⋆ (Owned 8 (S + 0x228#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))))))))) hm (by ac_rfl))
  have h5 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb5⟩ (bp).toInt
  replace hm : _ =⋆ Word bp (S + 0x230#64) ⋆ (Word x12 (S + 0x238#64) ⋆ (Word x13 (S + 0x240#64) ⋆ (Word x14 (S + 0x248#64) ⋆ (Word x15 (S + 0x250#64) ⋆ (Owned 8 (S + 0x228#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))))))) := hm
  obtain ⟨bs6, hb6, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x228#64) ⋆ (Word bp (S + 0x230#64) ⋆ (Word x12 (S + 0x238#64) ⋆ (Word x13 (S + 0x240#64) ⋆ (Word x14 (S + 0x248#64) ⋆ (Word x15 (S + 0x250#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))))))))) hm (by ac_rfl))
  have h6 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb6⟩ (b).toInt
  replace hm : _ =⋆ Word b (S + 0x228#64) ⋆ (Word bp (S + 0x230#64) ⋆ (Word x12 (S + 0x238#64) ⋆ (Word x13 (S + 0x240#64) ⋆ (Word x14 (S + 0x248#64) ⋆ (Word x15 (S + 0x250#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))))))) := hm
  obtain ⟨bs7, hb7, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x10#64) ⋆ (Word b (S + 0x228#64) ⋆ (Word bp (S + 0x230#64) ⋆ (Word x12 (S + 0x238#64) ⋆ (Word x13 (S + 0x240#64) ⋆ (Word x14 (S + 0x248#64) ⋆ (Word x15 (S + 0x250#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))))))))) hm (by ac_rfl))
  have h7 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb7⟩ (ir8).toInt
  replace hm : _ =⋆ Word ir8 (S + 0x10#64) ⋆ (Word b (S + 0x228#64) ⋆ (Word bp (S + 0x230#64) ⋆ (Word x12 (S + 0x238#64) ⋆ (Word x13 (S + 0x240#64) ⋆ (Word x14 (S + 0x248#64) ⋆ (Word x15 (S + 0x250#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))))))) := hm
  obtain ⟨bs8, hb8, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Word ir8 (S + 0x10#64) ⋆ (Word b (S + 0x228#64) ⋆ (Word bp (S + 0x230#64) ⋆ (Word x12 (S + 0x238#64) ⋆ (Word x13 (S + 0x240#64) ⋆ (Word x14 (S + 0x248#64) ⋆ (Word x15 (S + 0x250#64) ⋆ (M))))))))) hm (by ac_rfl))
  have h8 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb8⟩ ((pcAt ext 14).toBitVec).toInt
  replace hm : _ =⋆ RetCell (pcAt ext 14) (S - 8#64) ⋆ (Word ir8 (S + 0x10#64) ⋆ (Word b (S + 0x228#64) ⋆ (Word bp (S + 0x230#64) ⋆ (Word x12 (S + 0x238#64) ⋆ (Word x13 (S + 0x240#64) ⋆ (Word x14 (S + 0x248#64) ⋆ (Word x15 (S + 0x250#64) ⋆ (M)))))))) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hirdi
  subst hirsi
  subst hirdx
  subst hircx
  subst hir8
  subst hir9
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hs, wrap, rt, sub_steps]; exact h1
  case h_len => exact hb1
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hs, wrap, rt, sub_steps]; exact h2
  case h_len => exact hb2
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hs, wrap, rt, sub_steps]; exact h3
  case h_len => exact hb3
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hs, wrap, rt, sub_steps]; exact h4
  case h_len => exact hb4
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hs, wrap, rt, sub_steps]; exact h5
  case h_len => exact hb5
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hs, wrap, rt, sub_steps]; exact h6
  case h_len => exact hb6
  kstep 5
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hs, wrap, rt, sub_steps]; exact h7
  case h_len => exact hb7
  kstep 2
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hs, wrap, rt, sub_steps]; exact h8
  case h_len => exact hb8
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (simp (config := { zetaDelta := true }) [hs, wrap, rt, sub_steps]; done) | (simpa (config := { zetaDelta := true }) [hs, wrap, rt, sub_steps] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [hs, wrap, rt, sub_steps]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [hs, wrap, rt, sub_steps]; omega) | (simp (config := { zetaDelta := true }) [hs, wrap, rt, sub_steps]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

private theorem from_14 (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 irax : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hirax : t.regs.rax.toBitVec = irax)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp irax x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rdi.toBitVec = b →
      u.regs.rsi.toBitVec = bp →
      (u.dmem =⋆ RetCell (pcAt ext 18) (S - 8#64) ⋆ (M)) →
      Runs ext u (entry ext "jarg") post) :
    Runs ext t (pcAt ext 14) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt ext 18).toBitVec).toInt
  replace hm : _ =⋆ RetCell (pcAt ext 18) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  subst hirax
  sym =>
  kstep 4
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

private theorem from_18 (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 irax v1 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hirax : t.regs.rax.toBitVec = irax)
    (hm : t.dmem =⋆ Word v1 (S + 0x260#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))
    (hk : ∀ u : MachineData, CS u b bp x12 irax x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rdi.toBitVec = b →
      u.regs.rsi.toBitVec = v1 →
      (u.dmem =⋆ RetCell (pcAt ext 22) (S - 8#64) ⋆ (Word v1 (S + 0x260#64) ⋆ (M))) →
      Runs ext u (entry ext "jarg") post) :
    Runs ext t (pcAt ext 18) post := by
  have h1 := mem_perm (Q := Word v1 (S + 0x260#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))) hm (by ac_rfl)
  obtain ⟨bs2, hb2, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Word v1 (S + 0x260#64) ⋆ (M))) hm (by ac_rfl))
  have h2 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb2⟩ ((pcAt ext 22).toBitVec).toInt
  replace hm : _ =⋆ RetCell (pcAt ext 22) (S - 8#64) ⋆ (Word v1 (S + 0x260#64) ⋆ (M)) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  subst hirax
  sym =>
  kstep 2
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h1
  case h_len => exact Int.toBytes_length 8 _
  kstep 2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

private theorem from_22 (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 irax v1 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hirax : t.regs.rax.toBitVec = irax)
    (hm : t.dmem =⋆ Word v1 (S + 0x268#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))
    (hk : ∀ u : MachineData, CS u b irax x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rdi.toBitVec = b →
      u.regs.rsi.toBitVec = v1 →
      (u.dmem =⋆ RetCell (pcAt ext 26) (S - 8#64) ⋆ (Word v1 (S + 0x268#64) ⋆ (M))) →
      Runs ext u (entry ext "jstr") post) :
    Runs ext t (pcAt ext 22) post := by
  have h1 := mem_perm (Q := Word v1 (S + 0x268#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))) hm (by ac_rfl)
  obtain ⟨bs2, hb2, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Word v1 (S + 0x268#64) ⋆ (M))) hm (by ac_rfl))
  have h2 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb2⟩ ((pcAt ext 26).toBitVec).toInt
  replace hm : _ =⋆ RetCell (pcAt ext 26) (S - 8#64) ⋆ (Word v1 (S + 0x268#64) ⋆ (M)) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  subst hirax
  sym =>
  kstep 2
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h1
  case h_len => exact Int.toBytes_length 8 _
  kstep 2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

private theorem from_26 (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 irax v1 v2 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hirax : t.regs.rax.toBitVec = irax)
    (hm : t.dmem =⋆ Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Owned 8 (S + 0x210#64) ⋆ (Word v1 b ⋆ (Word v2 (v1 + 0x720#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))))))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 irax x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rdi.toBitVec = b →
      (u.dmem =⋆ RetCell (pcAt ext 33) (S - 8#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word 0#64 (S + 0x208#64) ⋆ (Word 0#64 (S + 0x200#64) ⋆ (Word v1 b ⋆ (Word v2 (v1 + 0x720#64) ⋆ (M))))))) →
      Runs ext u (Int64.ofBitVec v2) post) :
    Runs ext t (pcAt ext 26) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Owned 8 (S + 0x210#64) ⋆ (Word v1 b ⋆ (Word v2 (v1 + 0x720#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))))))) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ (0#64).toInt
  replace hm : _ =⋆ Word 0#64 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Owned 8 (S + 0x210#64) ⋆ (Word v1 b ⋆ (Word v2 (v1 + 0x720#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))))) := hm
  obtain ⟨bs2, hb2, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x208#64) ⋆ (Word 0#64 (S + 0x200#64) ⋆ (Owned 8 (S + 0x210#64) ⋆ (Word v1 b ⋆ (Word v2 (v1 + 0x720#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))))))) hm (by ac_rfl))
  have h2 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb2⟩ (0#64).toInt
  replace hm : _ =⋆ Word 0#64 (S + 0x208#64) ⋆ (Word 0#64 (S + 0x200#64) ⋆ (Owned 8 (S + 0x210#64) ⋆ (Word v1 b ⋆ (Word v2 (v1 + 0x720#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))))) := hm
  obtain ⟨bs3, hb3, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x210#64) ⋆ (Word 0#64 (S + 0x208#64) ⋆ (Word 0#64 (S + 0x200#64) ⋆ (Word v1 b ⋆ (Word v2 (v1 + 0x720#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))))))) hm (by ac_rfl))
  have h3 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb3⟩ (0#64).toInt
  replace hm : _ =⋆ Word 0#64 (S + 0x210#64) ⋆ (Word 0#64 (S + 0x208#64) ⋆ (Word 0#64 (S + 0x200#64) ⋆ (Word v1 b ⋆ (Word v2 (v1 + 0x720#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))))) := hm
  have h4 := mem_perm (Q := Word v1 b ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word 0#64 (S + 0x208#64) ⋆ (Word 0#64 (S + 0x200#64) ⋆ (Word v2 (v1 + 0x720#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))))))) hm (by ac_rfl)
  have h5 := mem_perm (Q := Word v2 (v1 + 0x720#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word 0#64 (S + 0x208#64) ⋆ (Word 0#64 (S + 0x200#64) ⋆ (Word v1 b ⋆ (Owned 8 (S - 8#64) ⋆ (M))))))) hm (by ac_rfl)
  obtain ⟨bs6, hb6, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word 0#64 (S + 0x208#64) ⋆ (Word 0#64 (S + 0x200#64) ⋆ (Word v1 b ⋆ (Word v2 (v1 + 0x720#64) ⋆ (M))))))) hm (by ac_rfl))
  have h6 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb6⟩ ((pcAt ext 33).toBitVec).toInt
  replace hm : _ =⋆ RetCell (pcAt ext 33) (S - 8#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word 0#64 (S + 0x208#64) ⋆ (Word 0#64 (S + 0x200#64) ⋆ (Word v1 b ⋆ (Word v2 (v1 + 0x720#64) ⋆ (M)))))) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  subst hirax
  sym =>
  kstep 2
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h1
  case h_len => exact hb1
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h2
  case h_len => exact hb2
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h3
  case h_len => exact hb3
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h4
  case h_len => exact Int.toBytes_length 8 _
  kstep 2
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h5
  case h_len => exact Int.toBytes_length 8 _
  kstep 0
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h6
  case h_len => exact hb6
  kstep 0
  tactic =>
  rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl v2]
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

private theorem from_33 (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 irax : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hirax : t.regs.rax.toBitVec = irax)
    (hm : t.dmem =⋆ Owned 8 (S + 0x8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S →
      u.regs.rax.toBitVec = irax →
      (u.dmem =⋆ Word 0#64 (S + 0x8#64) ⋆ (M)) →
      if irax.setWidth 8 = 0#8 then Runs ext u (pcAt ext 56) post else Runs ext u (pcAt ext 36) post) :
    Runs ext t (pcAt ext 33) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ (0#64).toInt
  replace hm : _ =⋆ Word 0#64 (S + 0x8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  subst hirax
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h1
  case h_len => exact hb1
  kstep 2
  tactic =>
  have hr : BitVec.ofNat 8 t.regs.rax.toNat = t.regs.rax.toBitVec.setWidth 8 := by
    apply BitVec.eq_of_toNat_eq; simp
  refine all_ite (fun hc => ?_) (fun hc => ?_)
  · simp (config := { zetaDelta := true }) [wrap, rt, hr] at hc
    refine (ite_eq_left (hc)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)
  · simp (config := { zetaDelta := true }) [wrap, rt, hr] at hc
    refine (ite_eq_right (hc)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

private theorem from_56 (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rdi.toBitVec = x12 →
      u.regs.rsi.toBitVec = x13 →
      u.regs.rdx.toBitVec = bp →
      u.regs.rcx.toBitVec = x14 →
      (u.dmem =⋆ RetCell (pcAt ext 62) (S - 8#64) ⋆ (M)) →
      Runs ext u (entry ext "build_url") post) :
    Runs ext t (pcAt ext 56) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt ext 62).toBitVec).toInt
  replace hm : _ =⋆ RetCell (pcAt ext 62) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 5
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

private theorem from_62 (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 irax v1 v2 v3 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hirax : t.regs.rax.toBitVec = irax)
    (hm : t.dmem =⋆ Word v1 (S + 0x8#64) ⋆ (Word v2 b ⋆ (Word v3 (v2 + 0x730#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rdi.toBitVec = b →
      u.regs.rsi.toBitVec = x15 →
      (u.dmem =⋆ RetCell (pcAt ext 67) (S - 8#64) ⋆ (Word irax (S + 0x8#64) ⋆ (Word v2 b ⋆ (Word v3 (v2 + 0x730#64) ⋆ (M))))) →
      Runs ext u (Int64.ofBitVec v3) post) :
    Runs ext t (pcAt ext 62) post := by
  replace hm := mem_perm (Q := Word v1 (S + 0x8#64) ⋆ (Word v2 b ⋆ (Word v3 (v2 + 0x730#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))))) hm (by ac_rfl)
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, Int.toBytes_length 8 _⟩ (irax).toInt
  replace hm : _ =⋆ Word irax (S + 0x8#64) ⋆ (Word v2 b ⋆ (Word v3 (v2 + 0x730#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))) := hm
  have h2 := mem_perm (Q := Word v2 b ⋆ (Word irax (S + 0x8#64) ⋆ (Word v3 (v2 + 0x730#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))))) hm (by ac_rfl)
  have h3 := mem_perm (Q := Word v3 (v2 + 0x730#64) ⋆ (Word irax (S + 0x8#64) ⋆ (Word v2 b ⋆ (Owned 8 (S - 8#64) ⋆ (M))))) hm (by ac_rfl)
  obtain ⟨bs4, hb4, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Word irax (S + 0x8#64) ⋆ (Word v2 b ⋆ (Word v3 (v2 + 0x730#64) ⋆ (M))))) hm (by ac_rfl))
  have h4 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb4⟩ ((pcAt ext 67).toBitVec).toInt
  replace hm : _ =⋆ RetCell (pcAt ext 67) (S - 8#64) ⋆ (Word irax (S + 0x8#64) ⋆ (Word v2 b ⋆ (Word v3 (v2 + 0x730#64) ⋆ (M)))) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  subst hirax
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h1
  case h_len => exact Int.toBytes_length 8 _
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h2
  case h_len => exact Int.toBytes_length 8 _
  kstep 3
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h3
  case h_len => exact Int.toBytes_length 8 _
  kstep 0
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h4
  case h_len => exact hb4
  kstep 0
  tactic =>
  rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl v3]
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

private theorem from_67 (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 irax v1 v2 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hirax : t.regs.rax.toBitVec = irax)
    (hm : t.dmem =⋆ Owned 8 (S + 0x18#64) ⋆ (Word v1 b ⋆ (Word v2 (v1 + 0x738#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rdi.toBitVec = b →
      u.regs.rsi.toBitVec = x15 →
      (u.dmem =⋆ RetCell (pcAt ext 72) (S - 8#64) ⋆ (Word irax (S + 0x18#64) ⋆ (Word v1 b ⋆ (Word v2 (v1 + 0x738#64) ⋆ (M))))) →
      Runs ext u (Int64.ofBitVec v2) post) :
    Runs ext t (pcAt ext 67) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x18#64) ⋆ (Word v1 b ⋆ (Word v2 (v1 + 0x738#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))))) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ (irax).toInt
  replace hm : _ =⋆ Word irax (S + 0x18#64) ⋆ (Word v1 b ⋆ (Word v2 (v1 + 0x738#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))) := hm
  have h2 := mem_perm (Q := Word v1 b ⋆ (Word irax (S + 0x18#64) ⋆ (Word v2 (v1 + 0x738#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))))) hm (by ac_rfl)
  have h3 := mem_perm (Q := Word v2 (v1 + 0x738#64) ⋆ (Word irax (S + 0x18#64) ⋆ (Word v1 b ⋆ (Owned 8 (S - 8#64) ⋆ (M))))) hm (by ac_rfl)
  obtain ⟨bs4, hb4, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Word irax (S + 0x18#64) ⋆ (Word v1 b ⋆ (Word v2 (v1 + 0x738#64) ⋆ (M))))) hm (by ac_rfl))
  have h4 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb4⟩ ((pcAt ext 72).toBitVec).toInt
  replace hm : _ =⋆ RetCell (pcAt ext 72) (S - 8#64) ⋆ (Word irax (S + 0x18#64) ⋆ (Word v1 b ⋆ (Word v2 (v1 + 0x738#64) ⋆ (M)))) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  subst hirax
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h1
  case h_len => exact hb1
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h2
  case h_len => exact Int.toBytes_length 8 _
  kstep 3
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h3
  case h_len => exact Int.toBytes_length 8 _
  kstep 0
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h4
  case h_len => exact hb4
  kstep 0
  tactic =>
  rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl v2]
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

/-- From entry to the check of the buffer. The strings are copied and the URL is built, or
    an exception is pending and `readRange` returns. -/
theorem setup_strings (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] {d : Nat} {w : World} (out : Outside w ext d)
    {serve : Service} {st : S3State} (pre : OutsideBefore w ext d serve st) (hurl : BuildUrl w ext d)
    (t0 : MachineData) (ra : Int64) {S env jk pos dst jr je jbk buf cap : BitVec 64}
    {bucket key region : List UInt8} {endpoint : Option (List UInt8)} {data : List UInt8} {F : Mem 64 → Prop} {post : MachineState → Prop} {Good : MachineData → List UInt8 → Prop} {Bad : Prop}
    (z1 : 0 ∉ bucket) (z2 : 0 ∉ key) (z3 : 0 ∉ region) (z4 : key.length < 2 ^ 32) (hep : endpoint = none ∨ endpoint = some [])
    (a1 : t0.regs.rdi.toBitVec = env) (a2 : t0.regs.rdx.toBitVec = jbk) (a3 : t0.regs.rcx.toBitVec = jk)
    (a4 : t0.regs.r8.toBitVec = pos) (a5 : t0.regs.r9.toBitVec = dst)
    (j1 : w.JStr jbk (some bucket)) (j2 : w.JStr jk (some key)) (j3 : w.JStr jr (some region))
    (j4 : w.JStr je endpoint) (jb : w.JBuf dst buf cap)
    (hal : S.toNat % 16 = 0) (hdf : t0.df = false) (hs0 : t0.regs.rsp.toBitVec = S + 0x258#64)
    (hmid : ∀ (t : MachineData) {pb pk pr pe pu : BitVec 64} {url : Option (List UInt8)},
      ((url = none ∧ (w.Fails ∨ 0x1fff ≤ (encodeBytes key).length)) ∨ url = some (objectUrl bucket key region)) → t.df = false → t.regs.rsp.toBitVec = S →
      CS t env pr pb pk pe dst → t.regs.rax.toBitVec = cap →
      (t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Saved S t0 ra ⋆ (Word pos (S + 0x10#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Word buf (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word 0#64 (S + 0x200#64) ⋆ (Word 0#64 (S + 0x208#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env false ⋆ (Eq (data.At buf) ⋆ (OStr w pu url ⋆ (MStr w pb bucket ⋆ (MStr w pk key ⋆ (MStr w pr region ⋆ (OStr w pe endpoint ⋆ (w.lib ⋆ (w.Pool ⋆ F))))))))))))))))))))))))) → Runs ext t (pcAt ext 72) post)
    (hm : t0.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 (S + 0x250#64) ⋆ (Owned 8 (S + 0x248#64) ⋆ (Owned 8 (S + 0x240#64) ⋆ (Owned 8 (S + 0x238#64) ⋆ (Owned 8 (S + 0x230#64) ⋆ (Owned 8 (S + 0x228#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Owned 8 (S + 0x210#64) ⋆ (RetCell ra (S + 0x258#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env false ⋆ (Eq (data.At buf) ⋆ (w.lib ⋆ (w.Pool ⋆ F))))))))))))))))))))))))))
    (hfails : w.Fails → Bad)
    (hk : Returns w d t0 ra S env jr je buf data F post Good Bad) :
    Runs ext t0 (pcAt ext 0) post := by
  have hcs : CS t0 t0.regs.rbx.toBitVec t0.regs.rbp.toBitVec t0.regs.r12.toBitVec t0.regs.r13.toBitVec t0.regs.r14.toBitVec t0.regs.r15.toBitVec := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine from_0 ext t0 S t0.regs.rbx.toBitVec t0.regs.rbp.toBitVec t0.regs.r12.toBitVec t0.regs.r13.toBitVec t0.regs.r14.toBitVec t0.regs.r15.toBitVec env t0.regs.rsi.toBitVec jbk jk pos dst (Reserve d (S - 8#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Owned 8 (S + 0x210#64) ⋆ (RetCell ra (S + 0x258#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env false ⋆ (Eq (data.At buf) ⋆ (w.lib ⋆ (w.Pool ⋆ F)))))))))))))))))) _ hs0 hcs a1 rfl a2 a3 a4 a5 (mem_perm hm (by ac_rfl)) ?_
  intro u hcu hdu hur f1 f2 f3 f4 f5 f6 hum
  replace hdu := hdu.trans hdf
  replace hum := mem_perm (Q := RetCell (pcAt ext 14) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((Jvm w env false) ⋆ (w.lib ⋆ (Word pos (S + 0x10#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x228#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x230#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x250#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Owned 8 (S + 0x210#64) ⋆ (RetCell ra (S + 0x258#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ F)))))))))))))))))))))))))) hum (by ac_rfl)
  refine call_fn (P := Jvm w env false) (R := Word pos (S + 0x10#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x228#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x230#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x250#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Owned 8 (S + 0x210#64) ⋆ (RetCell ra (S + 0x258#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ F)))))))))))))))))))))) (pre.jarg (some bucket) false) hal hur hdu (⟨by rw [f2]; exact j1, by rw [f1]⟩) hum ?_
  intro t1 Q hQ hsv hdf hs hm
  replace hcs := hcu.saved hsv
  obtain ⟨pb, hpb⟩ : ∃ p, p = t1.regs.rax.toBitVec := ⟨_, rfl⟩
  obtain ⟨v1, b1, g1, n1, hQ⟩ := hQ
  rw [f1] at hQ
  try rw [← hpb] at hQ
  replace hQ : Q = OStr w pb v1 ⋆ (Jvm w env b1) := hQ
  rw [hQ] at hm
  clear hQ hsv hcu hdu hur hum
  refine from_14 ext t1 S env jk t0.regs.r12.toBitVec t0.regs.r13.toBitVec t0.regs.r14.toBitVec dst pb (OStr w pb v1 ⋆ (Jvm w env b1 ⋆ (Word pos (S + 0x10#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x228#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x230#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x250#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Owned 8 (S + 0x210#64) ⋆ (RetCell ra (S + 0x258#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.lib ⋆ (w.Pool ⋆ F)))))))))))))))))))))))))) _ hs hcs hpb.symm (mem_perm hm (by ac_rfl)) ?_
  intro u hcu hdu hur f1 f2 hum
  replace hdu := hdu.trans hdf
  replace hum := mem_perm (Q := RetCell (pcAt ext 18) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((Jvm w env b1) ⋆ (w.lib ⋆ (OStr w pb v1 ⋆ (Word pos (S + 0x10#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x228#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x230#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x250#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Owned 8 (S + 0x210#64) ⋆ (RetCell ra (S + 0x258#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ F))))))))))))))))))))))))))) hum (by ac_rfl)
  refine call_fn (P := Jvm w env b1) (R := OStr w pb v1 ⋆ (Word pos (S + 0x10#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x228#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x230#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x250#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Owned 8 (S + 0x210#64) ⋆ (RetCell ra (S + 0x258#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ F))))))))))))))))))))))) (pre.jarg (some key) b1) hal hur hdu (⟨by rw [f2]; exact j2, by rw [f1]⟩) hum ?_
  intro t2 Q hQ hsv hdf hs hm
  replace hcs := hcu.saved hsv
  obtain ⟨pk, hpk⟩ : ∃ p, p = t2.regs.rax.toBitVec := ⟨_, rfl⟩
  obtain ⟨v2, b2, g2, n2, hQ⟩ := hQ
  rw [f1] at hQ
  try rw [← hpk] at hQ
  replace hQ : Q = OStr w pk v2 ⋆ (Jvm w env b2) := hQ
  rw [hQ] at hm
  clear hQ hsv hcu hdu hur hum
  refine from_18 ext t2 S env jk pb t0.regs.r13.toBitVec t0.regs.r14.toBitVec dst pk jr (OStr w pk v2 ⋆ (Jvm w env b2 ⋆ (OStr w pb v1 ⋆ (Word pos (S + 0x10#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x228#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x230#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x250#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Owned 8 (S + 0x210#64) ⋆ (RetCell ra (S + 0x258#64) ⋆ (Word je (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.lib ⋆ (w.Pool ⋆ F)))))))))))))))))))))))))) _ hs hcs hpk.symm (mem_perm hm (by ac_rfl)) ?_
  intro u hcu hdu hur f1 f2 hum
  replace hdu := hdu.trans hdf
  replace hum := mem_perm (Q := RetCell (pcAt ext 22) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((Jvm w env b2) ⋆ (w.lib ⋆ (Word jr (S + 0x260#64) ⋆ (OStr w pk v2 ⋆ (OStr w pb v1 ⋆ (Word pos (S + 0x10#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x228#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x230#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x250#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Owned 8 (S + 0x210#64) ⋆ (RetCell ra (S + 0x258#64) ⋆ (Word je (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ F)))))))))))))))))))))))))))) hum (by ac_rfl)
  refine call_fn (P := Jvm w env b2) (R := Word jr (S + 0x260#64) ⋆ (OStr w pk v2 ⋆ (OStr w pb v1 ⋆ (Word pos (S + 0x10#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x228#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x230#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x250#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Owned 8 (S + 0x210#64) ⋆ (RetCell ra (S + 0x258#64) ⋆ (Word je (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ F)))))))))))))))))))))))) (pre.jarg (some region) b2) hal hur hdu (⟨by rw [f2]; exact j3, by rw [f1]⟩) hum ?_
  intro t3 Q hQ hsv hdf hs hm
  replace hcs := hcu.saved hsv
  obtain ⟨pr, hpr⟩ : ∃ p, p = t3.regs.rax.toBitVec := ⟨_, rfl⟩
  obtain ⟨v3, b3, g3, n3, hQ⟩ := hQ
  rw [f1] at hQ
  try rw [← hpr] at hQ
  replace hQ : Q = OStr w pr v3 ⋆ (Jvm w env b3) := hQ
  rw [hQ] at hm
  clear hQ hsv hcu hdu hur hum
  refine from_22 ext t3 S env jk pb pk t0.regs.r14.toBitVec dst pr je (OStr w pr v3 ⋆ (Jvm w env b3 ⋆ (Word jr (S + 0x260#64) ⋆ (OStr w pk v2 ⋆ (OStr w pb v1 ⋆ (Word pos (S + 0x10#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x228#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x230#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x250#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Owned 8 (S + 0x210#64) ⋆ (RetCell ra (S + 0x258#64) ⋆ (Eq (data.At buf) ⋆ (w.lib ⋆ (w.Pool ⋆ F))))))))))))))))))))))))))) _ hs hcs hpr.symm (mem_perm hm (by ac_rfl)) ?_
  intro u hcu hdu hur f1 f2 hum
  replace hdu := hdu.trans hdf
  replace hum := mem_perm (Q := RetCell (pcAt ext 26) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((Jvm w env b3) ⋆ (w.lib ⋆ (Word je (S + 0x268#64) ⋆ (OStr w pr v3 ⋆ (Word jr (S + 0x260#64) ⋆ (OStr w pk v2 ⋆ (OStr w pb v1 ⋆ (Word pos (S + 0x10#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x228#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x230#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x250#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Owned 8 (S + 0x210#64) ⋆ (RetCell ra (S + 0x258#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ F))))))))))))))))))))))))))))) hum (by ac_rfl)
  refine call_fn (P := Jvm w env b3) (R := Word je (S + 0x268#64) ⋆ (OStr w pr v3 ⋆ (Word jr (S + 0x260#64) ⋆ (OStr w pk v2 ⋆ (OStr w pb v1 ⋆ (Word pos (S + 0x10#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x228#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x230#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x250#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Owned 8 (S + 0x210#64) ⋆ (RetCell ra (S + 0x258#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ F))))))))))))))))))))))))) (pre.jstr endpoint b3) hal hur hdu (⟨by rw [f2]; exact j4, by rw [f1]⟩) hum ?_
  intro t4 Q hQ hsv hdf hs hm
  replace hcs := hcu.saved hsv
  obtain ⟨pe, hpe⟩ : ∃ p, p = t4.regs.rax.toBitVec := ⟨_, rfl⟩
  obtain ⟨v4, b4, g4, n4, hQ⟩ := hQ
  rw [f1] at hQ
  try rw [← hpe] at hQ
  replace hQ : Q = OStr w pe v4 ⋆ (Jvm w env b4) := hQ
  rw [hQ] at hm
  clear hQ hsv hcu hdu hur hum
  unfold Jvm at hm
  refine from_26 ext t4 S env pr pb pk t0.regs.r14.toBitVec dst pe w.jniTable w.checkException (OStr w pe v4 ⋆ (Word w.getAddress (w.jniTable + 0x730#64) ⋆ (Word w.getCapacity (w.jniTable + 0x738#64) ⋆ (w.JvmState env b4 ⋆ (Word je (S + 0x268#64) ⋆ (OStr w pr v3 ⋆ (Word jr (S + 0x260#64) ⋆ (OStr w pk v2 ⋆ (OStr w pb v1 ⋆ (Word pos (S + 0x10#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x228#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x230#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x250#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (RetCell ra (S + 0x258#64) ⋆ (Eq (data.At buf) ⋆ (w.lib ⋆ (w.Pool ⋆ F)))))))))))))))))))))))))))) _ hs hcs hpe.symm (mem_perm hm (by ac_rfl)) ?_
  intro u hcu hdu hur f1 hum
  replace hdu := hdu.trans hdf
  replace hum := mem_perm (Q := RetCell (pcAt ext 33) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((Jvm w env b4) ⋆ (w.lib ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word 0#64 (S + 0x208#64) ⋆ (Word 0#64 (S + 0x200#64) ⋆ (OStr w pe v4 ⋆ (Word je (S + 0x268#64) ⋆ (OStr w pr v3 ⋆ (Word jr (S + 0x260#64) ⋆ (OStr w pk v2 ⋆ (OStr w pb v1 ⋆ (Word pos (S + 0x10#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x228#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x230#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x250#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (RetCell ra (S + 0x258#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ F)))))))))))))))))))))))))))))) hum (by unfold Jvm; ac_rfl)
  refine call_fn (P := Jvm w env b4) (R := Word 0#64 (S + 0x210#64) ⋆ (Word 0#64 (S + 0x208#64) ⋆ (Word 0#64 (S + 0x200#64) ⋆ (OStr w pe v4 ⋆ (Word je (S + 0x268#64) ⋆ (OStr w pr v3 ⋆ (Word jr (S + 0x260#64) ⋆ (OStr w pk v2 ⋆ (OStr w pb v1 ⋆ (Word pos (S + 0x10#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x228#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x230#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x250#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (RetCell ra (S + 0x258#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ F)))))))))))))))))))))))))) (pre.checkException b4) hal hur hdu (by rw [f1]) hum ?_
  intro t5 Q hQ hsv hdf hs hm
  replace hcs := hcu.saved hsv
  obtain ⟨hz, hQ⟩ := hQ
  rw [f1] at hQ
  replace hQ : Q = Jvm w env b4 := hQ
  rw [hQ] at hm
  clear hQ hsv hcu hdu hur hum
  refine from_33 ext t5 S env pr pb pk pe dst t5.regs.rax.toBitVec (Jvm w env b4 ⋆ (Owned 8 (S - 8#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word 0#64 (S + 0x208#64) ⋆ (Word 0#64 (S + 0x200#64) ⋆ (OStr w pe v4 ⋆ (Word je (S + 0x268#64) ⋆ (OStr w pr v3 ⋆ (Word jr (S + 0x260#64) ⋆ (OStr w pk v2 ⋆ (OStr w pb v1 ⋆ (Word pos (S + 0x10#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x228#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x230#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x250#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (RetCell ra (S + 0x258#64) ⋆ (Eq (data.At buf) ⋆ (w.lib ⋆ (w.Pool ⋆ F))))))))))))))))))))))))))))) _ hs hcs rfl (mem_perm hm (by ac_rfl)) ?_
  intro u hcu hdu hur f1 hum
  replace hdu := hdu.trans hdf
  split
  · rename_i hc
    obtain rfl : b4 = false := hz.mp hc
    obtain ⟨rfl, e4⟩ := g4 rfl
    replace e4 := e4.symm
    subst e4
    obtain ⟨rfl, rfl⟩ := g3 rfl
    obtain ⟨rfl, rfl⟩ := g2 rfl
    obtain ⟨-, rfl⟩ := g1 rfl
    replace hm := hum
    replace hcs := hcu
    replace hdf := hdu
    have hs := hur
    clear hum hcu hdu hur
    refine from_56 ext u S env pr pb pk pe dst (Word 0#64 (S + 0x8#64) ⋆ (Jvm w env false ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word 0#64 (S + 0x208#64) ⋆ (Word 0#64 (S + 0x200#64) ⋆ (OStr w pe endpoint ⋆ (Word je (S + 0x268#64) ⋆ (OStr w pr (some region) ⋆ (Word jr (S + 0x260#64) ⋆ (OStr w pk (some key) ⋆ (OStr w pb (some bucket) ⋆ (Word pos (S + 0x10#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x228#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x230#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x250#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (RetCell ra (S + 0x258#64) ⋆ (Eq (data.At buf) ⋆ (w.lib ⋆ (w.Pool ⋆ F))))))))))))))))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
    intro u hcu hdu hur f1 f2 f3 f4 hum
    replace hdu := hdu.trans hdf
    replace hum := mem_perm (Q := RetCell (pcAt ext 62) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((OStr w pb (some bucket) ⋆ (OStr w pk (some key) ⋆ (OStr w pr (some region) ⋆ (OStr w pe endpoint)))) ⋆ (w.lib ⋆ (Word 0#64 (S + 0x8#64) ⋆ (Jvm w env false ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word 0#64 (S + 0x208#64) ⋆ (Word 0#64 (S + 0x200#64) ⋆ (Word je (S + 0x268#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word pos (S + 0x10#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x228#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x230#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x250#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (RetCell ra (S + 0x258#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ F))))))))))))))))))))))))))) hum (by ac_rfl)
    refine call_fn (P := OStr w pb (some bucket) ⋆ (OStr w pk (some key) ⋆ (OStr w pr (some region) ⋆ (OStr w pe endpoint)))) (R := Word 0#64 (S + 0x8#64) ⋆ (Jvm w env false ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word 0#64 (S + 0x208#64) ⋆ (Word 0#64 (S + 0x200#64) ⋆ (Word je (S + 0x268#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word pos (S + 0x10#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x228#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x230#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x250#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (RetCell ra (S + 0x258#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ F))))))))))))))))))))))) (hurl bucket key region endpoint z1 z2 z3 z4 hep) hal hur hdu (by rw [f1, f2, f3, f4]; rfl) hum ?_
    intro t6 Q hQ hsv hdf hs hm
    replace hcs := hcu.saved hsv
    obtain ⟨pu, hpu⟩ : ∃ p, p = t6.regs.rax.toBitVec := ⟨_, rfl⟩
    obtain ⟨url, hu, hQ⟩ := hQ
    rw [f1, f2, f3, f4] at hQ
    try rw [← hpu] at hQ
    replace hQ : Q = OStr w pu url ⋆ (MStr w pb bucket ⋆ (MStr w pk key ⋆ (MStr w pr region ⋆ (OStr w pe endpoint)))) := hQ
    rw [hQ] at hm
    clear hQ hsv hcu hdu hur hum
    unfold Jvm at hm
    refine from_62 ext t6 S env pr pb pk pe dst pu 0#64 w.jniTable w.getAddress (OStr w pu url ⋆ (MStr w pb bucket ⋆ (MStr w pk key ⋆ (MStr w pr region ⋆ (OStr w pe endpoint ⋆ (Word w.checkException (w.jniTable + 0x720#64) ⋆ (Word w.getCapacity (w.jniTable + 0x738#64) ⋆ (w.JvmState env false ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word 0#64 (S + 0x208#64) ⋆ (Word 0#64 (S + 0x200#64) ⋆ (Word je (S + 0x268#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word pos (S + 0x10#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x228#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x230#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x250#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (RetCell ra (S + 0x258#64) ⋆ (Eq (data.At buf) ⋆ (w.lib ⋆ (w.Pool ⋆ F))))))))))))))))))))))))))))))) _ hs hcs hpu.symm (mem_perm hm (by ac_rfl)) ?_
    intro u hcu hdu hur f1 f2 hum
    replace hdu := hdu.trans hdf
    replace hum := mem_perm (Q := RetCell (pcAt ext 67) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((Jvm w env false) ⋆ (w.lib ⋆ (Word pu (S + 0x8#64) ⋆ (OStr w pu url ⋆ (MStr w pb bucket ⋆ (MStr w pk key ⋆ (MStr w pr region ⋆ (OStr w pe endpoint ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word 0#64 (S + 0x208#64) ⋆ (Word 0#64 (S + 0x200#64) ⋆ (Word je (S + 0x268#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word pos (S + 0x10#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x228#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x230#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x250#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (RetCell ra (S + 0x258#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ F))))))))))))))))))))))))))))))) hum (by unfold Jvm; ac_rfl)
    refine call_fn (P := Jvm w env false) (R := Word pu (S + 0x8#64) ⋆ (OStr w pu url ⋆ (MStr w pb bucket ⋆ (MStr w pk key ⋆ (MStr w pr region ⋆ (OStr w pe endpoint ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word 0#64 (S + 0x208#64) ⋆ (Word 0#64 (S + 0x200#64) ⋆ (Word je (S + 0x268#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word pos (S + 0x10#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x228#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x230#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x250#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (RetCell ra (S + 0x258#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ F))))))))))))))))))))))))))) (pre.getAddress buf cap) hal hur hdu (⟨by rw [f2]; exact jb, by rw [f1]⟩) hum ?_
    intro t7 Q hQ hsv hdf hs hm
    replace hcs := hcu.saved hsv
    obtain ⟨hb, hQ⟩ := hQ
    rw [f1] at hQ
    replace hQ : Q = Jvm w env false := hQ
    rw [hQ] at hm
    clear hQ hsv hcu hdu hur hum
    unfold Jvm at hm
    refine from_67 ext t7 S env pr pb pk pe dst buf w.jniTable w.getCapacity (Word w.checkException (w.jniTable + 0x720#64) ⋆ (Word w.getAddress (w.jniTable + 0x730#64) ⋆ (w.JvmState env false ⋆ (Word pu (S + 0x8#64) ⋆ (OStr w pu url ⋆ (MStr w pb bucket ⋆ (MStr w pk key ⋆ (MStr w pr region ⋆ (OStr w pe endpoint ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word 0#64 (S + 0x208#64) ⋆ (Word 0#64 (S + 0x200#64) ⋆ (Word je (S + 0x268#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word pos (S + 0x10#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x228#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x230#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x250#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (RetCell ra (S + 0x258#64) ⋆ (Eq (data.At buf) ⋆ (w.lib ⋆ (w.Pool ⋆ F))))))))))))))))))))))))))))))) _ hs hcs hb (mem_perm hm (by ac_rfl)) ?_
    intro u hcu hdu hur f1 f2 hum
    replace hdu := hdu.trans hdf
    replace hum := mem_perm (Q := RetCell (pcAt ext 72) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((Jvm w env false) ⋆ (w.lib ⋆ (Word buf (S + 0x18#64) ⋆ (Word pu (S + 0x8#64) ⋆ (OStr w pu url ⋆ (MStr w pb bucket ⋆ (MStr w pk key ⋆ (MStr w pr region ⋆ (OStr w pe endpoint ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word 0#64 (S + 0x208#64) ⋆ (Word 0#64 (S + 0x200#64) ⋆ (Word je (S + 0x268#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word pos (S + 0x10#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x228#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x230#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x250#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (RetCell ra (S + 0x258#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ F))))))))))))))))))))))))))))))) hum (by unfold Jvm; ac_rfl)
    refine call_fn (P := Jvm w env false) (R := Word buf (S + 0x18#64) ⋆ (Word pu (S + 0x8#64) ⋆ (OStr w pu url ⋆ (MStr w pb bucket ⋆ (MStr w pk key ⋆ (MStr w pr region ⋆ (OStr w pe endpoint ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word 0#64 (S + 0x208#64) ⋆ (Word 0#64 (S + 0x200#64) ⋆ (Word je (S + 0x268#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word pos (S + 0x10#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x228#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x230#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x250#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (RetCell ra (S + 0x258#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ F))))))))))))))))))))))))))) (pre.getCapacity buf cap) hal hur hdu (⟨by rw [f2]; exact jb, by rw [f1]⟩) hum ?_
    intro t8 Q hQ hsv hdf hs hm
    replace hcs := hcu.saved hsv
    obtain ⟨hc, hQ⟩ := hQ
    rw [f1] at hQ
    replace hQ : Q = Jvm w env false := hQ
    rw [hQ] at hm
    clear hQ hsv hcu hdu hur hum
    exact hmid _ hu hdf hs hcs hc (mem_perm hm (by rw [Saved]; ac_rfl))
  · rename_i hc
    replace hm := hum
    replace hcs := hcu
    replace hdf := hdu
    have hs := hur
    clear hum hcu hdu hur
    replace hm := ostr_block w (mem_perm (Q := OStr w pb v1 ⋆ (Word 0#64 (S + 0x8#64) ⋆ (Jvm w env b4 ⋆ (Owned 8 (S - 8#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word 0#64 (S + 0x208#64) ⋆ (Word 0#64 (S + 0x200#64) ⋆ (OStr w pe v4 ⋆ (Word je (S + 0x268#64) ⋆ (OStr w pr v3 ⋆ (Word jr (S + 0x260#64) ⋆ (OStr w pk v2 ⋆ (Word pos (S + 0x10#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x228#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x230#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x250#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (RetCell ra (S + 0x258#64) ⋆ (Eq (data.At buf) ⋆ (w.lib ⋆ (w.Pool ⋆ F)))))))))))))))))))))))))))))) hm (by ac_rfl))
    replace hm := ostr_block w (mem_perm (Q := OStr w pk v2 ⋆ (Block w pb ⋆ (Word 0#64 (S + 0x8#64) ⋆ (Jvm w env b4 ⋆ (Owned 8 (S - 8#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word 0#64 (S + 0x208#64) ⋆ (Word 0#64 (S + 0x200#64) ⋆ (OStr w pe v4 ⋆ (Word je (S + 0x268#64) ⋆ (OStr w pr v3 ⋆ (Word jr (S + 0x260#64) ⋆ (Word pos (S + 0x10#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x228#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x230#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x250#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (RetCell ra (S + 0x258#64) ⋆ (Eq (data.At buf) ⋆ (w.lib ⋆ (w.Pool ⋆ F)))))))))))))))))))))))))))))) hm (by ac_rfl))
    replace hm := ostr_block w (mem_perm (Q := OStr w pr v3 ⋆ (Block w pk ⋆ (Block w pb ⋆ (Word 0#64 (S + 0x8#64) ⋆ (Jvm w env b4 ⋆ (Owned 8 (S - 8#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word 0#64 (S + 0x208#64) ⋆ (Word 0#64 (S + 0x200#64) ⋆ (OStr w pe v4 ⋆ (Word je (S + 0x268#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word pos (S + 0x10#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x228#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x230#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x250#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (RetCell ra (S + 0x258#64) ⋆ (Eq (data.At buf) ⋆ (w.lib ⋆ (w.Pool ⋆ F)))))))))))))))))))))))))))))) hm (by ac_rfl))
    replace hm := ostr_block w (mem_perm (Q := OStr w pe v4 ⋆ (Block w pr ⋆ (Block w pk ⋆ (Block w pb ⋆ (Word 0#64 (S + 0x8#64) ⋆ (Jvm w env b4 ⋆ (Owned 8 (S - 8#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word 0#64 (S + 0x208#64) ⋆ (Word 0#64 (S + 0x200#64) ⋆ (Word je (S + 0x268#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word pos (S + 0x10#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x228#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x230#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x250#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (RetCell ra (S + 0x258#64) ⋆ (Eq (data.At buf) ⋆ (w.lib ⋆ (w.Pool ⋆ F)))))))))))))))))))))))))))))) hm (by ac_rfl))
    replace hm := null_str w (mem_perm (Q := Block w pe ⋆ (Block w pr ⋆ (Block w pk ⋆ (Block w pb ⋆ (Word 0#64 (S + 0x8#64) ⋆ (Jvm w env b4 ⋆ (Owned 8 (S - 8#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word 0#64 (S + 0x208#64) ⋆ (Word 0#64 (S + 0x200#64) ⋆ (Word je (S + 0x268#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word pos (S + 0x10#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x228#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x230#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x250#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (RetCell ra (S + 0x258#64) ⋆ (Eq (data.At buf) ⋆ (w.lib ⋆ (w.Pool ⋆ F)))))))))))))))))))))))))))))) hm (by ac_rfl))
    replace hm := ostr_block w (mem_perm (Q := OStr w 0#64 none ⋆ (Block w pe ⋆ (Block w pr ⋆ (Block w pk ⋆ (Block w pb ⋆ (Word 0#64 (S + 0x8#64) ⋆ (Jvm w env b4 ⋆ (Owned 8 (S - 8#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word 0#64 (S + 0x208#64) ⋆ (Word 0#64 (S + 0x200#64) ⋆ (Word je (S + 0x268#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word pos (S + 0x10#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x228#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x230#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x250#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (RetCell ra (S + 0x258#64) ⋆ (Eq (data.At buf) ⋆ (w.lib ⋆ (w.Pool ⋆ F))))))))))))))))))))))))))))))) hm (by ac_rfl))
    replace hm := word_owned (mem_perm (Q := Word pos (S + 0x10#64) ⋆ (w.Pool ⋆ (Block w 0#64 ⋆ (Block w pe ⋆ (Block w pr ⋆ (Block w pk ⋆ (Block w pb ⋆ (Word 0#64 (S + 0x8#64) ⋆ (Jvm w env b4 ⋆ (Owned 8 (S - 8#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word 0#64 (S + 0x208#64) ⋆ (Word 0#64 (S + 0x200#64) ⋆ (Word je (S + 0x268#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x228#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x230#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x250#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (RetCell ra (S + 0x258#64) ⋆ (Eq (data.At buf) ⋆ (w.lib ⋆ (F)))))))))))))))))))))))))))))))) hm (by ac_rfl))
    replace hm := word_owned (mem_perm (Q := Word 0#64 (S + 0x200#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (w.Pool ⋆ (Block w 0#64 ⋆ (Block w pe ⋆ (Block w pr ⋆ (Block w pk ⋆ (Block w pb ⋆ (Word 0#64 (S + 0x8#64) ⋆ (Jvm w env b4 ⋆ (Owned 8 (S - 8#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word 0#64 (S + 0x208#64) ⋆ (Word je (S + 0x268#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x228#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x230#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x250#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (RetCell ra (S + 0x258#64) ⋆ (Eq (data.At buf) ⋆ (w.lib ⋆ (F)))))))))))))))))))))))))))))))) hm (by ac_rfl))
    replace hm := word_owned (mem_perm (Q := Word 0#64 (S + 0x208#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (w.Pool ⋆ (Block w 0#64 ⋆ (Block w pe ⋆ (Block w pr ⋆ (Block w pk ⋆ (Block w pb ⋆ (Word 0#64 (S + 0x8#64) ⋆ (Jvm w env b4 ⋆ (Owned 8 (S - 8#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word je (S + 0x268#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x228#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x230#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x250#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (RetCell ra (S + 0x258#64) ⋆ (Eq (data.At buf) ⋆ (w.lib ⋆ (F)))))))))))))))))))))))))))))))) hm (by ac_rfl))
    exact release ext out u t0 ra (pu := 0#64) (len := 0#64) (thrown := b4) hal hs hdf hcs rfl (fun e => absurd (hz.mpr e) hc) (fun e => hfails (by
      rcases n4 e with e | e | e
      · rcases n3 e with e | e | e
        · rcases n2 e with e | e | e
          · rcases n1 e with e | e | e
            · cases e
            · exact e
            · cases e.1
          · exact e
          · cases e.1
        · exact e
        · cases e.1
      · exact e
      · exact e.2.elim)) (mem_perm hm (by rw [Saved]; ac_rfl)) hk

private theorem from_72 (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 irax v1 v2 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hirax : t.regs.rax.toBitVec = irax)
    (hm : t.dmem =⋆ Word v1 (S + 0x18#64) ⋆ (Word v2 (S + 0x200#64) ⋆ (M)))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 irax →
      u.df = t.df →
      u.regs.rsp.toBitVec = S →
      u.regs.rax.toBitVec = v1 →
      (u.dmem =⋆ Word v1 (S + 0x200#64) ⋆ (Word v1 (S + 0x18#64) ⋆ (M))) →
      if v1 = 0#64 then Runs ext u (pcAt ext 116) post else Runs ext u (pcAt ext 77) post) :
    Runs ext t (pcAt ext 72) post := by
  have h1 := mem_perm (Q := Word v1 (S + 0x18#64) ⋆ (Word v2 (S + 0x200#64) ⋆ (M))) hm (by ac_rfl)
  replace hm := mem_perm (Q := Word v2 (S + 0x200#64) ⋆ (Word v1 (S + 0x18#64) ⋆ (M))) hm (by ac_rfl)
  have h2 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, Int.toBytes_length 8 _⟩ (v1).toInt
  replace hm : _ =⋆ Word v1 (S + 0x200#64) ⋆ (Word v1 (S + 0x18#64) ⋆ (M)) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  subst hirax
  sym =>
  kstep 2
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h1
  case h_len => exact Int.toBytes_length 8 _
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h2
  case h_len => exact Int.toBytes_length 8 _
  kstep 2
  tactic =>
  refine all_ite (fun hc => ?_) (fun hc => ?_)
  · simp (config := { zetaDelta := true }) [wrap, rt] at hc
    refine (ite_eq_left (by simpa using hc)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)
  · simp (config := { zetaDelta := true }) [wrap, rt] at hc
    refine (ite_eq_right (by simpa using hc)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

private theorem from_77 (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ M)
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S →
      (u.dmem =⋆ M) →
      if x15.toInt ≤ 0 then Runs ext u (pcAt ext 116) post else Runs ext u (pcAt ext 79) post) :
    Runs ext t (pcAt ext 77) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  tactic =>
  have hx := le_zero_iff t.regs.r15.toBitVec
  refine all_ite (fun hc => ?_) (fun hc => ?_)
  · simp (config := { zetaDelta := true }) [wrap, rt] at hc
    refine (ite_eq_left (by simpa using hx.mp (by simpa using hc))).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_)
    all_goals first | (with_reducible assumption) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)
  · simp (config := { zetaDelta := true }) [wrap, rt] at hc
    refine (ite_eq_right (fun e => by have := hx.mpr e; simp_all)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_)
    all_goals first | (with_reducible assumption) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

private theorem from_79 (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 v0 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Word v0 (S + 0x208#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S →
      u.regs.rax.toBitVec = S + 0x100#64 →
      (u.dmem =⋆ Word x15 (S + 0x208#64) ⋆ (M)) →
      Runs ext u (pcAt ext 81) post) :
    Runs ext t (pcAt ext 79) post := by
  replace hm := mem_perm (Q := Word v0 (S + 0x208#64) ⋆ (M)) hm (by ac_rfl)
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, Int.toBytes_length 8 _⟩ (x15).toInt
  replace hm : _ =⋆ Word x15 (S + 0x208#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h1
  case h_len => exact Int.toBytes_length 8 _
  kstep 1
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

private theorem from_81 (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 irax v1 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hirax : t.regs.rax.toBitVec = irax)
    (hm : t.dmem =⋆ Word v1 (S + 0x18#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rdi.toBitVec = irax →
      u.regs.rsi.toBitVec = 0x100#64 →
      u.regs.rdx.toBitVec = x12 →
      u.regs.rcx.toBitVec = bp →
      u.regs.r8.toBitVec = x14 →
      (u.dmem =⋆ RetCell (pcAt ext 88) (S - 8#64) ⋆ (Word irax (S + 0x18#64) ⋆ (M))) →
      Runs ext u (entry ext "build_host") post) :
    Runs ext t (pcAt ext 81) post := by
  replace hm := mem_perm (Q := Word v1 (S + 0x18#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))) hm (by ac_rfl)
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, Int.toBytes_length 8 _⟩ (irax).toInt
  replace hm : _ =⋆ Word irax (S + 0x18#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)) := hm
  obtain ⟨bs2, hb2, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Word irax (S + 0x18#64) ⋆ (M))) hm (by ac_rfl))
  have h2 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb2⟩ ((pcAt ext 88).toBitVec).toInt
  replace hm : _ =⋆ RetCell (pcAt ext 88) (S - 8#64) ⋆ (Word irax (S + 0x18#64) ⋆ (M)) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  subst hirax
  sym =>
  kstep 5
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h1
  case h_len => exact Int.toBytes_length 8 _
  kstep 2
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h2
  case h_len => exact hb2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

private theorem from_88 (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 v0 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Word v0 (S + 0x18#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rdi.toBitVec = v0 →
      (u.dmem =⋆ RetCell (pcAt ext 90) (S - 8#64) ⋆ (Word v0 (S + 0x18#64) ⋆ (M))) →
      Runs ext u (entry ext "curl_pool_acquire") post) :
    Runs ext t (pcAt ext 88) post := by
  have h1 := mem_perm (Q := Word v0 (S + 0x18#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))) hm (by ac_rfl)
  obtain ⟨bs2, hb2, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Word v0 (S + 0x18#64) ⋆ (M))) hm (by ac_rfl))
  have h2 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb2⟩ ((pcAt ext 90).toBitVec).toInt
  replace hm : _ =⋆ RetCell (pcAt ext 90) (S - 8#64) ⋆ (Word v0 (S + 0x18#64) ⋆ (M)) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h1
  case h_len => exact Int.toBytes_length 8 _
  kstep 1
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

private theorem from_90 (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 irax v1 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hirax : t.regs.rax.toBitVec = irax)
    (hm : t.dmem =⋆ Word v1 (S + 0x18#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (M)))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S →
      u.regs.rax.toBitVec = irax →
      (u.dmem =⋆ Word 0#64 (S + 0xf8#64) ⋆ (Word irax (S + 0x18#64) ⋆ (M))) →
      Runs ext u (pcAt ext 92) post) :
    Runs ext t (pcAt ext 90) post := by
  replace hm := mem_perm (Q := Word v1 (S + 0x18#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (M))) hm (by ac_rfl)
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, Int.toBytes_length 8 _⟩ (irax).toInt
  replace hm : _ =⋆ Word irax (S + 0x18#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (M)) := hm
  obtain ⟨bs2, hb2, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0xf8#64) ⋆ (Word irax (S + 0x18#64) ⋆ (M))) hm (by ac_rfl))
  have h2 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb2⟩ (0#64).toInt
  replace hm : _ =⋆ Word 0#64 (S + 0xf8#64) ⋆ (Word irax (S + 0x18#64) ⋆ (M)) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  subst hirax
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h1
  case h_len => exact Int.toBytes_length 8 _
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h2
  case h_len => exact hb2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

private theorem from_92 (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 v0 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Word v0 (S + 0x10#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S →
      u.regs.rdi.toBitVec = S + 0xb0#64 →
      u.regs.rcx.toBitVec = v0 →
      (u.dmem =⋆ Word v0 (S + 0x10#64) ⋆ (M)) →
      Runs ext u (pcAt ext 94) post) :
    Runs ext t (pcAt ext 92) post := by
  have h1 := mem_perm (Q := Word v0 (S + 0x10#64) ⋆ (M)) hm (by ac_rfl)
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h1
  case h_len => exact Int.toBytes_length 8 _
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

private theorem from_94 (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 irdi ircx : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hirdi : t.regs.rdi.toBitVec = irdi)
    (hircx : t.regs.rcx.toBitVec = ircx)
    (hm : t.dmem =⋆ M)
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S →
      u.regs.rdi.toBitVec = irdi →
      u.regs.rcx.toBitVec = ircx →
      u.regs.r8.toBitVec = x15 + ircx - 1#64 →
      (u.dmem =⋆ M) →
      Runs ext u (pcAt ext 95) post) :
    Runs ext t (pcAt ext 94) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  subst hirdi
  subst hircx
  sym =>
  kstep 1
  tactic =>
  refine set_r8 (t := t) fun v g1 g2 g3 g4 g5 g6 g7 => hk v (g3 _ _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) g2 (by rw [g4]) (by rw [g5]) (by rw [g6]) ?_ (by rw [g1]; exact hm)
  rw [g7]
  simp; bv_omega

private theorem from_95 (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (t : MachineData)
    (post : MachineState → Prop)
    (hk : ∀ u : MachineData, u.dmem = t.dmem → u.df = t.df →
      (∀ b bp x12 x13 x14 x15, CS t b bp x12 x13 x14 x15 → CS u b bp x12 x13 x14 x15) →
      u.regs.rsp = t.regs.rsp → u.regs.rdi = t.regs.rdi → u.regs.rcx = t.regs.rcx → u.regs.r8 = t.regs.r8 →
      u.regs.rdx.toBitVec = (pcAt ext 96).toBitVec + 0x5ddb#64 → Runs ext u (pcAt ext 96) post) :
    Runs ext t (pcAt ext 95) post := by
  sym =>
  kstep 1
  tactic =>
  refine set_rdx (t := t) fun v g1 g2 g3 g4 g5 g6 g7 g8 => hk v g1 g2 g3 g4 g5 g6 g7 ?_
  rw [g8]
  simp; try bv_omega

private theorem from_96 (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 irdx irdi ircx ir8 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hirdx : t.regs.rdx.toBitVec = irdx)
    (hirdi : t.regs.rdi.toBitVec = irdi)
    (hircx : t.regs.rcx.toBitVec = ircx)
    (hir8 : t.regs.r8.toBitVec = ir8)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rdi.toBitVec = irdi →
      u.regs.rsi.toBitVec = 0x40#64 →
      u.regs.rdx.toBitVec = irdx →
      u.regs.rcx.toBitVec = ircx →
      u.regs.r8.toBitVec = ir8 →
      (u.dmem =⋆ RetCell (pcAt ext 99) (S - 8#64) ⋆ (M)) →
      Runs ext u (entry ext "snprintf") post) :
    Runs ext t (pcAt ext 96) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt ext 99).toBitVec).toInt
  replace hm : _ =⋆ RetCell (pcAt ext 99) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  subst hirdx
  subst hirdi
  subst hircx
  subst hir8
  sym =>
  kstep 3
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

private theorem from_99 (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 l0 v1 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hl0 : (pcAt ext 101).toBitVec + 0x606a#64 = l0)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Owned 8 (S - 16#64) ⋆ (Word v1 (S + 0x18#64) ⋆ (Owned 8 (S - 24#64) ⋆ (M)))))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 24#64 →
      u.regs.rdi.toBitVec = b →
      u.regs.rsi.toBitVec = v1 →
      u.regs.rdx.toBitVec = S + 0xf8#64 →
      u.regs.rcx.toBitVec = (pcAt ext 106).toBitVec + 0x5dc5#64 →
      u.regs.r8.toBitVec = x12 →
      u.regs.r9.toBitVec = x13 →
      (u.dmem =⋆ RetCell (pcAt ext 109) (S - 24#64) ⋆ (Word bp (S - 16#64) ⋆ (Word l0 (S - 8#64) ⋆ (Word v1 (S + 0x18#64) ⋆ (M))))) →
      Runs ext u (entry ext "sign_and_apply_headers") post) :
    Runs ext t (pcAt ext 99) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Owned 8 (S - 16#64) ⋆ (Word v1 (S + 0x18#64) ⋆ (Owned 8 (S - 24#64) ⋆ (M))))) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ (l0).toInt
  replace hm : _ =⋆ Word l0 (S - 8#64) ⋆ (Owned 8 (S - 16#64) ⋆ (Word v1 (S + 0x18#64) ⋆ (Owned 8 (S - 24#64) ⋆ (M)))) := hm
  obtain ⟨bs2, hb2, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 16#64) ⋆ (Word l0 (S - 8#64) ⋆ (Word v1 (S + 0x18#64) ⋆ (Owned 8 (S - 24#64) ⋆ (M))))) hm (by ac_rfl))
  have h2 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb2⟩ (bp).toInt
  replace hm : _ =⋆ Word bp (S - 16#64) ⋆ (Word l0 (S - 8#64) ⋆ (Word v1 (S + 0x18#64) ⋆ (Owned 8 (S - 24#64) ⋆ (M)))) := hm
  have h3 := mem_perm (Q := Word v1 (S + 0x18#64) ⋆ (Word bp (S - 16#64) ⋆ (Word l0 (S - 8#64) ⋆ (Owned 8 (S - 24#64) ⋆ (M))))) hm (by ac_rfl)
  obtain ⟨bs4, hb4, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 24#64) ⋆ (Word bp (S - 16#64) ⋆ (Word l0 (S - 8#64) ⋆ (Word v1 (S + 0x18#64) ⋆ (M))))) hm (by ac_rfl))
  have h4 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb4⟩ ((pcAt ext 109).toBitVec).toInt
  replace hm : _ =⋆ RetCell (pcAt ext 109) (S - 24#64) ⋆ (Word bp (S - 16#64) ⋆ (Word l0 (S - 8#64) ⋆ (Word v1 (S + 0x18#64) ⋆ (M)))) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 3
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt, BitVec.sub_sub, sub_add28, hl0]; exact h2
  case h_len => exact hb2
  kstep 4
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt, BitVec.sub_sub, sub_add28, hl0]; exact h3
  case h_len => exact Int.toBytes_length 8 _
  kstep 2
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt, BitVec.sub_sub, sub_add28, hl0]; exact h4
  case h_len => exact hb4
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (simp (config := { zetaDelta := true }) [wrap, rt, BitVec.sub_sub, sub_add28, hl0]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt, BitVec.sub_sub, sub_add28, hl0] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt, BitVec.sub_sub, sub_add28, hl0]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt, BitVec.sub_sub, sub_add28, hl0]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt, BitVec.sub_sub, sub_add28, hl0]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

private theorem from_109 (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 irax : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S - 16#64) (hcs : CS t b bp x12 x13 x14 x15)
    (hirax : t.regs.rax.toBitVec = irax)
    (hm : t.dmem =⋆ M)
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S →
      u.regs.rax.toBitVec = irax →
      (u.dmem =⋆ M) →
      if irax.setWidth 32 = 0#32 then Runs ext u (pcAt ext 121) post else Runs ext u (pcAt ext 112) post) :
    Runs ext t (pcAt ext 109) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hirax
  sym =>
  kstep 3
  tactic =>
  have hr : BitVec.ofNat 32 t.regs.rax.toNat = t.regs.rax.toBitVec.setWidth 32 := by
    apply BitVec.eq_of_toNat_eq; simp
  refine all_ite (fun hc => ?_) (fun hc => ?_)
  · simp (config := { zetaDelta := true }) [hs, wrap, rt, hr] at hc
    refine (ite_eq_left (hc)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (simp (config := { zetaDelta := true }) [hs, wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [hs, wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [hs, wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [hs, wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [hs, wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)
  · simp (config := { zetaDelta := true }) [hs, wrap, rt, hr] at hc
    refine (ite_eq_right (hc)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (simp (config := { zetaDelta := true }) [hs, wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [hs, wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [hs, wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [hs, wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [hs, wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

private theorem from_121 (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 v0 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Word v0 (S + 0xf8#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rdi.toBitVec = v0 →
      u.regs.rsi.toBitVec = S + 0xb0#64 →
      (u.dmem =⋆ RetCell (pcAt ext 125) (S - 8#64) ⋆ (Word v0 (S + 0xf8#64) ⋆ (M))) →
      Runs ext u (entry ext "curl_slist_append") post) :
    Runs ext t (pcAt ext 121) post := by
  have h1 := mem_perm (Q := Word v0 (S + 0xf8#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))) hm (by ac_rfl)
  obtain ⟨bs2, hb2, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Word v0 (S + 0xf8#64) ⋆ (M))) hm (by ac_rfl))
  have h2 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb2⟩ ((pcAt ext 125).toBitVec).toInt
  replace hm : _ =⋆ RetCell (pcAt ext 125) (S - 8#64) ⋆ (Word v0 (S + 0xf8#64) ⋆ (M)) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h1
  case h_len => exact Int.toBytes_length 8 _
  kstep 1
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

private theorem from_125 (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 irax : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hirax : t.regs.rax.toBitVec = irax)
    (hm : t.dmem =⋆ M)
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 irax →
      u.df = t.df →
      u.regs.rsp.toBitVec = S →
      u.regs.rax.toBitVec = irax →
      (u.dmem =⋆ M) →
      if irax = 0#64 then Runs ext u (pcAt ext 160) post else Runs ext u (pcAt ext 128) post) :
    Runs ext t (pcAt ext 125) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  subst hirax
  sym =>
  kstep 3
  tactic =>
  refine all_ite (fun hc => ?_) (fun hc => ?_)
  · simp (config := { zetaDelta := true }) [wrap, rt] at hc
    refine (ite_eq_left (by simpa using hc)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)
  · simp (config := { zetaDelta := true }) [wrap, rt] at hc
    refine (ite_eq_right (by simpa using hc)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

private theorem from_128 (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 irax v1 v2 v3 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hirax : t.regs.rax.toBitVec = irax)
    (hm : t.dmem =⋆ Word v1 (S + 0xf8#64) ⋆ (Word v2 (S + 0x8#64) ⋆ (Word v3 (S + 0x18#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rdi.toBitVec = v3 →
      u.regs.rsi.toBitVec = 0x2712#64 →
      u.regs.rdx.toBitVec = v2 →
      (u.dmem =⋆ RetCell (pcAt ext 134) (S - 8#64) ⋆ (Word irax (S + 0xf8#64) ⋆ (Word v2 (S + 0x8#64) ⋆ (Word v3 (S + 0x18#64) ⋆ (M))))) →
      Runs ext u (entry ext "curl_easy_setopt") post) :
    Runs ext t (pcAt ext 128) post := by
  replace hm := mem_perm (Q := Word v1 (S + 0xf8#64) ⋆ (Word v2 (S + 0x8#64) ⋆ (Word v3 (S + 0x18#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))))) hm (by ac_rfl)
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, Int.toBytes_length 8 _⟩ (irax).toInt
  replace hm : _ =⋆ Word irax (S + 0xf8#64) ⋆ (Word v2 (S + 0x8#64) ⋆ (Word v3 (S + 0x18#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))) := hm
  have h2 := mem_perm (Q := Word v2 (S + 0x8#64) ⋆ (Word irax (S + 0xf8#64) ⋆ (Word v3 (S + 0x18#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))))) hm (by ac_rfl)
  have h3 := mem_perm (Q := Word v3 (S + 0x18#64) ⋆ (Word irax (S + 0xf8#64) ⋆ (Word v2 (S + 0x8#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))))) hm (by ac_rfl)
  obtain ⟨bs4, hb4, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Word irax (S + 0xf8#64) ⋆ (Word v2 (S + 0x8#64) ⋆ (Word v3 (S + 0x18#64) ⋆ (M))))) hm (by ac_rfl))
  have h4 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb4⟩ ((pcAt ext 134).toBitVec).toInt
  replace hm : _ =⋆ RetCell (pcAt ext 134) (S - 8#64) ⋆ (Word irax (S + 0xf8#64) ⋆ (Word v2 (S + 0x8#64) ⋆ (Word v3 (S + 0x18#64) ⋆ (M)))) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  subst hirax
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h1
  case h_len => exact Int.toBytes_length 8 _
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h2
  case h_len => exact Int.toBytes_length 8 _
  kstep 2
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h3
  case h_len => exact Int.toBytes_length 8 _
  kstep 2
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h4
  case h_len => exact hb4
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

private theorem from_134 (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 v0 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Word v0 (S + 0x18#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 v0 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rdi.toBitVec = v0 →
      u.regs.rsi.toBitVec = 0x2727#64 →
      u.regs.rdx.toBitVec = x15 →
      (u.dmem =⋆ RetCell (pcAt ext 140) (S - 8#64) ⋆ (Word v0 (S + 0x18#64) ⋆ (M))) →
      Runs ext u (entry ext "curl_easy_setopt") post) :
    Runs ext t (pcAt ext 134) post := by
  have h1 := mem_perm (Q := Word v0 (S + 0x18#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))) hm (by ac_rfl)
  obtain ⟨bs2, hb2, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Word v0 (S + 0x18#64) ⋆ (M))) hm (by ac_rfl))
  have h2 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb2⟩ ((pcAt ext 140).toBitVec).toInt
  replace hm : _ =⋆ RetCell (pcAt ext 140) (S - 8#64) ⋆ (Word v0 (S + 0x18#64) ⋆ (M)) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 3
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h1
  case h_len => exact Int.toBytes_length 8 _
  kstep 3
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

private theorem from_140 (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (t : MachineData)
    (post : MachineState → Prop)
    (hk : ∀ u : MachineData, u.dmem = t.dmem → u.df = t.df →
      (∀ b bp x12 x13 x14 x15, CS t b bp x12 x13 x14 x15 → CS u b bp x12 x13 x14 x15) →
      u.regs.rsp = t.regs.rsp → u.regs.rdi = t.regs.rdi → u.regs.rcx = t.regs.rcx → u.regs.r8 = t.regs.r8 →
      u.regs.rdx.toBitVec = (pcAt ext 141).toBitVec + 0x15c2#64 → Runs ext u (pcAt ext 141) post) :
    Runs ext t (pcAt ext 140) post := by
  sym =>
  kstep 1
  tactic =>
  refine set_rdx (t := t) fun v g1 g2 g3 g4 g5 g6 g7 g8 => hk v g1 g2 g3 g4 g5 g6 g7 ?_
  rw [g8]
  simp; try bv_omega

private theorem from_141 (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 irdx : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hirdx : t.regs.rdx.toBitVec = irdx)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rdi.toBitVec = x15 →
      u.regs.rsi.toBitVec = 0x4e2b#64 →
      u.regs.rdx.toBitVec = irdx →
      (u.dmem =⋆ RetCell (pcAt ext 145) (S - 8#64) ⋆ (M)) →
      Runs ext u (entry ext "curl_easy_setopt") post) :
    Runs ext t (pcAt ext 141) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt ext 145).toBitVec).toInt
  replace hm : _ =⋆ RetCell (pcAt ext 145) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  subst hirdx
  sym =>
  kstep 4
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

private theorem from_145 (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rdi.toBitVec = x15 →
      u.regs.rsi.toBitVec = 0x2711#64 →
      u.regs.rdx.toBitVec = S + 0x200#64 →
      (u.dmem =⋆ RetCell (pcAt ext 150) (S - 8#64) ⋆ (M)) →
      Runs ext u (entry ext "curl_easy_setopt") post) :
    Runs ext t (pcAt ext 145) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt ext 150).toBitVec).toInt
  replace hm : _ =⋆ RetCell (pcAt ext 150) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 5
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

private theorem from_150 (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rdi.toBitVec = x15 →
      (u.dmem =⋆ RetCell (pcAt ext 152) (S - 8#64) ⋆ (M)) →
      Runs ext u (entry ext "curl_easy_perform") post) :
    Runs ext t (pcAt ext 150) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt ext 152).toBitVec).toInt
  replace hm : _ =⋆ RetCell (pcAt ext 152) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

/-- From the check of the buffer to the return. -/
theorem from_buffer (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] {e : Nat} {w : World}
    {serve : Service} {st : S3State} (out : Outside w ext (e + 32)) (pre : OutsideBefore w ext (e + 32) serve st)
    {Signed : List UInt8 → List UInt8 → List UInt8 → List (List UInt8) → Prop} {Refuses : List UInt8 → List UInt8 → List UInt8 → Prop}
    (sign : Signs w ext e Signed Refuses) (he : e ≤ 2 ^ 32) (t t0 : MachineData) (ra : Int64)
    {S env dst jr je buf cap pb pk pr pe pu pos : BitVec 64} {msg msg2 : List UInt8}
    {bucket key region : List UInt8} {endpoint url : Option (List UInt8)} {data : List UInt8} {position : Nat} {F : Mem 64 → Prop} {post : MachineState → Prop} {Good : MachineData → List UInt8 → Prop} {Bad : Prop}
    (hbad : w.Lit ((pcAt ext 118).toBitVec + 0x5e55#64) msg) (hmem : w.Lit ((pcAt ext 162).toBitVec + 0x5b1b#64) msg2)
    (hfr : w.Lit ((pcAt ext 96).toBitVec + 0x5ddb#64) (ascii "Range: bytes=%lld-%lld"))
    (hsha : w.Lit ((pcAt ext 101).toBitVec + 0x606a#64) emptySha)
    (hget : w.Lit ((pcAt ext 106).toBitVec + 0x5dc5#64) (ascii "GET"))
    (hfmt : w.Lit ((pcAt ext 178).toBitVec + 0x5c85#64) (ascii "GET %s: HTTP %ld"))
    (hsink : (pcAt ext 141).toBitVec + 0x15c2#64 = w.sinkWrite)
    (hlen : data.length = cap.toInt.toNat) (hpos : pos = .ofNat 64 position)
    (hbound : position + data.length ≤ 2 ^ 63) (hposb : position < 2 ^ 63)
    (hu : ((url = none ∧ (w.Fails ∨ 0x1fff ≤ (encodeBytes key).length)) ∨ url = some (objectUrl bucket key region)))
    (z1 : 0 ∉ bucket) (z2 : 0 ∉ key) (z3 : 0 ∉ region) (z4 : bucket.length < 2 ^ 32) (z5 : key.length < 2 ^ 32) (z6 : region.length < 2 ^ 32)
    (hep : endpoint = none ∨ endpoint = some [])
    (hbig : 0x4000 ≤ S.toNat)
    (hal : S.toNat % 16 = 0) (hs : t.regs.rsp.toBitVec = S) (hdf : t.df = false)
    (hcs : CS t env pr pb pk pe dst) (hc : t.regs.rax.toBitVec = cap)
    (hgood : 0 < data.length → ∀ {v url : Option (List UInt8)} {lines lines2 : List (List UInt8)} {chunks : List (List UInt8)} {rest : List UInt8}
      {s2 a : BitVec 64} {s : MachineData}, ((v = none ∧ w.Fails) ∨ v = url) → ((url = none ∧ (w.Fails ∨ 0x1fff ≤ (encodeBytes key).length)) ∨ url = some (objectUrl bucket key region)) →
      lines2 = lines ++ [rangeLine position (position + data.length - 1)] → (∀ l ∈ lines, (parseHeader l).1 ≠ hdrRange) →
      (receive data.length chunks ++ rest).length = data.length →
      (a.setWidth 32 = 0#32 → ∃ url, v = some url ∧ ∀ req, curlRequest url lines2 = some req →
          s2.toNat = (serve st req).1.status ∧ CurlDelivers (serve st req).1 chunks) →
      (a.setWidth 32 = 0#32 ∧ s2 = 206#64) →
      s.regs.rax.toBitVec = ((BitVec.ofNat 64 (receive data.length chunks).length).setWidth 32).setWidth 64 →
      Good s (receive data.length chunks ++ rest))
    (hfails : w.Fails → Bad) (hbuffer : buf = 0#64 ∨ data.length = 0 → Bad) (hrefuses : Refuses bucket key region → Bad)
    (hlong : 0x1fff ≤ (encodeBytes key).length → Bad)
    (hreq : ∀ lines, ∃ req, curlRequest (objectUrl bucket key region) lines = some req)
    (hanswer : ∀ lines req, Signed bucket key region lines →
      curlRequest (objectUrl bucket key region) (lines ++ [rangeLine position (position + data.length - 1)]) = some req →
      (serve st req).1.status ≠ 206 → Bad)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Saved S t0 ra ⋆ (Word pos (S + 0x10#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Word buf (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word 0#64 (S + 0x200#64) ⋆ (Word 0#64 (S + 0x208#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env false ⋆ (Eq (data.At buf) ⋆ (OStr w pu url ⋆ (MStr w pb bucket ⋆ (MStr w pk key ⋆ (MStr w pr region ⋆ (OStr w pe endpoint ⋆ (w.lib ⋆ (w.Pool ⋆ F)))))))))))))))))))))))))
    (hk : Returns w (e + 32) t0 ra S env jr je buf data F post Good Bad) :
    Runs ext t (pcAt ext 72) post := by
  refine from_72 ext t S env pr pb pk pe dst cap buf 0#64 (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Saved S t0 ra ⋆ (Word pos (S + 0x10#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word 0#64 (S + 0x208#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env false ⋆ (Eq (data.At buf) ⋆ (OStr w pu url ⋆ (MStr w pb bucket ⋆ (MStr w pk key ⋆ (MStr w pr region ⋆ (OStr w pe endpoint ⋆ (w.lib ⋆ (w.Pool ⋆ F))))))))))))))))))))))) _ hs hcs hc (mem_perm hm (by ac_rfl)) ?_
  intro u hcu hdu hur f1 hum
  replace hdu := hdu.trans hdf
  split
  · rename_i hb0
    replace hum := ostr_block w (mem_perm (Q := OStr w pu url ⋆ (Word buf (S + 0x200#64) ⋆ (Word buf (S + 0x18#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Saved S t0 ra ⋆ (Word pos (S + 0x10#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word 0#64 (S + 0x208#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env false ⋆ (Eq (data.At buf) ⋆ (MStr w pb bucket ⋆ (MStr w pk key ⋆ (MStr w pr region ⋆ (OStr w pe endpoint ⋆ (w.lib ⋆ (w.Pool ⋆ F))))))))))))))))))))))))) hum (by ac_rfl))
    replace hum := mstr_block w (mem_perm (Q := MStr w pb bucket ⋆ (Block w pu ⋆ (Word buf (S + 0x200#64) ⋆ (Word buf (S + 0x18#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Saved S t0 ra ⋆ (Word pos (S + 0x10#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word 0#64 (S + 0x208#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env false ⋆ (Eq (data.At buf) ⋆ (MStr w pk key ⋆ (MStr w pr region ⋆ (OStr w pe endpoint ⋆ (w.lib ⋆ (w.Pool ⋆ F))))))))))))))))))))))))) hum (by ac_rfl))
    replace hum := mstr_block w (mem_perm (Q := MStr w pk key ⋆ (Block w pb ⋆ (Block w pu ⋆ (Word buf (S + 0x200#64) ⋆ (Word buf (S + 0x18#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Saved S t0 ra ⋆ (Word pos (S + 0x10#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word 0#64 (S + 0x208#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env false ⋆ (Eq (data.At buf) ⋆ (MStr w pr region ⋆ (OStr w pe endpoint ⋆ (w.lib ⋆ (w.Pool ⋆ F))))))))))))))))))))))))) hum (by ac_rfl))
    replace hum := mstr_block w (mem_perm (Q := MStr w pr region ⋆ (Block w pk ⋆ (Block w pb ⋆ (Block w pu ⋆ (Word buf (S + 0x200#64) ⋆ (Word buf (S + 0x18#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Saved S t0 ra ⋆ (Word pos (S + 0x10#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word 0#64 (S + 0x208#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env false ⋆ (Eq (data.At buf) ⋆ (OStr w pe endpoint ⋆ (w.lib ⋆ (w.Pool ⋆ F))))))))))))))))))))))))) hum (by ac_rfl))
    replace hum := ostr_block w (mem_perm (Q := OStr w pe endpoint ⋆ (Block w pr ⋆ (Block w pk ⋆ (Block w pb ⋆ (Block w pu ⋆ (Word buf (S + 0x200#64) ⋆ (Word buf (S + 0x18#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Saved S t0 ra ⋆ (Word pos (S + 0x10#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word 0#64 (S + 0x208#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env false ⋆ (Eq (data.At buf) ⋆ (w.lib ⋆ (w.Pool ⋆ F))))))))))))))))))))))))) hum (by ac_rfl))
    replace hum := word_owned (mem_perm (Q := Word pos (S + 0x10#64) ⋆ (w.Pool ⋆ (Block w pe ⋆ (Block w pr ⋆ (Block w pk ⋆ (Block w pb ⋆ (Block w pu ⋆ (Word buf (S + 0x200#64) ⋆ (Word buf (S + 0x18#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Saved S t0 ra ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word 0#64 (S + 0x208#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env false ⋆ (Eq (data.At buf) ⋆ (w.lib ⋆ (F)))))))))))))))))))))))))) hum (by ac_rfl))
    replace hum := word_owned (mem_perm (Q := Word buf (S + 0x18#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (w.Pool ⋆ (Block w pe ⋆ (Block w pr ⋆ (Block w pk ⋆ (Block w pb ⋆ (Block w pu ⋆ (Word buf (S + 0x200#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Saved S t0 ra ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word 0#64 (S + 0x208#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env false ⋆ (Eq (data.At buf) ⋆ (w.lib ⋆ (F)))))))))))))))))))))))))) hum (by ac_rfl))
    replace hum := word_owned (mem_perm (Q := Word buf (S + 0x200#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (w.Pool ⋆ (Block w pe ⋆ (Block w pr ⋆ (Block w pk ⋆ (Block w pb ⋆ (Block w pu ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Saved S t0 ra ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word 0#64 (S + 0x208#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env false ⋆ (Eq (data.At buf) ⋆ (w.lib ⋆ (F)))))))))))))))))))))))))) hum (by ac_rfl))
    replace hum := word_owned (mem_perm (Q := Word 0#64 (S + 0x208#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (w.Pool ⋆ (Block w pe ⋆ (Block w pr ⋆ (Block w pk ⋆ (Block w pb ⋆ (Block w pu ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Saved S t0 ra ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env false ⋆ (Eq (data.At buf) ⋆ (w.lib ⋆ (F)))))))))))))))))))))))))) hum (by ac_rfl))
    exact bad_buffer ext out u t0 ra (pu := pu) (len := 0#64) hbad hal hur hdu hcu (mem_perm hum (by ac_rfl)) (hbuffer (.inl hb0)) hk
  replace hm := hum
  replace hcs := hcu
  replace hdf := hdu
  have hs := hur
  clear hum hcu hdu hur
  refine from_77 ext u S env pr pb pk pe cap (Word buf (S + 0x200#64) ⋆ (Word buf (S + 0x18#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Saved S t0 ra ⋆ (Word pos (S + 0x10#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word 0#64 (S + 0x208#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env false ⋆ (Eq (data.At buf) ⋆ (OStr w pu url ⋆ (MStr w pb bucket ⋆ (MStr w pk key ⋆ (MStr w pr region ⋆ (OStr w pe endpoint ⋆ (w.lib ⋆ (w.Pool ⋆ F))))))))))))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro u hcu hdu hur hum
  replace hdu := hdu.trans hdf
  split
  · rename_i hc0
    replace hum := ostr_block w (mem_perm (Q := OStr w pu url ⋆ (Word buf (S + 0x200#64) ⋆ (Word buf (S + 0x18#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Saved S t0 ra ⋆ (Word pos (S + 0x10#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word 0#64 (S + 0x208#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env false ⋆ (Eq (data.At buf) ⋆ (MStr w pb bucket ⋆ (MStr w pk key ⋆ (MStr w pr region ⋆ (OStr w pe endpoint ⋆ (w.lib ⋆ (w.Pool ⋆ F))))))))))))))))))))))))) hum (by ac_rfl))
    replace hum := mstr_block w (mem_perm (Q := MStr w pb bucket ⋆ (Block w pu ⋆ (Word buf (S + 0x200#64) ⋆ (Word buf (S + 0x18#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Saved S t0 ra ⋆ (Word pos (S + 0x10#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word 0#64 (S + 0x208#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env false ⋆ (Eq (data.At buf) ⋆ (MStr w pk key ⋆ (MStr w pr region ⋆ (OStr w pe endpoint ⋆ (w.lib ⋆ (w.Pool ⋆ F))))))))))))))))))))))))) hum (by ac_rfl))
    replace hum := mstr_block w (mem_perm (Q := MStr w pk key ⋆ (Block w pb ⋆ (Block w pu ⋆ (Word buf (S + 0x200#64) ⋆ (Word buf (S + 0x18#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Saved S t0 ra ⋆ (Word pos (S + 0x10#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word 0#64 (S + 0x208#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env false ⋆ (Eq (data.At buf) ⋆ (MStr w pr region ⋆ (OStr w pe endpoint ⋆ (w.lib ⋆ (w.Pool ⋆ F))))))))))))))))))))))))) hum (by ac_rfl))
    replace hum := mstr_block w (mem_perm (Q := MStr w pr region ⋆ (Block w pk ⋆ (Block w pb ⋆ (Block w pu ⋆ (Word buf (S + 0x200#64) ⋆ (Word buf (S + 0x18#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Saved S t0 ra ⋆ (Word pos (S + 0x10#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word 0#64 (S + 0x208#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env false ⋆ (Eq (data.At buf) ⋆ (OStr w pe endpoint ⋆ (w.lib ⋆ (w.Pool ⋆ F))))))))))))))))))))))))) hum (by ac_rfl))
    replace hum := ostr_block w (mem_perm (Q := OStr w pe endpoint ⋆ (Block w pr ⋆ (Block w pk ⋆ (Block w pb ⋆ (Block w pu ⋆ (Word buf (S + 0x200#64) ⋆ (Word buf (S + 0x18#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Saved S t0 ra ⋆ (Word pos (S + 0x10#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word 0#64 (S + 0x208#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env false ⋆ (Eq (data.At buf) ⋆ (w.lib ⋆ (w.Pool ⋆ F))))))))))))))))))))))))) hum (by ac_rfl))
    replace hum := word_owned (mem_perm (Q := Word pos (S + 0x10#64) ⋆ (w.Pool ⋆ (Block w pe ⋆ (Block w pr ⋆ (Block w pk ⋆ (Block w pb ⋆ (Block w pu ⋆ (Word buf (S + 0x200#64) ⋆ (Word buf (S + 0x18#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Saved S t0 ra ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word 0#64 (S + 0x208#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env false ⋆ (Eq (data.At buf) ⋆ (w.lib ⋆ (F)))))))))))))))))))))))))) hum (by ac_rfl))
    replace hum := word_owned (mem_perm (Q := Word buf (S + 0x18#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (w.Pool ⋆ (Block w pe ⋆ (Block w pr ⋆ (Block w pk ⋆ (Block w pb ⋆ (Block w pu ⋆ (Word buf (S + 0x200#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Saved S t0 ra ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word 0#64 (S + 0x208#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env false ⋆ (Eq (data.At buf) ⋆ (w.lib ⋆ (F)))))))))))))))))))))))))) hum (by ac_rfl))
    replace hum := word_owned (mem_perm (Q := Word buf (S + 0x200#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (w.Pool ⋆ (Block w pe ⋆ (Block w pr ⋆ (Block w pk ⋆ (Block w pb ⋆ (Block w pu ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Saved S t0 ra ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word 0#64 (S + 0x208#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env false ⋆ (Eq (data.At buf) ⋆ (w.lib ⋆ (F)))))))))))))))))))))))))) hum (by ac_rfl))
    replace hum := word_owned (mem_perm (Q := Word 0#64 (S + 0x208#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (w.Pool ⋆ (Block w pe ⋆ (Block w pr ⋆ (Block w pk ⋆ (Block w pb ⋆ (Block w pu ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Saved S t0 ra ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env false ⋆ (Eq (data.At buf) ⋆ (w.lib ⋆ (F)))))))))))))))))))))))))) hum (by ac_rfl))
    exact bad_buffer ext out u t0 ra (pu := pu) (len := 0#64) hbad hal hur hdu hcu (mem_perm hum (by ac_rfl)) (hbuffer (.inr (by rw [hlen]; exact Int.toNat_eq_zero.mpr hc0))) hk
  rename_i hcap
  replace hm := hum
  replace hcs := hcu
  replace hdf := hdu
  have hs := hur
  clear hum hcu hdu hur
  obtain ⟨hn, hcapv⟩ : 0 < data.length ∧ cap = BitVec.ofNat 64 data.length := pos_cap hlen (by omega)
  clear hc
  subst hcapv
  refine from_79 ext u S env pr pb pk pe (BitVec.ofNat 64 data.length) 0#64 (Word buf (S + 0x200#64) ⋆ (Word buf (S + 0x18#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Saved S t0 ra ⋆ (Word pos (S + 0x10#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env false ⋆ (Eq (data.At buf) ⋆ (OStr w pu url ⋆ (MStr w pb bucket ⋆ (MStr w pk key ⋆ (MStr w pr region ⋆ (OStr w pe endpoint ⋆ (w.lib ⋆ (w.Pool ⋆ F)))))))))))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro u hcu hdu hur f1 hum
  replace hdu := hdu.trans hdf
  have hrax := f1
  replace hm := hum
  replace hcs := hcu
  replace hdf := hdu
  have hs := hur
  clear hum hcu hdu hur
  refine from_81 ext u S env pr pb pk pe (BitVec.ofNat 64 data.length) (S + 0x100#64) buf (Word (BitVec.ofNat 64 data.length) (S + 0x208#64) ⋆ (Word buf (S + 0x200#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Saved S t0 ra ⋆ (Word pos (S + 0x10#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env false ⋆ (Eq (data.At buf) ⋆ (OStr w pu url ⋆ (MStr w pb bucket ⋆ (MStr w pk key ⋆ (MStr w pr region ⋆ (OStr w pe endpoint ⋆ (w.lib ⋆ (w.Pool ⋆ F))))))))))))))))))))))) _ hs hcs hrax (mem_perm hm (by ac_rfl)) ?_
  intro u hcu hdu hur f1 f2 f3 f4 f5 hum
  replace hdu := hdu.trans hdf
  replace hum := mem_perm (Q := RetCell (pcAt ext 88) (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ ((Owned 256 (S + 0x100#64) ⋆ (MStr w pb bucket ⋆ (MStr w pr region ⋆ (OStr w pe endpoint)))) ⋆ (w.lib ⋆ (Word (S + 0x100#64) (S + 0x18#64) ⋆ (Word (BitVec.ofNat 64 data.length) (S + 0x208#64) ⋆ (Word buf (S + 0x200#64) ⋆ (Saved S t0 ra ⋆ (Word pos (S + 0x10#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env false ⋆ (Eq (data.At buf) ⋆ (OStr w pu url ⋆ (MStr w pk key ⋆ (w.Pool ⋆ F)))))))))))))))))))))) hum (by ac_rfl)
  refine call_fn (P := Owned 256 (S + 0x100#64) ⋆ (MStr w pb bucket ⋆ (MStr w pr region ⋆ (OStr w pe endpoint)))) (R := Word (S + 0x100#64) (S + 0x18#64) ⋆ (Word (BitVec.ofNat 64 data.length) (S + 0x208#64) ⋆ (Word buf (S + 0x200#64) ⋆ (Saved S t0 ra ⋆ (Word pos (S + 0x10#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env false ⋆ (Eq (data.At buf) ⋆ (OStr w pu url ⋆ (MStr w pk key ⋆ (w.Pool ⋆ F)))))))))))))))))) (pre.build_host bucket region endpoint z1 z3 z4 z6 hep) hal hur hdu (⟨f2, by rw [f1, f3, f4, f5]⟩) hum ?_
  intro t1 Q hQ hsv hdf hs hm
  replace hcs := hcu.saved hsv
  obtain ⟨host, hhl, hh0, hQ⟩ := hQ
  rw [f1, f3, f4, f5] at hQ
  replace hQ : Q = Eq (host.At (S + 0x100#64)) ⋆ (MStr w pb bucket ⋆ (MStr w pr region ⋆ (OStr w pe endpoint))) := hQ
  rw [hQ] at hm
  clear hQ hsv hcu hdu hur hum
  refine from_88 ext t1 S env pr pb pk pe (BitVec.ofNat 64 data.length) (S + 0x100#64) (Eq (host.At (S + 0x100#64)) ⋆ (MStr w pb bucket ⋆ (MStr w pr region ⋆ (OStr w pe endpoint ⋆ (Word (BitVec.ofNat 64 data.length) (S + 0x208#64) ⋆ (Word buf (S + 0x200#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Saved S t0 ra ⋆ (Word pos (S + 0x10#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env false ⋆ (Eq (data.At buf) ⋆ (OStr w pu url ⋆ (MStr w pk key ⋆ (w.lib ⋆ (w.Pool ⋆ F))))))))))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro u hcu hdu hur f1 hum
  replace hdu := hdu.trans hdf
  replace hum := mem_perm (Q := RetCell (pcAt ext 90) (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ ((w.Pool ⋆ Eq (host.At (S + 0x100#64))) ⋆ (w.lib ⋆ (Word (S + 0x100#64) (S + 0x18#64) ⋆ (MStr w pb bucket ⋆ (MStr w pr region ⋆ (OStr w pe endpoint ⋆ (Word (BitVec.ofNat 64 data.length) (S + 0x208#64) ⋆ (Word buf (S + 0x200#64) ⋆ (Saved S t0 ra ⋆ (Word pos (S + 0x10#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env false ⋆ (Eq (data.At buf) ⋆ (OStr w pu url ⋆ (MStr w pk key ⋆ (F))))))))))))))))))))))))) hum (by ac_rfl)
  refine call_fn (P := w.Pool ⋆ Eq (host.At (S + 0x100#64))) (R := Word (S + 0x100#64) (S + 0x18#64) ⋆ (MStr w pb bucket ⋆ (MStr w pr region ⋆ (OStr w pe endpoint ⋆ (Word (BitVec.ofNat 64 data.length) (S + 0x208#64) ⋆ (Word buf (S + 0x200#64) ⋆ (Saved S t0 ra ⋆ (Word pos (S + 0x10#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env false ⋆ (Eq (data.At buf) ⋆ (OStr w pu url ⋆ (MStr w pk key ⋆ (F))))))))))))))))))))) (pre.acquire host hh0) hal hur hdu (by rw [f1]) hum ?_
  intro t2 Q hQ hsv hdf hs hm
  replace hcs := hcu.saved hsv
  obtain ⟨h, hh⟩ : ∃ p, p = t2.regs.rax.toBitVec := ⟨_, rfl⟩
  obtain ⟨s0, hnull, hQ⟩ := hQ
  rw [f1] at hQ
  try rw [← hh] at hQ
  replace hQ : Q = w.Easy h {} s0 ⋆ (Eq (host.At (S + 0x100#64))) := hQ
  rw [hQ] at hm
  clear hQ hsv hcu hdu hur hum
  replace hm := Owned.intro (n := 256) (mem_perm (Q := Eq (host.At (S + 0x100#64)) ⋆ (w.Easy h {} s0 ⋆ (Owned 8 (S - 8#64) ⋆ (Word (S + 0x100#64) (S + 0x18#64) ⋆ (MStr w pb bucket ⋆ (MStr w pr region ⋆ (OStr w pe endpoint ⋆ (Word (BitVec.ofNat 64 data.length) (S + 0x208#64) ⋆ (Word buf (S + 0x200#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Saved S t0 ra ⋆ (Word pos (S + 0x10#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env false ⋆ (Eq (data.At buf) ⋆ (OStr w pu url ⋆ (MStr w pk key ⋆ (w.lib ⋆ (F)))))))))))))))))))))))))) hm (by ac_rfl)) hhl
  refine from_90 ext t2 S env pr pb pk pe (BitVec.ofNat 64 data.length) h (S + 0x100#64) (Owned 256 (S + 0x100#64) ⋆ (w.Easy h {} s0 ⋆ (Owned 8 (S - 8#64) ⋆ (MStr w pb bucket ⋆ (MStr w pr region ⋆ (OStr w pe endpoint ⋆ (Word (BitVec.ofNat 64 data.length) (S + 0x208#64) ⋆ (Word buf (S + 0x200#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Saved S t0 ra ⋆ (Word pos (S + 0x10#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env false ⋆ (Eq (data.At buf) ⋆ (OStr w pu url ⋆ (MStr w pk key ⋆ (w.lib ⋆ (F)))))))))))))))))))))))) _ hs hcs hh.symm (mem_perm hm (by ac_rfl)) ?_
  intro u hcu hdu hur f1 hum
  replace hdu := hdu.trans hdf
  replace hm := hum
  replace hcs := hcu
  replace hdf := hdu
  have hs := hur
  clear hum hcu hdu hur
  refine from_92 ext u S env pr pb pk pe (BitVec.ofNat 64 data.length) pos (Word 0#64 (S + 0xf8#64) ⋆ (Word h (S + 0x18#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (w.Easy h {} s0 ⋆ (Owned 8 (S - 8#64) ⋆ (MStr w pb bucket ⋆ (MStr w pr region ⋆ (OStr w pe endpoint ⋆ (Word (BitVec.ofNat 64 data.length) (S + 0x208#64) ⋆ (Word buf (S + 0x200#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Saved S t0 ra ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env false ⋆ (Eq (data.At buf) ⋆ (OStr w pu url ⋆ (MStr w pk key ⋆ (w.lib ⋆ (F))))))))))))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro u hcu hdu hur f1 f2 hum
  replace hdu := hdu.trans hdf
  have hrdi := f1
  have hrcx := f2
  replace hm := hum
  replace hcs := hcu
  replace hdf := hdu
  have hs := hur
  clear hum hcu hdu hur
  refine from_94 ext u S env pr pb pk pe (BitVec.ofNat 64 data.length) (S + 0xb0#64) pos (Word pos (S + 0x10#64) ⋆ (Word 0#64 (S + 0xf8#64) ⋆ (Word h (S + 0x18#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (w.Easy h {} s0 ⋆ (Owned 8 (S - 8#64) ⋆ (MStr w pb bucket ⋆ (MStr w pr region ⋆ (OStr w pe endpoint ⋆ (Word (BitVec.ofNat 64 data.length) (S + 0x208#64) ⋆ (Word buf (S + 0x200#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Saved S t0 ra ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env false ⋆ (Eq (data.At buf) ⋆ (OStr w pu url ⋆ (MStr w pk key ⋆ (w.lib ⋆ (F)))))))))))))))))))))))))) _ hs hcs hrdi hrcx (mem_perm hm (by ac_rfl)) ?_
  intro u hcu hdu hur f1 f2 f3 hum
  replace hdu := hdu.trans hdf
  have hrdi := f1
  have hrcx := f2
  have hr8 := f3
  replace hm := hum
  replace hcs := hcu
  replace hdf := hdu
  have hs := hur
  clear hum hcu hdu hur
  refine from_95 ext u _ ?_
  intro v3 k1 k2 k3 k4 k5 k6 k7 k8
  replace hcs := k3 _ _ _ _ _ _ hcs
  replace hs := (congrArg UInt64.toBitVec k4).trans hs
  replace hdf := k2.trans hdf
  rw [← k1] at hm
  replace hrdi := (congrArg UInt64.toBitVec k5).trans hrdi
  replace hrcx := (congrArg UInt64.toBitVec k6).trans hrcx
  replace hr8 := (congrArg UInt64.toBitVec k7).trans hr8
  clear k1 k2 k3 k4 k5 k6 k7
  refine from_96 ext v3 S env pr pb pk pe (BitVec.ofNat 64 data.length) ((pcAt ext 96).toBitVec + 0x5ddb#64) (S + 0xb0#64) pos (BitVec.ofNat 64 data.length + pos - 1#64) (Word pos (S + 0x10#64) ⋆ (Word 0#64 (S + 0xf8#64) ⋆ (Word h (S + 0x18#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (w.Easy h {} s0 ⋆ (MStr w pb bucket ⋆ (MStr w pr region ⋆ (OStr w pe endpoint ⋆ (Word (BitVec.ofNat 64 data.length) (S + 0x208#64) ⋆ (Word buf (S + 0x200#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Saved S t0 ra ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env false ⋆ (Eq (data.At buf) ⋆ (OStr w pu url ⋆ (MStr w pk key ⋆ (w.lib ⋆ (F))))))))))))))))))))))))) _ hs hcs k8 hrdi hrcx hr8 (mem_perm hm (by ac_rfl)) ?_
  intro u hcu hdu hur f1 f2 f3 f4 f5 hum
  replace hdu := hdu.trans hdf
  obtain ⟨hl1, hl2⟩ := rangeLine_bound (a := position) (b := position + data.length - 1) (by omega) (by omega)
  replace hum := mem_perm (Q := RetCell (pcAt ext 99) (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ ((Owned 64 (S + 0xb0#64)) ⋆ (w.lib ⋆ (Word pos (S + 0x10#64) ⋆ (Word 0#64 (S + 0xf8#64) ⋆ (Word h (S + 0x18#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (w.Easy h {} s0 ⋆ (MStr w pb bucket ⋆ (MStr w pr region ⋆ (OStr w pe endpoint ⋆ (Word (BitVec.ofNat 64 data.length) (S + 0x208#64) ⋆ (Word buf (S + 0x200#64) ⋆ (Saved S t0 ra ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env false ⋆ (Eq (data.At buf) ⋆ (OStr w pu url ⋆ (MStr w pk key ⋆ (F)))))))))))))))))))))))))) hum (by ac_rfl)
  refine call_fn (P := Owned 64 (S + 0xb0#64)) (R := Word pos (S + 0x10#64) ⋆ (Word 0#64 (S + 0xf8#64) ⋆ (Word h (S + 0x18#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (w.Easy h {} s0 ⋆ (MStr w pb bucket ⋆ (MStr w pr region ⋆ (OStr w pe endpoint ⋆ (Word (BitVec.ofNat 64 data.length) (S + 0x208#64) ⋆ (Word buf (S + 0x200#64) ⋆ (Saved S t0 ra ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env false ⋆ (Eq (data.At buf) ⋆ (OStr w pu url ⋆ (MStr w pk key ⋆ (F)))))))))))))))))))))) (pre.snprintf_range position (position + data.length - 1) (by omega) (by omega)) hal hur hdu (⟨f2, by rw [f3]; exact hfr, by rw [f4]; exact hpos, by rw [f5, hpos]; exact last_byte S position data.length hn, by rw [f1]⟩) hum ?_
  intro t4 Q hQ hsv hdf hs hm
  replace hcs := hcu.saved hsv
  obtain ⟨pad, hpad, hQ⟩ := hQ
  rw [f1, List.take_of_length_le hl1] at hQ
  rw [List.take_of_length_le hl1] at hpad
  replace hQ : Q = Eq ((rangeLine position (position + data.length - 1) ++ 0 :: pad).At (S + 0xb0#64)) := hQ
  rw [hQ] at hm
  clear hQ hsv hcu hdu hur hum
  rw [reserve_pair e S he] at hm
  refine from_99 ext t4 S env pr pb pk pe (BitVec.ofNat 64 data.length) ((pcAt ext 101).toBitVec + 0x606a#64) h (Eq ((rangeLine position (position + data.length - 1) ++ 0 :: pad).At (S + 0xb0#64)) ⋆ (Word pos (S + 0x10#64) ⋆ (Word 0#64 (S + 0xf8#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (w.Easy h {} s0 ⋆ (MStr w pb bucket ⋆ (MStr w pr region ⋆ (OStr w pe endpoint ⋆ (Word (BitVec.ofNat 64 data.length) (S + 0x208#64) ⋆ (Word buf (S + 0x200#64) ⋆ (Reserve (e + 16) (S - 24#64) ⋆ (Saved S t0 ra ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env false ⋆ (Eq (data.At buf) ⋆ (OStr w pu url ⋆ (MStr w pk key ⋆ (w.lib ⋆ (F)))))))))))))))))))))))) _ hs hcs rfl (mem_perm hm (by ac_rfl)) ?_
  intro u hcu hdu hur f1 f2 f3 f4 f5 f6 hum
  replace hdu := hdu.trans hdf
  obtain ⟨q1, q2, q3⟩ := sub16 S
  refine call_fn (S := S - 16#64) (P := Word pr (S - 16#64) ⋆ (Word ((pcAt ext 101).toBitVec + 0x606a#64) (S - 8#64) ⋆ (Jvm w env false ⋆ (w.Easy h {} s0 ⋆ (Word 0#64 (S + 0xf8#64) ⋆ (MStr w pb bucket ⋆ (MStr w pk key ⋆ (MStr w pr region)))))))) (R := Word h (S + 0x18#64) ⋆ (Eq ((rangeLine position (position + data.length - 1) ++ 0 :: pad).At (S + 0xb0#64)) ⋆ (Word pos (S + 0x10#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (OStr w pe endpoint ⋆ (Word (BitVec.ofNat 64 data.length) (S + 0x208#64) ⋆ (Word buf (S + 0x200#64) ⋆ (Saved S t0 ra ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (OStr w pu url ⋆ (F))))))))))))))))) (FnAt.mono (d := e) (d' := e + 16) (by omega) (by omega) (sign _ s0 bucket key region pr ((pcAt ext 101).toBitVec + 0x606a#64) hsha z1 z2 z3 z4 z5 z6)) (by clear hum hm hk; bv_omega) (by rw [q1]; exact hur) hdu
    ⟨by rw [hur]; clear hum hm hk; bv_omega, by rw [f4]; exact hget, by rw [f1, f2, f3, f5, f6, hur, q2, q3]⟩ (by rw [q1]; exact mem_perm hum (by ac_rfl)) ?_
  intro ts Q hQ hsv hdf hs hm
  replace hcs := hcu.saved hsv
  obtain ⟨hd, lines, s1, thrown, hret, hQ⟩ := hQ
  rw [f1, f2, f3, f5, f6, hur, q2, q3] at hQ
  replace hQ : Q = Owned 8 (S - 16#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Jvm w env thrown ⋆ (w.Easy h { pathAsIs := true } s1 ⋆ (Word hd (S + 0xf8#64) ⋆ (w.Slist hd lines ⋆ (MStr w pb bucket ⋆ (MStr w pk key ⋆ (MStr w pr region)))))))) := hQ
  rw [hQ, q1] at hm
  clear hQ hsv hcu hdu hur hum q1 q2 q3
  replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Jvm w env thrown ⋆ (w.Easy h { pathAsIs := true } s1 ⋆ (Word hd (S + 0xf8#64) ⋆ (w.Slist hd lines ⋆ (MStr w pb bucket ⋆ (MStr w pk key ⋆ (MStr w pr region ⋆ (Word h (S + 0x18#64) ⋆ (Eq ((rangeLine position (position + data.length - 1) ++ 0 :: pad).At (S + 0xb0#64)) ⋆ (Word pos (S + 0x10#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (OStr w pe endpoint ⋆ (Word (BitVec.ofNat 64 data.length) (S + 0x208#64) ⋆ (Word buf (S + 0x200#64) ⋆ (Saved S t0 ra ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (OStr w pu url ⋆ (w.lib ⋆ (F ⋆ (Reserve (e + 32) (S - 8#64)))))))))))))))))))))))))))) hm (by rw [reserve_pair e S he]; ac_rfl)
  refine from_109 ext ts S env pr pb pk pe (BitVec.ofNat 64 data.length) ts.regs.rax.toBitVec (Owned 8 (S - 8#64) ⋆ (Jvm w env thrown ⋆ (w.Easy h { pathAsIs := true } s1 ⋆ (Word hd (S + 0xf8#64) ⋆ (w.Slist hd lines ⋆ (MStr w pb bucket ⋆ (MStr w pk key ⋆ (MStr w pr region ⋆ (Word h (S + 0x18#64) ⋆ (Eq ((rangeLine position (position + data.length - 1) ++ 0 :: pad).At (S + 0xb0#64)) ⋆ (Word pos (S + 0x10#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (OStr w pe endpoint ⋆ (Word (BitVec.ofNat 64 data.length) (S + 0x208#64) ⋆ (Word buf (S + 0x200#64) ⋆ (Saved S t0 ra ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (OStr w pu url ⋆ (w.lib ⋆ (F ⋆ (Reserve (e + 32) (S - 8#64)))))))))))))))))))))))))))) _ hs hcs rfl (mem_perm hm (by ac_rfl)) ?_
  intro u hcu hdu hur f1 hum
  replace hdu := hdu.trans hdf
  split
  case isFalse hz =>
    rw [ite_eq_right hz] at hret
    replace hm := hum
    replace hcs := hcu
    replace hdf := hdu
    have hs := hur
    clear hum hcu hdu hur
    replace hm := ostr_block w (mem_perm (Q := OStr w pu url ⋆ (Owned 8 (S - 8#64) ⋆ (Jvm w env thrown ⋆ (w.Easy h { pathAsIs := true } s1 ⋆ (Word hd (S + 0xf8#64) ⋆ (w.Slist hd lines ⋆ (MStr w pb bucket ⋆ (MStr w pk key ⋆ (MStr w pr region ⋆ (Word h (S + 0x18#64) ⋆ (Eq ((rangeLine position (position + data.length - 1) ++ 0 :: pad).At (S + 0xb0#64)) ⋆ (Word pos (S + 0x10#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (OStr w pe endpoint ⋆ (Word (BitVec.ofNat 64 data.length) (S + 0x208#64) ⋆ (Word buf (S + 0x200#64) ⋆ (Saved S t0 ra ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.lib ⋆ (F ⋆ (Reserve (e + 32) (S - 8#64)))))))))))))))))))))))))))) hm (by ac_rfl))
    replace hm := mstr_block w (mem_perm (Q := MStr w pb bucket ⋆ (Block w pu ⋆ (Owned 8 (S - 8#64) ⋆ (Jvm w env thrown ⋆ (w.Easy h { pathAsIs := true } s1 ⋆ (Word hd (S + 0xf8#64) ⋆ (w.Slist hd lines ⋆ (MStr w pk key ⋆ (MStr w pr region ⋆ (Word h (S + 0x18#64) ⋆ (Eq ((rangeLine position (position + data.length - 1) ++ 0 :: pad).At (S + 0xb0#64)) ⋆ (Word pos (S + 0x10#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (OStr w pe endpoint ⋆ (Word (BitVec.ofNat 64 data.length) (S + 0x208#64) ⋆ (Word buf (S + 0x200#64) ⋆ (Saved S t0 ra ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.lib ⋆ (F ⋆ (Reserve (e + 32) (S - 8#64)))))))))))))))))))))))))))) hm (by ac_rfl))
    replace hm := mstr_block w (mem_perm (Q := MStr w pk key ⋆ (Block w pb ⋆ (Block w pu ⋆ (Owned 8 (S - 8#64) ⋆ (Jvm w env thrown ⋆ (w.Easy h { pathAsIs := true } s1 ⋆ (Word hd (S + 0xf8#64) ⋆ (w.Slist hd lines ⋆ (MStr w pr region ⋆ (Word h (S + 0x18#64) ⋆ (Eq ((rangeLine position (position + data.length - 1) ++ 0 :: pad).At (S + 0xb0#64)) ⋆ (Word pos (S + 0x10#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (OStr w pe endpoint ⋆ (Word (BitVec.ofNat 64 data.length) (S + 0x208#64) ⋆ (Word buf (S + 0x200#64) ⋆ (Saved S t0 ra ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.lib ⋆ (F ⋆ (Reserve (e + 32) (S - 8#64)))))))))))))))))))))))))))) hm (by ac_rfl))
    replace hm := mstr_block w (mem_perm (Q := MStr w pr region ⋆ (Block w pk ⋆ (Block w pb ⋆ (Block w pu ⋆ (Owned 8 (S - 8#64) ⋆ (Jvm w env thrown ⋆ (w.Easy h { pathAsIs := true } s1 ⋆ (Word hd (S + 0xf8#64) ⋆ (w.Slist hd lines ⋆ (Word h (S + 0x18#64) ⋆ (Eq ((rangeLine position (position + data.length - 1) ++ 0 :: pad).At (S + 0xb0#64)) ⋆ (Word pos (S + 0x10#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (OStr w pe endpoint ⋆ (Word (BitVec.ofNat 64 data.length) (S + 0x208#64) ⋆ (Word buf (S + 0x200#64) ⋆ (Saved S t0 ra ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.lib ⋆ (F ⋆ (Reserve (e + 32) (S - 8#64)))))))))))))))))))))))))))) hm (by ac_rfl))
    replace hm := ostr_block w (mem_perm (Q := OStr w pe endpoint ⋆ (Block w pr ⋆ (Block w pk ⋆ (Block w pb ⋆ (Block w pu ⋆ (Owned 8 (S - 8#64) ⋆ (Jvm w env thrown ⋆ (w.Easy h { pathAsIs := true } s1 ⋆ (Word hd (S + 0xf8#64) ⋆ (w.Slist hd lines ⋆ (Word h (S + 0x18#64) ⋆ (Eq ((rangeLine position (position + data.length - 1) ++ 0 :: pad).At (S + 0xb0#64)) ⋆ (Word pos (S + 0x10#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word (BitVec.ofNat 64 data.length) (S + 0x208#64) ⋆ (Word buf (S + 0x200#64) ⋆ (Saved S t0 ra ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.lib ⋆ (F ⋆ (Reserve (e + 32) (S - 8#64)))))))))))))))))))))))))))) hm (by ac_rfl))
    replace hm := Owned.intro (n := 64) (mem_perm (Q := Eq ((rangeLine position (position + data.length - 1) ++ 0 :: pad).At (S + 0xb0#64)) ⋆ (Block w pe ⋆ (Block w pr ⋆ (Block w pk ⋆ (Block w pb ⋆ (Block w pu ⋆ (Owned 8 (S - 8#64) ⋆ (Jvm w env thrown ⋆ (w.Easy h { pathAsIs := true } s1 ⋆ (Word hd (S + 0xf8#64) ⋆ (w.Slist hd lines ⋆ (Word h (S + 0x18#64) ⋆ (Word pos (S + 0x10#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word (BitVec.ofNat 64 data.length) (S + 0x208#64) ⋆ (Word buf (S + 0x200#64) ⋆ (Saved S t0 ra ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.lib ⋆ (F ⋆ (Reserve (e + 32) (S - 8#64)))))))))))))))))))))))))))) hm (by ac_rfl)) hpad
    replace hm := pooled_some (mem_perm (Q := w.Easy h { pathAsIs := true } s1 ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Block w pe ⋆ (Block w pr ⋆ (Block w pk ⋆ (Block w pb ⋆ (Block w pu ⋆ (Owned 8 (S - 8#64) ⋆ (Jvm w env thrown ⋆ (Word hd (S + 0xf8#64) ⋆ (w.Slist hd lines ⋆ (Word h (S + 0x18#64) ⋆ (Word pos (S + 0x10#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word (BitVec.ofNat 64 data.length) (S + 0x208#64) ⋆ (Word buf (S + 0x200#64) ⋆ (Saved S t0 ra ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.lib ⋆ (F ⋆ (Reserve (e + 32) (S - 8#64)))))))))))))))))))))))))))) hm (by ac_rfl))
    replace hm := word_owned (mem_perm (Q := Word pos (S + 0x10#64) ⋆ (w.Pool ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Block w pe ⋆ (Block w pr ⋆ (Block w pk ⋆ (Block w pb ⋆ (Block w pu ⋆ (Owned 8 (S - 8#64) ⋆ (Jvm w env thrown ⋆ (Word hd (S + 0xf8#64) ⋆ (w.Slist hd lines ⋆ (Word h (S + 0x18#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word (BitVec.ofNat 64 data.length) (S + 0x208#64) ⋆ (Word buf (S + 0x200#64) ⋆ (Saved S t0 ra ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.lib ⋆ (F ⋆ (Reserve (e + 32) (S - 8#64)))))))))))))))))))))))))))) hm (by ac_rfl))
    replace hm := word_owned (mem_perm (Q := Word h (S + 0x18#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (w.Pool ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Block w pe ⋆ (Block w pr ⋆ (Block w pk ⋆ (Block w pb ⋆ (Block w pu ⋆ (Owned 8 (S - 8#64) ⋆ (Jvm w env thrown ⋆ (Word hd (S + 0xf8#64) ⋆ (w.Slist hd lines ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word (BitVec.ofNat 64 data.length) (S + 0x208#64) ⋆ (Word buf (S + 0x200#64) ⋆ (Saved S t0 ra ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.lib ⋆ (F ⋆ (Reserve (e + 32) (S - 8#64)))))))))))))))))))))))))))) hm (by ac_rfl))
    replace hm := word_owned (mem_perm (Q := Word buf (S + 0x200#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (w.Pool ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Block w pe ⋆ (Block w pr ⋆ (Block w pk ⋆ (Block w pb ⋆ (Block w pu ⋆ (Owned 8 (S - 8#64) ⋆ (Jvm w env thrown ⋆ (Word hd (S + 0xf8#64) ⋆ (w.Slist hd lines ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word (BitVec.ofNat 64 data.length) (S + 0x208#64) ⋆ (Saved S t0 ra ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.lib ⋆ (F ⋆ (Reserve (e + 32) (S - 8#64)))))))))))))))))))))))))))) hm (by ac_rfl))
    replace hm := word_owned (mem_perm (Q := Word (BitVec.ofNat 64 data.length) (S + 0x208#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (w.Pool ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Block w pe ⋆ (Block w pr ⋆ (Block w pk ⋆ (Block w pb ⋆ (Block w pu ⋆ (Owned 8 (S - 8#64) ⋆ (Jvm w env thrown ⋆ (Word hd (S + 0xf8#64) ⋆ (w.Slist hd lines ⋆ (Owned 256 (S + 0x100#64) ⋆ (Saved S t0 ra ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.lib ⋆ (F ⋆ (Reserve (e + 32) (S - 8#64)))))))))))))))))))))))))))) hm (by ac_rfl))
    exact cleanup ext out u t0 ra (pu := pu) (len := 0#64) (hdrs := hd) (lines := lines) (thrown := thrown) hal hs hdf hcs rfl (fun e => absurd (hret.1.symm.trans e) (by decide)) (fun _ => hret.2.elim hfails hrefuses) (mem_perm hm (by ac_rfl)) hk
  rename_i hz
  rw [ite_eq_left hz] at hret
  obtain ⟨rfl, hsigned, hrange⟩ := hret
  replace hm := hum
  replace hcs := hcu
  replace hdf := hdu
  have hs := hur
  clear hum hcu hdu hur
  refine from_121 ext u S env pr pb pk pe (BitVec.ofNat 64 data.length) hd (Jvm w env false ⋆ (w.Easy h { pathAsIs := true } s1 ⋆ (w.Slist hd lines ⋆ (MStr w pb bucket ⋆ (MStr w pk key ⋆ (MStr w pr region ⋆ (Word h (S + 0x18#64) ⋆ (Eq ((rangeLine position (position + data.length - 1) ++ 0 :: pad).At (S + 0xb0#64)) ⋆ (Word pos (S + 0x10#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (OStr w pe endpoint ⋆ (Word (BitVec.ofNat 64 data.length) (S + 0x208#64) ⋆ (Word buf (S + 0x200#64) ⋆ (Saved S t0 ra ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (OStr w pu url ⋆ (w.lib ⋆ (F ⋆ (Reserve (e + 32) (S - 8#64)))))))))))))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro u hcu hdu hur f1 f2 hum
  replace hdu := hdu.trans hdf
  replace hum := mem_perm (Q := RetCell (pcAt ext 125) (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ ((w.Slist hd lines ⋆ (Eq ((rangeLine position (position + data.length - 1) ++ 0 :: pad).At (S + 0xb0#64)))) ⋆ (w.lib ⋆ (Word hd (S + 0xf8#64) ⋆ (Jvm w env false ⋆ (w.Easy h { pathAsIs := true } s1 ⋆ (MStr w pb bucket ⋆ (MStr w pk key ⋆ (MStr w pr region ⋆ (Word h (S + 0x18#64) ⋆ (Word pos (S + 0x10#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (OStr w pe endpoint ⋆ (Word (BitVec.ofNat 64 data.length) (S + 0x208#64) ⋆ (Word buf (S + 0x200#64) ⋆ (Saved S t0 ra ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (OStr w pu url ⋆ (F)))))))))))))))))))))))))) hum (by ac_rfl)
  refine call_fn (P := w.Slist hd lines ⋆ (Eq ((rangeLine position (position + data.length - 1) ++ 0 :: pad).At (S + 0xb0#64)))) (R := Word hd (S + 0xf8#64) ⋆ (Jvm w env false ⋆ (w.Easy h { pathAsIs := true } s1 ⋆ (MStr w pb bucket ⋆ (MStr w pk key ⋆ (MStr w pr region ⋆ (Word h (S + 0x18#64) ⋆ (Word pos (S + 0x10#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (OStr w pe endpoint ⋆ (Word (BitVec.ofNat 64 data.length) (S + 0x208#64) ⋆ (Word buf (S + 0x200#64) ⋆ (Saved S t0 ra ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (OStr w pu url ⋆ (F)))))))))))))))))))))) (pre.append lines (rangeLine position (position + data.length - 1)) pad hl2) hal hur hdu (by rw [f1, f2]) hum ?_
  intro t5 Q hQ hsv hdf hs hm
  replace hcs := hcu.saved hsv
  obtain ⟨hl, hhl⟩ : ∃ p, p = t5.regs.rax.toBitVec := ⟨_, rfl⟩
  obtain ⟨hnone, hQ⟩ := hQ
  rw [f1, f2] at hQ
  try rw [← hhl] at hQ
  replace hQ : Q = (if hl = 0#64 then w.Slist hd lines else w.Slist hl (lines ++ [rangeLine position (position + data.length - 1)])) ⋆ (Eq ((rangeLine position (position + data.length - 1) ++ 0 :: pad).At (S + 0xb0#64))) := hQ
  rw [hQ] at hm
  clear hQ hsv hcu hdu hur hum
  refine from_125 ext t5 S env pr pb pk pe (BitVec.ofNat 64 data.length) hl ((if hl = 0#64 then w.Slist hd lines else w.Slist hl (lines ++ [rangeLine position (position + data.length - 1)])) ⋆ (Eq ((rangeLine position (position + data.length - 1) ++ 0 :: pad).At (S + 0xb0#64)) ⋆ (Owned 8 (S - 8#64) ⋆ (Word hd (S + 0xf8#64) ⋆ (Jvm w env false ⋆ (w.Easy h { pathAsIs := true } s1 ⋆ (MStr w pb bucket ⋆ (MStr w pk key ⋆ (MStr w pr region ⋆ (Word h (S + 0x18#64) ⋆ (Word pos (S + 0x10#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (OStr w pe endpoint ⋆ (Word (BitVec.ofNat 64 data.length) (S + 0x208#64) ⋆ (Word buf (S + 0x200#64) ⋆ (Saved S t0 ra ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (OStr w pu url ⋆ (w.lib ⋆ (F ⋆ (Reserve (e + 32) (S - 8#64)))))))))))))))))))))))))))) _ hs hcs hhl.symm (mem_perm hm (by ac_rfl)) ?_
  intro u hcu hdu hur f1 hum
  replace hdu := hdu.trans hdf
  split
  case isTrue h0 =>
    replace hm := hum
    replace hcs := hcu
    replace hdf := hdu
    have hs := hur
    clear hum hcu hdu hur
    rw [ite_eq_left h0] at hm
    replace hm := ostr_block w (mem_perm (Q := OStr w pu url ⋆ (w.Slist hd lines ⋆ (Eq ((rangeLine position (position + data.length - 1) ++ 0 :: pad).At (S + 0xb0#64)) ⋆ (Owned 8 (S - 8#64) ⋆ (Word hd (S + 0xf8#64) ⋆ (Jvm w env false ⋆ (w.Easy h { pathAsIs := true } s1 ⋆ (MStr w pb bucket ⋆ (MStr w pk key ⋆ (MStr w pr region ⋆ (Word h (S + 0x18#64) ⋆ (Word pos (S + 0x10#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (OStr w pe endpoint ⋆ (Word (BitVec.ofNat 64 data.length) (S + 0x208#64) ⋆ (Word buf (S + 0x200#64) ⋆ (Saved S t0 ra ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.lib ⋆ (F ⋆ (Reserve (e + 32) (S - 8#64)))))))))))))))))))))))))))) hm (by ac_rfl))
    replace hm := mstr_block w (mem_perm (Q := MStr w pb bucket ⋆ (Block w pu ⋆ (w.Slist hd lines ⋆ (Eq ((rangeLine position (position + data.length - 1) ++ 0 :: pad).At (S + 0xb0#64)) ⋆ (Owned 8 (S - 8#64) ⋆ (Word hd (S + 0xf8#64) ⋆ (Jvm w env false ⋆ (w.Easy h { pathAsIs := true } s1 ⋆ (MStr w pk key ⋆ (MStr w pr region ⋆ (Word h (S + 0x18#64) ⋆ (Word pos (S + 0x10#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (OStr w pe endpoint ⋆ (Word (BitVec.ofNat 64 data.length) (S + 0x208#64) ⋆ (Word buf (S + 0x200#64) ⋆ (Saved S t0 ra ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.lib ⋆ (F ⋆ (Reserve (e + 32) (S - 8#64)))))))))))))))))))))))))))) hm (by ac_rfl))
    replace hm := mstr_block w (mem_perm (Q := MStr w pk key ⋆ (Block w pb ⋆ (Block w pu ⋆ (w.Slist hd lines ⋆ (Eq ((rangeLine position (position + data.length - 1) ++ 0 :: pad).At (S + 0xb0#64)) ⋆ (Owned 8 (S - 8#64) ⋆ (Word hd (S + 0xf8#64) ⋆ (Jvm w env false ⋆ (w.Easy h { pathAsIs := true } s1 ⋆ (MStr w pr region ⋆ (Word h (S + 0x18#64) ⋆ (Word pos (S + 0x10#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (OStr w pe endpoint ⋆ (Word (BitVec.ofNat 64 data.length) (S + 0x208#64) ⋆ (Word buf (S + 0x200#64) ⋆ (Saved S t0 ra ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.lib ⋆ (F ⋆ (Reserve (e + 32) (S - 8#64)))))))))))))))))))))))))))) hm (by ac_rfl))
    replace hm := mstr_block w (mem_perm (Q := MStr w pr region ⋆ (Block w pk ⋆ (Block w pb ⋆ (Block w pu ⋆ (w.Slist hd lines ⋆ (Eq ((rangeLine position (position + data.length - 1) ++ 0 :: pad).At (S + 0xb0#64)) ⋆ (Owned 8 (S - 8#64) ⋆ (Word hd (S + 0xf8#64) ⋆ (Jvm w env false ⋆ (w.Easy h { pathAsIs := true } s1 ⋆ (Word h (S + 0x18#64) ⋆ (Word pos (S + 0x10#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (OStr w pe endpoint ⋆ (Word (BitVec.ofNat 64 data.length) (S + 0x208#64) ⋆ (Word buf (S + 0x200#64) ⋆ (Saved S t0 ra ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.lib ⋆ (F ⋆ (Reserve (e + 32) (S - 8#64)))))))))))))))))))))))))))) hm (by ac_rfl))
    replace hm := ostr_block w (mem_perm (Q := OStr w pe endpoint ⋆ (Block w pr ⋆ (Block w pk ⋆ (Block w pb ⋆ (Block w pu ⋆ (w.Slist hd lines ⋆ (Eq ((rangeLine position (position + data.length - 1) ++ 0 :: pad).At (S + 0xb0#64)) ⋆ (Owned 8 (S - 8#64) ⋆ (Word hd (S + 0xf8#64) ⋆ (Jvm w env false ⋆ (w.Easy h { pathAsIs := true } s1 ⋆ (Word h (S + 0x18#64) ⋆ (Word pos (S + 0x10#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word (BitVec.ofNat 64 data.length) (S + 0x208#64) ⋆ (Word buf (S + 0x200#64) ⋆ (Saved S t0 ra ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.lib ⋆ (F ⋆ (Reserve (e + 32) (S - 8#64)))))))))))))))))))))))))))) hm (by ac_rfl))
    replace hm := Owned.intro (n := 64) (mem_perm (Q := Eq ((rangeLine position (position + data.length - 1) ++ 0 :: pad).At (S + 0xb0#64)) ⋆ (Block w pe ⋆ (Block w pr ⋆ (Block w pk ⋆ (Block w pb ⋆ (Block w pu ⋆ (w.Slist hd lines ⋆ (Owned 8 (S - 8#64) ⋆ (Word hd (S + 0xf8#64) ⋆ (Jvm w env false ⋆ (w.Easy h { pathAsIs := true } s1 ⋆ (Word h (S + 0x18#64) ⋆ (Word pos (S + 0x10#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word (BitVec.ofNat 64 data.length) (S + 0x208#64) ⋆ (Word buf (S + 0x200#64) ⋆ (Saved S t0 ra ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.lib ⋆ (F ⋆ (Reserve (e + 32) (S - 8#64)))))))))))))))))))))))))))) hm (by ac_rfl)) hpad
    replace hm := pooled_some (mem_perm (Q := w.Easy h { pathAsIs := true } s1 ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Block w pe ⋆ (Block w pr ⋆ (Block w pk ⋆ (Block w pb ⋆ (Block w pu ⋆ (w.Slist hd lines ⋆ (Owned 8 (S - 8#64) ⋆ (Word hd (S + 0xf8#64) ⋆ (Jvm w env false ⋆ (Word h (S + 0x18#64) ⋆ (Word pos (S + 0x10#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word (BitVec.ofNat 64 data.length) (S + 0x208#64) ⋆ (Word buf (S + 0x200#64) ⋆ (Saved S t0 ra ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.lib ⋆ (F ⋆ (Reserve (e + 32) (S - 8#64)))))))))))))))))))))))))))) hm (by ac_rfl))
    replace hm := word_owned (mem_perm (Q := Word pos (S + 0x10#64) ⋆ (w.Pool ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Block w pe ⋆ (Block w pr ⋆ (Block w pk ⋆ (Block w pb ⋆ (Block w pu ⋆ (w.Slist hd lines ⋆ (Owned 8 (S - 8#64) ⋆ (Word hd (S + 0xf8#64) ⋆ (Jvm w env false ⋆ (Word h (S + 0x18#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word (BitVec.ofNat 64 data.length) (S + 0x208#64) ⋆ (Word buf (S + 0x200#64) ⋆ (Saved S t0 ra ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.lib ⋆ (F ⋆ (Reserve (e + 32) (S - 8#64)))))))))))))))))))))))))))) hm (by ac_rfl))
    replace hm := word_owned (mem_perm (Q := Word h (S + 0x18#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (w.Pool ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Block w pe ⋆ (Block w pr ⋆ (Block w pk ⋆ (Block w pb ⋆ (Block w pu ⋆ (w.Slist hd lines ⋆ (Owned 8 (S - 8#64) ⋆ (Word hd (S + 0xf8#64) ⋆ (Jvm w env false ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word (BitVec.ofNat 64 data.length) (S + 0x208#64) ⋆ (Word buf (S + 0x200#64) ⋆ (Saved S t0 ra ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.lib ⋆ (F ⋆ (Reserve (e + 32) (S - 8#64)))))))))))))))))))))))))))) hm (by ac_rfl))
    replace hm := word_owned (mem_perm (Q := Word buf (S + 0x200#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (w.Pool ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Block w pe ⋆ (Block w pr ⋆ (Block w pk ⋆ (Block w pb ⋆ (Block w pu ⋆ (w.Slist hd lines ⋆ (Owned 8 (S - 8#64) ⋆ (Word hd (S + 0xf8#64) ⋆ (Jvm w env false ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word (BitVec.ofNat 64 data.length) (S + 0x208#64) ⋆ (Saved S t0 ra ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.lib ⋆ (F ⋆ (Reserve (e + 32) (S - 8#64)))))))))))))))))))))))))))) hm (by ac_rfl))
    replace hm := word_owned (mem_perm (Q := Word (BitVec.ofNat 64 data.length) (S + 0x208#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (w.Pool ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Block w pe ⋆ (Block w pr ⋆ (Block w pk ⋆ (Block w pb ⋆ (Block w pu ⋆ (w.Slist hd lines ⋆ (Owned 8 (S - 8#64) ⋆ (Word hd (S + 0xf8#64) ⋆ (Jvm w env false ⋆ (Owned 256 (S + 0x100#64) ⋆ (Saved S t0 ra ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.lib ⋆ (F ⋆ (Reserve (e + 32) (S - 8#64)))))))))))))))))))))))))))) hm (by ac_rfl))
    exact no_memory ext out u t0 ra (pu := pu) (len := 0#64) (hdrs := hd) (lines := lines) hmem hal hs hdf hcs (mem_perm hm (by ac_rfl)) (hfails (hnone (hhl.symm.trans h0))) hk
  rename_i h0
  have hrax := f1
  replace hm := hum
  replace hcs := hcu
  replace hdf := hdu
  have hs := hur
  clear hum hcu hdu hur
  rw [ite_eq_right h0] at hm
  obtain ⟨lines2, hlines2⟩ : ∃ l, l = lines ++ [rangeLine position (position + data.length - 1)] := ⟨_, rfl⟩
  rw [← hlines2] at hm
  refine from_128 ext u S env pr pb pk pe hl hl hd pu h (w.Slist hl lines2 ⋆ (Eq ((rangeLine position (position + data.length - 1) ++ 0 :: pad).At (S + 0xb0#64)) ⋆ (Jvm w env false ⋆ (w.Easy h { pathAsIs := true } s1 ⋆ (MStr w pb bucket ⋆ (MStr w pk key ⋆ (MStr w pr region ⋆ (Word pos (S + 0x10#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (OStr w pe endpoint ⋆ (Word (BitVec.ofNat 64 data.length) (S + 0x208#64) ⋆ (Word buf (S + 0x200#64) ⋆ (Saved S t0 ra ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (OStr w pu url ⋆ (w.lib ⋆ (F ⋆ (Reserve (e + 32) (S - 8#64)))))))))))))))))))))))) _ hs hcs hrax (mem_perm hm (by ac_rfl)) ?_
  intro u hcu hdu hur f1 f2 f3 hum
  replace hdu := hdu.trans hdf
  replace hum := mem_perm (Q := RetCell (pcAt ext 134) (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ ((w.Easy h { pathAsIs := true } s1 ⋆ (OStr w pu url)) ⋆ (w.lib ⋆ (Word hl (S + 0xf8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Word h (S + 0x18#64) ⋆ (w.Slist hl lines2 ⋆ (Eq ((rangeLine position (position + data.length - 1) ++ 0 :: pad).At (S + 0xb0#64)) ⋆ (Jvm w env false ⋆ (MStr w pb bucket ⋆ (MStr w pk key ⋆ (MStr w pr region ⋆ (Word pos (S + 0x10#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (OStr w pe endpoint ⋆ (Word (BitVec.ofNat 64 data.length) (S + 0x208#64) ⋆ (Word buf (S + 0x200#64) ⋆ (Saved S t0 ra ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (F)))))))))))))))))))))))))) hum (by ac_rfl)
  refine call_fn (P := w.Easy h { pathAsIs := true } s1 ⋆ (OStr w pu url)) (R := Word hl (S + 0xf8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Word h (S + 0x18#64) ⋆ (w.Slist hl lines2 ⋆ (Eq ((rangeLine position (position + data.length - 1) ++ 0 :: pad).At (S + 0xb0#64)) ⋆ (Jvm w env false ⋆ (MStr w pb bucket ⋆ (MStr w pk key ⋆ (MStr w pr region ⋆ (Word pos (S + 0x10#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (OStr w pe endpoint ⋆ (Word (BitVec.ofNat 64 data.length) (S + 0x208#64) ⋆ (Word buf (S + 0x200#64) ⋆ (Saved S t0 ra ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (F)))))))))))))))))))))) (pre.setopt_url _ s1 url) hal hur hdu (⟨f2, by rw [f1, f3]⟩) hum ?_
  intro t6 Q hQ hsv hdf hs hm
  replace hcs := hcu.saved hsv
  obtain ⟨v, hv, hQ⟩ := hQ
  rw [f1, f3] at hQ
  replace hQ : Q = w.Easy h { url := v, pathAsIs := true } s1 ⋆ (OStr w pu url) := hQ
  rw [hQ] at hm
  clear hQ hsv hcu hdu hur hum
  refine from_134 ext t6 S env pr pb pk pe hl h (w.Easy h { url := v, pathAsIs := true } s1 ⋆ (OStr w pu url ⋆ (Word hl (S + 0xf8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (w.Slist hl lines2 ⋆ (Eq ((rangeLine position (position + data.length - 1) ++ 0 :: pad).At (S + 0xb0#64)) ⋆ (Jvm w env false ⋆ (MStr w pb bucket ⋆ (MStr w pk key ⋆ (MStr w pr region ⋆ (Word pos (S + 0x10#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (OStr w pe endpoint ⋆ (Word (BitVec.ofNat 64 data.length) (S + 0x208#64) ⋆ (Word buf (S + 0x200#64) ⋆ (Saved S t0 ra ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.lib ⋆ (F ⋆ (Reserve (e + 32) (S - 8#64)))))))))))))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro u hcu hdu hur f1 f2 f3 hum
  replace hdu := hdu.trans hdf
  replace hum := mem_perm (Q := RetCell (pcAt ext 140) (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ ((w.Easy h { url := v, pathAsIs := true } s1) ⋆ (w.lib ⋆ (Word h (S + 0x18#64) ⋆ (OStr w pu url ⋆ (Word hl (S + 0xf8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (w.Slist hl lines2 ⋆ (Eq ((rangeLine position (position + data.length - 1) ++ 0 :: pad).At (S + 0xb0#64)) ⋆ (Jvm w env false ⋆ (MStr w pb bucket ⋆ (MStr w pk key ⋆ (MStr w pr region ⋆ (Word pos (S + 0x10#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (OStr w pe endpoint ⋆ (Word (BitVec.ofNat 64 data.length) (S + 0x208#64) ⋆ (Word buf (S + 0x200#64) ⋆ (Saved S t0 ra ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (F))))))))))))))))))))))))))) hum (by ac_rfl)
  refine call_fn (P := w.Easy h { url := v, pathAsIs := true } s1) (R := Word h (S + 0x18#64) ⋆ (OStr w pu url ⋆ (Word hl (S + 0xf8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (w.Slist hl lines2 ⋆ (Eq ((rangeLine position (position + data.length - 1) ++ 0 :: pad).At (S + 0xb0#64)) ⋆ (Jvm w env false ⋆ (MStr w pb bucket ⋆ (MStr w pk key ⋆ (MStr w pr region ⋆ (Word pos (S + 0x10#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (OStr w pe endpoint ⋆ (Word (BitVec.ofNat 64 data.length) (S + 0x208#64) ⋆ (Word buf (S + 0x200#64) ⋆ (Saved S t0 ra ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (F))))))))))))))))))))))) (pre.setopt_headers _ s1) hal hur hdu (⟨f2, by rw [f1]⟩) hum ?_
  intro t7 Q hQ hsv hdf hs hm
  replace hcs := hcu.saved hsv
  rw [f1, f3] at hQ
  replace hQ : Q = w.Easy h { url := v, pathAsIs := true, headers := hl } s1 := hQ
  rw [hQ] at hm
  clear hQ hsv hcu hdu hur hum
  refine from_140 ext t7 _ ?_
  intro v8 k1 k2 k3 k4 k5 k6 k7 k8
  replace hcs := k3 _ _ _ _ _ _ hcs
  replace hs := (congrArg UInt64.toBitVec k4).trans hs
  replace hdf := k2.trans hdf
  rw [← k1] at hm
  clear k1 k2 k3 k4 k5 k6 k7
  refine from_141 ext v8 S env pr pb pk pe h ((pcAt ext 141).toBitVec + 0x15c2#64) (w.Easy h { url := v, pathAsIs := true, headers := hl } s1 ⋆ (Word h (S + 0x18#64) ⋆ (OStr w pu url ⋆ (Word hl (S + 0xf8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (w.Slist hl lines2 ⋆ (Eq ((rangeLine position (position + data.length - 1) ++ 0 :: pad).At (S + 0xb0#64)) ⋆ (Jvm w env false ⋆ (MStr w pb bucket ⋆ (MStr w pk key ⋆ (MStr w pr region ⋆ (Word pos (S + 0x10#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (OStr w pe endpoint ⋆ (Word (BitVec.ofNat 64 data.length) (S + 0x208#64) ⋆ (Word buf (S + 0x200#64) ⋆ (Saved S t0 ra ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.lib ⋆ (F ⋆ (Reserve (e + 32) (S - 8#64))))))))))))))))))))))))))) _ hs hcs k8 (mem_perm hm (by ac_rfl)) ?_
  intro u hcu hdu hur f1 f2 f3 hum
  replace hdu := hdu.trans hdf
  rw [hsink] at f3
  replace hum := mem_perm (Q := RetCell (pcAt ext 145) (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ ((w.Easy h { url := v, pathAsIs := true, headers := hl } s1) ⋆ (w.lib ⋆ (Word h (S + 0x18#64) ⋆ (OStr w pu url ⋆ (Word hl (S + 0xf8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (w.Slist hl lines2 ⋆ (Eq ((rangeLine position (position + data.length - 1) ++ 0 :: pad).At (S + 0xb0#64)) ⋆ (Jvm w env false ⋆ (MStr w pb bucket ⋆ (MStr w pk key ⋆ (MStr w pr region ⋆ (Word pos (S + 0x10#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (OStr w pe endpoint ⋆ (Word (BitVec.ofNat 64 data.length) (S + 0x208#64) ⋆ (Word buf (S + 0x200#64) ⋆ (Saved S t0 ra ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (F))))))))))))))))))))))))))) hum (by ac_rfl)
  refine call_fn (P := w.Easy h { url := v, pathAsIs := true, headers := hl } s1) (R := Word h (S + 0x18#64) ⋆ (OStr w pu url ⋆ (Word hl (S + 0xf8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (w.Slist hl lines2 ⋆ (Eq ((rangeLine position (position + data.length - 1) ++ 0 :: pad).At (S + 0xb0#64)) ⋆ (Jvm w env false ⋆ (MStr w pb bucket ⋆ (MStr w pk key ⋆ (MStr w pr region ⋆ (Word pos (S + 0x10#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (OStr w pe endpoint ⋆ (Word (BitVec.ofNat 64 data.length) (S + 0x208#64) ⋆ (Word buf (S + 0x200#64) ⋆ (Saved S t0 ra ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (F))))))))))))))))))))))) (pre.setopt_write _ s1) hal hur hdu (⟨f2, by rw [f1]⟩) hum ?_
  intro t9 Q hQ hsv hdf hs hm
  replace hcs := hcu.saved hsv
  rw [f1, f3] at hQ
  replace hQ : Q = w.Easy h { url := v, pathAsIs := true, headers := hl, writeFn := w.sinkWrite } s1 := hQ
  rw [hQ] at hm
  clear hQ hsv hcu hdu hur hum
  refine from_145 ext t9 S env pr pb pk pe h (w.Easy h { url := v, pathAsIs := true, headers := hl, writeFn := w.sinkWrite } s1 ⋆ (Word h (S + 0x18#64) ⋆ (OStr w pu url ⋆ (Word hl (S + 0xf8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (w.Slist hl lines2 ⋆ (Eq ((rangeLine position (position + data.length - 1) ++ 0 :: pad).At (S + 0xb0#64)) ⋆ (Jvm w env false ⋆ (MStr w pb bucket ⋆ (MStr w pk key ⋆ (MStr w pr region ⋆ (Word pos (S + 0x10#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (OStr w pe endpoint ⋆ (Word (BitVec.ofNat 64 data.length) (S + 0x208#64) ⋆ (Word buf (S + 0x200#64) ⋆ (Saved S t0 ra ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.lib ⋆ (F ⋆ (Reserve (e + 32) (S - 8#64))))))))))))))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro u hcu hdu hur f1 f2 f3 hum
  replace hdu := hdu.trans hdf
  replace hum := mem_perm (Q := RetCell (pcAt ext 150) (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ ((w.Easy h { url := v, pathAsIs := true, headers := hl, writeFn := w.sinkWrite } s1) ⋆ (w.lib ⋆ (Word h (S + 0x18#64) ⋆ (OStr w pu url ⋆ (Word hl (S + 0xf8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (w.Slist hl lines2 ⋆ (Eq ((rangeLine position (position + data.length - 1) ++ 0 :: pad).At (S + 0xb0#64)) ⋆ (Jvm w env false ⋆ (MStr w pb bucket ⋆ (MStr w pk key ⋆ (MStr w pr region ⋆ (Word pos (S + 0x10#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (OStr w pe endpoint ⋆ (Word (BitVec.ofNat 64 data.length) (S + 0x208#64) ⋆ (Word buf (S + 0x200#64) ⋆ (Saved S t0 ra ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (F))))))))))))))))))))))))))) hum (by ac_rfl)
  refine call_fn (P := w.Easy h { url := v, pathAsIs := true, headers := hl, writeFn := w.sinkWrite } s1) (R := Word h (S + 0x18#64) ⋆ (OStr w pu url ⋆ (Word hl (S + 0xf8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (w.Slist hl lines2 ⋆ (Eq ((rangeLine position (position + data.length - 1) ++ 0 :: pad).At (S + 0xb0#64)) ⋆ (Jvm w env false ⋆ (MStr w pb bucket ⋆ (MStr w pk key ⋆ (MStr w pr region ⋆ (Word pos (S + 0x10#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (OStr w pe endpoint ⋆ (Word (BitVec.ofNat 64 data.length) (S + 0x208#64) ⋆ (Word buf (S + 0x200#64) ⋆ (Saved S t0 ra ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (F))))))))))))))))))))))) (pre.setopt_data _ s1) hal hur hdu (⟨f2, by rw [f1]⟩) hum ?_
  intro t10 Q hQ hsv hdf hs hm
  replace hcs := hcu.saved hsv
  rw [f1, f3] at hQ
  replace hQ : Q = w.Easy h { url := v, pathAsIs := true, headers := hl, writeFn := w.sinkWrite, writeData := S + 0x200#64 } s1 := hQ
  rw [hQ] at hm
  clear hQ hsv hcu hdu hur hum
  refine from_150 ext t10 S env pr pb pk pe h (w.Easy h { url := v, pathAsIs := true, headers := hl, writeFn := w.sinkWrite, writeData := S + 0x200#64 } s1 ⋆ (Word h (S + 0x18#64) ⋆ (OStr w pu url ⋆ (Word hl (S + 0xf8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (w.Slist hl lines2 ⋆ (Eq ((rangeLine position (position + data.length - 1) ++ 0 :: pad).At (S + 0xb0#64)) ⋆ (Jvm w env false ⋆ (MStr w pb bucket ⋆ (MStr w pk key ⋆ (MStr w pr region ⋆ (Word pos (S + 0x10#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (OStr w pe endpoint ⋆ (Word (BitVec.ofNat 64 data.length) (S + 0x208#64) ⋆ (Word buf (S + 0x200#64) ⋆ (Saved S t0 ra ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.lib ⋆ (F ⋆ (Reserve (e + 32) (S - 8#64))))))))))))))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro u hcu hdu hur f1 hum
  replace hdu := hdu.trans hdf
  have q1 := add_add S 0x200#64 8#64 0x208#64 rfl
  have q2 := add_add S 0x200#64 16#64 0x210#64 rfl
  replace hum := mem_perm (Q := RetCell (pcAt ext 152) (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ ((w.Easy h { url := v, pathAsIs := true, headers := hl, writeFn := w.sinkWrite, writeData := S + 0x200#64 } s1 ⋆ (w.Slist hl lines2 ⋆ (Word buf (S + 0x200#64) ⋆ (Word (BitVec.ofNat 64 data.length) (S + 0x208#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Eq (data.At buf))))))) ⋆ (w.lib ⋆ (Word h (S + 0x18#64) ⋆ (OStr w pu url ⋆ (Word hl (S + 0xf8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Eq ((rangeLine position (position + data.length - 1) ++ 0 :: pad).At (S + 0xb0#64)) ⋆ (Jvm w env false ⋆ (MStr w pb bucket ⋆ (MStr w pk key ⋆ (MStr w pr region ⋆ (Word pos (S + 0x10#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (OStr w pe endpoint ⋆ (Saved S t0 ra ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (F)))))))))))))))))))))) hum (by ac_rfl)
  refine call_fn (P := w.Easy h { url := v, pathAsIs := true, headers := hl, writeFn := w.sinkWrite, writeData := S + 0x200#64 } s1 ⋆ (w.Slist hl lines2 ⋆ (Word buf (S + 0x200#64) ⋆ (Word (BitVec.ofNat 64 data.length) (S + 0x208#64) ⋆ (Word 0#64 (S + 0x210#64) ⋆ (Eq (data.At buf))))))) (R := Word h (S + 0x18#64) ⋆ (OStr w pu url ⋆ (Word hl (S + 0xf8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Eq ((rangeLine position (position + data.length - 1) ++ 0 :: pad).At (S + 0xb0#64)) ⋆ (Jvm w env false ⋆ (MStr w pb bucket ⋆ (MStr w pk key ⋆ (MStr w pr region ⋆ (Word pos (S + 0x10#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (OStr w pe endpoint ⋆ (Saved S t0 ra ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (F)))))))))))))))))) (pre.perform { url := v, pathAsIs := true, headers := hl, writeFn := w.sinkWrite, writeData := S + 0x200#64 } s1 lines2 buf data rfl rfl rfl) hal hur hdu (by rw [f1, q1, q2]) hum ?_
  intro t11 Q hQ hsv hdf hs hm
  replace hcs := hcu.saved hsv
  obtain ⟨chunks, rest, s2, hrl, hperf, hrefused, hQ⟩ := hQ
  rw [f1] at hrefused
  -- the URL, unless something failed or the key is too long
  have hurl : Bad ∨ v = some (objectUrl bucket key region) := by
    rcases hv with hv | hv
    · exact .inl (hfails hv.2)
    · rcases hu with hu | hu
      · exact .inl (hu.2.elim hfails hlong)
      · exact .inr (hv.trans hu)
  rw [f1] at hQ
  replace hQ : Q = w.Easy h { url := v, pathAsIs := true, headers := hl, writeFn := w.sinkWrite, writeData := S + 0x200#64 } s2 ⋆ (w.Slist hl lines2 ⋆ (Word buf (S + 0x200#64) ⋆ (Word (BitVec.ofNat 64 data.length) (S + 0x208#64) ⋆ (Word (.ofNat 64 (receive data.length chunks).length) (S + 0x210#64) ⋆ (Eq ((receive data.length chunks ++ rest).At buf)))))) := by rw [hQ, q1, q2]
  replace hQ : Q = w.Easy h { url := v, pathAsIs := true, headers := hl, writeFn := w.sinkWrite, writeData := S + 0x200#64 } s2 ⋆ (w.Slist hl lines2 ⋆ (Word buf (S + 0x200#64) ⋆ (Word (BitVec.ofNat 64 data.length) (S + 0x208#64) ⋆ (Word (.ofNat 64 (receive data.length chunks).length) (S + 0x210#64) ⋆ (Eq ((receive data.length chunks ++ rest).At buf)))))) := hQ
  rw [hQ] at hm
  clear hQ hsv hcu hdu hur hum
  replace hm := ostr_block w (mem_perm (Q := OStr w pu url ⋆ (w.Easy h { url := v, pathAsIs := true, headers := hl, writeFn := w.sinkWrite, writeData := S + 0x200#64 } s2 ⋆ (w.Slist hl lines2 ⋆ (Word buf (S + 0x200#64) ⋆ (Word (BitVec.ofNat 64 data.length) (S + 0x208#64) ⋆ (Word (.ofNat 64 (receive data.length chunks).length) (S + 0x210#64) ⋆ (Eq ((receive data.length chunks ++ rest).At buf) ⋆ (Owned 8 (S - 8#64) ⋆ (Word h (S + 0x18#64) ⋆ (Word hl (S + 0xf8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Eq ((rangeLine position (position + data.length - 1) ++ 0 :: pad).At (S + 0xb0#64)) ⋆ (Jvm w env false ⋆ (MStr w pb bucket ⋆ (MStr w pk key ⋆ (MStr w pr region ⋆ (Word pos (S + 0x10#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (OStr w pe endpoint ⋆ (Saved S t0 ra ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (w.lib ⋆ (F ⋆ (Reserve (e + 32) (S - 8#64)))))))))))))))))))))))))))) hm (by ac_rfl))
  replace hm := mstr_block w (mem_perm (Q := MStr w pb bucket ⋆ (Block w pu ⋆ (w.Easy h { url := v, pathAsIs := true, headers := hl, writeFn := w.sinkWrite, writeData := S + 0x200#64 } s2 ⋆ (w.Slist hl lines2 ⋆ (Word buf (S + 0x200#64) ⋆ (Word (BitVec.ofNat 64 data.length) (S + 0x208#64) ⋆ (Word (.ofNat 64 (receive data.length chunks).length) (S + 0x210#64) ⋆ (Eq ((receive data.length chunks ++ rest).At buf) ⋆ (Owned 8 (S - 8#64) ⋆ (Word h (S + 0x18#64) ⋆ (Word hl (S + 0xf8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Eq ((rangeLine position (position + data.length - 1) ++ 0 :: pad).At (S + 0xb0#64)) ⋆ (Jvm w env false ⋆ (MStr w pk key ⋆ (MStr w pr region ⋆ (Word pos (S + 0x10#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (OStr w pe endpoint ⋆ (Saved S t0 ra ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (w.lib ⋆ (F ⋆ (Reserve (e + 32) (S - 8#64)))))))))))))))))))))))))))) hm (by ac_rfl))
  replace hm := mstr_block w (mem_perm (Q := MStr w pr region ⋆ (Block w pb ⋆ (Block w pu ⋆ (w.Easy h { url := v, pathAsIs := true, headers := hl, writeFn := w.sinkWrite, writeData := S + 0x200#64 } s2 ⋆ (w.Slist hl lines2 ⋆ (Word buf (S + 0x200#64) ⋆ (Word (BitVec.ofNat 64 data.length) (S + 0x208#64) ⋆ (Word (.ofNat 64 (receive data.length chunks).length) (S + 0x210#64) ⋆ (Eq ((receive data.length chunks ++ rest).At buf) ⋆ (Owned 8 (S - 8#64) ⋆ (Word h (S + 0x18#64) ⋆ (Word hl (S + 0xf8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Eq ((rangeLine position (position + data.length - 1) ++ 0 :: pad).At (S + 0xb0#64)) ⋆ (Jvm w env false ⋆ (MStr w pk key ⋆ (Word pos (S + 0x10#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (OStr w pe endpoint ⋆ (Saved S t0 ra ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (w.lib ⋆ (F ⋆ (Reserve (e + 32) (S - 8#64)))))))))))))))))))))))))))) hm (by ac_rfl))
  replace hm := ostr_block w (mem_perm (Q := OStr w pe endpoint ⋆ (Block w pr ⋆ (Block w pb ⋆ (Block w pu ⋆ (w.Easy h { url := v, pathAsIs := true, headers := hl, writeFn := w.sinkWrite, writeData := S + 0x200#64 } s2 ⋆ (w.Slist hl lines2 ⋆ (Word buf (S + 0x200#64) ⋆ (Word (BitVec.ofNat 64 data.length) (S + 0x208#64) ⋆ (Word (.ofNat 64 (receive data.length chunks).length) (S + 0x210#64) ⋆ (Eq ((receive data.length chunks ++ rest).At buf) ⋆ (Owned 8 (S - 8#64) ⋆ (Word h (S + 0x18#64) ⋆ (Word hl (S + 0xf8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Eq ((rangeLine position (position + data.length - 1) ++ 0 :: pad).At (S + 0xb0#64)) ⋆ (Jvm w env false ⋆ (MStr w pk key ⋆ (Word pos (S + 0x10#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Saved S t0 ra ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (w.lib ⋆ (F ⋆ (Reserve (e + 32) (S - 8#64)))))))))))))))))))))))))))) hm (by ac_rfl))
  replace hm := Owned.intro (n := 64) (mem_perm (Q := Eq ((rangeLine position (position + data.length - 1) ++ 0 :: pad).At (S + 0xb0#64)) ⋆ (Block w pe ⋆ (Block w pr ⋆ (Block w pb ⋆ (Block w pu ⋆ (w.Easy h { url := v, pathAsIs := true, headers := hl, writeFn := w.sinkWrite, writeData := S + 0x200#64 } s2 ⋆ (w.Slist hl lines2 ⋆ (Word buf (S + 0x200#64) ⋆ (Word (BitVec.ofNat 64 data.length) (S + 0x208#64) ⋆ (Word (.ofNat 64 (receive data.length chunks).length) (S + 0x210#64) ⋆ (Eq ((receive data.length chunks ++ rest).At buf) ⋆ (Owned 8 (S - 8#64) ⋆ (Word h (S + 0x18#64) ⋆ (Word hl (S + 0xf8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Jvm w env false ⋆ (MStr w pk key ⋆ (Word pos (S + 0x10#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Saved S t0 ra ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (w.lib ⋆ (F ⋆ (Reserve (e + 32) (S - 8#64)))))))))))))))))))))))))))) hm (by ac_rfl)) hpad
  replace hm := word_owned (mem_perm (Q := Word pos (S + 0x10#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Block w pe ⋆ (Block w pr ⋆ (Block w pb ⋆ (Block w pu ⋆ (w.Easy h { url := v, pathAsIs := true, headers := hl, writeFn := w.sinkWrite, writeData := S + 0x200#64 } s2 ⋆ (w.Slist hl lines2 ⋆ (Word buf (S + 0x200#64) ⋆ (Word (BitVec.ofNat 64 data.length) (S + 0x208#64) ⋆ (Word (.ofNat 64 (receive data.length chunks).length) (S + 0x210#64) ⋆ (Eq ((receive data.length chunks ++ rest).At buf) ⋆ (Owned 8 (S - 8#64) ⋆ (Word h (S + 0x18#64) ⋆ (Word hl (S + 0xf8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Jvm w env false ⋆ (MStr w pk key ⋆ (Owned 256 (S + 0x100#64) ⋆ (Saved S t0 ra ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (w.lib ⋆ (F ⋆ (Reserve (e + 32) (S - 8#64)))))))))))))))))))))))))))) hm (by ac_rfl))
  replace hm := word_owned (mem_perm (Q := Word buf (S + 0x200#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Block w pe ⋆ (Block w pr ⋆ (Block w pb ⋆ (Block w pu ⋆ (w.Easy h { url := v, pathAsIs := true, headers := hl, writeFn := w.sinkWrite, writeData := S + 0x200#64 } s2 ⋆ (w.Slist hl lines2 ⋆ (Word (BitVec.ofNat 64 data.length) (S + 0x208#64) ⋆ (Word (.ofNat 64 (receive data.length chunks).length) (S + 0x210#64) ⋆ (Eq ((receive data.length chunks ++ rest).At buf) ⋆ (Owned 8 (S - 8#64) ⋆ (Word h (S + 0x18#64) ⋆ (Word hl (S + 0xf8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Jvm w env false ⋆ (MStr w pk key ⋆ (Owned 256 (S + 0x100#64) ⋆ (Saved S t0 ra ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (w.lib ⋆ (F ⋆ (Reserve (e + 32) (S - 8#64)))))))))))))))))))))))))))) hm (by ac_rfl))
  replace hm := word_owned (mem_perm (Q := Word (BitVec.ofNat 64 data.length) (S + 0x208#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Block w pe ⋆ (Block w pr ⋆ (Block w pb ⋆ (Block w pu ⋆ (w.Easy h { url := v, pathAsIs := true, headers := hl, writeFn := w.sinkWrite, writeData := S + 0x200#64 } s2 ⋆ (w.Slist hl lines2 ⋆ (Word (.ofNat 64 (receive data.length chunks).length) (S + 0x210#64) ⋆ (Eq ((receive data.length chunks ++ rest).At buf) ⋆ (Owned 8 (S - 8#64) ⋆ (Word h (S + 0x18#64) ⋆ (Word hl (S + 0xf8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Jvm w env false ⋆ (MStr w pk key ⋆ (Owned 256 (S + 0x100#64) ⋆ (Saved S t0 ra ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (w.lib ⋆ (F ⋆ (Reserve (e + 32) (S - 8#64)))))))))))))))))))))))))))) hm (by ac_rfl))
  exact after_transfer ext out t11 t0 ra (pu := pu) (len := .ofNat 64 (receive data.length chunks).length) (h := h) (hdrs := hl) (status := s2) (o := { url := v, pathAsIs := true, headers := hl, writeFn := w.sinkWrite, writeData := S + 0x200#64 }) (lines := lines2) hfmt hal hs hdf hcs hrl
    (fun hok s hax => hgood hn hv hu hlines2 hrange hrl hperf hok hax)
    (fun hrc => by
      rcases hurl with h | h
      · exact h
      · rcases hrefused hrc with h' | h' | h'
        · exact hfails h'
        · exact hfails (hnull (hh.symm.trans h'))
        · obtain ⟨req, hr⟩ := hreq lines2
          exact absurd ⟨_, req, h, hr⟩ h')
    (fun hrc hst => by
      rcases hst with h' | hst
      · exact hfails h'
      · rcases hurl with h | h
        · exact h
        · obtain ⟨req, hr⟩ := hreq lines2
          obtain ⟨u, hu', hall⟩ := hperf hrc
          obtain rfl : u = objectUrl bucket key region := Option.some.inj (hu'.symm.trans h)
          refine hanswer lines req hsigned (by rw [← hlines2]; exact hr) fun h6 => hst ?_
          exact BitVec.eq_of_toNat_eq ((hall req hr).1.trans h6))
    (mem_perm hm (by ac_rfl)) hk

end LeanS3Kraken.Refinement
