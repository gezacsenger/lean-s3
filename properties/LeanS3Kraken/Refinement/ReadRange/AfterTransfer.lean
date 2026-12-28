module

/-
The end of `readRange`: everything after `curl_easy_perform` returns, and the exits for a
bad buffer and for running out of memory.

`after_transfer`: the code returns to its caller with the number of received bytes. If
no exception is pending, the transfer succeeded and the status was 206. It frees each
block once.
-/
import Kraken.SeparationTactics
import Kraken.Tactics
import Kraken.X64.Parser
import Kraken.X64.Sep
import Std.Tactic.BVDecide
public import LeanS3Kraken.Refinement.ReadRange.Contracts

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Parser Kraken.X64.Stack Kraken.X64.SysV Std.ExtHashMap

@[expose] public section

namespace LeanS3Kraken.Refinement

open LeanS3Kraken.Spec LeanS3Kraken.Implementation LeanS3Kraken.Assumptions

/-- What the callee-saved registers hold. -/
abbrev CS (t : MachineData) (b bp r12 r13 r14 r15 : BitVec 64) : Prop :=
  t.regs.rbx.toBitVec = b ∧ t.regs.rbp.toBitVec = bp ∧ t.regs.r12.toBitVec = r12 ∧
  t.regs.r13.toBitVec = r13 ∧ t.regs.r14.toBitVec = r14 ∧ t.regs.r15.toBitVec = r15

theorem CS.saved {t u : MachineData} {b bp r12 r13 r14 r15 : BitVec 64}
    (r : CS t b bp r12 r13 r14 r15) (s : SavedRegs t u) : CS u b bp r12 r13 r14 r15 :=
  ⟨by rw [s.1]; exact r.1, by rw [s.2.1]; exact r.2.1, by rw [s.2.2.1]; exact r.2.2.1,
   by rw [s.2.2.2.1]; exact r.2.2.2.1, by rw [s.2.2.2.2.1]; exact r.2.2.2.2.1,
   by rw [s.2.2.2.2.2]; exact r.2.2.2.2.2⟩

theorem wrap (a : BitVec 64) (n : Nat) : BitVec.ofNat 64 ((a.toNat + n) % 18446744073709551616) = a + BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq; simp
theorem le_zero_iff (r : BitVec 64) : (r.msb != false || r == 0#64) = true ↔ r.toInt ≤ 0 := by
  rw [BitVec.toInt_eq_msb_cond, Bool.or_eq_true, beq_iff_eq]
  have h := r.isLt
  have h0 : r = 0#64 ↔ r.toNat = 0 := ⟨fun e => by simp [e], fun e => BitVec.eq_of_toNat_eq (by simpa using e)⟩
  rw [h0]
  cases hm : r.msb <;> simp <;> omega

theorem sub_sub8 (r : BitVec 64) : r - 8#64 - 8#64 = r - 16#64 ∧ r - 16#64 - 8#64 = r - 24#64 ∧
    r - 24#64 - 8#64 = r - 32#64 ∧ r - 32#64 - 8#64 = r - 40#64 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> bv_omega
theorem sub_steps (r : BitVec 64) : r + 0x258#64 - 8#64 = r + 0x250#64 ∧ r + 0x250#64 - 8#64 = r + 0x248#64 ∧
    r + 0x248#64 - 8#64 = r + 0x240#64 ∧ r + 0x240#64 - 8#64 = r + 0x238#64 ∧ r + 0x238#64 - 8#64 = r + 0x230#64 ∧
    r + 0x230#64 - 8#64 = r + 0x228#64 ∧ r + 0x228#64 - 0x228#64 = r := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_omega
/-- The caller's registers and the return address, as saved at the top of the frame. -/
def Saved (S : BitVec 64) (c : MachineData) (ra : Int64) : Mem 64 → Prop :=
  Word c.regs.rbx.toBitVec (S + 0x228#64) ⋆ (Word c.regs.rbp.toBitVec (S + 0x230#64) ⋆
  (Word c.regs.r12.toBitVec (S + 0x238#64) ⋆ (Word c.regs.r13.toBitVec (S + 0x240#64) ⋆
  (Word c.regs.r14.toBitVec (S + 0x248#64) ⋆ (Word c.regs.r15.toBitVec (S + 0x250#64) ⋆
  RetCell ra (S + 0x258#64))))))

theorem low32 (len a : BitVec 64) : Word len a =
    Eq ((Int.toBytes 4 (len.setWidth 32).toInt).At a) ⋆ Eq (((Int.toBytes 8 len.toInt).drop 4).At (a + 4#64)) := by
  have h4 : (Int.toBytes 8 len.toInt).take 4 = Int.toBytes 4 (len.setWidth 32).toInt := by
    have h1 : (Int.toBytes 8 len.toInt).take 4 = Int.toBytes 4 len.toInt := by simp [Int.toBytes]
    rw [h1, ← Int.toBytes_emod 4 len.toInt, ← Int.toBytes_emod 4 (len.setWidth 32).toInt]
    congr 1
    simp only [Int.take, BitVec.toInt_eq_toNat_bmod, BitVec.toNat_setWidth, Int.bmod]
    split <;> split <;> omega
  rw [← h4]
  have := Mem.At_append_sep ((Int.toBytes 8 len.toInt).take 4) ((Int.toBytes 8 len.toInt).drop 4) a
    (by simp [Int.toBytes_length])
  rw [List.take_append_drop, List.length_take, Int.toBytes_length] at this
  exact this

/-- What `readRange` leaves when it returns to `ra`: `data'` in the buffer, its own stack
    given up, and `Good` if no exception is pending. -/
def Returns (w : World) (d : Nat) (t0 : MachineData) (ra : Int64) (S env jr je buf : BitVec 64) (data : List UInt8)
    (F : Mem 64 → Prop) (post : MachineState → Prop) (Good : MachineData → List UInt8 → Prop) (Bad : Prop) : Prop :=
  ∀ (s : MachineData) (thrown : Bool) (data' : List UInt8), s.regs.rsp.toBitVec = S + 0x260#64 →
    s.df = false → SavedRegs t0 s → data'.length = data.length → (thrown = false → Good s data') → (thrown = true → Bad) →
    (s.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 (S + 0x228#64) ⋆ (Owned 8 (S + 0x230#64) ⋆ (Owned 8 (S + 0x238#64) ⋆ (Owned 8 (S + 0x240#64) ⋆ (Owned 8 (S + 0x248#64) ⋆ (Owned 8 (S + 0x250#64) ⋆ (Owned 8 (S + 0x258#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Owned 8 (S + 0x210#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env thrown ⋆ (Eq (data'.At buf) ⋆ (w.Pool ⋆ (w.lib ⋆ (F))))))))))))))))))))))))))) → post ⟨s, ra⟩

private theorem from_36 (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 v0 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Word v0 (S + 0x8#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rdi.toBitVec = v0 →
      (u.dmem =⋆ RetCell (pcAt ext 39) (S - 8#64) ⋆ (Word v0 (S + 0x8#64) ⋆ (M))) →
      Runs ext u (entry ext "free") post) :
    Runs ext t (pcAt ext 36) post := by
  have h1 := mem_perm (Q := Word v0 (S + 0x8#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))) hm (by ac_rfl)
  obtain ⟨bs2, hb2, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Word v0 (S + 0x8#64) ⋆ (M))) hm (by ac_rfl))
  have h2 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb2⟩ ((pcAt ext 39).toBitVec).toInt
  replace hm : _ =⋆ RetCell (pcAt ext 39) (S - 8#64) ⋆ (Word v0 (S + 0x8#64) ⋆ (M)) := hm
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

private theorem from_39 (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rdi.toBitVec = x12 →
      (u.dmem =⋆ RetCell (pcAt ext 41) (S - 8#64) ⋆ (M)) →
      Runs ext u (entry ext "free") post) :
    Runs ext t (pcAt ext 39) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt ext 41).toBitVec).toInt
  replace hm : _ =⋆ RetCell (pcAt ext 41) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

private theorem from_41 (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rdi.toBitVec = x13 →
      (u.dmem =⋆ RetCell (pcAt ext 43) (S - 8#64) ⋆ (M)) →
      Runs ext u (entry ext "free") post) :
    Runs ext t (pcAt ext 41) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt ext 43).toBitVec).toInt
  replace hm : _ =⋆ RetCell (pcAt ext 43) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

private theorem from_43 (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rdi.toBitVec = bp →
      (u.dmem =⋆ RetCell (pcAt ext 45) (S - 8#64) ⋆ (M)) →
      Runs ext u (entry ext "free") post) :
    Runs ext t (pcAt ext 43) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt ext 45).toBitVec).toInt
  replace hm : _ =⋆ RetCell (pcAt ext 45) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

private theorem from_45 (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rdi.toBitVec = x14 →
      (u.dmem =⋆ RetCell (pcAt ext 47) (S - 8#64) ⋆ (M)) →
      Runs ext u (entry ext "free") post) :
    Runs ext t (pcAt ext 45) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt ext 47).toBitVec).toInt
  replace hm : _ =⋆ RetCell (pcAt ext 47) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

private theorem from_47 (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (t : MachineData)
    (S vbx vbp v12 v13 v14 v15 : BitVec 64) (lo : BitVec 32) (ra : Int64)
    (M : Mem 64 → Prop) (post : MachineState → Prop) (hs : t.regs.rsp.toBitVec = S)
    (hm : t.dmem =⋆ Eq ((Int.toBytes 4 lo.toInt).At (S + 0x210#64)) ⋆ (Word vbx (S + 0x228#64) ⋆
      (Word vbp (S + 0x230#64) ⋆ (Word v12 (S + 0x238#64) ⋆ (Word v13 (S + 0x240#64) ⋆
      (Word v14 (S + 0x248#64) ⋆ (Word v15 (S + 0x250#64) ⋆ (RetCell ra (S + 0x258#64) ⋆ M))))))))
    (h : ∀ u : MachineData, u.dmem = t.dmem → u.df = t.df → u.regs.rsp.toBitVec = S + 0x260#64 →
      u.regs.rax.toBitVec = lo.setWidth 64 → u.regs.rbx.toBitVec = vbx → u.regs.rbp.toBitVec = vbp →
      u.regs.r12.toBitVec = v12 → u.regs.r13.toBitVec = v13 → u.regs.r14.toBitVec = v14 →
      u.regs.r15.toBitVec = v15 → post ⟨u, ra⟩) :
    Runs ext t (pcAt ext 47) post := by
  subst hs
  have c1 := BitVec.add_comm 0x228#64 t.regs.rsp.toBitVec
  have e1 := add_add t.regs.rsp.toBitVec 0x228#64 8#64 0x230#64 rfl
  have e2 := add_add t.regs.rsp.toBitVec 0x230#64 8#64 0x238#64 rfl
  have e3 := add_add t.regs.rsp.toBitVec 0x238#64 8#64 0x240#64 rfl
  have e4 := add_add t.regs.rsp.toBitVec 0x240#64 8#64 0x248#64 rfl
  have e5 := add_add t.regs.rsp.toBitVec 0x248#64 8#64 0x250#64 rfl
  have e6 := add_add t.regs.rsp.toBitVec 0x250#64 8#64 0x258#64 rfl
  have e7 := add_add t.regs.rsp.toBitVec 0x258#64 8#64 0x260#64 rfl
  have h1 := hm; rw [sep_comm_l] at h1
  have h2 := hm; rw [bring3] at h2
  have h3 := hm; rw [bring4] at h3
  have h4 := hm; rw [bring5] at h4
  have h5 := hm; rw [bring6] at h5
  have h6 := hm; rw [bring7] at h6
  have h7 := hm; rw [bring8] at h7
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }); exact hm
  case h_len => exact Int.toBytes_length 4 _
  kstep
  case h_mem => tactic => simp (config := { zetaDelta := true }) [c1, e1, e2, e3, e4, e5, e6]; exact h1
  case h_len => exact Int.toBytes_length 8 _
  kstep
  case h_mem => tactic => simp (config := { zetaDelta := true }) [c1, e1, e2, e3, e4, e5, e6]; exact h2
  case h_len => exact Int.toBytes_length 8 _
  kstep
  case h_mem => tactic => simp (config := { zetaDelta := true }) [c1, e1, e2, e3, e4, e5, e6]; exact h3
  case h_len => exact Int.toBytes_length 8 _
  kstep
  case h_mem => tactic => simp (config := { zetaDelta := true }) [c1, e1, e2, e3, e4, e5, e6]; exact h4
  case h_len => exact Int.toBytes_length 8 _
  kstep
  case h_mem => tactic => simp (config := { zetaDelta := true }) [c1, e1, e2, e3, e4, e5, e6]; exact h5
  case h_len => exact Int.toBytes_length 8 _
  kstep
  case h_mem => tactic => simp (config := { zetaDelta := true }) [c1, e1, e2, e3, e4, e5, e6]; exact h6
  case h_len => exact Int.toBytes_length 8 _
  kstep
  case h_mem => tactic => simp (config := { zetaDelta := true }) [c1, e1, e2, e3, e4, e5, e6]; exact h7
  case h_len => exact Int.toBytes_length 8 _
  kstep 0
  tactic =>
  rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl ra.toBitVec, Int64.ofBitVec_toBitVec]
  refine .done _ (h _ rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp (config := { zetaDelta := true }) [c1, e1, e2, e3, e4, e5, e6, e7]
  · simp only [BitVec.ofInt_ofBytes_toBytes 32 4 rfl lo]
  all_goals exact rt _

/-- The frees and the return. -/
theorem release (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] {d : Nat} {w : World} (out : Outside w ext d) (t t0 : MachineData) (ra : Int64)
    {S : BitVec 64} {env pr pb pk pe x15 pu len jr je buf : BitVec 64} {thrown : Bool} {data data' : List UInt8} {F : Mem 64 → Prop} {post : MachineState → Prop} {Good : MachineData → List UInt8 → Prop} {Bad : Prop}
    (hal : S.toNat % 16 = 0) (hs : t.regs.rsp.toBitVec = S) (hdf : t.df = false)
    (hcs : CS t env pr pb pk pe x15) (hlen : data'.length = data.length)
    (hgood : thrown = false → ∀ s : MachineData, s.regs.rax.toBitVec = (len.setWidth 32).setWidth 64 → Good s data')
    (hthrown : thrown = true → Bad)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Word len (S + 0x210#64) ⋆ (Saved S t0 ra ⋆ (Block w pu ⋆ (Block w pb ⋆ (Block w pk ⋆ (Block w pr ⋆ (Block w pe ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env thrown ⋆ (Eq (data'.At buf) ⋆ (w.Pool ⋆ (w.lib ⋆ (F))))))))))))))))))))))))))
    (hk : Returns w d t0 ra S env jr je buf data F post Good Bad) :
    Runs ext t (pcAt ext 36) post := by
  refine from_36 ext t S env pr pb pk pe x15 pu (Reserve d (S - 8#64) ⋆ (Word len (S + 0x210#64) ⋆ (Saved S t0 ra ⋆ (Block w pu ⋆ (Block w pb ⋆ (Block w pk ⋆ (Block w pr ⋆ (Block w pe ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env thrown ⋆ (Eq (data'.At buf) ⋆ (w.Pool ⋆ (w.lib ⋆ (F)))))))))))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro u hcu hdu hur f1 hum
  replace hdu := hdu.trans hdf
  replace hum := mem_perm (Q := RetCell (pcAt ext 39) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((Block w pu) ⋆ (w.lib ⋆ (Word pu (S + 0x8#64) ⋆ (Word len (S + 0x210#64) ⋆ (Saved S t0 ra ⋆ (Block w pb ⋆ (Block w pk ⋆ (Block w pr ⋆ (Block w pe ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env thrown ⋆ (Eq (data'.At buf) ⋆ (w.Pool ⋆ (F)))))))))))))))))))))))))) hum (by ac_rfl)
  refine call_fn (P := Block w pu) (R := Word pu (S + 0x8#64) ⋆ (Word len (S + 0x210#64) ⋆ (Saved S t0 ra ⋆ (Block w pb ⋆ (Block w pk ⋆ (Block w pr ⋆ (Block w pe ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env thrown ⋆ (Eq (data'.At buf) ⋆ (w.Pool ⋆ (F)))))))))))))))))))))) (out.free) hal hur hdu (by rw [f1]) hum ?_
  intro t1 Q hQ hsv hdf hs hm
  replace hcs := hcu.saved hsv
  rw [hQ, emp_sep] at hm
  clear hQ hsv hcu hdu hur hum
  refine from_39 ext t1 S env pr pb pk pe x15 (Word pu (S + 0x8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word len (S + 0x210#64) ⋆ (Saved S t0 ra ⋆ (Block w pb ⋆ (Block w pk ⋆ (Block w pr ⋆ (Block w pe ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env thrown ⋆ (Eq (data'.At buf) ⋆ (w.Pool ⋆ (w.lib ⋆ (F)))))))))))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro u hcu hdu hur f1 hum
  replace hdu := hdu.trans hdf
  replace hum := mem_perm (Q := RetCell (pcAt ext 41) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((Block w pb) ⋆ (w.lib ⋆ (Word pu (S + 0x8#64) ⋆ (Word len (S + 0x210#64) ⋆ (Saved S t0 ra ⋆ (Block w pk ⋆ (Block w pr ⋆ (Block w pe ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env thrown ⋆ (Eq (data'.At buf) ⋆ (w.Pool ⋆ (F))))))))))))))))))))))))) hum (by ac_rfl)
  refine call_fn (P := Block w pb) (R := Word pu (S + 0x8#64) ⋆ (Word len (S + 0x210#64) ⋆ (Saved S t0 ra ⋆ (Block w pk ⋆ (Block w pr ⋆ (Block w pe ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env thrown ⋆ (Eq (data'.At buf) ⋆ (w.Pool ⋆ (F))))))))))))))))))))) (out.free) hal hur hdu (by rw [f1]) hum ?_
  intro t2 Q hQ hsv hdf hs hm
  replace hcs := hcu.saved hsv
  rw [hQ, emp_sep] at hm
  clear hQ hsv hcu hdu hur hum
  refine from_41 ext t2 S env pr pb pk pe x15 (Word pu (S + 0x8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word len (S + 0x210#64) ⋆ (Saved S t0 ra ⋆ (Block w pk ⋆ (Block w pr ⋆ (Block w pe ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env thrown ⋆ (Eq (data'.At buf) ⋆ (w.Pool ⋆ (w.lib ⋆ (F))))))))))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro u hcu hdu hur f1 hum
  replace hdu := hdu.trans hdf
  replace hum := mem_perm (Q := RetCell (pcAt ext 43) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((Block w pk) ⋆ (w.lib ⋆ (Word pu (S + 0x8#64) ⋆ (Word len (S + 0x210#64) ⋆ (Saved S t0 ra ⋆ (Block w pr ⋆ (Block w pe ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env thrown ⋆ (Eq (data'.At buf) ⋆ (w.Pool ⋆ (F)))))))))))))))))))))))) hum (by ac_rfl)
  refine call_fn (P := Block w pk) (R := Word pu (S + 0x8#64) ⋆ (Word len (S + 0x210#64) ⋆ (Saved S t0 ra ⋆ (Block w pr ⋆ (Block w pe ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env thrown ⋆ (Eq (data'.At buf) ⋆ (w.Pool ⋆ (F)))))))))))))))))))) (out.free) hal hur hdu (by rw [f1]) hum ?_
  intro t3 Q hQ hsv hdf hs hm
  replace hcs := hcu.saved hsv
  rw [hQ, emp_sep] at hm
  clear hQ hsv hcu hdu hur hum
  refine from_43 ext t3 S env pr pb pk pe x15 (Word pu (S + 0x8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word len (S + 0x210#64) ⋆ (Saved S t0 ra ⋆ (Block w pr ⋆ (Block w pe ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env thrown ⋆ (Eq (data'.At buf) ⋆ (w.Pool ⋆ (w.lib ⋆ (F)))))))))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro u hcu hdu hur f1 hum
  replace hdu := hdu.trans hdf
  replace hum := mem_perm (Q := RetCell (pcAt ext 45) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((Block w pr) ⋆ (w.lib ⋆ (Word pu (S + 0x8#64) ⋆ (Word len (S + 0x210#64) ⋆ (Saved S t0 ra ⋆ (Block w pe ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env thrown ⋆ (Eq (data'.At buf) ⋆ (w.Pool ⋆ (F))))))))))))))))))))))) hum (by ac_rfl)
  refine call_fn (P := Block w pr) (R := Word pu (S + 0x8#64) ⋆ (Word len (S + 0x210#64) ⋆ (Saved S t0 ra ⋆ (Block w pe ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env thrown ⋆ (Eq (data'.At buf) ⋆ (w.Pool ⋆ (F))))))))))))))))))) (out.free) hal hur hdu (by rw [f1]) hum ?_
  intro t4 Q hQ hsv hdf hs hm
  replace hcs := hcu.saved hsv
  rw [hQ, emp_sep] at hm
  clear hQ hsv hcu hdu hur hum
  refine from_45 ext t4 S env pr pb pk pe x15 (Word pu (S + 0x8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word len (S + 0x210#64) ⋆ (Saved S t0 ra ⋆ (Block w pe ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env thrown ⋆ (Eq (data'.At buf) ⋆ (w.Pool ⋆ (w.lib ⋆ (F))))))))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro u hcu hdu hur f1 hum
  replace hdu := hdu.trans hdf
  replace hum := mem_perm (Q := RetCell (pcAt ext 47) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((Block w pe) ⋆ (w.lib ⋆ (Word pu (S + 0x8#64) ⋆ (Word len (S + 0x210#64) ⋆ (Saved S t0 ra ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env thrown ⋆ (Eq (data'.At buf) ⋆ (w.Pool ⋆ (F)))))))))))))))))))))) hum (by ac_rfl)
  refine call_fn (P := Block w pe) (R := Word pu (S + 0x8#64) ⋆ (Word len (S + 0x210#64) ⋆ (Saved S t0 ra ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env thrown ⋆ (Eq (data'.At buf) ⋆ (w.Pool ⋆ (F)))))))))))))))))) (out.free) hal hur hdu (by rw [f1]) hum ?_
  intro t5 Q hQ hsv hdf hs hm
  replace hcs := hcu.saved hsv
  rw [hQ, emp_sep] at hm
  clear hQ hsv hcu hdu hur hum
  rw [Saved, low32 len] at hm
  refine from_47 ext t5 S t0.regs.rbx.toBitVec t0.regs.rbp.toBitVec t0.regs.r12.toBitVec t0.regs.r13.toBitVec t0.regs.r14.toBitVec t0.regs.r15.toBitVec (len.setWidth 32) ra
    (Eq (((Int.toBytes 8 len.toInt).drop 4).At (S + 0x210#64 + 4#64)) ⋆ (Owned 8 (S - 8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env thrown ⋆ (Eq (data'.At buf) ⋆ (w.Pool ⋆ (w.lib ⋆ (F)))))))))))))))))))) _ hs (mem_perm hm (by ac_rfl)) ?_
  intro s hd hf hsp hax a1 a2 a3 a4 a5 a6
  rw [← hd] at hm
  replace hm := mem_perm (Q := Word len (S + 0x210#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x228#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x230#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x250#64) ⋆ (RetCell ra (S + 0x258#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env thrown ⋆ (Eq (data'.At buf) ⋆ (w.Pool ⋆ (w.lib ⋆ (F))))))))))))))))))))))))))) hm (by rw [low32 len]; ac_rfl)
  replace hm := word_owned (mem_perm (Q := Word len (S + 0x210#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x228#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x230#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x250#64) ⋆ (RetCell ra (S + 0x258#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env thrown ⋆ (Eq (data'.At buf) ⋆ (w.Pool ⋆ (w.lib ⋆ (F))))))))))))))))))))))))))) hm (by ac_rfl))
  replace hm := word_owned (mem_perm (Q := Word t0.regs.rbx.toBitVec (S + 0x228#64) ⋆ (Owned 8 (S + 0x210#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x230#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x250#64) ⋆ (RetCell ra (S + 0x258#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env thrown ⋆ (Eq (data'.At buf) ⋆ (w.Pool ⋆ (w.lib ⋆ (F))))))))))))))))))))))))))) hm (by ac_rfl))
  replace hm := word_owned (mem_perm (Q := Word t0.regs.rbp.toBitVec (S + 0x230#64) ⋆ (Owned 8 (S + 0x228#64) ⋆ (Owned 8 (S + 0x210#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x250#64) ⋆ (RetCell ra (S + 0x258#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env thrown ⋆ (Eq (data'.At buf) ⋆ (w.Pool ⋆ (w.lib ⋆ (F))))))))))))))))))))))))))) hm (by ac_rfl))
  replace hm := word_owned (mem_perm (Q := Word t0.regs.r12.toBitVec (S + 0x238#64) ⋆ (Owned 8 (S + 0x230#64) ⋆ (Owned 8 (S + 0x228#64) ⋆ (Owned 8 (S + 0x210#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x250#64) ⋆ (RetCell ra (S + 0x258#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env thrown ⋆ (Eq (data'.At buf) ⋆ (w.Pool ⋆ (w.lib ⋆ (F))))))))))))))))))))))))))) hm (by ac_rfl))
  replace hm := word_owned (mem_perm (Q := Word t0.regs.r13.toBitVec (S + 0x240#64) ⋆ (Owned 8 (S + 0x238#64) ⋆ (Owned 8 (S + 0x230#64) ⋆ (Owned 8 (S + 0x228#64) ⋆ (Owned 8 (S + 0x210#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x250#64) ⋆ (RetCell ra (S + 0x258#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env thrown ⋆ (Eq (data'.At buf) ⋆ (w.Pool ⋆ (w.lib ⋆ (F))))))))))))))))))))))))))) hm (by ac_rfl))
  replace hm := word_owned (mem_perm (Q := Word t0.regs.r14.toBitVec (S + 0x248#64) ⋆ (Owned 8 (S + 0x240#64) ⋆ (Owned 8 (S + 0x238#64) ⋆ (Owned 8 (S + 0x230#64) ⋆ (Owned 8 (S + 0x228#64) ⋆ (Owned 8 (S + 0x210#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x250#64) ⋆ (RetCell ra (S + 0x258#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env thrown ⋆ (Eq (data'.At buf) ⋆ (w.Pool ⋆ (w.lib ⋆ (F))))))))))))))))))))))))))) hm (by ac_rfl))
  replace hm := word_owned (mem_perm (Q := Word t0.regs.r15.toBitVec (S + 0x250#64) ⋆ (Owned 8 (S + 0x248#64) ⋆ (Owned 8 (S + 0x240#64) ⋆ (Owned 8 (S + 0x238#64) ⋆ (Owned 8 (S + 0x230#64) ⋆ (Owned 8 (S + 0x228#64) ⋆ (Owned 8 (S + 0x210#64) ⋆ (RetCell ra (S + 0x258#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env thrown ⋆ (Eq (data'.At buf) ⋆ (w.Pool ⋆ (w.lib ⋆ (F))))))))))))))))))))))))))) hm (by ac_rfl))
  replace hm := word_owned (mem_perm (Q := RetCell ra (S + 0x258#64) ⋆ (Owned 8 (S + 0x250#64) ⋆ (Owned 8 (S + 0x248#64) ⋆ (Owned 8 (S + 0x240#64) ⋆ (Owned 8 (S + 0x238#64) ⋆ (Owned 8 (S + 0x230#64) ⋆ (Owned 8 (S + 0x228#64) ⋆ (Owned 8 (S + 0x210#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env thrown ⋆ (Eq (data'.At buf) ⋆ (w.Pool ⋆ (w.lib ⋆ (F))))))))))))))))))))))))))) hm (by ac_rfl))
  replace hm := word_owned (mem_perm (Q := Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x258#64) ⋆ (Owned 8 (S + 0x250#64) ⋆ (Owned 8 (S + 0x248#64) ⋆ (Owned 8 (S + 0x240#64) ⋆ (Owned 8 (S + 0x238#64) ⋆ (Owned 8 (S + 0x230#64) ⋆ (Owned 8 (S + 0x228#64) ⋆ (Owned 8 (S + 0x210#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env thrown ⋆ (Eq (data'.At buf) ⋆ (w.Pool ⋆ (w.lib ⋆ (F))))))))))))))))))))))))))) hm (by ac_rfl))
  exact hk s thrown data' hsp (hf.trans hdf) ⟨UInt64.eq_of_toBitVec_eq a1, UInt64.eq_of_toBitVec_eq a2, UInt64.eq_of_toBitVec_eq a3,
    UInt64.eq_of_toBitVec_eq a4, UInt64.eq_of_toBitVec_eq a5, UInt64.eq_of_toBitVec_eq a6⟩ hlen (fun h => hgood h s hax) hthrown (mem_perm hm (by ac_rfl))

private theorem from_112 (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 v0 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Word v0 (S + 0xf8#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rdi.toBitVec = v0 →
      (u.dmem =⋆ RetCell (pcAt ext 115) (S - 8#64) ⋆ (Word v0 (S + 0xf8#64) ⋆ (M))) →
      Runs ext u (entry ext "curl_slist_free_all") post) :
    Runs ext t (pcAt ext 112) post := by
  have h1 := mem_perm (Q := Word v0 (S + 0xf8#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))) hm (by ac_rfl)
  obtain ⟨bs2, hb2, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Word v0 (S + 0xf8#64) ⋆ (M))) hm (by ac_rfl))
  have h2 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb2⟩ ((pcAt ext 115).toBitVec).toInt
  replace hm : _ =⋆ RetCell (pcAt ext 115) (S - 8#64) ⋆ (Word v0 (S + 0xf8#64) ⋆ (M)) := hm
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

private theorem from_115 (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (t : MachineData)
    (post : MachineState → Prop) (h : Runs ext t (pcAt ext 36) post) : Runs ext t (pcAt ext 115) post := by
  sym =>
  kstep 1
  tactic => exact h

/-- Freeing the header list, then `release`. -/
theorem cleanup (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] {d : Nat} {w : World} (out : Outside w ext d) (t t0 : MachineData) (ra : Int64)
    {S : BitVec 64} {env pr pb pk pe x15 pu len jr je buf : BitVec 64} {hdrs : BitVec 64} {lines : List (List UInt8)} {thrown : Bool} {data data' : List UInt8} {F : Mem 64 → Prop} {post : MachineState → Prop} {Good : MachineData → List UInt8 → Prop} {Bad : Prop}
    (hal : S.toNat % 16 = 0) (hs : t.regs.rsp.toBitVec = S) (hdf : t.df = false)
    (hcs : CS t env pr pb pk pe x15) (hlen : data'.length = data.length)
    (hgood : thrown = false → ∀ s : MachineData, s.regs.rax.toBitVec = (len.setWidth 32).setWidth 64 → Good s data')
    (hthrown : thrown = true → Bad)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Word len (S + 0x210#64) ⋆ (Saved S t0 ra ⋆ (Block w pu ⋆ (Block w pb ⋆ (Block w pk ⋆ (Block w pr ⋆ (Block w pe ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env thrown ⋆ (Eq (data'.At buf) ⋆ (w.Pool ⋆ (w.lib ⋆ (F ⋆ (Word hdrs (S + 0xf8#64) ⋆ (w.Slist hdrs lines)))))))))))))))))))))))))))
    (hk : Returns w d t0 ra S env jr je buf data F post Good Bad) :
    Runs ext t (pcAt ext 112) post := by
  refine from_112 ext t S env pr pb pk pe x15 hdrs (Reserve d (S - 8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Word len (S + 0x210#64) ⋆ (Saved S t0 ra ⋆ (Block w pu ⋆ (Block w pb ⋆ (Block w pk ⋆ (Block w pr ⋆ (Block w pe ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env thrown ⋆ (Eq (data'.At buf) ⋆ (w.Pool ⋆ (w.lib ⋆ (F ⋆ (w.Slist hdrs lines))))))))))))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro u hcu hdu hur f1 hum
  replace hdu := hdu.trans hdf
  replace hum := mem_perm (Q := RetCell (pcAt ext 115) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((w.Slist hdrs lines) ⋆ (w.lib ⋆ (Word hdrs (S + 0xf8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Word len (S + 0x210#64) ⋆ (Saved S t0 ra ⋆ (Block w pu ⋆ (Block w pb ⋆ (Block w pk ⋆ (Block w pr ⋆ (Block w pe ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env thrown ⋆ (Eq (data'.At buf) ⋆ (w.Pool ⋆ (F))))))))))))))))))))))))))) hum (by ac_rfl)
  refine call_fn (P := w.Slist hdrs lines) (R := Word hdrs (S + 0xf8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Word len (S + 0x210#64) ⋆ (Saved S t0 ra ⋆ (Block w pu ⋆ (Block w pb ⋆ (Block w pk ⋆ (Block w pr ⋆ (Block w pe ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env thrown ⋆ (Eq (data'.At buf) ⋆ (w.Pool ⋆ (F))))))))))))))))))))))) (out.slist_free_all lines) hal hur hdu (by rw [f1]) hum ?_
  intro t1 Q hQ hsv hdf hs hm
  replace hcs := hcu.saved hsv
  rw [hQ, emp_sep] at hm
  clear hQ hsv hcu hdu hur hum
  refine from_115 ext t1 _ ?_
  replace hm := word_owned (mem_perm (Q := Word hdrs (S + 0xf8#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Word len (S + 0x210#64) ⋆ (Saved S t0 ra ⋆ (Block w pu ⋆ (Block w pb ⋆ (Block w pk ⋆ (Block w pr ⋆ (Block w pe ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env thrown ⋆ (Eq (data'.At buf) ⋆ (w.Pool ⋆ (w.lib ⋆ (F)))))))))))))))))))))))))) hm (by ac_rfl))
  exact release ext out t1 t0 ra (pu := pu) (len := len) hal hs hdf hcs hlen hgood hthrown (mem_perm hm (by ac_rfl)) hk

private theorem from_152 (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 irax : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hirax : t.regs.rax.toBitVec = irax)
    (hm : t.dmem =⋆ M)
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S →
      u.regs.rax.toBitVec = irax →
      (u.dmem =⋆ M) →
      if irax.setWidth 32 = 0#32 then Runs ext u (pcAt ext 165) post else Runs ext u (pcAt ext 154) post) :
    Runs ext t (pcAt ext 152) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  subst hirax
  sym =>
  kstep 2
  tactic =>
  have hr : BitVec.ofNat 32 t.regs.rax.toNat = t.regs.rax.toBitVec.setWidth 32 := by
    apply BitVec.eq_of_toNat_eq; simp
  refine all_ite (fun hc => ?_) (fun hc => ?_)
  · simp (config := { zetaDelta := true }) [wrap, rt, hr] at hc
    refine (ite_eq_left (hc)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)
  · simp (config := { zetaDelta := true }) [wrap, rt, hr] at hc
    refine (ite_eq_right (hc)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

private theorem from_165 (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 v0 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S + 0x28#64) ⋆ (Word v0 (S + 0x18#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rdi.toBitVec = v0 →
      u.regs.rsi.toBitVec = 0x200002#64 →
      u.regs.rdx.toBitVec = S + 0x28#64 →
      (u.dmem =⋆ RetCell (pcAt ext 172) (S - 8#64) ⋆ (Word 0#64 (S + 0x28#64) ⋆ (Word v0 (S + 0x18#64) ⋆ (M)))) →
      Runs ext u (entry ext "curl_easy_getinfo") post) :
    Runs ext t (pcAt ext 165) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x28#64) ⋆ (Word v0 (S + 0x18#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ (0#64).toInt
  replace hm : _ =⋆ Word 0#64 (S + 0x28#64) ⋆ (Word v0 (S + 0x18#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))) := hm
  have h2 := mem_perm (Q := Word v0 (S + 0x18#64) ⋆ (Word 0#64 (S + 0x28#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))) hm (by ac_rfl)
  obtain ⟨bs3, hb3, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Word 0#64 (S + 0x28#64) ⋆ (Word v0 (S + 0x18#64) ⋆ (M)))) hm (by ac_rfl))
  have h3 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb3⟩ ((pcAt ext 172).toBitVec).toInt
  replace hm : _ =⋆ RetCell (pcAt ext 172) (S - 8#64) ⋆ (Word 0#64 (S + 0x28#64) ⋆ (Word v0 (S + 0x18#64) ⋆ (M))) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h1
  case h_len => exact hb1
  kstep 3
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h2
  case h_len => exact Int.toBytes_length 8 _
  kstep 2
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h3
  case h_len => exact hb3
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

private theorem from_172 (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 v0 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Word v0 (S + 0x28#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S →
      u.regs.r8.toBitVec = v0 →
      (u.dmem =⋆ Word v0 (S + 0x28#64) ⋆ (M)) →
      if v0 = 206#64 then Runs ext u (pcAt ext 112) post else Runs ext u (pcAt ext 175) post) :
    Runs ext t (pcAt ext 172) post := by
  have h1 := mem_perm (Q := Word v0 (S + 0x28#64) ⋆ (M)) hm (by ac_rfl)
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h1
  case h_len => exact Int.toBytes_length 8 _
  kstep 2
  tactic =>
  have hx : v0 - 206#64 = 0#64 ↔ v0 = 206#64 := by
    constructor <;> intro h <;> bv_omega
  refine all_ite (fun hc => ?_) (fun hc => ?_)
  · simp (config := { zetaDelta := true }) [wrap, rt] at hc
    refine (ite_eq_left (hx.mp (by simpa using hc))).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)
  · simp (config := { zetaDelta := true }) [wrap, rt] at hc
    refine (ite_eq_right (fun e => absurd (hx.mpr e) (by simpa using hc))).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

private theorem from_175 (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 (S + 0x30#64) →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rdi.toBitVec = S + 0x30#64 →
      u.regs.rsi.toBitVec = 0x80#64 →
      u.regs.rdx.toBitVec = (pcAt ext 178).toBitVec + 0x5c85#64 →
      u.regs.rcx.toBitVec = x13 →
      (u.dmem =⋆ RetCell (pcAt ext 182) (S - 8#64) ⋆ (M)) →
      Runs ext u (entry ext "snprintf") post) :
    Runs ext t (pcAt ext 175) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt ext 182).toBitVec).toInt
  replace hm : _ =⋆ RetCell (pcAt ext 182) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 7
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

private theorem from_182 (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rdi.toBitVec = b →
      u.regs.rsi.toBitVec = x15 →
      (u.dmem =⋆ RetCell (pcAt ext 185) (S - 8#64) ⋆ (M)) →
      Runs ext u (entry ext "jthrow") post) :
    Runs ext t (pcAt ext 182) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt ext 185).toBitVec).toInt
  replace hm : _ =⋆ RetCell (pcAt ext 185) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 3
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

private theorem from_185 (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (t : MachineData)
    (post : MachineState → Prop) (h : Runs ext t (pcAt ext 112) post) : Runs ext t (pcAt ext 185) post := by
  sym =>
  kstep 1
  tactic => exact h

private theorem from_154 (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      (u.dmem =⋆ RetCell (pcAt ext 156) (S - 8#64) ⋆ (M)) →
      Runs ext u (entry ext "curl_easy_strerror") post) :
    Runs ext t (pcAt ext 154) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt ext 156).toBitVec).toInt
  replace hm : _ =⋆ RetCell (pcAt ext 156) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_
  all_goals first | (with_reducible assumption) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

private theorem from_156 (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 irax : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hirax : t.regs.rax.toBitVec = irax)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rdi.toBitVec = b →
      u.regs.rsi.toBitVec = irax →
      (u.dmem =⋆ RetCell (pcAt ext 159) (S - 8#64) ⋆ (M)) →
      Runs ext u (entry ext "jthrow") post) :
    Runs ext t (pcAt ext 156) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt ext 159).toBitVec).toInt
  replace hm : _ =⋆ RetCell (pcAt ext 159) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  subst hirax
  sym =>
  kstep 3
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

private theorem from_159 (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (t : MachineData)
    (post : MachineState → Prop) (h : Runs ext t (pcAt ext 112) post) : Runs ext t (pcAt ext 159) post := by
  sym =>
  kstep 1
  tactic => exact h

/-- From the return of `curl_easy_perform` to the return of `readRange`. -/
theorem after_transfer (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] {d : Nat} {w : World} (out : Outside w ext d) (t t0 : MachineData) (ra : Int64)
    {S : BitVec 64} {env pr pb pk pe x15 pu len jr je buf : BitVec 64} {h hdrs status : BitVec 64} {o : CurlOpts} {lines : List (List UInt8)} {key data data' : List UInt8} {F : Mem 64 → Prop} {post : MachineState → Prop} {Good : MachineData → List UInt8 → Prop} {Bad : Prop}
    (hfmt : w.Lit ((pcAt ext 178).toBitVec + 0x5c85#64) (ascii "GET %s: HTTP %ld"))
    (hal : S.toNat % 16 = 0) (hs : t.regs.rsp.toBitVec = S) (hdf : t.df = false)
    (hcs : CS t env pr pb pk pe x15) (hlen : data'.length = data.length)
    (hgood : t.regs.rax.toBitVec.setWidth 32 = 0#32 ∧ status = 206#64 →
      ∀ s : MachineData, s.regs.rax.toBitVec = (len.setWidth 32).setWidth 64 → Good s data')
    (hrefused : t.regs.rax.toBitVec.setWidth 32 ≠ 0#32 → Bad)
    (hstatus : t.regs.rax.toBitVec.setWidth 32 = 0#32 → w.Fails ∨ status ≠ 206#64 → Bad)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word hdrs (S + 0xf8#64) ⋆ (Word h (S + 0x18#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Word len (S + 0x210#64) ⋆ (Saved S t0 ra ⋆ (w.Slist hdrs lines ⋆ (Block w pu ⋆ (Block w pb ⋆ (MStr w pk key ⋆ (Block w pr ⋆ (Block w pe ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (w.Easy h o status ⋆ (Jvm w env false ⋆ (Eq (data'.At buf) ⋆ (w.lib ⋆ (F)))))))))))))))))))))))))))
    (hk : Returns w d t0 ra S env jr je buf data F post Good Bad) :
    Runs ext t (pcAt ext 152) post := by
  refine from_152 ext t S env pr pb pk pe x15 t.regs.rax.toBitVec (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word hdrs (S + 0xf8#64) ⋆ (Word h (S + 0x18#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Word len (S + 0x210#64) ⋆ (Saved S t0 ra ⋆ (w.Slist hdrs lines ⋆ (Block w pu ⋆ (Block w pb ⋆ (MStr w pk key ⋆ (Block w pr ⋆ (Block w pe ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (w.Easy h o status ⋆ (Jvm w env false ⋆ (Eq (data'.At buf) ⋆ (w.lib ⋆ (F))))))))))))))))))))))))))) _ hs hcs rfl (mem_perm hm (by ac_rfl)) ?_
  intro u hcu hdu hur f1 hum
  replace hdu := hdu.trans hdf
  split
  · rename_i hc
    replace hm := hum
    replace hcs := hcu
    replace hdf := hdu
    have hs := hur
    clear hum hcu hdu hur
    refine from_165 ext u S env pr pb pk pe x15 h (Reserve d (S - 8#64) ⋆ (Word hdrs (S + 0xf8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Word len (S + 0x210#64) ⋆ (Saved S t0 ra ⋆ (w.Slist hdrs lines ⋆ (Block w pu ⋆ (Block w pb ⋆ (MStr w pk key ⋆ (Block w pr ⋆ (Block w pe ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (w.Easy h o status ⋆ (Jvm w env false ⋆ (Eq (data'.At buf) ⋆ (w.lib ⋆ (F)))))))))))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
    intro u hcu hdu hur f1 f2 f3 hum
    replace hdu := hdu.trans hdf
    replace hum := mem_perm (Q := RetCell (pcAt ext 172) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((w.Easy h o status ⋆ (Word 0#64 (S + 0x28#64))) ⋆ (w.lib ⋆ (Word h (S + 0x18#64) ⋆ (Word hdrs (S + 0xf8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Word len (S + 0x210#64) ⋆ (Saved S t0 ra ⋆ (w.Slist hdrs lines ⋆ (Block w pu ⋆ (Block w pb ⋆ (MStr w pk key ⋆ (Block w pr ⋆ (Block w pe ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env false ⋆ (Eq (data'.At buf) ⋆ (F)))))))))))))))))))))))))) hum (by ac_rfl)
    refine call_fn (P := w.Easy h o status ⋆ (Word 0#64 (S + 0x28#64))) (R := Word h (S + 0x18#64) ⋆ (Word hdrs (S + 0xf8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Word len (S + 0x210#64) ⋆ (Saved S t0 ra ⋆ (w.Slist hdrs lines ⋆ (Block w pu ⋆ (Block w pb ⋆ (MStr w pk key ⋆ (Block w pr ⋆ (Block w pe ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env false ⋆ (Eq (data'.At buf) ⋆ (F)))))))))))))))))))))) (out.getinfo o status 0#64) hal hur hdu (⟨f2, by rw [f1, f3]⟩) hum ?_
    intro t1 Q hQ hsv hdf hs hm
    replace hcs := hcu.saved hsv
    obtain ⟨v, hv, hQ⟩ := hQ
    rw [f1, f3] at hQ
    replace hQ : Q = w.Easy h o status ⋆ (Word v (S + 0x28#64)) := hQ
    rw [hQ] at hm
    clear hQ hsv hcu hdu hur hum
    refine from_172 ext t1 S env pr pb pk pe x15 v (MStr w pk key ⋆ (w.Easy h o status ⋆ (Owned 8 (S - 8#64) ⋆ (Word len (S + 0x210#64) ⋆ (Word h (S + 0x18#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word hdrs (S + 0xf8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Saved S t0 ra ⋆ (w.Slist hdrs lines ⋆ (Block w pu ⋆ (Block w pb ⋆ (Block w pr ⋆ (Block w pe ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env false ⋆ (Eq (data'.At buf) ⋆ (w.lib ⋆ (F)))))))))))))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
    intro u hcu hdu hur f1 hum
    replace hdu := hdu.trans hdf
    split
    · rename_i hv6
      replace hm := hum
      replace hcs := hcu
      replace hdf := hdu
      have hs := hur
      clear hum hcu hdu hur
      replace hm := word_owned (mem_perm (Q := Word h (S + 0x18#64) ⋆ (Word v (S + 0x28#64) ⋆ (MStr w pk key ⋆ (w.Easy h o status ⋆ (Owned 8 (S - 8#64) ⋆ (Word len (S + 0x210#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word hdrs (S + 0xf8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Saved S t0 ra ⋆ (w.Slist hdrs lines ⋆ (Block w pu ⋆ (Block w pb ⋆ (Block w pr ⋆ (Block w pe ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env false ⋆ (Eq (data'.At buf) ⋆ (w.lib ⋆ (F))))))))))))))))))))))))))) hm (by ac_rfl))
      replace hm := word_owned (mem_perm (Q := Word v (S + 0x28#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (MStr w pk key ⋆ (w.Easy h o status ⋆ (Owned 8 (S - 8#64) ⋆ (Word len (S + 0x210#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word hdrs (S + 0xf8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Saved S t0 ra ⋆ (w.Slist hdrs lines ⋆ (Block w pu ⋆ (Block w pb ⋆ (Block w pr ⋆ (Block w pe ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env false ⋆ (Eq (data'.At buf) ⋆ (w.lib ⋆ (F))))))))))))))))))))))))))) hm (by ac_rfl))
      replace hm := mstr_block w (mem_perm (Q := MStr w pk key ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (w.Easy h o status ⋆ (Owned 8 (S - 8#64) ⋆ (Word len (S + 0x210#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word hdrs (S + 0xf8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Saved S t0 ra ⋆ (w.Slist hdrs lines ⋆ (Block w pu ⋆ (Block w pb ⋆ (Block w pr ⋆ (Block w pe ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env false ⋆ (Eq (data'.At buf) ⋆ (w.lib ⋆ (F))))))))))))))))))))))))))) hm (by ac_rfl))
      replace hm := pooled_some (mem_perm (Q := w.Easy h o status ⋆ (Block w pk ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Word len (S + 0x210#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word hdrs (S + 0xf8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Saved S t0 ra ⋆ (w.Slist hdrs lines ⋆ (Block w pu ⋆ (Block w pb ⋆ (Block w pr ⋆ (Block w pe ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env false ⋆ (Eq (data'.At buf) ⋆ (w.lib ⋆ (F))))))))))))))))))))))))))) hm (by ac_rfl))
      exact cleanup ext out u t0 ra (pu := pu) (len := len) (hdrs := hdrs) (lines := lines) (thrown := false) hal hs hdf hcs hlen (fun _ => hgood ⟨hc, match hv with | .inl e => e.symm.trans hv6 | .inr e => absurd (e.1.symm.trans hv6) (by decide)⟩) (fun e => nomatch e) (mem_perm hm (by ac_rfl)) hk
    · rename_i hv6
      replace hm := hum
      replace hcs := hcu
      replace hdf := hdu
      have hs := hur
      clear hum hcu hdu hur
      refine from_175 ext u S env pr pb pk pe x15 (Word v (S + 0x28#64) ⋆ (MStr w pk key ⋆ (w.Easy h o status ⋆ (Word len (S + 0x210#64) ⋆ (Word h (S + 0x18#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word hdrs (S + 0xf8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Saved S t0 ra ⋆ (w.Slist hdrs lines ⋆ (Block w pu ⋆ (Block w pb ⋆ (Block w pr ⋆ (Block w pe ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env false ⋆ (Eq (data'.At buf) ⋆ (w.lib ⋆ (F)))))))))))))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
      intro u hcu hdu hur f1 f2 f3 f4 hum
      replace hdu := hdu.trans hdf
      replace hum := mem_perm (Q := RetCell (pcAt ext 182) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((Owned 128 (S + 0x30#64) ⋆ (MStr w pk key)) ⋆ (w.lib ⋆ (Word v (S + 0x28#64) ⋆ (w.Easy h o status ⋆ (Word len (S + 0x210#64) ⋆ (Word h (S + 0x18#64) ⋆ (Word hdrs (S + 0xf8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Saved S t0 ra ⋆ (w.Slist hdrs lines ⋆ (Block w pu ⋆ (Block w pb ⋆ (Block w pr ⋆ (Block w pe ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env false ⋆ (Eq (data'.At buf) ⋆ (F)))))))))))))))))))))))))) hum (by ac_rfl)
      refine call_fn (P := Owned 128 (S + 0x30#64) ⋆ (MStr w pk key)) (R := Word v (S + 0x28#64) ⋆ (w.Easy h o status ⋆ (Word len (S + 0x210#64) ⋆ (Word h (S + 0x18#64) ⋆ (Word hdrs (S + 0xf8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Saved S t0 ra ⋆ (w.Slist hdrs lines ⋆ (Block w pu ⋆ (Block w pb ⋆ (Block w pr ⋆ (Block w pe ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env false ⋆ (Eq (data'.At buf) ⋆ (F)))))))))))))))))))))) (out.snprintf_msg key) hal hur hdu (⟨f2, by rw [f3]; exact hfmt, by rw [f1, f4]⟩) hum ?_
      intro t3 Q hQ hsv hdf hs hm
      replace hcs := hcu.saved hsv
      obtain ⟨msg, hmsg, hnul, hQ⟩ := hQ
      rw [f1, f4] at hQ
      replace hQ : Q = Eq (msg.At (S + 0x30#64)) ⋆ (MStr w pk key) := hQ
      rw [hQ] at hm
      clear hQ hsv hcu hdu hur hum
      refine from_182 ext t3 S env pr pb pk pe (S + 0x30#64) (Eq (msg.At (S + 0x30#64)) ⋆ (MStr w pk key ⋆ (Word v (S + 0x28#64) ⋆ (w.Easy h o status ⋆ (Word len (S + 0x210#64) ⋆ (Word h (S + 0x18#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word hdrs (S + 0xf8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Saved S t0 ra ⋆ (w.Slist hdrs lines ⋆ (Block w pu ⋆ (Block w pb ⋆ (Block w pr ⋆ (Block w pe ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Jvm w env false ⋆ (Eq (data'.At buf) ⋆ (w.lib ⋆ (F)))))))))))))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
      intro u hcu hdu hur f1 f2 hum
      replace hdu := hdu.trans hdf
      replace hum := mem_perm (Q := RetCell (pcAt ext 185) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((Jvm w env false ⋆ (Eq (msg.At (S + 0x30#64)))) ⋆ (w.lib ⋆ (MStr w pk key ⋆ (Word v (S + 0x28#64) ⋆ (w.Easy h o status ⋆ (Word len (S + 0x210#64) ⋆ (Word h (S + 0x18#64) ⋆ (Word hdrs (S + 0xf8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Saved S t0 ra ⋆ (w.Slist hdrs lines ⋆ (Block w pu ⋆ (Block w pb ⋆ (Block w pr ⋆ (Block w pe ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Eq (data'.At buf) ⋆ (F)))))))))))))))))))))))))) hum (by ac_rfl)
      refine call_fn (P := Jvm w env false ⋆ (Eq (msg.At (S + 0x30#64)))) (R := MStr w pk key ⋆ (Word v (S + 0x28#64) ⋆ (w.Easy h o status ⋆ (Word len (S + 0x210#64) ⋆ (Word h (S + 0x18#64) ⋆ (Word hdrs (S + 0xf8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Saved S t0 ra ⋆ (w.Slist hdrs lines ⋆ (Block w pu ⋆ (Block w pb ⋆ (Block w pr ⋆ (Block w pe ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Eq (data'.At buf) ⋆ (F)))))))))))))))))))))) (out.jthrow_msg msg hmsg hnul) hal hur hdu (by rw [f1, f2]) hum ?_
      intro t4 Q hQ hsv hdf hs hm
      replace hcs := hcu.saved hsv
      rw [f1, f2] at hQ
      replace hQ : Q = Jvm w env true ⋆ (Eq (msg.At (S + 0x30#64))) := hQ
      rw [hQ] at hm
      clear hQ hsv hcu hdu hur hum
      refine from_185 ext t4 _ ?_
      replace hm := Owned.intro (n := 128) (mem_perm (Q := Eq (msg.At (S + 0x30#64)) ⋆ (Jvm w env true ⋆ (Owned 8 (S - 8#64) ⋆ (MStr w pk key ⋆ (Word v (S + 0x28#64) ⋆ (w.Easy h o status ⋆ (Word len (S + 0x210#64) ⋆ (Word h (S + 0x18#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word hdrs (S + 0xf8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Saved S t0 ra ⋆ (w.Slist hdrs lines ⋆ (Block w pu ⋆ (Block w pb ⋆ (Block w pr ⋆ (Block w pe ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Eq (data'.At buf) ⋆ (w.lib ⋆ (F))))))))))))))))))))))))))) hm (by ac_rfl)) hmsg
      replace hm := word_owned (mem_perm (Q := Word h (S + 0x18#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Jvm w env true ⋆ (Owned 8 (S - 8#64) ⋆ (MStr w pk key ⋆ (Word v (S + 0x28#64) ⋆ (w.Easy h o status ⋆ (Word len (S + 0x210#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word hdrs (S + 0xf8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Saved S t0 ra ⋆ (w.Slist hdrs lines ⋆ (Block w pu ⋆ (Block w pb ⋆ (Block w pr ⋆ (Block w pe ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Eq (data'.At buf) ⋆ (w.lib ⋆ (F))))))))))))))))))))))))))) hm (by ac_rfl))
      replace hm := word_owned (mem_perm (Q := Word v (S + 0x28#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Jvm w env true ⋆ (Owned 8 (S - 8#64) ⋆ (MStr w pk key ⋆ (w.Easy h o status ⋆ (Word len (S + 0x210#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word hdrs (S + 0xf8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Saved S t0 ra ⋆ (w.Slist hdrs lines ⋆ (Block w pu ⋆ (Block w pb ⋆ (Block w pr ⋆ (Block w pe ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Eq (data'.At buf) ⋆ (w.lib ⋆ (F))))))))))))))))))))))))))) hm (by ac_rfl))
      replace hm := mstr_block w (mem_perm (Q := MStr w pk key ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Jvm w env true ⋆ (Owned 8 (S - 8#64) ⋆ (w.Easy h o status ⋆ (Word len (S + 0x210#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word hdrs (S + 0xf8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Saved S t0 ra ⋆ (w.Slist hdrs lines ⋆ (Block w pu ⋆ (Block w pb ⋆ (Block w pr ⋆ (Block w pe ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Eq (data'.At buf) ⋆ (w.lib ⋆ (F))))))))))))))))))))))))))) hm (by ac_rfl))
      replace hm := pooled_some (mem_perm (Q := w.Easy h o status ⋆ (Block w pk ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Jvm w env true ⋆ (Owned 8 (S - 8#64) ⋆ (Word len (S + 0x210#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word hdrs (S + 0xf8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Saved S t0 ra ⋆ (w.Slist hdrs lines ⋆ (Block w pu ⋆ (Block w pb ⋆ (Block w pr ⋆ (Block w pe ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Eq (data'.At buf) ⋆ (w.lib ⋆ (F))))))))))))))))))))))))))) hm (by ac_rfl))
      exact cleanup ext out t4 t0 ra (pu := pu) (len := len) (hdrs := hdrs) (lines := lines) (thrown := true) hal hs hdf hcs hlen (fun e => nomatch e) (fun _ => hstatus hc (hv.elim (fun e => .inr fun h => hv6 (e.trans h)) fun e => .inl e.2)) (mem_perm hm (by ac_rfl)) hk
  · rename_i hc
    replace hm := hum
    replace hcs := hcu
    replace hdf := hdu
    have hs := hur
    clear hum hcu hdu hur
    refine from_154 ext u S env pr pb pk pe x15 (Reserve d (S - 8#64) ⋆ (Word hdrs (S + 0xf8#64) ⋆ (Word h (S + 0x18#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Word len (S + 0x210#64) ⋆ (Saved S t0 ra ⋆ (w.Slist hdrs lines ⋆ (Block w pu ⋆ (Block w pb ⋆ (MStr w pk key ⋆ (Block w pr ⋆ (Block w pe ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (w.Easy h o status ⋆ (Jvm w env false ⋆ (Eq (data'.At buf) ⋆ (w.lib ⋆ (F)))))))))))))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
    intro u hcu hdu hur hum
    replace hdu := hdu.trans hdf
    replace hum := mem_perm (Q := RetCell (pcAt ext 156) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((emp) ⋆ (w.lib ⋆ (Word hdrs (S + 0xf8#64) ⋆ (Word h (S + 0x18#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Word len (S + 0x210#64) ⋆ (Saved S t0 ra ⋆ (w.Slist hdrs lines ⋆ (Block w pu ⋆ (Block w pb ⋆ (MStr w pk key ⋆ (Block w pr ⋆ (Block w pe ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (w.Easy h o status ⋆ (Jvm w env false ⋆ (Eq (data'.At buf) ⋆ (F)))))))))))))))))))))))))))) hum (by rw [emp_sep]; ac_rfl)
    refine call_fn (P := emp) (R := Word hdrs (S + 0xf8#64) ⋆ (Word h (S + 0x18#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Word len (S + 0x210#64) ⋆ (Saved S t0 ra ⋆ (w.Slist hdrs lines ⋆ (Block w pu ⋆ (Block w pb ⋆ (MStr w pk key ⋆ (Block w pr ⋆ (Block w pe ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (w.Easy h o status ⋆ (Jvm w env false ⋆ (Eq (data'.At buf) ⋆ (F)))))))))))))))))))))))) (out.strerror) hal hur hdu (rfl) hum ?_
    intro t5 Q hQ hsv hdf hs hm
    replace hcs := hcu.saved hsv
    obtain ⟨hQ, hstr⟩ := hQ
    rw [hQ, emp_sep] at hm
    clear hQ hsv hcu hdu hur hum
    obtain ⟨msg, hstr⟩ := hstr
    refine from_156 ext t5 S env pr pb pk pe x15 t5.regs.rax.toBitVec (Reserve d (S - 8#64) ⋆ (Word hdrs (S + 0xf8#64) ⋆ (Word h (S + 0x18#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Word len (S + 0x210#64) ⋆ (Saved S t0 ra ⋆ (w.Slist hdrs lines ⋆ (Block w pu ⋆ (Block w pb ⋆ (MStr w pk key ⋆ (Block w pr ⋆ (Block w pe ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (w.Easy h o status ⋆ (Jvm w env false ⋆ (Eq (data'.At buf) ⋆ (w.lib ⋆ (F)))))))))))))))))))))))))) _ hs hcs rfl (mem_perm hm (by ac_rfl)) ?_
    intro u hcu hdu hur f1 f2 hum
    replace hdu := hdu.trans hdf
    replace hum := mem_perm (Q := RetCell (pcAt ext 159) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((Jvm w env false) ⋆ (w.lib ⋆ (Word hdrs (S + 0xf8#64) ⋆ (Word h (S + 0x18#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Word len (S + 0x210#64) ⋆ (Saved S t0 ra ⋆ (w.Slist hdrs lines ⋆ (Block w pu ⋆ (Block w pb ⋆ (MStr w pk key ⋆ (Block w pr ⋆ (Block w pe ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (w.Easy h o status ⋆ (Eq (data'.At buf) ⋆ (F))))))))))))))))))))))))))) hum (by ac_rfl)
    refine call_fn (P := Jvm w env false) (R := Word hdrs (S + 0xf8#64) ⋆ (Word h (S + 0x18#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Word len (S + 0x210#64) ⋆ (Saved S t0 ra ⋆ (w.Slist hdrs lines ⋆ (Block w pu ⋆ (Block w pb ⋆ (MStr w pk key ⋆ (Block w pr ⋆ (Block w pe ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (w.Easy h o status ⋆ (Eq (data'.At buf) ⋆ (F))))))))))))))))))))))) out.jthrow_const hal hur hdu (⟨⟨msg, by rw [f2]; exact hstr⟩, by rw [f1]⟩) hum ?_
    intro t6 Q hQ hsv hdf hs hm
    replace hcs := hcu.saved hsv
    rw [f1] at hQ
    replace hQ : Q = Jvm w env true := hQ
    rw [hQ] at hm
    clear hQ hsv hcu hdu hur hum
    refine from_159 ext t6 _ ?_
    replace hm := word_owned (mem_perm (Q := Word h (S + 0x18#64) ⋆ (Jvm w env true ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word hdrs (S + 0xf8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Word len (S + 0x210#64) ⋆ (Saved S t0 ra ⋆ (w.Slist hdrs lines ⋆ (Block w pu ⋆ (Block w pb ⋆ (MStr w pk key ⋆ (Block w pr ⋆ (Block w pe ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (w.Easy h o status ⋆ (Eq (data'.At buf) ⋆ (w.lib ⋆ (F))))))))))))))))))))))))))) hm (by ac_rfl))
    replace hm := mstr_block w (mem_perm (Q := MStr w pk key ⋆ (Owned 8 (S + 0x18#64) ⋆ (Jvm w env true ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word hdrs (S + 0xf8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Word len (S + 0x210#64) ⋆ (Saved S t0 ra ⋆ (w.Slist hdrs lines ⋆ (Block w pu ⋆ (Block w pb ⋆ (Block w pr ⋆ (Block w pe ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (w.Easy h o status ⋆ (Eq (data'.At buf) ⋆ (w.lib ⋆ (F))))))))))))))))))))))))))) hm (by ac_rfl))
    replace hm := pooled_some (mem_perm (Q := w.Easy h o status ⋆ (Block w pk ⋆ (Owned 8 (S + 0x18#64) ⋆ (Jvm w env true ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word hdrs (S + 0xf8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Word len (S + 0x210#64) ⋆ (Saved S t0 ra ⋆ (w.Slist hdrs lines ⋆ (Block w pu ⋆ (Block w pb ⋆ (Block w pr ⋆ (Block w pe ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Eq (data'.At buf) ⋆ (w.lib ⋆ (F))))))))))))))))))))))))))) hm (by ac_rfl))
    exact cleanup ext out t6 t0 ra (pu := pu) (len := len) (hdrs := hdrs) (lines := lines) (thrown := true) hal hs hdf hcs hlen (fun e => nomatch e) (fun _ => hrefused hc) (mem_perm hm (by ac_rfl)) hk

private theorem from_160 (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rdi.toBitVec = b →
      u.regs.rsi.toBitVec = (pcAt ext 162).toBitVec + 0x5b1b#64 →
      (u.dmem =⋆ RetCell (pcAt ext 164) (S - 8#64) ⋆ (M)) →
      Runs ext u (entry ext "jthrow") post) :
    Runs ext t (pcAt ext 160) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt ext 164).toBitVec).toInt
  replace hm : _ =⋆ RetCell (pcAt ext 164) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 3
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

private theorem from_164 (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (t : MachineData)
    (post : MachineState → Prop) (h : Runs ext t (pcAt ext 112) post) : Runs ext t (pcAt ext 164) post := by
  sym =>
  kstep 1
  tactic => exact h

/-- The exit when there is no memory for the `Range` line. -/
theorem no_memory (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] {d : Nat} {w : World} (out : Outside w ext d) (t t0 : MachineData) (ra : Int64)
    {S : BitVec 64} {env pr pb pk pe x15 pu len jr je buf : BitVec 64} {hdrs : BitVec 64} {lines : List (List UInt8)} {msg data : List UInt8} {F : Mem 64 → Prop} {post : MachineState → Prop} {Good : MachineData → List UInt8 → Prop} {Bad : Prop}
    (hmem : w.Lit ((pcAt ext 162).toBitVec + 0x5b1b#64) msg)
    (hal : S.toNat % 16 = 0) (hs : t.regs.rsp.toBitVec = S) (hdf : t.df = false)
    (hcs : CS t env pr pb pk pe x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Word len (S + 0x210#64) ⋆ (Saved S t0 ra ⋆ (Block w pu ⋆ (Block w pb ⋆ (Block w pk ⋆ (Block w pr ⋆ (Block w pe ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ (w.lib ⋆ (F ⋆ (Word hdrs (S + 0xf8#64) ⋆ (w.Slist hdrs lines ⋆ (Jvm w env false)))))))))))))))))))))))))))
    (hwhy : Bad)
    (hk : Returns w d t0 ra S env jr je buf data F post Good Bad) :
    Runs ext t (pcAt ext 160) post := by
  refine from_160 ext t S env pr pb pk pe x15 (Reserve d (S - 8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Word len (S + 0x210#64) ⋆ (Saved S t0 ra ⋆ (Block w pu ⋆ (Block w pb ⋆ (Block w pk ⋆ (Block w pr ⋆ (Block w pe ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ (w.lib ⋆ (F ⋆ (Word hdrs (S + 0xf8#64) ⋆ (w.Slist hdrs lines ⋆ (Jvm w env false)))))))))))))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro u hcu hdu hur f1 f2 hum
  replace hdu := hdu.trans hdf
  replace hum := mem_perm (Q := RetCell (pcAt ext 164) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((Jvm w env false) ⋆ (w.lib ⋆ (Word pu (S + 0x8#64) ⋆ (Word len (S + 0x210#64) ⋆ (Saved S t0 ra ⋆ (Block w pu ⋆ (Block w pb ⋆ (Block w pk ⋆ (Block w pr ⋆ (Block w pe ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ (F ⋆ (Word hdrs (S + 0xf8#64) ⋆ (w.Slist hdrs lines))))))))))))))))))))))))))) hum (by ac_rfl)
  refine call_fn (P := Jvm w env false) (R := Word pu (S + 0x8#64) ⋆ (Word len (S + 0x210#64) ⋆ (Saved S t0 ra ⋆ (Block w pu ⋆ (Block w pb ⋆ (Block w pk ⋆ (Block w pr ⋆ (Block w pe ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ (F ⋆ (Word hdrs (S + 0xf8#64) ⋆ (w.Slist hdrs lines))))))))))))))))))))))) out.jthrow_const hal hur hdu (⟨⟨_, by rw [f2]; exact hmem⟩, by rw [f1]⟩) hum ?_
  intro t1 Q hQ hsv hdf hs hm
  replace hcs := hcu.saved hsv
  rw [f1] at hQ
  replace hQ : Q = Jvm w env true := hQ
  rw [hQ] at hm
  clear hQ hsv hcu hdu hur hum
  refine from_164 ext t1 _ ?_
  exact cleanup ext out t1 t0 ra (pu := pu) (len := len) (hdrs := hdrs) (lines := lines) (thrown := true) hal hs hdf hcs rfl (fun e => nomatch e) (fun _ => hwhy) (mem_perm hm (by ac_rfl)) hk

private theorem from_116 (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rdi.toBitVec = b →
      u.regs.rsi.toBitVec = (pcAt ext 118).toBitVec + 0x5e55#64 →
      (u.dmem =⋆ RetCell (pcAt ext 120) (S - 8#64) ⋆ (M)) →
      Runs ext u (entry ext "jthrow") post) :
    Runs ext t (pcAt ext 116) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt ext 120).toBitVec).toInt
  replace hm : _ =⋆ RetCell (pcAt ext 120) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 3
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

private theorem from_120 (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (t : MachineData)
    (post : MachineState → Prop) (h : Runs ext t (pcAt ext 36) post) : Runs ext t (pcAt ext 120) post := by
  sym =>
  kstep 1
  tactic => exact h

/-- The exit for a buffer that is not direct or has no room. -/
theorem bad_buffer (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] {d : Nat} {w : World} (out : Outside w ext d) (t t0 : MachineData) (ra : Int64)
    {S : BitVec 64} {env pr pb pk pe x15 pu len jr je buf : BitVec 64} {msg data : List UInt8} {F : Mem 64 → Prop} {post : MachineState → Prop} {Good : MachineData → List UInt8 → Prop} {Bad : Prop}
    (hbad : w.Lit ((pcAt ext 118).toBitVec + 0x5e55#64) msg)
    (hal : S.toNat % 16 = 0) (hs : t.regs.rsp.toBitVec = S) (hdf : t.df = false)
    (hcs : CS t env pr pb pk pe x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Word len (S + 0x210#64) ⋆ (Saved S t0 ra ⋆ (Block w pu ⋆ (Block w pb ⋆ (Block w pk ⋆ (Block w pr ⋆ (Block w pe ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ (w.lib ⋆ (F ⋆ (Jvm w env false))))))))))))))))))))))))))
    (hwhy : Bad)
    (hk : Returns w d t0 ra S env jr je buf data F post Good Bad) :
    Runs ext t (pcAt ext 116) post := by
  refine from_116 ext t S env pr pb pk pe x15 (Reserve d (S - 8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Word len (S + 0x210#64) ⋆ (Saved S t0 ra ⋆ (Block w pu ⋆ (Block w pb ⋆ (Block w pk ⋆ (Block w pr ⋆ (Block w pe ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ (w.lib ⋆ (F ⋆ (Jvm w env false))))))))))))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro u hcu hdu hur f1 f2 hum
  replace hdu := hdu.trans hdf
  replace hum := mem_perm (Q := RetCell (pcAt ext 120) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((Jvm w env false) ⋆ (w.lib ⋆ (Word pu (S + 0x8#64) ⋆ (Word len (S + 0x210#64) ⋆ (Saved S t0 ra ⋆ (Block w pu ⋆ (Block w pb ⋆ (Block w pk ⋆ (Block w pr ⋆ (Block w pe ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ (F)))))))))))))))))))))))))) hum (by ac_rfl)
  refine call_fn (P := Jvm w env false) (R := Word pu (S + 0x8#64) ⋆ (Word len (S + 0x210#64) ⋆ (Saved S t0 ra ⋆ (Block w pu ⋆ (Block w pb ⋆ (Block w pk ⋆ (Block w pr ⋆ (Block w pe ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Word jr (S + 0x260#64) ⋆ (Word je (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ (F)))))))))))))))))))))) out.jthrow_const hal hur hdu (⟨⟨_, by rw [f2]; exact hbad⟩, by rw [f1]⟩) hum ?_
  intro t1 Q hQ hsv hdf hs hm
  replace hcs := hcu.saved hsv
  rw [f1] at hQ
  replace hQ : Q = Jvm w env true := hQ
  rw [hQ] at hm
  clear hQ hsv hcu hdu hur hum
  refine from_120 ext t1 _ ?_
  exact release ext out t1 t0 ra (pu := pu) (len := len) (thrown := true) hal hs hdf hcs rfl (fun e => nomatch e) (fun _ => hwhy) (mem_perm hm (by ac_rfl)) hk

end LeanS3Kraken.Refinement
