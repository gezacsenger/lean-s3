module

/-
Straight stretches of `curl_pool_acquire`, `with_limits` and `curl_pool_key_init`. `ac_N` runs the code from the `N`th directive of the
linked program to the next call, branch or address load.
-/
import Kraken.SeparationTactics
import Kraken.Tactics
import Kraken.X64.Parser
import Kraken.X64.Sep
import Std.Tactic.BVDecide
public import LeanS3Kraken.Refinement.Pool.Contracts

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Parser Kraken.X64.Stack Kraken.X64.SysV Std.ExtHashMap

@[expose] public section

namespace LeanS3Kraken.Refinement

open LeanS3Kraken.Spec LeanS3Kraken.Implementation LeanS3Kraken.Assumptions

/-- After an address is loaded, forget how it was computed. -/
theorem addr_rdi {ext : Program} [WellFormedLayout (readRangeAsm ++ ext)] {t : MachineData} {v : _} {pc : Int64}
    {post : MachineState → Prop}
    (h : ∀ u : MachineData, (∀ b bp x12 x13 x14 x15, CS t b bp x12 x13 x14 x15 → CS u b bp x12 x13 x14 x15) → u.df = t.df →
      u.regs.rsp = t.regs.rsp → u.regs.rax = t.regs.rax → u.regs.rsi = t.regs.rsi → u.regs.rdx = t.regs.rdx → u.regs.rcx = t.regs.rcx → u.regs.r8 = t.regs.r8 → u.regs.r9 = t.regs.r9 → u.regs.rdi = v → u.dmem = t.dmem → Runs ext u pc post) :
    Runs ext { t with regs := { t.regs with rdi := v } } pc post :=
  h _ (fun _ _ _ _ _ _ h => h) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem addr_rsi {ext : Program} [WellFormedLayout (readRangeAsm ++ ext)] {t : MachineData} {v : _} {pc : Int64}
    {post : MachineState → Prop}
    (h : ∀ u : MachineData, (∀ b bp x12 x13 x14 x15, CS t b bp x12 x13 x14 x15 → CS u b bp x12 x13 x14 x15) → u.df = t.df →
      u.regs.rsp = t.regs.rsp → u.regs.rax = t.regs.rax → u.regs.rdi = t.regs.rdi → u.regs.rdx = t.regs.rdx → u.regs.rcx = t.regs.rcx → u.regs.r8 = t.regs.r8 → u.regs.r9 = t.regs.r9 → u.regs.rsi = v → u.dmem = t.dmem → Runs ext u pc post) :
    Runs ext { t with regs := { t.regs with rsi := v } } pc post :=
  h _ (fun _ _ _ _ _ _ h => h) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem poolsteps (r : BitVec 64) : r + 0x28#64 - 8#64 = r + 0x20#64 ∧
    r + 0x20#64 - 8#64 = r + 0x18#64 ∧
    r + 0x18#64 - 8#64 = r + 0x10#64 ∧
    r + 0x10#64 - 8#64 = r + 0x8#64 ∧
    r + 0x8#64 - 8#64 = r ∧
    r + 8#64 = r + 0x8#64 ∧
    r + 0x8#64 + 8#64 = r + 0x10#64 ∧
    r + 0x10#64 + 8#64 = r + 0x18#64 ∧
    r + 0x18#64 + 8#64 = r + 0x20#64 ∧
    r + 0x20#64 + 8#64 = r + 0x28#64 ∧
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

theorem limitsteps (r : BitVec 64) : r + 0x8#64 - 8#64 = r ∧
    r + 0x8#64 + 8#64 = r + 0x10#64 := by
  refine ⟨?_, ?_⟩ <;> bv_omega


/-! Facts about the few numbers a slot can have, by checking each. -/

theorem count_none : ∀ n < 9, ((BitVec.ofNat 32 (n % 4294967296 % 18446744073709551616)).msb = true ∨
    BitVec.ofNat 32 (n % 4294967296 % 18446744073709551616) = 0#32) ↔ n = 0 := by decide
theorem count_full : ∀ n < 9, (¬(BitVec.ofNat 32 (n % 4294967296 % 18446744073709551616) - 7#32).msb =
        (((BitVec.ofNat 32 (n % 4294967296 % 18446744073709551616)).toInt - 7).bmod 4294967296 !=
          (BitVec.ofNat 32 (n % 4294967296 % 18446744073709551616)).toInt - 7) ∨
    BitVec.ofNat 32 (n % 4294967296 % 18446744073709551616) - 7#32 = 0#32) ↔ n < 8 := by decide
theorem last_slot : ∀ i < 8, ∀ n < 9, BitVec.ofNat 32 ((1 + i) % 4294967296 % 18446744073709551616) - BitVec.ofNat 32 (n % 18446744073709551616) = 0#32 ↔ i + 1 = n := by decide
theorem slot_offset : ∀ i < 8, BitVec.ofInt 64
      ((BitVec.ofNat 64
            (((BitVec.signExtend 64 (BitVec.ofNat 32 i)).toNat <<< 5 +
                (BitVec.signExtend 64 (BitVec.ofNat 32 i)).toNat) %
              18446744073709551616)).toInt *
        8) =
    BitVec.ofNat 64 (264 * i) := by decide
theorem slot_offset' : ∀ i < 8, BitVec.ofInt 64
      (((BitVec.signExtend 64 (BitVec.ofNat 32 i)).toInt +
              (BitVec.ofNat 64 ((BitVec.signExtend 64 (BitVec.ofNat 32 i)).toNat <<< 5)).toInt).bmod
          18446744073709551616 *
        8) = BitVec.ofNat 64 (264 * i) := by decide
theorem slot_offset'' : ∀ i < 8, BitVec.ofInt 64
      ((BitVec.ofNat 64
            (((BitVec.signExtend 64 (BitVec.ofNat 32 (i % 4294967296 % 18446744073709551616))).toNat <<< 5 +
                (BitVec.signExtend 64 (BitVec.ofNat 32 (i % 4294967296 % 18446744073709551616))).toNat) %
              18446744073709551616)).toInt *
        8) = BitVec.ofNat 64 (264 * i) := by decide
theorem one_more : ∀ i < 8, BitVec.ofNat 32 ((1 + i) % 4294967296 % 18446744073709551616) = BitVec.ofNat 32 (i + 1) := by decide

/-- `sete` and `movzbl`. -/
theorem low_flag (r : BitVec 64) : ∀ b : BitVec 8, BitVec.ofNat 32 ((r.replaceLow b).toNat % 256 % 18446744073709551616) = b.setWidth 32 := by
  intro b
  have h : (r.replaceLow b).toNat % 256 = b.toNat := by
    have e : (r.replaceLow b).setWidth 8 = b := by
      ext i hi
      simp [BitVec.replaceLow]
      rw [BitVec.getLsbD_append]
      simp [hi]
    have := congrArg BitVec.toNat e
    simpa using this
  rw [h]
  apply BitVec.eq_of_toNat_eq
  simp

set_option maxRecDepth 8000 in
theorem ac_1161 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled ext))))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S + 0x28#64) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 S ⋆ (M))))))
    (hk : ∀ u : MachineData, CS u b bp t.regs.rdi.toBitVec x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = t.regs.rdi.toBitVec →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word b S ⋆ (Word bp (S + 0x8#64) ⋆ (Word x12 (S + 0x10#64) ⋆ (Word x13 (S + 0x18#64) ⋆ (Word x14 (S + 0x20#64) ⋆ (M)))))) →
      Runs (Headers (Helpers (Put (Pooled ext)))) u (pcAt (Headers (Helpers (Put (Pooled ext)))) 1168) post) :
    Runs (Headers (Helpers (Put (Pooled ext)))) t (pcAt (Headers (Helpers (Put (Pooled ext)))) 1161) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 S ⋆ (M)))))) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ (x14).toInt
  replace hm : _ =⋆ Word x14 (S + 0x20#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 S ⋆ (M))))) := hm
  obtain ⟨bs2, hb2, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x18#64) ⋆ (Word x14 (S + 0x20#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 S ⋆ (M)))))) hm (by ac_rfl))
  have h2 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb2⟩ (x13).toInt
  replace hm : _ =⋆ Word x13 (S + 0x18#64) ⋆ (Word x14 (S + 0x20#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 S ⋆ (M))))) := hm
  obtain ⟨bs3, hb3, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x10#64) ⋆ (Word x13 (S + 0x18#64) ⋆ (Word x14 (S + 0x20#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 S ⋆ (M)))))) hm (by ac_rfl))
  have h3 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb3⟩ (x12).toInt
  replace hm : _ =⋆ Word x12 (S + 0x10#64) ⋆ (Word x13 (S + 0x18#64) ⋆ (Word x14 (S + 0x20#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 S ⋆ (M))))) := hm
  obtain ⟨bs4, hb4, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x8#64) ⋆ (Word x12 (S + 0x10#64) ⋆ (Word x13 (S + 0x18#64) ⋆ (Word x14 (S + 0x20#64) ⋆ (Owned 8 S ⋆ (M)))))) hm (by ac_rfl))
  have h4 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb4⟩ (bp).toInt
  replace hm : _ =⋆ Word bp (S + 0x8#64) ⋆ (Word x12 (S + 0x10#64) ⋆ (Word x13 (S + 0x18#64) ⋆ (Word x14 (S + 0x20#64) ⋆ (Owned 8 S ⋆ (M))))) := hm
  obtain ⟨bs5, hb5, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 S ⋆ (Word bp (S + 0x8#64) ⋆ (Word x12 (S + 0x10#64) ⋆ (Word x13 (S + 0x18#64) ⋆ (Word x14 (S + 0x20#64) ⋆ (M)))))) hm (by ac_rfl))
  have h5 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb5⟩ (b).toInt
  replace hm : _ =⋆ Word b S ⋆ (Word bp (S + 0x8#64) ⋆ (Word x12 (S + 0x10#64) ⋆ (Word x13 (S + 0x18#64) ⋆ (Word x14 (S + 0x20#64) ⋆ (M))))) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hs, wrap, rt, poolsteps]; exact h1
  case h_len => exact hb1
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hs, wrap, rt, poolsteps]; exact h2
  case h_len => exact hb2
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hs, wrap, rt, poolsteps]; exact h3
  case h_len => exact hb3
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hs, wrap, rt, poolsteps]; exact h4
  case h_len => exact hb4
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hs, wrap, rt, poolsteps]; exact h5
  case h_len => exact hb5
  kstep 1
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [hs, wrap, rt, poolsteps]; done) | (simpa (config := { zetaDelta := true }) [hs, wrap, rt, poolsteps] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [hs, wrap, rt, poolsteps]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [hs, wrap, rt, poolsteps]; omega) | (simp (config := { zetaDelta := true }) [hs, wrap, rt, poolsteps]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem ac_1168 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled ext))))] (t : MachineData)
    (post : MachineState → Prop)
    (hk : ∀ u : MachineData, (∀ b bp x12 x13 x14 x15, CS t b bp x12 x13 x14 x15 → CS u b bp x12 x13 x14 x15) → u.df = t.df →
      u.regs.rsp = t.regs.rsp → u.regs.rax = t.regs.rax → u.regs.rdi = t.regs.rdi → u.regs.rdx = t.regs.rdx → u.regs.rcx = t.regs.rcx → u.regs.r8 = t.regs.r8 → u.regs.r9 = t.regs.r9 →
      u.regs.rsi.toBitVec = (pcAt (Headers (Helpers (Put (Pooled ext)))) 1169).toBitVec + 0x209#64 → u.dmem = t.dmem → Runs (Headers (Helpers (Put (Pooled ext)))) u (pcAt (Headers (Helpers (Put (Pooled ext)))) 1169) post) :
    Runs (Headers (Helpers (Put (Pooled ext)))) t (pcAt (Headers (Helpers (Put (Pooled ext)))) 1168) post := by
  sym =>
  kstep 1
  tactic =>
  refine addr_rsi (t := t) fun v g1 g2 g3 krax krdi krdx krcx kr8 kr9 g4 g5 => hk v g1 g2 g3 krax krdi krdx krcx kr8 kr9 ?_ g5
  rw [g4]
  simp; try bv_omega

theorem ac_1169 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled ext))))] (t : MachineData)
    (post : MachineState → Prop)
    (hk : ∀ u : MachineData, (∀ b bp x12 x13 x14 x15, CS t b bp x12 x13 x14 x15 → CS u b bp x12 x13 x14 x15) → u.df = t.df →
      u.regs.rsp = t.regs.rsp → u.regs.rax = t.regs.rax → u.regs.rsi = t.regs.rsi → u.regs.rdx = t.regs.rdx → u.regs.rcx = t.regs.rcx → u.regs.r8 = t.regs.r8 → u.regs.r9 = t.regs.r9 →
      u.regs.rdi.toBitVec = (pcAt (Headers (Helpers (Put (Pooled ext)))) 1170).toBitVec + 0x6c8b#64 → u.dmem = t.dmem → Runs (Headers (Helpers (Put (Pooled ext)))) u (pcAt (Headers (Helpers (Put (Pooled ext)))) 1170) post) :
    Runs (Headers (Helpers (Put (Pooled ext)))) t (pcAt (Headers (Helpers (Put (Pooled ext)))) 1169) post := by
  sym =>
  kstep 1
  tactic =>
  refine addr_rdi (t := t) fun v g1 g2 g3 krax krsi krdx krcx kr8 kr9 g4 g5 => hk v g1 g2 g3 krax krsi krdx krcx kr8 kr9 ?_ g5
  rw [g4]
  simp; try bv_omega

theorem ac_1170 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled ext))))] (t : MachineData)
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
      (u.dmem =⋆ Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1171).toBitVec) (S - 8#64) ⋆ (M)) →
      Runs (Headers (Helpers (Put (Pooled ext)))) u (entry (Headers (Helpers (Put (Pooled ext)))) "pthread_once") post) :
    Runs (Headers (Helpers (Put (Pooled ext)))) t (pcAt (Headers (Helpers (Put (Pooled ext)))) 1170) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1171).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1171).toBitVec) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem ac_1171 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled ext))))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (c4 : BitVec 32) (M : Mem 64 → Prop) (post : MachineState → Prop) (K : BitVec 64) (hK : (pcAt (Headers (Helpers (Put (Pooled ext)))) 1173).toBitVec + 0x6c7e#64 = K)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Half c4 K ⋆ (M))
    (hk : ∀ u : MachineData, CS u 0x0#64 bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = t.regs.rdi.toBitVec →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Half c4 K ⋆ (M)) →
      if c4 = 0#32 then Runs (Headers (Helpers (Put (Pooled ext)))) u (pcAt (Headers (Helpers (Put (Pooled ext)))) 1247) post else Runs (Headers (Helpers (Put (Pooled ext)))) u (pcAt (Headers (Helpers (Put (Pooled ext)))) 1174) post) :
    Runs (Headers (Helpers (Put (Pooled ext)))) t (pcAt (Headers (Helpers (Put (Pooled ext)))) 1171) post := by
  have h1 := mem_perm (Q := Half c4 K ⋆ (M)) hm (by ac_rfl)
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt, BitVec.ofInt_ofBytes_toBytes 32 4 rfl, hK]; exact h1
  case h_len => exact Int.toBytes_length 4 _
  kstep 1
  tactic =>
  refine all_ite (fun hc => ?_) (fun hc => ?_)
  · refine (ite_eq_left (by simpa (config := { zetaDelta := true }) [BitVec.ofInt_ofBytes_toBytes 32 4 rfl, wrap, rt, BitVec.ofInt_ofBytes_toBytes 32 4 rfl, hK] using hc)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt, BitVec.ofInt_ofBytes_toBytes 32 4 rfl, hK]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt, BitVec.ofInt_ofBytes_toBytes 32 4 rfl, hK] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt, BitVec.ofInt_ofBytes_toBytes 32 4 rfl, hK]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt, BitVec.ofInt_ofBytes_toBytes 32 4 rfl, hK]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt, BitVec.ofInt_ofBytes_toBytes 32 4 rfl, hK]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)
  · refine (ite_eq_right (by simpa (config := { zetaDelta := true }) [BitVec.ofInt_ofBytes_toBytes 32 4 rfl, wrap, rt, BitVec.ofInt_ofBytes_toBytes 32 4 rfl, hK] using hc)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt, BitVec.ofInt_ofBytes_toBytes 32 4 rfl, hK]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt, BitVec.ofInt_ofBytes_toBytes 32 4 rfl, hK] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt, BitVec.ofInt_ofBytes_toBytes 32 4 rfl, hK]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt, BitVec.ofInt_ofBytes_toBytes 32 4 rfl, hK]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt, BitVec.ofInt_ofBytes_toBytes 32 4 rfl, hK]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem ac_1174 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled ext))))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (c4 : BitVec 32) (M : Mem 64 → Prop) (post : MachineState → Prop) (K : BitVec 64) (hK : (pcAt (Headers (Helpers (Put (Pooled ext)))) 1175).toBitVec + 0x6c76#64 = K)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Half c4 K ⋆ (Owned 8 (S - 8#64) ⋆ (M)))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = c4.setWidth 64 →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1176).toBitVec) (S - 8#64) ⋆ (Half c4 K ⋆ (M))) →
      Runs (Headers (Helpers (Put (Pooled ext)))) u (entry (Headers (Helpers (Put (Pooled ext)))) "pthread_getspecific") post) :
    Runs (Headers (Helpers (Put (Pooled ext)))) t (pcAt (Headers (Helpers (Put (Pooled ext)))) 1174) post := by
  have h1 := mem_perm (Q := Half c4 K ⋆ (Owned 8 (S - 8#64) ⋆ (M))) hm (by ac_rfl)
  obtain ⟨bs2, hb2, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Half c4 K ⋆ (M))) hm (by ac_rfl))
  have h2 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb2⟩ ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1176).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1176).toBitVec) (S - 8#64) ⋆ (Half c4 K ⋆ (M)) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt, BitVec.ofInt_ofBytes_toBytes 32 4 rfl, hK]; exact h1
  case h_len => exact Int.toBytes_length 4 _
  kstep 1
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt, BitVec.ofInt_ofBytes_toBytes 32 4 rfl, hK]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt, BitVec.ofInt_ofBytes_toBytes 32 4 rfl, hK] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt, BitVec.ofInt_ofBytes_toBytes 32 4 rfl, hK]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt, BitVec.ofInt_ofBytes_toBytes 32 4 rfl, hK]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt, BitVec.ofInt_ofBytes_toBytes 32 4 rfl, hK]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem ac_1176 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled ext))))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ M)
    (hk : ∀ u : MachineData, CS u b bp x12 t.regs.rax.toBitVec x14 x15 →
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
      if t.regs.rax.toBitVec = 0#64 then Runs (Headers (Helpers (Put (Pooled ext)))) u (pcAt (Headers (Helpers (Put (Pooled ext)))) 1219) post else Runs (Headers (Helpers (Put (Pooled ext)))) u (pcAt (Headers (Helpers (Put (Pooled ext)))) 1179) post) :
    Runs (Headers (Helpers (Put (Pooled ext)))) t (pcAt (Headers (Helpers (Put (Pooled ext)))) 1176) post := by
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

theorem ac_1179 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled ext))))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (n : Nat) (hn : n ≤ 8) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Half (.ofNat 32 n) (x13 + 0x840#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 (.ofNat 64 n) x15 → u.df = t.df → u.regs.rsp.toBitVec = S → u.dmem = t.dmem →
      if n = 0 then Runs (Headers (Helpers (Put (Pooled ext)))) u (pcAt (Headers (Helpers (Put (Pooled ext)))) 1195) post else Runs (Headers (Helpers (Put (Pooled ext)))) u (pcAt (Headers (Helpers (Put (Pooled ext)))) 1183) post) :
    Runs (Headers (Helpers (Put (Pooled ext)))) t (pcAt (Headers (Helpers (Put (Pooled ext)))) 1179) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact hm
  case h_len => exact Int.toBytes_length 4 _
  kstep 2
  tactic =>
  refine all_ite (fun hc => ?_) (fun hc => ?_)
  · simp (config := { zetaDelta := true }) [wrap, rt, BitVec.ofInt_ofBytes_toBytes 32 4 rfl] at hc
    refine (ite_eq_left ((count_none n (by omega)).mp hc)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ rfl)
    all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt, BitVec.ofInt_ofBytes_toBytes 32 4 rfl]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt, BitVec.ofInt_ofBytes_toBytes 32 4 rfl]; omega) | trace_state
  · simp (config := { zetaDelta := true }) [wrap, rt, BitVec.ofInt_ofBytes_toBytes 32 4 rfl] at hc
    refine (ite_eq_right (fun h => by rw [← count_none n (by omega)] at h; simp [hc] at h)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ rfl)
    all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt, BitVec.ofInt_ofBytes_toBytes 32 4 rfl]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt, BitVec.ofInt_ofBytes_toBytes 32 4 rfl]; omega) | trace_state

theorem ac_1183 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled ext))))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ M)
    (hk : ∀ u : MachineData, CS u 0x0#64 x13 x12 x13 x14 x15 →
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
      Runs (Headers (Helpers (Put (Pooled ext)))) u (pcAt (Headers (Helpers (Put (Pooled ext)))) 1185) post) :
    Runs (Headers (Helpers (Put (Pooled ext)))) t (pcAt (Headers (Helpers (Put (Pooled ext)))) 1183) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem ac_1185 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled ext))))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = bp →
      u.regs.rsi.toBitVec = x12 →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1189).toBitVec) (S - 8#64) ⋆ (M)) →
      Runs (Headers (Helpers (Put (Pooled ext)))) u (entry (Headers (Helpers (Put (Pooled ext)))) "strcmp") post) :
    Runs (Headers (Helpers (Put (Pooled ext)))) t (pcAt (Headers (Helpers (Put (Pooled ext)))) 1185) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1189).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1189).toBitVec) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 3
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem ac_1189 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled ext))))] (t : MachineData)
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
      if t.regs.rax.toBitVec.setWidth 32 = 0#32 then Runs (Headers (Helpers (Put (Pooled ext)))) u (pcAt (Headers (Helpers (Put (Pooled ext)))) 1236) post else Runs (Headers (Helpers (Put (Pooled ext)))) u (pcAt (Headers (Helpers (Put (Pooled ext)))) 1191) post) :
    Runs (Headers (Helpers (Put (Pooled ext)))) t (pcAt (Headers (Helpers (Put (Pooled ext)))) 1189) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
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

theorem ac_1191 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled ext))))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (i n : Nat) (hi : i < n) (hn : n ≤ 8) (hb : b = .ofNat 64 i) (h14 : x14 = .ofNat 64 n) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ M)
    (hk : ∀ u : MachineData, CS u (.ofNat 64 (i + 1)) (bp + 0x108#64) x12 x13 x14 x15 → u.df = t.df → u.regs.rsp.toBitVec = S → u.dmem = t.dmem →
      if i + 1 = n then Runs (Headers (Helpers (Put (Pooled ext)))) u (pcAt (Headers (Helpers (Put (Pooled ext)))) 1195) post else Runs (Headers (Helpers (Put (Pooled ext)))) u (pcAt (Headers (Helpers (Put (Pooled ext)))) 1185) post) :
    Runs (Headers (Helpers (Put (Pooled ext)))) t (pcAt (Headers (Helpers (Put (Pooled ext)))) 1191) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  have hi1 : t.regs.rbx.toNat = i := by
    show t.regs.rbx.toBitVec.toNat = i; rw [hb, BitVec.toNat_ofNat]; omega
  have hn1 : t.regs.r14.toNat = n := by
    show t.regs.r14.toBitVec.toNat = n; rw [h14, BitVec.toNat_ofNat]; omega
  sym =>
  kstep 4
  tactic =>
  refine all_ite (fun hc => ?_) (fun hc => ?_)
  · simp (config := { zetaDelta := true }) [wrap, rt, BitVec.ofInt_ofBytes_toBytes 32 4 rfl, hi1, hn1] at hc
    refine (ite_eq_right (fun h => hc ((last_slot i (by omega) n (by omega)).mpr h))).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ rfl)
    all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt, BitVec.ofInt_ofBytes_toBytes 32 4 rfl, hi1, hn1]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt, BitVec.ofInt_ofBytes_toBytes 32 4 rfl, hi1, hn1]; omega) | trace_state
  · simp (config := { zetaDelta := true }) [wrap, rt, BitVec.ofInt_ofBytes_toBytes 32 4 rfl, hi1, hn1] at hc
    refine (ite_eq_left ((last_slot i (by omega) n (by omega)).mp hc)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ rfl)
    all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt, BitVec.ofInt_ofBytes_toBytes 32 4 rfl, hi1, hn1]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt, BitVec.ofInt_ofBytes_toBytes 32 4 rfl, hi1, hn1]; omega) | trace_state

theorem ac_1195 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled ext))))] (t : MachineData)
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
      (u.dmem =⋆ Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1197).toBitVec) (S - 8#64) ⋆ (M)) →
      Runs (Headers (Helpers (Put (Pooled ext)))) u (entry (Headers (Helpers (Put (Pooled ext)))) "curl_easy_init") post) :
    Runs (Headers (Helpers (Put (Pooled ext)))) t (pcAt (Headers (Helpers (Put (Pooled ext)))) 1195) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1197).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1197).toBitVec) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem ac_1197 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled ext))))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ M)
    (hk : ∀ u : MachineData, CS u t.regs.rax.toBitVec bp x12 x13 x14 x15 →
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
      if t.regs.rax.toBitVec = 0#64 then Runs (Headers (Helpers (Put (Pooled ext)))) u (pcAt (Headers (Helpers (Put (Pooled ext)))) 1247) post else Runs (Headers (Helpers (Put (Pooled ext)))) u (pcAt (Headers (Helpers (Put (Pooled ext)))) 1200) post) :
    Runs (Headers (Helpers (Put (Pooled ext)))) t (pcAt (Headers (Helpers (Put (Pooled ext)))) 1197) post := by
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

theorem ac_1200 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled ext))))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (n : Nat) (hn : n ≤ 8) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Half (.ofNat 32 n) (x13 + 0x840#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 → u.df = t.df → u.regs.rsp.toBitVec = S → u.regs.rax.toBitVec = .ofNat 64 n → u.dmem = t.dmem →
      if n < 8 then Runs (Headers (Helpers (Put (Pooled ext)))) u (pcAt (Headers (Helpers (Put (Pooled ext)))) 1255) post else Runs (Headers (Helpers (Put (Pooled ext)))) u (pcAt (Headers (Helpers (Put (Pooled ext)))) 1203) post) :
    Runs (Headers (Helpers (Put (Pooled ext)))) t (pcAt (Headers (Helpers (Put (Pooled ext)))) 1200) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact hm
  case h_len => exact Int.toBytes_length 4 _
  kstep 2
  tactic =>
  refine all_ite (fun hc => ?_) (fun hc => ?_)
  · simp (config := { zetaDelta := true }) [wrap, rt, BitVec.ofInt_ofBytes_toBytes 32 4 rfl] at hc
    refine (ite_eq_left ((count_full n (by omega)).mp hc)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl rfl ?_ rfl)
    all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt, BitVec.ofInt_ofBytes_toBytes 32 4 rfl]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt, BitVec.ofInt_ofBytes_toBytes 32 4 rfl]; omega) | trace_state
  · simp (config := { zetaDelta := true }) [wrap, rt, BitVec.ofInt_ofBytes_toBytes 32 4 rfl] at hc
    refine (ite_eq_right (fun h => by rw [← count_full n (by omega)] at h; simp [hc] at h)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl rfl ?_ rfl)
    all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt, BitVec.ofInt_ofBytes_toBytes 32 4 rfl]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt, BitVec.ofInt_ofBytes_toBytes 32 4 rfl]; omega) | trace_state

theorem ac_1203 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled ext))))] (t : MachineData)
    (S b bp x12 x13 x14 x15 vx13___0x100 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Word vx13___0x100 (x13 + 0x100#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = vx13___0x100 →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1205).toBitVec) (S - 8#64) ⋆ (Word vx13___0x100 (x13 + 0x100#64) ⋆ (M))) →
      Runs (Headers (Helpers (Put (Pooled ext)))) u (entry (Headers (Helpers (Put (Pooled ext)))) "curl_easy_cleanup") post) :
    Runs (Headers (Helpers (Put (Pooled ext)))) t (pcAt (Headers (Helpers (Put (Pooled ext)))) 1203) post := by
  have h1 := mem_perm (Q := Word vx13___0x100 (x13 + 0x100#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))) hm (by ac_rfl)
  obtain ⟨bs2, hb2, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Word vx13___0x100 (x13 + 0x100#64) ⋆ (M))) hm (by ac_rfl))
  have h2 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb2⟩ ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1205).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1205).toBitVec) (S - 8#64) ⋆ (Word vx13___0x100 (x13 + 0x100#64) ⋆ (M)) := hm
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

theorem ac_1205 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled ext))))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = x13 →
      u.regs.rsi.toBitVec = x13 + 0x108#64 →
      u.regs.rdx.toBitVec = 0x738#64 →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1209).toBitVec) (S - 8#64) ⋆ (M)) →
      Runs (Headers (Helpers (Put (Pooled ext)))) u (entry (Headers (Helpers (Put (Pooled ext)))) "memmove") post) :
    Runs (Headers (Helpers (Put (Pooled ext)))) t (pcAt (Headers (Helpers (Put (Pooled ext)))) 1205) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1209).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1209).toBitVec) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 4
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem ac_1209 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled ext))))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = x13 + 0x738#64 →
      u.regs.rsi.toBitVec = x12 →
      u.regs.rdx.toBitVec = 0xff#64 →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1213).toBitVec) (S - 8#64) ⋆ (M)) →
      Runs (Headers (Helpers (Put (Pooled ext)))) u (entry (Headers (Helpers (Put (Pooled ext)))) "strncpy") post) :
    Runs (Headers (Helpers (Put (Pooled ext)))) t (pcAt (Headers (Helpers (Put (Pooled ext)))) 1209) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1213).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1213).toBitVec) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 4
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

set_option maxRecDepth 8000 in
theorem ac_1213 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled ext))))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 1 (x13 + 0x837#64) ⋆ (Owned 8 (x13 + 0x838#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))))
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
      (u.dmem =⋆ Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1217).toBitVec) (S - 8#64) ⋆ (Word b (x13 + 0x838#64) ⋆ (Eq ((Int.toBytes 1 (0x0#8).toInt).At (x13 + 0x837#64)) ⋆ (M)))) →
      Runs (Headers (Helpers (Put (Pooled ext)))) u (pcAt (Headers (Helpers (Put (Pooled ext)))) 1277) post) :
    Runs (Headers (Helpers (Put (Pooled ext)))) t (pcAt (Headers (Helpers (Put (Pooled ext)))) 1213) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 1 (x13 + 0x837#64) ⋆ (Owned 8 (x13 + 0x838#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 1 _ _ _ ⟨hm, hb1⟩ (0x0#8).toInt
  replace hm : _ =⋆ Eq ((Int.toBytes 1 (0x0#8).toInt).At (x13 + 0x837#64)) ⋆ (Owned 8 (x13 + 0x838#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))) := hm
  obtain ⟨bs2, hb2, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (x13 + 0x838#64) ⋆ (Eq ((Int.toBytes 1 (0x0#8).toInt).At (x13 + 0x837#64)) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))) hm (by ac_rfl))
  have h2 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb2⟩ (b).toInt
  replace hm : _ =⋆ Word b (x13 + 0x838#64) ⋆ (Eq ((Int.toBytes 1 (0x0#8).toInt).At (x13 + 0x837#64)) ⋆ (Owned 8 (S - 8#64) ⋆ (M))) := hm
  obtain ⟨bs3, hb3, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Word b (x13 + 0x838#64) ⋆ (Eq ((Int.toBytes 1 (0x0#8).toInt).At (x13 + 0x837#64)) ⋆ (M)))) hm (by ac_rfl))
  have h3 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb3⟩ ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1217).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1217).toBitVec) (S - 8#64) ⋆ (Word b (x13 + 0x838#64) ⋆ (Eq ((Int.toBytes 1 (0x0#8).toInt).At (x13 + 0x837#64)) ⋆ (M))) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h1
  case h_len => exact hb1
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h2
  case h_len => exact hb2
  kstep 2
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h3
  case h_len => exact hb3
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem ac_1217 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled ext))))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ M)
    (hk : ∀ u : MachineData, CS u t.regs.rax.toBitVec bp x12 x13 x14 x15 →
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
      Runs (Headers (Helpers (Put (Pooled ext)))) u (pcAt (Headers (Helpers (Put (Pooled ext)))) 1247) post) :
    Runs (Headers (Helpers (Put (Pooled ext)))) t (pcAt (Headers (Helpers (Put (Pooled ext)))) 1217) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem ac_1219 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled ext))))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = 0x1#64 →
      u.regs.rsi.toBitVec = 0x848#64 →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1223).toBitVec) (S - 8#64) ⋆ (M)) →
      Runs (Headers (Helpers (Put (Pooled ext)))) u (entry (Headers (Helpers (Put (Pooled ext)))) "calloc") post) :
    Runs (Headers (Helpers (Put (Pooled ext)))) t (pcAt (Headers (Helpers (Put (Pooled ext)))) 1219) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1223).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1223).toBitVec) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 3
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem ac_1223 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled ext))))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ M)
    (hk : ∀ u : MachineData, CS u b bp x12 t.regs.rax.toBitVec x14 x15 →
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
      if t.regs.rax.toBitVec = 0#64 then Runs (Headers (Helpers (Put (Pooled ext)))) u (pcAt (Headers (Helpers (Put (Pooled ext)))) 1230) post else Runs (Headers (Helpers (Put (Pooled ext)))) u (pcAt (Headers (Helpers (Put (Pooled ext)))) 1226) post) :
    Runs (Headers (Helpers (Put (Pooled ext)))) t (pcAt (Headers (Helpers (Put (Pooled ext)))) 1223) post := by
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

theorem ac_1226 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled ext))))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (c4 : BitVec 32) (M : Mem 64 → Prop) (post : MachineState → Prop) (K : BitVec 64) (hK : (pcAt (Headers (Helpers (Put (Pooled ext)))) 1228).toBitVec + 0x6b9e#64 = K)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Half c4 K ⋆ (Owned 8 (S - 8#64) ⋆ (M)))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = c4.setWidth 64 →
      u.regs.rsi.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1229).toBitVec) (S - 8#64) ⋆ (Half c4 K ⋆ (M))) →
      Runs (Headers (Helpers (Put (Pooled ext)))) u (entry (Headers (Helpers (Put (Pooled ext)))) "pthread_setspecific") post) :
    Runs (Headers (Helpers (Put (Pooled ext)))) t (pcAt (Headers (Helpers (Put (Pooled ext)))) 1226) post := by
  have h1 := mem_perm (Q := Half c4 K ⋆ (Owned 8 (S - 8#64) ⋆ (M))) hm (by ac_rfl)
  obtain ⟨bs2, hb2, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Half c4 K ⋆ (M))) hm (by ac_rfl))
  have h2 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb2⟩ ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1229).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1229).toBitVec) (S - 8#64) ⋆ (Half c4 K ⋆ (M)) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt, BitVec.ofInt_ofBytes_toBytes 32 4 rfl, hK]; exact h1
  case h_len => exact Int.toBytes_length 4 _
  kstep 1
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt, BitVec.ofInt_ofBytes_toBytes 32 4 rfl, hK]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt, BitVec.ofInt_ofBytes_toBytes 32 4 rfl, hK] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt, BitVec.ofInt_ofBytes_toBytes 32 4 rfl, hK]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt, BitVec.ofInt_ofBytes_toBytes 32 4 rfl, hK]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt, BitVec.ofInt_ofBytes_toBytes 32 4 rfl, hK]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem ac_1229 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled ext))))] (t : MachineData)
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
      Runs (Headers (Helpers (Put (Pooled ext)))) u (pcAt (Headers (Helpers (Put (Pooled ext)))) 1179) post) :
    Runs (Headers (Helpers (Put (Pooled ext)))) t (pcAt (Headers (Helpers (Put (Pooled ext)))) 1229) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem ac_1230 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled ext))))] (t : MachineData)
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
      (u.dmem =⋆ Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1232).toBitVec) (S - 8#64) ⋆ (M)) →
      Runs (Headers (Helpers (Put (Pooled ext)))) u (entry (Headers (Helpers (Put (Pooled ext)))) "curl_easy_init") post) :
    Runs (Headers (Helpers (Put (Pooled ext)))) t (pcAt (Headers (Helpers (Put (Pooled ext)))) 1230) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1232).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1232).toBitVec) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

set_option maxRecDepth 8000 in
theorem ac_1232 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled ext))))] (t : MachineData)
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
      (u.dmem =⋆ Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1234).toBitVec) (S - 8#64) ⋆ (M)) →
      Runs (Headers (Helpers (Put (Pooled ext)))) u (pcAt (Headers (Helpers (Put (Pooled ext)))) 1277) post) :
    Runs (Headers (Helpers (Put (Pooled ext)))) t (pcAt (Headers (Helpers (Put (Pooled ext)))) 1232) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1234).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1234).toBitVec) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem ac_1234 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled ext))))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ M)
    (hk : ∀ u : MachineData, CS u t.regs.rax.toBitVec bp x12 x13 x14 x15 →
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
      Runs (Headers (Helpers (Put (Pooled ext)))) u (pcAt (Headers (Helpers (Put (Pooled ext)))) 1247) post) :
    Runs (Headers (Helpers (Put (Pooled ext)))) t (pcAt (Headers (Helpers (Put (Pooled ext)))) 1234) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem ac_1236 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled ext))))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (h : BitVec 64) (i : Nat) (hi : i < 8) (hb : b = .ofNat 64 i) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Word h (x13 + .ofNat 64 (264 * i) + 0x100#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))
    (hk : ∀ u : MachineData, CS u h bp x12 x13 x14 x15 → u.df = t.df → u.regs.rsp.toBitVec = S - 8#64 → u.regs.rdi.toBitVec = h →
      (u.dmem =⋆ Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1244).toBitVec) (S - 8#64) ⋆ (Word h (x13 + .ofNat 64 (264 * i) + 0x100#64) ⋆ (M))) → Runs (Headers (Helpers (Put (Pooled ext)))) u (entry (Headers (Helpers (Put (Pooled ext)))) "curl_easy_reset") post) :
    Runs (Headers (Helpers (Put (Pooled ext)))) t (pcAt (Headers (Helpers (Put (Pooled ext)))) 1236) post := by
  have h1 := hm
  obtain ⟨bs2, hb2, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Word h (x13 + .ofNat 64 (264 * i) + 0x100#64) ⋆ (M))) hm (by ac_rfl))
  have h2 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb2⟩ ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1244).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1244).toBitVec) (S - 8#64) ⋆ (Word h (x13 + .ofNat 64 (264 * i) + 0x100#64) ⋆ (M)) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  have hi1 : t.regs.rbx.toNat = i := by
    show t.regs.rbx.toBitVec.toNat = i; rw [hb, BitVec.toNat_ofNat]; omega
  sym =>
  kstep 5
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, hi1, slot_offset' i hi]; exact h1
  case h_len => exact Int.toBytes_length 8 _
  kstep 2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_
  all_goals first | rfl | (simp (config := { zetaDelta := true }) [wrap, rt, hi1, slot_offset i hi]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt, hi1] using hm)

set_option maxRecDepth 8000 in
theorem ac_1244 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled ext))))] (t : MachineData)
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
      (u.dmem =⋆ Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1246).toBitVec) (S - 8#64) ⋆ (M)) →
      Runs (Headers (Helpers (Put (Pooled ext)))) u (pcAt (Headers (Helpers (Put (Pooled ext)))) 1277) post) :
    Runs (Headers (Helpers (Put (Pooled ext)))) t (pcAt (Headers (Helpers (Put (Pooled ext)))) 1244) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1246).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1246).toBitVec) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem ac_1246 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled ext))))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ M)
    (hk : ∀ u : MachineData, CS u t.regs.rax.toBitVec bp x12 x13 x14 x15 →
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
      Runs (Headers (Helpers (Put (Pooled ext)))) u (pcAt (Headers (Helpers (Put (Pooled ext)))) 1247) post) :
    Runs (Headers (Helpers (Put (Pooled ext)))) t (pcAt (Headers (Helpers (Put (Pooled ext)))) 1246) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem ac_1247 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled ext))))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (ra : Int64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hr15 : t.regs.r15.toBitVec = x15)
    (hm : t.dmem =⋆ Word b S ⋆ (Word bp (S + 0x8#64) ⋆ (Word x12 (S + 0x10#64) ⋆ (Word x13 (S + 0x18#64) ⋆ (Word x14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (M)))))))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 → u.df = t.df → u.regs.rsp.toBitVec = S + 0x30#64 →
      u.regs.rax.toBitVec = t.regs.rbx.toBitVec → u.dmem = t.dmem → post ⟨u, ra⟩) :
    Runs (Headers (Helpers (Put (Pooled ext)))) t (pcAt (Headers (Helpers (Put (Pooled ext)))) 1247) post := by
  have h0 := mem_perm (Q := Word b S ⋆ (Word bp (S + 0x8#64) ⋆ (Word x12 (S + 0x10#64) ⋆ (Word x13 (S + 0x18#64) ⋆ (Word x14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (M))))))) hm (by ac_rfl)
  have h1 := mem_perm (Q := Word bp (S + 0x8#64) ⋆ (Word b S ⋆ (Word x12 (S + 0x10#64) ⋆ (Word x13 (S + 0x18#64) ⋆ (Word x14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (M))))))) hm (by ac_rfl)
  have h2 := mem_perm (Q := Word x12 (S + 0x10#64) ⋆ (Word b S ⋆ (Word bp (S + 0x8#64) ⋆ (Word x13 (S + 0x18#64) ⋆ (Word x14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (M))))))) hm (by ac_rfl)
  have h3 := mem_perm (Q := Word x13 (S + 0x18#64) ⋆ (Word b S ⋆ (Word bp (S + 0x8#64) ⋆ (Word x12 (S + 0x10#64) ⋆ (Word x14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (M))))))) hm (by ac_rfl)
  have h4 := mem_perm (Q := Word x14 (S + 0x20#64) ⋆ (Word b S ⋆ (Word bp (S + 0x8#64) ⋆ (Word x12 (S + 0x10#64) ⋆ (Word x13 (S + 0x18#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (M))))))) hm (by ac_rfl)
  have h5 := mem_perm (Q := Word ra.toBitVec (S + 0x28#64) ⋆ (Word b S ⋆ (Word bp (S + 0x8#64) ⋆ (Word x12 (S + 0x10#64) ⋆ (Word x13 (S + 0x18#64) ⋆ (Word x14 (S + 0x20#64) ⋆ (M))))))) hm (by ac_rfl)
  subst hs
  sym =>
  kstep 2
  kstep 1
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [poolsteps, wrap, rt]; exact h2
  case h_len => exact Int.toBytes_length 8 _
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [poolsteps, wrap, rt]; exact h3
  case h_len => exact Int.toBytes_length 8 _
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [poolsteps, wrap, rt]; exact h4
  case h_len => exact Int.toBytes_length 8 _
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [poolsteps, wrap, rt]; exact h5
  case h_len => exact Int.toBytes_length 8 _
  kstep 0
  tactic =>
  rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl ra.toBitVec, Int64.ofBitVec_toBitVec]
  refine .done _ (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ rfl)
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [poolsteps, wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [poolsteps, wrap, rt]; done) | (simp (config := { zetaDelta := true }) [poolsteps, wrap, rt]; bv_omega)

theorem ac_1255 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled ext))))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (i : Nat) (hi : i < 8) (ha : t.regs.rax.toBitVec = .ofNat 64 i) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 → u.df = t.df → u.regs.rsp.toBitVec = S - 8#64 → u.regs.rdi.toBitVec = x13 + .ofNat 64 (264 * i) →
      u.regs.rsi.toBitVec = x12 → u.regs.rdx.toBitVec = 0xff#64 → (u.dmem =⋆ Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1264).toBitVec) (S - 8#64) ⋆ (M)) → Runs (Headers (Helpers (Put (Pooled ext)))) u (entry (Headers (Helpers (Put (Pooled ext)))) "strncpy") post) :
    Runs (Headers (Helpers (Put (Pooled ext)))) t (pcAt (Headers (Helpers (Put (Pooled ext)))) 1255) post := by
  obtain ⟨bs2, hb2, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h2 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb2⟩ ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1264).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1264).toBitVec) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  have hi1 : t.regs.rax.toNat = i := by
    show t.regs.rax.toBitVec.toNat = i; rw [ha, BitVec.toNat_ofNat]; omega
  sym =>
  kstep 8
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_
  all_goals first | rfl | (simp (config := { zetaDelta := true }) [wrap, rt, hi1, slot_offset i hi]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt, hi1] using hm)

set_option maxRecDepth 8000 in
theorem ac_1264 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled ext))))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (i : Nat) (hi : i < 8) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Half (.ofNat 32 i) (x13 + 0x840#64) ⋆ (Owned 1 (x13 + .ofNat 64 (264 * i) + 0xff#64) ⋆ (Owned 8 (x13 + .ofNat 64 (264 * i) + 0x100#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 → u.df = t.df → u.regs.rsp.toBitVec = S - 8#64 → u.regs.rdi.toBitVec = b →
      (u.dmem =⋆ Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1275).toBitVec) (S - 8#64) ⋆ (Half (.ofNat 32 (i + 1)) (x13 + 0x840#64) ⋆ (Word b (x13 + .ofNat 64 (264 * i) + 0x100#64) ⋆ (Eq ((Int.toBytes 1 (0#8).toInt).At (x13 + .ofNat 64 (264 * i) + 0xff#64)) ⋆ (M))))) → Runs (Headers (Helpers (Put (Pooled ext)))) u (pcAt (Headers (Helpers (Put (Pooled ext)))) 1277) post) :
    Runs (Headers (Helpers (Put (Pooled ext)))) t (pcAt (Headers (Helpers (Put (Pooled ext)))) 1264) post := by
  have h1 := hm
  obtain ⟨bs2, hb2, hm⟩ := Owned.elim (mem_perm (Q := Owned 1 (x13 + .ofNat 64 (264 * i) + 0xff#64) ⋆ (Half (.ofNat 32 i) (x13 + 0x840#64) ⋆ (Owned 8 (x13 + .ofNat 64 (264 * i) + 0x100#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))))) hm (by ac_rfl))
  have h2 := hm
  replace hm := Mem.storeInt_sep _ 1 _ _ _ ⟨hm, hb2⟩ (0#8).toInt
  replace hm : _ =⋆ Eq ((Int.toBytes 1 (0#8).toInt).At (x13 + .ofNat 64 (264 * i) + 0xff#64)) ⋆ (Half (.ofNat 32 i) (x13 + 0x840#64) ⋆ (Owned 8 (x13 + .ofNat 64 (264 * i) + 0x100#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))) := hm
  obtain ⟨bs3, hb3, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (x13 + .ofNat 64 (264 * i) + 0x100#64) ⋆ (Eq ((Int.toBytes 1 (0#8).toInt).At (x13 + .ofNat 64 (264 * i) + 0xff#64)) ⋆ (Half (.ofNat 32 i) (x13 + 0x840#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))))) hm (by ac_rfl))
  have h3 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb3⟩ (b).toInt
  replace hm : _ =⋆ Word b (x13 + .ofNat 64 (264 * i) + 0x100#64) ⋆ (Eq ((Int.toBytes 1 (0#8).toInt).At (x13 + .ofNat 64 (264 * i) + 0xff#64)) ⋆ (Half (.ofNat 32 i) (x13 + 0x840#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))) := hm
  have hb4 := Int.toBytes_length 4 (BitVec.ofNat 32 i).toInt
  replace hm := mem_perm (Q := Half (.ofNat 32 i) (x13 + 0x840#64) ⋆ (Word b (x13 + .ofNat 64 (264 * i) + 0x100#64) ⋆ (Eq ((Int.toBytes 1 (0#8).toInt).At (x13 + .ofNat 64 (264 * i) + 0xff#64)) ⋆ (Owned 8 (S - 8#64) ⋆ (M))))) hm (by ac_rfl)
  have h4 := hm
  replace hm := Mem.storeInt_sep _ 4 _ _ _ ⟨hm, hb4⟩ ((BitVec.ofNat 32 (i + 1))).toInt
  replace hm : _ =⋆ Half (.ofNat 32 (i + 1)) (x13 + 0x840#64) ⋆ (Word b (x13 + .ofNat 64 (264 * i) + 0x100#64) ⋆ (Eq ((Int.toBytes 1 (0#8).toInt).At (x13 + .ofNat 64 (264 * i) + 0xff#64)) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))) := hm
  obtain ⟨bs5, hb5, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Half (.ofNat 32 (i + 1)) (x13 + 0x840#64) ⋆ (Word b (x13 + .ofNat 64 (264 * i) + 0x100#64) ⋆ (Eq ((Int.toBytes 1 (0#8).toInt).At (x13 + .ofNat 64 (264 * i) + 0xff#64)) ⋆ (M))))) hm (by ac_rfl))
  have h5 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb5⟩ (((pcAt (Headers (Helpers (Put (Pooled ext)))) 1275).toBitVec)).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1275).toBitVec) (S - 8#64) ⋆ (Half (.ofNat 32 (i + 1)) (x13 + 0x840#64) ⋆ (Word b (x13 + .ofNat 64 (264 * i) + 0x100#64) ⋆ (Eq ((Int.toBytes 1 (0#8).toInt).At (x13 + .ofNat 64 (264 * i) + 0xff#64)) ⋆ (M)))) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h1
  case h_len => exact Int.toBytes_length 4 _
  kstep 5
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, BitVec.ofInt_ofBytes_toBytes 32 4 rfl, slot_offset'' i hi, one_more i hi]; exact h2
  case h_len => exact hb2
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt, BitVec.ofInt_ofBytes_toBytes 32 4 rfl, slot_offset'' i hi, one_more i hi]; exact h3
  case h_len => exact hb3
  kstep 2
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt, BitVec.ofInt_ofBytes_toBytes 32 4 rfl, slot_offset'' i hi, one_more i hi]; exact h4
  case h_len => exact hb4
  kstep 2
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt, BitVec.ofInt_ofBytes_toBytes 32 4 rfl, slot_offset'' i hi, one_more i hi]; exact h5
  case h_len => exact hb5
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_
  all_goals first | rfl | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt, BitVec.ofInt_ofBytes_toBytes 32 4 rfl, slot_offset'' i hi, one_more i hi] using hm)

theorem ac_1275 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled ext))))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ M)
    (hk : ∀ u : MachineData, CS u t.regs.rax.toBitVec bp x12 x13 x14 x15 →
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
      Runs (Headers (Helpers (Put (Pooled ext)))) u (pcAt (Headers (Helpers (Put (Pooled ext)))) 1247) post) :
    Runs (Headers (Helpers (Put (Pooled ext)))) t (pcAt (Headers (Helpers (Put (Pooled ext)))) 1275) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem ac_1277 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled ext))))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S + 0x8#64) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 S ⋆ (Owned 8 (S - 8#64) ⋆ (M)))
    (hk : ∀ u : MachineData, CS u t.regs.rdi.toBitVec bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = 0x0#64 →
      u.regs.rdi.toBitVec = t.regs.rdi.toBitVec →
      u.regs.rsi.toBitVec = 0x63#64 →
      u.regs.rdx.toBitVec = 0x1#64 →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1284).toBitVec) (S - 8#64) ⋆ (Word b S ⋆ (M))) →
      Runs (Headers (Helpers (Put (Pooled ext)))) u (entry (Headers (Helpers (Put (Pooled ext)))) "curl_easy_setopt") post) :
    Runs (Headers (Helpers (Put (Pooled ext)))) t (pcAt (Headers (Helpers (Put (Pooled ext)))) 1277) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 S ⋆ (Owned 8 (S - 8#64) ⋆ (M))) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ (b).toInt
  replace hm : _ =⋆ Word b S ⋆ (Owned 8 (S - 8#64) ⋆ (M)) := hm
  obtain ⟨bs2, hb2, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Word b S ⋆ (M))) hm (by ac_rfl))
  have h2 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb2⟩ ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1284).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1284).toBitVec) (S - 8#64) ⋆ (Word b S ⋆ (M)) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hs, wrap, rt, limitsteps]; exact h1
  case h_len => exact hb1
  kstep 5
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hs, wrap, rt, limitsteps]; exact h2
  case h_len => exact hb2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [hs, wrap, rt, limitsteps]; done) | (simpa (config := { zetaDelta := true }) [hs, wrap, rt, limitsteps] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [hs, wrap, rt, limitsteps]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [hs, wrap, rt, limitsteps]; omega) | (simp (config := { zetaDelta := true }) [hs, wrap, rt, limitsteps]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem ac_1284 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled ext))))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = 0x0#64 →
      u.regs.rdi.toBitVec = b →
      u.regs.rsi.toBitVec = 0x4e#64 →
      u.regs.rdx.toBitVec = 0xa#64 →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1289).toBitVec) (S - 8#64) ⋆ (M)) →
      Runs (Headers (Helpers (Put (Pooled ext)))) u (entry (Headers (Helpers (Put (Pooled ext)))) "curl_easy_setopt") post) :
    Runs (Headers (Helpers (Put (Pooled ext)))) t (pcAt (Headers (Helpers (Put (Pooled ext)))) 1284) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1289).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1289).toBitVec) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 5
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem ac_1289 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled ext))))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = 0x0#64 →
      u.regs.rdi.toBitVec = b →
      u.regs.rsi.toBitVec = 0x13#64 →
      u.regs.rdx.toBitVec = 0x1#64 →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1294).toBitVec) (S - 8#64) ⋆ (M)) →
      Runs (Headers (Helpers (Put (Pooled ext)))) u (entry (Headers (Helpers (Put (Pooled ext)))) "curl_easy_setopt") post) :
    Runs (Headers (Helpers (Put (Pooled ext)))) t (pcAt (Headers (Helpers (Put (Pooled ext)))) 1289) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1294).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1294).toBitVec) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 5
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem ac_1294 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled ext))))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = 0x0#64 →
      u.regs.rdi.toBitVec = b →
      u.regs.rsi.toBitVec = 0x14#64 →
      u.regs.rdx.toBitVec = 0x1e#64 →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1299).toBitVec) (S - 8#64) ⋆ (M)) →
      Runs (Headers (Helpers (Put (Pooled ext)))) u (entry (Headers (Helpers (Put (Pooled ext)))) "curl_easy_setopt") post) :
    Runs (Headers (Helpers (Put (Pooled ext)))) t (pcAt (Headers (Helpers (Put (Pooled ext)))) 1294) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1299).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1299).toBitVec) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 5
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem ac_1299 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled ext))))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (ra : Int64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hrbp : t.regs.rbp.toBitVec = bp) (hr12 : t.regs.r12.toBitVec = x12) (hr13 : t.regs.r13.toBitVec = x13) (hr14 : t.regs.r14.toBitVec = x14) (hr15 : t.regs.r15.toBitVec = x15)
    (hm : t.dmem =⋆ Word b S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (M)))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 → u.df = t.df → u.regs.rsp.toBitVec = S + 0x10#64 →
      u.regs.rax.toBitVec = t.regs.rbx.toBitVec → u.dmem = t.dmem → post ⟨u, ra⟩) :
    Runs (Headers (Helpers (Put (Pooled ext)))) t (pcAt (Headers (Helpers (Put (Pooled ext)))) 1299) post := by
  have h0 := mem_perm (Q := Word b S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (M))) hm (by ac_rfl)
  have h1 := mem_perm (Q := Word ra.toBitVec (S + 0x8#64) ⋆ (Word b S ⋆ (M))) hm (by ac_rfl)
  subst hs
  sym =>
  kstep 2
  kstep 1
  kstep 0
  tactic =>
  rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl ra.toBitVec, Int64.ofBitVec_toBitVec]
  refine .done _ (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ rfl)
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [limitsteps, wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [limitsteps, wrap, rt]; done) | (simp (config := { zetaDelta := true }) [limitsteps, wrap, rt]; bv_omega)

theorem ac_1302 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled ext))))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S + 0x8#64) (hcs : CS t b bp x12 x13 x14 x15)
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
      Runs (Headers (Helpers (Put (Pooled ext)))) u (pcAt (Headers (Helpers (Put (Pooled ext)))) 1304) post) :
    Runs (Headers (Helpers (Put (Pooled ext)))) t (pcAt (Headers (Helpers (Put (Pooled ext)))) 1302) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  sym =>
  kstep 1
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [hs, wrap, rt, limitsteps]; done) | (simpa (config := { zetaDelta := true }) [hs, wrap, rt, limitsteps] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [hs, wrap, rt, limitsteps]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [hs, wrap, rt, limitsteps]; omega) | (simp (config := { zetaDelta := true }) [hs, wrap, rt, limitsteps]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem ac_1304 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled ext))))] (t : MachineData)
    (post : MachineState → Prop)
    (hk : ∀ u : MachineData, (∀ b bp x12 x13 x14 x15, CS t b bp x12 x13 x14 x15 → CS u b bp x12 x13 x14 x15) → u.df = t.df →
      u.regs.rsp = t.regs.rsp → u.regs.rax = t.regs.rax → u.regs.rdi = t.regs.rdi → u.regs.rdx = t.regs.rdx → u.regs.rcx = t.regs.rcx → u.regs.r8 = t.regs.r8 → u.regs.r9 = t.regs.r9 →
      u.regs.rsi.toBitVec = (pcAt (Headers (Helpers (Put (Pooled ext)))) 1305).toBitVec + 0x37f#64 → u.dmem = t.dmem → Runs (Headers (Helpers (Put (Pooled ext)))) u (pcAt (Headers (Helpers (Put (Pooled ext)))) 1305) post) :
    Runs (Headers (Helpers (Put (Pooled ext)))) t (pcAt (Headers (Helpers (Put (Pooled ext)))) 1304) post := by
  sym =>
  kstep 1
  tactic =>
  refine addr_rsi (t := t) fun v g1 g2 g3 krax krdi krdx krcx kr8 kr9 g4 g5 => hk v g1 g2 g3 krax krdi krdx krcx kr8 kr9 ?_ g5
  rw [g4]
  simp; try bv_omega

theorem ac_1305 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled ext))))] (t : MachineData)
    (post : MachineState → Prop)
    (hk : ∀ u : MachineData, (∀ b bp x12 x13 x14 x15, CS t b bp x12 x13 x14 x15 → CS u b bp x12 x13 x14 x15) → u.df = t.df →
      u.regs.rsp = t.regs.rsp → u.regs.rax = t.regs.rax → u.regs.rsi = t.regs.rsi → u.regs.rdx = t.regs.rdx → u.regs.rcx = t.regs.rcx → u.regs.r8 = t.regs.r8 → u.regs.r9 = t.regs.r9 →
      u.regs.rdi.toBitVec = (pcAt (Headers (Helpers (Put (Pooled ext)))) 1306).toBitVec + 0x6a7f#64 → u.dmem = t.dmem → Runs (Headers (Helpers (Put (Pooled ext)))) u (pcAt (Headers (Helpers (Put (Pooled ext)))) 1306) post) :
    Runs (Headers (Helpers (Put (Pooled ext)))) t (pcAt (Headers (Helpers (Put (Pooled ext)))) 1305) post := by
  sym =>
  kstep 1
  tactic =>
  refine addr_rdi (t := t) fun v g1 g2 g3 krax krsi krdx krcx kr8 kr9 g4 g5 => hk v g1 g2 g3 krax krsi krdx krcx kr8 kr9 ?_ g5
  rw [g4]
  simp; try bv_omega

theorem ac_1306 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled ext))))] (t : MachineData)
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
      (u.dmem =⋆ Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1307).toBitVec) (S - 8#64) ⋆ (M)) →
      Runs (Headers (Helpers (Put (Pooled ext)))) u (entry (Headers (Helpers (Put (Pooled ext)))) "pthread_key_create") post) :
    Runs (Headers (Helpers (Put (Pooled ext)))) t (pcAt (Headers (Helpers (Put (Pooled ext)))) 1306) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1307).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1307).toBitVec) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

set_option maxRecDepth 8000 in
theorem ac_1307 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled ext))))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (ra : Int64) (M : Mem 64 → Prop) (post : MachineState → Prop) (K : BitVec 64) (hK : (pcAt (Headers (Helpers (Put (Pooled ext)))) 1311).toBitVec + 0x6a68#64 = K)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Word ra.toBitVec (S + 0x8#64) ⋆ (Owned 4 K ⋆ (M)))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 → u.df = t.df → u.regs.rsp.toBitVec = S + 0x10#64 →
      (u.dmem =⋆ Half (if t.regs.rax.toBitVec.setWidth 32 = 0#32 then 1#32 else 0#32) K ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (M))) → post ⟨u, ra⟩) :
    Runs (Headers (Helpers (Put (Pooled ext)))) t (pcAt (Headers (Helpers (Put (Pooled ext)))) 1307) post := by
  obtain ⟨bs, hb, hm⟩ := Owned.elim (mem_perm (Q := Owned 4 K ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (M))) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 4 _ _ _ ⟨hm, hb⟩ (if t.regs.rax.toBitVec.setWidth 32 = 0#32 then 1#32 else 0#32 : BitVec 32).toInt
  replace hm : _ =⋆ Half (if t.regs.rax.toBitVec.setWidth 32 = 0#32 then 1#32 else 0#32) K ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (M)) := hm
  have h2 := mem_perm (Q := Word ra.toBitVec (S + 0x8#64) ⋆ (Half (if t.regs.rax.toBitVec.setWidth 32 = 0#32 then 1#32 else 0#32) K ⋆ (M))) hm (by ac_rfl)
  have hr : BitVec.ofNat 32 t.regs.rax.toNat = t.regs.rax.toBitVec.setWidth 32 := by
    apply BitVec.eq_of_toNat_eq; simp
  have hq : (BitVec.ofNat 32 t.regs.rax.toNat == 0#32) = decide (t.regs.rax.toBitVec.setWidth 32 = 0#32) := by rw [hr]; rfl
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  by_cases hz : t.regs.rax.toBitVec.setWidth 32 = 0#32
  all_goals
    simp only [hz, ite_true, ite_false] at hm h2 hk
    simp only [hz, decide_true, decide_false] at hq
    sym =>
    kstep 4
    case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt, hK]; exact h1
    case h_len => exact hb
    kstep 2
    case h_mem => tactic => simpa (config := { zetaDelta := true }) [wrap, rt, hq, low_flag, hK, BitVec.add_comm 8#64 t.regs.rsp.toBitVec] using h2
    case h_len => exact Int.toBytes_length 8 _
    kstep 0
    tactic =>
    try rw [show ra.toInt = ra.toBitVec.toInt from rfl]
    rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl ra.toBitVec, Int64.ofBitVec_toBitVec]
    refine .done _ (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_)
    all_goals first | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt, limitsteps]; done) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (simpa (config := { zetaDelta := true }) [wrap, rt, hq, low_flag, hK] using hm)

end LeanS3Kraken.Refinement
