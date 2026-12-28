module

/-
Straight stretches of `writeNative`. `pt_N` runs the code from the `N`th directive of the
linked program to the next call, branch or address load.
-/
import Kraken.SeparationTactics
import Kraken.Tactics
import Kraken.X64.Parser
import Kraken.X64.Sep
import Std.Tactic.BVDecide
public import LeanS3Kraken.Refinement.Put.Contracts

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Parser Kraken.X64.Stack Kraken.X64.SysV Std.ExtHashMap

@[expose] public section

namespace LeanS3Kraken.Refinement

open LeanS3Kraken.Spec LeanS3Kraken.Implementation LeanS3Kraken.Assumptions

/-- After an address is loaded, forget how it was computed. -/
theorem put_rdi {ext : Program} [WellFormedLayout (readRangeAsm ++ ext)] {t : MachineData} {v : _} {pc : Int64}
    {post : MachineState → Prop}
    (h : ∀ u : MachineData, (∀ b bp x12 x13 x14 x15, CS t b bp x12 x13 x14 x15 → CS u b bp x12 x13 x14 x15) → u.df = t.df →
      u.regs.rsp = t.regs.rsp → u.regs.rax = t.regs.rax → u.regs.rsi = t.regs.rsi → u.regs.rdx = t.regs.rdx → u.regs.rcx = t.regs.rcx → u.regs.r8 = t.regs.r8 → u.regs.r9 = t.regs.r9 → u.regs.rdi = v → u.dmem = t.dmem → Runs ext u pc post) :
    Runs ext { t with regs := { t.regs with rdi := v } } pc post :=
  h _ (fun _ _ _ _ _ _ h => h) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem put_rsi {ext : Program} [WellFormedLayout (readRangeAsm ++ ext)] {t : MachineData} {v : _} {pc : Int64}
    {post : MachineState → Prop}
    (h : ∀ u : MachineData, (∀ b bp x12 x13 x14 x15, CS t b bp x12 x13 x14 x15 → CS u b bp x12 x13 x14 x15) → u.df = t.df →
      u.regs.rsp = t.regs.rsp → u.regs.rax = t.regs.rax → u.regs.rdi = t.regs.rdi → u.regs.rdx = t.regs.rdx → u.regs.rcx = t.regs.rcx → u.regs.r8 = t.regs.r8 → u.regs.r9 = t.regs.r9 → u.regs.rsi = v → u.dmem = t.dmem → Runs ext u pc post) :
    Runs ext { t with regs := { t.regs with rsi := v } } pc post :=
  h _ (fun _ _ _ _ _ _ h => h) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem put_rdx {ext : Program} [WellFormedLayout (readRangeAsm ++ ext)] {t : MachineData} {v : _} {pc : Int64}
    {post : MachineState → Prop}
    (h : ∀ u : MachineData, (∀ b bp x12 x13 x14 x15, CS t b bp x12 x13 x14 x15 → CS u b bp x12 x13 x14 x15) → u.df = t.df →
      u.regs.rsp = t.regs.rsp → u.regs.rax = t.regs.rax → u.regs.rdi = t.regs.rdi → u.regs.rsi = t.regs.rsi → u.regs.rcx = t.regs.rcx → u.regs.r8 = t.regs.r8 → u.regs.r9 = t.regs.r9 → u.regs.rdx = v → u.dmem = t.dmem → Runs ext u pc post) :
    Runs ext { t with regs := { t.regs with rdx := v } } pc post :=
  h _ (fun _ _ _ _ _ _ h => h) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem put_rcx {ext : Program} [WellFormedLayout (readRangeAsm ++ ext)] {t : MachineData} {v : _} {pc : Int64}
    {post : MachineState → Prop}
    (h : ∀ u : MachineData, (∀ b bp x12 x13 x14 x15, CS t b bp x12 x13 x14 x15 → CS u b bp x12 x13 x14 x15) → u.df = t.df →
      u.regs.rsp = t.regs.rsp → u.regs.rax = t.regs.rax → u.regs.rdi = t.regs.rdi → u.regs.rsi = t.regs.rsi → u.regs.rdx = t.regs.rdx → u.regs.r8 = t.regs.r8 → u.regs.r9 = t.regs.r9 → u.regs.rcx = v → u.dmem = t.dmem → Runs ext u pc post) :
    Runs ext { t with regs := { t.regs with rcx := v } } pc post :=
  h _ (fun _ _ _ _ _ _ h => h) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem wsteps (r : BitVec 64) : r + 0x268#64 - 8#64 = r + 0x260#64 ∧
    r + 0x260#64 - 8#64 = r + 0x258#64 ∧
    r + 0x258#64 - 8#64 = r + 0x250#64 ∧
    r + 0x250#64 - 8#64 = r + 0x248#64 ∧
    r + 0x248#64 - 8#64 = r + 0x240#64 ∧
    r + 0x240#64 - 8#64 = r + 0x238#64 ∧
    r + 0x238#64 - 0x238#64 = r ∧
    0x238#64 + r = r + 0x238#64 ∧
    r + 0x260#64 + 8#64 = r + 0x268#64 ∧
    r + 0x258#64 + 8#64 = r + 0x260#64 ∧
    r + 0x250#64 + 8#64 = r + 0x258#64 ∧
    r + 0x248#64 + 8#64 = r + 0x250#64 ∧
    r + 0x240#64 + 8#64 = r + 0x248#64 ∧
    r + 0x238#64 + 8#64 = r + 0x240#64 ∧
    r + 0x268#64 + 8#64 = r + 0x270#64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_omega

theorem vsteps (r : BitVec 64) : r - 0x10#64 + 0x10#64 = r ∧
    0x10#64 + (r - 0x10#64) = r ∧
    r - 0x10#64 - 8#64 = r - 0x18#64 := by
  refine ⟨?_, ?_, ?_⟩ <;> bv_omega


set_option maxRecDepth 8000 in
theorem pt_935 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put ext)))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S + 0x268#64) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S + 0x260#64) ⋆ (Owned 8 (S + 0x258#64) ⋆ (Owned 8 (S + 0x250#64) ⋆ (Owned 8 (S + 0x248#64) ⋆ (Owned 8 (S + 0x240#64) ⋆ (Owned 8 (S + 0x238#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))))))))
    (hk : ∀ u : MachineData, CS u t.regs.rdi.toBitVec t.regs.r9.toBitVec x12 t.regs.rcx.toBitVec x14 t.regs.r8.toBitVec →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = t.regs.rdi.toBitVec →
      u.regs.rsi.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers (Helpers (Put ext))) 949).toBitVec) (S - 8#64) ⋆ (Word b (S + 0x238#64) ⋆ (Word bp (S + 0x240#64) ⋆ (Word x12 (S + 0x248#64) ⋆ (Word x13 (S + 0x250#64) ⋆ (Word x14 (S + 0x258#64) ⋆ (Word x15 (S + 0x260#64) ⋆ (M)))))))) →
      Runs (Headers (Helpers (Put ext))) u (pcAt (Headers (Helpers (Put ext))) 870) post) :
    Runs (Headers (Helpers (Put ext))) t (pcAt (Headers (Helpers (Put ext))) 935) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x260#64) ⋆ (Owned 8 (S + 0x258#64) ⋆ (Owned 8 (S + 0x250#64) ⋆ (Owned 8 (S + 0x248#64) ⋆ (Owned 8 (S + 0x240#64) ⋆ (Owned 8 (S + 0x238#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))))))) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ (x15).toInt
  replace hm : _ =⋆ Word x15 (S + 0x260#64) ⋆ (Owned 8 (S + 0x258#64) ⋆ (Owned 8 (S + 0x250#64) ⋆ (Owned 8 (S + 0x248#64) ⋆ (Owned 8 (S + 0x240#64) ⋆ (Owned 8 (S + 0x238#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))))))) := hm
  obtain ⟨bs2, hb2, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x258#64) ⋆ (Word x15 (S + 0x260#64) ⋆ (Owned 8 (S + 0x250#64) ⋆ (Owned 8 (S + 0x248#64) ⋆ (Owned 8 (S + 0x240#64) ⋆ (Owned 8 (S + 0x238#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))))))) hm (by ac_rfl))
  have h2 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb2⟩ (x14).toInt
  replace hm : _ =⋆ Word x14 (S + 0x258#64) ⋆ (Word x15 (S + 0x260#64) ⋆ (Owned 8 (S + 0x250#64) ⋆ (Owned 8 (S + 0x248#64) ⋆ (Owned 8 (S + 0x240#64) ⋆ (Owned 8 (S + 0x238#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))))))) := hm
  obtain ⟨bs3, hb3, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x250#64) ⋆ (Word x14 (S + 0x258#64) ⋆ (Word x15 (S + 0x260#64) ⋆ (Owned 8 (S + 0x248#64) ⋆ (Owned 8 (S + 0x240#64) ⋆ (Owned 8 (S + 0x238#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))))))) hm (by ac_rfl))
  have h3 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb3⟩ (x13).toInt
  replace hm : _ =⋆ Word x13 (S + 0x250#64) ⋆ (Word x14 (S + 0x258#64) ⋆ (Word x15 (S + 0x260#64) ⋆ (Owned 8 (S + 0x248#64) ⋆ (Owned 8 (S + 0x240#64) ⋆ (Owned 8 (S + 0x238#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))))))) := hm
  obtain ⟨bs4, hb4, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x248#64) ⋆ (Word x13 (S + 0x250#64) ⋆ (Word x14 (S + 0x258#64) ⋆ (Word x15 (S + 0x260#64) ⋆ (Owned 8 (S + 0x240#64) ⋆ (Owned 8 (S + 0x238#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))))))) hm (by ac_rfl))
  have h4 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb4⟩ (x12).toInt
  replace hm : _ =⋆ Word x12 (S + 0x248#64) ⋆ (Word x13 (S + 0x250#64) ⋆ (Word x14 (S + 0x258#64) ⋆ (Word x15 (S + 0x260#64) ⋆ (Owned 8 (S + 0x240#64) ⋆ (Owned 8 (S + 0x238#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))))))) := hm
  obtain ⟨bs5, hb5, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x240#64) ⋆ (Word x12 (S + 0x248#64) ⋆ (Word x13 (S + 0x250#64) ⋆ (Word x14 (S + 0x258#64) ⋆ (Word x15 (S + 0x260#64) ⋆ (Owned 8 (S + 0x238#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))))))) hm (by ac_rfl))
  have h5 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb5⟩ (bp).toInt
  replace hm : _ =⋆ Word bp (S + 0x240#64) ⋆ (Word x12 (S + 0x248#64) ⋆ (Word x13 (S + 0x250#64) ⋆ (Word x14 (S + 0x258#64) ⋆ (Word x15 (S + 0x260#64) ⋆ (Owned 8 (S + 0x238#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))))))) := hm
  obtain ⟨bs6, hb6, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x238#64) ⋆ (Word bp (S + 0x240#64) ⋆ (Word x12 (S + 0x248#64) ⋆ (Word x13 (S + 0x250#64) ⋆ (Word x14 (S + 0x258#64) ⋆ (Word x15 (S + 0x260#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))))))) hm (by ac_rfl))
  have h6 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb6⟩ (b).toInt
  replace hm : _ =⋆ Word b (S + 0x238#64) ⋆ (Word bp (S + 0x240#64) ⋆ (Word x12 (S + 0x248#64) ⋆ (Word x13 (S + 0x250#64) ⋆ (Word x14 (S + 0x258#64) ⋆ (Word x15 (S + 0x260#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))))))) := hm
  obtain ⟨bs7, hb7, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Word b (S + 0x238#64) ⋆ (Word bp (S + 0x240#64) ⋆ (Word x12 (S + 0x248#64) ⋆ (Word x13 (S + 0x250#64) ⋆ (Word x14 (S + 0x258#64) ⋆ (Word x15 (S + 0x260#64) ⋆ (M)))))))) hm (by ac_rfl))
  have h7 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb7⟩ ((pcAt (Headers (Helpers (Put ext))) 949).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers (Helpers (Put ext))) 949).toBitVec) (S - 8#64) ⋆ (Word b (S + 0x238#64) ⋆ (Word bp (S + 0x240#64) ⋆ (Word x12 (S + 0x248#64) ⋆ (Word x13 (S + 0x250#64) ⋆ (Word x14 (S + 0x258#64) ⋆ (Word x15 (S + 0x260#64) ⋆ (M))))))) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hs, wrap, rt, wsteps]; exact h1
  case h_len => exact hb1
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hs, wrap, rt, wsteps]; exact h2
  case h_len => exact hb2
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hs, wrap, rt, wsteps]; exact h3
  case h_len => exact hb3
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hs, wrap, rt, wsteps]; exact h4
  case h_len => exact hb4
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hs, wrap, rt, wsteps]; exact h5
  case h_len => exact hb5
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hs, wrap, rt, wsteps]; exact h6
  case h_len => exact hb6
  kstep 7
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hs, wrap, rt, wsteps]; exact h7
  case h_len => exact hb7
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [hs, wrap, rt, wsteps]; done) | (simpa (config := { zetaDelta := true }) [hs, wrap, rt, wsteps] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [hs, wrap, rt, wsteps]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [hs, wrap, rt, wsteps]; omega) | (simp (config := { zetaDelta := true }) [hs, wrap, rt, wsteps]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

set_option maxRecDepth 8000 in
theorem pt_949 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put ext)))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp t.regs.rax.toBitVec x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = b →
      u.regs.rsi.toBitVec = x13 →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers (Helpers (Put ext))) 953).toBitVec) (S - 8#64) ⋆ (M)) →
      Runs (Headers (Helpers (Put ext))) u (pcAt (Headers (Helpers (Put ext))) 870) post) :
    Runs (Headers (Helpers (Put ext))) t (pcAt (Headers (Helpers (Put ext))) 949) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Headers (Helpers (Put ext))) 953).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers (Helpers (Put ext))) 953).toBitVec) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 4
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

set_option maxRecDepth 8000 in
theorem pt_953 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put ext)))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 t.regs.rax.toBitVec x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = b →
      u.regs.rsi.toBitVec = bp →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers (Helpers (Put ext))) 957).toBitVec) (S - 8#64) ⋆ (M)) →
      Runs (Headers (Helpers (Put ext))) u (pcAt (Headers (Helpers (Put ext))) 870) post) :
    Runs (Headers (Helpers (Put ext))) t (pcAt (Headers (Helpers (Put ext))) 953) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Headers (Helpers (Put ext))) 957).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers (Helpers (Put ext))) 957).toBitVec) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 4
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

set_option maxRecDepth 8000 in
theorem pt_957 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put ext)))] (t : MachineData)
    (S b bp x12 x13 x14 x15 v0x270 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Word v0x270 (S + 0x270#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))
    (hk : ∀ u : MachineData, CS u b t.regs.rax.toBitVec x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = b →
      u.regs.rsi.toBitVec = v0x270 →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers (Helpers (Put ext))) 961).toBitVec) (S - 8#64) ⋆ (Word v0x270 (S + 0x270#64) ⋆ (M))) →
      Runs (Headers (Helpers (Put ext))) u (pcAt (Headers (Helpers (Put ext))) 808) post) :
    Runs (Headers (Helpers (Put ext))) t (pcAt (Headers (Helpers (Put ext))) 957) post := by
  have h1 := mem_perm (Q := Word v0x270 (S + 0x270#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))) hm (by ac_rfl)
  obtain ⟨bs2, hb2, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Word v0x270 (S + 0x270#64) ⋆ (M))) hm (by ac_rfl))
  have h2 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb2⟩ ((pcAt (Headers (Helpers (Put ext))) 961).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers (Helpers (Put ext))) 961).toBitVec) (S - 8#64) ⋆ (Word v0x270 (S + 0x270#64) ⋆ (M)) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h1
  case h_len => exact Int.toBytes_length 8 _
  kstep 2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem pt_961 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put ext)))] (t : MachineData)
    (S b bp x12 x13 x14 x15 vb vvb___0x720 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Word vb b ⋆ (Word vvb___0x720 (vb + 0x720#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 t.regs.rax.toBitVec x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = vb →
      u.regs.rdi.toBitVec = b →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers (Helpers (Put ext))) 965).toBitVec) (S - 8#64) ⋆ (Word vb b ⋆ (Word vvb___0x720 (vb + 0x720#64) ⋆ (M)))) →
      Runs (Headers (Helpers (Put ext))) u (Int64.ofBitVec vvb___0x720) post) :
    Runs (Headers (Helpers (Put ext))) t (pcAt (Headers (Helpers (Put ext))) 961) post := by
  have h1 := mem_perm (Q := Word vb b ⋆ (Word vvb___0x720 (vb + 0x720#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))) hm (by ac_rfl)
  have h2 := mem_perm (Q := Word vvb___0x720 (vb + 0x720#64) ⋆ (Word vb b ⋆ (Owned 8 (S - 8#64) ⋆ (M)))) hm (by ac_rfl)
  obtain ⟨bs3, hb3, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Word vb b ⋆ (Word vvb___0x720 (vb + 0x720#64) ⋆ (M)))) hm (by ac_rfl))
  have h3 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb3⟩ ((pcAt (Headers (Helpers (Put ext))) 965).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers (Helpers (Put ext))) 965).toBitVec) (S - 8#64) ⋆ (Word vb b ⋆ (Word vvb___0x720 (vb + 0x720#64) ⋆ (M))) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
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

theorem pt_965 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put ext)))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S + 0x8#64) ⋆ (M))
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
      (u.dmem =⋆ Word 0x0#64 (S + 0x8#64) ⋆ (M)) →
      if t.regs.rax.toBitVec.setWidth 8 = 0#8 then Runs (Headers (Helpers (Put ext))) u (pcAt (Headers (Helpers (Put ext))) 987) post else Runs (Headers (Helpers (Put ext))) u (pcAt (Headers (Helpers (Put ext))) 968) post) :
    Runs (Headers (Helpers (Put ext))) t (pcAt (Headers (Helpers (Put ext))) 965) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ (0x0#64).toInt
  replace hm : _ =⋆ Word 0x0#64 (S + 0x8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h1
  case h_len => exact hb1
  kstep 2
  tactic =>
  have hr : BitVec.ofNat 8 t.regs.rax.toNat = t.regs.rax.toBitVec.setWidth 8 := by
    apply BitVec.eq_of_toNat_eq; simp
  refine all_ite (fun hc => ?_) (fun hc => ?_)
  · simp (config := { zetaDelta := true }) [hr] at hc
    refine (ite_eq_left (by simpa [hr] using hc)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)
  · simp (config := { zetaDelta := true }) [hr] at hc
    refine (ite_eq_right (by simpa [hr] using hc)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem pt_968 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put ext)))] (t : MachineData)
    (S b bp x12 x13 x14 x15 v0x8 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Word v0x8 (S + 0x8#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = v0x8 →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers (Helpers (Put ext))) 971).toBitVec) (S - 8#64) ⋆ (Word v0x8 (S + 0x8#64) ⋆ (M))) →
      Runs (Headers (Helpers (Put ext))) u (entry (Headers (Helpers (Put ext))) "free") post) :
    Runs (Headers (Helpers (Put ext))) t (pcAt (Headers (Helpers (Put ext))) 968) post := by
  have h1 := mem_perm (Q := Word v0x8 (S + 0x8#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))) hm (by ac_rfl)
  obtain ⟨bs2, hb2, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Word v0x8 (S + 0x8#64) ⋆ (M))) hm (by ac_rfl))
  have h2 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb2⟩ ((pcAt (Headers (Helpers (Put ext))) 971).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers (Helpers (Put ext))) 971).toBitVec) (S - 8#64) ⋆ (Word v0x8 (S + 0x8#64) ⋆ (M)) := hm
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

theorem pt_971 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put ext)))] (t : MachineData)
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
      (u.dmem =⋆ Word ((pcAt (Headers (Helpers (Put ext))) 973).toBitVec) (S - 8#64) ⋆ (M)) →
      Runs (Headers (Helpers (Put ext))) u (entry (Headers (Helpers (Put ext))) "free") post) :
    Runs (Headers (Helpers (Put ext))) t (pcAt (Headers (Helpers (Put ext))) 971) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Headers (Helpers (Put ext))) 973).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers (Helpers (Put ext))) 973).toBitVec) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem pt_973 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put ext)))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = x13 →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers (Helpers (Put ext))) 975).toBitVec) (S - 8#64) ⋆ (M)) →
      Runs (Headers (Helpers (Put ext))) u (entry (Headers (Helpers (Put ext))) "free") post) :
    Runs (Headers (Helpers (Put ext))) t (pcAt (Headers (Helpers (Put ext))) 973) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Headers (Helpers (Put ext))) 975).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers (Helpers (Put ext))) 975).toBitVec) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem pt_975 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put ext)))] (t : MachineData)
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
      (u.dmem =⋆ Word ((pcAt (Headers (Helpers (Put ext))) 977).toBitVec) (S - 8#64) ⋆ (M)) →
      Runs (Headers (Helpers (Put ext))) u (entry (Headers (Helpers (Put ext))) "free") post) :
    Runs (Headers (Helpers (Put ext))) t (pcAt (Headers (Helpers (Put ext))) 975) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Headers (Helpers (Put ext))) 977).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers (Helpers (Put ext))) 977).toBitVec) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem pt_977 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put ext)))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = x14 →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers (Helpers (Put ext))) 979).toBitVec) (S - 8#64) ⋆ (M)) →
      Runs (Headers (Helpers (Put ext))) u (entry (Headers (Helpers (Put ext))) "free") post) :
    Runs (Headers (Helpers (Put ext))) t (pcAt (Headers (Helpers (Put ext))) 977) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Headers (Helpers (Put ext))) 979).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers (Helpers (Put ext))) 979).toBitVec) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem pt_979 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put ext)))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (ra : Int64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S)
    (hm : t.dmem =⋆ Word b (S + 0x238#64) ⋆ (Word bp (S + 0x240#64) ⋆ (Word x12 (S + 0x248#64) ⋆ (Word x13 (S + 0x250#64) ⋆ (Word x14 (S + 0x258#64) ⋆ (Word x15 (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (M))))))))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 → u.df = t.df → u.regs.rsp.toBitVec = S + 0x270#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec → u.dmem = t.dmem → post ⟨u, ra⟩) :
    Runs (Headers (Helpers (Put ext))) t (pcAt (Headers (Helpers (Put ext))) 979) post := by
  have h0 := mem_perm (Q := Word b (S + 0x238#64) ⋆ (Word bp (S + 0x240#64) ⋆ (Word x12 (S + 0x248#64) ⋆ (Word x13 (S + 0x250#64) ⋆ (Word x14 (S + 0x258#64) ⋆ (Word x15 (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (M)))))))) hm (by ac_rfl)
  have h1 := mem_perm (Q := Word bp (S + 0x240#64) ⋆ (Word b (S + 0x238#64) ⋆ (Word x12 (S + 0x248#64) ⋆ (Word x13 (S + 0x250#64) ⋆ (Word x14 (S + 0x258#64) ⋆ (Word x15 (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (M)))))))) hm (by ac_rfl)
  have h2 := mem_perm (Q := Word x12 (S + 0x248#64) ⋆ (Word b (S + 0x238#64) ⋆ (Word bp (S + 0x240#64) ⋆ (Word x13 (S + 0x250#64) ⋆ (Word x14 (S + 0x258#64) ⋆ (Word x15 (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (M)))))))) hm (by ac_rfl)
  have h3 := mem_perm (Q := Word x13 (S + 0x250#64) ⋆ (Word b (S + 0x238#64) ⋆ (Word bp (S + 0x240#64) ⋆ (Word x12 (S + 0x248#64) ⋆ (Word x14 (S + 0x258#64) ⋆ (Word x15 (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (M)))))))) hm (by ac_rfl)
  have h4 := mem_perm (Q := Word x14 (S + 0x258#64) ⋆ (Word b (S + 0x238#64) ⋆ (Word bp (S + 0x240#64) ⋆ (Word x12 (S + 0x248#64) ⋆ (Word x13 (S + 0x250#64) ⋆ (Word x15 (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (M)))))))) hm (by ac_rfl)
  have h5 := mem_perm (Q := Word x15 (S + 0x260#64) ⋆ (Word b (S + 0x238#64) ⋆ (Word bp (S + 0x240#64) ⋆ (Word x12 (S + 0x248#64) ⋆ (Word x13 (S + 0x250#64) ⋆ (Word x14 (S + 0x258#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (M)))))))) hm (by ac_rfl)
  have h6 := mem_perm (Q := Word ra.toBitVec (S + 0x268#64) ⋆ (Word b (S + 0x238#64) ⋆ (Word bp (S + 0x240#64) ⋆ (Word x12 (S + 0x248#64) ⋆ (Word x13 (S + 0x250#64) ⋆ (Word x14 (S + 0x258#64) ⋆ (Word x15 (S + 0x260#64) ⋆ (M)))))))) hm (by ac_rfl)
  subst hs
  sym =>
  kstep 2
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wsteps, wrap, rt]; exact h0
  case h_len => exact Int.toBytes_length 8 _
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wsteps, wrap, rt]; exact h1
  case h_len => exact Int.toBytes_length 8 _
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wsteps, wrap, rt]; exact h2
  case h_len => exact Int.toBytes_length 8 _
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wsteps, wrap, rt]; exact h3
  case h_len => exact Int.toBytes_length 8 _
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wsteps, wrap, rt]; exact h4
  case h_len => exact Int.toBytes_length 8 _
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wsteps, wrap, rt]; exact h5
  case h_len => exact Int.toBytes_length 8 _
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wsteps, wrap, rt]; exact h6
  case h_len => exact Int.toBytes_length 8 _
  kstep 0
  tactic =>
  rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl ra.toBitVec, Int64.ofBitVec_toBitVec]
  refine .done _ (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ rfl)
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wsteps, wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wsteps, wrap, rt]; done) | (simp (config := { zetaDelta := true }) [wsteps, wrap, rt]; bv_omega)

set_option maxRecDepth 8000 in
theorem pt_987 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put ext)))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = x12 →
      u.regs.rsi.toBitVec = x13 →
      u.regs.rdx.toBitVec = bp →
      u.regs.rcx.toBitVec = x14 →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers (Helpers (Put ext))) 993).toBitVec) (S - 8#64) ⋆ (M)) →
      Runs (Headers (Helpers (Put ext))) u (pcAt (Headers (Helpers (Put ext))) 186) post) :
    Runs (Headers (Helpers (Put ext))) t (pcAt (Headers (Helpers (Put ext))) 987) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Headers (Helpers (Put ext))) 993).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers (Helpers (Put ext))) 993).toBitVec) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 5
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

set_option maxRecDepth 8000 in
theorem pt_993 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put ext)))] (t : MachineData)
    (S b bp x12 x13 x14 x15 vb vvb___0x730 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S + 0x8#64) ⋆ (Word vb b ⋆ (Owned 8 (S + 0x10#64) ⋆ (Word vvb___0x730 (vb + 0x730#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))))))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = vb →
      u.regs.rdi.toBitVec = b →
      u.regs.rsi.toBitVec = x15 →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers (Helpers (Put ext))) 999).toBitVec) (S - 8#64) ⋆ (Word x15 (S + 0x10#64) ⋆ (Word t.regs.rax.toBitVec (S + 0x8#64) ⋆ (Word vb b ⋆ (Word vvb___0x730 (vb + 0x730#64) ⋆ (M)))))) →
      Runs (Headers (Helpers (Put ext))) u (Int64.ofBitVec vvb___0x730) post) :
    Runs (Headers (Helpers (Put ext))) t (pcAt (Headers (Helpers (Put ext))) 993) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x8#64) ⋆ (Word vb b ⋆ (Owned 8 (S + 0x10#64) ⋆ (Word vvb___0x730 (vb + 0x730#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))))) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ (t.regs.rax.toBitVec).toInt
  replace hm : _ =⋆ Word t.regs.rax.toBitVec (S + 0x8#64) ⋆ (Word vb b ⋆ (Owned 8 (S + 0x10#64) ⋆ (Word vvb___0x730 (vb + 0x730#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))))) := hm
  have h2 := mem_perm (Q := Word vb b ⋆ (Word t.regs.rax.toBitVec (S + 0x8#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Word vvb___0x730 (vb + 0x730#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))))) hm (by ac_rfl)
  obtain ⟨bs3, hb3, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x10#64) ⋆ (Word t.regs.rax.toBitVec (S + 0x8#64) ⋆ (Word vb b ⋆ (Word vvb___0x730 (vb + 0x730#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))))) hm (by ac_rfl))
  have h3 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb3⟩ (x15).toInt
  replace hm : _ =⋆ Word x15 (S + 0x10#64) ⋆ (Word t.regs.rax.toBitVec (S + 0x8#64) ⋆ (Word vb b ⋆ (Word vvb___0x730 (vb + 0x730#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))))) := hm
  have h4 := mem_perm (Q := Word vvb___0x730 (vb + 0x730#64) ⋆ (Word x15 (S + 0x10#64) ⋆ (Word t.regs.rax.toBitVec (S + 0x8#64) ⋆ (Word vb b ⋆ (Owned 8 (S - 8#64) ⋆ (M)))))) hm (by ac_rfl)
  obtain ⟨bs5, hb5, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Word x15 (S + 0x10#64) ⋆ (Word t.regs.rax.toBitVec (S + 0x8#64) ⋆ (Word vb b ⋆ (Word vvb___0x730 (vb + 0x730#64) ⋆ (M)))))) hm (by ac_rfl))
  have h5 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb5⟩ ((pcAt (Headers (Helpers (Put ext))) 999).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers (Helpers (Put ext))) 999).toBitVec) (S - 8#64) ⋆ (Word x15 (S + 0x10#64) ⋆ (Word t.regs.rax.toBitVec (S + 0x8#64) ⋆ (Word vb b ⋆ (Word vvb___0x730 (vb + 0x730#64) ⋆ (M))))) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h1
  case h_len => exact hb1
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h2
  case h_len => exact Int.toBytes_length 8 _
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h3
  case h_len => exact hb3
  kstep 3
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h4
  case h_len => exact Int.toBytes_length 8 _
  kstep 0
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h5
  case h_len => exact hb5
  kstep 0
  tactic =>
  rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl vvb___0x730]
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem pt_999 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put ext)))] (t : MachineData)
    (S b bp x12 x13 x14 x15 vb v0x10 vvb___0x738 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Word vb b ⋆ (Word v0x10 (S + 0x10#64) ⋆ (Word vvb___0x738 (vb + 0x738#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 t.regs.rax.toBitVec →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = vb →
      u.regs.rdi.toBitVec = b →
      u.regs.rsi.toBitVec = v0x10 →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers (Helpers (Put ext))) 1004).toBitVec) (S - 8#64) ⋆ (Word vb b ⋆ (Word v0x10 (S + 0x10#64) ⋆ (Word vvb___0x738 (vb + 0x738#64) ⋆ (M))))) →
      Runs (Headers (Helpers (Put ext))) u (Int64.ofBitVec vvb___0x738) post) :
    Runs (Headers (Helpers (Put ext))) t (pcAt (Headers (Helpers (Put ext))) 999) post := by
  have h1 := mem_perm (Q := Word vb b ⋆ (Word v0x10 (S + 0x10#64) ⋆ (Word vvb___0x738 (vb + 0x738#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))))) hm (by ac_rfl)
  have h2 := mem_perm (Q := Word v0x10 (S + 0x10#64) ⋆ (Word vb b ⋆ (Word vvb___0x738 (vb + 0x738#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))))) hm (by ac_rfl)
  have h3 := mem_perm (Q := Word vvb___0x738 (vb + 0x738#64) ⋆ (Word vb b ⋆ (Word v0x10 (S + 0x10#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))))) hm (by ac_rfl)
  obtain ⟨bs4, hb4, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Word vb b ⋆ (Word v0x10 (S + 0x10#64) ⋆ (Word vvb___0x738 (vb + 0x738#64) ⋆ (M))))) hm (by ac_rfl))
  have h4 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb4⟩ ((pcAt (Headers (Helpers (Put ext))) 1004).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers (Helpers (Put ext))) 1004).toBitVec) (S - 8#64) ⋆ (Word vb b ⋆ (Word v0x10 (S + 0x10#64) ⋆ (Word vvb___0x738 (vb + 0x738#64) ⋆ (M)))) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h1
  case h_len => exact Int.toBytes_length 8 _
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h2
  case h_len => exact Int.toBytes_length 8 _
  kstep 2
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h3
  case h_len => exact Int.toBytes_length 8 _
  kstep 0
  kstep 0
  tactic =>
  rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl vvb___0x738]
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem pt_1004 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put ext)))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S + 0x10#64) ⋆ (M))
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
      (u.dmem =⋆ Word t.regs.rax.toBitVec (S + 0x10#64) ⋆ (M)) →
      if x15 = 0#64 then Runs (Headers (Helpers (Put ext))) u (pcAt (Headers (Helpers (Put ext))) 1072) post else Runs (Headers (Helpers (Put ext))) u (pcAt (Headers (Helpers (Put ext))) 1007) post) :
    Runs (Headers (Helpers (Put ext))) t (pcAt (Headers (Helpers (Put ext))) 1004) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x10#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ (t.regs.rax.toBitVec).toInt
  replace hm : _ =⋆ Word t.regs.rax.toBitVec (S + 0x10#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h1
  case h_len => exact hb1
  kstep 2
  tactic =>
  refine all_ite (fun hc => ?_) (fun hc => ?_)
  · simp (config := { zetaDelta := true }) [wrap, rt] at hc
    refine (ite_eq_left (by simpa using hc)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)
  · simp (config := { zetaDelta := true }) [wrap, rt] at hc
    refine (ite_eq_right (by simpa using hc)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem pt_1007 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put ext)))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S + 0x1e0#64) ⋆ (Owned 8 (S + 0x1e8#64) ⋆ (Owned 8 (S + 0x1f0#64) ⋆ (Owned 8 (S + 0x1f8#64) ⋆ (M)))))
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
      (u.dmem =⋆ Word 0x0#64 (S + 0x1f8#64) ⋆ (Word 0x0#64 (S + 0x1f0#64) ⋆ (Word 0x0#64 (S + 0x1e8#64) ⋆ (Word 0x0#64 (S + 0x1e0#64) ⋆ (M))))) →
      Runs (Headers (Helpers (Put ext))) u (pcAt (Headers (Helpers (Put ext))) 1011) post) :
    Runs (Headers (Helpers (Put ext))) t (pcAt (Headers (Helpers (Put ext))) 1007) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x1e0#64) ⋆ (Owned 8 (S + 0x1e8#64) ⋆ (Owned 8 (S + 0x1f0#64) ⋆ (Owned 8 (S + 0x1f8#64) ⋆ (M))))) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ (0x0#64).toInt
  replace hm : _ =⋆ Word 0x0#64 (S + 0x1e0#64) ⋆ (Owned 8 (S + 0x1e8#64) ⋆ (Owned 8 (S + 0x1f0#64) ⋆ (Owned 8 (S + 0x1f8#64) ⋆ (M)))) := hm
  obtain ⟨bs2, hb2, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x1e8#64) ⋆ (Word 0x0#64 (S + 0x1e0#64) ⋆ (Owned 8 (S + 0x1f0#64) ⋆ (Owned 8 (S + 0x1f8#64) ⋆ (M))))) hm (by ac_rfl))
  have h2 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb2⟩ (0x0#64).toInt
  replace hm : _ =⋆ Word 0x0#64 (S + 0x1e8#64) ⋆ (Word 0x0#64 (S + 0x1e0#64) ⋆ (Owned 8 (S + 0x1f0#64) ⋆ (Owned 8 (S + 0x1f8#64) ⋆ (M)))) := hm
  obtain ⟨bs3, hb3, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x1f0#64) ⋆ (Word 0x0#64 (S + 0x1e8#64) ⋆ (Word 0x0#64 (S + 0x1e0#64) ⋆ (Owned 8 (S + 0x1f8#64) ⋆ (M))))) hm (by ac_rfl))
  have h3 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb3⟩ (0x0#64).toInt
  replace hm : _ =⋆ Word 0x0#64 (S + 0x1f0#64) ⋆ (Word 0x0#64 (S + 0x1e8#64) ⋆ (Word 0x0#64 (S + 0x1e0#64) ⋆ (Owned 8 (S + 0x1f8#64) ⋆ (M)))) := hm
  obtain ⟨bs4, hb4, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x1f8#64) ⋆ (Word 0x0#64 (S + 0x1f0#64) ⋆ (Word 0x0#64 (S + 0x1e8#64) ⋆ (Word 0x0#64 (S + 0x1e0#64) ⋆ (M))))) hm (by ac_rfl))
  have h4 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb4⟩ (0x0#64).toInt
  replace hm : _ =⋆ Word 0x0#64 (S + 0x1f8#64) ⋆ (Word 0x0#64 (S + 0x1f0#64) ⋆ (Word 0x0#64 (S + 0x1e8#64) ⋆ (Word 0x0#64 (S + 0x1e0#64) ⋆ (M)))) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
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
  case h_len => exact hb4
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem pt_1011 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put ext)))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Owned 8 (S + 0x210#64) ⋆ (Owned 8 (S + 0x218#64) ⋆ (M)))))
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
      (u.dmem =⋆ Word 0x0#64 (S + 0x218#64) ⋆ (Word 0x0#64 (S + 0x210#64) ⋆ (Word 0x0#64 (S + 0x208#64) ⋆ (Word 0x0#64 (S + 0x200#64) ⋆ (M))))) →
      Runs (Headers (Helpers (Put ext))) u (pcAt (Headers (Helpers (Put ext))) 1015) post) :
    Runs (Headers (Helpers (Put ext))) t (pcAt (Headers (Helpers (Put ext))) 1011) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Owned 8 (S + 0x210#64) ⋆ (Owned 8 (S + 0x218#64) ⋆ (M))))) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ (0x0#64).toInt
  replace hm : _ =⋆ Word 0x0#64 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Owned 8 (S + 0x210#64) ⋆ (Owned 8 (S + 0x218#64) ⋆ (M)))) := hm
  obtain ⟨bs2, hb2, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x208#64) ⋆ (Word 0x0#64 (S + 0x200#64) ⋆ (Owned 8 (S + 0x210#64) ⋆ (Owned 8 (S + 0x218#64) ⋆ (M))))) hm (by ac_rfl))
  have h2 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb2⟩ (0x0#64).toInt
  replace hm : _ =⋆ Word 0x0#64 (S + 0x208#64) ⋆ (Word 0x0#64 (S + 0x200#64) ⋆ (Owned 8 (S + 0x210#64) ⋆ (Owned 8 (S + 0x218#64) ⋆ (M)))) := hm
  obtain ⟨bs3, hb3, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x210#64) ⋆ (Word 0x0#64 (S + 0x208#64) ⋆ (Word 0x0#64 (S + 0x200#64) ⋆ (Owned 8 (S + 0x218#64) ⋆ (M))))) hm (by ac_rfl))
  have h3 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb3⟩ (0x0#64).toInt
  replace hm : _ =⋆ Word 0x0#64 (S + 0x210#64) ⋆ (Word 0x0#64 (S + 0x208#64) ⋆ (Word 0x0#64 (S + 0x200#64) ⋆ (Owned 8 (S + 0x218#64) ⋆ (M)))) := hm
  obtain ⟨bs4, hb4, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x218#64) ⋆ (Word 0x0#64 (S + 0x210#64) ⋆ (Word 0x0#64 (S + 0x208#64) ⋆ (Word 0x0#64 (S + 0x200#64) ⋆ (M))))) hm (by ac_rfl))
  have h4 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb4⟩ (0x0#64).toInt
  replace hm : _ =⋆ Word 0x0#64 (S + 0x218#64) ⋆ (Word 0x0#64 (S + 0x210#64) ⋆ (Word 0x0#64 (S + 0x208#64) ⋆ (Word 0x0#64 (S + 0x200#64) ⋆ (M)))) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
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
  case h_len => exact hb4
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem pt_1015 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put ext)))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (c4 : BitVec 32) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 1 (S + 0x220#64) ⋆ (Eq ((Int.toBytes 4 c4.toInt).At (S + 0x10#64)) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = S + 0x30#64 →
      u.regs.rdi.toBitVec = S + 0x30#64 →
      u.regs.rsi.toBitVec = x15 →
      u.regs.rdx.toBitVec = c4.setWidth 64 →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers (Helpers (Put ext))) 1022).toBitVec) (S - 8#64) ⋆ (Word (S + 0x30#64) (S + 0x18#64) ⋆ (Eq ((Int.toBytes 1 (0x0#8).toInt).At (S + 0x220#64)) ⋆ (Eq ((Int.toBytes 4 c4.toInt).At (S + 0x10#64)) ⋆ (M))))) →
      Runs (Headers (Helpers (Put ext))) u (entry (Headers (Helpers (Put ext))) "Hacl_Hash_SHA2_hash_256") post) :
    Runs (Headers (Helpers (Put ext))) t (pcAt (Headers (Helpers (Put ext))) 1015) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 1 (S + 0x220#64) ⋆ (Eq ((Int.toBytes 4 c4.toInt).At (S + 0x10#64)) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))))) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 1 _ _ _ ⟨hm, hb1⟩ (0x0#8).toInt
  replace hm : _ =⋆ Eq ((Int.toBytes 1 (0x0#8).toInt).At (S + 0x220#64)) ⋆ (Eq ((Int.toBytes 4 c4.toInt).At (S + 0x10#64)) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))) := hm
  have h2 := mem_perm (Q := Eq ((Int.toBytes 4 c4.toInt).At (S + 0x10#64)) ⋆ (Eq ((Int.toBytes 1 (0x0#8).toInt).At (S + 0x220#64)) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))))) hm (by ac_rfl)
  obtain ⟨bs3, hb3, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x18#64) ⋆ (Eq ((Int.toBytes 1 (0x0#8).toInt).At (S + 0x220#64)) ⋆ (Eq ((Int.toBytes 4 c4.toInt).At (S + 0x10#64)) ⋆ (Owned 8 (S - 8#64) ⋆ (M))))) hm (by ac_rfl))
  have h3 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb3⟩ (S + 0x30#64).toInt
  replace hm : _ =⋆ Word (S + 0x30#64) (S + 0x18#64) ⋆ (Eq ((Int.toBytes 1 (0x0#8).toInt).At (S + 0x220#64)) ⋆ (Eq ((Int.toBytes 4 c4.toInt).At (S + 0x10#64)) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))) := hm
  obtain ⟨bs4, hb4, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Word (S + 0x30#64) (S + 0x18#64) ⋆ (Eq ((Int.toBytes 1 (0x0#8).toInt).At (S + 0x220#64)) ⋆ (Eq ((Int.toBytes 4 c4.toInt).At (S + 0x10#64)) ⋆ (M))))) hm (by ac_rfl))
  have h4 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb4⟩ ((pcAt (Headers (Helpers (Put ext))) 1022).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers (Helpers (Put ext))) 1022).toBitVec) (S - 8#64) ⋆ (Word (S + 0x30#64) (S + 0x18#64) ⋆ (Eq ((Int.toBytes 1 (0x0#8).toInt).At (S + 0x220#64)) ⋆ (Eq ((Int.toBytes 4 c4.toInt).At (S + 0x10#64)) ⋆ (M)))) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt, -BitVec.toInt_add, wrapu, BitVec.ofInt_ofBytes_toBytes 32 4 rfl]; exact h1
  case h_len => exact hb1
  kstep 2
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt, -BitVec.toInt_add, wrapu, BitVec.ofInt_ofBytes_toBytes 32 4 rfl]; exact h2
  case h_len => exact Int.toBytes_length 4 _
  kstep 2
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt, -BitVec.toInt_add, wrapu, BitVec.ofInt_ofBytes_toBytes 32 4 rfl]; exact h3
  case h_len => exact hb3
  kstep 2
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt, -BitVec.toInt_add, wrapu, BitVec.ofInt_ofBytes_toBytes 32 4 rfl]; exact h4
  case h_len => exact hb4
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt, -BitVec.toInt_add, wrapu, BitVec.ofInt_ofBytes_toBytes 32 4 rfl]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt, -BitVec.toInt_add, wrapu, BitVec.ofInt_ofBytes_toBytes 32 4 rfl] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt, -BitVec.toInt_add, wrapu, BitVec.ofInt_ofBytes_toBytes 32 4 rfl]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt, -BitVec.toInt_add, wrapu, BitVec.ofInt_ofBytes_toBytes 32 4 rfl]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt, -BitVec.toInt_add, wrapu, BitVec.ofInt_ofBytes_toBytes 32 4 rfl]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem pt_1022 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put ext)))] (t : MachineData)
    (S b bp x12 x13 x14 x15 v0x18 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Word v0x18 (S + 0x18#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = t.regs.rdi.toBitVec →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = S + 0x1e1#64 →
      u.regs.rcx.toBitVec = v0x18 →
      u.regs.r8.toBitVec = S + 0x50#64 →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word v0x18 (S + 0x18#64) ⋆ (M)) →
      Runs (Headers (Helpers (Put ext))) u (pcAt (Headers (Helpers (Put ext))) 1025) post) :
    Runs (Headers (Helpers (Put ext))) t (pcAt (Headers (Helpers (Put ext))) 1022) post := by
  have h1 := mem_perm (Q := Word v0x18 (S + 0x18#64) ⋆ (M)) hm (by ac_rfl)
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

theorem pt_1025 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put ext)))] (t : MachineData)
    (post : MachineState → Prop)
    (hk : ∀ u : MachineData, (∀ b bp x12 x13 x14 x15, CS t b bp x12 x13 x14 x15 → CS u b bp x12 x13 x14 x15) → u.df = t.df →
      u.regs.rsp = t.regs.rsp → u.regs.rax = t.regs.rax → u.regs.rsi = t.regs.rsi → u.regs.rdx = t.regs.rdx → u.regs.rcx = t.regs.rcx → u.regs.r8 = t.regs.r8 → u.regs.r9 = t.regs.r9 →
      u.regs.rdi.toBitVec = (pcAt (Headers (Helpers (Put ext))) 1026).toBitVec + 0x51b4#64 → u.dmem = t.dmem → Runs (Headers (Helpers (Put ext))) u (pcAt (Headers (Helpers (Put ext))) 1026) post) :
    Runs (Headers (Helpers (Put ext))) t (pcAt (Headers (Helpers (Put ext))) 1025) post := by
  sym =>
  kstep 1
  tactic =>
  refine put_rdi (t := t) fun v g1 g2 g3 krax krsi krdx krcx kr8 kr9 g4 g5 => hk v g1 g2 g3 krax krsi krdx krcx kr8 kr9 ?_ g5
  rw [g4]
  simp; try bv_omega

/-- What the hex loop leaves alone. -/
structure Lp (t u : MachineData) : Prop where
  rbx : u.regs.rbx = t.regs.rbx
  rbp : u.regs.rbp = t.regs.rbp
  rsp : u.regs.rsp = t.regs.rsp
  rdi : u.regs.rdi = t.regs.rdi
  r8 : u.regs.r8 = t.regs.r8
  r12 : u.regs.r12 = t.regs.r12
  r13 : u.regs.r13 = t.regs.r13
  r14 : u.regs.r14 = t.regs.r14
  r15 : u.regs.r15 = t.regs.r15
  df : u.df = t.df

theorem Lp.trans {t u v : MachineData} (a : Lp t u) (b : Lp u v) : Lp t v :=
  ⟨b.rbx.trans a.rbx, b.rbp.trans a.rbp, b.rsp.trans a.rsp, b.rdi.trans a.rdi, b.r8.trans a.r8,
    b.r12.trans a.r12, b.r13.trans a.r13, b.r14.trans a.r14, b.r15.trans a.r15, b.df.trans a.df⟩


theorem pt_1026 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put ext)))] (t : MachineData) (post : MachineState → Prop) (c : UInt8) (R : Mem 64 → Prop)
    (hm : t.dmem =⋆ Eq ([c].At t.regs.rcx.toBitVec) ⋆ R)
    (h : ∀ u, Lp t u → u.dmem = t.dmem → u.regs.rcx = t.regs.rcx → u.regs.rdx = t.regs.rdx → u.regs.rax.toBitVec = c.toBitVec.setWidth 64 →
      u.regs.rsi.toBitVec = (c >>> 4).toBitVec.setWidth 64 → Runs (Headers (Helpers (Put ext))) u (pcAt (Headers (Helpers (Put ext))) 1031) post) :
    Runs (Headers (Helpers (Put ext))) t (pcAt (Headers (Helpers (Put ext))) 1026) post := by
  have hz : BitVec.ofInt 8 (Int.ofBytes [c]) = c.toBitVec := by
    have := c.toNat_lt
    apply BitVec.eq_of_toNat_eq; simp [Int.ofBytes]; try omega
  have hv : (Int.ofBytes [c]) = (c.toBitVec.toNat : Int) := by simp [Int.ofBytes]
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) []; exact hm
  case h_len => exact rfl
  kstep 3
  tactic =>
  refine h _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl ?_ ?_
  all_goals
    simp (config := { zetaDelta := true }) [hz, hv, -UInt8.toNat_toBitVec]
    try (generalize c.toBitVec = x; revert x; decide +kernel)

theorem pt_1031 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put ext)))] (t : MachineData) (post : MachineState → Prop) (c : UInt8) (R : Mem 64 → Prop)
    (hm : t.dmem =⋆ Eq ([c].At (t.regs.rdi.toBitVec + t.regs.rsi.toBitVec)) ⋆ (Owned 1 (t.regs.rdx.toBitVec - 1#64) ⋆ R))
    (h : ∀ u, Lp t u → u.regs.rcx = t.regs.rcx → u.regs.rdx = t.regs.rdx → u.regs.rax = t.regs.rax →
      (u.dmem =⋆ Eq ([c].At (t.regs.rdx.toBitVec - 1#64)) ⋆ (Eq ([c].At (t.regs.rdi.toBitVec + t.regs.rsi.toBitVec)) ⋆ R)) → Runs (Headers (Helpers (Put ext))) u (pcAt (Headers (Helpers (Put ext))) 1033) post) :
    Runs (Headers (Helpers (Put ext))) t (pcAt (Headers (Helpers (Put ext))) 1031) post := by
  have h1 := hm
  obtain ⟨b, hb, hm⟩ := Owned.elim (mem_perm (Q := Owned 1 (t.regs.rdx.toBitVec - 1#64) ⋆ (Eq ([c].At (t.regs.rdi.toBitVec + t.regs.rsi.toBitVec)) ⋆ R)) hm (by ac_rfl))
  have hst := Mem.storeInt_sep _ 1 _ _ _ ⟨hm, hb⟩ (c.toBitVec).toInt
  rw [byte_toBytes] at hst
  have hz : BitVec.ofInt 8 (Int.ofBytes [c]) = c.toBitVec := by
    have := c.toNat_lt
    apply BitVec.eq_of_toNat_eq; simp [Int.ofBytes]; try omega
  have hv : (Int.ofBytes [c]) = (c.toBitVec.toNat : Int) := by simp [Int.ofBytes]
  have m1 : t.regs.rdx.toBitVec + 18446744073709551615#64 = t.regs.rdx.toBitVec - 1#64 := by bv_omega
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) []; exact h1
  case h_len => exact rfl
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, m1]; exact hm
  case h_len => exact hb
  kstep 0
  tactic =>
  refine h _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl ?_
  simp (config := { zetaDelta := true }) [hz, wrap, m1]
  exact hst

theorem pt_1033 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put ext)))] (t : MachineData) (post : MachineState → Prop) (e : UInt8) (c : UInt8) (R : Mem 64 → Prop)
    (hax : t.regs.rax.toBitVec = e.toBitVec.setWidth 64)
    (hm : t.dmem =⋆ Eq ([c].At (t.regs.rdi.toBitVec + (e &&& 0xF).toBitVec.setWidth 64)) ⋆ (Owned 1 (t.regs.rdx.toBitVec) ⋆ R))
    (h : ∀ u, Lp t u → u.regs.rcx = t.regs.rcx → u.regs.rdx = t.regs.rdx → 
      (u.dmem =⋆ Eq ([c].At (t.regs.rdx.toBitVec)) ⋆ (Eq ([c].At (t.regs.rdi.toBitVec + (e &&& 0xF).toBitVec.setWidth 64)) ⋆ R)) → Runs (Headers (Helpers (Put ext))) u (pcAt (Headers (Helpers (Put ext))) 1036) post) :
    Runs (Headers (Helpers (Put ext))) t (pcAt (Headers (Helpers (Put ext))) 1033) post := by
  have h1 := hm
  obtain ⟨b, hb, hm⟩ := Owned.elim (mem_perm (Q := Owned 1 (t.regs.rdx.toBitVec) ⋆ (Eq ([c].At (t.regs.rdi.toBitVec + (e &&& 0xF).toBitVec.setWidth 64)) ⋆ R)) hm (by ac_rfl))
  have hst := Mem.storeInt_sep _ 1 _ _ _ ⟨hm, hb⟩ (c.toBitVec).toInt
  rw [byte_toBytes] at hst
  have hz : BitVec.ofInt 8 (Int.ofBytes [c]) = c.toBitVec := by
    have := c.toNat_lt
    apply BitVec.eq_of_toNat_eq; simp [Int.ofBytes]; try omega
  have hv : (Int.ofBytes [c]) = (c.toBitVec.toNat : Int) := by simp [Int.ofBytes]
  have hn : BitVec.ofInt 64 ((↑(t.regs.rax.toNat % 4294967296 % 18446744073709551616 &&& 15) : Int).bmod 18446744073709551616) =
      (e &&& 0xF).toBitVec.setWidth 64 := by
    rw [show t.regs.rax.toNat = t.regs.rax.toBitVec.toNat from rfl, hax]
    show _ = (e.toBitVec &&& 0xF#8).setWidth 64
    generalize e.toBitVec = x; revert x; decide +kernel
  sym =>
  kstep 2
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hn]; exact h1
  case h_len => exact rfl
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap]; exact hm
  case h_len => exact hb
  kstep 0
  tactic =>
  refine h _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl ?_
  simp (config := { zetaDelta := true }) [hz, wrap]
  exact hst

theorem pt_1036 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put ext)))] (t : MachineData) (post : MachineState → Prop)
    (hy : t.regs.rcx.toBitVec + 1#64 = t.regs.r8.toBitVec → ∀ u, Lp t u → u.dmem = t.dmem → Runs (Headers (Helpers (Put ext))) u (pcAt (Headers (Helpers (Put ext))) 1040) post)
    (hn : t.regs.rcx.toBitVec + 1#64 ≠ t.regs.r8.toBitVec → ∀ u, Lp t u → u.dmem = t.dmem →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec + 1#64 → u.regs.rdx.toBitVec = t.regs.rdx.toBitVec + 2#64 → Runs (Headers (Helpers (Put ext))) u (pcAt (Headers (Helpers (Put ext))) 1026) post) :
    Runs (Headers (Helpers (Put ext))) t (pcAt (Headers (Helpers (Put ext))) 1036) post := by
  have hx : ∀ (a : BitVec 64) (b : UInt64), BitVec.ofNat 64 ((1 + b.toNat) % 18446744073709551616) - a = 0#64 ↔ b.toBitVec + 1#64 = a := by
    intro a b
    have e : BitVec.ofNat 64 ((1 + b.toNat) % 18446744073709551616) = b.toBitVec + 1#64 := by
      apply BitVec.eq_of_toNat_eq; simp; omega
    rw [e]; constructor <;> intro h <;> bv_omega
  sym =>
  kstep 4
  tactic =>
  refine all_ite (fun hc => ?_) (fun hc => ?_)
  · simp (config := { zetaDelta := true }) [wrap] at hc
    exact hn (fun e => absurd ((hx _ _).mpr e) (by simpa using hc)) _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl
      (by simp (config := { zetaDelta := true }) []; try bv_omega) (by simp (config := { zetaDelta := true }) []; try bv_omega)
  · simp (config := { zetaDelta := true }) [wrap] at hc
    exact hy ((hx _ _).mp (by simpa using hc)) _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl

set_option maxRecDepth 8000 in
theorem pt_1040 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put ext)))] (t : MachineData)
    (S b bp x12 x13 x14 x15 v0x10 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S + 0x1c0#64) ⋆ (Word v0x10 (S + 0x10#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (Owned 8 (S + 0x1d0#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))))))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 (S + 0xc0#64) →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = v0x10 →
      u.regs.rdi.toBitVec = S + 0xc0#64 →
      u.regs.rsi.toBitVec = 0x100#64 →
      u.regs.rdx.toBitVec = x12 →
      u.regs.rcx.toBitVec = bp →
      u.regs.r8.toBitVec = x14 →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers (Helpers (Put ext))) 1051).toBitVec) (S - 8#64) ⋆ (Word 0x0#64 (S + 0x1d0#64) ⋆ (Word v0x10 (S + 0x1c8#64) ⋆ (Word x15 (S + 0x1c0#64) ⋆ (Word v0x10 (S + 0x10#64) ⋆ (M)))))) →
      Runs (Headers (Helpers (Put ext))) u (pcAt (Headers (Helpers (Put ext))) 895) post) :
    Runs (Headers (Helpers (Put ext))) t (pcAt (Headers (Helpers (Put ext))) 1040) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x1c0#64) ⋆ (Word v0x10 (S + 0x10#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (Owned 8 (S + 0x1d0#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))))) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ (x15).toInt
  replace hm : _ =⋆ Word x15 (S + 0x1c0#64) ⋆ (Word v0x10 (S + 0x10#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (Owned 8 (S + 0x1d0#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))))) := hm
  have h2 := mem_perm (Q := Word v0x10 (S + 0x10#64) ⋆ (Word x15 (S + 0x1c0#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (Owned 8 (S + 0x1d0#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))))) hm (by ac_rfl)
  obtain ⟨bs3, hb3, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x1c8#64) ⋆ (Word x15 (S + 0x1c0#64) ⋆ (Word v0x10 (S + 0x10#64) ⋆ (Owned 8 (S + 0x1d0#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))))) hm (by ac_rfl))
  have h3 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb3⟩ (v0x10).toInt
  replace hm : _ =⋆ Word v0x10 (S + 0x1c8#64) ⋆ (Word x15 (S + 0x1c0#64) ⋆ (Word v0x10 (S + 0x10#64) ⋆ (Owned 8 (S + 0x1d0#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))))) := hm
  obtain ⟨bs4, hb4, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x1d0#64) ⋆ (Word v0x10 (S + 0x1c8#64) ⋆ (Word x15 (S + 0x1c0#64) ⋆ (Word v0x10 (S + 0x10#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))))) hm (by ac_rfl))
  have h4 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb4⟩ (0x0#64).toInt
  replace hm : _ =⋆ Word 0x0#64 (S + 0x1d0#64) ⋆ (Word v0x10 (S + 0x1c8#64) ⋆ (Word x15 (S + 0x1c0#64) ⋆ (Word v0x10 (S + 0x10#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))))) := hm
  obtain ⟨bs5, hb5, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Word 0x0#64 (S + 0x1d0#64) ⋆ (Word v0x10 (S + 0x1c8#64) ⋆ (Word x15 (S + 0x1c0#64) ⋆ (Word v0x10 (S + 0x10#64) ⋆ (M)))))) hm (by ac_rfl))
  have h5 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb5⟩ ((pcAt (Headers (Helpers (Put ext))) 1051).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers (Helpers (Put ext))) 1051).toBitVec) (S - 8#64) ⋆ (Word 0x0#64 (S + 0x1d0#64) ⋆ (Word v0x10 (S + 0x1c8#64) ⋆ (Word x15 (S + 0x1c0#64) ⋆ (Word v0x10 (S + 0x10#64) ⋆ (M))))) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h1
  case h_len => exact hb1
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h2
  case h_len => exact Int.toBytes_length 8 _
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h3
  case h_len => exact hb3
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h4
  case h_len => exact hb4
  kstep 7
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h5
  case h_len => exact hb5
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem pt_1051 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put ext)))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = x15 →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers (Helpers (Put ext))) 1053).toBitVec) (S - 8#64) ⋆ (M)) →
      Runs (Headers (Helpers (Put ext))) u (entry (Headers (Helpers (Put ext))) "curl_pool_acquire") post) :
    Runs (Headers (Helpers (Put ext))) t (pcAt (Headers (Helpers (Put ext))) 1051) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Headers (Helpers (Put ext))) 1053).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers (Helpers (Put ext))) 1053).toBitVec) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem pt_1053 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put ext)))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S + 0xb8#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Owned 8 (S - 16#64) ⋆ (M))))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 t.regs.rax.toBitVec →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 16#64 →
      u.regs.rax.toBitVec = S + 0x1e0#64 →
      u.regs.rdi.toBitVec = t.regs.rdi.toBitVec →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = S + 0xb8#64 →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = x12 →
      u.regs.r9.toBitVec = x13 →
      (u.dmem =⋆ Word bp (S - 16#64) ⋆ (Word (S + 0x1e0#64) (S - 8#64) ⋆ (Word 0x0#64 (S + 0xb8#64) ⋆ (M)))) →
      Runs (Headers (Helpers (Put ext))) u (pcAt (Headers (Helpers (Put ext))) 1061) post) :
    Runs (Headers (Helpers (Put ext))) t (pcAt (Headers (Helpers (Put ext))) 1053) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0xb8#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Owned 8 (S - 16#64) ⋆ (M)))) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ (0x0#64).toInt
  replace hm : _ =⋆ Word 0x0#64 (S + 0xb8#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Owned 8 (S - 16#64) ⋆ (M))) := hm
  obtain ⟨bs2, hb2, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Word 0x0#64 (S + 0xb8#64) ⋆ (Owned 8 (S - 16#64) ⋆ (M)))) hm (by ac_rfl))
  have h2 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb2⟩ (S + 0x1e0#64).toInt
  replace hm : _ =⋆ Word (S + 0x1e0#64) (S - 8#64) ⋆ (Word 0x0#64 (S + 0xb8#64) ⋆ (Owned 8 (S - 16#64) ⋆ (M))) := hm
  obtain ⟨bs3, hb3, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 16#64) ⋆ (Word (S + 0x1e0#64) (S - 8#64) ⋆ (Word 0x0#64 (S + 0xb8#64) ⋆ (M)))) hm (by ac_rfl))
  have h3 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb3⟩ (bp).toInt
  replace hm : _ =⋆ Word bp (S - 16#64) ⋆ (Word (S + 0x1e0#64) (S - 8#64) ⋆ (Word 0x0#64 (S + 0xb8#64) ⋆ (M))) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt, BitVec.sub_sub, -BitVec.toInt_add, wrapu]; exact h1
  case h_len => exact hb1
  kstep 3
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt, BitVec.sub_sub, -BitVec.toInt_add, wrapu]; exact h2
  case h_len => exact hb2
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt, BitVec.sub_sub, -BitVec.toInt_add, wrapu]; exact h3
  case h_len => exact hb3
  kstep 2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt, BitVec.sub_sub, -BitVec.toInt_add, wrapu]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt, BitVec.sub_sub, -BitVec.toInt_add, wrapu] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt, BitVec.sub_sub, -BitVec.toInt_add, wrapu]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt, BitVec.sub_sub, -BitVec.toInt_add, wrapu]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt, BitVec.sub_sub, -BitVec.toInt_add, wrapu]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem pt_1061 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put ext)))] (t : MachineData)
    (post : MachineState → Prop)
    (hk : ∀ u : MachineData, (∀ b bp x12 x13 x14 x15, CS t b bp x12 x13 x14 x15 → CS u b bp x12 x13 x14 x15) → u.df = t.df →
      u.regs.rsp = t.regs.rsp → u.regs.rax = t.regs.rax → u.regs.rdi = t.regs.rdi → u.regs.rsi = t.regs.rsi → u.regs.rdx = t.regs.rdx → u.regs.r8 = t.regs.r8 → u.regs.r9 = t.regs.r9 →
      u.regs.rcx.toBitVec = (pcAt (Headers (Helpers (Put ext))) 1062).toBitVec + 0x4f04#64 → u.dmem = t.dmem → Runs (Headers (Helpers (Put ext))) u (pcAt (Headers (Helpers (Put ext))) 1062) post) :
    Runs (Headers (Helpers (Put ext))) t (pcAt (Headers (Helpers (Put ext))) 1061) post := by
  sym =>
  kstep 1
  tactic =>
  refine put_rcx (t := t) fun v g1 g2 g3 krax krdi krsi krdx kr8 kr9 g4 g5 => hk v g1 g2 g3 krax krdi krsi krdx kr8 kr9 ?_ g5
  rw [g4]
  simp; try bv_omega

set_option maxRecDepth 8000 in
theorem pt_1062 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put ext)))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S - 16#64) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 24#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 24#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = b →
      u.regs.rsi.toBitVec = x15 →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers (Helpers (Put ext))) 1065).toBitVec) (S - 24#64) ⋆ (M)) →
      Runs (Headers (Helpers (Put ext))) u (pcAt (Headers (Helpers (Put ext))) 623) post) :
    Runs (Headers (Helpers (Put ext))) t (pcAt (Headers (Helpers (Put ext))) 1062) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 24#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Headers (Helpers (Put ext))) 1065).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers (Helpers (Put ext))) 1065).toBitVec) (S - 24#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  sym =>
  kstep 3
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hs, wrap, rt, vsteps, BitVec.sub_sub]; exact h1
  case h_len => exact hb1
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [hs, wrap, rt, vsteps, BitVec.sub_sub]; done) | (simpa (config := { zetaDelta := true }) [hs, wrap, rt, vsteps, BitVec.sub_sub] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [hs, wrap, rt, vsteps, BitVec.sub_sub]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [hs, wrap, rt, vsteps, BitVec.sub_sub]; omega) | (simp (config := { zetaDelta := true }) [hs, wrap, rt, vsteps, BitVec.sub_sub]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem pt_1065 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put ext)))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S - 16#64) (hcs : CS t b bp x12 x13 x14 x15)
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
      if t.regs.rax.toBitVec.setWidth 32 = 0#32 then Runs (Headers (Helpers (Put ext))) u (pcAt (Headers (Helpers (Put ext))) 1077) post else Runs (Headers (Helpers (Put ext))) u (pcAt (Headers (Helpers (Put ext))) 1068) post) :
    Runs (Headers (Helpers (Put ext))) t (pcAt (Headers (Helpers (Put ext))) 1065) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  sym =>
  kstep 3
  tactic =>
  have hr : BitVec.ofNat 32 t.regs.rax.toNat = t.regs.rax.toBitVec.setWidth 32 := by
    apply BitVec.eq_of_toNat_eq; simp
  refine all_ite (fun hc => ?_) (fun hc => ?_)
  · simp (config := { zetaDelta := true }) [hr] at hc
    refine (ite_eq_left (by simpa [hr] using hc)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [hs, wrap, rt, vsteps, BitVec.sub_sub]; done) | (simpa (config := { zetaDelta := true }) [hs, wrap, rt, vsteps, BitVec.sub_sub] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [hs, wrap, rt, vsteps, BitVec.sub_sub]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [hs, wrap, rt, vsteps, BitVec.sub_sub]; omega) | (simp (config := { zetaDelta := true }) [hs, wrap, rt, vsteps, BitVec.sub_sub]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)
  · simp (config := { zetaDelta := true }) [hr] at hc
    refine (ite_eq_right (by simpa [hr] using hc)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [hs, wrap, rt, vsteps, BitVec.sub_sub]; done) | (simpa (config := { zetaDelta := true }) [hs, wrap, rt, vsteps, BitVec.sub_sub] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [hs, wrap, rt, vsteps, BitVec.sub_sub]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [hs, wrap, rt, vsteps, BitVec.sub_sub]; omega) | (simp (config := { zetaDelta := true }) [hs, wrap, rt, vsteps, BitVec.sub_sub]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem pt_1068 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put ext)))] (t : MachineData)
    (S b bp x12 x13 x14 x15 v0xb8 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Word v0xb8 (S + 0xb8#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = v0xb8 →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers (Helpers (Put ext))) 1071).toBitVec) (S - 8#64) ⋆ (Word v0xb8 (S + 0xb8#64) ⋆ (M))) →
      Runs (Headers (Helpers (Put ext))) u (entry (Headers (Helpers (Put ext))) "curl_slist_free_all") post) :
    Runs (Headers (Helpers (Put ext))) t (pcAt (Headers (Helpers (Put ext))) 1068) post := by
  have h1 := mem_perm (Q := Word v0xb8 (S + 0xb8#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))) hm (by ac_rfl)
  obtain ⟨bs2, hb2, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Word v0xb8 (S + 0xb8#64) ⋆ (M))) hm (by ac_rfl))
  have h2 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb2⟩ ((pcAt (Headers (Helpers (Put ext))) 1071).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers (Helpers (Put ext))) 1071).toBitVec) (S - 8#64) ⋆ (Word v0xb8 (S + 0xb8#64) ⋆ (M)) := hm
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

theorem pt_1071 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put ext)))] (t : MachineData)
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
      Runs (Headers (Helpers (Put ext))) u (pcAt (Headers (Helpers (Put ext))) 968) post) :
    Runs (Headers (Helpers (Put ext))) t (pcAt (Headers (Helpers (Put ext))) 1071) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem pt_1072 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put ext)))] (t : MachineData)
    (post : MachineState → Prop)
    (hk : ∀ u : MachineData, (∀ b bp x12 x13 x14 x15, CS t b bp x12 x13 x14 x15 → CS u b bp x12 x13 x14 x15) → u.df = t.df →
      u.regs.rsp = t.regs.rsp → u.regs.rax = t.regs.rax → u.regs.rdi = t.regs.rdi → u.regs.rdx = t.regs.rdx → u.regs.rcx = t.regs.rcx → u.regs.r8 = t.regs.r8 → u.regs.r9 = t.regs.r9 →
      u.regs.rsi.toBitVec = (pcAt (Headers (Helpers (Put ext))) 1074).toBitVec + 0x4fb9#64 → u.dmem = t.dmem → Runs (Headers (Helpers (Put ext))) u (pcAt (Headers (Helpers (Put ext))) 1074) post) :
    Runs (Headers (Helpers (Put ext))) t (pcAt (Headers (Helpers (Put ext))) 1072) post := by
  sym =>
  kstep 1
  tactic =>
  refine put_rsi (t := t) fun v g1 g2 g3 krax krdi krdx krcx kr8 kr9 g4 g5 => hk v g1 g2 g3 krax krdi krdx krcx kr8 kr9 ?_ g5
  rw [g4]
  simp; try bv_omega

set_option maxRecDepth 8000 in
theorem pt_1074 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put ext)))] (t : MachineData)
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
      (u.dmem =⋆ Word ((pcAt (Headers (Helpers (Put ext))) 1076).toBitVec) (S - 8#64) ⋆ (M)) →
      Runs (Headers (Helpers (Put ext))) u (pcAt (Headers (Helpers (Put ext))) 787) post) :
    Runs (Headers (Helpers (Put ext))) t (pcAt (Headers (Helpers (Put ext))) 1074) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Headers (Helpers (Put ext))) 1076).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers (Helpers (Put ext))) 1076).toBitVec) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem pt_1076 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put ext)))] (t : MachineData)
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
      Runs (Headers (Helpers (Put ext))) u (pcAt (Headers (Helpers (Put ext))) 968) post) :
    Runs (Headers (Helpers (Put ext))) t (pcAt (Headers (Helpers (Put ext))) 1076) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem pt_1077 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put ext)))] (t : MachineData)
    (S b bp x12 x13 x14 x15 v0x8 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Word v0x8 (S + 0x8#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = x15 →
      u.regs.rsi.toBitVec = 0x2712#64 →
      u.regs.rdx.toBitVec = v0x8 →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers (Helpers (Put ext))) 1082).toBitVec) (S - 8#64) ⋆ (Word v0x8 (S + 0x8#64) ⋆ (M))) →
      Runs (Headers (Helpers (Put ext))) u (entry (Headers (Helpers (Put ext))) "curl_easy_setopt") post) :
    Runs (Headers (Helpers (Put ext))) t (pcAt (Headers (Helpers (Put ext))) 1077) post := by
  have h1 := mem_perm (Q := Word v0x8 (S + 0x8#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))) hm (by ac_rfl)
  obtain ⟨bs2, hb2, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Word v0x8 (S + 0x8#64) ⋆ (M))) hm (by ac_rfl))
  have h2 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb2⟩ ((pcAt (Headers (Helpers (Put ext))) 1082).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers (Helpers (Put ext))) 1082).toBitVec) (S - 8#64) ⋆ (Word v0x8 (S + 0x8#64) ⋆ (M)) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h1
  case h_len => exact Int.toBytes_length 8 _
  kstep 3
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem pt_1082 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put ext)))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = 0x0#64 →
      u.regs.rdi.toBitVec = x15 →
      u.regs.rsi.toBitVec = 0x2e#64 →
      u.regs.rdx.toBitVec = 0x1#64 →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers (Helpers (Put ext))) 1087).toBitVec) (S - 8#64) ⋆ (M)) →
      Runs (Headers (Helpers (Put ext))) u (entry (Headers (Helpers (Put ext))) "curl_easy_setopt") post) :
    Runs (Headers (Helpers (Put ext))) t (pcAt (Headers (Helpers (Put ext))) 1082) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Headers (Helpers (Put ext))) 1087).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers (Helpers (Put ext))) 1087).toBitVec) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 5
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem pt_1087 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put ext)))] (t : MachineData)
    (S b bp x12 x13 x14 x15 v0xb8 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Word v0xb8 (S + 0xb8#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = 0x0#64 →
      u.regs.rdi.toBitVec = x15 →
      u.regs.rsi.toBitVec = 0x2727#64 →
      u.regs.rdx.toBitVec = v0xb8 →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers (Helpers (Put ext))) 1092).toBitVec) (S - 8#64) ⋆ (Word v0xb8 (S + 0xb8#64) ⋆ (M))) →
      Runs (Headers (Helpers (Put ext))) u (entry (Headers (Helpers (Put ext))) "curl_easy_setopt") post) :
    Runs (Headers (Helpers (Put ext))) t (pcAt (Headers (Helpers (Put ext))) 1087) post := by
  have h1 := mem_perm (Q := Word v0xb8 (S + 0xb8#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))) hm (by ac_rfl)
  obtain ⟨bs2, hb2, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Word v0xb8 (S + 0xb8#64) ⋆ (M))) hm (by ac_rfl))
  have h2 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb2⟩ ((pcAt (Headers (Helpers (Put ext))) 1092).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers (Helpers (Put ext))) 1092).toBitVec) (S - 8#64) ⋆ (Word v0xb8 (S + 0xb8#64) ⋆ (M)) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h1
  case h_len => exact Int.toBytes_length 8 _
  kstep 4
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem pt_1092 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put ext)))] (t : MachineData)
    (post : MachineState → Prop)
    (hk : ∀ u : MachineData, (∀ b bp x12 x13 x14 x15, CS t b bp x12 x13 x14 x15 → CS u b bp x12 x13 x14 x15) → u.df = t.df →
      u.regs.rsp = t.regs.rsp → u.regs.rax = t.regs.rax → u.regs.rdi = t.regs.rdi → u.regs.rsi = t.regs.rsi → u.regs.rcx = t.regs.rcx → u.regs.r8 = t.regs.r8 → u.regs.r9 = t.regs.r9 →
      u.regs.rdx.toBitVec = (pcAt (Headers (Helpers (Put ext))) 1093).toBitVec + 0xcf#64 → u.dmem = t.dmem → Runs (Headers (Helpers (Put ext))) u (pcAt (Headers (Helpers (Put ext))) 1093) post) :
    Runs (Headers (Helpers (Put ext))) t (pcAt (Headers (Helpers (Put ext))) 1092) post := by
  sym =>
  kstep 1
  tactic =>
  refine put_rdx (t := t) fun v g1 g2 g3 krax krdi krsi krcx kr8 kr9 g4 g5 => hk v g1 g2 g3 krax krdi krsi krcx kr8 kr9 ?_ g5
  rw [g4]
  simp; try bv_omega

theorem pt_1093 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put ext)))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = 0x0#64 →
      u.regs.rdi.toBitVec = x15 →
      u.regs.rsi.toBitVec = 0x4e2c#64 →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers (Helpers (Put ext))) 1097).toBitVec) (S - 8#64) ⋆ (M)) →
      Runs (Headers (Helpers (Put ext))) u (entry (Headers (Helpers (Put ext))) "curl_easy_setopt") post) :
    Runs (Headers (Helpers (Put ext))) t (pcAt (Headers (Helpers (Put ext))) 1093) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Headers (Helpers (Put ext))) 1097).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers (Helpers (Put ext))) 1097).toBitVec) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 4
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem pt_1097 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put ext)))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = 0x0#64 →
      u.regs.rdi.toBitVec = x15 →
      u.regs.rsi.toBitVec = 0x2719#64 →
      u.regs.rdx.toBitVec = S + 0x1c0#64 →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers (Helpers (Put ext))) 1102).toBitVec) (S - 8#64) ⋆ (M)) →
      Runs (Headers (Helpers (Put ext))) u (entry (Headers (Helpers (Put ext))) "curl_easy_setopt") post) :
    Runs (Headers (Helpers (Put ext))) t (pcAt (Headers (Helpers (Put ext))) 1097) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Headers (Helpers (Put ext))) 1102).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers (Helpers (Put ext))) 1102).toBitVec) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 5
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem pt_1102 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put ext)))] (t : MachineData)
    (S b bp x12 x13 x14 x15 v0x10 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Word v0x10 (S + 0x10#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = 0x0#64 →
      u.regs.rdi.toBitVec = x15 →
      u.regs.rsi.toBitVec = 0x75a3#64 →
      u.regs.rdx.toBitVec = v0x10 →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers (Helpers (Put ext))) 1107).toBitVec) (S - 8#64) ⋆ (Word v0x10 (S + 0x10#64) ⋆ (M))) →
      Runs (Headers (Helpers (Put ext))) u (entry (Headers (Helpers (Put ext))) "curl_easy_setopt") post) :
    Runs (Headers (Helpers (Put ext))) t (pcAt (Headers (Helpers (Put ext))) 1102) post := by
  have h1 := mem_perm (Q := Word v0x10 (S + 0x10#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))) hm (by ac_rfl)
  obtain ⟨bs2, hb2, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Word v0x10 (S + 0x10#64) ⋆ (M))) hm (by ac_rfl))
  have h2 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb2⟩ ((pcAt (Headers (Helpers (Put ext))) 1107).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers (Helpers (Put ext))) 1107).toBitVec) (S - 8#64) ⋆ (Word v0x10 (S + 0x10#64) ⋆ (M)) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h1
  case h_len => exact Int.toBytes_length 8 _
  kstep 4
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem pt_1107 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put ext)))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = x15 →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers (Helpers (Put ext))) 1109).toBitVec) (S - 8#64) ⋆ (M)) →
      Runs (Headers (Helpers (Put ext))) u (entry (Headers (Helpers (Put ext))) "curl_easy_perform") post) :
    Runs (Headers (Helpers (Put ext))) t (pcAt (Headers (Helpers (Put ext))) 1107) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Headers (Helpers (Put ext))) 1109).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers (Helpers (Put ext))) 1109).toBitVec) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem pt_1109 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put ext)))] (t : MachineData)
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
      if t.regs.rax.toBitVec.setWidth 32 = 0#32 then Runs (Headers (Helpers (Put ext))) u (pcAt (Headers (Helpers (Put ext))) 1117) post else Runs (Headers (Helpers (Put ext))) u (pcAt (Headers (Helpers (Put ext))) 1111) post) :
    Runs (Headers (Helpers (Put ext))) t (pcAt (Headers (Helpers (Put ext))) 1109) post := by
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

theorem pt_1111 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put ext)))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = (t.regs.rax.toBitVec.setWidth 32).setWidth 64 →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers (Helpers (Put ext))) 1113).toBitVec) (S - 8#64) ⋆ (M)) →
      Runs (Headers (Helpers (Put ext))) u (entry (Headers (Helpers (Put ext))) "curl_easy_strerror") post) :
    Runs (Headers (Helpers (Put ext))) t (pcAt (Headers (Helpers (Put ext))) 1111) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Headers (Helpers (Put ext))) 1113).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers (Helpers (Put ext))) 1113).toBitVec) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

set_option maxRecDepth 8000 in
theorem pt_1113 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put ext)))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = b →
      u.regs.rsi.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers (Helpers (Put ext))) 1116).toBitVec) (S - 8#64) ⋆ (M)) →
      Runs (Headers (Helpers (Put ext))) u (pcAt (Headers (Helpers (Put ext))) 787) post) :
    Runs (Headers (Helpers (Put ext))) t (pcAt (Headers (Helpers (Put ext))) 1113) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Headers (Helpers (Put ext))) 1116).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers (Helpers (Put ext))) 1116).toBitVec) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 3
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem pt_1116 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put ext)))] (t : MachineData)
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
      Runs (Headers (Helpers (Put ext))) u (pcAt (Headers (Helpers (Put ext))) 1068) post) :
    Runs (Headers (Helpers (Put ext))) t (pcAt (Headers (Helpers (Put ext))) 1116) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem pt_1117 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put ext)))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S + 0x28#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = 0x0#64 →
      u.regs.rdi.toBitVec = x15 →
      u.regs.rsi.toBitVec = 0x200002#64 →
      u.regs.rdx.toBitVec = S + 0x28#64 →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers (Helpers (Put ext))) 1124).toBitVec) (S - 8#64) ⋆ (Word 0x0#64 (S + 0x28#64) ⋆ (M))) →
      Runs (Headers (Helpers (Put ext))) u (entry (Headers (Helpers (Put ext))) "curl_easy_getinfo") post) :
    Runs (Headers (Helpers (Put ext))) t (pcAt (Headers (Helpers (Put ext))) 1117) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x28#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ (0x0#64).toInt
  replace hm : _ =⋆ Word 0x0#64 (S + 0x28#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)) := hm
  obtain ⟨bs2, hb2, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Word 0x0#64 (S + 0x28#64) ⋆ (M))) hm (by ac_rfl))
  have h2 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb2⟩ ((pcAt (Headers (Helpers (Put ext))) 1124).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers (Helpers (Put ext))) 1124).toBitVec) (S - 8#64) ⋆ (Word 0x0#64 (S + 0x28#64) ⋆ (M)) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h1
  case h_len => exact hb1
  kstep 5
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h2
  case h_len => exact hb2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem pt_1124 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put ext)))] (t : MachineData)
    (S b bp x12 x13 x14 x15 v0x28 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Word v0x28 (S + 0x28#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S →
      u.regs.rax.toBitVec = v0x28 →
      u.regs.rdi.toBitVec = t.regs.rdi.toBitVec →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = v0x28 →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word v0x28 (S + 0x28#64) ⋆ (M)) →
      Runs (Headers (Helpers (Put ext))) u (pcAt (Headers (Helpers (Put ext))) 1126) post) :
    Runs (Headers (Helpers (Put ext))) t (pcAt (Headers (Helpers (Put ext))) 1124) post := by
  have h1 := mem_perm (Q := Word v0x28 (S + 0x28#64) ⋆ (M)) hm (by ac_rfl)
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

theorem status_ok : ∀ v : BitVec 64, v &&& 0xfffffffffffffffb#64 = 0xc8#64 → v = 200#64 ∨ v = 204#64 := by
  intro v h
  have f1 : ∀ i : Fin 64, i ≠ 2 → (0xfffffffffffffffb#64).getLsbD i = true := by decide +kernel
  have f2 : ∀ i : Fin 64, i ≠ 2 → (0xc8#64).getLsbD i = (200#64).getLsbD i ∧ (0xc8#64).getLsbD i = (204#64).getLsbD i := by decide +kernel
  have bits : ∀ i (hi : i < 64), i ≠ 2 → v.getLsbD i = (0xc8#64).getLsbD i := by
    intro i hi h2
    have := congrArg (·.getLsbD i) h
    simp only [BitVec.getLsbD_and, f1 ⟨i, hi⟩ (fun e => h2 (congrArg Fin.val e)), Bool.and_true] at this
    exact this
  cases h2 : v.getLsbD 2
  · left; apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases e : i = 2
    · subst e; exact h2.trans (by decide)
    · exact (bits i hi e).trans (f2 ⟨i, hi⟩ (fun h => e (congrArg Fin.val h))).1
  · right; apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases e : i = 2
    · subst e; exact h2.trans (by decide)
    · exact (bits i hi e).trans (f2 ⟨i, hi⟩ (fun h => e (congrArg Fin.val h))).2

/-- The status is 200 or 204. -/
theorem pt_1126 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put ext)))] (t : MachineData) (post : MachineState → Prop)
    (hk : ∀ u : MachineData, (∀ b bp x12 x13 x14 x15, CS t b bp x12 x13 x14 x15 → CS u b bp x12 x13 x14 x15) → u.df = t.df →
      u.regs.rsp = t.regs.rsp → u.dmem = t.dmem →
      if t.regs.rax.toBitVec &&& 0xfffffffffffffffb#64 = 0xc8#64 then Runs (Headers (Helpers (Put ext))) u (pcAt (Headers (Helpers (Put ext))) 1068) post else Runs (Headers (Helpers (Put ext))) u (pcAt (Headers (Helpers (Put ext))) 1129) post) :
    Runs (Headers (Helpers (Put ext))) t (pcAt (Headers (Helpers (Put ext))) 1126) post := by
  have hx : ∀ a : BitVec 64, a - 0xc8#64 = 0#64 ↔ a = 0xc8#64 := by intro a; constructor <;> intro h <;> bv_omega
  sym =>
  kstep 3
  tactic =>
  refine all_ite (fun hc => ?_) (fun hc => ?_)
  · refine (ite_eq_left ?_).mp (hk _ (fun _ _ _ _ _ _ h => h) rfl rfl rfl)
    simp (config := { zetaDelta := true }) [] at hc
    exact (hx _).mp (by simpa using hc)
  · refine (ite_eq_right ?_).mp (hk _ (fun _ _ _ _ _ _ h => h) rfl rfl rfl)
    simp (config := { zetaDelta := true }) [] at hc
    exact fun e => absurd ((hx _).mpr e) (by simpa using hc)

theorem pt_1129 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put ext)))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ M)
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 (S + 0x30#64) →
      u.df = t.df →
      u.regs.rsp.toBitVec = S →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = t.regs.rdi.toBitVec →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = x13 →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ M) →
      Runs (Headers (Helpers (Put ext))) u (pcAt (Headers (Helpers (Put ext))) 1131) post) :
    Runs (Headers (Helpers (Put ext))) t (pcAt (Headers (Helpers (Put ext))) 1129) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem pt_1131 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put ext)))] (t : MachineData)
    (post : MachineState → Prop)
    (hk : ∀ u : MachineData, (∀ b bp x12 x13 x14 x15, CS t b bp x12 x13 x14 x15 → CS u b bp x12 x13 x14 x15) → u.df = t.df →
      u.regs.rsp = t.regs.rsp → u.regs.rax = t.regs.rax → u.regs.rdi = t.regs.rdi → u.regs.rsi = t.regs.rsi → u.regs.rcx = t.regs.rcx → u.regs.r8 = t.regs.r8 → u.regs.r9 = t.regs.r9 →
      u.regs.rdx.toBitVec = (pcAt (Headers (Helpers (Put ext))) 1132).toBitVec + 0x4dd8#64 → u.dmem = t.dmem → Runs (Headers (Helpers (Put ext))) u (pcAt (Headers (Helpers (Put ext))) 1132) post) :
    Runs (Headers (Helpers (Put ext))) t (pcAt (Headers (Helpers (Put ext))) 1131) post := by
  sym =>
  kstep 1
  tactic =>
  refine put_rdx (t := t) fun v g1 g2 g3 krax krdi krsi krcx kr8 kr9 g4 g5 => hk v g1 g2 g3 krax krdi krsi krcx kr8 kr9 ?_ g5
  rw [g4]
  simp; try bv_omega

theorem pt_1132 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put ext)))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = 0x0#64 →
      u.regs.rdi.toBitVec = x15 →
      u.regs.rsi.toBitVec = 0x80#64 →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers (Helpers (Put ext))) 1136).toBitVec) (S - 8#64) ⋆ (M)) →
      Runs (Headers (Helpers (Put ext))) u (entry (Headers (Helpers (Put ext))) "snprintf") post) :
    Runs (Headers (Helpers (Put ext))) t (pcAt (Headers (Helpers (Put ext))) 1132) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Headers (Helpers (Put ext))) 1136).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers (Helpers (Put ext))) 1136).toBitVec) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 4
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

set_option maxRecDepth 8000 in
theorem pt_1136 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put ext)))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = b →
      u.regs.rsi.toBitVec = x15 →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers (Helpers (Put ext))) 1139).toBitVec) (S - 8#64) ⋆ (M)) →
      Runs (Headers (Helpers (Put ext))) u (pcAt (Headers (Helpers (Put ext))) 787) post) :
    Runs (Headers (Helpers (Put ext))) t (pcAt (Headers (Helpers (Put ext))) 1136) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Headers (Helpers (Put ext))) 1139).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers (Helpers (Put ext))) 1139).toBitVec) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 3
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem pt_1139 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put ext)))] (t : MachineData)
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
      Runs (Headers (Helpers (Put ext))) u (pcAt (Headers (Helpers (Put ext))) 1068) post) :
    Runs (Headers (Helpers (Put ext))) t (pcAt (Headers (Helpers (Put ext))) 1139) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

/-- The hex loop: `done` is written and `c :: rest` is left. -/
theorem put_loop (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put ext)))] (post : MachineState → Prop)
    (bs : List UInt8) (ip out tbl : BitVec 64) (F : Mem 64 → Prop) (hlen : bs.length < 2 ^ 32) (t0 : MachineData)
    (hd : t0.regs.rdi.toBitVec = tbl) (h8 : t0.regs.r8.toBitVec = ip + .ofNat 64 bs.length)
    (hk : ∀ u, Lp t0 u → (u.dmem =⋆ Eq ((bytesToHexLower bs).At out) ⋆ (Eq (bs.At ip) ⋆ (Eq (hexLowers.At tbl) ⋆ F))) →
      Runs (Headers (Helpers (Put ext))) u (pcAt (Headers (Helpers (Put ext))) 1040) post) :
    ∀ (rest : List UInt8) (c : UInt8) (done : List UInt8) (t : MachineData), bs = done ++ c :: rest → Lp t0 t →
      t.regs.rcx.toBitVec = ip + .ofNat 64 done.length → t.regs.rdx.toBitVec = out + .ofNat 64 (2 * done.length) + 1#64 →
      (t.dmem =⋆ Eq ((bytesToHexLower done).At out) ⋆ (Owned (2 * rest.length + 2) (out + .ofNat 64 (2 * done.length)) ⋆
        (Eq (bs.At ip) ⋆ (Eq (hexLowers.At tbl) ⋆ F)))) →
      Runs (Headers (Helpers (Put ext))) t (pcAt (Headers (Helpers (Put ext))) 1026) post := by
  have round : ∀ (c : UInt8) (rest done : List UInt8) (t : MachineData), bs = done ++ c :: rest → Lp t0 t →
      t.regs.rcx.toBitVec = ip + .ofNat 64 done.length → t.regs.rdx.toBitVec = out + .ofNat 64 (2 * done.length) + 1#64 →
      (t.dmem =⋆ Eq ((bytesToHexLower done).At out) ⋆ (Owned (2 * rest.length + 2) (out + .ofNat 64 (2 * done.length)) ⋆
        (Eq (bs.At ip) ⋆ (Eq (hexLowers.At tbl) ⋆ F)))) →
      (∀ u, Lp t0 u → u.regs.rcx.toBitVec = ip + .ofNat 64 done.length → u.regs.rdx.toBitVec = out + .ofNat 64 (2 * done.length) + 1#64 →
        (u.dmem =⋆ Eq ((bytesToHexLower (done ++ [c])).At out) ⋆ (Owned (2 * rest.length) (out + .ofNat 64 (2 * (done ++ [c]).length)) ⋆
          (Eq (bs.At ip) ⋆ (Eq (hexLowers.At tbl) ⋆ F)))) → Runs (Headers (Helpers (Put ext))) u (pcAt (Headers (Helpers (Put ext))) 1036) post) →
      Runs (Headers (Helpers (Put ext))) t (pcAt (Headers (Helpers (Put ext))) 1026) post := by
    intro c rest done t hb r hcx hdx hm next
    have hl : bs.length = done.length + (rest.length + 1) := by rw [hb]; simp
    have hin := at_mid done rest c ip (by rw [← hb]; omega)
    rw [← hb] at hin
    obtain ⟨X, hX⟩ : ∃ X, Eq (bs.At ip) = Eq ([c].At (ip + .ofNat 64 done.length)) ⋆ X := ⟨_, hin⟩
    obtain ⟨a, ha⟩ : ∃ a, a = out + .ofNat 64 (2 * done.length) := ⟨_, rfl⟩
    have ho : Owned (2 * rest.length + 2) a = Owned 1 a ⋆ (Owned 1 (a + 1#64) ⋆ Owned (2 * rest.length) (a + 2#64)) := by
      rw [show 2 * rest.length + 2 = 1 + (1 + 2 * rest.length) from by omega, Owned.split 1 _ _ (by omega),
        Owned.split 1 _ _ (by omega), show BitVec.ofNat 64 1 = 1#64 from rfl, add_add a 1#64 1#64 2#64 rfl]
    have hhi : (c >>> 4).toBitVec.toNat < 16 := by
      show (c.toBitVec >>> (4#8 % 8#8)).toNat < 16
      generalize c.toBitVec = x; revert x; decide +kernel
    have hlo : (c &&& 0xF).toBitVec.toNat < 16 := by
      show (c.toBitVec &&& 0xF#8).toNat < 16
      generalize c.toBitVec = x; revert x; decide +kernel
    obtain ⟨F1, hF1⟩ : ∃ F, Eq (hexLowers.At tbl) = Eq ([hexLower (c >>> 4)].At (tbl + (c >>> 4).toBitVec.setWidth 64)) ⋆ F := lower_at (c >>> 4).toBitVec hhi tbl
    obtain ⟨F2, hF2⟩ : ∃ F, Eq (hexLowers.At tbl) = Eq ([hexLower (c &&& 0xF)].At (tbl + (c &&& 0xF).toBitVec.setWidth 64)) ⋆ F := lower_at (c &&& 0xF).toBitVec hlo tbl
    have ha1 : a + 1#64 - 1#64 = a := BitVec.add_sub_cancel _ _
    rw [← ha] at hdx hm next
    have hdt : t.regs.rdi.toBitVec = tbl := by rw [r.rdi]; exact hd
    obtain ⟨D, hD⟩ : ∃ D, D = Eq ((bytesToHexLower done).At out) ⋆ (Owned (2 * rest.length) (a + 2#64) ⋆ F) := ⟨_, rfl⟩
    refine pt_1026 ext t _ c (X ⋆ (Owned 1 a ⋆ (Owned 1 (a + 1#64) ⋆ (Eq (hexLowers.At tbl) ⋆ D)))) ?_ ?_
    · rw [hcx, hD]; rw [ho, hX] at hm; exact mem_perm hm (by ac_rfl)
    intro u1 p1 m1 c1 d1 ax1 si1
    refine pt_1031 ext u1 _ (hexLower (c >>> 4)) (F1 ⋆ (Owned 1 (a + 1#64) ⋆ (Eq (bs.At ip) ⋆ D))) ?_ ?_
    · rw [p1.rdi, hdt, si1, d1, hdx, ha1, m1, hD]
      rw [ho, hF1] at hm
      exact mem_perm hm (by ac_rfl)
    intro u2 p2 c2 d2 ax2 m2
    rw [p1.rdi, hdt, si1, d1, hdx, ha1] at m2
    refine pt_1033 ext u2 _ c (hexLower (c &&& 0xF)) (F2 ⋆ (Eq ([hexLower (c >>> 4)].At a) ⋆ (Eq (bs.At ip) ⋆ D))) (by rw [ax2]; exact ax1) ?_ ?_
    · rw [p2.rdi, p1.rdi, hdt, d2, d1, hdx]
      replace m2 := mem_perm (Q := Eq (hexLowers.At tbl) ⋆ (Eq ([hexLower (c >>> 4)].At a) ⋆ (Owned 1 (a + 1#64) ⋆ (Eq (bs.At ip) ⋆ D)))) m2 (by rw [hF1]; ac_rfl)
      rw [hF2] at m2
      exact mem_perm m2 (by ac_rfl)
    intro u3 p3 c3 d3 m3
    rw [p2.rdi, p1.rdi, hdt, d2, d1, hdx] at m3
    have hlen2 := hex_length done
    refine next u3 (((r.trans p1).trans p2).trans p3) (by rw [c3, c2, c1]; exact hcx) (by rw [d3, d2, d1]; exact hdx) ?_
    have e1 : Eq ((bytesToHexLower (done ++ [c])).At out) =
        Eq ((bytesToHexLower done).At out) ⋆ (Eq ([hexLower (c >>> 4)].At a) ⋆ Eq ([hexLower (c &&& 0xF)].At (a + 1#64))) := by
      rw [hex_snoc, Mem.At_append_sep _ _ out (by simp; omega), Mem.At_append_sep _ _ out (by simp; omega), List.length_append, hlen2,
        BitVec.ofNat_add, ← BitVec.add_assoc, ← ha, sep_assoc]
      rfl
    have e2 : out + BitVec.ofNat 64 (2 * (done ++ [c]).length) = a + 2#64 := by
      rw [ha, List.length_append, Nat.mul_add, BitVec.ofNat_add, ← BitVec.add_assoc]; rfl
    rw [e1, e2]
    exact mem_perm m3 (by rw [hD, hF2]; ac_rfl)
  intro rest
  induction rest with
  | nil =>
    intro c done t hb r hcx hdx hm
    have hl : bs.length = done.length + 1 := by rw [hb]; simp
    refine round c [] done t hb r hcx hdx hm ?_
    intro u p pc pd m
    have e : u.regs.rcx.toBitVec + 1#64 = u.regs.r8.toBitVec := by
      rw [pc, p.r8, h8, hl, BitVec.ofNat_add, BitVec.add_assoc]
    refine pt_1036 ext u _ (fun _ v q hv => hk v (p.trans q) ?_) (fun h => absurd e h)
    rw [hv]
    rw [← hb, show 2 * ([] : List UInt8).length = 0 from rfl, Owned.zero] at m
    simpa only [emp_sep] using m
  | cons c' rest ih =>
    intro c done t hb r hcx hdx hm
    have hl : bs.length = done.length + (rest.length + 2) := by rw [hb]; simp
    refine round c (c' :: rest) done t hb r hcx hdx hm ?_
    intro u p pc pd m
    have e : u.regs.rcx.toBitVec + 1#64 ≠ u.regs.r8.toBitVec := by
      rw [pc, p.r8, h8, hl]; intro h
      have h' : BitVec.ofNat 64 done.length + 1#64 = BitVec.ofNat 64 (done.length + (rest.length + 2)) := by
        generalize BitVec.ofNat 64 (done.length + (rest.length + 2)) = y at h ⊢
        generalize BitVec.ofNat 64 done.length = x at h ⊢
        bv_omega
      have := congrArg BitVec.toNat h'
      simp at this; omega
    refine pt_1036 ext u _ (fun h => absurd h e) (fun _ v q hv vc vd => ih c' (done ++ [c]) v (by rw [hb]; simp) (p.trans q) ?_ ?_ ?_)
    · rw [vc, pc, List.length_append, BitVec.ofNat_add, ← BitVec.add_assoc]; rfl
    · rw [vd, pd, List.length_append, Nat.mul_add, BitVec.ofNat_add]; show _ + _ + _ + _ = _ + (_ + 2#64) + _; ac_rfl
    · rw [hv]; exact m

end LeanS3Kraken.Refinement
