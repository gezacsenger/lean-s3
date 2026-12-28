module

/-
Straight stretches of `add_field` and `pure_sign_result_free`, and of `sign_and_apply_headers` up to
the host name.
`hd_N` runs the code from the `N`th directive of the linked program to the next call,
branch or address load.
-/
import Kraken.SeparationTactics
import Kraken.Tactics
import Kraken.X64.Parser
import Kraken.X64.Sep
import Std.Tactic.BVDecide
public import LeanS3Kraken.Refinement.Headers.Contracts

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Parser Kraken.X64.Stack Kraken.X64.SysV Std.ExtHashMap

@[expose] public section

namespace LeanS3Kraken.Refinement

open LeanS3Kraken.Spec LeanS3Kraken.Implementation LeanS3Kraken.Assumptions

theorem hsteps (r : BitVec 64) : r + 0x3748#64 - 8#64 = r + 0x3740#64 ∧
    r + 0x3740#64 - 8#64 = r + 0x3738#64 ∧
    r + 0x3738#64 - 8#64 = r + 0x3730#64 ∧
    r + 0x3730#64 - 8#64 = r + 0x3728#64 ∧
    r + 0x3728#64 - 8#64 = r + 0x3720#64 ∧
    r + 0x3720#64 - 8#64 = r + 0x3718#64 ∧
    r + 0x3718#64 - 0x3718#64 = r ∧
    0x3718#64 + r = r + 0x3718#64 ∧
    r + 0x3740#64 + 8#64 = r + 0x3748#64 ∧
    r + 0x3738#64 + 8#64 = r + 0x3740#64 ∧
    r + 0x3730#64 + 8#64 = r + 0x3738#64 ∧
    r + 0x3728#64 + 8#64 = r + 0x3730#64 ∧
    r + 0x3720#64 + 8#64 = r + 0x3728#64 ∧
    r + 0x3718#64 + 8#64 = r + 0x3720#64 ∧
    r + 0x3748#64 + 8#64 = r + 0x3750#64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_omega

theorem asteps (r : BitVec 64) : r + 0x1818#64 - 8#64 = r + 0x1810#64 ∧
    r + 0x1810#64 - 8#64 = r + 0x1808#64 ∧
    r + 0x1808#64 - 0x1808#64 = r ∧
    0x1808#64 + r = r + 0x1808#64 ∧
    r + 0x1810#64 + 8#64 = r + 0x1818#64 ∧
    r + 0x1808#64 + 8#64 = r + 0x1810#64 ∧
    r + 0x1818#64 + 8#64 = r + 0x1820#64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_omega

/-- After `rsi` is loaded with an address, forget how it was computed. -/
theorem load_rsi {ext : Program} [WellFormedLayout (readRangeAsm ++ ext)] {t : MachineData} {v : _} {pc : Int64}
    {post : MachineState → Prop}
    (h : ∀ u : MachineData, (∀ b bp x12 x13 x14 x15, CS t b bp x12 x13 x14 x15 → CS u b bp x12 x13 x14 x15) → u.df = t.df →
      u.regs.rsp = t.regs.rsp → u.regs.rax = t.regs.rax → u.regs.rdi = t.regs.rdi → u.regs.rdx = t.regs.rdx → u.regs.rcx = t.regs.rcx → u.regs.r8 = t.regs.r8 → u.regs.r9 = t.regs.r9 → u.regs.rsi = v → u.dmem = t.dmem → Runs ext u pc post) :
    Runs ext { t with regs := { t.regs with rsi := v } } pc post :=
  h _ (fun _ _ _ _ _ _ h => h) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl


theorem hd_572 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S + 0x1818#64) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S + 0x1810#64) ⋆ (Owned 8 (S + 0x1808#64) ⋆ (M)))
    (hk : ∀ u : MachineData, CS u t.regs.rsi.toBitVec t.regs.rdi.toBitVec x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = S →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.r8.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word b (S + 0x1808#64) ⋆ (Word bp (S + 0x1810#64) ⋆ (M))) →
      Runs (Headers ext) u (pcAt (Headers ext) 581) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 572) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x1810#64) ⋆ (Owned 8 (S + 0x1808#64) ⋆ (M))) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ (bp).toInt
  replace hm : _ =⋆ Word bp (S + 0x1810#64) ⋆ (Owned 8 (S + 0x1808#64) ⋆ (M)) := hm
  obtain ⟨bs2, hb2, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x1808#64) ⋆ (Word bp (S + 0x1810#64) ⋆ (M))) hm (by ac_rfl))
  have h2 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb2⟩ (b).toInt
  replace hm : _ =⋆ Word b (S + 0x1808#64) ⋆ (Word bp (S + 0x1810#64) ⋆ (M)) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hs, wrap, rt, asteps]; exact h1
  case h_len => exact hb1
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hs, wrap, rt, asteps]; exact h2
  case h_len => exact hb2
  kstep 6
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [hs, wrap, rt, asteps]; done) | (simpa (config := { zetaDelta := true }) [hs, wrap, rt, asteps] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [hs, wrap, rt, asteps]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [hs, wrap, rt, asteps]; omega) | (simp (config := { zetaDelta := true }) [hs, wrap, rt, asteps]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_581 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (post : MachineState → Prop)
    (hk : ∀ u : MachineData, (∀ b bp x12 x13 x14 x15, CS t b bp x12 x13 x14 x15 → CS u b bp x12 x13 x14 x15) → u.df = t.df →
      u.regs.rsp = t.regs.rsp → u.regs.rax = t.regs.rax → u.regs.rdi = t.regs.rdi → u.regs.rsi = t.regs.rsi → u.regs.rcx = t.regs.rcx → u.regs.r8 = t.regs.r8 → u.regs.r9 = t.regs.r9 →
      u.regs.rdx.toBitVec = (pcAt (Headers ext) 582).toBitVec + 0x5528#64 → u.dmem = t.dmem → Runs (Headers ext) u (pcAt (Headers ext) 582) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 581) post := by
  sym =>
  kstep 1
  tactic =>
  refine load_rdx (t := t) fun v g1 g2 g3 krax krdi krsi krcx kr8 kr9 g4 g5 => hk v g1 g2 g3 krax krdi krsi krcx kr8 kr9 ?_ g5
  rw [g4]
  simp; try bv_omega

theorem hd_582 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = 0x0#64 →
      u.regs.rdi.toBitVec = t.regs.rdi.toBitVec →
      u.regs.rsi.toBitVec = 0x1800#64 →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers ext) 585).toBitVec) (S - 8#64) ⋆ (M)) →
      Runs (Headers ext) u (entry (Headers ext) "snprintf") post) :
    Runs (Headers ext) t (pcAt (Headers ext) 582) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Headers ext) 585).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers ext) 585).toBitVec) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 3
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_585 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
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
      if 0x17ff < (t.regs.rax.toBitVec.setWidth 32).toNat then Runs (Headers ext) u (pcAt (Headers ext) 599) post else Runs (Headers ext) u (pcAt (Headers ext) 587) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 585) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  tactic =>
  have hr : BitVec.ofNat 32 t.regs.rax.toNat = t.regs.rax.toBitVec.setWidth 32 := by
    apply BitVec.eq_of_toNat_eq; simp
  refine all_ite (fun hc => ?_) (fun hc => ?_)
  · simp (config := { zetaDelta := true }) [hr] at hc
    refine (ite_eq_left ((above32' 0x17ff#32 _).mp hc)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)
  · simp (config := { zetaDelta := true }) [hr] at hc
    refine (ite_eq_right (Nat.not_lt.mpr ((above32 0x17ff#32 _).mp (Decidable.not_or_of_imp hc)))).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_587 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 vb : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Word vb b ⋆ (Owned 8 (S - 8#64) ⋆ (M)))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = vb →
      u.regs.rsi.toBitVec = S →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers ext) 590).toBitVec) (S - 8#64) ⋆ (Word vb b ⋆ (M))) →
      Runs (Headers ext) u (entry (Headers ext) "curl_slist_append") post) :
    Runs (Headers ext) t (pcAt (Headers ext) 587) post := by
  have h1 := mem_perm (Q := Word vb b ⋆ (Owned 8 (S - 8#64) ⋆ (M))) hm (by ac_rfl)
  obtain ⟨bs2, hb2, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Word vb b ⋆ (M))) hm (by ac_rfl))
  have h2 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb2⟩ ((pcAt (Headers ext) 590).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers ext) 590).toBitVec) (S - 8#64) ⋆ (Word vb b ⋆ (M)) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h1
  case h_len => exact Int.toBytes_length 8 _
  kstep 1
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_590 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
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
      if t.regs.rax.toBitVec = 0#64 then Runs (Headers ext) u (pcAt (Headers ext) 605) post else Runs (Headers ext) u (pcAt (Headers ext) 592) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 590) post := by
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

theorem hd_592 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 b ⋆ (M))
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
      (u.dmem =⋆ Word t.regs.rax.toBitVec b ⋆ (M)) →
      Runs (Headers ext) u (pcAt (Headers ext) 594) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 592) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 b ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ (t.regs.rax.toBitVec).toInt
  replace hm : _ =⋆ Word t.regs.rax.toBitVec b ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h1
  case h_len => exact hb1
  kstep 1
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_594 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (ra : Int64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hr12 : t.regs.r12.toBitVec = x12) (hr13 : t.regs.r13.toBitVec = x13) (hr14 : t.regs.r14.toBitVec = x14) (hr15 : t.regs.r15.toBitVec = x15)
    (hm : t.dmem =⋆ Word b (S + 0x1808#64) ⋆ (Word bp (S + 0x1810#64) ⋆ (Word ra.toBitVec (S + 0x1818#64) ⋆ (M))))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 → u.df = t.df → u.regs.rsp.toBitVec = S + 0x1820#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec → u.dmem = t.dmem → post ⟨u, ra⟩) :
    Runs (Headers ext) t (pcAt (Headers ext) 594) post := by
  have h0 := mem_perm (Q := Word b (S + 0x1808#64) ⋆ (Word bp (S + 0x1810#64) ⋆ (Word ra.toBitVec (S + 0x1818#64) ⋆ (M)))) hm (by ac_rfl)
  have h1 := mem_perm (Q := Word bp (S + 0x1810#64) ⋆ (Word b (S + 0x1808#64) ⋆ (Word ra.toBitVec (S + 0x1818#64) ⋆ (M)))) hm (by ac_rfl)
  have h2 := mem_perm (Q := Word ra.toBitVec (S + 0x1818#64) ⋆ (Word b (S + 0x1808#64) ⋆ (Word bp (S + 0x1810#64) ⋆ (M)))) hm (by ac_rfl)
  subst hs
  sym =>
  kstep 2
  case h_mem => tactic => simp (config := { zetaDelta := true }) [asteps, wrap, rt]; exact h0
  case h_len => exact Int.toBytes_length 8 _
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [asteps, wrap, rt]; exact h1
  case h_len => exact Int.toBytes_length 8 _
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [asteps, wrap, rt]; exact h2
  case h_len => exact Int.toBytes_length 8 _
  kstep 0
  tactic =>
  rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl ra.toBitVec, Int64.ofBitVec_toBitVec]
  refine .done _ (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ rfl)
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [asteps, wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [asteps, wrap, rt]; done) | (simp (config := { zetaDelta := true }) [asteps, wrap, rt]; bv_omega)

theorem hd_599 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (post : MachineState → Prop)
    (hk : ∀ u : MachineData, (∀ b bp x12 x13 x14 x15, CS t b bp x12 x13 x14 x15 → CS u b bp x12 x13 x14 x15) → u.df = t.df →
      u.regs.rsp = t.regs.rsp → u.regs.rax = t.regs.rax → u.regs.rdi = t.regs.rdi → u.regs.rdx = t.regs.rdx → u.regs.rcx = t.regs.rcx → u.regs.r8 = t.regs.r8 → u.regs.r9 = t.regs.r9 →
      u.regs.rsi.toBitVec = (pcAt (Headers ext) 601).toBitVec + 0x54f0#64 → u.dmem = t.dmem → Runs (Headers ext) u (pcAt (Headers ext) 601) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 599) post := by
  sym =>
  kstep 1
  tactic =>
  refine load_rsi (t := t) fun v g1 g2 g3 krax krdi krdx krcx kr8 kr9 g4 g5 => hk v g1 g2 g3 krax krdi krdx krcx kr8 kr9 ?_ g5
  rw [g4]
  simp; try bv_omega

theorem hd_601 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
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
      (u.dmem =⋆ Word ((pcAt (Headers ext) 603).toBitVec) (S - 8#64) ⋆ (M)) →
      Runs (Headers ext) u (entry (Headers ext) "jthrow") post) :
    Runs (Headers ext) t (pcAt (Headers ext) 601) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Headers ext) 603).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers ext) 603).toBitVec) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_603 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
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
      Runs (Headers ext) u (pcAt (Headers ext) 594) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 603) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_605 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (post : MachineState → Prop)
    (hk : ∀ u : MachineData, (∀ b bp x12 x13 x14 x15, CS t b bp x12 x13 x14 x15 → CS u b bp x12 x13 x14 x15) → u.df = t.df →
      u.regs.rsp = t.regs.rsp → u.regs.rax = t.regs.rax → u.regs.rdi = t.regs.rdi → u.regs.rdx = t.regs.rdx → u.regs.rcx = t.regs.rcx → u.regs.r8 = t.regs.r8 → u.regs.r9 = t.regs.r9 →
      u.regs.rsi.toBitVec = (pcAt (Headers ext) 607).toBitVec + 0x543a#64 → u.dmem = t.dmem → Runs (Headers ext) u (pcAt (Headers ext) 607) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 605) post := by
  sym =>
  kstep 1
  tactic =>
  refine load_rsi (t := t) fun v g1 g2 g3 krax krdi krdx krcx kr8 kr9 g4 g5 => hk v g1 g2 g3 krax krdi krdx krcx kr8 kr9 ?_ g5
  rw [g4]
  simp; try bv_omega

theorem hd_607 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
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
      (u.dmem =⋆ Word ((pcAt (Headers ext) 609).toBitVec) (S - 8#64) ⋆ (M)) →
      Runs (Headers ext) u (entry (Headers ext) "jthrow") post) :
    Runs (Headers ext) t (pcAt (Headers ext) 607) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Headers ext) 609).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers ext) 609).toBitVec) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_609 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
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
      Runs (Headers ext) u (pcAt (Headers ext) 594) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 609) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_611 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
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
      if t.regs.rdi.toBitVec = 0#64 then Runs (Headers ext) u (pcAt (Headers ext) 621) post else Runs (Headers ext) u (pcAt (Headers ext) 614) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 611) post := by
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

theorem hd_614 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 vrdi : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Word vrdi t.regs.rdi.toBitVec ⋆ (Owned 8 (S - 16#64) ⋆ (M))))
    (hk : ∀ u : MachineData, CS u t.regs.rdi.toBitVec bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 16#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = vrdi →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers ext) 618).toBitVec) (S - 16#64) ⋆ (Word b (S - 8#64) ⋆ (Word vrdi t.regs.rdi.toBitVec ⋆ (M)))) →
      Runs (Headers ext) u (entry (Headers ext) "free") post) :
    Runs (Headers ext) t (pcAt (Headers ext) 614) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Word vrdi t.regs.rdi.toBitVec ⋆ (Owned 8 (S - 16#64) ⋆ (M)))) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ (b).toInt
  replace hm : _ =⋆ Word b (S - 8#64) ⋆ (Word vrdi t.regs.rdi.toBitVec ⋆ (Owned 8 (S - 16#64) ⋆ (M))) := hm
  have h2 := mem_perm (Q := Word vrdi t.regs.rdi.toBitVec ⋆ (Word b (S - 8#64) ⋆ (Owned 8 (S - 16#64) ⋆ (M)))) hm (by ac_rfl)
  obtain ⟨bs3, hb3, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 16#64) ⋆ (Word b (S - 8#64) ⋆ (Word vrdi t.regs.rdi.toBitVec ⋆ (M)))) hm (by ac_rfl))
  have h3 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb3⟩ ((pcAt (Headers ext) 618).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers ext) 618).toBitVec) (S - 16#64) ⋆ (Word b (S - 8#64) ⋆ (Word vrdi t.regs.rdi.toBitVec ⋆ (M))) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  kstep 2
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt, BitVec.sub_sub]; exact h2
  case h_len => exact Int.toBytes_length 8 _
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt, BitVec.sub_sub]; exact h3
  case h_len => exact hb3
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt, BitVec.sub_sub]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt, BitVec.sub_sub] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt, BitVec.sub_sub]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt, BitVec.sub_sub]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt, BitVec.sub_sub]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_618 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 b ⋆ (M))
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
      (u.dmem =⋆ Word 0x0#64 b ⋆ (M)) →
      Runs (Headers ext) u (pcAt (Headers ext) 619) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 618) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 b ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ (0x0#64).toInt
  replace hm : _ =⋆ Word 0x0#64 b ⋆ (M) := hm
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

theorem hd_619 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (ra : Int64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hrbp : t.regs.rbp.toBitVec = bp) (hr12 : t.regs.r12.toBitVec = x12) (hr13 : t.regs.r13.toBitVec = x13) (hr14 : t.regs.r14.toBitVec = x14) (hr15 : t.regs.r15.toBitVec = x15)
    (hm : t.dmem =⋆ Word b (S) ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (M)))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 → u.df = t.df → u.regs.rsp.toBitVec = S + 0x10#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec → u.dmem = t.dmem → post ⟨u, ra⟩) :
    Runs (Headers ext) t (pcAt (Headers ext) 619) post := by
  have h0 := mem_perm (Q := Word b (S) ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (M))) hm (by ac_rfl)
  have h1 := mem_perm (Q := Word ra.toBitVec (S + 0x8#64) ⋆ (Word b (S) ⋆ (M))) hm (by ac_rfl)
  subst hs
  sym =>
  kstep 1
  kstep 1
  kstep 0
  tactic =>
  rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl ra.toBitVec, Int64.ofBitVec_toBitVec]
  refine .done _ (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ rfl)
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega)

theorem hd_621 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (ra : Int64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hrbx : t.regs.rbx.toBitVec = b) (hrbp : t.regs.rbp.toBitVec = bp) (hr12 : t.regs.r12.toBitVec = x12) (hr13 : t.regs.r13.toBitVec = x13) (hr14 : t.regs.r14.toBitVec = x14) (hr15 : t.regs.r15.toBitVec = x15)
    (hm : t.dmem =⋆ Word ra.toBitVec S ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 → u.df = t.df → u.regs.rsp.toBitVec = S + 0x8#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec → u.dmem = t.dmem → post ⟨u, ra⟩) :
    Runs (Headers ext) t (pcAt (Headers ext) 621) post := by
  have h0 := mem_perm (Q := Word ra.toBitVec S ⋆ (M)) hm (by ac_rfl)
  subst hs
  sym =>
  kstep 1
  kstep 0
  tactic =>
  rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl ra.toBitVec, Int64.ofBitVec_toBitVec]
  refine .done _ (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ rfl)
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega)

set_option maxRecDepth 8000 in
theorem hd_623 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S + 0x3748#64) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S + 0x3740#64) ⋆ (Owned 8 (S + 0x3738#64) ⋆ (Owned 8 (S + 0x3730#64) ⋆ (Owned 8 (S + 0x3728#64) ⋆ (Owned 8 (S + 0x3720#64) ⋆ (Owned 8 (S + 0x3718#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))))))))
    (hk : ∀ u : MachineData, CS u b t.regs.r9.toBitVec t.regs.rdi.toBitVec t.regs.rdx.toBitVec t.regs.rcx.toBitVec x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = 0x0#64 →
      u.regs.rdi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rsi.toBitVec = 0xea#64 →
      u.regs.rdx.toBitVec = 0x1#64 →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers ext) 641).toBitVec) (S - 8#64) ⋆ (Word t.regs.r8.toBitVec (S + 0x8#64) ⋆ (Word b (S + 0x3718#64) ⋆ (Word bp (S + 0x3720#64) ⋆ (Word x12 (S + 0x3728#64) ⋆ (Word x13 (S + 0x3730#64) ⋆ (Word x14 (S + 0x3738#64) ⋆ (Word x15 (S + 0x3740#64) ⋆ (M))))))))) →
      Runs (Headers ext) u (entry (Headers ext) "curl_easy_setopt") post) :
    Runs (Headers ext) t (pcAt (Headers ext) 623) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x3740#64) ⋆ (Owned 8 (S + 0x3738#64) ⋆ (Owned 8 (S + 0x3730#64) ⋆ (Owned 8 (S + 0x3728#64) ⋆ (Owned 8 (S + 0x3720#64) ⋆ (Owned 8 (S + 0x3718#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))))))))) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ (x15).toInt
  replace hm : _ =⋆ Word x15 (S + 0x3740#64) ⋆ (Owned 8 (S + 0x3738#64) ⋆ (Owned 8 (S + 0x3730#64) ⋆ (Owned 8 (S + 0x3728#64) ⋆ (Owned 8 (S + 0x3720#64) ⋆ (Owned 8 (S + 0x3718#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))))))) := hm
  obtain ⟨bs2, hb2, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x3738#64) ⋆ (Word x15 (S + 0x3740#64) ⋆ (Owned 8 (S + 0x3730#64) ⋆ (Owned 8 (S + 0x3728#64) ⋆ (Owned 8 (S + 0x3720#64) ⋆ (Owned 8 (S + 0x3718#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))))))))) hm (by ac_rfl))
  have h2 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb2⟩ (x14).toInt
  replace hm : _ =⋆ Word x14 (S + 0x3738#64) ⋆ (Word x15 (S + 0x3740#64) ⋆ (Owned 8 (S + 0x3730#64) ⋆ (Owned 8 (S + 0x3728#64) ⋆ (Owned 8 (S + 0x3720#64) ⋆ (Owned 8 (S + 0x3718#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))))))) := hm
  obtain ⟨bs3, hb3, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x3730#64) ⋆ (Word x14 (S + 0x3738#64) ⋆ (Word x15 (S + 0x3740#64) ⋆ (Owned 8 (S + 0x3728#64) ⋆ (Owned 8 (S + 0x3720#64) ⋆ (Owned 8 (S + 0x3718#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))))))))) hm (by ac_rfl))
  have h3 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb3⟩ (x13).toInt
  replace hm : _ =⋆ Word x13 (S + 0x3730#64) ⋆ (Word x14 (S + 0x3738#64) ⋆ (Word x15 (S + 0x3740#64) ⋆ (Owned 8 (S + 0x3728#64) ⋆ (Owned 8 (S + 0x3720#64) ⋆ (Owned 8 (S + 0x3718#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))))))) := hm
  obtain ⟨bs4, hb4, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x3728#64) ⋆ (Word x13 (S + 0x3730#64) ⋆ (Word x14 (S + 0x3738#64) ⋆ (Word x15 (S + 0x3740#64) ⋆ (Owned 8 (S + 0x3720#64) ⋆ (Owned 8 (S + 0x3718#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))))))))) hm (by ac_rfl))
  have h4 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb4⟩ (x12).toInt
  replace hm : _ =⋆ Word x12 (S + 0x3728#64) ⋆ (Word x13 (S + 0x3730#64) ⋆ (Word x14 (S + 0x3738#64) ⋆ (Word x15 (S + 0x3740#64) ⋆ (Owned 8 (S + 0x3720#64) ⋆ (Owned 8 (S + 0x3718#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))))))) := hm
  obtain ⟨bs5, hb5, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x3720#64) ⋆ (Word x12 (S + 0x3728#64) ⋆ (Word x13 (S + 0x3730#64) ⋆ (Word x14 (S + 0x3738#64) ⋆ (Word x15 (S + 0x3740#64) ⋆ (Owned 8 (S + 0x3718#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))))))))) hm (by ac_rfl))
  have h5 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb5⟩ (bp).toInt
  replace hm : _ =⋆ Word bp (S + 0x3720#64) ⋆ (Word x12 (S + 0x3728#64) ⋆ (Word x13 (S + 0x3730#64) ⋆ (Word x14 (S + 0x3738#64) ⋆ (Word x15 (S + 0x3740#64) ⋆ (Owned 8 (S + 0x3718#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))))))) := hm
  obtain ⟨bs6, hb6, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x3718#64) ⋆ (Word bp (S + 0x3720#64) ⋆ (Word x12 (S + 0x3728#64) ⋆ (Word x13 (S + 0x3730#64) ⋆ (Word x14 (S + 0x3738#64) ⋆ (Word x15 (S + 0x3740#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))))))))) hm (by ac_rfl))
  have h6 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb6⟩ (b).toInt
  replace hm : _ =⋆ Word b (S + 0x3718#64) ⋆ (Word bp (S + 0x3720#64) ⋆ (Word x12 (S + 0x3728#64) ⋆ (Word x13 (S + 0x3730#64) ⋆ (Word x14 (S + 0x3738#64) ⋆ (Word x15 (S + 0x3740#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))))))) := hm
  obtain ⟨bs7, hb7, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x8#64) ⋆ (Word b (S + 0x3718#64) ⋆ (Word bp (S + 0x3720#64) ⋆ (Word x12 (S + 0x3728#64) ⋆ (Word x13 (S + 0x3730#64) ⋆ (Word x14 (S + 0x3738#64) ⋆ (Word x15 (S + 0x3740#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))))))))) hm (by ac_rfl))
  have h7 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb7⟩ (t.regs.r8.toBitVec).toInt
  replace hm : _ =⋆ Word t.regs.r8.toBitVec (S + 0x8#64) ⋆ (Word b (S + 0x3718#64) ⋆ (Word bp (S + 0x3720#64) ⋆ (Word x12 (S + 0x3728#64) ⋆ (Word x13 (S + 0x3730#64) ⋆ (Word x14 (S + 0x3738#64) ⋆ (Word x15 (S + 0x3740#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))))))) := hm
  obtain ⟨bs8, hb8, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Word t.regs.r8.toBitVec (S + 0x8#64) ⋆ (Word b (S + 0x3718#64) ⋆ (Word bp (S + 0x3720#64) ⋆ (Word x12 (S + 0x3728#64) ⋆ (Word x13 (S + 0x3730#64) ⋆ (Word x14 (S + 0x3738#64) ⋆ (Word x15 (S + 0x3740#64) ⋆ (M))))))))) hm (by ac_rfl))
  have h8 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb8⟩ ((pcAt (Headers ext) 641).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers ext) 641).toBitVec) (S - 8#64) ⋆ (Word t.regs.r8.toBitVec (S + 0x8#64) ⋆ (Word b (S + 0x3718#64) ⋆ (Word bp (S + 0x3720#64) ⋆ (Word x12 (S + 0x3728#64) ⋆ (Word x13 (S + 0x3730#64) ⋆ (Word x14 (S + 0x3738#64) ⋆ (Word x15 (S + 0x3740#64) ⋆ (M)))))))) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hs, wrap, rt, hsteps]; exact h1
  case h_len => exact hb1
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hs, wrap, rt, hsteps]; exact h2
  case h_len => exact hb2
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hs, wrap, rt, hsteps]; exact h3
  case h_len => exact hb3
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hs, wrap, rt, hsteps]; exact h4
  case h_len => exact hb4
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hs, wrap, rt, hsteps]; exact h5
  case h_len => exact hb5
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hs, wrap, rt, hsteps]; exact h6
  case h_len => exact hb6
  kstep 6
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hs, wrap, rt, hsteps]; exact h7
  case h_len => exact hb7
  kstep 5
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hs, wrap, rt, hsteps]; exact h8
  case h_len => exact hb8
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [hs, wrap, rt, hsteps]; done) | (simpa (config := { zetaDelta := true }) [hs, wrap, rt, hsteps] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [hs, wrap, rt, hsteps]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [hs, wrap, rt, hsteps]; omega) | (simp (config := { zetaDelta := true }) [hs, wrap, rt, hsteps]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_641 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = S + 0x2200#64 →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers ext) 643).toBitVec) (S - 8#64) ⋆ (M)) →
      Runs (Headers ext) u (entry (Headers ext) "load_creds") post) :
    Runs (Headers ext) t (pcAt (Headers ext) 641) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Headers ext) 643).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers ext) 643).toBitVec) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_643 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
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
      if t.regs.rax.toBitVec = 0#64 then Runs (Headers ext) u (pcAt (Headers ext) 646) post else Runs (Headers ext) u (pcAt (Headers ext) 737) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 643) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 3
  tactic =>
  refine all_ite (fun hc => ?_) (fun hc => ?_)
  · simp (config := { zetaDelta := true }) [wrap, rt] at hc
    refine (ite_eq_right (by simpa using hc)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)
  · simp (config := { zetaDelta := true }) [wrap, rt] at hc
    refine (ite_eq_left (by simpa using hc)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_646 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = 0x0#64 →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers ext) 648).toBitVec) (S - 8#64) ⋆ (M)) →
      Runs (Headers ext) u (entry (Headers ext) "time") post) :
    Runs (Headers ext) t (pcAt (Headers ext) 646) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Headers ext) 648).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers ext) 648).toBitVec) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_648 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 (S + 0x20#64) →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = S + 0x18#64 →
      u.regs.rsi.toBitVec = S + 0x20#64 →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers ext) 653).toBitVec) (S - 8#64) ⋆ (Word t.regs.rax.toBitVec (S + 0x18#64) ⋆ (M))) →
      Runs (Headers ext) u (entry (Headers ext) "gmtime_r") post) :
    Runs (Headers ext) t (pcAt (Headers ext) 648) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ (t.regs.rax.toBitVec).toInt
  replace hm : _ =⋆ Word t.regs.rax.toBitVec (S + 0x18#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)) := hm
  obtain ⟨bs2, hb2, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Word t.regs.rax.toBitVec (S + 0x18#64) ⋆ (M))) hm (by ac_rfl))
  have h2 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb2⟩ ((pcAt (Headers ext) 653).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers ext) 653).toBitVec) (S - 8#64) ⋆ (Word t.regs.rax.toBitVec (S + 0x18#64) ⋆ (M)) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h1
  case h_len => exact hb1
  kstep 4
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h2
  case h_len => exact hb2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_653 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ M)
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = S + 0x21e0#64 →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = x15 →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ M) →
      Runs (Headers ext) u (pcAt (Headers ext) 655) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 653) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_655 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (post : MachineState → Prop)
    (hk : ∀ u : MachineData, (∀ b bp x12 x13 x14 x15, CS t b bp x12 x13 x14 x15 → CS u b bp x12 x13 x14 x15) → u.df = t.df →
      u.regs.rsp = t.regs.rsp → u.regs.rax = t.regs.rax → u.regs.rdi = t.regs.rdi → u.regs.rsi = t.regs.rsi → u.regs.rcx = t.regs.rcx → u.regs.r8 = t.regs.r8 → u.regs.r9 = t.regs.r9 →
      u.regs.rdx.toBitVec = (pcAt (Headers ext) 656).toBitVec + 0x5444#64 → u.dmem = t.dmem → Runs (Headers ext) u (pcAt (Headers ext) 656) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 655) post := by
  sym =>
  kstep 1
  tactic =>
  refine load_rdx (t := t) fun v g1 g2 g3 krax krdi krsi krcx kr8 kr9 g4 g5 => hk v g1 g2 g3 krax krdi krsi krcx kr8 kr9 ?_ g5
  rw [g4]
  simp; try bv_omega

theorem hd_656 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = t.regs.rdi.toBitVec →
      u.regs.rsi.toBitVec = 0x20#64 →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers ext) 658).toBitVec) (S - 8#64) ⋆ (M)) →
      Runs (Headers ext) u (entry (Headers ext) "strftime") post) :
    Runs (Headers ext) t (pcAt (Headers ext) 656) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Headers ext) 658).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers ext) 658).toBitVec) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_658 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ M)
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = S + 0x21d0#64 →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = x15 →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ M) →
      Runs (Headers ext) u (pcAt (Headers ext) 660) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 658) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_660 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (post : MachineState → Prop)
    (hk : ∀ u : MachineData, (∀ b bp x12 x13 x14 x15, CS t b bp x12 x13 x14 x15 → CS u b bp x12 x13 x14 x15) → u.df = t.df →
      u.regs.rsp = t.regs.rsp → u.regs.rax = t.regs.rax → u.regs.rdi = t.regs.rdi → u.regs.rsi = t.regs.rsi → u.regs.rcx = t.regs.rcx → u.regs.r8 = t.regs.r8 → u.regs.r9 = t.regs.r9 →
      u.regs.rdx.toBitVec = (pcAt (Headers ext) 661).toBitVec + 0x5437#64 → u.dmem = t.dmem → Runs (Headers ext) u (pcAt (Headers ext) 661) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 660) post := by
  sym =>
  kstep 1
  tactic =>
  refine load_rdx (t := t) fun v g1 g2 g3 krax krdi krsi krcx kr8 kr9 g4 g5 => hk v g1 g2 g3 krax krdi krsi krcx kr8 kr9 ?_ g5
  rw [g4]
  simp; try bv_omega

theorem hd_661 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = t.regs.rdi.toBitVec →
      u.regs.rsi.toBitVec = 0x10#64 →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers ext) 663).toBitVec) (S - 8#64) ⋆ (M)) →
      Runs (Headers ext) u (entry (Headers ext) "strftime") post) :
    Runs (Headers ext) t (pcAt (Headers ext) 661) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Headers ext) 663).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers ext) 663).toBitVec) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_663 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S + 0x1c8#64) ⋆ (Owned 1 (S + 0x1d0#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))))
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
      (u.dmem =⋆ Word ((pcAt (Headers ext) 667).toBitVec) (S - 8#64) ⋆ (Eq ((Int.toBytes 1 (0x2f#8).toInt).At (S + 0x1d0#64)) ⋆ (Word 0x0#64 (S + 0x1c8#64) ⋆ (M)))) →
      Runs (Headers ext) u (entry (Headers ext) "strlen") post) :
    Runs (Headers ext) t (pcAt (Headers ext) 663) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x1c8#64) ⋆ (Owned 1 (S + 0x1d0#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ (0x0#64).toInt
  replace hm : _ =⋆ Word 0x0#64 (S + 0x1c8#64) ⋆ (Owned 1 (S + 0x1d0#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))) := hm
  obtain ⟨bs2, hb2, hm⟩ := Owned.elim (mem_perm (Q := Owned 1 (S + 0x1d0#64) ⋆ (Word 0x0#64 (S + 0x1c8#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))) hm (by ac_rfl))
  have h2 := hm
  replace hm := Mem.storeInt_sep _ 1 _ _ _ ⟨hm, hb2⟩ (0x2f#8).toInt
  replace hm : _ =⋆ Eq ((Int.toBytes 1 (0x2f#8).toInt).At (S + 0x1d0#64)) ⋆ (Word 0x0#64 (S + 0x1c8#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))) := hm
  obtain ⟨bs3, hb3, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Eq ((Int.toBytes 1 (0x2f#8).toInt).At (S + 0x1d0#64)) ⋆ (Word 0x0#64 (S + 0x1c8#64) ⋆ (M)))) hm (by ac_rfl))
  have h3 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb3⟩ ((pcAt (Headers ext) 667).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers ext) 667).toBitVec) (S - 8#64) ⋆ (Eq ((Int.toBytes 1 (0x2f#8).toInt).At (S + 0x1d0#64)) ⋆ (Word 0x0#64 (S + 0x1c8#64) ⋆ (M))) := hm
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

set_option maxRecDepth 8000 in
theorem hd_667 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = bp →
      u.regs.rsi.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdx.toBitVec = S + 0x1d1#64 →
      u.regs.rcx.toBitVec = 0x1fff#64 →
      u.regs.r8.toBitVec = S + 0x1c8#64 →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers ext) 673).toBitVec) (S - 8#64) ⋆ (M)) →
      Runs (Headers ext) u (pcAt (Headers ext) 243) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 667) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Headers ext) 673).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers ext) 673).toBitVec) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 6
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_673 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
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
      if t.regs.rax.toBitVec.setWidth 32 = 0#32 then Runs (Headers ext) u (pcAt (Headers ext) 675) post else Runs (Headers ext) u (pcAt (Headers ext) 743) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 673) post := by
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

theorem hd_675 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 v0x2b50 v0x8 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Word v0x2b50 (S + 0x3750#64) ⋆ (Word v0x8 (S + 0x8#64) ⋆ (M)))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = S + 0xc0#64 →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = v0x8 →
      u.regs.r8.toBitVec = v0x2b50 →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word v0x2b50 (S + 0x3750#64) ⋆ (Word v0x8 (S + 0x8#64) ⋆ (M))) →
      Runs (Headers ext) u (pcAt (Headers ext) 678) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 675) post := by
  have h1 := mem_perm (Q := Word v0x2b50 (S + 0x3750#64) ⋆ (Word v0x8 (S + 0x8#64) ⋆ (M))) hm (by ac_rfl)
  have h2 := mem_perm (Q := Word v0x8 (S + 0x8#64) ⋆ (Word v0x2b50 (S + 0x3750#64) ⋆ (M))) hm (by ac_rfl)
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
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_678 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (post : MachineState → Prop)
    (hk : ∀ u : MachineData, (∀ b bp x12 x13 x14 x15, CS t b bp x12 x13 x14 x15 → CS u b bp x12 x13 x14 x15) → u.df = t.df →
      u.regs.rsp = t.regs.rsp → u.regs.rax = t.regs.rax → u.regs.rdi = t.regs.rdi → u.regs.rsi = t.regs.rsi → u.regs.rcx = t.regs.rcx → u.regs.r8 = t.regs.r8 → u.regs.r9 = t.regs.r9 →
      u.regs.rdx.toBitVec = (pcAt (Headers ext) 679).toBitVec + 0x534d#64 → u.dmem = t.dmem → Runs (Headers ext) u (pcAt (Headers ext) 679) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 678) post := by
  sym =>
  kstep 1
  tactic =>
  refine load_rdx (t := t) fun v g1 g2 g3 krax krdi krsi krcx kr8 kr9 g4 g5 => hk v g1 g2 g3 krax krdi krsi krcx kr8 kr9 ?_ g5
  rw [g4]
  simp; try bv_omega

theorem hd_679 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = 0x0#64 →
      u.regs.rdi.toBitVec = t.regs.rdi.toBitVec →
      u.regs.rsi.toBitVec = 0x100#64 →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers ext) 682).toBitVec) (S - 8#64) ⋆ (M)) →
      Runs (Headers ext) u (entry (Headers ext) "snprintf") post) :
    Runs (Headers ext) t (pcAt (Headers ext) 679) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Headers ext) 682).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers ext) 682).toBitVec) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 3
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem hd_682 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (t : MachineData)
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
      if 0xff < (t.regs.rax.toBitVec.setWidth 32).toNat then Runs (Headers ext) u (pcAt (Headers ext) 749) post else Runs (Headers ext) u (pcAt (Headers ext) 684) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 682) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  tactic =>
  have hr : BitVec.ofNat 32 t.regs.rax.toNat = t.regs.rax.toBitVec.setWidth 32 := by
    apply BitVec.eq_of_toNat_eq; simp
  refine all_ite (fun hc => ?_) (fun hc => ?_)
  · simp (config := { zetaDelta := true }) [hr] at hc
    refine (ite_eq_left ((above32' 0xff#32 _).mp hc)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)
  · simp (config := { zetaDelta := true }) [hr] at hc
    refine (ite_eq_right (Nat.not_lt.mpr ((above32 0xff#32 _).mp (Decidable.not_or_of_imp hc)))).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

end LeanS3Kraken.Refinement
