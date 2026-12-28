module

/-
Straight stretches of `copy_env` and `load_creds`. `cr_N` runs the code from the `N`th directive of the
linked program to the next call, branch or address load.
-/
import Kraken.SeparationTactics
import Kraken.Tactics
import Kraken.X64.Parser
import Kraken.X64.Sep
import Std.Tactic.BVDecide
public import LeanS3Kraken.Refinement.Creds.Contracts

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Parser Kraken.X64.Stack Kraken.X64.SysV Std.ExtHashMap

@[expose] public section

namespace LeanS3Kraken.Refinement

open LeanS3Kraken.Spec LeanS3Kraken.Implementation LeanS3Kraken.Assumptions

/-- After an address is loaded, forget how it was computed. -/
theorem env_rax {ext : Program} [WellFormedLayout (readRangeAsm ++ ext)] {t : MachineData} {v : _} {pc : Int64}
    {post : MachineState → Prop}
    (h : ∀ u : MachineData, (∀ b bp x12 x13 x14 x15, CS t b bp x12 x13 x14 x15 → CS u b bp x12 x13 x14 x15) → u.df = t.df →
      u.regs.rsp = t.regs.rsp → u.regs.rdi = t.regs.rdi → u.regs.rsi = t.regs.rsi → u.regs.rdx = t.regs.rdx → u.regs.rcx = t.regs.rcx → u.regs.r8 = t.regs.r8 → u.regs.r9 = t.regs.r9 → u.regs.rax = v → u.dmem = t.dmem → Runs ext u pc post) :
    Runs ext { t with regs := { t.regs with rax := v } } pc post :=
  h _ (fun _ _ _ _ _ _ h => h) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem env_rdi {ext : Program} [WellFormedLayout (readRangeAsm ++ ext)] {t : MachineData} {v : _} {pc : Int64}
    {post : MachineState → Prop}
    (h : ∀ u : MachineData, (∀ b bp x12 x13 x14 x15, CS t b bp x12 x13 x14 x15 → CS u b bp x12 x13 x14 x15) → u.df = t.df →
      u.regs.rsp = t.regs.rsp → u.regs.rax = t.regs.rax → u.regs.rsi = t.regs.rsi → u.regs.rdx = t.regs.rdx → u.regs.rcx = t.regs.rcx → u.regs.r8 = t.regs.r8 → u.regs.r9 = t.regs.r9 → u.regs.rdi = v → u.dmem = t.dmem → Runs ext u pc post) :
    Runs ext { t with regs := { t.regs with rdi := v } } pc post :=
  h _ (fun _ _ _ _ _ _ h => h) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem env_rdx {ext : Program} [WellFormedLayout (readRangeAsm ++ ext)] {t : MachineData} {v : _} {pc : Int64}
    {post : MachineState → Prop}
    (h : ∀ u : MachineData, (∀ b bp x12 x13 x14 x15, CS t b bp x12 x13 x14 x15 → CS u b bp x12 x13 x14 x15) → u.df = t.df →
      u.regs.rsp = t.regs.rsp → u.regs.rax = t.regs.rax → u.regs.rdi = t.regs.rdi → u.regs.rsi = t.regs.rsi → u.regs.rcx = t.regs.rcx → u.regs.r8 = t.regs.r8 → u.regs.r9 = t.regs.r9 → u.regs.rdx = v → u.dmem = t.dmem → Runs ext u pc post) :
    Runs ext { t with regs := { t.regs with rdx := v } } pc post :=
  h _ (fun _ _ _ _ _ _ h => h) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem copysteps (r : BitVec 64) : r + 0x18#64 - 8#64 = r + 0x10#64 ∧
    r + 0x10#64 - 8#64 = r + 0x8#64 ∧
    r + 0x8#64 - 8#64 = r + 0x0#64 ∧
    r + 0x8#64 + 8#64 = r + 0x10#64 ∧
    r + 0x10#64 + 8#64 = r + 0x18#64 ∧
    r + 0x18#64 + 8#64 = r + 0x20#64 ∧
    r + 8#64 = r + 0x8#64 ∧
    r + 0x8#64 + 0x8#64 = r + 0x10#64 ∧
    r + 0x8#64 + 0x10#64 = r + 0x18#64 ∧
    r + 0x10#64 + 0x8#64 = r + 0x18#64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_omega

theorem credsteps (r : BitVec 64) : r + 0x8#64 - 8#64 = r ∧
    r + 0x8#64 + 8#64 = r + 0x10#64 := by
  refine ⟨?_, ?_⟩ <;> bv_omega


/-! Single bytes, flags and comparisons. -/

theorem not_below64 (k x : BitVec 64) : ((x - k).unsigned = x.unsigned - k.unsigned) ↔ k.toNat ≤ x.toNat := by
  simp only [BitVec.unsigned]
  constructor <;> intro h <;> bv_omega

theorem byte_ofBytes (c : UInt8) : BitVec.ofInt 8 (Int.ofBytes [c]) = c.toBitVec := by
  simp [Int.ofBytes]

theorem uint8_zero (c : UInt8) : c.toBitVec = 0#8 ↔ c = 0 := by
  constructor
  · intro h; exact UInt8.toBitVec_inj.mp h
  · rintro rfl; rfl

/-- `sete`, `setne` and `movzbl`. -/
theorem low_flag' (r : BitVec 64) : ∀ b : BitVec 8, BitVec.ofNat 32 ((r.replaceLow b).toNat % 256 % 18446744073709551616) = b.setWidth 32 := by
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

theorem stored {X : Mem 64 → Prop} {m : Mem 64} {a a' : BitVec 64} {v v' : BitVec 32} (h : X (Mem.storeInt m a' 4 v'.toInt)) (ha : a = a') (hv : v = v') :
    X (Mem.storeInt m a 4 v.toInt) := by subst ha hv; exact h

theorem flag32 (r : BitVec 64) (b : BitVec 8) : BitVec.ofNat 32 (BitVec.ofNat 64 (BitVec.setWidth 64 (BitVec.setWidth 32
    (BitVec.ofNat 8 (BitVec.ofNat 64 (r.replaceLow b).toNat).toNat))).toNat).toNat = b.setWidth 32 := by
  rw [← low_flag' r b]; congr 1; simp


theorem cr_1313 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled (Keys ext)))))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S + 0x18#64) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S - 8#64) ⋆ (M)))))
    (hk : ∀ u : MachineData, CS u b t.regs.rsi.toBitVec t.regs.rdi.toBitVec x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1321).toBitVec) (S - 8#64) ⋆ (Word b S ⋆ (Word bp (S + 0x8#64) ⋆ (Word x12 (S + 0x10#64) ⋆ (M))))) →
      Runs (Headers (Helpers (Put (Pooled (Keys ext))))) u (entry (Headers (Helpers (Put (Pooled (Keys ext))))) "getenv") post) :
    Runs (Headers (Helpers (Put (Pooled (Keys ext))))) t (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1313) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S - 8#64) ⋆ (M))))) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ (x12).toInt
  replace hm : _ =⋆ Word x12 (S + 0x10#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S - 8#64) ⋆ (M)))) := hm
  obtain ⟨bs2, hb2, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S + 0x8#64) ⋆ (Word x12 (S + 0x10#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S - 8#64) ⋆ (M))))) hm (by ac_rfl))
  have h2 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb2⟩ (bp).toInt
  replace hm : _ =⋆ Word bp (S + 0x8#64) ⋆ (Word x12 (S + 0x10#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S - 8#64) ⋆ (M)))) := hm
  obtain ⟨bs3, hb3, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 S ⋆ (Word bp (S + 0x8#64) ⋆ (Word x12 (S + 0x10#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M))))) hm (by ac_rfl))
  have h3 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb3⟩ (b).toInt
  replace hm : _ =⋆ Word b S ⋆ (Word bp (S + 0x8#64) ⋆ (Word x12 (S + 0x10#64) ⋆ (Owned 8 (S - 8#64) ⋆ (M)))) := hm
  obtain ⟨bs4, hb4, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Word b S ⋆ (Word bp (S + 0x8#64) ⋆ (Word x12 (S + 0x10#64) ⋆ (M))))) hm (by ac_rfl))
  have h4 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb4⟩ ((pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1321).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1321).toBitVec) (S - 8#64) ⋆ (Word b S ⋆ (Word bp (S + 0x8#64) ⋆ (Word x12 (S + 0x10#64) ⋆ (M)))) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hs, wrap, rt, copysteps]; exact h1
  case h_len => exact hb1
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hs, wrap, rt, copysteps]; exact h2
  case h_len => exact hb2
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hs, wrap, rt, copysteps]; exact h3
  case h_len => exact hb3
  kstep 4
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hs, wrap, rt, copysteps]; exact h4
  case h_len => exact hb4
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [hs, wrap, rt, copysteps]; done) | (simpa (config := { zetaDelta := true }) [hs, wrap, rt, copysteps] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [hs, wrap, rt, copysteps]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [hs, wrap, rt, copysteps]; omega) | (simp (config := { zetaDelta := true }) [hs, wrap, rt, copysteps]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

set_option maxRecDepth 8000 in
theorem cr_1321 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled (Keys ext)))))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (K v : BitVec 64) (hK : (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1324).toBitVec + 0x4acc#64 = K) (h0 : t.regs.rax.toBitVec = 0#64 → v = K) (h1 : t.regs.rax.toBitVec ≠ 0#64 → v = t.regs.rax.toBitVec) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u v bp x12 x13 x14 x15 → u.df = t.df → u.regs.rsp.toBitVec = S - 8#64 → u.regs.rdi.toBitVec = v →
      (u.dmem =⋆ Word ((pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1327).toBitVec) (S - 8#64) ⋆ (M)) → Runs (Headers (Helpers (Put (Pooled (Keys ext))))) u (entry (Headers (Helpers (Put (Pooled (Keys ext))))) "strlen") post) :
    Runs (Headers (Helpers (Put (Pooled (Keys ext))))) t (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1321) post := by
  obtain ⟨bs, hb, hm⟩ := Owned.elim hm
  have h2 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb⟩ ((pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1327).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1327).toBitVec) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  by_cases hz : t.regs.rax.toBitVec = 0#64
  · have hv := h0 hz
    subst hv
    sym =>
    kstep 6
    kstep 0
    tactic =>
    refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_
    all_goals first | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt, hz, ← hK]; done) | (simp (config := { zetaDelta := true }) [wrap, rt, hz, ← hK]; bv_omega) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm)
  · have hv := h1 hz
    subst hv
    sym =>
    kstep 6
    kstep 0
    tactic =>
    refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_
    all_goals first | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt, hz]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm)

set_option maxRecDepth 8000 in
theorem cr_1327 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled (Keys ext)))))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ M)
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 → u.df = t.df → u.regs.rsp.toBitVec = S → u.regs.rax.toBitVec = t.regs.rax.toBitVec → u.dmem = t.dmem →
      if bp.toNat ≤ t.regs.rax.toBitVec.toNat then Runs (Headers (Helpers (Put (Pooled (Keys ext))))) u (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1339) post else Runs (Headers (Helpers (Put (Pooled (Keys ext))))) u (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1329) post) :
    Runs (Headers (Helpers (Put (Pooled (Keys ext))))) t (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1327) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  have nb := not_below64 t.regs.rbp.toBitVec t.regs.rax.toBitVec
  sym =>
  kstep 2
  tactic =>
  refine all_ite (fun hc => ?_) (fun hc => ?_)
  · replace hc : (t.regs.rax.toBitVec - t.regs.rbp.toBitVec).unsigned = t.regs.rax.toBitVec.unsigned - t.regs.rbp.toBitVec.unsigned := by simpa (config := { zetaDelta := true }) using hc
    refine (ite_eq_left (nb.mp hc)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ rfl)
    all_goals first | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done)
  · replace hc : ¬(t.regs.rax.toBitVec - t.regs.rbp.toBitVec).unsigned = t.regs.rax.toBitVec.unsigned - t.regs.rbp.toBitVec.unsigned := by simpa (config := { zetaDelta := true }) using hc
    refine (ite_eq_right (fun h => hc (nb.mpr h))).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ rfl)
    all_goals first | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done)

theorem cr_1329 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled (Keys ext)))))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = x12 →
      u.regs.rsi.toBitVec = b →
      u.regs.rdx.toBitVec = t.regs.rax.toBitVec + 0x1#64 →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1333).toBitVec) (S - 8#64) ⋆ (M)) →
      Runs (Headers (Helpers (Put (Pooled (Keys ext))))) u (entry (Headers (Helpers (Put (Pooled (Keys ext))))) "memcpy") post) :
    Runs (Headers (Helpers (Put (Pooled (Keys ext))))) t (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1329) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1333).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1333).toBitVec) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 4
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem cr_1333 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled (Keys ext)))))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ M)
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
      (u.dmem =⋆ M) →
      Runs (Headers (Helpers (Put (Pooled (Keys ext))))) u (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1334) post) :
    Runs (Headers (Helpers (Put (Pooled (Keys ext))))) t (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1333) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem cr_1334 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled (Keys ext)))))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (ra : Int64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hr13 : t.regs.r13.toBitVec = x13) (hr14 : t.regs.r14.toBitVec = x14) (hr15 : t.regs.r15.toBitVec = x15)
    (hm : t.dmem =⋆ Word b S ⋆ (Word bp (S + 0x8#64) ⋆ (Word x12 (S + 0x10#64) ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (M)))))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 → u.df = t.df → u.regs.rsp.toBitVec = S + 0x20#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec → u.dmem = t.dmem → post ⟨u, ra⟩) :
    Runs (Headers (Helpers (Put (Pooled (Keys ext))))) t (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1334) post := by
  have h0 := mem_perm (Q := Word b S ⋆ (Word bp (S + 0x8#64) ⋆ (Word x12 (S + 0x10#64) ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (M))))) hm (by ac_rfl)
  have h1 := mem_perm (Q := Word bp (S + 0x8#64) ⋆ (Word b S ⋆ (Word x12 (S + 0x10#64) ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (M))))) hm (by ac_rfl)
  have h2 := mem_perm (Q := Word x12 (S + 0x10#64) ⋆ (Word b S ⋆ (Word bp (S + 0x8#64) ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (M))))) hm (by ac_rfl)
  have h3 := mem_perm (Q := Word ra.toBitVec (S + 0x18#64) ⋆ (Word b S ⋆ (Word bp (S + 0x8#64) ⋆ (Word x12 (S + 0x10#64) ⋆ (M))))) hm (by ac_rfl)
  subst hs
  sym =>
  kstep 1
  kstep 1
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [copysteps, wrap, rt]; exact h2
  case h_len => exact Int.toBytes_length 8 _
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [copysteps, wrap, rt]; exact h3
  case h_len => exact Int.toBytes_length 8 _
  kstep 0
  tactic =>
  rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl ra.toBitVec, Int64.ofBitVec_toBitVec]
  refine .done _ (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ rfl)
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [copysteps, wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [copysteps, wrap, rt]; done) | (simp (config := { zetaDelta := true }) [copysteps, wrap, rt]; bv_omega)

theorem cr_1339 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled (Keys ext)))))] (t : MachineData)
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
      Runs (Headers (Helpers (Put (Pooled (Keys ext))))) u (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1334) post) :
    Runs (Headers (Helpers (Put (Pooled (Keys ext))))) t (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1339) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem cr_1342 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled (Keys ext)))))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S + 0x8#64) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 S ⋆ (M))
    (hk : ∀ u : MachineData, CS u t.regs.rdi.toBitVec bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = t.regs.rdi.toBitVec →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word b S ⋆ (M)) →
      Runs (Headers (Helpers (Put (Pooled (Keys ext))))) u (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1345) post) :
    Runs (Headers (Helpers (Put (Pooled (Keys ext))))) t (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1342) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 S ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ (b).toInt
  replace hm : _ =⋆ Word b S ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hs, wrap, rt, credsteps]; exact h1
  case h_len => exact hb1
  kstep 1
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [hs, wrap, rt, credsteps]; done) | (simpa (config := { zetaDelta := true }) [hs, wrap, rt, credsteps] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [hs, wrap, rt, credsteps]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [hs, wrap, rt, credsteps]; omega) | (simp (config := { zetaDelta := true }) [hs, wrap, rt, credsteps]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem cr_1345 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled (Keys ext)))))] (t : MachineData)
    (post : MachineState → Prop)
    (hk : ∀ u : MachineData, (∀ b bp x12 x13 x14 x15, CS t b bp x12 x13 x14 x15 → CS u b bp x12 x13 x14 x15) → u.df = t.df →
      u.regs.rsp = t.regs.rsp → u.regs.rax = t.regs.rax → u.regs.rdi = t.regs.rdi → u.regs.rsi = t.regs.rsi → u.regs.rcx = t.regs.rcx → u.regs.r8 = t.regs.r8 → u.regs.r9 = t.regs.r9 →
      u.regs.rdx.toBitVec = (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1346).toBitVec + 0x496b#64 → u.dmem = t.dmem → Runs (Headers (Helpers (Put (Pooled (Keys ext))))) u (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1346) post) :
    Runs (Headers (Helpers (Put (Pooled (Keys ext))))) t (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1345) post := by
  sym =>
  kstep 1
  tactic =>
  refine env_rdx (t := t) fun v g1 g2 g3 krax krdi krsi krcx kr8 kr9 g4 g5 => hk v g1 g2 g3 krax krdi krsi krcx kr8 kr9 ?_ g5
  rw [g4]
  simp; try bv_omega

set_option maxRecDepth 8000 in
theorem cr_1346 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled (Keys ext)))))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = t.regs.rdi.toBitVec →
      u.regs.rsi.toBitVec = 0x80#64 →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1348).toBitVec) (S - 8#64) ⋆ (M)) →
      Runs (Headers (Helpers (Put (Pooled (Keys ext))))) u (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1313) post) :
    Runs (Headers (Helpers (Put (Pooled (Keys ext))))) t (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1346) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1348).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1348).toBitVec) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem cr_1348 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled (Keys ext)))))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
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
      Runs (Headers (Helpers (Put (Pooled (Keys ext))))) u (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1349) post) :
    Runs (Headers (Helpers (Put (Pooled (Keys ext))))) t (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1348) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem cr_1349 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled (Keys ext)))))] (t : MachineData)
    (post : MachineState → Prop)
    (hk : ∀ u : MachineData, (∀ b bp x12 x13 x14 x15, CS t b bp x12 x13 x14 x15 → CS u b bp x12 x13 x14 x15) → u.df = t.df →
      u.regs.rsp = t.regs.rsp → u.regs.rdi = t.regs.rdi → u.regs.rsi = t.regs.rsi → u.regs.rdx = t.regs.rdx → u.regs.rcx = t.regs.rcx → u.regs.r8 = t.regs.r8 → u.regs.r9 = t.regs.r9 →
      u.regs.rax.toBitVec = (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1350).toBitVec + 0x4b3d#64 → u.dmem = t.dmem → Runs (Headers (Helpers (Put (Pooled (Keys ext))))) u (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1350) post) :
    Runs (Headers (Helpers (Put (Pooled (Keys ext))))) t (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1349) post := by
  sym =>
  kstep 1
  tactic =>
  refine env_rax (t := t) fun v g1 g2 g3 krdi krsi krdx krcx kr8 kr9 g4 g5 => hk v g1 g2 g3 krdi krsi krdx krcx kr8 kr9 ?_ g5
  rw [g4]
  simp; try bv_omega

theorem cr_1350 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled (Keys ext)))))] (t : MachineData)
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
      if t.regs.rdx.toBitVec.setWidth 32 = 0#32 then Runs (Headers (Helpers (Put (Pooled (Keys ext))))) u (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1355) post else Runs (Headers (Helpers (Put (Pooled (Keys ext))))) u (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1352) post) :
    Runs (Headers (Helpers (Put (Pooled (Keys ext))))) t (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1350) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  tactic =>
  have hr : BitVec.ofNat 32 t.regs.rdx.toNat = t.regs.rdx.toBitVec.setWidth 32 := by
    apply BitVec.eq_of_toNat_eq; simp
  refine all_ite (fun hc => ?_) (fun hc => ?_)
  · simp (config := { zetaDelta := true }) [hr] at hc
    refine (ite_eq_left (by simpa [hr] using hc)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)
  · simp (config := { zetaDelta := true }) [hr] at hc
    refine (ite_eq_right (by simpa [hr] using hc)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem cr_1352 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled (Keys ext)))))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (ra : Int64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hrbp : t.regs.rbp.toBitVec = bp) (hr12 : t.regs.r12.toBitVec = x12) (hr13 : t.regs.r13.toBitVec = x13) (hr14 : t.regs.r14.toBitVec = x14) (hr15 : t.regs.r15.toBitVec = x15)
    (hm : t.dmem =⋆ Word b S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (M)))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 → u.df = t.df → u.regs.rsp.toBitVec = S + 0x10#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec → u.dmem = t.dmem → post ⟨u, ra⟩) :
    Runs (Headers (Helpers (Put (Pooled (Keys ext))))) t (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1352) post := by
  have h0 := mem_perm (Q := Word b S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (M))) hm (by ac_rfl)
  have h1 := mem_perm (Q := Word ra.toBitVec (S + 0x8#64) ⋆ (Word b S ⋆ (M))) hm (by ac_rfl)
  subst hs
  sym =>
  kstep 1
  kstep 1
  kstep 0
  tactic =>
  rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl ra.toBitVec, Int64.ofBitVec_toBitVec]
  refine .done _ (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ rfl)
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [credsteps, wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [credsteps, wrap, rt]; done) | (simp (config := { zetaDelta := true }) [credsteps, wrap, rt]; bv_omega)

theorem cr_1355 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled (Keys ext)))))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ M)
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = b + 0x80#64 →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ M) →
      Runs (Headers (Helpers (Put (Pooled (Keys ext))))) u (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1357) post) :
    Runs (Headers (Helpers (Put (Pooled (Keys ext))))) t (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1355) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem cr_1357 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled (Keys ext)))))] (t : MachineData)
    (post : MachineState → Prop)
    (hk : ∀ u : MachineData, (∀ b bp x12 x13 x14 x15, CS t b bp x12 x13 x14 x15 → CS u b bp x12 x13 x14 x15) → u.df = t.df →
      u.regs.rsp = t.regs.rsp → u.regs.rax = t.regs.rax → u.regs.rdi = t.regs.rdi → u.regs.rsi = t.regs.rsi → u.regs.rcx = t.regs.rcx → u.regs.r8 = t.regs.r8 → u.regs.r9 = t.regs.r9 →
      u.regs.rdx.toBitVec = (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1358).toBitVec + 0x4956#64 → u.dmem = t.dmem → Runs (Headers (Helpers (Put (Pooled (Keys ext))))) u (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1358) post) :
    Runs (Headers (Helpers (Put (Pooled (Keys ext))))) t (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1357) post := by
  sym =>
  kstep 1
  tactic =>
  refine env_rdx (t := t) fun v g1 g2 g3 krax krdi krsi krcx kr8 kr9 g4 g5 => hk v g1 g2 g3 krax krdi krsi krcx kr8 kr9 ?_ g5
  rw [g4]
  simp; try bv_omega

set_option maxRecDepth 8000 in
theorem cr_1358 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled (Keys ext)))))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = t.regs.rdi.toBitVec →
      u.regs.rsi.toBitVec = 0x80#64 →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1360).toBitVec) (S - 8#64) ⋆ (M)) →
      Runs (Headers (Helpers (Put (Pooled (Keys ext))))) u (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1313) post) :
    Runs (Headers (Helpers (Put (Pooled (Keys ext))))) t (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1358) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1360).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1360).toBitVec) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem cr_1360 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled (Keys ext)))))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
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
      Runs (Headers (Helpers (Put (Pooled (Keys ext))))) u (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1361) post) :
    Runs (Headers (Helpers (Put (Pooled (Keys ext))))) t (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1360) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem cr_1361 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled (Keys ext)))))] (t : MachineData)
    (post : MachineState → Prop)
    (hk : ∀ u : MachineData, (∀ b bp x12 x13 x14 x15, CS t b bp x12 x13 x14 x15 → CS u b bp x12 x13 x14 x15) → u.df = t.df →
      u.regs.rsp = t.regs.rsp → u.regs.rdi = t.regs.rdi → u.regs.rsi = t.regs.rsi → u.regs.rdx = t.regs.rdx → u.regs.rcx = t.regs.rcx → u.regs.r8 = t.regs.r8 → u.regs.r9 = t.regs.r9 →
      u.regs.rax.toBitVec = (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1362).toBitVec + 0x4b16#64 → u.dmem = t.dmem → Runs (Headers (Helpers (Put (Pooled (Keys ext))))) u (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1362) post) :
    Runs (Headers (Helpers (Put (Pooled (Keys ext))))) t (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1361) post := by
  sym =>
  kstep 1
  tactic =>
  refine env_rax (t := t) fun v g1 g2 g3 krdi krsi krdx krcx kr8 kr9 g4 g5 => hk v g1 g2 g3 krdi krsi krdx krcx kr8 kr9 ?_ g5
  rw [g4]
  simp; try bv_omega

theorem cr_1362 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled (Keys ext)))))] (t : MachineData)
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
      if t.regs.rdx.toBitVec.setWidth 32 = 0#32 then Runs (Headers (Helpers (Put (Pooled (Keys ext))))) u (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1364) post else Runs (Headers (Helpers (Put (Pooled (Keys ext))))) u (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1352) post) :
    Runs (Headers (Helpers (Put (Pooled (Keys ext))))) t (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1362) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  tactic =>
  have hr : BitVec.ofNat 32 t.regs.rdx.toNat = t.regs.rdx.toBitVec.setWidth 32 := by
    apply BitVec.eq_of_toNat_eq; simp
  refine all_ite (fun hc => ?_) (fun hc => ?_)
  · simp (config := { zetaDelta := true }) [hr] at hc
    refine (ite_eq_right (by simpa [hr] using hc)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)
  · simp (config := { zetaDelta := true }) [hr] at hc
    refine (ite_eq_left (by simpa [hr] using hc)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem cr_1364 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled (Keys ext)))))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ M)
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = b + 0x100#64 →
      u.regs.rsi.toBitVec = t.regs.rsi.toBitVec →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ M) →
      Runs (Headers (Helpers (Put (Pooled (Keys ext))))) u (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1365) post) :
    Runs (Headers (Helpers (Put (Pooled (Keys ext))))) t (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1364) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem cr_1365 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled (Keys ext)))))] (t : MachineData)
    (post : MachineState → Prop)
    (hk : ∀ u : MachineData, (∀ b bp x12 x13 x14 x15, CS t b bp x12 x13 x14 x15 → CS u b bp x12 x13 x14 x15) → u.df = t.df →
      u.regs.rsp = t.regs.rsp → u.regs.rax = t.regs.rax → u.regs.rdi = t.regs.rdi → u.regs.rsi = t.regs.rsi → u.regs.rcx = t.regs.rcx → u.regs.r8 = t.regs.r8 → u.regs.r9 = t.regs.r9 →
      u.regs.rdx.toBitVec = (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1366).toBitVec + 0x4947#64 → u.dmem = t.dmem → Runs (Headers (Helpers (Put (Pooled (Keys ext))))) u (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1366) post) :
    Runs (Headers (Helpers (Put (Pooled (Keys ext))))) t (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1365) post := by
  sym =>
  kstep 1
  tactic =>
  refine env_rdx (t := t) fun v g1 g2 g3 krax krdi krsi krcx kr8 kr9 g4 g5 => hk v g1 g2 g3 krax krdi krsi krcx kr8 kr9 ?_ g5
  rw [g4]
  simp; try bv_omega

set_option maxRecDepth 8000 in
theorem cr_1366 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled (Keys ext)))))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = S - 8#64 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdi.toBitVec = t.regs.rdi.toBitVec →
      u.regs.rsi.toBitVec = 0x1400#64 →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec →
      u.regs.rcx.toBitVec = t.regs.rcx.toBitVec →
      u.regs.r8.toBitVec = t.regs.r8.toBitVec →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec →
      (u.dmem =⋆ Word ((pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1368).toBitVec) (S - 8#64) ⋆ (M)) →
      Runs (Headers (Helpers (Put (Pooled (Keys ext))))) u (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1313) post) :
    Runs (Headers (Helpers (Put (Pooled (Keys ext))))) t (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1366) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (S - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1368).toBitVec).toInt
  replace hm : _ =⋆ Word ((pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1368).toBitVec) (S - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem cr_1368 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled (Keys ext)))))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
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
      Runs (Headers (Helpers (Put (Pooled (Keys ext))))) u (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1369) post) :
    Runs (Headers (Helpers (Put (Pooled (Keys ext))))) t (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1368) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem cr_1369 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled (Keys ext)))))] (t : MachineData)
    (post : MachineState → Prop)
    (hk : ∀ u : MachineData, (∀ b bp x12 x13 x14 x15, CS t b bp x12 x13 x14 x15 → CS u b bp x12 x13 x14 x15) → u.df = t.df →
      u.regs.rsp = t.regs.rsp → u.regs.rdi = t.regs.rdi → u.regs.rsi = t.regs.rsi → u.regs.rdx = t.regs.rdx → u.regs.rcx = t.regs.rcx → u.regs.r8 = t.regs.r8 → u.regs.r9 = t.regs.r9 →
      u.regs.rax.toBitVec = (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1370).toBitVec + 0x4af1#64 → u.dmem = t.dmem → Runs (Headers (Helpers (Put (Pooled (Keys ext))))) u (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1370) post) :
    Runs (Headers (Helpers (Put (Pooled (Keys ext))))) t (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1369) post := by
  sym =>
  kstep 1
  tactic =>
  refine env_rax (t := t) fun v g1 g2 g3 krdi krsi krdx krcx kr8 kr9 g4 g5 => hk v g1 g2 g3 krdi krsi krdx krcx kr8 kr9 ?_ g5
  rw [g4]
  simp; try bv_omega

theorem cr_1370 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled (Keys ext)))))] (t : MachineData)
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
      if t.regs.rdx.toBitVec.setWidth 32 = 0#32 then Runs (Headers (Helpers (Put (Pooled (Keys ext))))) u (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1372) post else Runs (Headers (Helpers (Put (Pooled (Keys ext))))) u (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1352) post) :
    Runs (Headers (Helpers (Put (Pooled (Keys ext))))) t (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1370) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  tactic =>
  have hr : BitVec.ofNat 32 t.regs.rdx.toNat = t.regs.rdx.toBitVec.setWidth 32 := by
    apply BitVec.eq_of_toNat_eq; simp
  refine all_ite (fun hc => ?_) (fun hc => ?_)
  · simp (config := { zetaDelta := true }) [hr] at hc
    refine (ite_eq_right (by simpa [hr] using hc)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)
  · simp (config := { zetaDelta := true }) [hr] at hc
    refine (ite_eq_left (by simpa [hr] using hc)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | (simp (config := { zetaDelta := true }) [wrap, rt]; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp; omega)

set_option maxRecDepth 8000 in
theorem cr_1372 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled (Keys ext)))))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (c : UInt8) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Eq ([c].At (b + 0x100#64)) ⋆ (Owned 4 (b + 0x1500#64) ⋆ (M)))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 → u.df = t.df → u.regs.rsp.toBitVec = S →
      (u.dmem =⋆ Half (if c = 0 then 0#32 else 1#32) (b + 0x1500#64) ⋆ (Eq ([c].At (b + 0x100#64)) ⋆ (M))) → Runs (Headers (Helpers (Put (Pooled (Keys ext))))) u (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1376) post) :
    Runs (Headers (Helpers (Put (Pooled (Keys ext))))) t (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1372) post := by
  have h1 := hm
  obtain ⟨bs, hb, hm⟩ := Owned.elim (mem_perm (Q := Owned 4 (b + 0x1500#64) ⋆ (Eq ([c].At (b + 0x100#64)) ⋆ (M))) hm (by ac_rfl))
  have h2 := hm
  replace hm := Mem.storeInt_sep _ 4 _ _ _ ⟨hm, hb⟩ (if c = 0 then 0#32 else 1#32 : BitVec 32).toInt
  replace hm : _ =⋆ Half (if c = 0 then 0#32 else 1#32) (b + 0x1500#64) ⋆ (Eq ([c].At (b + 0x100#64)) ⋆ (M)) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  generalize Half (if c = 0 then 0#32 else 1#32) (t.regs.rbx.toBitVec + 0x1500#64) ⋆ (Eq ([c].At (t.regs.rbx.toBitVec + 0x100#64)) ⋆ (M)) = X at hm hk
  have hw := byte_ofBytes c
  have hz := uint8_zero c
  by_cases h0 : c = 0
  all_goals
    simp only [h0, ite_true, ite_false, iff_true, iff_false] at hm hz hk h1 h2 hw
    try rw [hz] at hw
  all_goals
    sym =>
    kstep 1
    case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h1
    case h_len => exact rfl
    kstep 3
    case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h2
    case h_len => exact hb
    kstep 0
    tactic =>
    refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_
    all_goals try with_reducible rfl
    · dsimp only
      refine stored hm ?_ ?_
      · simp (config := { zetaDelta := true }) [wrap, rt]
      · refine (flag32 _ _).trans ?_
        simp (config := { zetaDelta := true }) only [hw]
        first | decide | (rw [show (c.toBitVec - 0#8 == BitVec.zero 8) = false from by simpa using hz]; decide)

theorem cr_1376 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled (Keys ext)))))] (t : MachineData)
    (post : MachineState → Prop)
    (hk : ∀ u : MachineData, (∀ b bp x12 x13 x14 x15, CS t b bp x12 x13 x14 x15 → CS u b bp x12 x13 x14 x15) → u.df = t.df →
      u.regs.rsp = t.regs.rsp → u.regs.rdi = t.regs.rdi → u.regs.rsi = t.regs.rsi → u.regs.rdx = t.regs.rdx → u.regs.rcx = t.regs.rcx → u.regs.r8 = t.regs.r8 → u.regs.r9 = t.regs.r9 →
      u.regs.rax.toBitVec = (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1377).toBitVec + 0x4d3b#64 → u.dmem = t.dmem → Runs (Headers (Helpers (Put (Pooled (Keys ext))))) u (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1377) post) :
    Runs (Headers (Helpers (Put (Pooled (Keys ext))))) t (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1376) post := by
  sym =>
  kstep 1
  tactic =>
  refine env_rax (t := t) fun v g1 g2 g3 krdi krsi krdx krcx kr8 kr9 g4 g5 => hk v g1 g2 g3 krdi krsi krdx krcx kr8 kr9 ?_ g5
  rw [g4]
  simp; try bv_omega

set_option maxRecDepth 8000 in
theorem cr_1377 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled (Keys ext)))))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (c : UInt8) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Eq ([c].At b) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 → u.df = t.df → u.regs.rsp.toBitVec = S → u.regs.rax.toBitVec = t.regs.rax.toBitVec → u.dmem = t.dmem →
      if c = 0 then Runs (Headers (Helpers (Put (Pooled (Keys ext))))) u (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1352) post else Runs (Headers (Helpers (Put (Pooled (Keys ext))))) u (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1379) post) :
    Runs (Headers (Helpers (Put (Pooled (Keys ext))))) t (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1377) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  have hw := byte_ofBytes c
  have hz := uint8_zero c
  by_cases h0 : c = 0
  all_goals
    simp only [h0, ite_true, ite_false, iff_true, iff_false] at hz hk hm hw
    try rw [hz] at hw
  all_goals
    sym =>
    kstep 1
    case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact hm
    case h_len => exact rfl
    kstep 1
    tactic =>
    refine all_ite (fun hc => ?_) (fun hc => ?_)
    all_goals first
      | (refine absurd hc ?_; simp (config := { zetaDelta := true }) [hw, hz]; done)
      | (refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ rfl
         all_goals first | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt]; done))

set_option maxRecDepth 8000 in
theorem cr_1379 (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled (Keys ext)))))] (t : MachineData)
    (S b bp x12 x13 x14 x15 : BitVec 64) (c : UInt8) (M : Mem 64 → Prop) (post : MachineState → Prop)
    (hs : t.regs.rsp.toBitVec = S) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Eq ([c].At (b + 0x80#64)) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 → u.df = t.df → u.regs.rsp.toBitVec = S →
      u.regs.rax.toBitVec = (if c = 0 then t.regs.rax.toBitVec else 0#64) → u.dmem = t.dmem → Runs (Headers (Helpers (Put (Pooled (Keys ext))))) u (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1352) post) :
    Runs (Headers (Helpers (Put (Pooled (Keys ext))))) t (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1379) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  have hw := byte_ofBytes c
  have hz := uint8_zero c
  by_cases h0 : c = 0
  all_goals
    simp only [h0, ite_true, ite_false, iff_true, iff_false] at hz hk hm hw
    try rw [hz] at hw
  all_goals
    sym =>
    kstep 1
    case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact hm
    case h_len => exact rfl
    kstep 3
    kstep 0
    tactic =>
    refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ rfl
    all_goals first | (with_reducible rfl) | (simp (config := { zetaDelta := true }) [wrap, rt, hw, hz]; done)

end LeanS3Kraken.Refinement
