module

/-
The callbacks that `readRange` and `writeNative` give to libcurl, proved where they are in the
linked program. `sink_write` puts a chunk of the response into the caller's buffer, and
`src_read` hands libcurl the next bytes of the body.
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

open LeanS3Kraken.Implementation (sinkStep)

theorem sub8_sub8 (r a b : BitVec 64) (h : a + 8#64 = b) : r - a - 8#64 = r - b := by subst h; bv_omega
theorem room_eq (cap len : BitVec 64) (h : len.toNat ≤ cap.toNat) :
    (if ¬(cap - len).unsigned = cap.unsigned - len.unsigned ∨ cap - len = 0#64 then 0#64
      else BitVec.ofNat 64 ((18446744073709551616 - len.toNat + cap.toNat) % 18446744073709551616))
    = cap - len := by
  have hs : (cap - len).toNat = cap.toNat - len.toNat := BitVec.toNat_sub_of_le h
  have hu : (cap - len).unsigned = cap.unsigned - len.unsigned := by
    simp only [BitVec.unsigned, hs]; omega
  by_cases hz : cap - len = 0#64
  · simp [hz]
  · rw [ite_eq_right (by simp [hu, hz])]
    apply BitVec.eq_of_toNat_eq
    have := cap.isLt; have := len.isLt
    rw [hs, BitVec.toNat_ofNat]; omega

theorem clamp_eq (d total : BitVec 64) :
    (if (d - total).unsigned = d.unsigned - total.unsigned ∧ ¬d - total = 0#64 then total else d).toNat
    = min total.toNat d.toNat := by
  have h1 := d.isLt; have h2 := total.isLt
  have hsub : (d - total).toNat = (2 ^ 64 - total.toNat + d.toNat) % 2 ^ 64 := BitVec.toNat_sub d total
  have hz : d - total = 0#64 ↔ (d - total).toNat = 0 := by
    constructor
    · intro h; rw [h]; rfl
    · intro h; exact BitVec.eq_of_toNat_eq h
  simp only [BitVec.unsigned, hz, hsub]
  split <;> omega

theorem add8 (r a b : BitVec 64) (h : a + 8#64 = b) : r - b + 8#64 = r - a := by subst h; bv_omega

theorem sink_to_call (ext : Program) (other : ByteArray) [WellFormedLayout (readRangeAsm ++ (Headers (Helpers (Put (Pooled (Keys (.byteArray other :: (sinkWriteAsm ++ ext))))))))] (s : MachineData) (s0 s1 s2 s3 : List UInt8)
   (buf cap len total take : BitVec 64) (R : Mem 64 → Prop) (post : MachineState → Prop)
   (h0 : s0.length = 8) (h1 : s1.length = 8) (h2 : s2.length = 8) (h3 : s3.length = 8)
   (hle : len.toNat ≤ cap.toNat)
   (htotal : s.regs.rsi.toBitVec * s.regs.rdx.toBitVec = total)
   (htake : take.toNat = min total.toNat (cap.toNat - len.toNat))
   (hm : s.dmem =⋆ Eq (s0.At (s.regs.rsp.toBitVec - 8#64)) ⋆ (Eq (s1.At (s.regs.rsp.toBitVec - 16#64)) ⋆
     (Eq (s2.At (s.regs.rsp.toBitVec - 24#64)) ⋆ (Eq (s3.At (s.regs.rsp.toBitVec - 32#64)) ⋆
     (Word buf s.regs.rcx.toBitVec ⋆
      (Word cap (s.regs.rcx.toBitVec + 8#64) ⋆ (Word len (s.regs.rcx.toBitVec + 16#64) ⋆ R)))))))
   (hk : ∀ st : MachineData, st.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 32#64 →
     st.regs.rbx.toBitVec = s.regs.rcx.toBitVec → st.regs.rbp.toBitVec = take →
     st.regs.r12.toBitVec = total → st.regs.rdi.toBitVec = buf + len →
     st.regs.rsi.toBitVec = s.regs.rdi.toBitVec → st.regs.rdx.toBitVec = take →
     st.regs.r13 = s.regs.r13 → st.regs.r14 = s.regs.r14 → st.regs.r15 = s.regs.r15 →
     st.df = s.df →
     (st.dmem =⋆ RetCell (pcAt (Headers (Helpers (Put (Pooled (Keys (.byteArray other :: (sinkWriteAsm ++ ext))))))) 1405) (s.regs.rsp.toBitVec - 32#64) ⋆
       (Word s.regs.rbx.toBitVec (s.regs.rsp.toBitVec - 24#64) ⋆
       (Word s.regs.rbp.toBitVec (s.regs.rsp.toBitVec - 16#64) ⋆
       (Word s.regs.r12.toBitVec (s.regs.rsp.toBitVec - 8#64) ⋆
       (Word buf s.regs.rcx.toBitVec ⋆ (Word cap (s.regs.rcx.toBitVec + 8#64) ⋆
       (Word len (s.regs.rcx.toBitVec + 16#64) ⋆ R))))))) →
     Runs (Headers (Helpers (Put (Pooled (Keys (.byteArray other :: (sinkWriteAsm ++ ext))))))) st (entry (Headers (Helpers (Put (Pooled (Keys (.byteArray other :: (sinkWriteAsm ++ ext))))))) "memcpy") post) :
   Runs (Headers (Helpers (Put (Pooled (Keys (.byteArray other :: (sinkWriteAsm ++ ext))))))) s (pcAt (Headers (Helpers (Put (Pooled (Keys (.byteArray other :: (sinkWriteAsm ++ ext))))))) 1385) post := by
  have hm0 := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, h0⟩ s.regs.r12.toBitVec.toInt
  rw [sep_comm_l] at hm0
  have hm1 := Mem.storeInt_sep _ 8 _ _ _ ⟨hm0, h1⟩ s.regs.rbp.toBitVec.toInt
  rw [bring3] at hm1
  have hm2 := Mem.storeInt_sep _ 8 _ _ _ ⟨hm1, h2⟩ s.regs.rbx.toBitVec.toInt
  have hbuf := hm2; rw [bring5] at hbuf
  have hcap := hm2; rw [bring6] at hcap
  have hlen := hm2; rw [bring7] at hlen
  have hret := hm2; rw [bring4] at hret
  have e1 := sub8_sub8 s.regs.rsp.toBitVec 8#64 16#64 rfl
  have e2 := sub8_sub8 s.regs.rsp.toBitVec 16#64 24#64 rfl
  have e3 := sub8_sub8 s.regs.rsp.toBitVec 24#64 32#64 rfl
  have hpush := Mem.storeInt_sep _ 8 _ _ _ ⟨hret, h3⟩ (pcAt (Headers (Helpers (Put (Pooled (Keys (.byteArray other :: (sinkWriteAsm ++ ext))))))) 1405).toBitVec.toInt
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [e1]; exact hm0
  case h_len => exact h1
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [e1, e2]; exact hm1
  case h_len => exact h2
  kstep 5
  case h_mem => tactic => simp (config := { zetaDelta := true }) [e1, e2]; exact hcap
  case h_len => exact Int.toBytes_length 8 _
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [e1, e2]; exact hlen
  case h_len => exact Int.toBytes_length 8 _
  kstep 8
  case h_mem => tactic => simp (config := { zetaDelta := true }) [e1, e2]; exact hbuf
  case h_len => exact Int.toBytes_length 8 _
  kstep 3
  case h_mem => tactic => simp (config := { zetaDelta := true }) [e1, e2, e3]; exact hret
  case h_len => exact h3
  kstep 0
  tactic =>
  apply hk
  all_goals first | rfl | skip
  · simp (config := { zetaDelta := true }) [e1, e2, e3]
  · apply BitVec.eq_of_toNat_eq
    rw [htake]
    simp (config := { zetaDelta := true }) [rt, htotal]
    rw [room_eq cap len hle, clamp_eq, BitVec.toNat_sub_of_le hle]
  · simp (config := { zetaDelta := true }) [htotal]
  · simp (config := { zetaDelta := true }) [rt]
  · apply BitVec.eq_of_toNat_eq
    rw [htake]
    simp (config := { zetaDelta := true }) [rt, htotal]
    rw [room_eq cap len hle, clamp_eq, BitVec.toNat_sub_of_le hle]
  · simp (config := { zetaDelta := true }) [e1, e2, e3]
    exact hpush

theorem sink_from_call (ext : Program) (other : ByteArray) [WellFormedLayout (readRangeAsm ++ (Headers (Helpers (Put (Pooled (Keys (.byteArray other :: (sinkWriteAsm ++ ext))))))))] (t : MachineData)
   (r c take total len vbx vbp v12 : BitVec 64) (ra : Int64) (R : Mem 64 → Prop)
   (hrsp : t.regs.rsp.toBitVec = r - 24#64) (hbx : t.regs.rbx.toBitVec = c)
   (hbp : t.regs.rbp.toBitVec = take) (h12 : t.regs.r12.toBitVec = total)
   (hm : t.dmem =⋆ Word len (c + 16#64) ⋆ (Word vbx (r - 24#64) ⋆ (Word vbp (r - 16#64) ⋆
      (Word v12 (r - 8#64) ⋆ (RetCell ra r ⋆ R))))) :
   Eventually (step1 (readRangeAsm ++ (Headers (Helpers (Put (Pooled (Keys (.byteArray other :: (sinkWriteAsm ++ ext)))))))).toExecutable) (fun st => st.pc = ra ∧
      st.data.regs.rsp.toBitVec = r + 8#64 ∧ st.data.df = t.df ∧ st.data.regs.rax.toBitVec = total ∧
      st.data.regs.rbx.toBitVec = vbx ∧ st.data.regs.rbp.toBitVec = vbp ∧ st.data.regs.r12.toBitVec = v12 ∧
      st.data.regs.r13 = t.regs.r13 ∧ st.data.regs.r14 = t.regs.r14 ∧ st.data.regs.r15 = t.regs.r15 ∧
      (st.data.dmem =⋆ Word (len + take) (c + 16#64) ⋆ (Word vbx (r - 24#64) ⋆ (Word vbp (r - 16#64) ⋆
      (Word v12 (r - 8#64) ⋆ (RetCell ra r ⋆ R))))))
    ⟨t, pcAt (Headers (Helpers (Put (Pooled (Keys (.byteArray other :: (sinkWriteAsm ++ ext))))))) 1405⟩ := by
  have e1 : r - 24#64 + 8#64 = r - 16#64 := add8 r 16#64 24#64 rfl
  have e2 : r - 16#64 + 8#64 = r - 8#64 := add8 r 8#64 16#64 rfl
  have e3 : r - 8#64 + 8#64 = r := BitVec.sub_add_cancel r 8#64
  have hs := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, Int.toBytes_length 8 _⟩ (len + take).toInt
  have h1 := hs; rw [sep_comm_l] at h1
  have h2 := hs; rw [bring3] at h2
  have h3 := hs; rw [bring4] at h3
  have h4 := hs; rw [bring5] at h4
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hbx]; exact hm
  case h_len => exact Int.toBytes_length 8 _
  kstep
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hbx]; exact hm
  case h_len => exact Int.toBytes_length 8 _
  kstep
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hbx, hbp, hrsp, rt, BitVec.add_comm take, -BitVec.toInt_add]; exact h1
  case h_len => exact Int.toBytes_length 8 _
  kstep
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hbx, hbp, hrsp, rt, e1, BitVec.add_comm take, -BitVec.toInt_add]; exact h2
  case h_len => exact Int.toBytes_length 8 _
  kstep
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hbx, hbp, hrsp, rt, e1, e2, BitVec.add_comm take, -BitVec.toInt_add]; exact h3
  case h_len => exact Int.toBytes_length 8 _
  kstep
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hbx, hbp, hrsp, rt, e1, e2, e3, BitVec.add_comm take, -BitVec.toInt_add]; exact h4
  case h_len => exact Int.toBytes_length 8 _
  kstep 0
  tactic =>
  refine .done _ ⟨?_, ?_, rfl, ?_, ?_, ?_, ?_, rfl, rfl, rfl, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl ra.toBitVec, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true }) [hrsp, e1, e2, e3]
  · simp [h12]
  · simp [rt]
  · simp [rt]
  · simp [rt]
  · simp (config := { zetaDelta := true }) [hbx, hbp, rt, BitVec.add_comm take, -BitVec.toInt_add]; exact hs

theorem split3 (p : BitVec 64) (a b : List UInt8) (n : Nat) (h : a.length + b.length < 2 ^ 64)
    (hn : n ≤ b.length) :
    Eq ((a ++ b).At p) = Eq (a.At p) ⋆ (Eq ((b.take n).At (p + .ofNat 64 a.length)) ⋆
      Eq ((b.drop n).At (p + .ofNat 64 a.length + .ofNat 64 n))) := by
  rw [Mem.At_append_sep a b p (by omega)]
  congr 1
  have := Mem.At_append_sep (b.take n) (b.drop n) (p + .ofNat 64 a.length) (by simp; omega)
  rw [List.take_append_drop, List.length_take, Nat.min_eq_left hn] at this
  exact this

theorem reserve32_lit (r : BitVec 64) :
    Reserve 32 r = Owned 8 (r - 32) ⋆ (Owned 8 (r - 24) ⋆ (Owned 8 (r - 16) ⋆ Owned 8 (r - 8))) := by
  rw [Reserve, show (32 : Nat) = 8 + (8 + (8 + 8)) from rfl, Owned.split 8 _ _ (by omega),
    Owned.split 8 (8+8) _ (by omega), Owned.split 8 8 _ (by omega)]
  have e1 : r - BitVec.ofNat 64 (8 + (8 + (8 + 8))) = r - 32 := by bv_omega
  have e2 : r - 32 + BitVec.ofNat 64 8 = r - 24 := by bv_omega
  have e3 : r - 24 + BitVec.ofNat 64 8 = r - 16 := by bv_omega
  have e4 : r - 16 + BitVec.ofNat 64 8 = r - 8 := by bv_omega
  rw [e1, e2, e3, e4]

/-- Splits the 32-byte reservation into the four slots `sink_write` uses. -/
theorem open_frame (r p : BitVec 64) (ret B C L X : Mem 64 → Prop) (m : Mem 64)
    (hm : m =⋆ ret ⋆ (Reserve 32 r ⋆ (B ⋆ (C ⋆ (L ⋆ X))))) :
    ∃ s0 s1 s2 s3 : List UInt8, s0.length = 8 ∧ s1.length = 8 ∧ s2.length = 8 ∧ s3.length = 8 ∧
      (m =⋆ Eq (s0.At (r - 8#64)) ⋆ (Eq (s1.At (r - 16#64)) ⋆ (Eq (s2.At (r - 24#64)) ⋆
        (Eq (s3.At (r - 32#64)) ⋆ (B ⋆ (C ⋆ (L ⋆ (ret ⋆ X)))))))) := by
  rw [reserve32_lit] at hm
  simp only [sep_assoc] at hm
  rw [sep_comm_l] at hm
  obtain ⟨s3, h3, hm⟩ := Owned.elim hm
  rw [bring3] at hm
  obtain ⟨s2, h2, hm⟩ := Owned.elim hm
  rw [bring4] at hm
  obtain ⟨s1, h1, hm⟩ := Owned.elim hm
  rw [bring5] at hm
  obtain ⟨s0, h0, hm⟩ := Owned.elim hm
  refine ⟨s0, s1, s2, s3, h0, h1, h2, h3, ?_⟩
  have e : ret ⋆ (B ⋆ (C ⋆ (L ⋆ X))) = B ⋆ (C ⋆ (L ⋆ (ret ⋆ X))) := by
    rw [sep_comm_l ret B, sep_comm_l ret C, sep_comm_l ret L]
  rw [e] at hm
  exact hm

/-- Gives the four slots and the return cell back as owned bytes. -/
theorem close_frame (r vbx vbp v12 : BitVec 64) (ra : Int64) (B C L Y : Mem 64 → Prop) (m : Mem 64)
    (hm : m =⋆ L ⋆ (Word vbx (r - 24#64) ⋆ (Word vbp (r - 16#64) ⋆ (Word v12 (r - 8#64) ⋆
      (RetCell ra r ⋆ (Owned 8 (r - 32#64) ⋆ (B ⋆ (C ⋆ Y)))))))) :
    m =⋆ Owned 8 r ⋆ (Reserve 32 r ⋆ ((B ⋆ (C ⋆ L)) ⋆ Y)) := by
  have own : ∀ v a, ∀ x, Word v a x → Owned 8 a x := fun v a x hx => ⟨_, Int.toBytes_length 8 _, hx⟩
  have h2 : m =⋆ L ⋆ (Owned 8 (r - 24#64) ⋆ (Owned 8 (r - 16#64) ⋆ (Owned 8 (r - 8#64) ⋆
      (Owned 8 r ⋆ (Owned 8 (r - 32#64) ⋆ (B ⋆ (C ⋆ Y))))))) :=
    sep_mono (fun _ h => h) (fun _ h => sep_mono (own _ _) (fun _ h => sep_mono (own _ _)
      (fun _ h => sep_mono (own _ _) (fun _ h => sep_mono (own _ _) (fun _ h => h) h) h) h) h) hm
  rw [reserve32_lit]
  exact mem_perm h2 (by ac_rfl)

section Perm
variable (a b c d e f g h i j k l : Mem 64 → Prop)
theorem perm_entry : a ⋆ (b ⋆ ((c ⋆ (d ⋆ e)) ⋆ ((f ⋆ (g ⋆ h)) ⋆ ((i ⋆ j) ⋆ k)))) =
    a ⋆ (b ⋆ (c ⋆ (d ⋆ (e ⋆ (g ⋆ (i ⋆ (f ⋆ (h ⋆ (j ⋆ k))))))))) := by ac_rfl
theorem perm_call : a ⋆ (b ⋆ (c ⋆ (d ⋆ (e ⋆ (f ⋆ (g ⋆ (h ⋆ (i ⋆ (j ⋆ k))))))))) =
    a ⋆ (i ⋆ (j ⋆ (g ⋆ (b ⋆ (c ⋆ (d ⋆ (h ⋆ (e ⋆ (f ⋆ k))))))))) := by ac_rfl
theorem perm_back : a ⋆ (b ⋆ (c ⋆ (d ⋆ (e ⋆ (f ⋆ (g ⋆ (h ⋆ (i ⋆ (j ⋆ k))))))))) =
    d ⋆ (e ⋆ (f ⋆ (g ⋆ (h ⋆ (a ⋆ (i ⋆ (j ⋆ (b ⋆ (c ⋆ k))))))))) := by ac_rfl
theorem perm_final : a ⋆ (b ⋆ (c ⋆ (d ⋆ (e ⋆ (f ⋆ (g ⋆ (h ⋆ i))))))) =
    a ⋆ (b ⋆ (c ⋆ ((f ⋆ (d ⋆ g)) ⋆ ((e ⋆ h) ⋆ i)))) := by ac_rfl
end Perm

theorem reserve32_eq' (r : BitVec 64) :
    Reserve 32 r = Owned 8 (r - 32#64) ⋆ (Owned 8 (r - 24#64) ⋆ (Owned 8 (r - 16#64) ⋆ Owned 8 (r - 8#64))) := by
  rw [Reserve, show (32 : Nat) = 8 + (8 + (8 + 8)) from rfl, Owned.split 8 _ _ (by omega),
    Owned.split 8 (8+8) _ (by omega), Owned.split 8 8 _ (by omega)]
  have e1 : r - BitVec.ofNat 64 (8 + (8 + (8 + 8))) = r - 32#64 := by bv_omega
  have e2 : r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 := by bv_omega
  have e3 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by bv_omega
  have e4 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by bv_omega
  rw [e1, e2, e3, e4]

theorem src_to_call (ext : Program) [WellFormedLayout (readRangeAsm ++ (Headers (Helpers (Put ext))))] (s : MachineData) (s0 s1 s3 : List UInt8)
   (buf len off room take : BitVec 64) (R : Mem 64 → Prop) (post : MachineState → Prop)
   (h0 : s0.length = 8) (h1 : s1.length = 8) (h3 : s3.length = 8)
   (hle : off.toNat ≤ len.toNat)
   (hroom : s.regs.rsi.toBitVec * s.regs.rdx.toBitVec = room)
   (htake : take.toNat = min room.toNat (len.toNat - off.toNat))
   (hm : s.dmem =⋆ Eq (s0.At (s.regs.rsp.toBitVec - 8#64)) ⋆ (Eq (s1.At (s.regs.rsp.toBitVec - 16#64)) ⋆
     (Eq (s3.At (s.regs.rsp.toBitVec - 32#64)) ⋆ (Word buf s.regs.rcx.toBitVec ⋆
      (Word len (s.regs.rcx.toBitVec + 8#64) ⋆ (Word off (s.regs.rcx.toBitVec + 16#64) ⋆ R))))))
   (hk : ∀ st : MachineData, st.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 32#64 →
     st.regs.rbp.toBitVec = s.regs.rcx.toBitVec → st.regs.rbx.toBitVec = take →
     st.regs.rdi.toBitVec = s.regs.rdi.toBitVec → st.regs.rsi.toBitVec = buf + off →
     st.regs.rdx.toBitVec = take → st.regs.r12 = s.regs.r12 →
     st.regs.r13 = s.regs.r13 → st.regs.r14 = s.regs.r14 → st.regs.r15 = s.regs.r15 → st.df = s.df →
     (st.dmem =⋆ RetCell (pcAt (Headers (Helpers (Put ext))) 1155) (s.regs.rsp.toBitVec - 32#64) ⋆
       (Word s.regs.rbx.toBitVec (s.regs.rsp.toBitVec - 16#64) ⋆ (Word s.regs.rbp.toBitVec (s.regs.rsp.toBitVec - 8#64) ⋆
       (Word buf s.regs.rcx.toBitVec ⋆ (Word len (s.regs.rcx.toBitVec + 8#64) ⋆
       (Word off (s.regs.rcx.toBitVec + 16#64) ⋆ R)))))) →
     Runs (Headers (Helpers (Put ext))) st (entry (Headers (Helpers (Put ext))) "memcpy") post) :
   Runs (Headers (Helpers (Put ext))) s (pcAt (Headers (Helpers (Put ext))) 1141) post := by
  have hm0 := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, h0⟩ s.regs.rbp.toBitVec.toInt
  rw [sep_comm_l] at hm0
  have hm1 := Mem.storeInt_sep _ 8 _ _ _ ⟨hm0, h1⟩ s.regs.rbx.toBitVec.toInt
  have hret := hm1; rw [bring3] at hret
  have hbuf := hm1; rw [bring4] at hbuf
  have hlen := hm1; rw [bring5] at hlen
  have hoff := hm1; rw [bring6] at hoff
  have e1 := sub8_sub8 s.regs.rsp.toBitVec 8#64 16#64 rfl
  have e3 : BitVec.ofNat 64 ((18446744073709551600 + s.regs.rsp.toNat) % 18446744073709551616) - 8#64 - 8#64 =
      s.regs.rsp.toBitVec - 32#64 := by
    have : s.regs.rsp.toNat = s.regs.rsp.toBitVec.toNat := rfl
    have := s.regs.rsp.toBitVec.isLt
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have hpush := Mem.storeInt_sep _ 8 _ _ _ ⟨hret, h3⟩ (pcAt (Headers (Helpers (Put ext))) 1155).toBitVec.toInt
  have hsub : BitVec.ofNat 64 ((18446744073709551616 - off.toNat + len.toNat) % 18446744073709551616) = len - off := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hadd : BitVec.ofNat 64 ((buf.toNat + off.toNat) % 18446744073709551616) = buf + off := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have htk : (if (len - off - room).unsigned = (len - off).unsigned - room.unsigned ∧ ¬len - off - room = 0#64
      then room else len - off) = take := by
    apply BitVec.eq_of_toNat_eq; rw [clamp_eq, htake, BitVec.toNat_sub_of_le hle]
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [e1]; exact hm0
  case h_len => exact h1
  kstep 3
  case h_mem => tactic => simp (config := { zetaDelta := true }) [e1]; exact hoff
  case h_len => exact Int.toBytes_length 8 _
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [e1]; exact hlen
  case h_len => exact Int.toBytes_length 8 _
  kstep 5
  case h_mem => tactic => simp (config := { zetaDelta := true }) [e1]; exact hbuf
  case h_len => exact Int.toBytes_length 8 _
  kstep 3
  case h_mem => tactic => simp (config := { zetaDelta := true }) [e1, e3]; exact hret
  case h_len => exact h3
  kstep 0
  tactic =>
  apply hk
  all_goals first | rfl | skip
  all_goals simp (config := { zetaDelta := true }) [e1, e3, rt, hroom, htk]
  all_goals first | exact hpush | exact hadd | (rw [hsub]; exact htk) | skip

theorem src_from_call (ext : Program) [WellFormedLayout (readRangeAsm ++ (Headers (Helpers (Put ext))))] (t : MachineData)
   (r c take off vbx vbp : BitVec 64) (ra : Int64) (R : Mem 64 → Prop)
   (hrsp : t.regs.rsp.toBitVec = r - 24#64) (hbp : t.regs.rbp.toBitVec = c) (hbx : t.regs.rbx.toBitVec = take)
   (hm : t.dmem =⋆ Word off (c + 16#64) ⋆ (Word vbx (r - 16#64) ⋆ (Word vbp (r - 8#64) ⋆ (RetCell ra r ⋆ R)))) :
   Eventually (step1 (readRangeAsm ++ (Headers (Helpers (Put ext)))).toExecutable) (fun st => st.pc = ra ∧
      st.data.regs.rsp.toBitVec = r + 8#64 ∧ st.data.df = t.df ∧ st.data.regs.rax.toBitVec = take ∧
      st.data.regs.rbx.toBitVec = vbx ∧ st.data.regs.rbp.toBitVec = vbp ∧ st.data.regs.r12 = t.regs.r12 ∧
      st.data.regs.r13 = t.regs.r13 ∧ st.data.regs.r14 = t.regs.r14 ∧ st.data.regs.r15 = t.regs.r15 ∧
      (st.data.dmem =⋆ Word (off + take) (c + 16#64) ⋆ (Word vbx (r - 16#64) ⋆ (Word vbp (r - 8#64) ⋆ (RetCell ra r ⋆ R)))))
    ⟨t, pcAt (Headers (Helpers (Put ext))) 1155⟩ := by
  have e1 : r - 24#64 + 8#64 = r - 16#64 := add8 r 16#64 24#64 rfl
  have e2 : r - 16#64 + 8#64 = r - 8#64 := add8 r 8#64 16#64 rfl
  have e4 : 8#64 + BitVec.ofNat 64 ((18446744073709551592 + r.toNat) % 18446744073709551616) = r - 16#64 := by bv_omega
  have e3 : r - 8#64 + 8#64 = r := BitVec.sub_add_cancel r 8#64
  have hs := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, Int.toBytes_length 8 _⟩ (off + take).toInt
  have h1 := hs; rw [sep_comm_l] at h1
  have h2 := hs; rw [bring3] at h2
  have h3 := hs; rw [bring4] at h3
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hbp]; exact hm
  case h_len => exact Int.toBytes_length 8 _
  kstep
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hbp]; exact hm
  case h_len => exact Int.toBytes_length 8 _
  kstep 3
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hbx, hbp, hrsp, rt, e4, BitVec.add_comm take, -BitVec.toInt_add]; exact h1
  case h_len => exact Int.toBytes_length 8 _
  kstep
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hbx, hbp, hrsp, rt, e4, e2, BitVec.add_comm take, -BitVec.toInt_add]; exact h2
  case h_len => exact Int.toBytes_length 8 _
  kstep
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hbx, hbp, hrsp, rt, e4, e2, e3, BitVec.add_comm take, -BitVec.toInt_add]; exact h3
  case h_len => exact Int.toBytes_length 8 _
  kstep 0
  tactic =>
  refine .done _ ⟨?_, ?_, rfl, ?_, ?_, ?_, rfl, rfl, rfl, rfl, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl ra.toBitVec, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true }) [hrsp, e4, e2, e3]
  · simp [hbx]
  · simp [rt]
  · simp [rt]
  · simp (config := { zetaDelta := true }) [hbx, hbp, rt, BitVec.add_comm take, -BitVec.toInt_add]; exact hs

/-- What is assumed about libc's `memcpy` when a callback calls it: it copies `n` bytes. It
    has its own bound `m` on the stack, because it runs while libcurl does. -/
def Copy (w : World) (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (m : Nat) : Prop :=
  ∀ src : List UInt8, src.length < 2 ^ 64 → FnAt ext w.lib m (entry ext "memcpy")
    (fun t P => t.regs.rdx.toBitVec.toNat = src.length ∧ P = Owned src.length t.regs.rdi.toBitVec ⋆ Eq (src.At t.regs.rsi.toBitVec))
    (fun t _ Q => Q = Eq (src.At t.regs.rdi.toBitVec) ⋆ Eq (src.At t.regs.rsi.toBitVec))

/-- The function at `a` is a write callback that does `sinkStep`: `rdi` is the chunk,
    `rsi * rdx` its size, and `rcx` the `struct mem_sink`. The buffer holds `acc` and then
    `free` unused bytes. -/
def Appends (w : World) (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (d : Nat) (a : Int64) : Prop :=
  ∀ (buf : BitVec 64) (acc free chunk : List UInt8), acc.length + free.length < 2 ^ 64 → chunk.length < 2 ^ 64 →
    FnAt ext w.lib d a
    (fun t P => t.regs.rsi.toNat * t.regs.rdx.toNat = chunk.length ∧
      P = Sink t.regs.rcx.toBitVec buf (acc.length + free.length) acc.length ⋆ (Eq ((acc ++ free).At buf) ⋆ Eq (chunk.At t.regs.rdi.toBitVec)))
    (fun t s Q => s.regs.rax.toBitVec = .ofNat 64 chunk.length ∧ ∃ free' : List UInt8,
      (sinkStep (acc.length + free.length) acc chunk).length + free'.length = acc.length + free.length ∧
      Q = Sink t.regs.rcx.toBitVec buf (acc.length + free.length) (sinkStep (acc.length + free.length) acc chunk).length ⋆
        (Eq ((sinkStep (acc.length + free.length) acc chunk ++ free').At buf) ⋆ Eq (chunk.At t.regs.rdi.toBitVec)))

/-- The function at `a` is a read callback that does `srcStep`: `rdi` is where to put the
    bytes, `rsi * rdx` the room there, and `rcx` the `struct mem_src`. -/
def HandsOver (w : World) (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (d : Nat) (a : Int64) : Prop :=
  ∀ (buf : BitVec 64) (data old : List UInt8) (off : Nat), off ≤ data.length → data.length < 2 ^ 64 → old.length < 2 ^ 64 →
    FnAt ext w.lib d a
    (fun t P => t.regs.rsi.toNat * t.regs.rdx.toNat = old.length ∧
      P = Src t.regs.rcx.toBitVec buf data.length off ⋆ (Eq (data.At buf) ⋆ Eq (old.At t.regs.rdi.toBitVec)))
    (fun t s Q => s.regs.rax.toBitVec = .ofNat 64 (srcStep data off old.length).length ∧
      Q = Src t.regs.rcx.toBitVec buf data.length (off + (srcStep data off old.length).length) ⋆ (Eq (data.At buf) ⋆
        Eq ((srcStep data off old.length ++ old.drop (srcStep data off old.length).length).At t.regs.rdi.toBitVec)))

/-- `memcpy`'s stack is below the 32 bytes that each callback uses. -/
theorem reserve_callback (m : Nat) (r : BitVec 64) (hm : m ≤ 2 ^ 34) : Reserve (m + 32) r = Reserve m (r - 32#64) ⋆ Reserve 32 r := by
  have a0 : r - BitVec.ofNat 64 (m + 32) = r - 32#64 - BitVec.ofNat 64 m := by rw [BitVec.ofNat_add]; bv_omega
  have a1 : r - 32#64 - BitVec.ofNat 64 m + BitVec.ofNat 64 m = r - 32#64 := BitVec.sub_add_cancel _ _
  show Owned (m + 32) _ = _
  rw [a0, Owned.split m _ _ (by omega), a1]

/-- The call of `memcpy` in a callback. -/
theorem copy_call {w : World} {ext : Program} [WellFormedLayout (readRangeAsm ++ ext)] {m : Nat} (h : Copy w ext m)
    (dp sp r : BitVec 64) (dst src : List UInt8) (n : Nat) (hn : n < 2 ^ 64) (R : Mem 64 → Prop) (ra : Int64) (st : MachineData)
    (hal : r.toNat % 16 = 8) (hrsp : st.regs.rsp.toBitVec = r - 32#64) (hdf : st.df = false)
    (hm : st.dmem =⋆ RetCell ra (r - 32#64) ⋆ (Reserve m (r - 32#64) ⋆ (Eq (dst.At dp) ⋆ (Eq (src.At sp) ⋆ (w.lib ⋆ R)))))
    (hdi : st.regs.rdi.toBitVec = dp) (hsi : st.regs.rsi.toBitVec = sp)
    (hdx : st.regs.rdx.toBitVec.toNat = n) (hd : dst.length = n) (hs : src.length = n) :
    Runs ext st (entry ext "memcpy") (fun s => s.pc = ra ∧
      s.data.regs.rsp.toBitVec = r - 32#64 + 8 ∧ s.data.df = false ∧ SavedRegs st s.data ∧
      (s.data.dmem =⋆ Owned 8 (r - 32#64) ⋆ (Reserve m (r - 32#64) ⋆ (Eq (src.At dp) ⋆ (Eq (src.At sp) ⋆ (w.lib ⋆ R)))))) := by
  subst hdi hsi hs
  have hal' : EntryAligned st := by
    show st.regs.rsp.toBitVec.toNat % 16 = 8
    clear hm; rw [hrsp]; bv_omega
  refine eventually_weaken _ _ _ _ ?_ (h src hn st ra _ R ⟨hdx, rfl⟩ ⟨hal', hdf, ?_⟩)
  · rintro s ⟨hpc, Q, rfl, h1, h2, h3, h4⟩
    rw [hrsp] at h1 h4
    exact ⟨hpc, h1, h2, h3, mem_perm h4 (by ac_rfl)⟩
  · rw [hrsp]
    refine mem_perm (Owned.intro (mem_perm (Q := Eq (dst.At st.regs.rdi.toBitVec) ⋆ (RetCell ra (r - 32#64) ⋆ (Reserve m (r - 32#64) ⋆
      (Eq (src.At st.regs.rsi.toBitVec) ⋆ (w.lib ⋆ R))))) hm (by ac_rfl)) hd) (by ac_rfl)

end LeanS3Kraken.Refinement
