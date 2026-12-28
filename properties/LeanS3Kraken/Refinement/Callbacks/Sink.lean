module

/-
The compiled `sink_write` (`kraken/pinned/sink_write.S`): whatever chunk libcurl calls it with, it
appends the chunk to the buffer, cut off at the capacity, and updates the length. It writes nothing else.
-/
import Kraken.SeparationTactics
import Kraken.Tactics
import Kraken.X64.Parser
import Kraken.X64.Sep
import Std.Tactic.BVDecide
public import LeanS3Kraken.Refinement.Callbacks.Steps

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Parser Kraken.X64.Stack Kraken.X64.SysV Std.ExtHashMap

@[expose] public section

namespace LeanS3Kraken.Refinement

open LeanS3Kraken.Implementation (sinkStep)

set_option maxRecDepth 20000 in
/-- A leading label takes no space. -/
theorem sink_write_entry (ext : Program) (other : ByteArray) [WellFormedLayout (readRangeAsm ++ (Headers (Helpers (Put (Pooled (Keys (.byteArray other :: (sinkWriteAsm ++ ext))))))))] :
    entry (Headers (Helpers (Put (Pooled (Keys (.byteArray other :: (sinkWriteAsm ++ ext))))))) "sink_write" = pcAt (Headers (Helpers (Put (Pooled (Keys (.byteArray other :: (sinkWriteAsm ++ ext))))))) 1385 := by
  have h := Kraken.Executable.addrOf_succ (e := (readRangeAsm ++ (Headers (Helpers (Put (Pooled (Keys (.byteArray other :: (sinkWriteAsm ++ ext)))))))).toExecutable) (n := 1384) (c := ⟨.label "sink_write", 0⟩)
    (by simp only [Kraken.Layout.apply, List.getElem?_mapIdx]; rfl)
  exact (Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf (by rfl))).trans (h.trans (Int64.add_zero _)).symm

/-- **The compiled `sink_write`** does `sinkStep`. `other` is the machine code between
    `load_creds` and `sink_write` in the library, which these proofs do not use. -/
theorem sink_write_correct (ext : Program) (other : ByteArray) [WellFormedLayout (readRangeAsm ++ (Headers (Helpers (Put (Pooled (Keys (.byteArray other :: (sinkWriteAsm ++ ext))))))))] (w : World) {m : Nat} (hm34 : m ≤ 2 ^ 34)
    (mc : Copy w (Headers (Helpers (Put (Pooled (Keys (.byteArray other :: (sinkWriteAsm ++ ext))))))) m) : Appends w (Headers (Helpers (Put (Pooled (Keys (.byteArray other :: (sinkWriteAsm ++ ext))))))) (m + 32) (entry (Headers (Helpers (Put (Pooled (Keys (.byteArray other :: (sinkWriteAsm ++ ext))))))) "sink_write") := by
  rw [sink_write_entry]
  intro buf acc free chunk hcap hchunk t ra P R0 ⟨hprod, hP⟩ ⟨hal, hdf, hmem⟩
  subst hP
  obtain ⟨p, hcx0⟩ : ∃ p, t.regs.rcx.toBitVec = p := ⟨_, rfl⟩
  obtain ⟨src, hdi0⟩ : ∃ p, t.regs.rdi.toBitVec = p := ⟨_, rfl⟩
  dsimp only
  rw [hcx0, hdi0] at hmem ⊢
  obtain ⟨R, hR⟩ : ∃ R, R = Reserve m (t.regs.rsp.toBitVec - 32#64) ⋆ (w.lib ⋆ R0) := ⟨_, rfl⟩
  replace hmem := mem_perm (Q := RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve 32 t.regs.rsp.toBitVec ⋆ (Sink p buf (acc.length + free.length) acc.length ⋆
    (Eq ((acc ++ free).At buf) ⋆ (Eq (chunk.At src) ⋆ R))))) hmem (by rw [hR, reserve_callback m _ hm34]; ac_rfl)
  obtain ⟨n, hn⟩ : ∃ n, n = min chunk.length free.length := ⟨_, rfl⟩
  have hnf : n ≤ free.length := by omega
  have hnc : n ≤ chunk.length := by omega
  have hnlt : n < 2 ^ 64 := by omega
  have hB := split3 buf acc free n hcap hnf
  have hC : Eq (chunk.At src) = Eq ((chunk.take n).At src) ⋆ Eq ((chunk.drop n).At (src + .ofNat 64 n)) := by
    have := Mem.At_append_sep (chunk.take n) (chunk.drop n) src (by simp; omega)
    rwa [List.take_append_drop, List.length_take, Nat.min_eq_left hnc] at this
  have hstep : sinkStep (acc.length + free.length) acc chunk = acc ++ chunk.take n := by
    rw [sinkStep, Nat.add_sub_cancel_left]; congr 1; rw [List.take_eq_take_iff]; omega
  have hlen' : (acc ++ chunk.take n).length = acc.length + n := by
    rw [List.length_append, List.length_take, Nat.min_eq_left hnc]
  have hB' : Eq (((acc ++ chunk.take n) ++ free.drop n).At buf) = Eq (acc.At buf) ⋆
      (Eq ((chunk.take n).At (buf + .ofNat 64 acc.length)) ⋆
        Eq ((free.drop n).At (buf + .ofNat 64 acc.length + .ofNat 64 n))) := by
    have := split3 buf acc (chunk.take n ++ free.drop n) n (by simp; omega) (by simp; omega)
    rwa [← List.append_assoc, List.take_left' (by simp; omega), List.drop_left' (by simp; omega)] at this
  generalize hZ : (Eq ((free.drop n).At (buf + .ofNat 64 acc.length + .ofNat 64 n)) : Mem 64 → Prop) = Z at *
  generalize hW : (Eq ((chunk.drop n).At (src + .ofNat 64 n)) : Mem 64 → Prop) = W at *
  generalize hA : (Eq (acc.At buf) : Mem 64 → Prop) = A at *
  rw [hB, hC] at hmem
  have hmem1 : t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve 32 t.regs.rsp.toBitVec ⋆
      (Word buf p ⋆ (Word (.ofNat 64 (acc.length + free.length)) (p + 8#64) ⋆
      (Word (.ofNat 64 acc.length) (p + 16#64) ⋆
      (Eq ((free.take n).At (buf + .ofNat 64 acc.length)) ⋆ (Eq ((chunk.take n).At src) ⋆
      (A ⋆ (Z ⋆ (W ⋆ R))))))))) := mem_perm hmem (by simp only [Sink]; ac_rfl)
  obtain ⟨s0, s1, s2, s3, h0, h1, h2, h3, hm⟩ := open_frame _ p _ _ _ _ _ _ hmem1
  subst hcx0
  refine sink_to_call ext other t s0 s1 s2 s3 buf (.ofNat 64 (acc.length + free.length)) (.ofNat 64 acc.length)
    (.ofNat 64 chunk.length) (.ofNat 64 n) _ _ h0 h1 h2 h3 ?_ ?_ ?_ hm ?_
  · rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hcap]; omega
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat]
    exact congrArg (· % 2 ^ 64) hprod
  · simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hnlt, Nat.mod_eq_of_lt hchunk, Nat.mod_eq_of_lt hcap,
      Nat.mod_eq_of_lt (show acc.length < 2 ^ 64 by omega)]
    omega
  intro st hrsp hbx hbp h12 hdi hsi hdx h13 h14 h15 hdf' hm
  have hC' := hC
  clear hmem hmem1 hB hC
  refine eventually_trans _ _ _ _ (copy_call mc (buf + .ofNat 64 acc.length) src t.regs.rsp.toBitVec (free.take n) (chunk.take n) n hnlt
      (Word (.ofNat 64 acc.length) (t.regs.rcx.toBitVec + 16#64) ⋆
      (Word t.regs.rbx.toBitVec (t.regs.rsp.toBitVec - 24#64) ⋆
      (Word t.regs.rbp.toBitVec (t.regs.rsp.toBitVec - 16#64) ⋆
      (Word t.regs.r12.toBitVec (t.regs.rsp.toBitVec - 8#64) ⋆
      (RetCell ra t.regs.rsp.toBitVec ⋆ (Word buf t.regs.rcx.toBitVec ⋆
      (Word (.ofNat 64 (acc.length + free.length)) (t.regs.rcx.toBitVec + 8#64) ⋆ (A ⋆ (Z ⋆ (W ⋆ R0))))))))))
      (pcAt (Headers (Helpers (Put (Pooled (Keys (.byteArray other :: (sinkWriteAsm ++ ext))))))) 1405) st hal hrsp (hdf'.trans hdf) ?_ hdi (hsi.trans hdi0) ?_ ?_ ?_) ?_
  · rw [hR] at hm; exact mem_perm hm (by ac_rfl)
  · rw [hdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnlt]
  · simp; omega
  · simp; omega
  rintro ⟨u, pc⟩ ⟨hpc, hursp, hudf, ⟨hubx, hubp, hu12, hu13, hu14, hu15⟩, hum⟩
  dsimp only at hpc hursp hudf hubx hubp hu12 hu13 hu14 hu15 hum
  subst hpc
  replace hum := mem_perm (Q := Owned 8 (t.regs.rsp.toBitVec - 32#64) ⋆ (Eq ((chunk.take n).At (buf + .ofNat 64 acc.length)) ⋆ (Eq ((chunk.take n).At src) ⋆
    (Word (.ofNat 64 acc.length) (t.regs.rcx.toBitVec + 16#64) ⋆ (Word t.regs.rbx.toBitVec (t.regs.rsp.toBitVec - 24#64) ⋆
    (Word t.regs.rbp.toBitVec (t.regs.rsp.toBitVec - 16#64) ⋆ (Word t.regs.r12.toBitVec (t.regs.rsp.toBitVec - 8#64) ⋆
    (RetCell ra t.regs.rsp.toBitVec ⋆ (Word buf t.regs.rcx.toBitVec ⋆ (Word (.ofNat 64 (acc.length + free.length)) (t.regs.rcx.toBitVec + 8#64) ⋆
    (A ⋆ (Z ⋆ (W ⋆ R))))))))))))) hum (by rw [hR]; ac_rfl)
  refine eventually_weaken _ _ _ _ ?_ (sink_from_call ext other u t.regs.rsp.toBitVec t.regs.rcx.toBitVec (.ofNat 64 n)
    (.ofNat 64 chunk.length) (.ofNat 64 acc.length) t.regs.rbx.toBitVec t.regs.rbp.toBitVec
    t.regs.r12.toBitVec ra (Owned 8 (t.regs.rsp.toBitVec - 32#64) ⋆ (Word buf t.regs.rcx.toBitVec ⋆
      (Word (.ofNat 64 (acc.length + free.length)) (t.regs.rcx.toBitVec + 8#64) ⋆
      (Eq ((chunk.take n).At (buf + .ofNat 64 acc.length)) ⋆ (Eq ((chunk.take n).At src) ⋆
      (A ⋆ (Z ⋆ (W ⋆ R))))))))
    (hursp.trans (add8 _ 24#64 32#64 rfl)) (by rw [hubx]; exact hbx) (by rw [hubp]; exact hbp)
    (by rw [hu12]; exact h12) (mem_perm hum (by ac_rfl)))
  rintro s ⟨hpc, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  refine ⟨hpc, _, ⟨h3, free.drop n, ?_, rfl⟩, h1, h2.trans hudf, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hstep, hlen', List.length_drop]; omega
  · exact UInt64.eq_of_toBitVec_eq h4
  · exact UInt64.eq_of_toBitVec_eq h5
  · exact UInt64.eq_of_toBitVec_eq h6
  · exact h7.trans (hu13.trans h13)
  · exact h8.trans (hu14.trans h14)
  · exact h9.trans (hu15.trans h15)
  · rw [hstep, hlen', hB', hC']
    have hl : (BitVec.ofNat 64 acc.length + BitVec.ofNat 64 n) = BitVec.ofNat 64 (acc.length + n) :=
      (BitVec.ofNat_add ..).symm
    rw [hl] at h10
    exact mem_perm (close_frame _ _ _ _ _ _ _ _ _ _ h10) (by rw [hR, reserve_callback m _ hm34]; simp only [Sink]; ac_rfl)

end LeanS3Kraken.Refinement
