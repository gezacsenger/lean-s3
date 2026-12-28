module

/-
The compiled `src_read` (`kraken/pinned/src_read.S`): given room for some bytes, it writes the next
bytes of the body there, as many as fit or are left, moves its offset past them, and returns their number.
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
theorem src_read_entry (ext : Program) [WellFormedLayout (readRangeAsm ++ (Headers (Helpers (Put ext))))] :
    entry (Headers (Helpers (Put ext))) "src_read" = pcAt (Headers (Helpers (Put ext))) 1141 := by
  have h := Kraken.Executable.addrOf_succ (e := (readRangeAsm ++ (Headers (Helpers (Put ext)))).toExecutable) (n := 1140) (c := ⟨.label "src_read", 0⟩)
    (by simp only [Kraken.Layout.apply, List.getElem?_mapIdx]; rfl)
  exact (Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf (by rfl))).trans (h.trans (Int64.add_zero _)).symm

/-- **The compiled `src_read`** does `srcStep`. -/
theorem src_read_correct (ext : Program) [WellFormedLayout (readRangeAsm ++ (Headers (Helpers (Put ext))))] (w : World) {m : Nat} (hm34 : m ≤ 2 ^ 34)
    (mc : Copy w (Headers (Helpers (Put ext))) m) : HandsOver w (Headers (Helpers (Put ext))) (m + 32) (entry (Headers (Helpers (Put ext))) "src_read") := by
  rw [src_read_entry]
  intro buf data old off hoff hdata hold t ra P R0 ⟨hprod, hP⟩ ⟨hal, hdf, hmem⟩
  subst hP
  obtain ⟨p, hcx0⟩ : ∃ p, t.regs.rcx.toBitVec = p := ⟨_, rfl⟩
  obtain ⟨dst, hdi0⟩ : ∃ p, t.regs.rdi.toBitVec = p := ⟨_, rfl⟩
  dsimp only
  rw [hcx0, hdi0] at hmem ⊢
  obtain ⟨R, hR⟩ : ∃ R, R = Reserve m (t.regs.rsp.toBitVec - 32#64) ⋆ (w.lib ⋆ R0) := ⟨_, rfl⟩
  replace hmem := mem_perm (Q := RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve 32 t.regs.rsp.toBitVec ⋆ (Src p buf data.length off ⋆
    (Eq (data.At buf) ⋆ (Eq (old.At dst) ⋆ R))))) hmem (by rw [hR, reserve_callback m _ hm34]; ac_rfl)
  obtain ⟨c, hc⟩ : ∃ c, c = srcStep data off old.length := ⟨_, rfl⟩
  have hn : c.length = min old.length (data.length - off) := by rw [hc, srcStep]; simp
  rw [← hc]
  obtain ⟨n, hnn⟩ : ∃ n, n = c.length := ⟨_, rfl⟩
  have hc' : (data.drop off).take n = c := by
    rw [hnn, hc, srcStep]; exact List.take_eq_take_iff.mpr (by simp)
  have hD := split3 buf (data.take off) (data.drop off) n (by simp; omega) (by simp; omega)
  rw [List.take_append_drop, hc', show (data.take off).length = off by simp; omega] at hD
  have hO : Eq (old.At dst) = Eq ((old.take n).At dst) ⋆ Eq ((old.drop n).At (dst + .ofNat 64 n)) := by
    have := Mem.At_append_sep (old.take n) (old.drop n) dst (by simp; omega)
    rwa [List.take_append_drop, List.length_take, Nat.min_eq_left (by omega)] at this
  have hO' : Eq ((c ++ old.drop n).At dst) = Eq (c.At dst) ⋆ Eq ((old.drop n).At (dst + .ofNat 64 n)) := by
    rw [Mem.At_append_sep c (old.drop n) dst (by simp; omega), ← hnn]
  rw [← hnn, hO', hD]
  rw [hO, hD] at hmem
  generalize (Eq ((old.drop n).At (dst + .ofNat 64 n)) : Mem 64 → Prop) = Z at *
  generalize (Eq (((data.drop off).drop n).At (buf + .ofNat 64 off + .ofNat 64 n)) : Mem 64 → Prop) = W at *
  generalize (Eq ((data.take off).At buf) : Mem 64 → Prop) = A at *
  subst hcx0 hdi0
  rw [reserve32_eq'] at hmem
  obtain ⟨s0, h0, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (t.regs.rsp.toBitVec - 8#64) ⋆ (Owned 8 (t.regs.rsp.toBitVec - 16#64) ⋆
    (Owned 8 (t.regs.rsp.toBitVec - 32#64) ⋆ (Word buf t.regs.rcx.toBitVec ⋆ (Word (.ofNat 64 data.length) (t.regs.rcx.toBitVec + 8#64) ⋆
    (Word (.ofNat 64 off) (t.regs.rcx.toBitVec + 16#64) ⋆ (Owned 8 (t.regs.rsp.toBitVec - 24#64) ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆
    (A ⋆ (Eq (c.At (buf + .ofNat 64 off)) ⋆ (W ⋆ (Eq ((old.take n).At t.regs.rdi.toBitVec) ⋆ (Z ⋆ R))))))))))))) hmem (by simp only [Src]; ac_rfl))
  obtain ⟨s1, h1, hm⟩ := Owned.elim (mem_perm hm (sep_comm_l _ _ _))
  obtain ⟨s3, h3, hm⟩ := Owned.elim (mem_perm hm (bring3 _ _ _ _))
  refine src_to_call ext t s0 s1 s3 buf (.ofNat 64 data.length) (.ofNat 64 off) (.ofNat 64 old.length) (.ofNat 64 n)
    (Owned 8 (t.regs.rsp.toBitVec - 24#64) ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ (A ⋆ (Eq (c.At (buf + .ofNat 64 off)) ⋆
      (W ⋆ (Eq ((old.take n).At t.regs.rdi.toBitVec) ⋆ (Z ⋆ R))))))) _ h0 h1 h3 ?_ ?_ ?_ (mem_perm hm (by ac_rfl)) ?_
  · simp only [BitVec.toNat_ofNat]; omega
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat]; exact congrArg (· % 2 ^ 64) hprod
  · simp only [BitVec.toNat_ofNat]; omega
  intro st hrsp hbp hbx hdi hsi hdx h12 h13 h14 h15 hdf' hm
  clear hmem hD hO hO'
  refine eventually_trans _ _ _ _ (copy_call mc t.regs.rdi.toBitVec (buf + .ofNat 64 off) t.regs.rsp.toBitVec (old.take n) c n (by omega)
    (Word (.ofNat 64 off) (t.regs.rcx.toBitVec + 16#64) ⋆ (Word t.regs.rbx.toBitVec (t.regs.rsp.toBitVec - 16#64) ⋆
      (Word t.regs.rbp.toBitVec (t.regs.rsp.toBitVec - 8#64) ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆
      (Word buf t.regs.rcx.toBitVec ⋆ (Word (.ofNat 64 data.length) (t.regs.rcx.toBitVec + 8#64) ⋆
      (Owned 8 (t.regs.rsp.toBitVec - 24#64) ⋆ (A ⋆ (W ⋆ (Z ⋆ R0))))))))))
    (pcAt (Headers (Helpers (Put ext))) 1155) st hal hrsp (hdf'.trans hdf) ?_ hdi hsi ?_ ?_ ?_) ?_
  · rw [hR] at hm; exact mem_perm hm (by ac_rfl)
  · rw [hdx, BitVec.toNat_ofNat]; omega
  · simp; omega
  · omega
  rintro ⟨u, pc⟩ ⟨hpc, hursp, hudf, ⟨hubx, hubp, hu12, hu13, hu14, hu15⟩, hum⟩
  dsimp only at hpc hursp hudf hubx hubp hu12 hu13 hu14 hu15 hum
  subst hpc
  refine eventually_weaken _ _ _ _ ?_ (src_from_call ext u t.regs.rsp.toBitVec t.regs.rcx.toBitVec (.ofNat 64 n)
    (.ofNat 64 off) t.regs.rbx.toBitVec t.regs.rbp.toBitVec ra (Owned 8 (t.regs.rsp.toBitVec - 32#64) ⋆
      (Owned 8 (t.regs.rsp.toBitVec - 24#64) ⋆ (Word buf t.regs.rcx.toBitVec ⋆
      (Word (.ofNat 64 data.length) (t.regs.rcx.toBitVec + 8#64) ⋆ (Eq (c.At t.regs.rdi.toBitVec) ⋆
      (Eq (c.At (buf + .ofNat 64 off)) ⋆ (A ⋆ (W ⋆ (Z ⋆ R)))))))))
    (hursp.trans (add8 _ 24#64 32#64 rfl)) (by rw [hubp]; exact hbp) (by rw [hubx]; exact hbx) (mem_perm hum (by rw [hR]; ac_rfl)))
  rintro s ⟨hpc, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  refine ⟨hpc, _, ⟨h3, rfl⟩, h1, h2.trans hudf, ⟨UInt64.eq_of_toBitVec_eq h4, UInt64.eq_of_toBitVec_eq h5, h6.trans (hu12.trans h12),
    h7.trans (hu13.trans h13), h8.trans (hu14.trans h14), h9.trans (hu15.trans h15)⟩, ?_⟩
  rw [show BitVec.ofNat 64 off + BitVec.ofNat 64 n = BitVec.ofNat 64 (off + n) from (BitVec.ofNat_add ..).symm] at h10
  have h10 := word_owned (mem_perm h10 (sep_comm_l _ _ _))
  have h10 := word_owned (mem_perm h10 (bring3 _ _ _ _))
  have h10 := word_owned (mem_perm h10 (bring4 _ _ _ _ _))
  refine mem_perm h10 ?_
  rw [reserve_callback m _ hm34, reserve32_eq', hR]; simp only [Src]; ac_rfl

end LeanS3Kraken.Refinement
