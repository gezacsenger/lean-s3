module

/-
The end of `writeNative`: the status check, the error messages, and freeing everything.
-/
import Kraken.SeparationTactics
import Kraken.Tactics
import Kraken.X64.Parser
import Kraken.X64.Sep
import Std.Tactic.BVDecide
public import LeanS3Kraken.Refinement.Put.Steps

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Parser Kraken.X64.Stack Kraken.X64.SysV Std.ExtHashMap

@[expose] public section

namespace LeanS3Kraken.Refinement

open LeanS3Kraken.Spec LeanS3Kraken.Implementation LeanS3Kraken.Assumptions

set_option maxRecDepth 8000 in
/-- Frees the five blocks and returns. -/
theorem put_release (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put ext)))] {w : World} {d : Nat}
    (out : LibsAfter w (Headers (Helpers (Put ext))) d)
    (t t0 : MachineData) (S E pr pb pk pe x15 pu : BitVec 64) (ra : Int64) (post : MachineState → Prop) (F : Mem 64 → Prop)
    (hal : S.toNat % 16 = 0) (hs : t.regs.rsp.toBitVec = S) (hdf : t.df = false) (hcs : CS t E pr pb pk pe x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Block w pu ⋆ (Block w pb ⋆ (Block w pk ⋆ (Block w pr ⋆ (Block w pe ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (w.lib ⋆ (F)))))))))))))))))
    (hk : ∀ (s : MachineData), CS s t0.regs.rbx.toBitVec t0.regs.rbp.toBitVec t0.regs.r12.toBitVec t0.regs.r13.toBitVec t0.regs.r14.toBitVec t0.regs.r15.toBitVec → s.df = false → s.regs.rsp.toBitVec = S + 0x270#64 → 
      (s.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S + 0x238#64) ⋆ (Owned 8 (S + 0x240#64) ⋆ (Owned 8 (S + 0x248#64) ⋆ (Owned 8 (S + 0x250#64) ⋆ (Owned 8 (S + 0x258#64) ⋆ (Owned 8 (S + 0x260#64) ⋆ (Owned 8 (S + 0x268#64) ⋆ (w.lib ⋆ (F)))))))))))) → post ⟨s, ra⟩) :
    Runs (Headers (Helpers (Put ext))) t (pcAt (Headers (Helpers (Put ext))) 968) post := by
  refine pt_968 ext t S E pr pb pk pe x15 pu (Reserve d (S - 8#64) ⋆ (Block w pu ⋆ (Block w pb ⋆ (Block w pk ⋆ (Block w pr ⋆ (Block w pe ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (w.lib ⋆ (F))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t1 hcs hdu hs a1rax a1rdi a1rsi a1rdx a1rcx a1r8 a1r9 hm
  replace hdf := hdu.trans hdf
  replace hm := mem_perm (Q := Word ((pcAt (Headers (Helpers (Put ext))) 971).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((Block w pu) ⋆ (w.lib ⋆ (Word pu (S + 0x8#64) ⋆ (Block w pb ⋆ (Block w pk ⋆ (Block w pr ⋆ (Block w pe ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (F))))))))))))))))) hm (by ac_rfl)
  refine call_at (P := Block w pu) (R := Word pu (S + 0x8#64) ⋆ (Block w pb ⋆ (Block w pk ⋆ (Block w pr ⋆ (Block w pe ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (F))))))))))))) (out.free) S (S - 8#64) rfl hal hs hdf (by rw [a1rdi]) hm ?_
  intro t2 Q hQ hsv hdf hs hm
  replace hcs := hcs.saved hsv
  clear hsv
  rw [hQ] at hm
  rw [emp_sep] at hm
  replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word pu (S + 0x8#64) ⋆ (Block w pb ⋆ (Block w pk ⋆ (Block w pr ⋆ (Block w pe ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (F)))))))))))))))) hm (by ac_rfl)
  refine pt_971 ext t2 S E pr pb pk pe x15 (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word pu (S + 0x8#64) ⋆ (Block w pb ⋆ (Block w pk ⋆ (Block w pr ⋆ (Block w pe ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (F))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t3 hcs hdu hs a3rax a3rdi a3rsi a3rdx a3rcx a3r8 a3r9 hm
  replace hdf := hdu.trans hdf
  replace hm := mem_perm (Q := Word ((pcAt (Headers (Helpers (Put ext))) 973).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((Block w pb) ⋆ (w.lib ⋆ (Word pu (S + 0x8#64) ⋆ (Block w pk ⋆ (Block w pr ⋆ (Block w pe ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (F)))))))))))))))) hm (by ac_rfl)
  refine call_at (P := Block w pb) (R := Word pu (S + 0x8#64) ⋆ (Block w pk ⋆ (Block w pr ⋆ (Block w pe ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (F)))))))))))) (out.free) S (S - 8#64) rfl hal hs hdf (by rw [a3rdi]) hm ?_
  intro t4 Q hQ hsv hdf hs hm
  replace hcs := hcs.saved hsv
  clear hsv
  rw [hQ] at hm
  rw [emp_sep] at hm
  replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word pu (S + 0x8#64) ⋆ (Block w pk ⋆ (Block w pr ⋆ (Block w pe ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (F))))))))))))))) hm (by ac_rfl)
  refine pt_973 ext t4 S E pr pb pk pe x15 (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word pu (S + 0x8#64) ⋆ (Block w pk ⋆ (Block w pr ⋆ (Block w pe ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (F)))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t5 hcs hdu hs a5rax a5rdi a5rsi a5rdx a5rcx a5r8 a5r9 hm
  replace hdf := hdu.trans hdf
  replace hm := mem_perm (Q := Word ((pcAt (Headers (Helpers (Put ext))) 975).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((Block w pk) ⋆ (w.lib ⋆ (Word pu (S + 0x8#64) ⋆ (Block w pr ⋆ (Block w pe ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (F))))))))))))))) hm (by ac_rfl)
  refine call_at (P := Block w pk) (R := Word pu (S + 0x8#64) ⋆ (Block w pr ⋆ (Block w pe ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (F))))))))))) (out.free) S (S - 8#64) rfl hal hs hdf (by rw [a5rdi]) hm ?_
  intro t6 Q hQ hsv hdf hs hm
  replace hcs := hcs.saved hsv
  clear hsv
  rw [hQ] at hm
  rw [emp_sep] at hm
  replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word pu (S + 0x8#64) ⋆ (Block w pr ⋆ (Block w pe ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (F)))))))))))))) hm (by ac_rfl)
  refine pt_975 ext t6 S E pr pb pk pe x15 (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word pu (S + 0x8#64) ⋆ (Block w pr ⋆ (Block w pe ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (F))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t7 hcs hdu hs a7rax a7rdi a7rsi a7rdx a7rcx a7r8 a7r9 hm
  replace hdf := hdu.trans hdf
  replace hm := mem_perm (Q := Word ((pcAt (Headers (Helpers (Put ext))) 977).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((Block w pr) ⋆ (w.lib ⋆ (Word pu (S + 0x8#64) ⋆ (Block w pe ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (F)))))))))))))) hm (by ac_rfl)
  refine call_at (P := Block w pr) (R := Word pu (S + 0x8#64) ⋆ (Block w pe ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (F)))))))))) (out.free) S (S - 8#64) rfl hal hs hdf (by rw [a7rdi]) hm ?_
  intro t8 Q hQ hsv hdf hs hm
  replace hcs := hcs.saved hsv
  clear hsv
  rw [hQ] at hm
  rw [emp_sep] at hm
  replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word pu (S + 0x8#64) ⋆ (Block w pe ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (F))))))))))))) hm (by ac_rfl)
  refine pt_977 ext t8 S E pr pb pk pe x15 (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word pu (S + 0x8#64) ⋆ (Block w pe ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (F)))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t9 hcs hdu hs a9rax a9rdi a9rsi a9rdx a9rcx a9r8 a9r9 hm
  replace hdf := hdu.trans hdf
  replace hm := mem_perm (Q := Word ((pcAt (Headers (Helpers (Put ext))) 979).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((Block w pe) ⋆ (w.lib ⋆ (Word pu (S + 0x8#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (F))))))))))))) hm (by ac_rfl)
  refine call_at (P := Block w pe) (R := Word pu (S + 0x8#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (F))))))))) (out.free) S (S - 8#64) rfl hal hs hdf (by rw [a9rdi]) hm ?_
  intro t10 Q hQ hsv hdf hs hm
  replace hcs := hcs.saved hsv
  clear hsv
  rw [hQ] at hm
  rw [emp_sep] at hm
  replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word pu (S + 0x8#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (F)))))))))))) hm (by ac_rfl)
  refine pt_979 ext t10 S t0.regs.rbx.toBitVec t0.regs.rbp.toBitVec t0.regs.r12.toBitVec t0.regs.r13.toBitVec t0.regs.r14.toBitVec t0.regs.r15.toBitVec ra (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word pu (S + 0x8#64) ⋆ (F))))) _ hs (mem_perm hm (by ac_rfl)) ?_
  intro v hcv hdv hsv hax hmv
  rw [← hmv] at hm
  replace hm := Owned.intro (n := 8) (mem_perm (Q := Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word pu (S + 0x8#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (F)))))))))))) hm (by ac_rfl)) (Int.toBytes_length 8 _)
  replace hm := Owned.intro (n := 8) (mem_perm (Q := Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Owned 8 (S + 0x238#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word pu (S + 0x8#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (F)))))))))))) hm (by ac_rfl)) (Int.toBytes_length 8 _)
  replace hm := Owned.intro (n := 8) (mem_perm (Q := Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Owned 8 (S + 0x240#64) ⋆ (Owned 8 (S + 0x238#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word pu (S + 0x8#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (F)))))))))))) hm (by ac_rfl)) (Int.toBytes_length 8 _)
  replace hm := Owned.intro (n := 8) (mem_perm (Q := Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Owned 8 (S + 0x248#64) ⋆ (Owned 8 (S + 0x240#64) ⋆ (Owned 8 (S + 0x238#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word pu (S + 0x8#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (F)))))))))))) hm (by ac_rfl)) (Int.toBytes_length 8 _)
  replace hm := Owned.intro (n := 8) (mem_perm (Q := Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Owned 8 (S + 0x250#64) ⋆ (Owned 8 (S + 0x248#64) ⋆ (Owned 8 (S + 0x240#64) ⋆ (Owned 8 (S + 0x238#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word pu (S + 0x8#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (F)))))))))))) hm (by ac_rfl)) (Int.toBytes_length 8 _)
  replace hm := Owned.intro (n := 8) (mem_perm (Q := Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Owned 8 (S + 0x258#64) ⋆ (Owned 8 (S + 0x250#64) ⋆ (Owned 8 (S + 0x248#64) ⋆ (Owned 8 (S + 0x240#64) ⋆ (Owned 8 (S + 0x238#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word pu (S + 0x8#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (F)))))))))))) hm (by ac_rfl)) (Int.toBytes_length 8 _)
  replace hm := Owned.intro (n := 8) (mem_perm (Q := Word ra.toBitVec (S + 0x268#64) ⋆ (Owned 8 (S + 0x260#64) ⋆ (Owned 8 (S + 0x258#64) ⋆ (Owned 8 (S + 0x250#64) ⋆ (Owned 8 (S + 0x248#64) ⋆ (Owned 8 (S + 0x240#64) ⋆ (Owned 8 (S + 0x238#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word pu (S + 0x8#64) ⋆ (F)))))))))))) hm (by ac_rfl)) (Int.toBytes_length 8 _)
  replace hm := Owned.intro (n := 8) (mem_perm (Q := Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x268#64) ⋆ (Owned 8 (S + 0x260#64) ⋆ (Owned 8 (S + 0x258#64) ⋆ (Owned 8 (S + 0x250#64) ⋆ (Owned 8 (S + 0x248#64) ⋆ (Owned 8 (S + 0x240#64) ⋆ (Owned 8 (S + 0x238#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (F)))))))))))) hm (by ac_rfl)) (Int.toBytes_length 8 _)
  exact hk v hcv (hdv.trans hdf) hsv (mem_perm hm (by ac_rfl))

set_option maxRecDepth 8000 in
/-- Frees the header lines, then the rest. -/
theorem put_cleanup (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put ext)))] {w : World} {d : Nat}
    (out : LibsAfter w (Headers (Helpers (Put ext))) d)
    (t t0 : MachineData) (S E pr pb pk pe x15 pu : BitVec 64) (ra : Int64) (post : MachineState → Prop) (l : BitVec 64) (lines : List (List UInt8)) (F : Mem 64 → Prop)
    (hal : S.toNat % 16 = 0) (hs : t.regs.rsp.toBitVec = S) (hdf : t.df = false) (hcs : CS t E pr pb pk pe x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Word l (S + 0xb8#64) ⋆ (w.Slist l lines ⋆ (Block w pu ⋆ (Block w pb ⋆ (Block w pk ⋆ (Block w pr ⋆ (Block w pe ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (w.lib ⋆ (F)))))))))))))))))))
    (hk : ∀ (s : MachineData), CS s t0.regs.rbx.toBitVec t0.regs.rbp.toBitVec t0.regs.r12.toBitVec t0.regs.r13.toBitVec t0.regs.r14.toBitVec t0.regs.r15.toBitVec → s.df = false → s.regs.rsp.toBitVec = S + 0x270#64 → 
      (s.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S + 0xb8#64) ⋆ (Owned 8 (S + 0x238#64) ⋆ (Owned 8 (S + 0x240#64) ⋆ (Owned 8 (S + 0x248#64) ⋆ (Owned 8 (S + 0x250#64) ⋆ (Owned 8 (S + 0x258#64) ⋆ (Owned 8 (S + 0x260#64) ⋆ (Owned 8 (S + 0x268#64) ⋆ (w.lib ⋆ (F))))))))))))) → post ⟨s, ra⟩) :
    Runs (Headers (Helpers (Put ext))) t (pcAt (Headers (Helpers (Put ext))) 1068) post := by
  refine pt_1068 ext t S E pr pb pk pe x15 l (Reserve d (S - 8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (w.Slist l lines ⋆ (Block w pu ⋆ (Block w pb ⋆ (Block w pk ⋆ (Block w pr ⋆ (Block w pe ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (w.lib ⋆ (F))))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t1 hcs hdu hs a1rax a1rdi a1rsi a1rdx a1rcx a1r8 a1r9 hm
  replace hdf := hdu.trans hdf
  replace hm := mem_perm (Q := Word ((pcAt (Headers (Helpers (Put ext))) 1071).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((w.Slist l lines) ⋆ (w.lib ⋆ (Word l (S + 0xb8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Block w pu ⋆ (Block w pb ⋆ (Block w pk ⋆ (Block w pr ⋆ (Block w pe ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (F))))))))))))))))))) hm (by ac_rfl)
  refine call_at (P := w.Slist l lines) (R := Word l (S + 0xb8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Block w pu ⋆ (Block w pb ⋆ (Block w pk ⋆ (Block w pr ⋆ (Block w pe ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (F))))))))))))))) (out.slist_free_all lines) S (S - 8#64) rfl hal hs hdf (by rw [a1rdi]) hm ?_
  intro t2 Q hQ hsv hdf hs hm
  replace hcs := hcs.saved hsv
  clear hsv
  rw [hQ] at hm
  rw [emp_sep] at hm
  replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word l (S + 0xb8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Block w pu ⋆ (Block w pb ⋆ (Block w pk ⋆ (Block w pr ⋆ (Block w pe ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (F)))))))))))))))))) hm (by ac_rfl)
  refine pt_1071 ext t2 S E pr pb pk pe x15 (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word l (S + 0xb8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Block w pu ⋆ (Block w pb ⋆ (Block w pk ⋆ (Block w pr ⋆ (Block w pe ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (F)))))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t3 hcs hdu hs a3rax a3rdi a3rsi a3rdx a3rcx a3r8 a3r9 hm
  replace hdf := hdu.trans hdf
  replace hm := Owned.intro (n := 8) (mem_perm (Q := Word l (S + 0xb8#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word pu (S + 0x8#64) ⋆ (Block w pu ⋆ (Block w pb ⋆ (Block w pk ⋆ (Block w pr ⋆ (Block w pe ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (F)))))))))))))))))) hm (by ac_rfl)) (Int.toBytes_length 8 _)
  refine put_release ext out t3 t0 S E pr pb pk pe x15 pu ra post (Owned 8 (S + 0xb8#64) ⋆ F) hal hs hdf hcs (mem_perm hm (by ac_rfl)) ?_
  intro s h1 h2 h3 h4
  exact hk s h1 h2 h3 (mem_perm h4 (by ac_rfl))

set_option maxRecDepth 8000 in
/-- From the return of `curl_easy_perform` to the return of `writeNative`. If no exception is
    pending then, the transfer succeeded with status 200 or 204. -/
theorem put_after (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put ext)))] {w : World} {d : Nat}
    {serve : Service} {st : S3State} {Sent : HttpRequest → Prop}
    (hthrow : FnAt (Headers (Helpers (Put ext))) w.lib d (pcAt (Headers (Helpers (Put ext))) 787)
      (fun t P => (∃ msg, w.Lit t.regs.rsi.toBitVec msg) ∧ P = Jvm w t.regs.rdi.toBitVec false)
      (fun t _ Q => Q = Jvm w t.regs.rdi.toBitVec true))
    (hthrowm : ∀ msg : List UInt8, msg.length = 128 → 0 ∈ msg → FnAt (Headers (Helpers (Put ext))) w.lib d (pcAt (Headers (Helpers (Put ext))) 787)
      (fun t P => P = Jvm w t.regs.rdi.toBitVec false ⋆ Eq (msg.At t.regs.rsi.toBitVec))
      (fun t _ Q => Q = Jvm w t.regs.rdi.toBitVec true ⋆ Eq (msg.At t.regs.rsi.toBitVec)))
    (out : LibsAfter w (Headers (Helpers (Put ext))) d) (put : LibsPut w (Headers (Helpers (Put ext))) d serve st Sent) (lits : PutLiterals w ext)
    (t t0 : MachineData) (S E pr pb pk pe pu : BitVec 64) (ra : Int64) (post : MachineState → Prop) (l cp h status : BitVec 64) (o : CurlOpts) (lines : List (List UInt8)) (key : List UInt8) (Good Bad : Prop)
    (hgood : t.regs.rax.toBitVec.setWidth 32 = 0#32 → status = 200#64 ∨ status = 204#64 → Good)
    (hstatus : t.regs.rax.toBitVec.setWidth 32 = 0#32 → ¬ (status = 200#64 ∨ status = 204#64) → Bad)
    (hwhy : t.regs.rax.toBitVec.setWidth 32 ≠ 0#32 → Bad) (hfails : w.Fails → Bad) (F : Mem 64 → Prop)
    (hal : S.toNat % 16 = 0) (hs : t.regs.rsp.toBitVec = S) (hdf : t.df = false) (hcs : CS t E pr pb pk pe h)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Word cp (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word l (S + 0xb8#64) ⋆ (w.Easy h o status ⋆ (Jvm w E false ⋆ (w.Slist l lines ⋆ (Block w pu ⋆ (Block w pb ⋆ (MStr w pk key ⋆ (Block w pr ⋆ (Block w pe ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (w.lib ⋆ (F)))))))))))))))))))))))))
    (hk : ∀ (s : MachineData) (thrown : Bool), CS s t0.regs.rbx.toBitVec t0.regs.rbp.toBitVec t0.regs.r12.toBitVec t0.regs.r13.toBitVec t0.regs.r14.toBitVec t0.regs.r15.toBitVec → s.df = false → s.regs.rsp.toBitVec = S + 0x270#64 → (thrown = false → Good) → (thrown = true → Bad) →
      (s.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 8 (S + 0xb8#64) ⋆ (w.Easy h o status ⋆ (Jvm w E thrown ⋆ (Owned 8 (S + 0x238#64) ⋆ (Owned 8 (S + 0x240#64) ⋆ (Owned 8 (S + 0x248#64) ⋆ (Owned 8 (S + 0x250#64) ⋆ (Owned 8 (S + 0x258#64) ⋆ (Owned 8 (S + 0x260#64) ⋆ (Owned 8 (S + 0x268#64) ⋆ (w.lib ⋆ (F))))))))))))))))))) → post ⟨s, ra⟩) :
    Runs (Headers (Helpers (Put ext))) t (pcAt (Headers (Helpers (Put ext))) 1109) post := by
  refine pt_1109 ext t S E pr pb pk pe h (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Word cp (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word l (S + 0xb8#64) ⋆ (w.Easy h o status ⋆ (Jvm w E false ⋆ (w.Slist l lines ⋆ (Block w pu ⋆ (Block w pb ⋆ (MStr w pk key ⋆ (Block w pr ⋆ (Block w pe ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (w.lib ⋆ (F))))))))))))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t1 hcs hdu hs a1rax a1rdi a1rsi a1rdx a1rcx a1r8 a1r9 hm
  replace hdf := hdu.trans hdf
  split
  all_goals rename_i hc
  rotate_left
  · skip
    refine pt_1111 ext t1 S E pr pb pk pe h (Reserve d (S - 8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Word cp (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word l (S + 0xb8#64) ⋆ (w.Easy h o status ⋆ (Jvm w E false ⋆ (w.Slist l lines ⋆ (Block w pu ⋆ (Block w pb ⋆ (MStr w pk key ⋆ (Block w pr ⋆ (Block w pe ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (w.lib ⋆ (F)))))))))))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
    intro t2 hcs hdu hs a2rax a2rdi a2rsi a2rdx a2rcx a2r8 a2r9 hm
    replace hdf := hdu.trans hdf
    rw [a1rax] at a2rax
    rw [a1rax] at a2rdi
    replace hm := mem_perm (Q := Word ((pcAt (Headers (Helpers (Put ext))) 1113).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((emp) ⋆ (w.lib ⋆ (Word pu (S + 0x8#64) ⋆ (Word cp (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word l (S + 0xb8#64) ⋆ (w.Easy h o status ⋆ (Jvm w E false ⋆ (w.Slist l lines ⋆ (Block w pu ⋆ (Block w pb ⋆ (MStr w pk key ⋆ (Block w pr ⋆ (Block w pe ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (F)))))))))))))))))))))))))) hm (by rw [emp_sep]; ac_rfl)
    refine call_at (P := emp) (R := Word pu (S + 0x8#64) ⋆ (Word cp (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word l (S + 0xb8#64) ⋆ (w.Easy h o status ⋆ (Jvm w E false ⋆ (w.Slist l lines ⋆ (Block w pu ⋆ (Block w pb ⋆ (MStr w pk key ⋆ (Block w pr ⋆ (Block w pe ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (F)))))))))))))))))))))) (out.strerror) S (S - 8#64) rfl hal hs hdf (rfl) hm ?_
    intro t3 Q hQ hsv hdf hs hm
    replace hcs := hcs.saved hsv
    clear hsv
    obtain ⟨hQ, msg, hmsg⟩ := hQ
    rw [hQ] at hm
    rw [emp_sep] at hm
    replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word pu (S + 0x8#64) ⋆ (Word cp (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word l (S + 0xb8#64) ⋆ (w.Easy h o status ⋆ (Jvm w E false ⋆ (w.Slist l lines ⋆ (Block w pu ⋆ (Block w pb ⋆ (MStr w pk key ⋆ (Block w pr ⋆ (Block w pe ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (F))))))))))))))))))))))))) hm (by ac_rfl)
    refine pt_1113 ext t3 S E pr pb pk pe h (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word pu (S + 0x8#64) ⋆ (Word cp (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word l (S + 0xb8#64) ⋆ (w.Easy h o status ⋆ (Jvm w E false ⋆ (w.Slist l lines ⋆ (Block w pu ⋆ (Block w pb ⋆ (MStr w pk key ⋆ (Block w pr ⋆ (Block w pe ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (F)))))))))))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
    intro t4 hcs hdu hs a4rax a4rdi a4rsi a4rdx a4rcx a4r8 a4r9 hm
    replace hdf := hdu.trans hdf
    replace hm := mem_perm (Q := Word ((pcAt (Headers (Helpers (Put ext))) 1116).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((Jvm w E false) ⋆ (w.lib ⋆ (Word pu (S + 0x8#64) ⋆ (Word cp (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word l (S + 0xb8#64) ⋆ (w.Easy h o status ⋆ (w.Slist l lines ⋆ (Block w pu ⋆ (Block w pb ⋆ (MStr w pk key ⋆ (Block w pr ⋆ (Block w pe ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (F))))))))))))))))))))))))) hm (by ac_rfl)
    refine call_at (P := Jvm w E false) (R := Word pu (S + 0x8#64) ⋆ (Word cp (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word l (S + 0xb8#64) ⋆ (w.Easy h o status ⋆ (w.Slist l lines ⋆ (Block w pu ⋆ (Block w pb ⋆ (MStr w pk key ⋆ (Block w pr ⋆ (Block w pe ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (F))))))))))))))))))))) (hthrow) S (S - 8#64) rfl hal hs hdf (⟨⟨msg, by rw [a4rsi]; exact hmsg⟩, by rw [a4rdi]⟩) hm ?_
    intro t5 Q hQ hsv hdf hs hm
    replace hcs := hcs.saved hsv
    clear hsv
    rw [a4rdi] at hQ
    rw [hQ] at hm
    replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word pu (S + 0x8#64) ⋆ (Word cp (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word l (S + 0xb8#64) ⋆ (w.Easy h o status ⋆ (w.Slist l lines ⋆ (Block w pu ⋆ (Block w pb ⋆ (MStr w pk key ⋆ (Block w pr ⋆ (Block w pe ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (F ⋆ (Jvm w E true))))))))))))))))))))))))) hm (by ac_rfl)
    refine pt_1116 ext t5 S E pr pb pk pe h (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word pu (S + 0x8#64) ⋆ (Word cp (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word l (S + 0xb8#64) ⋆ (w.Easy h o status ⋆ (w.Slist l lines ⋆ (Block w pu ⋆ (Block w pb ⋆ (MStr w pk key ⋆ (Block w pr ⋆ (Block w pe ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (F ⋆ (Jvm w E true))))))))))))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
    intro t6 hcs hdu hs a6rax a6rdi a6rsi a6rdx a6rcx a6r8 a6r9 hm
    replace hdf := hdu.trans hdf
    replace hm := Owned.intro (n := 8) (mem_perm (Q := Word cp (S + 0x10#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word l (S + 0xb8#64) ⋆ (w.Easy h o status ⋆ (w.Slist l lines ⋆ (Block w pu ⋆ (Block w pb ⋆ (MStr w pk key ⋆ (Block w pr ⋆ (Block w pe ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (F ⋆ (Jvm w E true))))))))))))))))))))))))) hm (by ac_rfl)) (Int.toBytes_length 8 _)
    replace hm := mstr_block w (mem_perm (Q := MStr w pk key ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word l (S + 0xb8#64) ⋆ (w.Easy h o status ⋆ (w.Slist l lines ⋆ (Block w pu ⋆ (Block w pb ⋆ (Block w pr ⋆ (Block w pe ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (F ⋆ (Jvm w E true))))))))))))))))))))))))) hm (by ac_rfl))
    refine put_cleanup ext out t6 t0 S E pr pb pk pe h pu ra post l lines (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (w.Easy h o status ⋆ (F ⋆ (Jvm w E true))))))) hal hs hdf hcs (mem_perm hm (by ac_rfl)) ?_
    intro s h1 h2 h3 h4
    exact hk s true h1 h2 h3 (fun e => absurd e (by decide)) (fun _ => hwhy hc) (mem_perm h4 (by ac_rfl))
  have hok := hgood hc
  refine pt_1117 ext t1 S E pr pb pk pe h (Reserve d (S - 8#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Word cp (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word l (S + 0xb8#64) ⋆ (w.Easy h o status ⋆ (Jvm w E false ⋆ (w.Slist l lines ⋆ (Block w pu ⋆ (Block w pb ⋆ (MStr w pk key ⋆ (Block w pr ⋆ (Block w pe ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (w.lib ⋆ (F))))))))))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t7 hcs hdu hs a7rax a7rdi a7rsi a7rdx a7rcx a7r8 a7r9 hm
  replace hdf := hdu.trans hdf
  replace hm := mem_perm (Q := Word ((pcAt (Headers (Helpers (Put ext))) 1124).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((w.Easy h o status ⋆ (Word 0x0#64 (S + 0x28#64))) ⋆ (w.lib ⋆ (Word pu (S + 0x8#64) ⋆ (Word cp (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word l (S + 0xb8#64) ⋆ (Jvm w E false ⋆ (w.Slist l lines ⋆ (Block w pu ⋆ (Block w pb ⋆ (MStr w pk key ⋆ (Block w pr ⋆ (Block w pe ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (F)))))))))))))))))))))))) hm (by ac_rfl)
  refine call_at (P := w.Easy h o status ⋆ (Word 0x0#64 (S + 0x28#64))) (R := Word pu (S + 0x8#64) ⋆ (Word cp (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word l (S + 0xb8#64) ⋆ (Jvm w E false ⋆ (w.Slist l lines ⋆ (Block w pu ⋆ (Block w pb ⋆ (MStr w pk key ⋆ (Block w pr ⋆ (Block w pe ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (F)))))))))))))))))))) (out.getinfo o status 0#64) S (S - 8#64) rfl hal hs hdf (⟨a7rsi, by rw [a7rdi, a7rdx]⟩) hm ?_
  intro t8 Q hQ hsv hdf hs hm
  replace hcs := hcs.saved hsv
  clear hsv
  obtain ⟨v, hv, hQ⟩ := hQ
  rw [a7rdi, a7rdx] at hQ
  rw [hQ] at hm
  replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word pu (S + 0x8#64) ⋆ (Word cp (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word l (S + 0xb8#64) ⋆ (Jvm w E false ⋆ (w.Slist l lines ⋆ (Block w pu ⋆ (Block w pb ⋆ (MStr w pk key ⋆ (Block w pr ⋆ (Block w pe ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (F ⋆ (w.Easy h o status ⋆ (Word v (S + 0x28#64)))))))))))))))))))))))))) hm (by ac_rfl)
  refine pt_1124 ext t8 S E pr pb pk pe h v (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word cp (S + 0x10#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word l (S + 0xb8#64) ⋆ (Jvm w E false ⋆ (w.Slist l lines ⋆ (Block w pu ⋆ (Block w pb ⋆ (Block w pr ⋆ (Block w pe ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (F ⋆ (MStr w pk key ⋆ (w.Easy h o status)))))))))))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t13 hcs hdu hs a13rax a13rdi a13rsi a13rdx a13rcx a13r8 a13r9 hm
  replace hdf := hdu.trans hdf
  refine pt_1126 ext t13 _ ?_
  intro t14 hcg hdu hs2 hmu
  replace hdf := hdu.trans hdf
  replace hcs := hcg _ _ _ _ _ _ hcs
  rw [← hmu] at hm
  replace hs := (congrArg UInt64.toBitVec hs2).trans hs
  rw [a13rax]
  split
  all_goals rename_i hc2
  · skip
    have hst := status_ok v hc2
    have hv0 : v = status := by
      rcases hv with rfl | ⟨rfl, -⟩
      · rfl
      · rcases hst with hst | hst <;> exact absurd hst (by decide)
    rw [hv0] at hst
    replace hm := Owned.intro (n := 8) (mem_perm (Q := Word v (S + 0x28#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word cp (S + 0x10#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word l (S + 0xb8#64) ⋆ (Jvm w E false ⋆ (w.Slist l lines ⋆ (Block w pu ⋆ (Block w pb ⋆ (Block w pr ⋆ (Block w pe ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (F ⋆ (MStr w pk key ⋆ (w.Easy h o status))))))))))))))))))))))))) hm (by ac_rfl)) (Int.toBytes_length 8 _)
    replace hm := Owned.intro (n := 8) (mem_perm (Q := Word cp (S + 0x10#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word l (S + 0xb8#64) ⋆ (Jvm w E false ⋆ (w.Slist l lines ⋆ (Block w pu ⋆ (Block w pb ⋆ (Block w pr ⋆ (Block w pe ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (F ⋆ (MStr w pk key ⋆ (w.Easy h o status))))))))))))))))))))))))) hm (by ac_rfl)) (Int.toBytes_length 8 _)
    replace hm := mstr_block w (mem_perm (Q := MStr w pk key ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word l (S + 0xb8#64) ⋆ (Jvm w E false ⋆ (w.Slist l lines ⋆ (Block w pu ⋆ (Block w pb ⋆ (Block w pr ⋆ (Block w pe ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (F ⋆ (w.Easy h o status))))))))))))))))))))))))) hm (by ac_rfl))
    refine put_cleanup ext out t14 t0 S E pr pb pk pe h pu ra post l lines (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Jvm w E false ⋆ (F ⋆ (w.Easy h o status))))))) hal hs hdf hcs (mem_perm hm (by ac_rfl)) ?_
    intro s h1 h2 h3 h4
    exact hk s false h1 h2 h3 (fun _ => hok hst) (fun e => absurd e (by decide)) (mem_perm h4 (by ac_rfl))
  refine pt_1129 ext t14 S E pr pb pk pe h (Word v (S + 0x28#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word cp (S + 0x10#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word l (S + 0xb8#64) ⋆ (Jvm w E false ⋆ (w.Slist l lines ⋆ (Block w pu ⋆ (Block w pb ⋆ (Block w pr ⋆ (Block w pe ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (F ⋆ (MStr w pk key ⋆ (w.Easy h o status))))))))))))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t15 hcs hdu hs a15rax a15rdi a15rsi a15rdx a15rcx a15r8 a15r9 hm
  replace hdf := hdu.trans hdf
  refine pt_1131 ext t15 _ ?_
  intro t16 hcg hdu hs2 a16rax a16rdi a16rsi a16rcx a16r8 a16r9 a16rdx hmu
  replace hdf := hdu.trans hdf
  replace hcs := hcg _ _ _ _ _ _ hcs
  rw [← hmu] at hm
  replace a16rcx := (congrArg UInt64.toBitVec a16rcx).trans a15rcx
  replace hs := (congrArg UInt64.toBitVec hs2).trans hs
  refine pt_1132 ext t16 S E pr pb pk pe (S + 0x30#64) (Word v (S + 0x28#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word cp (S + 0x10#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Word l (S + 0xb8#64) ⋆ (Jvm w E false ⋆ (w.Slist l lines ⋆ (Block w pu ⋆ (Block w pb ⋆ (Block w pr ⋆ (Block w pe ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (F ⋆ (MStr w pk key ⋆ (w.Easy h o status)))))))))))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t17 hcs hdu hs a17rax a17rdi a17rsi a17rdx a17rcx a17r8 a17r9 hm
  replace hdf := hdu.trans hdf
  rw [a16rdx] at a17rdx
  rw [a16rcx] at a17rcx
  replace hm := mem_perm (Q := Word ((pcAt (Headers (Helpers (Put ext))) 1136).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((Owned 128 (S + 0x30#64) ⋆ (MStr w pk key)) ⋆ (w.lib ⋆ (Word v (S + 0x28#64) ⋆ (Word cp (S + 0x10#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Word l (S + 0xb8#64) ⋆ (Jvm w E false ⋆ (w.Slist l lines ⋆ (Block w pu ⋆ (Block w pb ⋆ (Block w pr ⋆ (Block w pe ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (F ⋆ (w.Easy h o status)))))))))))))))))))))))) hm (by ac_rfl)
  refine call_at (P := Owned 128 (S + 0x30#64) ⋆ (MStr w pk key)) (R := Word v (S + 0x28#64) ⋆ (Word cp (S + 0x10#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Word l (S + 0xb8#64) ⋆ (Jvm w E false ⋆ (w.Slist l lines ⋆ (Block w pu ⋆ (Block w pb ⋆ (Block w pr ⋆ (Block w pe ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (F ⋆ (w.Easy h o status)))))))))))))))))))) (put.snprintf_put key) S (S - 8#64) rfl hal hs hdf (⟨a17rsi, by rw [a17rdx]; exact lits.message, by rw [a17rdi, a17rcx]⟩) hm ?_
  intro t18 Q hQ hsv hdf hs hm
  replace hcs := hcs.saved hsv
  clear hsv
  obtain ⟨msg, hlen, h0, hQ⟩ := hQ
  rw [a17rdi, a17rcx] at hQ
  rw [hQ] at hm
  replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word v (S + 0x28#64) ⋆ (Word cp (S + 0x10#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Word l (S + 0xb8#64) ⋆ (Jvm w E false ⋆ (w.Slist l lines ⋆ (Block w pu ⋆ (Block w pb ⋆ (Block w pr ⋆ (Block w pe ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (F ⋆ (w.Easy h o status ⋆ (Eq (msg.At (S + 0x30#64)) ⋆ (MStr w pk key))))))))))))))))))))))))) hm (by ac_rfl)
  refine pt_1136 ext t18 S E pr pb pk pe (S + 0x30#64) (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word v (S + 0x28#64) ⋆ (Word cp (S + 0x10#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Word l (S + 0xb8#64) ⋆ (Jvm w E false ⋆ (w.Slist l lines ⋆ (Block w pu ⋆ (Block w pb ⋆ (Block w pr ⋆ (Block w pe ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (F ⋆ (w.Easy h o status ⋆ (Eq (msg.At (S + 0x30#64)) ⋆ (MStr w pk key)))))))))))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t19 hcs hdu hs a19rax a19rdi a19rsi a19rdx a19rcx a19r8 a19r9 hm
  replace hdf := hdu.trans hdf
  replace hm := mem_perm (Q := Word ((pcAt (Headers (Helpers (Put ext))) 1139).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((Jvm w E false ⋆ (Eq (msg.At (S + 0x30#64)))) ⋆ (w.lib ⋆ (Word v (S + 0x28#64) ⋆ (Word cp (S + 0x10#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Word l (S + 0xb8#64) ⋆ (w.Slist l lines ⋆ (Block w pu ⋆ (Block w pb ⋆ (Block w pr ⋆ (Block w pe ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (F ⋆ (w.Easy h o status ⋆ (MStr w pk key)))))))))))))))))))))))) hm (by ac_rfl)
  refine call_at (P := Jvm w E false ⋆ (Eq (msg.At (S + 0x30#64)))) (R := Word v (S + 0x28#64) ⋆ (Word cp (S + 0x10#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Word l (S + 0xb8#64) ⋆ (w.Slist l lines ⋆ (Block w pu ⋆ (Block w pb ⋆ (Block w pr ⋆ (Block w pe ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (F ⋆ (w.Easy h o status ⋆ (MStr w pk key)))))))))))))))))))) (hthrowm msg hlen h0) S (S - 8#64) rfl hal hs hdf (by rw [a19rdi, a19rsi]) hm ?_
  intro t20 Q hQ hsv hdf hs hm
  replace hcs := hcs.saved hsv
  clear hsv
  rw [a19rdi, a19rsi] at hQ
  rw [hQ] at hm
  replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word v (S + 0x28#64) ⋆ (Word cp (S + 0x10#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Word l (S + 0xb8#64) ⋆ (w.Slist l lines ⋆ (Block w pu ⋆ (Block w pb ⋆ (Block w pr ⋆ (Block w pe ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (F ⋆ (w.Easy h o status ⋆ (MStr w pk key ⋆ (Jvm w E true ⋆ (Eq (msg.At (S + 0x30#64))))))))))))))))))))))))))) hm (by ac_rfl)
  replace hm := Owned.intro (n := 128) (mem_perm (Q := Eq (msg.At (S + 0x30#64)) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word v (S + 0x28#64) ⋆ (Word cp (S + 0x10#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Word l (S + 0xb8#64) ⋆ (w.Slist l lines ⋆ (Block w pu ⋆ (Block w pb ⋆ (Block w pr ⋆ (Block w pe ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (F ⋆ (w.Easy h o status ⋆ (MStr w pk key ⋆ (Jvm w E true))))))))))))))))))))))))) hm (by ac_rfl)) (hlen)
  refine pt_1139 ext t20 S E pr pb pk pe (S + 0x30#64) (Owned 128 (S + 0x30#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word v (S + 0x28#64) ⋆ (Word cp (S + 0x10#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Word l (S + 0xb8#64) ⋆ (w.Slist l lines ⋆ (Block w pu ⋆ (Block w pb ⋆ (Block w pr ⋆ (Block w pe ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (F ⋆ (w.Easy h o status ⋆ (MStr w pk key ⋆ (Jvm w E true))))))))))))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t21 hcs hdu hs a21rax a21rdi a21rsi a21rdx a21rcx a21r8 a21r9 hm
  replace hdf := hdu.trans hdf
  replace hm := Owned.intro (n := 8) (mem_perm (Q := Word v (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word cp (S + 0x10#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Word l (S + 0xb8#64) ⋆ (w.Slist l lines ⋆ (Block w pu ⋆ (Block w pb ⋆ (Block w pr ⋆ (Block w pe ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (F ⋆ (w.Easy h o status ⋆ (MStr w pk key ⋆ (Jvm w E true))))))))))))))))))))))))) hm (by ac_rfl)) (Int.toBytes_length 8 _)
  replace hm := Owned.intro (n := 8) (mem_perm (Q := Word cp (S + 0x10#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Word l (S + 0xb8#64) ⋆ (w.Slist l lines ⋆ (Block w pu ⋆ (Block w pb ⋆ (Block w pr ⋆ (Block w pe ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (F ⋆ (w.Easy h o status ⋆ (MStr w pk key ⋆ (Jvm w E true))))))))))))))))))))))))) hm (by ac_rfl)) (Int.toBytes_length 8 _)
  replace hm := mstr_block w (mem_perm (Q := MStr w pk key ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word pu (S + 0x8#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Word l (S + 0xb8#64) ⋆ (w.Slist l lines ⋆ (Block w pu ⋆ (Block w pb ⋆ (Block w pr ⋆ (Block w pe ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (F ⋆ (w.Easy h o status ⋆ (Jvm w E true))))))))))))))))))))))))) hm (by ac_rfl))
  refine put_cleanup ext out t21 t0 S E pr pb pk pe (S + 0x30#64) pu ra post l lines (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (F ⋆ (w.Easy h o status ⋆ (Jvm w E true))))))) hal hs hdf hcs (mem_perm hm (by ac_rfl)) ?_
  intro s h1 h2 h3 h4
  exact hk s true h1 h2 h3 (fun e => absurd e (by decide)) (fun _ => by
    rcases hv with rfl | ⟨-, hf⟩
    · exact hstatus hc fun g => hc2 (by rcases g with g | g <;> rw [g] <;> decide)
    · exact hfails hf) (mem_perm h4 (by ac_rfl))

end LeanS3Kraken.Refinement
