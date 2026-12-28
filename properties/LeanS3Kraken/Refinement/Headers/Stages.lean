module

/-
The stages of `sign_and_apply_headers`: the time, the path, the host name, the signing request, the
signature, the header lines, and freeing the signature.
-/
import Kraken.SeparationTactics
import Kraken.Tactics
import Kraken.X64.Parser
import Kraken.X64.Sep
import Std.Tactic.BVDecide
public import LeanS3Kraken.Refinement.Headers.StepsAfter
public import LeanS3Kraken.Refinement.Headers.AddField
public import LeanS3Kraken.Refinement.Headers.Lend

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Parser Kraken.X64.Stack Kraken.X64.SysV Std.ExtHashMap

@[expose] public section

namespace LeanS3Kraken.Refinement

open LeanS3Kraken.Spec LeanS3Kraken.Implementation LeanS3Kraken.Assumptions

/-- The time, written in two ways. -/
theorem clock_stage (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] {w : World} {d : Nat}
    {Tm : List UInt8 → List UInt8 → Prop} (o : OutsideSign w (Headers ext) d) (h : OutsideHeaders w (Headers ext) d Tm) (lit : HeaderLiterals w ext)
    (t : MachineData) (S x kp E H mp y : BitVec 64) (M K : Mem 64 → Prop) (post : MachineState → Prop)
    (hal : S.toNat % 16 = 0) (hdf : t.df = false) (hs : t.regs.rsp.toBitVec = S) (hcs : CS t x kp E H mp y)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 56 (S + 0x20#64) ⋆ (Owned 32 (S + 0x21e0#64) ⋆ (Owned 16 (S + 0x21d0#64) ⋆ (w.lib ⋆ (K))))))))
    (hk : ∀ (u : MachineData) (ts q1 q2 : List UInt8) (y' : BitVec 64), CS u x kp E H mp y' → u.df = false → u.regs.rsp.toBitVec = S →
      ts.length = 16 → 0 ∉ ts → (ts ++ 0 :: q1).length = 32 → (ts.take 8 ++ 0 :: q2).length = 16 →
      (u.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 56 (S + 0x20#64) ⋆ (Eq ((ts ++ 0 :: q1).At (S + 0x21e0#64)) ⋆ (Eq ((ts.take 8 ++ 0 :: q2).At (S + 0x21d0#64)) ⋆ (w.lib ⋆ (K)))))))) → Runs (Headers ext) u (pcAt (Headers ext) 663) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 646) post := by
  refine hd_646 ext t S x kp E H mp y (Reserve d (S - 8#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 56 (S + 0x20#64) ⋆ (Owned 32 (S + 0x21e0#64) ⋆ (Owned 16 (S + 0x21d0#64) ⋆ (w.lib ⋆ (K))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t1 hcs hdu hs a1rax a1rdi a1rsi a1rdx a1rcx a1r8 a1r9 hm
  replace hdf := hdu.trans hdf
  replace hm := mem_perm (Q := Word ((pcAt (Headers ext) 648).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((emp) ⋆ (w.lib ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 56 (S + 0x20#64) ⋆ (Owned 32 (S + 0x21e0#64) ⋆ (Owned 16 (S + 0x21d0#64) ⋆ (K))))))))) hm (by rw [emp_sep]; ac_rfl)
  refine call_at (P := emp) (R := Owned 8 (S + 0x18#64) ⋆ (Owned 56 (S + 0x20#64) ⋆ (Owned 32 (S + 0x21e0#64) ⋆ (Owned 16 (S + 0x21d0#64) ⋆ (K))))) (h.time) S (S - 8#64) rfl hal hs hdf (⟨a1rdi, rfl⟩) hm ?_
  intro t2 Q hQ hsv hdf hs hm
  replace hcs := hcs.saved hsv
  clear hsv
  rw [hQ] at hm
  rw [emp_sep] at hm
  replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 56 (S + 0x20#64) ⋆ (Owned 32 (S + 0x21e0#64) ⋆ (Owned 16 (S + 0x21d0#64) ⋆ (K)))))))) hm (by ac_rfl)
  obtain ⟨now, hnow⟩ : ∃ now, now = t2.regs.rax.toBitVec := ⟨_, rfl⟩
  refine hd_648 ext t2 S x kp E H mp y (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Owned 56 (S + 0x20#64) ⋆ (Owned 32 (S + 0x21e0#64) ⋆ (Owned 16 (S + 0x21d0#64) ⋆ (K)))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t3 hcs hdu hs a3rax a3rdi a3rsi a3rdx a3rcx a3r8 a3r9 hm
  replace hdf := hdu.trans hdf
  rw [hnow.symm] at a3rax
  rw [hnow.symm] at hm
  replace hm := mem_perm (Q := Word ((pcAt (Headers ext) 653).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((Word now (S + 0x18#64) ⋆ (Owned 56 (S + 0x20#64))) ⋆ (w.lib ⋆ (Owned 32 (S + 0x21e0#64) ⋆ (Owned 16 (S + 0x21d0#64) ⋆ (K))))))) hm (by ac_rfl)
  refine call_at (P := Word now (S + 0x18#64) ⋆ (Owned 56 (S + 0x20#64))) (R := Owned 32 (S + 0x21e0#64) ⋆ (Owned 16 (S + 0x21d0#64) ⋆ (K))) (h.gmtime_r now) S (S - 8#64) rfl hal hs hdf (by rw [a3rdi, a3rsi]) hm ?_
  intro t4 Q hQ hsv hdf hs hm
  replace hcs := hcs.saved hsv
  clear hsv
  obtain ⟨tm, ts, htl, htm, hl, hz, hQ⟩ := hQ
  rw [a3rdi, a3rsi] at hQ
  rw [hQ] at hm
  replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Owned 32 (S + 0x21e0#64) ⋆ (Owned 16 (S + 0x21d0#64) ⋆ (K ⋆ (Word now (S + 0x18#64) ⋆ (Eq (tm.At (S + 0x20#64)))))))))) hm (by ac_rfl)
  refine hd_653 ext t4 S x kp E H mp (S + 0x20#64) (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Owned 32 (S + 0x21e0#64) ⋆ (Owned 16 (S + 0x21d0#64) ⋆ (K ⋆ (Word now (S + 0x18#64) ⋆ (Eq (tm.At (S + 0x20#64)))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t5 hcs hdu hs a5rax a5rdi a5rsi a5rdx a5rcx a5r8 a5r9 hm
  replace hdf := hdu.trans hdf
  refine hd_655 ext t5 _ ?_
  intro t6 hcg hdu hs2 a6rax a6rdi a6rsi a6rcx a6r8 a6r9 a6rdx hmu
  replace hdf := hdu.trans hdf
  replace hcs := hcg _ _ _ _ _ _ hcs
  rw [← hmu] at hm
  replace a6rdi := (congrArg UInt64.toBitVec a6rdi).trans a5rdi
  replace a6rcx := (congrArg UInt64.toBitVec a6rcx).trans a5rcx
  replace hs := (congrArg UInt64.toBitVec hs2).trans hs
  refine hd_656 ext t6 S x kp E H mp (S + 0x20#64) (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Owned 32 (S + 0x21e0#64) ⋆ (Owned 16 (S + 0x21d0#64) ⋆ (K ⋆ (Word now (S + 0x18#64) ⋆ (Eq (tm.At (S + 0x20#64))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t7 hcs hdu hs a7rax a7rdi a7rsi a7rdx a7rcx a7r8 a7r9 hm
  replace hdf := hdu.trans hdf
  rw [a6rdi] at a7rdi
  rw [a6rdx] at a7rdx
  rw [a6rcx] at a7rcx
  replace hm := mem_perm (Q := Word ((pcAt (Headers ext) 658).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((Owned 32 (S + 0x21e0#64) ⋆ (Eq (tm.At (S + 0x20#64)))) ⋆ (w.lib ⋆ (Owned 16 (S + 0x21d0#64) ⋆ (K ⋆ (Word now (S + 0x18#64)))))))) hm (by ac_rfl)
  refine call_at (P := Owned 32 (S + 0x21e0#64) ⋆ (Eq (tm.At (S + 0x20#64)))) (R := Owned 16 (S + 0x21d0#64) ⋆ (K ⋆ (Word now (S + 0x18#64)))) (h.strftime_time tm ts htm) S (S - 8#64) rfl hal hs hdf (⟨a7rsi, by rw [a7rdx]; exact lit.timeFormat, by rw [a7rdi, a7rcx]⟩) hm ?_
  intro t8 Q hQ hsv hdf hs hm
  replace hcs := hcs.saved hsv
  clear hsv
  obtain ⟨q1, hq1, hQ⟩ := hQ
  rw [a7rdi, a7rcx] at hQ
  rw [hQ] at hm
  replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Owned 16 (S + 0x21d0#64) ⋆ (K ⋆ (Word now (S + 0x18#64) ⋆ (Eq ((ts ++ 0 :: q1).At (S + 0x21e0#64)) ⋆ (Eq (tm.At (S + 0x20#64)))))))))) hm (by ac_rfl)
  refine hd_658 ext t8 S x kp E H mp (S + 0x20#64) (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Owned 16 (S + 0x21d0#64) ⋆ (K ⋆ (Word now (S + 0x18#64) ⋆ (Eq ((ts ++ 0 :: q1).At (S + 0x21e0#64)) ⋆ (Eq (tm.At (S + 0x20#64)))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t9 hcs hdu hs a9rax a9rdi a9rsi a9rdx a9rcx a9r8 a9r9 hm
  replace hdf := hdu.trans hdf
  refine hd_660 ext t9 _ ?_
  intro t10 hcg hdu hs2 a10rax a10rdi a10rsi a10rcx a10r8 a10r9 a10rdx hmu
  replace hdf := hdu.trans hdf
  replace hcs := hcg _ _ _ _ _ _ hcs
  rw [← hmu] at hm
  replace a10rdi := (congrArg UInt64.toBitVec a10rdi).trans a9rdi
  replace a10rcx := (congrArg UInt64.toBitVec a10rcx).trans a9rcx
  replace hs := (congrArg UInt64.toBitVec hs2).trans hs
  refine hd_661 ext t10 S x kp E H mp (S + 0x20#64) (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Owned 16 (S + 0x21d0#64) ⋆ (K ⋆ (Word now (S + 0x18#64) ⋆ (Eq ((ts ++ 0 :: q1).At (S + 0x21e0#64)) ⋆ (Eq (tm.At (S + 0x20#64))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t11 hcs hdu hs a11rax a11rdi a11rsi a11rdx a11rcx a11r8 a11r9 hm
  replace hdf := hdu.trans hdf
  rw [a10rdi] at a11rdi
  rw [a10rdx] at a11rdx
  rw [a10rcx] at a11rcx
  replace hm := mem_perm (Q := Word ((pcAt (Headers ext) 663).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((Owned 16 (S + 0x21d0#64) ⋆ (Eq (tm.At (S + 0x20#64)))) ⋆ (w.lib ⋆ (K ⋆ (Word now (S + 0x18#64) ⋆ (Eq ((ts ++ 0 :: q1).At (S + 0x21e0#64))))))))) hm (by ac_rfl)
  refine call_at (P := Owned 16 (S + 0x21d0#64) ⋆ (Eq (tm.At (S + 0x20#64)))) (R := K ⋆ (Word now (S + 0x18#64) ⋆ (Eq ((ts ++ 0 :: q1).At (S + 0x21e0#64))))) (h.strftime_date tm ts htm) S (S - 8#64) rfl hal hs hdf (⟨a11rsi, by rw [a11rdx]; exact lit.dateFormat, by rw [a11rdi, a11rcx]⟩) hm ?_
  intro t12 Q hQ hsv hdf hs hm
  replace hcs := hcs.saved hsv
  clear hsv
  obtain ⟨q2, hq2, hQ⟩ := hQ
  rw [a11rdi, a11rcx] at hQ
  rw [hQ] at hm
  replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (K ⋆ (Word now (S + 0x18#64) ⋆ (Eq ((ts ++ 0 :: q1).At (S + 0x21e0#64)) ⋆ (Eq ((ts.take 8 ++ 0 :: q2).At (S + 0x21d0#64)) ⋆ (Eq (tm.At (S + 0x20#64)))))))))) hm (by ac_rfl)
  replace hm := Owned.intro (n := 56) (mem_perm (Q := Eq (tm.At (S + 0x20#64)) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (K ⋆ (Word now (S + 0x18#64) ⋆ (Eq ((ts ++ 0 :: q1).At (S + 0x21e0#64)) ⋆ (Eq ((ts.take 8 ++ 0 :: q2).At (S + 0x21d0#64)))))))))) hm (by ac_rfl)) (htl)
  replace hm := Owned.intro (n := 8) (mem_perm (Q := Word now (S + 0x18#64) ⋆ (Owned 56 (S + 0x20#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (K ⋆ (Eq ((ts ++ 0 :: q1).At (S + 0x21e0#64)) ⋆ (Eq ((ts.take 8 ++ 0 :: q2).At (S + 0x21d0#64)))))))))) hm (by ac_rfl)) (Int.toBytes_length 8 _)
  exact hk t12 ts q1 q2 _ hcs hdf hs hl hz hq1 hq2 (mem_perm hm (by ac_rfl))

theorem slash_path (S : BitVec 64) (s : List UInt8) (hs : s.length = 0x1fff) :
    Eq ((0x2F :: s).At (S + 0x1d0#64)) = Eq ((Int.toBytes 1 (0x2f#8).toInt).At (S + 0x1d0#64)) ⋆ Eq (s.At (S + 0x1d1#64)) := by
  rw [show (0x2F : UInt8) :: s = Int.toBytes 1 (0x2f#8).toInt ++ s from by rw [show Int.toBytes 1 (0x2f#8).toInt = [0x2F] from by decide]; rfl,
    Mem.At_append_sep _ _ _ (by simp [Int.toBytes_length, hs]), Int.toBytes_length, BitVec.add_assoc]
  rfl

/-- The path: a slash and the encoded key. -/
theorem path_stage (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] {w : World} {d : Nat}
    {Tm : List UInt8 → List UInt8 → Prop} (o : OutsideSign w (Headers ext) d) (h : OutsideHeaders w (Headers ext) d Tm) (lit : HeaderLiterals w ext)
    (t : MachineData) (S x kp E H mp y : BitVec 64) (M K : Mem 64 → Prop) (post : MachineState → Prop)
    (hal : S.toNat % 16 = 0) (hdf : t.df = false) (hs : t.regs.rsp.toBitVec = S) (hcs : CS t x kp E H mp y) (key : List UInt8)
    (enc : Encodes w (Headers ext) d) (hkey : Str w M kp key) (hhold : Holds M kp key) (hkl : key.length < 2 ^ 32)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (Owned 1 (S + 0x1d0#64) ⋆ (Owned 0x1fff (S + 0x1d1#64) ⋆ (Jvm w E false ⋆ (M ⋆ (w.lib ⋆ (K)))))))))
    (hf : ∀ u : MachineData, u.df = false → u.regs.rsp.toBitVec = S → u.regs.rbx.toBitVec = 0xffffffff#64 → 0x1fff ≤ (encodeBytes key).length →
      (u.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (Owned 1 (S + 0x1d0#64) ⋆ (Owned 0x1fff (S + 0x1d1#64) ⋆ (Jvm w E true ⋆ (M ⋆ (w.lib ⋆ (K))))))))) → Runs (Headers ext) u (pcAt (Headers ext) 727) post)
    (hk : ∀ (u : MachineData) (q3 : List UInt8), CS u x kp E H mp y → u.df = false → u.regs.rsp.toBitVec = S →
      (0x2F :: encodeBytes key ++ 0 :: q3).length = 0x2000 →
      (u.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (Eq ((0x2F :: encodeBytes key ++ 0 :: q3).At (S + 0x1d0#64)) ⋆ (Jvm w E false ⋆ (M ⋆ (w.lib ⋆ (K)))))))) → Runs (Headers ext) u (pcAt (Headers ext) 675) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 663) post := by
  refine hd_663 ext t S x kp E H mp y (Reserve d (S - 8#64) ⋆ (Owned 0x1fff (S + 0x1d1#64) ⋆ (Jvm w E false ⋆ (M ⋆ (w.lib ⋆ (K)))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t1 hcs hdu hs a1rax a1rdi a1rsi a1rdx a1rcx a1r8 a1r9 hm
  replace hdf := hdu.trans hdf
  replace hm := mem_perm (Q := Word ((pcAt (Headers ext) 667).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((M) ⋆ (w.lib ⋆ (Eq ((Int.toBytes 1 (0x2f#8).toInt).At (S + 0x1d0#64)) ⋆ (Word 0x0#64 (S + 0x1c8#64) ⋆ (Owned 0x1fff (S + 0x1d1#64) ⋆ (Jvm w E false ⋆ (K))))))))) hm (by ac_rfl)
  refine call_at (P := M) (R := Eq ((Int.toBytes 1 (0x2f#8).toInt).At (S + 0x1d0#64)) ⋆ (Word 0x0#64 (S + 0x1c8#64) ⋆ (Owned 0x1fff (S + 0x1d1#64) ⋆ (Jvm w E false ⋆ (K))))) (o.strlen M key) S (S - 8#64) rfl hal hs hdf (⟨by rw [a1rdi]; exact hkey, rfl⟩) hm ?_
  intro t2 Q hQ hsv hdf hs hm
  replace hcs := hcs.saved hsv
  clear hsv
  obtain ⟨hn, hQ⟩ := hQ
  rw [hQ] at hm
  replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Eq ((Int.toBytes 1 (0x2f#8).toInt).At (S + 0x1d0#64)) ⋆ (Word 0x0#64 (S + 0x1c8#64) ⋆ (Owned 0x1fff (S + 0x1d1#64) ⋆ (Jvm w E false ⋆ (K ⋆ (M))))))))) hm (by ac_rfl)
  replace hn : t2.regs.rax.toBitVec = .ofNat 64 key.length := by rw [← hn]; simp
  refine hd_667 ext t2 S x kp E H mp y (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Eq ((Int.toBytes 1 (0x2f#8).toInt).At (S + 0x1d0#64)) ⋆ (Word 0x0#64 (S + 0x1c8#64) ⋆ (Owned 0x1fff (S + 0x1d1#64) ⋆ (Jvm w E false ⋆ (K ⋆ (M)))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t3 hcs hdu hs a3rax a3rdi a3rsi a3rdx a3rcx a3r8 a3r9 hm
  replace hdf := hdu.trans hdf
  rw [hn] at a3rax
  rw [hn] at a3rsi
  obtain ⟨X, hm, hback⟩ := hhold.lend (mem_perm (Q := M ⋆ (Word ((pcAt (Headers ext) 673).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Eq ((Int.toBytes 1 (0x2f#8).toInt).At (S + 0x1d0#64)) ⋆ (Word 0x0#64 (S + 0x1c8#64) ⋆ (Owned 0x1fff (S + 0x1d1#64) ⋆ (Jvm w E false ⋆ (K))))))))) hm (by ac_rfl))
  rw [← encode_entry (hexEncodeAsm ++ (pureSignRequestAsm ++ (addFieldAsm ++ (signResultFreeAsm ++ (signAndApplyAsm ++ ext)))))]
  replace hm := mem_perm (Q := Word ((pcAt (Headers ext) 673).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((Eq (key.At kp) ⋆ (Owned 0x1fff (S + 0x1d1#64) ⋆ (Word 0x0#64 (S + 0x1c8#64)))) ⋆ (w.lib ⋆ (X ⋆ (Eq ((Int.toBytes 1 (0x2f#8).toInt).At (S + 0x1d0#64)) ⋆ (Jvm w E false ⋆ (K)))))))) hm (by ac_rfl)
  refine call_at (P := Eq (key.At kp) ⋆ (Owned 0x1fff (S + 0x1d1#64) ⋆ (Word 0x0#64 (S + 0x1c8#64)))) (R := X ⋆ (Eq ((Int.toBytes 1 (0x2f#8).toInt).At (S + 0x1d0#64)) ⋆ (Jvm w E false ⋆ (K)))) (enc key 0x1fff 0#64 hkl (by decide)) S (S - 8#64) rfl hal hs hdf (⟨a3rsi, a3rcx, by rw [a3rdi, a3rdx, a3r8]⟩) hm ?_
  intro t4 Q hQ hsv hdf hs hm
  replace hcs := hcs.saved hsv
  clear hsv
  obtain ⟨out, n, hol, hout, hlong, hQ⟩ := hQ
  rw [a3rdi, a3rdx, a3r8] at hQ
  rw [hQ] at hm
  replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (X ⋆ (Eq ((Int.toBytes 1 (0x2f#8).toInt).At (S + 0x1d0#64)) ⋆ (Jvm w E false ⋆ (K ⋆ (Eq (key.At kp) ⋆ (Eq (out.At (S + 0x1d1#64)) ⋆ (Word n (S + 0x1c8#64))))))))))) hm (by ac_rfl)
  replace hm := hback (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Eq ((Int.toBytes 1 (0x2f#8).toInt).At (S + 0x1d0#64)) ⋆ (Jvm w E false ⋆ (K ⋆ (Eq (out.At (S + 0x1d1#64)) ⋆ (Word n (S + 0x1c8#64))))))))) _ (mem_perm hm (by ac_rfl))
  replace hm := Owned.intro (n := 8) (mem_perm (Q := Word n (S + 0x1c8#64) ⋆ (M ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Eq ((Int.toBytes 1 (0x2f#8).toInt).At (S + 0x1d0#64)) ⋆ (Jvm w E false ⋆ (K ⋆ (Eq (out.At (S + 0x1d1#64))))))))))) hm (by ac_rfl)) (Int.toBytes_length 8 _)
  refine hd_673 ext t4 S x kp E H mp y (Owned 8 (S + 0x1c8#64) ⋆ (M ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Eq ((Int.toBytes 1 (0x2f#8).toInt).At (S + 0x1d0#64)) ⋆ (Jvm w E false ⋆ (K ⋆ (Eq (out.At (S + 0x1d1#64))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t5 hcs hdu hs a5rax a5rdi a5rsi a5rdx a5rcx a5r8 a5r9 hm
  replace hdf := hdu.trans hdf
  split
  all_goals rename_i hc
  rotate_left
  · skip
    replace hm := Owned.intro (n := 8191) (mem_perm (Q := Eq (out.At (S + 0x1d1#64)) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (M ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Eq ((Int.toBytes 1 (0x2f#8).toInt).At (S + 0x1d0#64)) ⋆ (Jvm w E false ⋆ (K))))))))) hm (by ac_rfl)) (hol)
    replace hm := Owned.intro (n := 1) (mem_perm (Q := Eq ((Int.toBytes 1 (0x2f#8).toInt).At (S + 0x1d0#64)) ⋆ (Owned 8191 (S + 0x1d1#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (M ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Jvm w E false ⋆ (K))))))))) hm (by ac_rfl)) (Int.toBytes_length 1 _)
    refine hd_743 ext t5 _ ?_
    intro t6 hcg hdu hs2 a6rax a6rdi a6rdx a6rcx a6r8 a6r9 a6rsi hmu
    replace hdf := hdu.trans hdf
    replace hcs := hcg _ _ _ _ _ _ hcs
    rw [← hmu] at hm
    replace a6rax := (congrArg UInt64.toBitVec a6rax).trans a5rax
    replace hs := (congrArg UInt64.toBitVec hs2).trans hs
    refine hd_745 ext t6 S x kp E H mp y (Owned 1 (S + 0x1d0#64) ⋆ (Owned 8191 (S + 0x1d1#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (M ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Jvm w E false ⋆ (K)))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
    intro t7 hcs hdu hs a7rax a7rdi a7rsi a7rdx a7rcx a7r8 a7r9 hm
    replace hdf := hdu.trans hdf
    rw [a6rax] at a7rax
    rw [a6rsi] at a7rsi
    replace hm := mem_perm (Q := Word ((pcAt (Headers ext) 747).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((Jvm w E false) ⋆ (w.lib ⋆ (Owned 1 (S + 0x1d0#64) ⋆ (Owned 8191 (S + 0x1d1#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (M ⋆ (K))))))))) hm (by ac_rfl)
    refine call_at (P := Jvm w E false) (R := Owned 1 (S + 0x1d0#64) ⋆ (Owned 8191 (S + 0x1d1#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (M ⋆ (K))))) h.jthrow S (S - 8#64) rfl hal hs hdf (⟨⟨_, by rw [a7rsi]; exact lit.keyTooLong⟩, by rw [a7rdi]⟩) hm ?_
    intro t8 Q hQ hsv hdf hs hm
    replace hcs := hcs.saved hsv
    clear hsv
    rw [a7rdi] at hQ
    rw [hQ] at hm
    replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Owned 1 (S + 0x1d0#64) ⋆ (Owned 8191 (S + 0x1d1#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (M ⋆ (K ⋆ (Jvm w E true))))))))) hm (by ac_rfl)
    refine hd_747 ext t8 S x kp E H mp y (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Owned 1 (S + 0x1d0#64) ⋆ (Owned 8191 (S + 0x1d1#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (M ⋆ (K ⋆ (Jvm w E true))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
    intro t9 hcs hdu hs a9rax a9rdi a9rsi a9rdx a9rcx a9r8 a9r9 hm
    replace hdf := hdu.trans hdf
    exact hf t9 hdf hs hcs.1 (hlong hc) (mem_perm hm (by ac_rfl))
  obtain ⟨q3, rfl⟩ := hout hc
  replace hm := mem_perm (Q := Eq ((0x2F :: encodeBytes key ++ 0 :: q3).At (S + 0x1d0#64)) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (M ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Jvm w E false ⋆ (K)))))))) hm (by rw [List.cons_append, slash_path S _ hol]; ac_rfl)
  exact hk t5 q3 hcs hdf hs (by simp at hol ⊢; omega) (mem_perm hm (by ac_rfl))

theorem ren_host (b r : List UInt8) : render (ascii "%s.s3.%s.amazonaws.com") [b, r] = some (hostName b r) := by
  rw [show ascii "%s.s3.%s.amazonaws.com" = 0x25 :: 0x73 :: (ascii ".s3." ++ 0x25 :: 0x73 :: (ascii ".amazonaws.com" ++ [])) from by decide +kernel,
    ren_arg _ _ _ _ (ren_lit _ (by decide) _ _ _ (ren_arg _ _ _ _ (ren_lit _ (by decide) _ _ _ ren_nil)))]
  simp only [hostName, List.append_assoc, List.append_nil]

/-- The host name. -/
theorem host_stage (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] {w : World} {d : Nat}
    {Tm : List UInt8 → List UInt8 → Prop} (o : OutsideSign w (Headers ext) d) (h : OutsideHeaders w (Headers ext) d Tm) (lit : HeaderLiterals w ext)
    (t : MachineData) (S x kp E H mp y : BitVec 64) (M K : Mem 64 → Prop) (post : MachineState → Prop)
    (hal : S.toNat % 16 = 0) (hdf : t.df = false) (hs : t.regs.rsp.toBitVec = S) (hcs : CS t x kp E H mp y) (bk rg : BitVec 64) (bucket region : List UInt8)
    (hbk : Str w M bk bucket) (hrg : Str w M rg region)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word rg (S + 0x3750#64) ⋆ (Word bk (S + 0x8#64) ⋆ (Owned 256 (S + 0xc0#64) ⋆ (Jvm w E false ⋆ (M ⋆ (w.lib ⋆ (K)))))))))
    (hf : ∀ u : MachineData, u.df = false → u.regs.rsp.toBitVec = S → u.regs.rbx.toBitVec = 0xffffffff#64 → w.Fails ∨ 256 ≤ (hostName bucket region).length →
      (u.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word rg (S + 0x3750#64) ⋆ (Word bk (S + 0x8#64) ⋆ (Owned 256 (S + 0xc0#64) ⋆ (Jvm w E true ⋆ (M ⋆ (w.lib ⋆ (K))))))))) → Runs (Headers ext) u (pcAt (Headers ext) 727) post)
    (hk : ∀ (u : MachineData) (pad : List UInt8), CS u x kp E H mp y → u.df = false → u.regs.rsp.toBitVec = S →
      (hostName bucket region ++ 0 :: pad).length = 256 →
      (u.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word rg (S + 0x3750#64) ⋆ (Word bk (S + 0x8#64) ⋆ (Eq ((hostName bucket region ++ 0 :: pad).At (S + 0xc0#64)) ⋆ (Jvm w E false ⋆ (M ⋆ (w.lib ⋆ (K))))))))) → Runs (Headers ext) u (pcAt (Headers ext) 684) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 675) post := by
  refine hd_675 ext t S x kp E H mp y rg bk (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 256 (S + 0xc0#64) ⋆ (Jvm w E false ⋆ (M ⋆ (w.lib ⋆ (K))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t1 hcs hdu hs a1rax a1rdi a1rsi a1rdx a1rcx a1r8 a1r9 hm
  replace hdf := hdu.trans hdf
  refine hd_678 ext t1 _ ?_
  intro t2 hcg hdu hs2 a2rax a2rdi a2rsi a2rcx a2r8 a2r9 a2rdx hmu
  replace hdf := hdu.trans hdf
  replace hcs := hcg _ _ _ _ _ _ hcs
  rw [← hmu] at hm
  replace a2rdi := (congrArg UInt64.toBitVec a2rdi).trans a1rdi
  replace a2rcx := (congrArg UInt64.toBitVec a2rcx).trans a1rcx
  replace a2r8 := (congrArg UInt64.toBitVec a2r8).trans a1r8
  replace hs := (congrArg UInt64.toBitVec hs2).trans hs
  refine hd_679 ext t2 S x kp E H mp y (Word rg (S + 0x3750#64) ⋆ (Word bk (S + 0x8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 256 (S + 0xc0#64) ⋆ (Jvm w E false ⋆ (M ⋆ (w.lib ⋆ (K)))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t3 hcs hdu hs a3rax a3rdi a3rsi a3rdx a3rcx a3r8 a3r9 hm
  replace hdf := hdu.trans hdf
  rw [a2rdi] at a3rdi
  rw [a2rdx] at a3rdx
  rw [a2rcx] at a3rcx
  rw [a2r8] at a3r8
  have hstr : ∀ a ∈ [(bk, bucket), (rg, region)], Str w M a.1 a.2 := by
    simp only [List.forall_mem_cons]; exact ⟨hbk, hrg, by simp⟩
  replace hm := mem_perm (Q := Word ((pcAt (Headers ext) 682).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((Owned 256 (S + 0xc0#64) ⋆ (M)) ⋆ (w.lib ⋆ (Word rg (S + 0x3750#64) ⋆ (Word bk (S + 0x8#64) ⋆ (Jvm w E false ⋆ (K)))))))) hm (by ac_rfl)
  refine call_at (P := Owned 256 (S + 0xc0#64) ⋆ (M)) (R := Word rg (S + 0x3750#64) ⋆ (Word bk (S + 0x8#64) ⋆ (Jvm w E false ⋆ (K)))) (o.snprintf M 256 _ _ [(bk, bucket), (rg, region)] [] (by decide) (by decide) (ren_host bucket region) hstr) S (S - 8#64) rfl hal hs hdf (⟨a3rsi, by rw [a3rdx]; exact lit.hostFormat, a3rax, by rw [a3rcx, a3r8]; rfl, by rw [a3rdi]; simp only [Pushed, emp_sep]⟩) hm ?_
  intro t4 Q hQ hsv hdf hs hm
  replace hcs := hcs.saved hsv
  clear hsv
  obtain ⟨out, hol, hpr, hQ⟩ := hQ
  rw [a3rdi] at hQ
  simp only [List.length_nil, Popped, emp_sep] at hQ
  rw [hQ] at hm
  replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word rg (S + 0x3750#64) ⋆ (Word bk (S + 0x8#64) ⋆ (Jvm w E false ⋆ (K ⋆ (Eq (out.At (S + 0xc0#64)) ⋆ (M))))))))) hm (by ac_rfl)
  refine hd_682 ext t4 S x kp E H mp y (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word rg (S + 0x3750#64) ⋆ (Word bk (S + 0x8#64) ⋆ (Jvm w E false ⋆ (K ⋆ (Eq (out.At (S + 0xc0#64)) ⋆ (M))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t5 hcs hdu hs a5rax a5rdi a5rsi a5rdx a5rcx a5r8 a5r9 hm
  replace hdf := hdu.trans hdf
  split
  all_goals rename_i hc
  · skip
    replace hm := Owned.intro (n := 256) (mem_perm (Q := Eq (out.At (S + 0xc0#64)) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word rg (S + 0x3750#64) ⋆ (Word bk (S + 0x8#64) ⋆ (Jvm w E false ⋆ (K ⋆ (M))))))))) hm (by ac_rfl)) (hol)
    refine hd_749 ext t5 _ ?_
    intro t6 hcg hdu hs2 a6rax a6rdi a6rdx a6rcx a6r8 a6r9 a6rsi hmu
    replace hdf := hdu.trans hdf
    replace hcs := hcg _ _ _ _ _ _ hcs
    rw [← hmu] at hm
    replace a6rax := (congrArg UInt64.toBitVec a6rax).trans a5rax
    replace hs := (congrArg UInt64.toBitVec hs2).trans hs
    refine hd_751 ext t6 S x kp E H mp y (Owned 256 (S + 0xc0#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word rg (S + 0x3750#64) ⋆ (Word bk (S + 0x8#64) ⋆ (Jvm w E false ⋆ (K ⋆ (M)))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
    intro t7 hcs hdu hs a7rax a7rdi a7rsi a7rdx a7rcx a7r8 a7r9 hm
    replace hdf := hdu.trans hdf
    rw [a6rax] at a7rax
    rw [a6rsi] at a7rsi
    replace hm := mem_perm (Q := Word ((pcAt (Headers ext) 753).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((Jvm w E false) ⋆ (w.lib ⋆ (Owned 256 (S + 0xc0#64) ⋆ (Word rg (S + 0x3750#64) ⋆ (Word bk (S + 0x8#64) ⋆ (K ⋆ (M))))))))) hm (by ac_rfl)
    refine call_at (P := Jvm w E false) (R := Owned 256 (S + 0xc0#64) ⋆ (Word rg (S + 0x3750#64) ⋆ (Word bk (S + 0x8#64) ⋆ (K ⋆ (M))))) h.jthrow S (S - 8#64) rfl hal hs hdf (⟨⟨_, by rw [a7rsi]; exact lit.hostTooLong⟩, by rw [a7rdi]⟩) hm ?_
    intro t8 Q hQ hsv hdf hs hm
    replace hcs := hcs.saved hsv
    clear hsv
    rw [a7rdi] at hQ
    rw [hQ] at hm
    replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Owned 256 (S + 0xc0#64) ⋆ (Word rg (S + 0x3750#64) ⋆ (Word bk (S + 0x8#64) ⋆ (K ⋆ (M ⋆ (Jvm w E true))))))))) hm (by ac_rfl)
    refine hd_753 ext t8 S x kp E H mp y (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Owned 256 (S + 0xc0#64) ⋆ (Word rg (S + 0x3750#64) ⋆ (Word bk (S + 0x8#64) ⋆ (K ⋆ (M ⋆ (Jvm w E true))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
    intro t9 hcs hdu hs a9rax a9rdi a9rsi a9rdx a9rcx a9r8 a9r9 hm
    replace hdf := hdu.trans hdf
    exact hf t9 hdf hs hcs.1 (unfitted (n := 256) (by decide) hc hpr) (mem_perm hm (by ac_rfl))
  obtain ⟨_, _, pad, rfl⟩ := fitted (n := 256) (by decide) (by decide) hc hpr
  exact hk t5 pad hcs hdf hs hol (mem_perm hm (by ac_rfl))

/-- The twelve pointers handed to `pure_sign_request`. `tk` is null without a session token. -/
def reqPtrs (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (S mp rg sh tk : BitVec 64) : Nat → BitVec 64
  | 0 => mp | 1 => S + 0xc0#64 | 2 => S + 0x1d0#64 | 3 => (pcAt (Headers ext) 690).toBitVec + 0x5449#64
  | 4 => S + 0x21e0#64 | 5 => S + 0x21d0#64 | 6 => rg | 7 => (pcAt (Headers ext) 698).toBitVec + 0x5388#64
  | 8 => S + 0x2200#64 | 9 => S + 0x2280#64 | 10 => tk | _ => sh

theorem request_words (S : BitVec 64) (f : Nat → BitVec 64) : Request (S + 0x60#64) f =
    Word (f 0) (S + 0x60#64) ⋆ (Word (f 1) (S + 0x68#64) ⋆ (Word (f 2) (S + 0x70#64) ⋆ (Word (f 3) (S + 0x78#64) ⋆ (Word (f 4) (S + 0x80#64) ⋆ (Word (f 5) (S + 0x88#64) ⋆ (Word (f 6) (S + 0x90#64) ⋆ (Word (f 7) (S + 0x98#64) ⋆ (Word (f 8) (S + 0xa0#64) ⋆ (Word (f 9) (S + 0xa8#64) ⋆ (Word (f 10) (S + 0xb0#64) ⋆ (Word (f 11) (S + 0xb8#64)))))))))))) := by
  rw [Request]; simp only [BitVec.add_assoc]; rfl

set_option maxRecDepth 8000 in
/-- The first ten pointers, and whether there is a token. -/
theorem request_stage (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] {w : World} {d : Nat}
    {Tm : List UInt8 → List UInt8 → Prop} (o : OutsideSign w (Headers ext) d) (h : OutsideHeaders w (Headers ext) d Tm) (lit : HeaderLiterals w ext)
    (t : MachineData) (S x kp E H mp y : BitVec 64) (M K : Mem 64 → Prop) (post : MachineState → Prop)
    (hal : S.toNat % 16 = 0) (hdf : t.df = false) (hs : t.regs.rsp.toBitVec = S) (hcs : CS t x kp E H mp y) (rg : BitVec 64) (hv : BitVec 32) (hx : x = 0x0#64)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word rg (S + 0x3750#64) ⋆ (Eq ((Int.toBytes 4 hv.toInt).At (S + 0x3700#64)) ⋆ (Owned 8 (S + 0x60#64) ⋆ (Owned 8 (S + 0x68#64) ⋆ (Owned 8 (S + 0x70#64) ⋆ (Owned 8 (S + 0x78#64) ⋆ (Owned 8 (S + 0x80#64) ⋆ (Owned 8 (S + 0x88#64) ⋆ (Owned 8 (S + 0x90#64) ⋆ (Owned 8 (S + 0x98#64) ⋆ (Owned 8 (S + 0xa0#64) ⋆ (Owned 8 (S + 0xa8#64) ⋆ (w.lib ⋆ (K))))))))))))))))
    (hk : ∀ (u : MachineData) (tk : BitVec 64), (hv = 0#32 ∧ tk = 0#64) ∨ (hv ≠ 0#32 ∧ tk = S + 0x2300#64) →
      CS u tk kp E H mp y → u.df = false → u.regs.rsp.toBitVec = S →
      (u.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word rg (S + 0x3750#64) ⋆ (Eq ((Int.toBytes 4 hv.toInt).At (S + 0x3700#64)) ⋆ (Word mp (S + 0x60#64) ⋆ (Word (S + 0xc0#64) (S + 0x68#64) ⋆ (Word (S + 0x1d0#64) (S + 0x70#64) ⋆ (Word ((pcAt (Headers ext) 690).toBitVec + 0x5449#64) (S + 0x78#64) ⋆ (Word (S + 0x21e0#64) (S + 0x80#64) ⋆ (Word (S + 0x21d0#64) (S + 0x88#64) ⋆ (Word rg (S + 0x90#64) ⋆ (Word ((pcAt (Headers ext) 698).toBitVec + 0x5388#64) (S + 0x98#64) ⋆ (Word (S + 0x2200#64) (S + 0xa0#64) ⋆ (Word (S + 0x2280#64) (S + 0xa8#64) ⋆ (w.lib ⋆ (K)))))))))))))))) → Runs (Headers ext) u (pcAt (Headers ext) 706) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 684) post := by
  subst hx
  refine hd_684 ext t S 0x0#64 kp E H mp y (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word rg (S + 0x3750#64) ⋆ (Eq ((Int.toBytes 4 hv.toInt).At (S + 0x3700#64)) ⋆ (Owned 8 (S + 0x68#64) ⋆ (Owned 8 (S + 0x70#64) ⋆ (Owned 8 (S + 0x78#64) ⋆ (Owned 8 (S + 0x80#64) ⋆ (Owned 8 (S + 0x88#64) ⋆ (Owned 8 (S + 0x90#64) ⋆ (Owned 8 (S + 0x98#64) ⋆ (Owned 8 (S + 0xa0#64) ⋆ (Owned 8 (S + 0xa8#64) ⋆ (w.lib ⋆ (K))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t1 hcs hdu hs a1rax a1rdi a1rsi a1rdx a1rcx a1r8 a1r9 hm
  replace hdf := hdu.trans hdf
  refine hd_685 ext t1 S 0x0#64 kp E H mp y (Word mp (S + 0x60#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word rg (S + 0x3750#64) ⋆ (Eq ((Int.toBytes 4 hv.toInt).At (S + 0x3700#64)) ⋆ (Owned 8 (S + 0x68#64) ⋆ (Owned 8 (S + 0x70#64) ⋆ (Owned 8 (S + 0x78#64) ⋆ (Owned 8 (S + 0x80#64) ⋆ (Owned 8 (S + 0x88#64) ⋆ (Owned 8 (S + 0x90#64) ⋆ (Owned 8 (S + 0x98#64) ⋆ (Owned 8 (S + 0xa0#64) ⋆ (Owned 8 (S + 0xa8#64) ⋆ (w.lib ⋆ (K)))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t2 hcs hdu hs a2rax a2rdi a2rsi a2rdx a2rcx a2r8 a2r9 hm
  replace hdf := hdu.trans hdf
  refine hd_686 ext t2 S 0x0#64 kp E H mp y (Word mp (S + 0x60#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word rg (S + 0x3750#64) ⋆ (Eq ((Int.toBytes 4 hv.toInt).At (S + 0x3700#64)) ⋆ (Owned 8 (S + 0x70#64) ⋆ (Owned 8 (S + 0x78#64) ⋆ (Owned 8 (S + 0x80#64) ⋆ (Owned 8 (S + 0x88#64) ⋆ (Owned 8 (S + 0x90#64) ⋆ (Owned 8 (S + 0x98#64) ⋆ (Owned 8 (S + 0xa0#64) ⋆ (Owned 8 (S + 0xa8#64) ⋆ (w.lib ⋆ (K))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t3 hcs hdu hs a3rax a3rdi a3rsi a3rdx a3rcx a3r8 a3r9 hm
  replace hdf := hdu.trans hdf
  rw [a2rax] at a3rax
  rw [a2rax] at hm
  refine hd_687 ext t3 S 0x0#64 kp E H mp y (Word (S + 0xc0#64) (S + 0x68#64) ⋆ (Word mp (S + 0x60#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word rg (S + 0x3750#64) ⋆ (Eq ((Int.toBytes 4 hv.toInt).At (S + 0x3700#64)) ⋆ (Owned 8 (S + 0x70#64) ⋆ (Owned 8 (S + 0x78#64) ⋆ (Owned 8 (S + 0x80#64) ⋆ (Owned 8 (S + 0x88#64) ⋆ (Owned 8 (S + 0x90#64) ⋆ (Owned 8 (S + 0x98#64) ⋆ (Owned 8 (S + 0xa0#64) ⋆ (Owned 8 (S + 0xa8#64) ⋆ (w.lib ⋆ (K)))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t4 hcs hdu hs a4rax a4rdi a4rsi a4rdx a4rcx a4r8 a4r9 hm
  replace hdf := hdu.trans hdf
  refine hd_688 ext t4 S 0x0#64 kp E H mp y (Word (S + 0xc0#64) (S + 0x68#64) ⋆ (Word mp (S + 0x60#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word rg (S + 0x3750#64) ⋆ (Eq ((Int.toBytes 4 hv.toInt).At (S + 0x3700#64)) ⋆ (Owned 8 (S + 0x78#64) ⋆ (Owned 8 (S + 0x80#64) ⋆ (Owned 8 (S + 0x88#64) ⋆ (Owned 8 (S + 0x90#64) ⋆ (Owned 8 (S + 0x98#64) ⋆ (Owned 8 (S + 0xa0#64) ⋆ (Owned 8 (S + 0xa8#64) ⋆ (w.lib ⋆ (K))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t5 hcs hdu hs a5rax a5rdi a5rsi a5rdx a5rcx a5r8 a5r9 hm
  replace hdf := hdu.trans hdf
  rw [a4rax] at a5rax
  rw [a4rax] at hm
  refine hd_689 ext t5 _ ?_
  intro t6 hcg hdu hs2 a6rdi a6rsi a6rdx a6rcx a6r8 a6r9 a6rax hmu
  replace hdf := hdu.trans hdf
  replace hcs := hcg _ _ _ _ _ _ hcs
  rw [← hmu] at hm
  replace hs := (congrArg UInt64.toBitVec hs2).trans hs
  refine hd_690 ext t6 S 0x0#64 kp E H mp y (Word (S + 0x1d0#64) (S + 0x70#64) ⋆ (Word (S + 0xc0#64) (S + 0x68#64) ⋆ (Word mp (S + 0x60#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word rg (S + 0x3750#64) ⋆ (Eq ((Int.toBytes 4 hv.toInt).At (S + 0x3700#64)) ⋆ (Owned 8 (S + 0x80#64) ⋆ (Owned 8 (S + 0x88#64) ⋆ (Owned 8 (S + 0x90#64) ⋆ (Owned 8 (S + 0x98#64) ⋆ (Owned 8 (S + 0xa0#64) ⋆ (Owned 8 (S + 0xa8#64) ⋆ (w.lib ⋆ (K))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t7 hcs hdu hs a7rax a7rdi a7rsi a7rdx a7rcx a7r8 a7r9 hm
  replace hdf := hdu.trans hdf
  rw [a6rax] at a7rax
  rw [a6rax] at hm
  refine hd_691 ext t7 S 0x0#64 kp E H mp y (Word ((pcAt (Headers ext) 690).toBitVec + 0x5449#64) (S + 0x78#64) ⋆ (Word (S + 0x1d0#64) (S + 0x70#64) ⋆ (Word (S + 0xc0#64) (S + 0x68#64) ⋆ (Word mp (S + 0x60#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word rg (S + 0x3750#64) ⋆ (Eq ((Int.toBytes 4 hv.toInt).At (S + 0x3700#64)) ⋆ (Owned 8 (S + 0x80#64) ⋆ (Owned 8 (S + 0x88#64) ⋆ (Owned 8 (S + 0x90#64) ⋆ (Owned 8 (S + 0x98#64) ⋆ (Owned 8 (S + 0xa0#64) ⋆ (Owned 8 (S + 0xa8#64) ⋆ (w.lib ⋆ (K)))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t8 hcs hdu hs a8rax a8rdi a8rsi a8rdx a8rcx a8r8 a8r9 hm
  replace hdf := hdu.trans hdf
  refine hd_692 ext t8 S 0x0#64 kp E H mp y (Word ((pcAt (Headers ext) 690).toBitVec + 0x5449#64) (S + 0x78#64) ⋆ (Word (S + 0x1d0#64) (S + 0x70#64) ⋆ (Word (S + 0xc0#64) (S + 0x68#64) ⋆ (Word mp (S + 0x60#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word rg (S + 0x3750#64) ⋆ (Eq ((Int.toBytes 4 hv.toInt).At (S + 0x3700#64)) ⋆ (Owned 8 (S + 0x88#64) ⋆ (Owned 8 (S + 0x90#64) ⋆ (Owned 8 (S + 0x98#64) ⋆ (Owned 8 (S + 0xa0#64) ⋆ (Owned 8 (S + 0xa8#64) ⋆ (w.lib ⋆ (K))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t9 hcs hdu hs a9rax a9rdi a9rsi a9rdx a9rcx a9r8 a9r9 hm
  replace hdf := hdu.trans hdf
  rw [a8rax] at a9rax
  rw [a8rax] at hm
  refine hd_693 ext t9 S 0x0#64 kp E H mp y (Word (S + 0x21e0#64) (S + 0x80#64) ⋆ (Word ((pcAt (Headers ext) 690).toBitVec + 0x5449#64) (S + 0x78#64) ⋆ (Word (S + 0x1d0#64) (S + 0x70#64) ⋆ (Word (S + 0xc0#64) (S + 0x68#64) ⋆ (Word mp (S + 0x60#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word rg (S + 0x3750#64) ⋆ (Eq ((Int.toBytes 4 hv.toInt).At (S + 0x3700#64)) ⋆ (Owned 8 (S + 0x88#64) ⋆ (Owned 8 (S + 0x90#64) ⋆ (Owned 8 (S + 0x98#64) ⋆ (Owned 8 (S + 0xa0#64) ⋆ (Owned 8 (S + 0xa8#64) ⋆ (w.lib ⋆ (K)))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t10 hcs hdu hs a10rax a10rdi a10rsi a10rdx a10rcx a10r8 a10r9 hm
  replace hdf := hdu.trans hdf
  refine hd_694 ext t10 S 0x0#64 kp E H mp y (Word (S + 0x21e0#64) (S + 0x80#64) ⋆ (Word ((pcAt (Headers ext) 690).toBitVec + 0x5449#64) (S + 0x78#64) ⋆ (Word (S + 0x1d0#64) (S + 0x70#64) ⋆ (Word (S + 0xc0#64) (S + 0x68#64) ⋆ (Word mp (S + 0x60#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word rg (S + 0x3750#64) ⋆ (Eq ((Int.toBytes 4 hv.toInt).At (S + 0x3700#64)) ⋆ (Owned 8 (S + 0x90#64) ⋆ (Owned 8 (S + 0x98#64) ⋆ (Owned 8 (S + 0xa0#64) ⋆ (Owned 8 (S + 0xa8#64) ⋆ (w.lib ⋆ (K))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t11 hcs hdu hs a11rax a11rdi a11rsi a11rdx a11rcx a11r8 a11r9 hm
  replace hdf := hdu.trans hdf
  rw [a10rax] at a11rax
  rw [a10rax] at hm
  refine hd_695 ext t11 S 0x0#64 kp E H mp y rg (Word (S + 0x21d0#64) (S + 0x88#64) ⋆ (Word (S + 0x21e0#64) (S + 0x80#64) ⋆ (Word ((pcAt (Headers ext) 690).toBitVec + 0x5449#64) (S + 0x78#64) ⋆ (Word (S + 0x1d0#64) (S + 0x70#64) ⋆ (Word (S + 0xc0#64) (S + 0x68#64) ⋆ (Word mp (S + 0x60#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Eq ((Int.toBytes 4 hv.toInt).At (S + 0x3700#64)) ⋆ (Owned 8 (S + 0x90#64) ⋆ (Owned 8 (S + 0x98#64) ⋆ (Owned 8 (S + 0xa0#64) ⋆ (Owned 8 (S + 0xa8#64) ⋆ (w.lib ⋆ (K))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t12 hcs hdu hs a12rax a12rdi a12rsi a12rdx a12rcx a12r8 a12r9 hm
  replace hdf := hdu.trans hdf
  refine hd_696 ext t12 S 0x0#64 kp E H mp y (Word rg (S + 0x3750#64) ⋆ (Word (S + 0x21d0#64) (S + 0x88#64) ⋆ (Word (S + 0x21e0#64) (S + 0x80#64) ⋆ (Word ((pcAt (Headers ext) 690).toBitVec + 0x5449#64) (S + 0x78#64) ⋆ (Word (S + 0x1d0#64) (S + 0x70#64) ⋆ (Word (S + 0xc0#64) (S + 0x68#64) ⋆ (Word mp (S + 0x60#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Eq ((Int.toBytes 4 hv.toInt).At (S + 0x3700#64)) ⋆ (Owned 8 (S + 0x98#64) ⋆ (Owned 8 (S + 0xa0#64) ⋆ (Owned 8 (S + 0xa8#64) ⋆ (w.lib ⋆ (K))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t13 hcs hdu hs a13rax a13rdi a13rsi a13rdx a13rcx a13r8 a13r9 hm
  replace hdf := hdu.trans hdf
  rw [a12rax] at a13rax
  rw [a12rax] at hm
  refine hd_697 ext t13 _ ?_
  intro t14 hcg hdu hs2 a14rdi a14rsi a14rdx a14rcx a14r8 a14r9 a14rax hmu
  replace hdf := hdu.trans hdf
  replace hcs := hcg _ _ _ _ _ _ hcs
  rw [← hmu] at hm
  replace hs := (congrArg UInt64.toBitVec hs2).trans hs
  refine hd_698 ext t14 S 0x0#64 kp E H mp y (Word rg (S + 0x90#64) ⋆ (Word rg (S + 0x3750#64) ⋆ (Word (S + 0x21d0#64) (S + 0x88#64) ⋆ (Word (S + 0x21e0#64) (S + 0x80#64) ⋆ (Word ((pcAt (Headers ext) 690).toBitVec + 0x5449#64) (S + 0x78#64) ⋆ (Word (S + 0x1d0#64) (S + 0x70#64) ⋆ (Word (S + 0xc0#64) (S + 0x68#64) ⋆ (Word mp (S + 0x60#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Eq ((Int.toBytes 4 hv.toInt).At (S + 0x3700#64)) ⋆ (Owned 8 (S + 0xa0#64) ⋆ (Owned 8 (S + 0xa8#64) ⋆ (w.lib ⋆ (K))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t15 hcs hdu hs a15rax a15rdi a15rsi a15rdx a15rcx a15r8 a15r9 hm
  replace hdf := hdu.trans hdf
  rw [a14rax] at a15rax
  rw [a14rax] at hm
  refine hd_699 ext t15 S 0x0#64 kp E H mp y (Word ((pcAt (Headers ext) 698).toBitVec + 0x5388#64) (S + 0x98#64) ⋆ (Word rg (S + 0x90#64) ⋆ (Word rg (S + 0x3750#64) ⋆ (Word (S + 0x21d0#64) (S + 0x88#64) ⋆ (Word (S + 0x21e0#64) (S + 0x80#64) ⋆ (Word ((pcAt (Headers ext) 690).toBitVec + 0x5449#64) (S + 0x78#64) ⋆ (Word (S + 0x1d0#64) (S + 0x70#64) ⋆ (Word (S + 0xc0#64) (S + 0x68#64) ⋆ (Word mp (S + 0x60#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Eq ((Int.toBytes 4 hv.toInt).At (S + 0x3700#64)) ⋆ (Owned 8 (S + 0xa0#64) ⋆ (Owned 8 (S + 0xa8#64) ⋆ (w.lib ⋆ (K)))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t16 hcs hdu hs a16rax a16rdi a16rsi a16rdx a16rcx a16r8 a16r9 hm
  replace hdf := hdu.trans hdf
  refine hd_700 ext t16 S 0x0#64 kp E H mp y (Word ((pcAt (Headers ext) 698).toBitVec + 0x5388#64) (S + 0x98#64) ⋆ (Word rg (S + 0x90#64) ⋆ (Word rg (S + 0x3750#64) ⋆ (Word (S + 0x21d0#64) (S + 0x88#64) ⋆ (Word (S + 0x21e0#64) (S + 0x80#64) ⋆ (Word ((pcAt (Headers ext) 690).toBitVec + 0x5449#64) (S + 0x78#64) ⋆ (Word (S + 0x1d0#64) (S + 0x70#64) ⋆ (Word (S + 0xc0#64) (S + 0x68#64) ⋆ (Word mp (S + 0x60#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Eq ((Int.toBytes 4 hv.toInt).At (S + 0x3700#64)) ⋆ (Owned 8 (S + 0xa8#64) ⋆ (w.lib ⋆ (K))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t17 hcs hdu hs a17rax a17rdi a17rsi a17rdx a17rcx a17r8 a17r9 hm
  replace hdf := hdu.trans hdf
  rw [a16rax] at a17rax
  rw [a16rax] at hm
  refine hd_701 ext t17 S 0x0#64 kp E H mp y (Word (S + 0x2200#64) (S + 0xa0#64) ⋆ (Word ((pcAt (Headers ext) 698).toBitVec + 0x5388#64) (S + 0x98#64) ⋆ (Word rg (S + 0x90#64) ⋆ (Word rg (S + 0x3750#64) ⋆ (Word (S + 0x21d0#64) (S + 0x88#64) ⋆ (Word (S + 0x21e0#64) (S + 0x80#64) ⋆ (Word ((pcAt (Headers ext) 690).toBitVec + 0x5449#64) (S + 0x78#64) ⋆ (Word (S + 0x1d0#64) (S + 0x70#64) ⋆ (Word (S + 0xc0#64) (S + 0x68#64) ⋆ (Word mp (S + 0x60#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Eq ((Int.toBytes 4 hv.toInt).At (S + 0x3700#64)) ⋆ (Owned 8 (S + 0xa8#64) ⋆ (w.lib ⋆ (K)))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t18 hcs hdu hs a18rax a18rdi a18rsi a18rdx a18rcx a18r8 a18r9 hm
  replace hdf := hdu.trans hdf
  refine hd_702 ext t18 S 0x0#64 kp E H mp y (Word (S + 0x2200#64) (S + 0xa0#64) ⋆ (Word ((pcAt (Headers ext) 698).toBitVec + 0x5388#64) (S + 0x98#64) ⋆ (Word rg (S + 0x90#64) ⋆ (Word rg (S + 0x3750#64) ⋆ (Word (S + 0x21d0#64) (S + 0x88#64) ⋆ (Word (S + 0x21e0#64) (S + 0x80#64) ⋆ (Word ((pcAt (Headers ext) 690).toBitVec + 0x5449#64) (S + 0x78#64) ⋆ (Word (S + 0x1d0#64) (S + 0x70#64) ⋆ (Word (S + 0xc0#64) (S + 0x68#64) ⋆ (Word mp (S + 0x60#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Eq ((Int.toBytes 4 hv.toInt).At (S + 0x3700#64)) ⋆ (w.lib ⋆ (K))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t19 hcs hdu hs a19rax a19rdi a19rsi a19rdx a19rcx a19r8 a19r9 hm
  replace hdf := hdu.trans hdf
  rw [a18rax] at a19rax
  rw [a18rax] at hm
  refine hd_703 ext t19 S 0x0#64 kp E H mp y hv (Word (S + 0x2280#64) (S + 0xa8#64) ⋆ (Word (S + 0x2200#64) (S + 0xa0#64) ⋆ (Word ((pcAt (Headers ext) 698).toBitVec + 0x5388#64) (S + 0x98#64) ⋆ (Word rg (S + 0x90#64) ⋆ (Word rg (S + 0x3750#64) ⋆ (Word (S + 0x21d0#64) (S + 0x88#64) ⋆ (Word (S + 0x21e0#64) (S + 0x80#64) ⋆ (Word ((pcAt (Headers ext) 690).toBitVec + 0x5449#64) (S + 0x78#64) ⋆ (Word (S + 0x1d0#64) (S + 0x70#64) ⋆ (Word (S + 0xc0#64) (S + 0x68#64) ⋆ (Word mp (S + 0x60#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (K))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t20 hcs hdu hs a20rax a20rdi a20rsi a20rdx a20rcx a20r8 a20r9 hm
  replace hdf := hdu.trans hdf
  rw [a19rax] at a20rax
  split
  all_goals rename_i hc
  · skip
    exact hk t20 0x0#64 (.inl ⟨hc, rfl⟩) hcs hdf hs (mem_perm hm (by ac_rfl))
  refine hd_705 ext t20 S 0x0#64 kp E H mp y (Eq ((Int.toBytes 4 hv.toInt).At (S + 0x3700#64)) ⋆ (Word (S + 0x2280#64) (S + 0xa8#64) ⋆ (Word (S + 0x2200#64) (S + 0xa0#64) ⋆ (Word ((pcAt (Headers ext) 698).toBitVec + 0x5388#64) (S + 0x98#64) ⋆ (Word rg (S + 0x90#64) ⋆ (Word rg (S + 0x3750#64) ⋆ (Word (S + 0x21d0#64) (S + 0x88#64) ⋆ (Word (S + 0x21e0#64) (S + 0x80#64) ⋆ (Word ((pcAt (Headers ext) 690).toBitVec + 0x5449#64) (S + 0x78#64) ⋆ (Word (S + 0x1d0#64) (S + 0x70#64) ⋆ (Word (S + 0xc0#64) (S + 0x68#64) ⋆ (Word mp (S + 0x60#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (K)))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t21 hcs hdu hs a21rax a21rdi a21rsi a21rdx a21rcx a21r8 a21r9 hm
  replace hdf := hdu.trans hdf
  rw [a20rax] at a21rax
  exact hk t21 (S + 0x2300#64) (.inr ⟨hc, rfl⟩) hcs hdf hs (mem_perm hm (by ac_rfl))

set_option maxRecDepth 8000 in
/-- The call of `pure_sign_request`. -/
theorem sign_stage (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] {w : World} {d : Nat}
    {Tm : List UInt8 → List UInt8 → Prop} (o : OutsideSign w (Headers ext) d) (h : OutsideHeaders w (Headers ext) d Tm) (lit : HeaderLiterals w ext)
    (t : MachineData) (S x kp E H mp y : BitVec 64) (M K : Mem 64 → Prop) (post : MachineState → Prop)
    (hal : S.toNat % 16 = 0) (hdf : t.df = false) (hs : t.regs.rsp.toBitVec = S) (hcs : CS t x kp E H mp y) (rg sh : BitVec 64) (i : SignInput)
    (hsign : ∀ (i : SignInput) (f : Nat → BitVec 64) (M : Mem 64 → Prop) (old : BitVec 64), Fields w M f i →
      FnAt (Headers ext) w.lib d (pcAt (Headers ext) 355)
        (fun t P => P = Request t.regs.rdi.toBitVec f ⋆ (Word old t.regs.rsi.toBitVec ⋆ M)) (SignResult w i f M old))
    (fld : Fields w M (reqPtrs ext S mp rg sh x) i)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word mp (S + 0x60#64) ⋆ (Word (S + 0xc0#64) (S + 0x68#64) ⋆ (Word (S + 0x1d0#64) (S + 0x70#64) ⋆ (Word ((pcAt (Headers ext) 690).toBitVec + 0x5449#64) (S + 0x78#64) ⋆ (Word (S + 0x21e0#64) (S + 0x80#64) ⋆ (Word (S + 0x21d0#64) (S + 0x88#64) ⋆ (Word rg (S + 0x90#64) ⋆ (Word ((pcAt (Headers ext) 698).toBitVec + 0x5388#64) (S + 0x98#64) ⋆ (Word (S + 0x2200#64) (S + 0xa0#64) ⋆ (Word (S + 0x2280#64) (S + 0xa8#64) ⋆ (Owned 8 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xb8#64) ⋆ (Owned 8 (S + 0x58#64) ⋆ (Word sh (S + 0x3758#64) ⋆ (Jvm w E false ⋆ (M ⋆ (w.lib ⋆ (K))))))))))))))))))))
    (hf : ∀ u : MachineData, u.df = false → u.regs.rsp.toBitVec = S → u.regs.rbx.toBitVec = 0xffffffff#64 → w.Fails ∨ ¬ Fits i →
      (u.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Request (S + 0x60#64) (reqPtrs ext S mp rg sh x) ⋆ (Word 0x0#64 (S + 0x58#64) ⋆ (Word sh (S + 0x3758#64) ⋆ (Jvm w E true ⋆ (M ⋆ (w.lib ⋆ (K))))))))) → Runs (Headers ext) u (pcAt (Headers ext) 727) post)
    (hk : ∀ (u : MachineData) (p : BitVec 64) (pad : List UInt8), CS u x kp E H mp y → u.df = false → u.regs.rsp.toBitVec = S →
      p ≠ 0#64 → ((pureSignRequest i).authorization ++ 0 :: pad).length = 1024 →
      (u.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Request (S + 0x60#64) (reqPtrs ext S mp rg sh x) ⋆ (Word p (S + 0x58#64) ⋆ (Eq (((pureSignRequest i).authorization ++ 0 :: pad).At p) ⋆ (w.Alloc p 1024 ⋆ (Word sh (S + 0x3758#64) ⋆ (Jvm w E false ⋆ (M ⋆ (w.lib ⋆ (K))))))))))) → Runs (Headers ext) u (pcAt (Headers ext) 716) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 706) post := by
  refine hd_706 ext t S x kp E H mp y (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word mp (S + 0x60#64) ⋆ (Word (S + 0xc0#64) (S + 0x68#64) ⋆ (Word (S + 0x1d0#64) (S + 0x70#64) ⋆ (Word ((pcAt (Headers ext) 690).toBitVec + 0x5449#64) (S + 0x78#64) ⋆ (Word (S + 0x21e0#64) (S + 0x80#64) ⋆ (Word (S + 0x21d0#64) (S + 0x88#64) ⋆ (Word rg (S + 0x90#64) ⋆ (Word ((pcAt (Headers ext) 698).toBitVec + 0x5388#64) (S + 0x98#64) ⋆ (Word (S + 0x2200#64) (S + 0xa0#64) ⋆ (Word (S + 0x2280#64) (S + 0xa8#64) ⋆ (Owned 8 (S + 0xb8#64) ⋆ (Owned 8 (S + 0x58#64) ⋆ (Word sh (S + 0x3758#64) ⋆ (Jvm w E false ⋆ (M ⋆ (w.lib ⋆ (K))))))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t1 hcs hdu hs a1rax a1rdi a1rsi a1rdx a1rcx a1r8 a1r9 hm
  replace hdf := hdu.trans hdf
  refine hd_708 ext t1 S x kp E H mp y sh (Word x (S + 0xb0#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word mp (S + 0x60#64) ⋆ (Word (S + 0xc0#64) (S + 0x68#64) ⋆ (Word (S + 0x1d0#64) (S + 0x70#64) ⋆ (Word ((pcAt (Headers ext) 690).toBitVec + 0x5449#64) (S + 0x78#64) ⋆ (Word (S + 0x21e0#64) (S + 0x80#64) ⋆ (Word (S + 0x21d0#64) (S + 0x88#64) ⋆ (Word rg (S + 0x90#64) ⋆ (Word ((pcAt (Headers ext) 698).toBitVec + 0x5388#64) (S + 0x98#64) ⋆ (Word (S + 0x2200#64) (S + 0xa0#64) ⋆ (Word (S + 0x2280#64) (S + 0xa8#64) ⋆ (Jvm w E false ⋆ (M ⋆ (w.lib ⋆ (K)))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t2 hcs hdu hs a2rax a2rdi a2rsi a2rdx a2rcx a2r8 a2r9 hm
  replace hdf := hdu.trans hdf
  replace hm := mem_perm (Q := Request (S + 0x60#64) (reqPtrs ext S mp rg sh x) ⋆ (Word ((pcAt (Headers ext) 714).toBitVec) (S - 8#64) ⋆ (Word 0x0#64 (S + 0x58#64) ⋆ (Word sh (S + 0x3758#64) ⋆ (Reserve d (S - 8#64) ⋆ (Jvm w E false ⋆ (M ⋆ (w.lib ⋆ (K))))))))) hm (by rw [request_words]; simp only [reqPtrs]; ac_rfl)
  replace hm := mem_perm (Q := Word ((pcAt (Headers ext) 714).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((Request (S + 0x60#64) (reqPtrs ext S mp rg sh x) ⋆ (Word 0x0#64 (S + 0x58#64) ⋆ (M))) ⋆ (w.lib ⋆ (Word sh (S + 0x3758#64) ⋆ (Jvm w E false ⋆ (K))))))) hm (by ac_rfl)
  refine call_at (P := Request (S + 0x60#64) (reqPtrs ext S mp rg sh x) ⋆ (Word 0x0#64 (S + 0x58#64) ⋆ (M))) (R := Word sh (S + 0x3758#64) ⋆ (Jvm w E false ⋆ (K))) (hsign i _ M 0x0#64 fld) S (S - 8#64) rfl hal hs hdf (by rw [a2rdi, a2rsi]) hm ?_
  intro t3 Q hQ hsv hdf hs hm
  replace hcs := hcs.saved hsv
  clear hsv
  simp only [SignResult] at hQ
  rw [a2rdi, a2rsi] at hQ
  rcases hQ with ⟨p, pad, hax, hp, hpl, hQ⟩ | ⟨hax, hwhy, hQ⟩
  · skip
    rw [hQ] at hm
    replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word sh (S + 0x3758#64) ⋆ (Jvm w E false ⋆ (K ⋆ (Request (S + 0x60#64) (reqPtrs ext S mp rg sh x) ⋆ (Word p (S + 0x58#64) ⋆ (Eq (((pureSignRequest i).authorization ++ 0 :: pad).At p) ⋆ (w.Alloc p 1024 ⋆ (M))))))))))) hm (by ac_rfl)
    refine hd_714 ext t3 S x kp E H mp y (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word sh (S + 0x3758#64) ⋆ (Jvm w E false ⋆ (K ⋆ (Request (S + 0x60#64) (reqPtrs ext S mp rg sh x) ⋆ (Word p (S + 0x58#64) ⋆ (Eq (((pureSignRequest i).authorization ++ 0 :: pad).At p) ⋆ (w.Alloc p 1024 ⋆ (M))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
    intro t4 hcs hdu hs a4rax a4rdi a4rsi a4rdx a4rcx a4r8 a4r9 hm
    replace hdf := hdu.trans hdf
    split
    all_goals rename_i hc
    rotate_left
    · exact absurd hax hc
    exact hk t4 p pad hcs hdf hs hp hpl (mem_perm hm (by ac_rfl))
  rw [hQ] at hm
  replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word sh (S + 0x3758#64) ⋆ (Jvm w E false ⋆ (K ⋆ (Request (S + 0x60#64) (reqPtrs ext S mp rg sh x) ⋆ (Word 0x0#64 (S + 0x58#64) ⋆ (M))))))))) hm (by ac_rfl)
  refine hd_714 ext t3 S x kp E H mp y (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word sh (S + 0x3758#64) ⋆ (Jvm w E false ⋆ (K ⋆ (Request (S + 0x60#64) (reqPtrs ext S mp rg sh x) ⋆ (Word 0x0#64 (S + 0x58#64) ⋆ (M))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t5 hcs hdu hs a5rax a5rdi a5rsi a5rdx a5rcx a5r8 a5r9 hm
  replace hdf := hdu.trans hdf
  split
  all_goals rename_i hc
  · exact absurd (hax.symm.trans hc) (by decide)
  refine hd_755 ext t5 _ ?_
  intro t6 hcg hdu hs2 a6rax a6rdi a6rdx a6rcx a6r8 a6r9 a6rsi hmu
  replace hdf := hdu.trans hdf
  replace hcs := hcg _ _ _ _ _ _ hcs
  rw [← hmu] at hm
  replace hs := (congrArg UInt64.toBitVec hs2).trans hs
  refine hd_757 ext t6 S x kp E H mp y (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word sh (S + 0x3758#64) ⋆ (Jvm w E false ⋆ (K ⋆ (Request (S + 0x60#64) (reqPtrs ext S mp rg sh x) ⋆ (Word 0x0#64 (S + 0x58#64) ⋆ (M)))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t7 hcs hdu hs a7rax a7rdi a7rsi a7rdx a7rcx a7r8 a7r9 hm
  replace hdf := hdu.trans hdf
  rw [a6rsi] at a7rsi
  replace hm := mem_perm (Q := Word ((pcAt (Headers ext) 759).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((Jvm w E false) ⋆ (w.lib ⋆ (Word sh (S + 0x3758#64) ⋆ (K ⋆ (Request (S + 0x60#64) (reqPtrs ext S mp rg sh x) ⋆ (Word 0x0#64 (S + 0x58#64) ⋆ (M))))))))) hm (by ac_rfl)
  refine call_at (P := Jvm w E false) (R := Word sh (S + 0x3758#64) ⋆ (K ⋆ (Request (S + 0x60#64) (reqPtrs ext S mp rg sh x) ⋆ (Word 0x0#64 (S + 0x58#64) ⋆ (M))))) h.jthrow S (S - 8#64) rfl hal hs hdf (⟨⟨_, by rw [a7rsi]; exact lit.signFailed⟩, by rw [a7rdi]⟩) hm ?_
  intro t8 Q hQ hsv hdf hs hm
  replace hcs := hcs.saved hsv
  clear hsv
  rw [a7rdi] at hQ
  rw [hQ] at hm
  replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word sh (S + 0x3758#64) ⋆ (K ⋆ (Request (S + 0x60#64) (reqPtrs ext S mp rg sh x) ⋆ (Word 0x0#64 (S + 0x58#64) ⋆ (M ⋆ (Jvm w E true))))))))) hm (by ac_rfl)
  refine hd_759 ext t8 S x kp E H mp y (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word sh (S + 0x3758#64) ⋆ (K ⋆ (Request (S + 0x60#64) (reqPtrs ext S mp rg sh x) ⋆ (Word 0x0#64 (S + 0x58#64) ⋆ (M ⋆ (Jvm w E true))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t9 hcs hdu hs a9rax a9rdi a9rsi a9rdx a9rcx a9r8 a9r9 hm
  replace hdf := hdu.trans hdf
  exact hf t9 hdf hs hcs.1 hwhy (mem_perm hm (by ac_rfl))

/-- Freeing the signature. -/
theorem free_stage (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] {w : World} {d : Nat}
    {Tm : List UInt8 → List UInt8 → Prop} (o : OutsideSign w (Headers ext) d) (h : OutsideHeaders w (Headers ext) d Tm) (lit : HeaderLiterals w ext)
    (t : MachineData) (S x kp E H mp y : BitVec 64) (M K : Mem 64 → Prop) (post : MachineState → Prop)
    (hal : S.toNat % 16 = 0) (hdf : t.df = false) (hs : t.regs.rsp.toBitVec = S) (hcs : CS t x kp E H mp y) (p : BitVec 64) (au pad : List UInt8) (hS58 : S + 0x58#64 ≠ 0#64)
    (hpl : (au ++ 0 :: pad).length = 1024)
    (hfree : ∀ p : BitVec 64, FnAt (Headers ext) w.lib d (pcAt (Headers ext) 611)
      (fun t P => t.regs.rdi.toBitVec ≠ 0#64 ∧ P = Word p t.regs.rdi.toBitVec ⋆ Block w p)
      (fun t _ Q => Q = Word 0#64 t.regs.rdi.toBitVec))
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word p (S + 0x58#64) ⋆ (Eq ((au ++ 0 :: pad).At p) ⋆ (w.Alloc p 1024 ⋆ (w.lib ⋆ (K)))))))
    (hk : ∀ u : MachineData, CS u x kp E H mp y → u.df = false → u.regs.rsp.toBitVec = S →
      (u.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 (S + 0x58#64) ⋆ (w.lib ⋆ (K))))) → Runs (Headers ext) u (pcAt (Headers ext) 727) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 724) post := by
  refine hd_724 ext t S x kp E H mp y (Reserve d (S - 8#64) ⋆ (Word p (S + 0x58#64) ⋆ (Eq ((au ++ 0 :: pad).At p) ⋆ (w.Alloc p 1024 ⋆ (w.lib ⋆ (K)))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t1 hcs hdu hs a1rax a1rdi a1rsi a1rdx a1rcx a1r8 a1r9 hm
  replace hdf := hdu.trans hdf
  replace hm : _ =⋆ Block w p ⋆ (Word ((pcAt (Headers ext) 727).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word p (S + 0x58#64) ⋆ (w.lib ⋆ (K))))) := sep_mono (fun _ hx => .inr ⟨au ++ 0 :: pad, by rw [hpl]; exact hx⟩) (fun _ h => h) (mem_perm (Q := (Eq ((au ++ 0 :: pad).At p) ⋆ w.Alloc p 1024) ⋆ (Word ((pcAt (Headers ext) 727).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word p (S + 0x58#64) ⋆ (w.lib ⋆ (K)))))) hm (by ac_rfl))
  replace hm := mem_perm (Q := Word ((pcAt (Headers ext) 727).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((Word p (S + 0x58#64) ⋆ (Block w p)) ⋆ (w.lib ⋆ (K))))) hm (by ac_rfl)
  refine call_at (P := Word p (S + 0x58#64) ⋆ (Block w p)) (R := K) (hfree p) S (S - 8#64) rfl hal hs hdf (⟨by rw [a1rdi]; exact hS58, by rw [a1rdi]⟩) hm ?_
  intro t2 Q hQ hsv hdf hs hm
  replace hcs := hcs.saved hsv
  clear hsv
  rw [a1rdi] at hQ
  rw [hQ] at hm
  replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (K ⋆ (Word 0#64 (S + 0x58#64)))))) hm (by ac_rfl)
  replace hm := Owned.intro (n := 8) (mem_perm (Q := Word 0#64 (S + 0x58#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (K))))) hm (by ac_rfl)) (Int.toBytes_length 8 _)
  exact hk t2 hcs hdf hs (mem_perm hm (by ac_rfl))

theorem auth_nonzero {w : World} {M : Mem 64 → Prop} {f : Nat → BitVec 64} {i : SignInput} (fld : Fields w M f i) :
    0 ∉ (pureSignRequest i).authorization := by
  have h1 := fld.accessKey.1; have h2 := fld.dateStamp.1; have h3 := fld.region.1; have h4 := fld.service.1
  have h5 : 0 ∉ signature i := hex_nonzero _
  have h6 := signed_nonzero i
  have h := Option.some.inj ((ren_auth i.accessKey i.dateStamp i.region i.service (signedHeaders i) (signature i)).symm.trans
    (show _ = some (pureSignRequest i).authorization from ren_auth _ _ _ _ _ _))
  rw [← h]
  have a1 : (0 : UInt8) ∉ ascii "AWS4-HMAC-SHA256 Credential=" := by decide
  have a2 : (0 : UInt8) ∉ ascii "/" := by decide
  have a3 : (0 : UInt8) ∉ ascii "/aws4_request" := by decide
  have a4 : (0 : UInt8) ∉ ascii ", SignedHeaders=" := by decide
  have a5 : (0 : UInt8) ∉ ascii ", Signature=" := by decide
  simp only [List.mem_append, not_or]
  simp_all only [not_false_eq_true, and_self]

theorem line_nonzero {n v : List UInt8} (h1 : 0 ∉ n) (h2 : 0 ∉ v) : 0 ∉ n ++ ascii ": " ++ v := by
  have : (0 : UInt8) ∉ ascii ": " := by decide
  simp only [List.mem_append, not_or]; exact ⟨⟨h1, this⟩, h2⟩

theorem field_fits {n v : List UInt8} (hn : n.length ≤ 20) (hv : v.length < 6000) : ¬ 0x1800 ≤ (n ++ ascii ": " ++ v).length := by
  have : (ascii ": ").length = 2 := by decide
  simp only [List.length_append]; omega


set_option maxRecDepth 4000 in
/-- The header lines. -/
theorem lines_stage (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] {w : World} {d : Nat}
    {Tm : List UInt8 → List UInt8 → Prop} (o : OutsideSign w (Headers ext) d) (h : OutsideHeaders w (Headers ext) d Tm) (lit : HeaderLiterals w ext)
    (t : MachineData) (S x kp E H mp y : BitVec 64) (M K : Mem 64 → Prop) (post : MachineState → Prop)
    (hal : S.toNat % 16 = 0) (hdf : t.df = false) (hs : t.regs.rsp.toBitVec = S) (hcs : CS t x kp E H mp y) (p l sh : BitVec 64) (hv : BitVec 32) (au pad ts sha token : List UInt8) (lines : List (List UInt8))
    (hpl : (au ++ 0 :: pad).length = 1024) (hau : 0 ∉ au) (hts : Str w M (S + 0x21e0#64) ts) (hsh : Str w M sh sha)
    (htk : hv ≠ 0#32 → Str w M (S + 0x2300#64) token)
    (htl : ts.length = 16) (hsl : sha.length ≤ 64) (hkl : token.length < 5120)
    (hadd : ∀ (M : Mem 64 → Prop) (lines : List (List UInt8)) (l : BitVec 64) (name v : List UInt8), 0 ∉ name ++ ascii ": " ++ v →
      FnAt (Headers ext) w.lib d (pcAt (Headers ext) 572)
        (fun t P => Str w M t.regs.rdx.toBitVec name ∧ Str w M t.regs.rcx.toBitVec v ∧
          P = Jvm w t.regs.rdi.toBitVec false ⋆ (Word l t.regs.rsi.toBitVec ⋆ (w.Slist l lines ⋆ M)))
        (FieldResult w M l lines name v))
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word p (S + 0x58#64) ⋆ (Eq ((au ++ 0 :: pad).At p) ⋆ (w.Alloc p 1024 ⋆ (Word sh (S + 0x3758#64) ⋆ (Eq ((Int.toBytes 4 hv.toInt).At (S + 0x3700#64)) ⋆ (Jvm w E false ⋆ (Word l H ⋆ (w.Slist l lines ⋆ (M ⋆ (w.lib ⋆ (K)))))))))))))
    (hf : ∀ (u : MachineData) (l' : BitVec 64) (ls : List (List UInt8)), u.df = false → u.regs.rsp.toBitVec = S → u.regs.rbx.toBitVec = 0xffffffff#64 → w.Fails →
      (u.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word p (S + 0x58#64) ⋆ (Eq ((au ++ 0 :: pad).At p) ⋆ (w.Alloc p 1024 ⋆ (Word sh (S + 0x3758#64) ⋆ (Eq ((Int.toBytes 4 hv.toInt).At (S + 0x3700#64)) ⋆ (Jvm w E true ⋆ (Word l' H ⋆ (w.Slist l' ls ⋆ (M ⋆ (w.lib ⋆ (K))))))))))))) → Runs (Headers ext) u (pcAt (Headers ext) 724) post)
    (hk : ∀ (u : MachineData) (l' : BitVec 64) (o : Option (List UInt8)), (hv = 0#32 ∧ o = none) ∨ (hv ≠ 0#32 ∧ o = some token) →
      u.df = false → u.regs.rsp.toBitVec = S → u.regs.rbx.toBitVec = 0#64 →
      (u.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word p (S + 0x58#64) ⋆ (Eq ((au ++ 0 :: pad).At p) ⋆ (w.Alloc p 1024 ⋆ (Word sh (S + 0x3758#64) ⋆ (Eq ((Int.toBytes 4 hv.toInt).At (S + 0x3700#64)) ⋆ (Jvm w E false ⋆ (Word l' H ⋆ (w.Slist l' (lines ++ ([ascii "x-amz-date" ++ ascii ": " ++ ts, ascii "x-amz-content-sha256" ++ ascii ": " ++ sha] ++ (match o with | some v => [ascii "x-amz-security-token" ++ ascii ": " ++ v] | none => []) ++ [ascii "Authorization" ++ ascii ": " ++ au])) ⋆ (M ⋆ (w.lib ⋆ (K))))))))))))) → Runs (Headers ext) u (pcAt (Headers ext) 724) post) :
    Runs (Headers ext) t (pcAt (Headers ext) 716) post := by
  refine hd_716 ext t S x kp E H mp y (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word p (S + 0x58#64) ⋆ (Eq ((au ++ 0 :: pad).At p) ⋆ (w.Alloc p 1024 ⋆ (Word sh (S + 0x3758#64) ⋆ (Eq ((Int.toBytes 4 hv.toInt).At (S + 0x3700#64)) ⋆ (Jvm w E false ⋆ (Word l H ⋆ (w.Slist l lines ⋆ (M ⋆ (w.lib ⋆ (K))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t1 hcs hdu hs a1rax a1rdi a1rsi a1rdx a1rcx a1r8 a1r9 hm
  replace hdf := hdu.trans hdf
  refine hd_717 ext t1 _ ?_
  intro t2 hcg hdu hs2 a2rax a2rdi a2rsi a2rcx a2r8 a2r9 a2rdx hmu
  replace hdf := hdu.trans hdf
  replace hcs := hcg _ _ _ _ _ _ hcs
  rw [← hmu] at hm
  replace a2rcx := (congrArg UInt64.toBitVec a2rcx).trans a1rcx
  replace hs := (congrArg UInt64.toBitVec hs2).trans hs
  refine hd_718 ext t2 S x kp E H mp y (Reserve d (S - 8#64) ⋆ (Word p (S + 0x58#64) ⋆ (Eq ((au ++ 0 :: pad).At p) ⋆ (w.Alloc p 1024 ⋆ (Word sh (S + 0x3758#64) ⋆ (Eq ((Int.toBytes 4 hv.toInt).At (S + 0x3700#64)) ⋆ (Jvm w E false ⋆ (Word l H ⋆ (w.Slist l lines ⋆ (M ⋆ (w.lib ⋆ (K)))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t3 hcs hdu hs a3rax a3rdi a3rsi a3rdx a3rcx a3r8 a3r9 hm
  replace hdf := hdu.trans hdf
  rw [a2rdx] at a3rdx
  rw [a2rcx] at a3rcx
  replace hm := mem_perm (Q := Word ((pcAt (Headers ext) 721).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((Jvm w E false ⋆ (Word l H ⋆ (w.Slist l lines ⋆ (M)))) ⋆ (w.lib ⋆ (Word p (S + 0x58#64) ⋆ (Eq ((au ++ 0 :: pad).At p) ⋆ (w.Alloc p 1024 ⋆ (Word sh (S + 0x3758#64) ⋆ (Eq ((Int.toBytes 4 hv.toInt).At (S + 0x3700#64)) ⋆ (K)))))))))) hm (by ac_rfl)
  refine call_at (P := Jvm w E false ⋆ (Word l H ⋆ (w.Slist l lines ⋆ (M)))) (R := Word p (S + 0x58#64) ⋆ (Eq ((au ++ 0 :: pad).At p) ⋆ (w.Alloc p 1024 ⋆ (Word sh (S + 0x3758#64) ⋆ (Eq ((Int.toBytes 4 hv.toInt).At (S + 0x3700#64)) ⋆ (K)))))) (hadd M lines l (ascii "x-amz-date") ts (line_nonzero (by decide) hts.1)) S (S - 8#64) rfl hal hs hdf (⟨by rw [a3rdx]; exact .const _ lit.date (by decide), by rw [a3rcx]; exact hts, by rw [a3rdi, a3rsi]⟩) hm ?_
  intro t4 Q hQ hsv hdf hs hm
  replace hcs := hcs.saved hsv
  clear hsv
  simp only [FieldResult] at hQ
  rw [a3rdi, a3rsi] at hQ
  rcases hQ with ⟨hax, l1, hQ⟩ | ⟨hax, hwhy, hQ⟩
  rotate_left
  · skip
    rw [hQ] at hm
    replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word p (S + 0x58#64) ⋆ (Eq ((au ++ 0 :: pad).At p) ⋆ (w.Alloc p 1024 ⋆ (Word sh (S + 0x3758#64) ⋆ (Eq ((Int.toBytes 4 hv.toInt).At (S + 0x3700#64)) ⋆ (K ⋆ (Jvm w E true ⋆ (Word l H ⋆ (w.Slist l lines ⋆ (M))))))))))))) hm (by ac_rfl)
    refine hd_721 ext t4 S x kp E H mp y (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word p (S + 0x58#64) ⋆ (Eq ((au ++ 0 :: pad).At p) ⋆ (w.Alloc p 1024 ⋆ (Word sh (S + 0x3758#64) ⋆ (Eq ((Int.toBytes 4 hv.toInt).At (S + 0x3700#64)) ⋆ (K ⋆ (Jvm w E true ⋆ (Word l H ⋆ (w.Slist l lines ⋆ (M))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
    intro t5 hcs hdu hs a5rax a5rdi a5rsi a5rdx a5rcx a5r8 a5r9 hm
    replace hdf := hdu.trans hdf
    split
    all_goals rename_i hc
    · exact absurd hc hax
    exact hf t5 l lines hdf hs hcs.1 (hwhy.resolve_right (field_fits (by decide) (htl ▸ by decide))) (mem_perm hm (by ac_rfl))
  rw [hQ] at hm
  replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word p (S + 0x58#64) ⋆ (Eq ((au ++ 0 :: pad).At p) ⋆ (w.Alloc p 1024 ⋆ (Word sh (S + 0x3758#64) ⋆ (Eq ((Int.toBytes 4 hv.toInt).At (S + 0x3700#64)) ⋆ (K ⋆ (Jvm w E false ⋆ (Word l1 H ⋆ (w.Slist l1 (lines ++ [ascii "x-amz-date" ++ ascii ": " ++ ts]) ⋆ (M))))))))))))) hm (by ac_rfl)
  refine hd_721 ext t4 S x kp E H mp y (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word p (S + 0x58#64) ⋆ (Eq ((au ++ 0 :: pad).At p) ⋆ (w.Alloc p 1024 ⋆ (Word sh (S + 0x3758#64) ⋆ (Eq ((Int.toBytes 4 hv.toInt).At (S + 0x3700#64)) ⋆ (K ⋆ (Jvm w E false ⋆ (Word l1 H ⋆ (w.Slist l1 (lines ++ [ascii "x-amz-date" ++ ascii ": " ++ ts]) ⋆ (M))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t6 hcs hdu hs a6rax a6rdi a6rsi a6rdx a6rcx a6r8 a6r9 hm
  replace hdf := hdu.trans hdf
  split
  all_goals rename_i hc
  rotate_left
  · exact absurd hax hc
  refine hd_761 ext t6 S 0xffffffff#64 kp E H mp y sh (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word p (S + 0x58#64) ⋆ (Eq ((au ++ 0 :: pad).At p) ⋆ (w.Alloc p 1024 ⋆ (Eq ((Int.toBytes 4 hv.toInt).At (S + 0x3700#64)) ⋆ (K ⋆ (Jvm w E false ⋆ (Word l1 H ⋆ (w.Slist l1 (lines ++ [ascii "x-amz-date" ++ ascii ": " ++ ts]) ⋆ (M)))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t7 hcs hdu hs a7rax a7rdi a7rsi a7rdx a7rcx a7r8 a7r9 hm
  replace hdf := hdu.trans hdf
  refine hd_763 ext t7 _ ?_
  intro t8 hcg hdu hs2 a8rax a8rdi a8rsi a8rcx a8r8 a8r9 a8rdx hmu
  replace hdf := hdu.trans hdf
  replace hcs := hcg _ _ _ _ _ _ hcs
  rw [← hmu] at hm
  replace a8rcx := (congrArg UInt64.toBitVec a8rcx).trans a7rcx
  replace hs := (congrArg UInt64.toBitVec hs2).trans hs
  refine hd_764 ext t8 S 0xffffffff#64 kp E H mp y (Word sh (S + 0x3758#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word p (S + 0x58#64) ⋆ (Eq ((au ++ 0 :: pad).At p) ⋆ (w.Alloc p 1024 ⋆ (Eq ((Int.toBytes 4 hv.toInt).At (S + 0x3700#64)) ⋆ (K ⋆ (Jvm w E false ⋆ (Word l1 H ⋆ (w.Slist l1 (lines ++ [ascii "x-amz-date" ++ ascii ": " ++ ts]) ⋆ (M)))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t9 hcs hdu hs a9rax a9rdi a9rsi a9rdx a9rcx a9r8 a9r9 hm
  replace hdf := hdu.trans hdf
  rw [a8rdx] at a9rdx
  rw [a8rcx] at a9rcx
  replace hm := mem_perm (Q := Word ((pcAt (Headers ext) 767).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((Jvm w E false ⋆ (Word l1 H ⋆ (w.Slist l1 (lines ++ [ascii "x-amz-date" ++ ascii ": " ++ ts]) ⋆ (M)))) ⋆ (w.lib ⋆ (Word sh (S + 0x3758#64) ⋆ (Word p (S + 0x58#64) ⋆ (Eq ((au ++ 0 :: pad).At p) ⋆ (w.Alloc p 1024 ⋆ (Eq ((Int.toBytes 4 hv.toInt).At (S + 0x3700#64)) ⋆ (K)))))))))) hm (by ac_rfl)
  refine call_at (P := Jvm w E false ⋆ (Word l1 H ⋆ (w.Slist l1 (lines ++ [ascii "x-amz-date" ++ ascii ": " ++ ts]) ⋆ (M)))) (R := Word sh (S + 0x3758#64) ⋆ (Word p (S + 0x58#64) ⋆ (Eq ((au ++ 0 :: pad).At p) ⋆ (w.Alloc p 1024 ⋆ (Eq ((Int.toBytes 4 hv.toInt).At (S + 0x3700#64)) ⋆ (K)))))) (hadd M (lines ++ [ascii "x-amz-date" ++ ascii ": " ++ ts]) l1 (ascii "x-amz-content-sha256") sha (line_nonzero (by decide) hsh.1)) S (S - 8#64) rfl hal hs hdf (⟨by rw [a9rdx]; exact .const _ lit.sha (by decide), by rw [a9rcx]; exact hsh, by rw [a9rdi, a9rsi]⟩) hm ?_
  intro t10 Q hQ hsv hdf hs hm
  replace hcs := hcs.saved hsv
  clear hsv
  simp only [FieldResult] at hQ
  rw [a9rdi, a9rsi] at hQ
  rcases hQ with ⟨hax, l2, hQ⟩ | ⟨hax, hwhy, hQ⟩
  rotate_left
  · skip
    rw [hQ] at hm
    replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word sh (S + 0x3758#64) ⋆ (Word p (S + 0x58#64) ⋆ (Eq ((au ++ 0 :: pad).At p) ⋆ (w.Alloc p 1024 ⋆ (Eq ((Int.toBytes 4 hv.toInt).At (S + 0x3700#64)) ⋆ (K ⋆ (Jvm w E true ⋆ (Word l1 H ⋆ (w.Slist l1 (lines ++ [ascii "x-amz-date" ++ ascii ": " ++ ts]) ⋆ (M))))))))))))) hm (by ac_rfl)
    refine hd_767 ext t10 S 0xffffffff#64 kp E H mp y (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word sh (S + 0x3758#64) ⋆ (Word p (S + 0x58#64) ⋆ (Eq ((au ++ 0 :: pad).At p) ⋆ (w.Alloc p 1024 ⋆ (Eq ((Int.toBytes 4 hv.toInt).At (S + 0x3700#64)) ⋆ (K ⋆ (Jvm w E true ⋆ (Word l1 H ⋆ (w.Slist l1 (lines ++ [ascii "x-amz-date" ++ ascii ": " ++ ts]) ⋆ (M))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
    intro t11 hcs hdu hs a11rax a11rdi a11rsi a11rdx a11rcx a11r8 a11r9 hm
    replace hdf := hdu.trans hdf
    split
    all_goals rename_i hc
    · exact absurd hc hax
    exact hf t11 l1 (lines ++ [ascii "x-amz-date" ++ ascii ": " ++ ts]) hdf hs hcs.1 (hwhy.resolve_right (field_fits (by decide) (by omega))) (mem_perm hm (by ac_rfl))
  rw [hQ] at hm
  replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word sh (S + 0x3758#64) ⋆ (Word p (S + 0x58#64) ⋆ (Eq ((au ++ 0 :: pad).At p) ⋆ (w.Alloc p 1024 ⋆ (Eq ((Int.toBytes 4 hv.toInt).At (S + 0x3700#64)) ⋆ (K ⋆ (Jvm w E false ⋆ (Word l2 H ⋆ (w.Slist l2 (lines ++ [ascii "x-amz-date" ++ ascii ": " ++ ts] ++ [ascii "x-amz-content-sha256" ++ ascii ": " ++ sha]) ⋆ (M))))))))))))) hm (by ac_rfl)
  refine hd_767 ext t10 S 0xffffffff#64 kp E H mp y (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word sh (S + 0x3758#64) ⋆ (Word p (S + 0x58#64) ⋆ (Eq ((au ++ 0 :: pad).At p) ⋆ (w.Alloc p 1024 ⋆ (Eq ((Int.toBytes 4 hv.toInt).At (S + 0x3700#64)) ⋆ (K ⋆ (Jvm w E false ⋆ (Word l2 H ⋆ (w.Slist l2 (lines ++ [ascii "x-amz-date" ++ ascii ": " ++ ts] ++ [ascii "x-amz-content-sha256" ++ ascii ": " ++ sha]) ⋆ (M))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t12 hcs hdu hs a12rax a12rdi a12rsi a12rdx a12rcx a12r8 a12r9 hm
  replace hdf := hdu.trans hdf
  split
  all_goals rename_i hc
  rotate_left
  · exact absurd hax hc
  refine hd_769 ext t12 S 0xffffffff#64 kp E H mp y hv (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word sh (S + 0x3758#64) ⋆ (Word p (S + 0x58#64) ⋆ (Eq ((au ++ 0 :: pad).At p) ⋆ (w.Alloc p 1024 ⋆ (K ⋆ (Jvm w E false ⋆ (Word l2 H ⋆ (w.Slist l2 (lines ++ [ascii "x-amz-date" ++ ascii ": " ++ ts] ++ [ascii "x-amz-content-sha256" ++ ascii ": " ++ sha]) ⋆ (M)))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t13 hcs hdu hs a13rax a13rdi a13rsi a13rdx a13rcx a13r8 a13r9 hm
  replace hdf := hdu.trans hdf
  split
  all_goals rename_i hc
  all_goals have hvc := hc
  · skip
    refine hd_778 ext t13 S 0xffffffff#64 kp E H mp y p (Eq ((Int.toBytes 4 hv.toInt).At (S + 0x3700#64)) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word sh (S + 0x3758#64) ⋆ (Eq ((au ++ 0 :: pad).At p) ⋆ (w.Alloc p 1024 ⋆ (K ⋆ (Jvm w E false ⋆ (Word l2 H ⋆ (w.Slist l2 (lines ++ [ascii "x-amz-date" ++ ascii ": " ++ ts] ++ [ascii "x-amz-content-sha256" ++ ascii ": " ++ sha]) ⋆ (M)))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
    intro t14 hcs hdu hs a14rax a14rdi a14rsi a14rdx a14rcx a14r8 a14r9 hm
    replace hdf := hdu.trans hdf
    refine hd_780 ext t14 _ ?_
    intro t15 hcg hdu hs2 a15rax a15rdi a15rsi a15rcx a15r8 a15r9 a15rdx hmu
    replace hdf := hdu.trans hdf
    replace hcs := hcg _ _ _ _ _ _ hcs
    rw [← hmu] at hm
    replace a15rcx := (congrArg UInt64.toBitVec a15rcx).trans a14rcx
    replace hs := (congrArg UInt64.toBitVec hs2).trans hs
    refine hd_781 ext t15 S 0xffffffff#64 kp E H mp y (Word p (S + 0x58#64) ⋆ (Eq ((Int.toBytes 4 hv.toInt).At (S + 0x3700#64)) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word sh (S + 0x3758#64) ⋆ (Eq ((au ++ 0 :: pad).At p) ⋆ (w.Alloc p 1024 ⋆ (K ⋆ (Jvm w E false ⋆ (Word l2 H ⋆ (w.Slist l2 (lines ++ [ascii "x-amz-date" ++ ascii ": " ++ ts] ++ [ascii "x-amz-content-sha256" ++ ascii ": " ++ sha]) ⋆ (M)))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
    intro t16 hcs hdu hs a16rax a16rdi a16rsi a16rdx a16rcx a16r8 a16r9 hm
    replace hdf := hdu.trans hdf
    rw [a15rdx] at a16rdx
    rw [a15rcx] at a16rcx
    replace hm := mem_perm (Q := Word ((pcAt (Headers ext) 784).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((Jvm w E false ⋆ (Word l2 H ⋆ (w.Slist l2 (lines ++ [ascii "x-amz-date" ++ ascii ": " ++ ts] ++ [ascii "x-amz-content-sha256" ++ ascii ": " ++ sha]) ⋆ (M ⋆ (Eq ((au ++ 0 :: pad).At p)))))) ⋆ (w.lib ⋆ (Word p (S + 0x58#64) ⋆ (Eq ((Int.toBytes 4 hv.toInt).At (S + 0x3700#64)) ⋆ (Word sh (S + 0x3758#64) ⋆ (w.Alloc p 1024 ⋆ (K))))))))) hm (by ac_rfl)
    refine call_at (P := Jvm w E false ⋆ (Word l2 H ⋆ (w.Slist l2 (lines ++ [ascii "x-amz-date" ++ ascii ": " ++ ts] ++ [ascii "x-amz-content-sha256" ++ ascii ": " ++ sha]) ⋆ (M ⋆ (Eq ((au ++ 0 :: pad).At p)))))) (R := Word p (S + 0x58#64) ⋆ (Eq ((Int.toBytes 4 hv.toInt).At (S + 0x3700#64)) ⋆ (Word sh (S + 0x3758#64) ⋆ (w.Alloc p 1024 ⋆ (K))))) (hadd (M ⋆ Eq ((au ++ 0 :: pad).At p)) (lines ++ [ascii "x-amz-date" ++ ascii ": " ++ ts] ++ [ascii "x-amz-content-sha256" ++ ascii ": " ++ sha]) l2 (ascii "Authorization") au (line_nonzero (by decide) (str_buf w M p au pad hau (by rw [hpl]; decide)).1)) S (S - 8#64) rfl hal hs hdf (⟨by rw [a16rdx]; exact .const _ lit.auth (by decide), by rw [a16rcx]; exact (str_buf w M p au pad hau (by rw [hpl]; decide)), by rw [a16rdi, a16rsi]⟩) hm ?_
    intro t17 Q hQ hsv hdf hs hm
    replace hcs := hcs.saved hsv
    clear hsv
    simp only [FieldResult] at hQ
    rw [a16rdi, a16rsi] at hQ
    rcases hQ with ⟨hax, l3, hQ⟩ | ⟨hax, hwhy, hQ⟩
    rotate_left
    · skip
      rw [hQ] at hm
      replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word p (S + 0x58#64) ⋆ (Eq ((Int.toBytes 4 hv.toInt).At (S + 0x3700#64)) ⋆ (Word sh (S + 0x3758#64) ⋆ (w.Alloc p 1024 ⋆ (K ⋆ (Jvm w E true ⋆ (Word l2 H ⋆ (w.Slist l2 (lines ++ [ascii "x-amz-date" ++ ascii ": " ++ ts] ++ [ascii "x-amz-content-sha256" ++ ascii ": " ++ sha]) ⋆ (M ⋆ (Eq ((au ++ 0 :: pad).At p)))))))))))))) hm (by ac_rfl)
      refine hd_784 ext t17 S _ _ _ _ _ _ _ hs hcs ?_
      intro t18 hcs hdu hs hmu
      replace hdf := hdu.trans hdf
      rw [← hmu] at hm
      rw [ite_eq_right hax] at hcs
      exact hf t18 l2 (lines ++ [ascii "x-amz-date" ++ ascii ": " ++ ts] ++ [ascii "x-amz-content-sha256" ++ ascii ": " ++ sha]) hdf hs hcs.1 (hwhy.resolve_right (field_fits (by decide) (by simp at hpl; omega))) (mem_perm hm (by ac_rfl))
    rw [hQ] at hm
    replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word p (S + 0x58#64) ⋆ (Eq ((Int.toBytes 4 hv.toInt).At (S + 0x3700#64)) ⋆ (Word sh (S + 0x3758#64) ⋆ (w.Alloc p 1024 ⋆ (K ⋆ (Jvm w E false ⋆ (Word l3 H ⋆ (w.Slist l3 (lines ++ [ascii "x-amz-date" ++ ascii ": " ++ ts] ++ [ascii "x-amz-content-sha256" ++ ascii ": " ++ sha] ++ [ascii "Authorization" ++ ascii ": " ++ au]) ⋆ (M ⋆ (Eq ((au ++ 0 :: pad).At p)))))))))))))) hm (by ac_rfl)
    refine hd_784 ext t17 S _ _ _ _ _ _ _ hs hcs ?_
    intro t19 hcs hdu hs hmu
    replace hdf := hdu.trans hdf
    rw [← hmu] at hm
    rw [ite_eq_left hax] at hcs
    refine hk t19 l3 none (.inl ⟨hvc, rfl⟩) hdf hs hcs.1 ?_
    refine mem_perm (Q := Word p (S + 0x58#64) ⋆ (Eq ((au ++ 0 :: pad).At p) ⋆ (w.Alloc p 1024 ⋆ (Word sh (S + 0x3758#64) ⋆ (Eq ((Int.toBytes 4 hv.toInt).At (S + 0x3700#64)) ⋆ (Jvm w E false ⋆ (Word l3 H ⋆ (w.Slist l3 (lines ++ [ascii "x-amz-date" ++ ascii ": " ++ ts] ++ [ascii "x-amz-content-sha256" ++ ascii ": " ++ sha] ++ [ascii "Authorization" ++ ascii ": " ++ au]) ⋆ (M ⋆ (w.lib ⋆ (K ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64)))))))))))))) hm (by ac_rfl) |> fun h => ?_
    simp only [List.append_assoc, List.cons_append, List.nil_append] at h ⊢
    exact mem_perm h (by ac_rfl)
  refine hd_771 ext t13 S 0xffffffff#64 kp E H mp y (Eq ((Int.toBytes 4 hv.toInt).At (S + 0x3700#64)) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word sh (S + 0x3758#64) ⋆ (Word p (S + 0x58#64) ⋆ (Eq ((au ++ 0 :: pad).At p) ⋆ (w.Alloc p 1024 ⋆ (K ⋆ (Jvm w E false ⋆ (Word l2 H ⋆ (w.Slist l2 (lines ++ [ascii "x-amz-date" ++ ascii ": " ++ ts] ++ [ascii "x-amz-content-sha256" ++ ascii ": " ++ sha]) ⋆ (M))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t20 hcs hdu hs a20rax a20rdi a20rsi a20rdx a20rcx a20r8 a20r9 hm
  replace hdf := hdu.trans hdf
  refine hd_772 ext t20 _ ?_
  intro t21 hcg hdu hs2 a21rax a21rdi a21rsi a21rcx a21r8 a21r9 a21rdx hmu
  replace hdf := hdu.trans hdf
  replace hcs := hcg _ _ _ _ _ _ hcs
  rw [← hmu] at hm
  replace a21rcx := (congrArg UInt64.toBitVec a21rcx).trans a20rcx
  replace hs := (congrArg UInt64.toBitVec hs2).trans hs
  refine hd_773 ext t21 S 0xffffffff#64 kp E H mp y (Eq ((Int.toBytes 4 hv.toInt).At (S + 0x3700#64)) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word sh (S + 0x3758#64) ⋆ (Word p (S + 0x58#64) ⋆ (Eq ((au ++ 0 :: pad).At p) ⋆ (w.Alloc p 1024 ⋆ (K ⋆ (Jvm w E false ⋆ (Word l2 H ⋆ (w.Slist l2 (lines ++ [ascii "x-amz-date" ++ ascii ": " ++ ts] ++ [ascii "x-amz-content-sha256" ++ ascii ": " ++ sha]) ⋆ (M)))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t22 hcs hdu hs a22rax a22rdi a22rsi a22rdx a22rcx a22r8 a22r9 hm
  replace hdf := hdu.trans hdf
  rw [a21rdx] at a22rdx
  rw [a21rcx] at a22rcx
  replace hm := mem_perm (Q := Word ((pcAt (Headers ext) 776).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((Jvm w E false ⋆ (Word l2 H ⋆ (w.Slist l2 (lines ++ [ascii "x-amz-date" ++ ascii ": " ++ ts] ++ [ascii "x-amz-content-sha256" ++ ascii ": " ++ sha]) ⋆ (M)))) ⋆ (w.lib ⋆ (Eq ((Int.toBytes 4 hv.toInt).At (S + 0x3700#64)) ⋆ (Word sh (S + 0x3758#64) ⋆ (Word p (S + 0x58#64) ⋆ (Eq ((au ++ 0 :: pad).At p) ⋆ (w.Alloc p 1024 ⋆ (K)))))))))) hm (by ac_rfl)
  refine call_at (P := Jvm w E false ⋆ (Word l2 H ⋆ (w.Slist l2 (lines ++ [ascii "x-amz-date" ++ ascii ": " ++ ts] ++ [ascii "x-amz-content-sha256" ++ ascii ": " ++ sha]) ⋆ (M)))) (R := Eq ((Int.toBytes 4 hv.toInt).At (S + 0x3700#64)) ⋆ (Word sh (S + 0x3758#64) ⋆ (Word p (S + 0x58#64) ⋆ (Eq ((au ++ 0 :: pad).At p) ⋆ (w.Alloc p 1024 ⋆ (K)))))) (hadd M (lines ++ [ascii "x-amz-date" ++ ascii ": " ++ ts] ++ [ascii "x-amz-content-sha256" ++ ascii ": " ++ sha]) l2 (ascii "x-amz-security-token") token (line_nonzero (by decide) (htk hvc).1)) S (S - 8#64) rfl hal hs hdf (⟨by rw [a22rdx]; exact .const _ lit.token (by decide), by rw [a22rcx]; exact (htk hvc), by rw [a22rdi, a22rsi]⟩) hm ?_
  intro t23 Q hQ hsv hdf hs hm
  replace hcs := hcs.saved hsv
  clear hsv
  simp only [FieldResult] at hQ
  rw [a22rdi, a22rsi] at hQ
  rcases hQ with ⟨hax, l3, hQ⟩ | ⟨hax, hwhy, hQ⟩
  rotate_left
  · skip
    rw [hQ] at hm
    replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Eq ((Int.toBytes 4 hv.toInt).At (S + 0x3700#64)) ⋆ (Word sh (S + 0x3758#64) ⋆ (Word p (S + 0x58#64) ⋆ (Eq ((au ++ 0 :: pad).At p) ⋆ (w.Alloc p 1024 ⋆ (K ⋆ (Jvm w E true ⋆ (Word l2 H ⋆ (w.Slist l2 (lines ++ [ascii "x-amz-date" ++ ascii ": " ++ ts] ++ [ascii "x-amz-content-sha256" ++ ascii ": " ++ sha]) ⋆ (M))))))))))))) hm (by ac_rfl)
    refine hd_776 ext t23 S 0xffffffff#64 kp E H mp y (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Eq ((Int.toBytes 4 hv.toInt).At (S + 0x3700#64)) ⋆ (Word sh (S + 0x3758#64) ⋆ (Word p (S + 0x58#64) ⋆ (Eq ((au ++ 0 :: pad).At p) ⋆ (w.Alloc p 1024 ⋆ (K ⋆ (Jvm w E true ⋆ (Word l2 H ⋆ (w.Slist l2 (lines ++ [ascii "x-amz-date" ++ ascii ": " ++ ts] ++ [ascii "x-amz-content-sha256" ++ ascii ": " ++ sha]) ⋆ (M))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
    intro t24 hcs hdu hs a24rax a24rdi a24rsi a24rdx a24rcx a24r8 a24r9 hm
    replace hdf := hdu.trans hdf
    split
    all_goals rename_i hc
    · exact absurd hc hax
    exact hf t24 l2 (lines ++ [ascii "x-amz-date" ++ ascii ": " ++ ts] ++ [ascii "x-amz-content-sha256" ++ ascii ": " ++ sha]) hdf hs hcs.1 (hwhy.resolve_right (field_fits (by decide) (by omega))) (mem_perm hm (by ac_rfl))
  rw [hQ] at hm
  replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Eq ((Int.toBytes 4 hv.toInt).At (S + 0x3700#64)) ⋆ (Word sh (S + 0x3758#64) ⋆ (Word p (S + 0x58#64) ⋆ (Eq ((au ++ 0 :: pad).At p) ⋆ (w.Alloc p 1024 ⋆ (K ⋆ (Jvm w E false ⋆ (Word l3 H ⋆ (w.Slist l3 (lines ++ [ascii "x-amz-date" ++ ascii ": " ++ ts] ++ [ascii "x-amz-content-sha256" ++ ascii ": " ++ sha] ++ [ascii "x-amz-security-token" ++ ascii ": " ++ token]) ⋆ (M))))))))))))) hm (by ac_rfl)
  refine hd_776 ext t23 S 0xffffffff#64 kp E H mp y (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Eq ((Int.toBytes 4 hv.toInt).At (S + 0x3700#64)) ⋆ (Word sh (S + 0x3758#64) ⋆ (Word p (S + 0x58#64) ⋆ (Eq ((au ++ 0 :: pad).At p) ⋆ (w.Alloc p 1024 ⋆ (K ⋆ (Jvm w E false ⋆ (Word l3 H ⋆ (w.Slist l3 (lines ++ [ascii "x-amz-date" ++ ascii ": " ++ ts] ++ [ascii "x-amz-content-sha256" ++ ascii ": " ++ sha] ++ [ascii "x-amz-security-token" ++ ascii ": " ++ token]) ⋆ (M))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t25 hcs hdu hs a25rax a25rdi a25rsi a25rdx a25rcx a25r8 a25r9 hm
  replace hdf := hdu.trans hdf
  split
  all_goals rename_i hc
  rotate_left
  · exact absurd hax hc
  refine hd_778 ext t25 S 0xffffffff#64 kp E H mp y p (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Eq ((Int.toBytes 4 hv.toInt).At (S + 0x3700#64)) ⋆ (Word sh (S + 0x3758#64) ⋆ (Eq ((au ++ 0 :: pad).At p) ⋆ (w.Alloc p 1024 ⋆ (K ⋆ (Jvm w E false ⋆ (Word l3 H ⋆ (w.Slist l3 (lines ++ [ascii "x-amz-date" ++ ascii ": " ++ ts] ++ [ascii "x-amz-content-sha256" ++ ascii ": " ++ sha] ++ [ascii "x-amz-security-token" ++ ascii ": " ++ token]) ⋆ (M)))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t26 hcs hdu hs a26rax a26rdi a26rsi a26rdx a26rcx a26r8 a26r9 hm
  replace hdf := hdu.trans hdf
  refine hd_780 ext t26 _ ?_
  intro t27 hcg hdu hs2 a27rax a27rdi a27rsi a27rcx a27r8 a27r9 a27rdx hmu
  replace hdf := hdu.trans hdf
  replace hcs := hcg _ _ _ _ _ _ hcs
  rw [← hmu] at hm
  replace a27rcx := (congrArg UInt64.toBitVec a27rcx).trans a26rcx
  replace hs := (congrArg UInt64.toBitVec hs2).trans hs
  refine hd_781 ext t27 S 0xffffffff#64 kp E H mp y (Word p (S + 0x58#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Eq ((Int.toBytes 4 hv.toInt).At (S + 0x3700#64)) ⋆ (Word sh (S + 0x3758#64) ⋆ (Eq ((au ++ 0 :: pad).At p) ⋆ (w.Alloc p 1024 ⋆ (K ⋆ (Jvm w E false ⋆ (Word l3 H ⋆ (w.Slist l3 (lines ++ [ascii "x-amz-date" ++ ascii ": " ++ ts] ++ [ascii "x-amz-content-sha256" ++ ascii ": " ++ sha] ++ [ascii "x-amz-security-token" ++ ascii ": " ++ token]) ⋆ (M)))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t28 hcs hdu hs a28rax a28rdi a28rsi a28rdx a28rcx a28r8 a28r9 hm
  replace hdf := hdu.trans hdf
  rw [a27rdx] at a28rdx
  rw [a27rcx] at a28rcx
  replace hm := mem_perm (Q := Word ((pcAt (Headers ext) 784).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((Jvm w E false ⋆ (Word l3 H ⋆ (w.Slist l3 (lines ++ [ascii "x-amz-date" ++ ascii ": " ++ ts] ++ [ascii "x-amz-content-sha256" ++ ascii ": " ++ sha] ++ [ascii "x-amz-security-token" ++ ascii ": " ++ token]) ⋆ (M ⋆ (Eq ((au ++ 0 :: pad).At p)))))) ⋆ (w.lib ⋆ (Word p (S + 0x58#64) ⋆ (Eq ((Int.toBytes 4 hv.toInt).At (S + 0x3700#64)) ⋆ (Word sh (S + 0x3758#64) ⋆ (w.Alloc p 1024 ⋆ (K))))))))) hm (by ac_rfl)
  refine call_at (P := Jvm w E false ⋆ (Word l3 H ⋆ (w.Slist l3 (lines ++ [ascii "x-amz-date" ++ ascii ": " ++ ts] ++ [ascii "x-amz-content-sha256" ++ ascii ": " ++ sha] ++ [ascii "x-amz-security-token" ++ ascii ": " ++ token]) ⋆ (M ⋆ (Eq ((au ++ 0 :: pad).At p)))))) (R := Word p (S + 0x58#64) ⋆ (Eq ((Int.toBytes 4 hv.toInt).At (S + 0x3700#64)) ⋆ (Word sh (S + 0x3758#64) ⋆ (w.Alloc p 1024 ⋆ (K))))) (hadd (M ⋆ Eq ((au ++ 0 :: pad).At p)) (lines ++ [ascii "x-amz-date" ++ ascii ": " ++ ts] ++ [ascii "x-amz-content-sha256" ++ ascii ": " ++ sha] ++ [ascii "x-amz-security-token" ++ ascii ": " ++ token]) l3 (ascii "Authorization") au (line_nonzero (by decide) (str_buf w M p au pad hau (by rw [hpl]; decide)).1)) S (S - 8#64) rfl hal hs hdf (⟨by rw [a28rdx]; exact .const _ lit.auth (by decide), by rw [a28rcx]; exact (str_buf w M p au pad hau (by rw [hpl]; decide)), by rw [a28rdi, a28rsi]⟩) hm ?_
  intro t29 Q hQ hsv hdf hs hm
  replace hcs := hcs.saved hsv
  clear hsv
  simp only [FieldResult] at hQ
  rw [a28rdi, a28rsi] at hQ
  rcases hQ with ⟨hax, l4, hQ⟩ | ⟨hax, hwhy, hQ⟩
  rotate_left
  · skip
    rw [hQ] at hm
    replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word p (S + 0x58#64) ⋆ (Eq ((Int.toBytes 4 hv.toInt).At (S + 0x3700#64)) ⋆ (Word sh (S + 0x3758#64) ⋆ (w.Alloc p 1024 ⋆ (K ⋆ (Jvm w E true ⋆ (Word l3 H ⋆ (w.Slist l3 (lines ++ [ascii "x-amz-date" ++ ascii ": " ++ ts] ++ [ascii "x-amz-content-sha256" ++ ascii ": " ++ sha] ++ [ascii "x-amz-security-token" ++ ascii ": " ++ token]) ⋆ (M ⋆ (Eq ((au ++ 0 :: pad).At p)))))))))))))) hm (by ac_rfl)
    refine hd_784 ext t29 S _ _ _ _ _ _ _ hs hcs ?_
    intro t30 hcs hdu hs hmu
    replace hdf := hdu.trans hdf
    rw [← hmu] at hm
    rw [ite_eq_right hax] at hcs
    exact hf t30 l3 (lines ++ [ascii "x-amz-date" ++ ascii ": " ++ ts] ++ [ascii "x-amz-content-sha256" ++ ascii ": " ++ sha] ++ [ascii "x-amz-security-token" ++ ascii ": " ++ token]) hdf hs hcs.1 (hwhy.resolve_right (field_fits (by decide) (by simp at hpl; omega))) (mem_perm hm (by ac_rfl))
  rw [hQ] at hm
  replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word p (S + 0x58#64) ⋆ (Eq ((Int.toBytes 4 hv.toInt).At (S + 0x3700#64)) ⋆ (Word sh (S + 0x3758#64) ⋆ (w.Alloc p 1024 ⋆ (K ⋆ (Jvm w E false ⋆ (Word l4 H ⋆ (w.Slist l4 (lines ++ [ascii "x-amz-date" ++ ascii ": " ++ ts] ++ [ascii "x-amz-content-sha256" ++ ascii ": " ++ sha] ++ [ascii "x-amz-security-token" ++ ascii ": " ++ token] ++ [ascii "Authorization" ++ ascii ": " ++ au]) ⋆ (M ⋆ (Eq ((au ++ 0 :: pad).At p)))))))))))))) hm (by ac_rfl)
  refine hd_784 ext t29 S _ _ _ _ _ _ _ hs hcs ?_
  intro t31 hcs hdu hs hmu
  replace hdf := hdu.trans hdf
  rw [← hmu] at hm
  rw [ite_eq_left hax] at hcs
  refine hk t31 l4 (some token) (.inr ⟨hvc, rfl⟩) hdf hs hcs.1 ?_
  refine mem_perm (Q := Word p (S + 0x58#64) ⋆ (Eq ((au ++ 0 :: pad).At p) ⋆ (w.Alloc p 1024 ⋆ (Word sh (S + 0x3758#64) ⋆ (Eq ((Int.toBytes 4 hv.toInt).At (S + 0x3700#64)) ⋆ (Jvm w E false ⋆ (Word l4 H ⋆ (w.Slist l4 (lines ++ [ascii "x-amz-date" ++ ascii ": " ++ ts] ++ [ascii "x-amz-content-sha256" ++ ascii ": " ++ sha] ++ [ascii "x-amz-security-token" ++ ascii ": " ++ token] ++ [ascii "Authorization" ++ ascii ": " ++ au]) ⋆ (M ⋆ (w.lib ⋆ (K ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64)))))))))))))) hm (by ac_rfl) |> fun h => ?_
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h ⊢
  exact mem_perm h (by ac_rfl)

end LeanS3Kraken.Refinement
