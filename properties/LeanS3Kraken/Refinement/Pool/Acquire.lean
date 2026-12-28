module

/-
`curl_pool_acquire_correct`: the compiled `curl_pool_acquire` lends a handle with no options
set, or a null pointer, and the rest of the pool with it.
-/
import Kraken.SeparationTactics
import Kraken.Tactics
import Kraken.X64.Parser
import Kraken.X64.Sep
import Std.Tactic.BVDecide
public import LeanS3Kraken.Refinement.Pool.Steps
public import LeanS3Kraken.Refinement.Pool.Memory

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Parser Kraken.X64.Stack Kraken.X64.SysV Std.ExtHashMap

@[expose] public section

namespace LeanS3Kraken.Refinement

open LeanS3Kraken.Spec LeanS3Kraken.Implementation LeanS3Kraken.Assumptions

/-- `with_limits` as `curl_pool_acquire` uses it. -/
def Limits (w : World) (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled ext))))] (d : Nat) : Prop :=
  ∀ o status, FnAt (Headers (Helpers (Put (Pooled ext)))) w.lib d (pcAt (Headers (Helpers (Put (Pooled ext)))) 1277)
    (fun t P => P = w.Easy t.regs.rdi.toBitVec o status)
    (fun t s Q => s.regs.rax.toBitVec = t.regs.rdi.toBitVec ∧ Q = w.Easy t.regs.rdi.toBitVec o status)

/-- `curl_pool_acquire` may return in this state: registers and stack restored, and a handle
    lent out. `S` is the stack pointer after the pushes. -/
def PoolReturns (w : World) (T : PoolParts) (d : Nat) (S H b0 bp0 r12 r13 r14 r15 : BitVec 64) (ra : Int64) (host : List UInt8) (F : Mem 64 → Prop) (post : MachineState → Prop) : Prop :=
  ∀ (s : MachineData) (status : BitVec 64), CS s b0 bp0 r12 r13 r14 r15 → s.df = false → s.regs.rsp.toBitVec = S + 0x30#64 →
    (s.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (LentMem w T s.regs.rax.toBitVec {} status ⋆ (Eq (host.At H) ⋆ (w.lib ⋆ (F)))))))))))) → post ⟨s, ra⟩

theorem frame1 (d : Nat) (S : BitVec 64) (hd : d ≤ 2 ^ 34) :
    Reserve (d + 0x10) (S + 0x8#64) = Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ Owned 8 S) := by
  have a0 : S + 0x8#64 - BitVec.ofNat 64 (d + 0x10) = S - 8#64 - BitVec.ofNat 64 d := by
    rw [BitVec.ofNat_add]; bv_omega
  have a1 : S - 8#64 - BitVec.ofNat 64 d + BitVec.ofNat 64 d = S - 8#64 := BitVec.sub_add_cancel _ _
  have a2 : S - 8#64 + BitVec.ofNat 64 8 = S := by bv_omega
  show Owned (d + (8 + 8)) _ = _
  rw [a0, Owned.split d _ _ (by omega), a1, Owned.split 8 8 _ (by omega), a2]
  simp only [Reserve]; ac_rfl

set_option maxRecDepth 8000 in
theorem limits_run (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled ext))))] {w : World} {T : PoolParts} {d : Nat}
    (out : LibsPool w T (Headers (Helpers (Put (Pooled ext)))) d) (o : CurlOpts) (status S h b bp x12 x13 x14 x15 : BitVec 64) (ra : Int64) (R : Mem 64 → Prop) (post : MachineState → Prop)
    (t : MachineData) (hal : S.toNat % 16 = 0) (hs : t.regs.rsp.toBitVec = S + 0x8#64) (hdf : t.df = false) (hcs : CS t b bp x12 x13 x14 x15) (hrdi : t.regs.rdi.toBitVec = h)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (w.Easy h o status ⋆ (w.lib ⋆ (R)))))))
    (hk : ∀ s : MachineData, s.regs.rax.toBitVec = h → CS s b bp x12 x13 x14 x15 → s.df = false → s.regs.rsp.toBitVec = S + 0x10#64 →
      (s.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x8#64) ⋆ (w.Easy h o status ⋆ (w.lib ⋆ (R))))))) → post ⟨s, ra⟩) :
    Runs (Headers (Helpers (Put (Pooled ext)))) t (pcAt (Headers (Helpers (Put (Pooled ext)))) 1277) post := by
  refine ac_1277 ext t S b bp x12 x13 x14 x15 (Reserve d (S - 8#64) ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (w.Easy h o status ⋆ (w.lib ⋆ (R))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t1 hcs hdu hs a1rax a1rdi a1rsi a1rdx a1rcx a1r8 a1r9 hm
  replace hdf := hdu.trans hdf
  rw [hrdi.symm.symm] at a1rdi
  rw [hrdi.symm.symm] at hcs
  replace hm := mem_perm (Q := Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1284).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((w.Easy h o status) ⋆ (w.lib ⋆ (Word b S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (R))))))) hm (by ac_rfl)
  refine call_at (P := w.Easy h o status) (R := Word b S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (R))) (out.setopt_limit o status) S (S - 8#64) rfl hal hs hdf (⟨by rw [a1rsi, a1rdx]; decide, by rw [a1rdi]⟩) hm ?_
  intro t2 Q hQ hsv hdf hs hm
  replace hcs := hcs.saved hsv
  clear hsv
  rw [a1rdi] at hQ
  rw [hQ] at hm
  replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word b S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (R ⋆ (w.Easy h o status))))))) hm (by ac_rfl)
  refine ac_1284 ext t2 S h bp x12 x13 x14 x15 (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word b S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (R ⋆ (w.Easy h o status)))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t3 hcs hdu hs a3rax a3rdi a3rsi a3rdx a3rcx a3r8 a3r9 hm
  replace hdf := hdu.trans hdf
  replace hm := mem_perm (Q := Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1289).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((w.Easy h o status) ⋆ (w.lib ⋆ (Word b S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (R))))))) hm (by ac_rfl)
  refine call_at (P := w.Easy h o status) (R := Word b S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (R))) (out.setopt_limit o status) S (S - 8#64) rfl hal hs hdf (⟨by rw [a3rsi, a3rdx]; decide, by rw [a3rdi]⟩) hm ?_
  intro t4 Q hQ hsv hdf hs hm
  replace hcs := hcs.saved hsv
  clear hsv
  rw [a3rdi] at hQ
  rw [hQ] at hm
  replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word b S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (R ⋆ (w.Easy h o status))))))) hm (by ac_rfl)
  refine ac_1289 ext t4 S h bp x12 x13 x14 x15 (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word b S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (R ⋆ (w.Easy h o status)))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t5 hcs hdu hs a5rax a5rdi a5rsi a5rdx a5rcx a5r8 a5r9 hm
  replace hdf := hdu.trans hdf
  replace hm := mem_perm (Q := Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1294).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((w.Easy h o status) ⋆ (w.lib ⋆ (Word b S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (R))))))) hm (by ac_rfl)
  refine call_at (P := w.Easy h o status) (R := Word b S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (R))) (out.setopt_limit o status) S (S - 8#64) rfl hal hs hdf (⟨by rw [a5rsi, a5rdx]; decide, by rw [a5rdi]⟩) hm ?_
  intro t6 Q hQ hsv hdf hs hm
  replace hcs := hcs.saved hsv
  clear hsv
  rw [a5rdi] at hQ
  rw [hQ] at hm
  replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word b S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (R ⋆ (w.Easy h o status))))))) hm (by ac_rfl)
  refine ac_1294 ext t6 S h bp x12 x13 x14 x15 (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word b S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (R ⋆ (w.Easy h o status)))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t7 hcs hdu hs a7rax a7rdi a7rsi a7rdx a7rcx a7r8 a7r9 hm
  replace hdf := hdu.trans hdf
  replace hm := mem_perm (Q := Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1299).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((w.Easy h o status) ⋆ (w.lib ⋆ (Word b S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (R))))))) hm (by ac_rfl)
  refine call_at (P := w.Easy h o status) (R := Word b S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (R))) (out.setopt_limit o status) S (S - 8#64) rfl hal hs hdf (⟨by rw [a7rsi, a7rdx]; decide, by rw [a7rdi]⟩) hm ?_
  intro t8 Q hQ hsv hdf hs hm
  replace hcs := hcs.saved hsv
  clear hsv
  rw [a7rdi] at hQ
  rw [hQ] at hm
  replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word b S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (R ⋆ (w.Easy h o status))))))) hm (by ac_rfl)
  have hb := hcs.1
  refine ac_1299 ext t8 S b bp x12 x13 x14 x15 ra (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (R ⋆ (w.Easy h o status))))) _ hs hcs.2.1 hcs.2.2.1 hcs.2.2.2.1 hcs.2.2.2.2.1 hcs.2.2.2.2.2 (mem_perm hm (by ac_rfl)) ?_
  intro v hcv hdv hsv hax hmv
  rw [← hmv] at hm
  replace hm := Owned.intro (n := 8) (mem_perm (Q := Word b S ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (R ⋆ (w.Easy h o status))))))) hm (by ac_rfl)) (Int.toBytes_length 8 _)
  replace hm := Owned.intro (n := 8) (mem_perm (Q := Word ra.toBitVec (S + 0x8#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (R ⋆ (w.Easy h o status))))))) hm (by ac_rfl)) (Int.toBytes_length 8 _)
  exact hk v (hax.trans hb) hcv (hdv.trans hdf) hsv (mem_perm hm (by ac_rfl))

set_option maxRecDepth 8000 in
/-- The way out: `rbx` holds the handle. -/
theorem acquire_leave (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled ext))))] {w : World} {T : PoolParts} {d : Nat}
    (h status xbp x12 x13 x14 : BitVec 64) (S H b0 bp0 r12 r13 r14 r15 : BitVec 64) (ra : Int64) (host : List UInt8) (F : Mem 64 → Prop) (post : MachineState → Prop) (t : MachineData)
    (hs : t.regs.rsp.toBitVec = S) (hdf : t.df = false) (hcs : CS t h xbp x12 x13 x14 r15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (LentMem w T h {} status ⋆ (Eq (host.At H) ⋆ (w.lib ⋆ (F))))))))))))
    (hk : PoolReturns w T d S H b0 bp0 r12 r13 r14 r15 ra host F post) :
    Runs (Headers (Helpers (Put (Pooled ext)))) t (pcAt (Headers (Helpers (Put (Pooled ext)))) 1247) post := by
  refine ac_1247 ext t S b0 bp0 r12 r13 r14 r15 ra (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (LentMem w T h {} status ⋆ (Eq (host.At H) ⋆ (w.lib ⋆ (F)))))) _ hs hcs.2.2.2.2.2 (mem_perm hm (by ac_rfl)) ?_
  intro v hcv hdv hsv hax hmv
  rw [← hmv] at hm
  replace hm := Owned.intro (n := 8) (mem_perm (Q := Word b0 S ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (LentMem w T h {} status ⋆ (Eq (host.At H) ⋆ (w.lib ⋆ (F)))))))))))) hm (by ac_rfl)) (Int.toBytes_length 8 _)
  replace hm := Owned.intro (n := 8) (mem_perm (Q := Word bp0 (S + 0x8#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (LentMem w T h {} status ⋆ (Eq (host.At H) ⋆ (w.lib ⋆ (F)))))))))))) hm (by ac_rfl)) (Int.toBytes_length 8 _)
  replace hm := Owned.intro (n := 8) (mem_perm (Q := Word r12 (S + 0x10#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (LentMem w T h {} status ⋆ (Eq (host.At H) ⋆ (w.lib ⋆ (F)))))))))))) hm (by ac_rfl)) (Int.toBytes_length 8 _)
  replace hm := Owned.intro (n := 8) (mem_perm (Q := Word r13 (S + 0x18#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (LentMem w T h {} status ⋆ (Eq (host.At H) ⋆ (w.lib ⋆ (F)))))))))))) hm (by ac_rfl)) (Int.toBytes_length 8 _)
  replace hm := Owned.intro (n := 8) (mem_perm (Q := Word r14 (S + 0x20#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (LentMem w T h {} status ⋆ (Eq (host.At H) ⋆ (w.lib ⋆ (F)))))))))))) hm (by ac_rfl)) (Int.toBytes_length 8 _)
  replace hm := Owned.intro (n := 8) (mem_perm (Q := Word ra.toBitVec (S + 0x28#64) ⋆ (Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (LentMem w T h {} status ⋆ (Eq (host.At H) ⋆ (w.lib ⋆ (F)))))))))))) hm (by ac_rfl)) (Int.toBytes_length 8 _)
  exact hk v status hcv (hdv.trans hdf) hsv (by rw [hax, hcs.1]; exact mem_perm hm (by ac_rfl))

set_option maxRecDepth 8000 in
/-- From a call of `with_limits` on. -/
theorem acquire_limits (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled ext))))] {w : World} {T : PoolParts} {d : Nat}
    (lay : PoolLayout w T) (lim : Limits w ext d) (N : Nat) (hN : N = 1217 ∨ N = 1234 ∨ N = 1246 ∨ N = 1275)
    (h status b xbp x12 x13 x14 : BitVec 64) (S H b0 bp0 r12 r13 r14 r15 : BitVec 64) (ra : Int64) (host : List UInt8) (F : Mem 64 → Prop) (post : MachineState → Prop) (t : MachineData)
    (hal : S.toNat % 16 = 0) (hs : t.regs.rsp.toBitVec = S - 8#64) (hdf : t.df = false) (hcs : CS t b xbp x12 x13 x14 r15) (hrdi : t.regs.rdi.toBitVec = h)
    (hm : t.dmem =⋆ Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) N).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (LentMem w T h {} status ⋆ (Eq (host.At H) ⋆ (w.lib ⋆ (F))))))))))))
    (hk : PoolReturns w T d S H b0 bp0 r12 r13 r14 r15 ra host F post) :
    Runs (Headers (Helpers (Put (Pooled ext)))) t (pcAt (Headers (Helpers (Put (Pooled ext)))) 1277) post := by
  rw [← lay.easy] at hm
  replace hm := mem_perm (Q := Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) N).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((w.Easy h {} status) ⋆ (w.lib ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F)))))))))))) hm (by ac_rfl)
  refine call_at (P := w.Easy h {} status) (R := Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F)))))))) (lim {} status) S (S - 8#64) rfl hal hs hdf (by rw [hrdi]) hm ?_
  intro t1 Q hQ hsv hdf hs hm
  replace hcs := hcs.saved hsv
  clear hsv
  obtain ⟨hax, hQ⟩ := hQ
  rw [hrdi] at hQ hax
  rw [hQ] at hm
  replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (w.Easy h {} status)))))))))))) hm (by ac_rfl)
  rw [lay.easy] at hm
  have go : ∀ u : MachineData, CS u h xbp x12 x13 x14 r15 → u.df = t1.df → u.regs.rsp.toBitVec = S → (u.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (LentMem w T h {} status)))))))))))) → Runs (Headers (Helpers (Put (Pooled ext)))) u (pcAt (Headers (Helpers (Put (Pooled ext)))) 1247) post :=
    fun u h1 h2 h3 h4 => acquire_leave ext h status xbp x12 x13 x14 S H b0 bp0 r12 r13 r14 r15 ra host F post u h3 (h2.trans hdf) h1 (mem_perm h4 (by ac_rfl)) hk
  have hz := hm
  rcases hN with rfl | rfl | rfl | rfl
  · refine ac_1217 ext t1 S b xbp x12 x13 x14 r15 _ _ hs hcs hz ?_
    intro u hcu hdu hsu _ _ _ _ _ _ _ hmu
    rw [hax] at hcu
    exact go u hcu hdu hsu hmu
  · refine ac_1234 ext t1 S b xbp x12 x13 x14 r15 _ _ hs hcs hz ?_
    intro u hcu hdu hsu _ _ _ _ _ _ _ hmu
    rw [hax] at hcu
    exact go u hcu hdu hsu hmu
  · refine ac_1246 ext t1 S b xbp x12 x13 x14 r15 _ _ hs hcs hz ?_
    intro u hcu hdu hsu _ _ _ _ _ _ _ hmu
    rw [hax] at hcu
    exact go u hcu hdu hsu hmu
  · refine ac_1275 ext t1 S b xbp x12 x13 x14 r15 _ _ hs hcs hz ?_
    intro u hcu hdu hsu _ _ _ _ _ _ _ hmu
    rw [hax] at hcu
    exact go u hcu hdu hsu hmu

set_option maxRecDepth 8000 in
/-- No entry has this host: a new handle, in a new entry or in place of the oldest one. -/
theorem acquire_add (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled ext))))] {w : World} {T : PoolParts} {d : Nat}
    (lay : PoolLayout w T) (out : LibsPool w T (Headers (Helpers (Put (Pooled ext)))) d) (lim : Limits w ext d)
    (k : BitVec 32) (v p b xbp x14 : BitVec 64) (ss : List Slot) (hv : v = p ∨ v = 0#64) (hp : p ≠ 0#64) (hl : ss.length ≤ 8) (hg : ∀ x ∈ ss, GoodSlot x)
    (S H b0 bp0 r12 r13 r14 r15 : BitVec 64) (ra : Int64) (host : List UInt8) (F : Mem 64 → Prop) (post : MachineState → Prop) (h0 : 0 ∈ host) (t : MachineData)
    (hal : S.toNat % 16 = 0) (hs : t.regs.rsp.toBitVec = S) (hdf : t.df = false) (hcs : CS t b xbp H p x14 r15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (w.lib ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Entries w p (ss.flatMap slotBytes) ss.length ⋆ (Idles T ss ⋆ (Lost))))))))))))))))
    (hk : PoolReturns w T d S H b0 bp0 r12 r13 r14 r15 ra host F post) :
    Runs (Headers (Helpers (Put (Pooled ext)))) t (pcAt (Headers (Helpers (Put (Pooled ext)))) 1195) post := by
  refine ac_1195 ext t S b xbp H p x14 r15 (Reserve d (S - 8#64) ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (w.lib ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Entries w p (ss.flatMap slotBytes) ss.length ⋆ (Idles T ss ⋆ (Lost))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t1 hcs hdu hs a1rax a1rdi a1rsi a1rdx a1rcx a1r8 a1r9 hm
  replace hdf := hdu.trans hdf
  replace hm := mem_perm (Q := Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1197).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((emp) ⋆ (w.lib ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Entries w p (ss.flatMap slotBytes) ss.length ⋆ (Idles T ss ⋆ (Lost))))))))))))))))) hm (by rw [emp_sep]; ac_rfl)
  refine call_at (P := emp) (R := Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Entries w p (ss.flatMap slotBytes) ss.length ⋆ (Idles T ss ⋆ (Lost))))))))))))) (out.init) S (S - 8#64) rfl hal hs hdf (rfl) hm ?_
  intro t2 Q hQ hsv hdf hs hm
  replace hcs := hcs.saved hsv
  clear hsv
  rcases hQ with ⟨hr, hfails, hQ⟩ | ⟨hr, status, hQ⟩
  · skip
    rw [hQ] at hm
    rw [emp_sep] at hm
    replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Entries w p (ss.flatMap slotBytes) ss.length ⋆ (Idles T ss ⋆ (Lost)))))))))))))))) hm (by ac_rfl)
    refine ac_1197 ext t2 S b xbp H p x14 r15 (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Entries w p (ss.flatMap slotBytes) ss.length ⋆ (Idles T ss ⋆ (Lost)))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
    intro t3 hcs hdu hs a3rax a3rdi a3rsi a3rdx a3rcx a3r8 a3r9 hm
    replace hdf := hdu.trans hdf
    split
    all_goals rename_i hc
    rotate_left
    · exact absurd hr hc
    rw [hr] at hcs
    replace hm := mem_perm (Q := Keyed T k ⋆ (T.Key k v ⋆ (Entries w p (ss.flatMap slotBytes) ss.length ⋆ (Idles T ss ⋆ (Lost ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F)))))))))))))))) hm (by ac_rfl)
    replace hm := mem_perm (Q := (Keyed T k ⋆ (T.Key k v ⋆ (Entries w p (ss.flatMap slotBytes) ss.length ⋆ (Idles T ss ⋆ (Lost))))) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F)))))))))))) hm (by ac_rfl)
    replace hm := lend_null w T hfails (sep_mono (fun _ hx => pool_of w T k v p ss hv hp hl hg hx) (fun _ h => h) hm)
    exact acquire_leave ext 0#64 0#64 _ _ _ _ S H b0 bp0 r12 r13 r14 r15 ra host F post t3 hs hdf hcs (mem_perm hm (by ac_rfl)) hk
  · skip
    obtain ⟨h, hh⟩ : ∃ h, h = t2.regs.rax.toBitVec := ⟨_, rfl⟩
    rw [← hh] at hr hQ
    rw [hQ] at hm
    replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Entries w p (ss.flatMap slotBytes) ss.length ⋆ (Idles T ss ⋆ (Lost ⋆ (T.Curl h {} status))))))))))))))))) hm (by ac_rfl)
    refine ac_1197 ext t2 S b xbp H p x14 r15 (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Entries w p (ss.flatMap slotBytes) ss.length ⋆ (Idles T ss ⋆ (Lost ⋆ (T.Curl h {} status))))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
    intro t4 hcs hdu hs a4rax a4rdi a4rsi a4rdx a4rcx a4r8 a4r9 hm
    replace hdf := hdu.trans hdf
    rw [hh.symm] at a4rax
    rw [hh.symm] at hcs
    split
    all_goals rename_i hc
    · exact absurd (hh.trans hc) hr
    replace hm : _ =⋆ (Entries w p (ss.flatMap slotBytes) ss.length) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Idles T ss ⋆ (Lost ⋆ (T.Curl h {} status)))))))))))))))) := mem_perm hm (by ac_rfl)
    rw [show Entries w p (ss.flatMap slotBytes) ss.length = Eq ((ss.flatMap slotBytes).At p) ⋆ (Owned (264 * (8 - ss.length)) (p + .ofNat 64 (264 * ss.length)) ⋆ (Half (.ofNat 32 ss.length) (p + 0x840#64) ⋆ (Owned 4 (p + 0x844#64) ⋆ (w.Alloc p 0x848)))) from rfl] at hm
    replace hm := mem_perm (Q := Eq ((ss.flatMap slotBytes).At p) ⋆ (Owned (264 * (8 - ss.length)) (p + .ofNat 64 (264 * ss.length)) ⋆ (Half (.ofNat 32 ss.length) (p + 0x840#64) ⋆ (Owned 4 (p + 0x844#64) ⋆ (w.Alloc p 0x848 ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Idles T ss ⋆ (Lost ⋆ (T.Curl h {} status))))))))))))))))))))) hm (by ac_rfl)
    refine ac_1200 ext t4 S h xbp H p x14 r15 ss.length hl (Eq ((ss.flatMap slotBytes).At p) ⋆ (Owned (264 * (8 - ss.length)) (p + .ofNat 64 (264 * ss.length)) ⋆ (Owned 4 (p + 0x844#64) ⋆ (w.Alloc p 0x848 ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Idles T ss ⋆ (Lost ⋆ (T.Curl h {} status)))))))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
    intro t5 hcs hdu hs hax hmu
    rw [← hmu] at hm
    replace hdf := hdu.trans hdf
    split
    all_goals rename_i hn
    · skip
      replace hm : _ =⋆ (Eq ((ss.flatMap slotBytes).At p) ⋆ (Owned (264 * (8 - ss.length)) (p + .ofNat 64 (264 * ss.length)) ⋆ (Half (.ofNat 32 ss.length) (p + 0x840#64) ⋆ (Owned 4 (p + 0x844#64) ⋆ (w.Alloc p 0x848))))) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Idles T ss ⋆ (Lost ⋆ (T.Curl h {} status)))))))))))))))) := mem_perm hm (by ac_rfl)
      rw [show (Eq ((ss.flatMap slotBytes).At p) ⋆ (Owned (264 * (8 - ss.length)) (p + .ofNat 64 (264 * ss.length)) ⋆ (Half (.ofNat 32 ss.length) (p + 0x840#64) ⋆ (Owned 4 (p + 0x844#64) ⋆ (w.Alloc p 0x848))))) = Entries w p (ss.flatMap slotBytes) ss.length from rfl] at hm
      replace hm := mem_perm (Q := Entries w p (ss.flatMap slotBytes) ss.length ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Idles T ss ⋆ (Lost ⋆ (T.Curl h {} status))))))))))))))))) hm (by ac_rfl)
      replace hm : _ =⋆ (Entries w p (ss.flatMap slotBytes) ss.length) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Idles T ss ⋆ (Lost ⋆ (T.Curl h {} status)))))))))))))))) := mem_perm hm (by ac_rfl)
      rw [entries_room w p _ _ hn] at hm
      replace hm := mem_perm (Q := Half (.ofNat 32 ss.length) (p + 0x840#64) ⋆ (Owned 255 (p + .ofNat 64 (264 * ss.length)) ⋆ (Owned 1 (p + .ofNat 64 (264 * ss.length) + 0xff#64) ⋆ (Owned 8 (p + .ofNat 64 (264 * ss.length) + 0x100#64) ⋆ (Eq ((ss.flatMap slotBytes).At p) ⋆ (Owned (264 * (8 - (ss.length + 1))) (p + .ofNat 64 (264 * (ss.length + 1))) ⋆ (Owned 4 (p + 0x844#64) ⋆ (w.Alloc p 0x848 ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Idles T ss ⋆ (Lost ⋆ (T.Curl h {} status)))))))))))))))))))))))) hm (by ac_rfl)
      refine ac_1255 ext t5 S h xbp H p x14 r15 ss.length hn hax (Half (.ofNat 32 ss.length) (p + 0x840#64) ⋆ (Owned 255 (p + .ofNat 64 (264 * ss.length)) ⋆ (Owned 1 (p + .ofNat 64 (264 * ss.length) + 0xff#64) ⋆ (Owned 8 (p + .ofNat 64 (264 * ss.length) + 0x100#64) ⋆ (Eq ((ss.flatMap slotBytes).At p) ⋆ (Owned (264 * (8 - (ss.length + 1))) (p + .ofNat 64 (264 * (ss.length + 1))) ⋆ (Owned 4 (p + 0x844#64) ⋆ (w.Alloc p 0x848 ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Idles T ss ⋆ (Lost ⋆ (T.Curl h {} status))))))))))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
      intro t6 hcs hdu hs adi asi adx hm
      replace hdf := hdu.trans hdf
      replace hm := mem_perm (Q := Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1264).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((Owned 255 (p + .ofNat 64 (264 * ss.length)) ⋆ (Eq (host.At H))) ⋆ (w.lib ⋆ (Half (.ofNat 32 ss.length) (p + 0x840#64) ⋆ (Owned 1 (p + .ofNat 64 (264 * ss.length) + 0xff#64) ⋆ (Owned 8 (p + .ofNat 64 (264 * ss.length) + 0x100#64) ⋆ (Eq ((ss.flatMap slotBytes).At p) ⋆ (Owned (264 * (8 - (ss.length + 1))) (p + .ofNat 64 (264 * (ss.length + 1))) ⋆ (Owned 4 (p + 0x844#64) ⋆ (w.Alloc p 0x848 ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Idles T ss ⋆ (Lost ⋆ (T.Curl h {} status))))))))))))))))))))))) hm (by ac_rfl)
      refine call_at (P := Owned 255 (p + .ofNat 64 (264 * ss.length)) ⋆ (Eq (host.At H))) (R := Half (.ofNat 32 ss.length) (p + 0x840#64) ⋆ (Owned 1 (p + .ofNat 64 (264 * ss.length) + 0xff#64) ⋆ (Owned 8 (p + .ofNat 64 (264 * ss.length) + 0x100#64) ⋆ (Eq ((ss.flatMap slotBytes).At p) ⋆ (Owned (264 * (8 - (ss.length + 1))) (p + .ofNat 64 (264 * (ss.length + 1))) ⋆ (Owned 4 (p + 0x844#64) ⋆ (w.Alloc p 0x848 ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Idles T ss ⋆ (Lost ⋆ (T.Curl h {} status))))))))))))))))))) (out.strncpy host h0) S (S - 8#64) rfl hal hs hdf (⟨adx, by rw [adi, asi]⟩) hm ?_
      intro t7 Q hQ hsv hdf hs hm
      replace hcs := hcs.saved hsv
      clear hsv
      rw [adi, asi] at hQ
      rw [hQ] at hm
      replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Half (.ofNat 32 ss.length) (p + 0x840#64) ⋆ (Owned 1 (p + .ofNat 64 (264 * ss.length) + 0xff#64) ⋆ (Owned 8 (p + .ofNat 64 (264 * ss.length) + 0x100#64) ⋆ (Eq ((ss.flatMap slotBytes).At p) ⋆ (Owned (264 * (8 - (ss.length + 1))) (p + .ofNat 64 (264 * (ss.length + 1))) ⋆ (Owned 4 (p + 0x844#64) ⋆ (w.Alloc p 0x848 ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Idles T ss ⋆ (Lost ⋆ (T.Curl h {} status ⋆ (Owned 255 (p + .ofNat 64 (264 * ss.length)) ⋆ (Eq (host.At H))))))))))))))))))))))))) hm (by ac_rfl)
      refine ac_1264 ext t7 S h xbp H p x14 r15 ss.length hn (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Eq ((ss.flatMap slotBytes).At p) ⋆ (Owned (264 * (8 - (ss.length + 1))) (p + .ofNat 64 (264 * (ss.length + 1))) ⋆ (Owned 4 (p + 0x844#64) ⋆ (w.Alloc p 0x848 ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Idles T ss ⋆ (Lost ⋆ (T.Curl h {} status ⋆ (Owned 255 (p + .ofNat 64 (264 * ss.length)) ⋆ (Eq (host.At H))))))))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
      intro t8 hcs hdu hs adi hm
      replace hdf := hdu.trans hdf
      replace hm := mem_perm (Q := Owned 255 (p + .ofNat 64 (264 * ss.length)) ⋆ (Eq ((Int.toBytes 1 (0#8).toInt).At (p + .ofNat 64 (264 * ss.length) + 0xff#64)) ⋆ (Word h (p + .ofNat 64 (264 * ss.length) + 0x100#64) ⋆ (Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1275).toBitVec) (S - 8#64) ⋆ (Half (.ofNat 32 (ss.length + 1)) (p + 0x840#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Eq ((ss.flatMap slotBytes).At p) ⋆ (Owned (264 * (8 - (ss.length + 1))) (p + .ofNat 64 (264 * (ss.length + 1))) ⋆ (Owned 4 (p + 0x844#64) ⋆ (w.Alloc p 0x848 ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Idles T ss ⋆ (Lost ⋆ (T.Curl h {} status ⋆ (Eq (host.At H))))))))))))))))))))))))) hm (by ac_rfl)
      obtain ⟨s, gs, rfl, hm⟩ := new_slot _ h hr hm
      replace hm : t8.dmem =⋆ Entries w p ((ss ++ [s]).flatMap slotBytes) (ss ++ [s]).length ⋆ (Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1275).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Idles T ss ⋆ (Lost ⋆ (T.Curl s.2 {} status ⋆ (Eq (host.At H))))))))))))))))) := by
        rw [Entries, ← entries_add p ss s gs hg hl, List.length_append, List.length_singleton]
        exact mem_perm hm (by ac_rfl)
      replace hm := lend w T k v p ss [] s hv hp (by rw [List.length_append, List.length_singleton]; omega) (fun x hx => by
          rcases List.mem_append.mp hx with hx | hx
          · exact hg x hx
          · rw [List.mem_singleton.mp hx]; exact gs) status (R := Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1275).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (F ⋆ (Eq (host.At H)))))))))))) (by
        rw [List.append_nil]
        exact mem_perm hm (by ac_rfl))
      exact acquire_limits ext lay lim 1275 (by decide) s.2 status _ _ _ _ _ S H b0 bp0 r12 r13 r14 r15 ra host F post t8 hal hs hdf hcs adi (mem_perm hm (by ac_rfl)) hk
    · skip
      have h8 : ss.length = 8 := by omega
      obtain ⟨s0, ss, rfl⟩ : ∃ s0 ss1, ss = s0 :: ss1 := by
        cases ss with
        | nil => exact absurd h8 (by decide)
        | cons a b => exact ⟨a, b, rfl⟩
      have h7 : ss.length = 7 := by rw [List.length_cons] at h8; omega
      have g0 := hg s0 (List.mem_cons_self ..)
      replace hg : ∀ x ∈ ss, GoodSlot x := fun x hx => hg x (List.mem_cons_of_mem _ hx)
      have hb0 := bytes_length (ss := s0 :: ss) (fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ g0) (hg x))
      rw [h8] at hb0
      replace hm : _ =⋆ (Eq (((s0 :: ss).flatMap slotBytes).At p)) ⋆ (Owned (264 * (8 - (s0 :: ss).length)) (p + .ofNat 64 (264 * (s0 :: ss).length)) ⋆ (Half (.ofNat 32 (s0 :: ss).length) (p + 0x840#64) ⋆ (Owned 4 (p + 0x844#64) ⋆ (w.Alloc p 0x848 ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Idles T (s0 :: ss) ⋆ (Lost ⋆ (T.Curl h {} status)))))))))))))))))))) := mem_perm hm (by ac_rfl)
      rw [first_slot s0 ss g0 hg (by omega)] at hm
      replace hm := mem_perm (Q := Eq (s0.1.At p) ⋆ (Word s0.2 (p + 0x100#64) ⋆ (Eq ((ss.flatMap slotBytes).At (p + 0x100#64 + 8#64)) ⋆ (Owned (264 * (8 - (s0 :: ss).length)) (p + .ofNat 64 (264 * (s0 :: ss).length)) ⋆ (Half (.ofNat 32 (s0 :: ss).length) (p + 0x840#64) ⋆ (Owned 4 (p + 0x844#64) ⋆ (w.Alloc p 0x848 ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Idles T (s0 :: ss) ⋆ (Lost ⋆ (T.Curl h {} status))))))))))))))))))))))) hm (by ac_rfl)
      refine ac_1203 ext t5 S h xbp H p x14 r15 s0.2 (Eq (s0.1.At p) ⋆ (Eq ((ss.flatMap slotBytes).At (p + 0x100#64 + 8#64)) ⋆ (Owned (264 * (8 - (s0 :: ss).length)) (p + .ofNat 64 (264 * (s0 :: ss).length)) ⋆ (Half (.ofNat 32 (s0 :: ss).length) (p + 0x840#64) ⋆ (Owned 4 (p + 0x844#64) ⋆ (w.Alloc p 0x848 ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Idles T (s0 :: ss) ⋆ (Lost ⋆ (T.Curl h {} status))))))))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
      intro t9 hcs hdu hs a9rax a9rdi a9rsi a9rdx a9rcx a9r8 a9r9 hm
      replace hdf := hdu.trans hdf
      rw [hax] at a9rax
      replace hm : _ =⋆ (Idles T (s0 :: ss)) ⋆ (Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1205).toBitVec) (S - 8#64) ⋆ (Word s0.2 (p + 0x100#64) ⋆ (Eq (s0.1.At p) ⋆ (Eq ((ss.flatMap slotBytes).At (p + 0x100#64 + 8#64)) ⋆ (Owned (264 * (8 - (s0 :: ss).length)) (p + .ofNat 64 (264 * (s0 :: ss).length)) ⋆ (Half (.ofNat 32 (s0 :: ss).length) (p + 0x840#64) ⋆ (Owned 4 (p + 0x844#64) ⋆ (w.Alloc p 0x848 ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Lost ⋆ (T.Curl h {} status)))))))))))))))))))))) := mem_perm hm (by ac_rfl)
      rw [show Idles T (s0 :: ss) = Idle T s0.2 ⋆ Idles T ss from rfl] at hm
      replace hm := mem_perm (Q := Idle T s0.2 ⋆ (Idles T ss ⋆ (Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1205).toBitVec) (S - 8#64) ⋆ (Word s0.2 (p + 0x100#64) ⋆ (Eq (s0.1.At p) ⋆ (Eq ((ss.flatMap slotBytes).At (p + 0x100#64 + 8#64)) ⋆ (Owned (264 * (8 - (s0 :: ss).length)) (p + .ofNat 64 (264 * (s0 :: ss).length)) ⋆ (Half (.ofNat 32 (s0 :: ss).length) (p + 0x840#64) ⋆ (Owned 4 (p + 0x844#64) ⋆ (w.Alloc p 0x848 ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Lost ⋆ (T.Curl h {} status)))))))))))))))))))))))) hm (by ac_rfl)
      obtain ⟨o, st0, hm⟩ := idle_out (mem_perm (Q := Idle T s0.2 ⋆ (Idles T ss ⋆ (Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1205).toBitVec) (S - 8#64) ⋆ (Word s0.2 (p + 0x100#64) ⋆ (Eq (s0.1.At p) ⋆ (Eq ((ss.flatMap slotBytes).At (p + 0x100#64 + 8#64)) ⋆ (Owned (264 * (8 - (s0 :: ss).length)) (p + .ofNat 64 (264 * (s0 :: ss).length)) ⋆ (Half (.ofNat 32 (s0 :: ss).length) (p + 0x840#64) ⋆ (Owned 4 (p + 0x844#64) ⋆ (w.Alloc p 0x848 ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Lost ⋆ (T.Curl h {} status)))))))))))))))))))))))) hm (by ac_rfl))
      replace hm := mem_perm (Q := Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1205).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((T.Curl s0.2 o st0) ⋆ (w.lib ⋆ (Idles T ss ⋆ (Word s0.2 (p + 0x100#64) ⋆ (Eq (s0.1.At p) ⋆ (Eq ((ss.flatMap slotBytes).At (p + 0x100#64 + 8#64)) ⋆ (Owned (264 * (8 - (s0 :: ss).length)) (p + .ofNat 64 (264 * (s0 :: ss).length)) ⋆ (Half (.ofNat 32 (s0 :: ss).length) (p + 0x840#64) ⋆ (Owned 4 (p + 0x844#64) ⋆ (w.Alloc p 0x848 ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Lost ⋆ (T.Curl h {} status)))))))))))))))))))))))) hm (by ac_rfl)
      refine call_at (P := T.Curl s0.2 o st0) (R := Idles T ss ⋆ (Word s0.2 (p + 0x100#64) ⋆ (Eq (s0.1.At p) ⋆ (Eq ((ss.flatMap slotBytes).At (p + 0x100#64 + 8#64)) ⋆ (Owned (264 * (8 - (s0 :: ss).length)) (p + .ofNat 64 (264 * (s0 :: ss).length)) ⋆ (Half (.ofNat 32 (s0 :: ss).length) (p + 0x840#64) ⋆ (Owned 4 (p + 0x844#64) ⋆ (w.Alloc p 0x848 ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Lost ⋆ (T.Curl h {} status)))))))))))))))))))) (out.cleanup o st0) S (S - 8#64) rfl hal hs hdf (by rw [a9rdi]) hm ?_
      intro t10 Q hQ hsv hdf hs hm
      replace hcs := hcs.saved hsv
      clear hsv
      rw [hQ] at hm
      rw [emp_sep] at hm
      replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Idles T ss ⋆ (Word s0.2 (p + 0x100#64) ⋆ (Eq (s0.1.At p) ⋆ (Eq ((ss.flatMap slotBytes).At (p + 0x100#64 + 8#64)) ⋆ (Owned (264 * (8 - (s0 :: ss).length)) (p + .ofNat 64 (264 * (s0 :: ss).length)) ⋆ (Half (.ofNat 32 (s0 :: ss).length) (p + 0x840#64) ⋆ (Owned 4 (p + 0x844#64) ⋆ (w.Alloc p 0x848 ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Lost ⋆ (T.Curl h {} status))))))))))))))))))))))) hm (by ac_rfl)
      replace hm : _ =⋆ (Eq (s0.1.At p) ⋆ (Word s0.2 (p + 0x100#64) ⋆ (Eq ((ss.flatMap slotBytes).At (p + 0x100#64 + 8#64))))) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Idles T ss ⋆ (Owned (264 * (8 - (s0 :: ss).length)) (p + .ofNat 64 (264 * (s0 :: ss).length)) ⋆ (Half (.ofNat 32 (s0 :: ss).length) (p + 0x840#64) ⋆ (Owned 4 (p + 0x844#64) ⋆ (w.Alloc p 0x848 ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Lost ⋆ (T.Curl h {} status)))))))))))))))))))) := mem_perm hm (by ac_rfl)
      rw [← first_slot s0 ss g0 hg (by omega)] at hm
      replace hm := mem_perm (Q := Eq (((s0 :: ss).flatMap slotBytes).At p) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Idles T ss ⋆ (Owned (264 * (8 - (s0 :: ss).length)) (p + .ofNat 64 (264 * (s0 :: ss).length)) ⋆ (Half (.ofNat 32 (s0 :: ss).length) (p + 0x840#64) ⋆ (Owned 4 (p + 0x844#64) ⋆ (w.Alloc p 0x848 ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Lost ⋆ (T.Curl h {} status))))))))))))))))))))) hm (by ac_rfl)
      refine ac_1205 ext t10 S h xbp H p x14 r15 (Eq (((s0 :: ss).flatMap slotBytes).At p) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Idles T ss ⋆ (Owned (264 * (8 - (s0 :: ss).length)) (p + .ofNat 64 (264 * (s0 :: ss).length)) ⋆ (Half (.ofNat 32 (s0 :: ss).length) (p + 0x840#64) ⋆ (Owned 4 (p + 0x844#64) ⋆ (w.Alloc p 0x848 ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Lost ⋆ (T.Curl h {} status)))))))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
      intro t11 hcs hdu hs a11rax a11rdi a11rsi a11rdx a11rcx a11r8 a11r9 hm
      replace hdf := hdu.trans hdf
      replace hm := mem_perm (Q := Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1209).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((Eq (((s0 :: ss).flatMap slotBytes).At p)) ⋆ (w.lib ⋆ (Idles T ss ⋆ (Owned (264 * (8 - (s0 :: ss).length)) (p + .ofNat 64 (264 * (s0 :: ss).length)) ⋆ (Half (.ofNat 32 (s0 :: ss).length) (p + 0x840#64) ⋆ (Owned 4 (p + 0x844#64) ⋆ (w.Alloc p 0x848 ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Lost ⋆ (T.Curl h {} status))))))))))))))))))))) hm (by ac_rfl)
      refine call_at (P := Eq (((s0 :: ss).flatMap slotBytes).At p)) (R := Idles T ss ⋆ (Owned (264 * (8 - (s0 :: ss).length)) (p + .ofNat 64 (264 * (s0 :: ss).length)) ⋆ (Half (.ofNat 32 (s0 :: ss).length) (p + 0x840#64) ⋆ (Owned 4 (p + 0x844#64) ⋆ (w.Alloc p 0x848 ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Lost ⋆ (T.Curl h {} status))))))))))))))))) (out.memmove _ hb0) S (S - 8#64) rfl hal hs hdf (⟨by rw [a11rsi, a11rdi], a11rdx, by rw [a11rdi]⟩) hm ?_
      intro t12 Q hQ hsv hdf hs hm
      replace hcs := hcs.saved hsv
      clear hsv
      obtain ⟨tail, ht, hQ⟩ := hQ
      rw [a11rdi] at hQ
      rw [hQ] at hm
      replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Idles T ss ⋆ (Owned (264 * (8 - (s0 :: ss).length)) (p + .ofNat 64 (264 * (s0 :: ss).length)) ⋆ (Half (.ofNat 32 (s0 :: ss).length) (p + 0x840#64) ⋆ (Owned 4 (p + 0x844#64) ⋆ (w.Alloc p 0x848 ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Lost ⋆ (T.Curl h {} status ⋆ (Eq ((((s0 :: ss).flatMap slotBytes).drop 0x108 ++ tail).At p)))))))))))))))))))))) hm (by ac_rfl)
      replace hm := mem_perm (Q := Eq ((((s0 :: ss).flatMap slotBytes).drop 0x108 ++ tail).At p) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Idles T ss ⋆ (Owned (264 * (8 - (s0 :: ss).length)) (p + .ofNat 64 (264 * (s0 :: ss).length)) ⋆ (Half (.ofNat 32 (s0 :: ss).length) (p + 0x840#64) ⋆ (Owned 4 (p + 0x844#64) ⋆ (w.Alloc p 0x848 ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Lost ⋆ (T.Curl h {} status))))))))))))))))))))) hm (by ac_rfl)
      replace hm := moved s0 ss g0 hg h7 tail ht p hm
      refine ac_1209 ext t12 S h xbp H p x14 r15 (Eq ((ss.flatMap slotBytes).At p) ⋆ (Owned 255 (p + 0x738#64) ⋆ (Owned 1 (p + 0x837#64) ⋆ (Owned 8 (p + 0x838#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Idles T ss ⋆ (Owned (264 * (8 - (s0 :: ss).length)) (p + .ofNat 64 (264 * (s0 :: ss).length)) ⋆ (Half (.ofNat 32 (s0 :: ss).length) (p + 0x840#64) ⋆ (Owned 4 (p + 0x844#64) ⋆ (w.Alloc p 0x848 ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Lost ⋆ (T.Curl h {} status))))))))))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
      intro t13 hcs hdu hs a13rax a13rdi a13rsi a13rdx a13rcx a13r8 a13r9 hm
      replace hdf := hdu.trans hdf
      replace hm := mem_perm (Q := Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1213).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((Owned 255 (p + 0x738#64) ⋆ (Eq (host.At H))) ⋆ (w.lib ⋆ (Eq ((ss.flatMap slotBytes).At p) ⋆ (Owned 1 (p + 0x837#64) ⋆ (Owned 8 (p + 0x838#64) ⋆ (Idles T ss ⋆ (Owned (264 * (8 - (s0 :: ss).length)) (p + .ofNat 64 (264 * (s0 :: ss).length)) ⋆ (Half (.ofNat 32 (s0 :: ss).length) (p + 0x840#64) ⋆ (Owned 4 (p + 0x844#64) ⋆ (w.Alloc p 0x848 ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Lost ⋆ (T.Curl h {} status))))))))))))))))))))))) hm (by ac_rfl)
      refine call_at (P := Owned 255 (p + 0x738#64) ⋆ (Eq (host.At H))) (R := Eq ((ss.flatMap slotBytes).At p) ⋆ (Owned 1 (p + 0x837#64) ⋆ (Owned 8 (p + 0x838#64) ⋆ (Idles T ss ⋆ (Owned (264 * (8 - (s0 :: ss).length)) (p + .ofNat 64 (264 * (s0 :: ss).length)) ⋆ (Half (.ofNat 32 (s0 :: ss).length) (p + 0x840#64) ⋆ (Owned 4 (p + 0x844#64) ⋆ (w.Alloc p 0x848 ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Lost ⋆ (T.Curl h {} status))))))))))))))))))) (out.strncpy host h0) S (S - 8#64) rfl hal hs hdf (⟨a13rdx, by rw [a13rdi, a13rsi]⟩) hm ?_
      intro t14 Q hQ hsv hdf hs hm
      replace hcs := hcs.saved hsv
      clear hsv
      rw [a13rdi, a13rsi] at hQ
      rw [hQ] at hm
      replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Eq ((ss.flatMap slotBytes).At p) ⋆ (Owned 1 (p + 0x837#64) ⋆ (Owned 8 (p + 0x838#64) ⋆ (Idles T ss ⋆ (Owned (264 * (8 - (s0 :: ss).length)) (p + .ofNat 64 (264 * (s0 :: ss).length)) ⋆ (Half (.ofNat 32 (s0 :: ss).length) (p + 0x840#64) ⋆ (Owned 4 (p + 0x844#64) ⋆ (w.Alloc p 0x848 ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Lost ⋆ (T.Curl h {} status ⋆ (Owned 255 (p + 0x738#64) ⋆ (Eq (host.At H))))))))))))))))))))))))) hm (by ac_rfl)
      refine ac_1213 ext t14 S h xbp H p x14 r15 (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Eq ((ss.flatMap slotBytes).At p) ⋆ (Idles T ss ⋆ (Owned (264 * (8 - (s0 :: ss).length)) (p + .ofNat 64 (264 * (s0 :: ss).length)) ⋆ (Half (.ofNat 32 (s0 :: ss).length) (p + 0x840#64) ⋆ (Owned 4 (p + 0x844#64) ⋆ (w.Alloc p 0x848 ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Lost ⋆ (T.Curl h {} status ⋆ (Owned 255 (p + 0x738#64) ⋆ (Eq (host.At H)))))))))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
      intro t15 hcs hdu hs a15rax a15rdi a15rsi a15rdx a15rcx a15r8 a15r9 hm
      replace hdf := hdu.trans hdf
      replace hm := mem_perm (Q := Owned 255 (p + 0x738#64) ⋆ (Eq ((Int.toBytes 1 (0x0#8).toInt).At (p + 0x837#64)) ⋆ (Word h (p + 0x838#64) ⋆ (Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1217).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Eq ((ss.flatMap slotBytes).At p) ⋆ (Idles T ss ⋆ (Owned (264 * (8 - (s0 :: ss).length)) (p + .ofNat 64 (264 * (s0 :: ss).length)) ⋆ (Half (.ofNat 32 (s0 :: ss).length) (p + 0x840#64) ⋆ (Owned 4 (p + 0x844#64) ⋆ (w.Alloc p 0x848 ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Lost ⋆ (T.Curl h {} status ⋆ (Eq (host.At H))))))))))))))))))))))))) hm (by ac_rfl)
      rw [show p + 0x837#64 = p + 0x738#64 + 0xff#64 from by bv_omega, show p + 0x838#64 = p + 0x738#64 + 0x100#64 from by bv_omega] at hm
      obtain ⟨s, gs, rfl, hm⟩ := new_slot _ h hr hm
      replace hm : t15.dmem =⋆ Entries w p ((ss ++ [s]).flatMap slotBytes) (ss ++ [s]).length ⋆ (Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1217).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Idles T ss ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Lost ⋆ (T.Curl s.2 {} status ⋆ (Eq (host.At H))))))))))))))))) := by
        rw [Entries, ← entries_add p ss s gs hg (by omega), show (ss ++ [s]).length = (s0 :: ss).length from by rw [List.length_append, List.length_singleton, List.length_cons], h7]
        exact mem_perm hm (by ac_rfl)
      replace hm := lend w T k v p ss [] s hv hp (by rw [List.length_append, List.length_singleton]; omega) (fun x hx => by
          rcases List.mem_append.mp hx with hx | hx
          · exact hg x hx
          · rw [List.mem_singleton.mp hx]; exact gs) status (R := Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1217).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (F ⋆ (Eq (host.At H)))))))))))) (by
        rw [List.append_nil]
        exact mem_perm hm (by ac_rfl))
      exact acquire_limits ext lay lim 1217 (by decide) s.2 status _ _ _ _ _ S H b0 bp0 r12 r13 r14 r15 ra host F post t15 hal hs hdf hcs a15rdi (mem_perm hm (by ac_rfl)) hk

set_option maxRecDepth 8000 in
/-- An entry has this host: its handle, with the options forgotten. -/
theorem acquire_found (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled ext))))] {w : World} {T : PoolParts} {d : Nat}
    (lay : PoolLayout w T) (out : LibsPool w T (Headers (Helpers (Put (Pooled ext)))) d) (lim : Limits w ext d)
    (k : BitVec 32) (v p xbp x14 : BitVec 64) (a b : List Slot) (s : Slot) (hv : v = p ∨ v = 0#64) (hp : p ≠ 0#64) (hl : (a ++ s :: b).length ≤ 8) (hg : ∀ x ∈ (a ++ s :: b), GoodSlot x)
    (S H b0 bp0 r12 r13 r14 r15 : BitVec 64) (ra : Int64) (host : List UInt8) (F : Mem 64 → Prop) (post : MachineState → Prop) (h0 : 0 ∈ host) (t : MachineData)
    (hal : S.toNat % 16 = 0) (hs : t.regs.rsp.toBitVec = S) (hdf : t.df = false) (hcs : CS t (.ofNat 64 a.length) xbp H p x14 r15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (w.lib ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Entries w p ((a ++ s :: b).flatMap slotBytes) (a ++ s :: b).length ⋆ (Idles T (a ++ s :: b) ⋆ (Lost))))))))))))))))
    (hk : PoolReturns w T d S H b0 bp0 r12 r13 r14 r15 ra host F post) :
    Runs (Headers (Helpers (Put (Pooled ext)))) t (pcAt (Headers (Helpers (Put (Pooled ext)))) 1236) post := by
  have ga : ∀ x ∈ a, GoodSlot x := fun x hx => hg x (List.mem_append_left _ hx)
  have gs : GoodSlot s := hg s (List.mem_append_right _ (List.mem_cons_self ..))
  have gb : ∀ x ∈ b, GoodSlot x := fun x hx => hg x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
  have hi : a.length < 8 := by rw [List.length_append, List.length_cons] at hl; omega
  replace hm : _ =⋆ (Entries w p ((a ++ s :: b).flatMap slotBytes) (a ++ s :: b).length) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (w.lib ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Idles T (a ++ s :: b) ⋆ (Lost))))))))))))))) := mem_perm hm (by ac_rfl)
  rw [show Entries w p ((a ++ s :: b).flatMap slotBytes) (a ++ s :: b).length = Eq (((a ++ s :: b).flatMap slotBytes).At p) ⋆ (Owned (264 * (8 - (a ++ s :: b).length)) (p + .ofNat 64 (264 * (a ++ s :: b).length)) ⋆ (Half (.ofNat 32 (a ++ s :: b).length) (p + 0x840#64) ⋆ (Owned 4 (p + 0x844#64) ⋆ (w.Alloc p 0x848)))) from rfl] at hm
  replace hm := mem_perm (Q := Eq (((a ++ s :: b).flatMap slotBytes).At p) ⋆ (Owned (264 * (8 - (a ++ s :: b).length)) (p + .ofNat 64 (264 * (a ++ s :: b).length)) ⋆ (Half (.ofNat 32 (a ++ s :: b).length) (p + 0x840#64) ⋆ (Owned 4 (p + 0x844#64) ⋆ (w.Alloc p 0x848 ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (w.lib ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Idles T (a ++ s :: b) ⋆ (Lost)))))))))))))))))))) hm (by ac_rfl)
  replace hm : _ =⋆ (Eq (((a ++ s :: b).flatMap slotBytes).At p)) ⋆ (Owned (264 * (8 - (a ++ s :: b).length)) (p + .ofNat 64 (264 * (a ++ s :: b).length)) ⋆ (Half (.ofNat 32 (a ++ s :: b).length) (p + 0x840#64) ⋆ (Owned 4 (p + 0x844#64) ⋆ (w.Alloc p 0x848 ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (w.lib ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Idles T (a ++ s :: b) ⋆ (Lost))))))))))))))))))) := mem_perm hm (by ac_rfl)
  rw [entry_split a b s ga gs hl gb p] at hm
  replace hm := mem_perm (Q := Eq ((a.flatMap slotBytes).At p) ⋆ (Eq (s.1.At (p + .ofNat 64 (264 * a.length))) ⋆ (Word s.2 (p + .ofNat 64 (264 * a.length) + 0x100#64) ⋆ (Eq ((b.flatMap slotBytes).At (p + .ofNat 64 (264 * a.length) + 0x100#64 + 8#64)) ⋆ (Owned (264 * (8 - (a ++ s :: b).length)) (p + .ofNat 64 (264 * (a ++ s :: b).length)) ⋆ (Half (.ofNat 32 (a ++ s :: b).length) (p + 0x840#64) ⋆ (Owned 4 (p + 0x844#64) ⋆ (w.Alloc p 0x848 ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (w.lib ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Idles T (a ++ s :: b) ⋆ (Lost))))))))))))))))))))))) hm (by ac_rfl)
  replace hm : _ =⋆ (Idles T (a ++ s :: b)) ⋆ (Eq ((a.flatMap slotBytes).At p) ⋆ (Eq (s.1.At (p + .ofNat 64 (264 * a.length))) ⋆ (Word s.2 (p + .ofNat 64 (264 * a.length) + 0x100#64) ⋆ (Eq ((b.flatMap slotBytes).At (p + .ofNat 64 (264 * a.length) + 0x100#64 + 8#64)) ⋆ (Owned (264 * (8 - (a ++ s :: b).length)) (p + .ofNat 64 (264 * (a ++ s :: b).length)) ⋆ (Half (.ofNat 32 (a ++ s :: b).length) (p + 0x840#64) ⋆ (Owned 4 (p + 0x844#64) ⋆ (w.Alloc p 0x848 ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (w.lib ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Lost)))))))))))))))))))))) := mem_perm hm (by ac_rfl)
  rw [idles_split] at hm
  replace hm := mem_perm (Q := Idle T s.2 ⋆ (Idles T (a ++ b) ⋆ (Eq ((a.flatMap slotBytes).At p) ⋆ (Eq (s.1.At (p + .ofNat 64 (264 * a.length))) ⋆ (Word s.2 (p + .ofNat 64 (264 * a.length) + 0x100#64) ⋆ (Eq ((b.flatMap slotBytes).At (p + .ofNat 64 (264 * a.length) + 0x100#64 + 8#64)) ⋆ (Owned (264 * (8 - (a ++ s :: b).length)) (p + .ofNat 64 (264 * (a ++ s :: b).length)) ⋆ (Half (.ofNat 32 (a ++ s :: b).length) (p + 0x840#64) ⋆ (Owned 4 (p + 0x844#64) ⋆ (w.Alloc p 0x848 ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (w.lib ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Lost)))))))))))))))))))))))) hm (by ac_rfl)
  refine ac_1236 ext t S _ xbp H p x14 r15 s.2 a.length hi rfl (Idle T s.2 ⋆ (Idles T (a ++ b) ⋆ (Eq ((a.flatMap slotBytes).At p) ⋆ (Eq (s.1.At (p + .ofNat 64 (264 * a.length))) ⋆ (Eq ((b.flatMap slotBytes).At (p + .ofNat 64 (264 * a.length) + 0x100#64 + 8#64)) ⋆ (Owned (264 * (8 - (a ++ s :: b).length)) (p + .ofNat 64 (264 * (a ++ s :: b).length)) ⋆ (Half (.ofNat 32 (a ++ s :: b).length) (p + 0x840#64) ⋆ (Owned 4 (p + 0x844#64) ⋆ (w.Alloc p 0x848 ⋆ (Reserve d (S - 8#64) ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (w.lib ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Lost)))))))))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t1 hcs hdu hs adi hm
  replace hdf := hdu.trans hdf
  obtain ⟨o, st0, hm⟩ := idle_out (mem_perm (Q := Idle T s.2 ⋆ (Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1244).toBitVec) (S - 8#64) ⋆ (Word s.2 (p + .ofNat 64 (264 * a.length) + 0x100#64) ⋆ (Idles T (a ++ b) ⋆ (Eq ((a.flatMap slotBytes).At p) ⋆ (Eq (s.1.At (p + .ofNat 64 (264 * a.length))) ⋆ (Eq ((b.flatMap slotBytes).At (p + .ofNat 64 (264 * a.length) + 0x100#64 + 8#64)) ⋆ (Owned (264 * (8 - (a ++ s :: b).length)) (p + .ofNat 64 (264 * (a ++ s :: b).length)) ⋆ (Half (.ofNat 32 (a ++ s :: b).length) (p + 0x840#64) ⋆ (Owned 4 (p + 0x844#64) ⋆ (w.Alloc p 0x848 ⋆ (Reserve d (S - 8#64) ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (w.lib ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Lost)))))))))))))))))))))))) hm (by ac_rfl))
  replace hm := mem_perm (Q := Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1244).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((T.Curl s.2 o st0) ⋆ (w.lib ⋆ (Word s.2 (p + .ofNat 64 (264 * a.length) + 0x100#64) ⋆ (Idles T (a ++ b) ⋆ (Eq ((a.flatMap slotBytes).At p) ⋆ (Eq (s.1.At (p + .ofNat 64 (264 * a.length))) ⋆ (Eq ((b.flatMap slotBytes).At (p + .ofNat 64 (264 * a.length) + 0x100#64 + 8#64)) ⋆ (Owned (264 * (8 - (a ++ s :: b).length)) (p + .ofNat 64 (264 * (a ++ s :: b).length)) ⋆ (Half (.ofNat 32 (a ++ s :: b).length) (p + 0x840#64) ⋆ (Owned 4 (p + 0x844#64) ⋆ (w.Alloc p 0x848 ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Lost)))))))))))))))))))))))) hm (by ac_rfl)
  refine call_at (P := T.Curl s.2 o st0) (R := Word s.2 (p + .ofNat 64 (264 * a.length) + 0x100#64) ⋆ (Idles T (a ++ b) ⋆ (Eq ((a.flatMap slotBytes).At p) ⋆ (Eq (s.1.At (p + .ofNat 64 (264 * a.length))) ⋆ (Eq ((b.flatMap slotBytes).At (p + .ofNat 64 (264 * a.length) + 0x100#64 + 8#64)) ⋆ (Owned (264 * (8 - (a ++ s :: b).length)) (p + .ofNat 64 (264 * (a ++ s :: b).length)) ⋆ (Half (.ofNat 32 (a ++ s :: b).length) (p + 0x840#64) ⋆ (Owned 4 (p + 0x844#64) ⋆ (w.Alloc p 0x848 ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Lost)))))))))))))))))))) (out.reset o st0) S (S - 8#64) rfl hal hs hdf (by rw [adi]) hm ?_
  intro t2 Q hQ hsv hdf hs hm
  replace hcs := hcs.saved hsv
  clear hsv
  obtain ⟨status, hQ⟩ := hQ
  rw [adi] at hQ
  rw [hQ] at hm
  replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word s.2 (p + .ofNat 64 (264 * a.length) + 0x100#64) ⋆ (Idles T (a ++ b) ⋆ (Eq ((a.flatMap slotBytes).At p) ⋆ (Eq (s.1.At (p + .ofNat 64 (264 * a.length))) ⋆ (Eq ((b.flatMap slotBytes).At (p + .ofNat 64 (264 * a.length) + 0x100#64 + 8#64)) ⋆ (Owned (264 * (8 - (a ++ s :: b).length)) (p + .ofNat 64 (264 * (a ++ s :: b).length)) ⋆ (Half (.ofNat 32 (a ++ s :: b).length) (p + 0x840#64) ⋆ (Owned 4 (p + 0x844#64) ⋆ (w.Alloc p 0x848 ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Lost ⋆ (T.Curl s.2 {} status)))))))))))))))))))))))) hm (by ac_rfl)
  refine ac_1244 ext t2 S s.2 xbp H p x14 r15 (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word s.2 (p + .ofNat 64 (264 * a.length) + 0x100#64) ⋆ (Idles T (a ++ b) ⋆ (Eq ((a.flatMap slotBytes).At p) ⋆ (Eq (s.1.At (p + .ofNat 64 (264 * a.length))) ⋆ (Eq ((b.flatMap slotBytes).At (p + .ofNat 64 (264 * a.length) + 0x100#64 + 8#64)) ⋆ (Owned (264 * (8 - (a ++ s :: b).length)) (p + .ofNat 64 (264 * (a ++ s :: b).length)) ⋆ (Half (.ofNat 32 (a ++ s :: b).length) (p + 0x840#64) ⋆ (Owned 4 (p + 0x844#64) ⋆ (w.Alloc p 0x848 ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Lost ⋆ (T.Curl s.2 {} status))))))))))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t3 hcs hdu hs a3rax a3rdi a3rsi a3rdx a3rcx a3r8 a3r9 hm
  replace hdf := hdu.trans hdf
  replace hm : _ =⋆ (Eq ((a.flatMap slotBytes).At p) ⋆ (Eq (s.1.At (p + .ofNat 64 (264 * a.length))) ⋆ (Word s.2 (p + .ofNat 64 (264 * a.length) + 0x100#64) ⋆ (Eq ((b.flatMap slotBytes).At (p + .ofNat 64 (264 * a.length) + 0x100#64 + 8#64)))))) ⋆ (Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1246).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Idles T (a ++ b) ⋆ (Owned (264 * (8 - (a ++ s :: b).length)) (p + .ofNat 64 (264 * (a ++ s :: b).length)) ⋆ (Half (.ofNat 32 (a ++ s :: b).length) (p + 0x840#64) ⋆ (Owned 4 (p + 0x844#64) ⋆ (w.Alloc p 0x848 ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Lost ⋆ (T.Curl s.2 {} status)))))))))))))))))))) := mem_perm hm (by ac_rfl)
  rw [← entry_split a b s ga gs hl gb p] at hm
  replace hm := mem_perm (Q := Eq (((a ++ s :: b).flatMap slotBytes).At p) ⋆ (Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1246).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Idles T (a ++ b) ⋆ (Owned (264 * (8 - (a ++ s :: b).length)) (p + .ofNat 64 (264 * (a ++ s :: b).length)) ⋆ (Half (.ofNat 32 (a ++ s :: b).length) (p + 0x840#64) ⋆ (Owned 4 (p + 0x844#64) ⋆ (w.Alloc p 0x848 ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Lost ⋆ (T.Curl s.2 {} status))))))))))))))))))))) hm (by ac_rfl)
  replace hm : _ =⋆ (Eq (((a ++ s :: b).flatMap slotBytes).At p) ⋆ (Owned (264 * (8 - (a ++ s :: b).length)) (p + .ofNat 64 (264 * (a ++ s :: b).length)) ⋆ (Half (.ofNat 32 (a ++ s :: b).length) (p + 0x840#64) ⋆ (Owned 4 (p + 0x844#64) ⋆ (w.Alloc p 0x848))))) ⋆ (Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1246).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Idles T (a ++ b) ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Lost ⋆ (T.Curl s.2 {} status)))))))))))))))) := mem_perm hm (by ac_rfl)
  rw [show (Eq (((a ++ s :: b).flatMap slotBytes).At p) ⋆ (Owned (264 * (8 - (a ++ s :: b).length)) (p + .ofNat 64 (264 * (a ++ s :: b).length)) ⋆ (Half (.ofNat 32 (a ++ s :: b).length) (p + 0x840#64) ⋆ (Owned 4 (p + 0x844#64) ⋆ (w.Alloc p 0x848))))) = Entries w p ((a ++ s :: b).flatMap slotBytes) (a ++ s :: b).length from rfl] at hm
  replace hm := mem_perm (Q := Entries w p ((a ++ s :: b).flatMap slotBytes) (a ++ s :: b).length ⋆ (Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1246).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Idles T (a ++ b) ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Lost ⋆ (T.Curl s.2 {} status))))))))))))))))) hm (by ac_rfl)
  replace hm := lend w T k v p a b s hv hp hl hg status (R := Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1246).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F))))))))))) (mem_perm hm (by ac_rfl))
  exact acquire_limits ext lay lim 1246 (by decide) s.2 status _ _ _ _ _ S H b0 bp0 r12 r13 r14 r15 ra host F post t3 hal hs hdf hcs a3rdi (mem_perm hm (by ac_rfl)) hk

set_option maxRecDepth 8000 in
/-- The search from an entry on. -/
theorem acquire_loop (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled ext))))] {w : World} {T : PoolParts} {d : Nat}
    (lay : PoolLayout w T) (out : LibsPool w T (Headers (Helpers (Put (Pooled ext)))) d) (lim : Limits w ext d)
    (k : BitVec 32) (v p : BitVec 64) (a b : List Slot) (s : Slot) (hv : v = p ∨ v = 0#64) (hp : p ≠ 0#64) (hl : (a ++ s :: b).length ≤ 8) (hg : ∀ x ∈ (a ++ s :: b), GoodSlot x)
    (S H b0 bp0 r12 r13 r14 r15 : BitVec 64) (ra : Int64) (host : List UInt8) (F : Mem 64 → Prop) (post : MachineState → Prop) (h0 : 0 ∈ host) (t : MachineData)
    (hal : S.toNat % 16 = 0) (hs : t.regs.rsp.toBitVec = S) (hdf : t.df = false) (hcs : CS t (.ofNat 64 a.length) (p + .ofNat 64 (264 * a.length)) H p (.ofNat 64 (a ++ s :: b).length) r15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (w.lib ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Entries w p ((a ++ s :: b).flatMap slotBytes) (a ++ s :: b).length ⋆ (Idles T (a ++ s :: b) ⋆ (Lost))))))))))))))))
    (hk : PoolReturns w T d S H b0 bp0 r12 r13 r14 r15 ra host F post) :
    Runs (Headers (Helpers (Put (Pooled ext)))) t (pcAt (Headers (Helpers (Put (Pooled ext)))) 1185) post := by
  have ga : ∀ x ∈ a, GoodSlot x := fun x hx => hg x (List.mem_append_left _ hx)
  have gs : GoodSlot s := hg s (List.mem_append_right _ (List.mem_cons_self ..))
  have gb : ∀ x ∈ b, GoodSlot x := fun x hx => hg x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
  have hi : a.length < 8 := by rw [List.length_append, List.length_cons] at hl; omega
  replace hm : _ =⋆ (Entries w p ((a ++ s :: b).flatMap slotBytes) (a ++ s :: b).length) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (w.lib ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Idles T (a ++ s :: b) ⋆ (Lost))))))))))))))) := mem_perm hm (by ac_rfl)
  rw [show Entries w p ((a ++ s :: b).flatMap slotBytes) (a ++ s :: b).length = Eq (((a ++ s :: b).flatMap slotBytes).At p) ⋆ (Owned (264 * (8 - (a ++ s :: b).length)) (p + .ofNat 64 (264 * (a ++ s :: b).length)) ⋆ (Half (.ofNat 32 (a ++ s :: b).length) (p + 0x840#64) ⋆ (Owned 4 (p + 0x844#64) ⋆ (w.Alloc p 0x848)))) from rfl] at hm
  replace hm := mem_perm (Q := Eq (((a ++ s :: b).flatMap slotBytes).At p) ⋆ (Owned (264 * (8 - (a ++ s :: b).length)) (p + .ofNat 64 (264 * (a ++ s :: b).length)) ⋆ (Half (.ofNat 32 (a ++ s :: b).length) (p + 0x840#64) ⋆ (Owned 4 (p + 0x844#64) ⋆ (w.Alloc p 0x848 ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (w.lib ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Idles T (a ++ s :: b) ⋆ (Lost)))))))))))))))))))) hm (by ac_rfl)
  replace hm : _ =⋆ (Eq (((a ++ s :: b).flatMap slotBytes).At p)) ⋆ (Owned (264 * (8 - (a ++ s :: b).length)) (p + .ofNat 64 (264 * (a ++ s :: b).length)) ⋆ (Half (.ofNat 32 (a ++ s :: b).length) (p + 0x840#64) ⋆ (Owned 4 (p + 0x844#64) ⋆ (w.Alloc p 0x848 ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (w.lib ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Idles T (a ++ s :: b) ⋆ (Lost))))))))))))))))))) := mem_perm hm (by ac_rfl)
  rw [entry_split a b s ga gs hl gb p] at hm
  replace hm := mem_perm (Q := Eq ((a.flatMap slotBytes).At p) ⋆ (Eq (s.1.At (p + .ofNat 64 (264 * a.length))) ⋆ (Word s.2 (p + .ofNat 64 (264 * a.length) + 0x100#64) ⋆ (Eq ((b.flatMap slotBytes).At (p + .ofNat 64 (264 * a.length) + 0x100#64 + 8#64)) ⋆ (Owned (264 * (8 - (a ++ s :: b).length)) (p + .ofNat 64 (264 * (a ++ s :: b).length)) ⋆ (Half (.ofNat 32 (a ++ s :: b).length) (p + 0x840#64) ⋆ (Owned 4 (p + 0x844#64) ⋆ (w.Alloc p 0x848 ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (w.lib ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Idles T (a ++ s :: b) ⋆ (Lost))))))))))))))))))))))) hm (by ac_rfl)
  refine ac_1185 ext t S (.ofNat 64 a.length) (p + .ofNat 64 (264 * a.length)) H p (.ofNat 64 (a ++ s :: b).length) r15 (Eq ((a.flatMap slotBytes).At p) ⋆ (Eq (s.1.At (p + .ofNat 64 (264 * a.length))) ⋆ (Word s.2 (p + .ofNat 64 (264 * a.length) + 0x100#64) ⋆ (Eq ((b.flatMap slotBytes).At (p + .ofNat 64 (264 * a.length) + 0x100#64 + 8#64)) ⋆ (Owned (264 * (8 - (a ++ s :: b).length)) (p + .ofNat 64 (264 * (a ++ s :: b).length)) ⋆ (Half (.ofNat 32 (a ++ s :: b).length) (p + 0x840#64) ⋆ (Owned 4 (p + 0x844#64) ⋆ (w.Alloc p 0x848 ⋆ (Reserve d (S - 8#64) ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (w.lib ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Idles T (a ++ s :: b) ⋆ (Lost)))))))))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t1 hcs hdu hs a1rax a1rdi a1rsi a1rdx a1rcx a1r8 a1r9 hm
  replace hdf := hdu.trans hdf
  replace hm := mem_perm (Q := Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1189).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((Eq (s.1.At (p + .ofNat 64 (264 * a.length))) ⋆ (Eq (host.At H))) ⋆ (w.lib ⋆ (Eq ((a.flatMap slotBytes).At p) ⋆ (Word s.2 (p + .ofNat 64 (264 * a.length) + 0x100#64) ⋆ (Eq ((b.flatMap slotBytes).At (p + .ofNat 64 (264 * a.length) + 0x100#64 + 8#64)) ⋆ (Owned (264 * (8 - (a ++ s :: b).length)) (p + .ofNat 64 (264 * (a ++ s :: b).length)) ⋆ (Half (.ofNat 32 (a ++ s :: b).length) (p + 0x840#64) ⋆ (Owned 4 (p + 0x844#64) ⋆ (w.Alloc p 0x848 ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Idles T (a ++ s :: b) ⋆ (Lost)))))))))))))))))))))) hm (by ac_rfl)
  refine call_at (P := Eq (s.1.At (p + .ofNat 64 (264 * a.length))) ⋆ (Eq (host.At H))) (R := Eq ((a.flatMap slotBytes).At p) ⋆ (Word s.2 (p + .ofNat 64 (264 * a.length) + 0x100#64) ⋆ (Eq ((b.flatMap slotBytes).At (p + .ofNat 64 (264 * a.length) + 0x100#64 + 8#64)) ⋆ (Owned (264 * (8 - (a ++ s :: b).length)) (p + .ofNat 64 (264 * (a ++ s :: b).length)) ⋆ (Half (.ofNat 32 (a ++ s :: b).length) (p + 0x840#64) ⋆ (Owned 4 (p + 0x844#64) ⋆ (w.Alloc p 0x848 ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Idles T (a ++ s :: b) ⋆ (Lost)))))))))))))))))) (out.strcmp s.1 host gs.2.1 h0) S (S - 8#64) rfl hal hs hdf (by rw [a1rdi, a1rsi]) hm ?_
  intro t2 Q hQ hsv hdf hs hm
  replace hcs := hcs.saved hsv
  clear hsv
  rw [a1rdi, a1rsi] at hQ
  rw [hQ] at hm
  replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Eq ((a.flatMap slotBytes).At p) ⋆ (Word s.2 (p + .ofNat 64 (264 * a.length) + 0x100#64) ⋆ (Eq ((b.flatMap slotBytes).At (p + .ofNat 64 (264 * a.length) + 0x100#64 + 8#64)) ⋆ (Owned (264 * (8 - (a ++ s :: b).length)) (p + .ofNat 64 (264 * (a ++ s :: b).length)) ⋆ (Half (.ofNat 32 (a ++ s :: b).length) (p + 0x840#64) ⋆ (Owned 4 (p + 0x844#64) ⋆ (w.Alloc p 0x848 ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Idles T (a ++ s :: b) ⋆ (Lost ⋆ (Eq (s.1.At (p + .ofNat 64 (264 * a.length))) ⋆ (Eq (host.At H)))))))))))))))))))))))) hm (by ac_rfl)
  replace hm : _ =⋆ (Eq ((a.flatMap slotBytes).At p) ⋆ (Eq (s.1.At (p + .ofNat 64 (264 * a.length))) ⋆ (Word s.2 (p + .ofNat 64 (264 * a.length) + 0x100#64) ⋆ (Eq ((b.flatMap slotBytes).At (p + .ofNat 64 (264 * a.length) + 0x100#64 + 8#64)))))) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Owned (264 * (8 - (a ++ s :: b).length)) (p + .ofNat 64 (264 * (a ++ s :: b).length)) ⋆ (Half (.ofNat 32 (a ++ s :: b).length) (p + 0x840#64) ⋆ (Owned 4 (p + 0x844#64) ⋆ (w.Alloc p 0x848 ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Idles T (a ++ s :: b) ⋆ (Lost ⋆ (Eq (host.At H)))))))))))))))))))) := mem_perm hm (by ac_rfl)
  rw [← entry_split a b s ga gs hl gb p] at hm
  replace hm := mem_perm (Q := Eq (((a ++ s :: b).flatMap slotBytes).At p) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Owned (264 * (8 - (a ++ s :: b).length)) (p + .ofNat 64 (264 * (a ++ s :: b).length)) ⋆ (Half (.ofNat 32 (a ++ s :: b).length) (p + 0x840#64) ⋆ (Owned 4 (p + 0x844#64) ⋆ (w.Alloc p 0x848 ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Idles T (a ++ s :: b) ⋆ (Lost ⋆ (Eq (host.At H))))))))))))))))))))) hm (by ac_rfl)
  replace hm : _ =⋆ (Eq (((a ++ s :: b).flatMap slotBytes).At p) ⋆ (Owned (264 * (8 - (a ++ s :: b).length)) (p + .ofNat 64 (264 * (a ++ s :: b).length)) ⋆ (Half (.ofNat 32 (a ++ s :: b).length) (p + 0x840#64) ⋆ (Owned 4 (p + 0x844#64) ⋆ (w.Alloc p 0x848))))) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Idles T (a ++ s :: b) ⋆ (Lost ⋆ (Eq (host.At H)))))))))))))))) := mem_perm hm (by ac_rfl)
  rw [show (Eq (((a ++ s :: b).flatMap slotBytes).At p) ⋆ (Owned (264 * (8 - (a ++ s :: b).length)) (p + .ofNat 64 (264 * (a ++ s :: b).length)) ⋆ (Half (.ofNat 32 (a ++ s :: b).length) (p + 0x840#64) ⋆ (Owned 4 (p + 0x844#64) ⋆ (w.Alloc p 0x848))))) = Entries w p ((a ++ s :: b).flatMap slotBytes) (a ++ s :: b).length from rfl] at hm
  replace hm := mem_perm (Q := Entries w p ((a ++ s :: b).flatMap slotBytes) (a ++ s :: b).length ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Idles T (a ++ s :: b) ⋆ (Lost ⋆ (Eq (host.At H))))))))))))))))) hm (by ac_rfl)
  replace hm := mem_perm (Q := Entries w p ((a ++ s :: b).flatMap slotBytes) (a ++ s :: b).length ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Idles T (a ++ s :: b) ⋆ (Lost ⋆ (Eq (host.At H))))))))))))))))) hm (by ac_rfl)
  refine ac_1189 ext t2 S (.ofNat 64 a.length) (p + .ofNat 64 (264 * a.length)) H p (.ofNat 64 (a ++ s :: b).length) r15 (Entries w p ((a ++ s :: b).flatMap slotBytes) (a ++ s :: b).length ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Idles T (a ++ s :: b) ⋆ (Lost ⋆ (Eq (host.At H))))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t3 hcs hdu hs a3rax a3rdi a3rsi a3rdx a3rcx a3r8 a3r9 hm
  replace hdf := hdu.trans hdf
  split
  all_goals rename_i hc
  · skip
    exact acquire_found ext lay out lim k v p _ _ a b s hv hp hl hg S H b0 bp0 r12 r13 r14 r15 ra host F post h0 t3 hal hs hdf hcs (mem_perm hm (by ac_rfl)) hk
  have hin : a.length < (a ++ s :: b).length := by rw [List.length_append, List.length_cons]; omega
  refine ac_1191 ext t3 S (.ofNat 64 a.length) (p + .ofNat 64 (264 * a.length)) H p (.ofNat 64 (a ++ s :: b).length) r15 a.length (a ++ s :: b).length hin hl rfl rfl (Entries w p ((a ++ s :: b).flatMap slotBytes) (a ++ s :: b).length ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Idles T (a ++ s :: b) ⋆ (Lost ⋆ (Eq (host.At H))))))))))))))))) _ hs hcs hm ?_
  intro t4 hcs hdu hs hmu
  rw [← hmu] at hm
  replace hdf := hdu.trans hdf
  split
  all_goals rename_i hc2
  · skip
    exact acquire_add ext lay out lim k v p _ _ _ (a ++ s :: b) hv hp hl hg S H b0 bp0 r12 r13 r14 r15 ra host F post h0 t4 hal hs hdf hcs (mem_perm hm (by ac_rfl)) hk
  · cases b with
    | nil => exact absurd (by rw [List.length_append, List.length_singleton]) hc2
    | cons s1 b =>
      have e : a ++ s :: s1 :: b = (a ++ [s]) ++ s1 :: b := by rw [List.append_assoc]; rfl
      have e2 : p + .ofNat 64 (264 * a.length) + 0x108#64 = p + .ofNat 64 (264 * (a ++ [s]).length) := by
        rw [List.length_append, List.length_singleton, Nat.mul_succ, BitVec.ofNat_add, ← BitVec.add_assoc]
      rw [e2, show a.length + 1 = (a ++ [s]).length from by rw [List.length_append]; rfl] at hcs
      rw [e] at hl hg hm hcs
      exact acquire_loop ext lay out lim k v p (a ++ [s]) b s1 hv hp hl hg S H b0 bp0 r12 r13 r14 r15 ra host F post h0 t4 hal hs hdf hcs (mem_perm hm (by ac_rfl)) hk
termination_by b.length

set_option maxRecDepth 8000 in
/-- The thread has a table at `p`. -/
theorem acquire_table (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled ext))))] {w : World} {T : PoolParts} {d : Nat}
    (lay : PoolLayout w T) (out : LibsPool w T (Headers (Helpers (Put (Pooled ext)))) d) (lim : Limits w ext d)
    (k : BitVec 32) (v p b xbp x14 : BitVec 64) (ss : List Slot) (hv : v = p ∨ v = 0#64) (hp : p ≠ 0#64) (hl : ss.length ≤ 8) (hg : ∀ x ∈ ss, GoodSlot x)
    (S H b0 bp0 r12 r13 r14 r15 : BitVec 64) (ra : Int64) (host : List UInt8) (F : Mem 64 → Prop) (post : MachineState → Prop) (h0 : 0 ∈ host) (t : MachineData)
    (hal : S.toNat % 16 = 0) (hs : t.regs.rsp.toBitVec = S) (hdf : t.df = false) (hcs : CS t b xbp H p x14 r15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (w.lib ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Entries w p (ss.flatMap slotBytes) ss.length ⋆ (Idles T ss ⋆ (Lost))))))))))))))))
    (hk : PoolReturns w T d S H b0 bp0 r12 r13 r14 r15 ra host F post) :
    Runs (Headers (Helpers (Put (Pooled ext)))) t (pcAt (Headers (Helpers (Put (Pooled ext)))) 1179) post := by
  replace hm : _ =⋆ (Entries w p (ss.flatMap slotBytes) ss.length) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (w.lib ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Idles T ss ⋆ (Lost))))))))))))))) := mem_perm hm (by ac_rfl)
  rw [show Entries w p (ss.flatMap slotBytes) ss.length = Eq ((ss.flatMap slotBytes).At p) ⋆ (Owned (264 * (8 - ss.length)) (p + .ofNat 64 (264 * ss.length)) ⋆ (Half (.ofNat 32 ss.length) (p + 0x840#64) ⋆ (Owned 4 (p + 0x844#64) ⋆ (w.Alloc p 0x848)))) from rfl] at hm
  replace hm := mem_perm (Q := Eq ((ss.flatMap slotBytes).At p) ⋆ (Owned (264 * (8 - ss.length)) (p + .ofNat 64 (264 * ss.length)) ⋆ (Half (.ofNat 32 ss.length) (p + 0x840#64) ⋆ (Owned 4 (p + 0x844#64) ⋆ (w.Alloc p 0x848 ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (w.lib ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Idles T ss ⋆ (Lost)))))))))))))))))))) hm (by ac_rfl)
  refine ac_1179 ext t S b xbp H p x14 r15 ss.length hl (Eq ((ss.flatMap slotBytes).At p) ⋆ (Owned (264 * (8 - ss.length)) (p + .ofNat 64 (264 * ss.length)) ⋆ (Owned 4 (p + 0x844#64) ⋆ (w.Alloc p 0x848 ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (w.lib ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Idles T ss ⋆ (Lost))))))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t1 hcs hdu hs hmu
  rw [← hmu] at hm
  replace hdf := hdu.trans hdf
  replace hm : _ =⋆ (Eq ((ss.flatMap slotBytes).At p) ⋆ (Owned (264 * (8 - ss.length)) (p + .ofNat 64 (264 * ss.length)) ⋆ (Half (.ofNat 32 ss.length) (p + 0x840#64) ⋆ (Owned 4 (p + 0x844#64) ⋆ (w.Alloc p 0x848))))) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (w.lib ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Idles T ss ⋆ (Lost))))))))))))))) := mem_perm hm (by ac_rfl)
  rw [show (Eq ((ss.flatMap slotBytes).At p) ⋆ (Owned (264 * (8 - ss.length)) (p + .ofNat 64 (264 * ss.length)) ⋆ (Half (.ofNat 32 ss.length) (p + 0x840#64) ⋆ (Owned 4 (p + 0x844#64) ⋆ (w.Alloc p 0x848))))) = Entries w p (ss.flatMap slotBytes) ss.length from rfl] at hm
  replace hm := mem_perm (Q := Entries w p (ss.flatMap slotBytes) ss.length ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (w.lib ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Idles T ss ⋆ (Lost)))))))))))))))) hm (by ac_rfl)
  split
  all_goals rename_i hn
  · skip
    exact acquire_add ext lay out lim k v p _ _ _ ss hv hp hl hg S H b0 bp0 r12 r13 r14 r15 ra host F post h0 t1 hal hs hdf hcs (mem_perm hm (by ac_rfl)) hk
  refine ac_1183 ext t1 S b xbp H p (.ofNat 64 ss.length) r15 (Entries w p (ss.flatMap slotBytes) ss.length ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (w.lib ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Idles T ss ⋆ (Lost)))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t2 hcs hdu hs a2rax a2rdi a2rsi a2rdx a2rcx a2r8 a2r9 hm
  replace hdf := hdu.trans hdf
  replace hm := mem_perm (Q := Entries w p (ss.flatMap slotBytes) ss.length ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (w.lib ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Idles T ss ⋆ (Lost)))))))))))))))) hm (by ac_rfl)
  cases ss with
  | nil => exact absurd rfl hn
  | cons s ss =>
    rw [show CS t2 (0x0#64) p H p _ r15 = CS t2 (.ofNat 64 ([] : List Slot).length) (p + .ofNat 64 (264 * ([] : List Slot).length)) H p _ r15 from by rw [show BitVec.ofNat 64 (264 * ([] : List Slot).length) = 0#64 from rfl, BitVec.add_zero]; rfl] at hcs
    exact acquire_loop ext lay out lim k v p [] ss s hv hp hl hg S H b0 bp0 r12 r13 r14 r15 ra host F post h0 t2 hal hs hdf hcs (mem_perm hm (by ac_rfl)) hk

set_option maxRecDepth 8000 in
/-- The thread has no table yet. -/
theorem acquire_new (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled ext))))] {w : World} {T : PoolParts} {d : Nat}
    (lay : PoolLayout w T) (out : LibsPool w T (Headers (Helpers (Put (Pooled ext)))) d) (lim : Limits w ext d)
    (k : BitVec 32) (b xbp x13 x14 : BitVec 64) (lits : PoolLiterals T ext)
    (S H b0 bp0 r12 r13 r14 r15 : BitVec 64) (ra : Int64) (host : List UInt8) (F : Mem 64 → Prop) (post : MachineState → Prop) (h0 : 0 ∈ host) (t : MachineData)
    (hal : S.toNat % 16 = 0) (hs : t.regs.rsp.toBitVec = S) (hdf : t.df = false) (hcs : CS t b xbp H x13 x14 r15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (w.lib ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k 0#64 ⋆ (Lost))))))))))))))
    (hk : PoolReturns w T d S H b0 bp0 r12 r13 r14 r15 ra host F post) :
    Runs (Headers (Helpers (Put (Pooled ext)))) t (pcAt (Headers (Helpers (Put (Pooled ext)))) 1219) post := by
  refine ac_1219 ext t S b xbp H x13 x14 r15 (Reserve d (S - 8#64) ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (w.lib ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k 0#64 ⋆ (Lost))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t1 hcs hdu hs a1rax a1rdi a1rsi a1rdx a1rcx a1r8 a1r9 hm
  replace hdf := hdu.trans hdf
  replace hm := mem_perm (Q := Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1223).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((emp) ⋆ (w.lib ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k 0#64 ⋆ (Lost))))))))))))))) hm (by rw [emp_sep]; try ac_rfl)
  refine call_at (P := emp) (R := Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k 0#64 ⋆ (Lost))))))))))) (out.calloc) S (S - 8#64) rfl hal hs hdf (⟨a1rdi, a1rsi, rfl⟩) hm ?_
  intro t2 Q hQ hsv hdf hs hm
  replace hcs := hcs.saved hsv
  clear hsv
  rcases hQ with ⟨hr, hQ⟩ | ⟨hr, hQ⟩
  · skip
    rw [hQ] at hm
    rw [emp_sep] at hm
    replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k 0#64 ⋆ (Lost)))))))))))))) hm (by ac_rfl)
    refine ac_1223 ext t2 S b xbp H x13 x14 r15 (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k 0#64 ⋆ (Lost)))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
    intro t3 hcs hdu hs a3rax a3rdi a3rsi a3rdx a3rcx a3r8 a3r9 hm
    replace hdf := hdu.trans hdf
    split
    all_goals rename_i hc
    rotate_left
    · exact absurd hr hc
    refine ac_1230 ext t3 S b xbp H t2.regs.rax.toBitVec x14 r15 (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k 0#64 ⋆ (Lost))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
    intro t4 hcs hdu hs a4rax a4rdi a4rsi a4rdx a4rcx a4r8 a4r9 hm
    replace hdf := hdu.trans hdf
    rw [a3rax] at a4rax
    replace hm := mem_perm (Q := Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1232).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((emp) ⋆ (w.lib ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k 0#64 ⋆ (Lost))))))))))))))) hm (by rw [emp_sep]; try ac_rfl)
    refine call_at (P := emp) (R := Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k 0#64 ⋆ (Lost))))))))))) (out.init) S (S - 8#64) rfl hal hs hdf (rfl) hm ?_
    intro t5 Q hQ hsv hdf hs hm
    replace hcs := hcs.saved hsv
    clear hsv
    rcases hQ with ⟨hr, hfails, hQ⟩ | ⟨hr, status, hQ⟩
    · skip
      rw [hQ] at hm
      rw [emp_sep] at hm
      replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k 0#64 ⋆ (Lost)))))))))))))) hm (by ac_rfl)
      refine ac_1232 ext t5 S b xbp H t2.regs.rax.toBitVec x14 r15 (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k 0#64 ⋆ (Lost))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
      intro t6 hcs hdu hs a6rax a6rdi a6rsi a6rdx a6rcx a6r8 a6r9 hm
      replace hdf := hdu.trans hdf
      rw [hr] at a6rdi
      replace hm := mem_perm (Q := Keyed T k ⋆ (T.Key k 0#64 ⋆ (Lost ⋆ (Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1234).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F)))))))))))))) hm (by ac_rfl)
      replace hm := mem_perm (Q := (Keyed T k ⋆ (T.Key k 0#64 ⋆ (Lost))) ⋆ (Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1234).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F)))))))))))) hm (by ac_rfl)
      replace hm := lend_null w T hfails (sep_mono (fun _ hx => pool_none w T k hx) (fun _ h => h) hm)
      exact acquire_limits ext lay lim 1234 (by decide) 0#64 0#64 _ _ _ _ _ S H b0 bp0 r12 r13 r14 r15 ra host F post t6 hal hs hdf hcs a6rdi (mem_perm hm (by ac_rfl)) hk
    · skip
      obtain ⟨h, hh⟩ : ∃ h, h = t5.regs.rax.toBitVec := ⟨_, rfl⟩
      rw [← hh] at hr hQ
      rw [hQ] at hm
      replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k 0#64 ⋆ (Lost ⋆ (T.Curl h {} status))))))))))))))) hm (by ac_rfl)
      refine ac_1232 ext t5 S b xbp H t2.regs.rax.toBitVec x14 r15 (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k 0#64 ⋆ (Lost ⋆ (T.Curl h {} status)))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
      intro t7 hcs hdu hs a7rax a7rdi a7rsi a7rdx a7rcx a7r8 a7r9 hm
      replace hdf := hdu.trans hdf
      rw [hh.symm] at a7rax
      rw [hh.symm] at a7rdi
      replace hm := lend_loose w T k h status hr (R := Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1234).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F))))))))))) (mem_perm hm (by ac_rfl))
      exact acquire_limits ext lay lim 1234 (by decide) h status _ _ _ _ _ S H b0 bp0 r12 r13 r14 r15 ra host F post t7 hal hs hdf hcs a7rdi (mem_perm hm (by ac_rfl)) hk
  · skip
    obtain ⟨p, hh⟩ : ∃ p, p = t2.regs.rax.toBitVec := ⟨_, rfl⟩
    rw [← hh] at hr hQ
    rw [hQ] at hm
    replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k 0#64 ⋆ (Lost ⋆ (Eq ((List.replicate 0x848 0).At p) ⋆ (w.Alloc p 0x848)))))))))))))))) hm (by ac_rfl)
    refine ac_1223 ext t2 S b xbp H x13 x14 r15 (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k 0#64 ⋆ (Lost ⋆ (Eq ((List.replicate 0x848 0).At p) ⋆ (w.Alloc p 0x848)))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
    intro t8 hcs hdu hs a8rax a8rdi a8rsi a8rdx a8rcx a8r8 a8r9 hm
    replace hdf := hdu.trans hdf
    rw [hh.symm] at a8rax
    rw [hh.symm] at hcs
    split
    all_goals rename_i hc
    · exact absurd (hh.trans hc) hr
    replace hm := mem_perm (Q := Eq ((List.replicate 0x848 0).At p) ⋆ (w.Alloc p 0x848 ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k 0#64 ⋆ (Lost)))))))))))))))) hm (by ac_rfl)
    replace hm : t8.dmem =⋆ Entries w p [] 0 ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k 0#64 ⋆ (Lost)))))))))))))) := sep_mono (fun _ hx => empty_pool w p hx) (fun _ h => h) (mem_perm (Q := (Eq ((List.replicate 0x848 0).At p) ⋆ w.Alloc p 0x848) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k 0#64 ⋆ (Lost))))))))))))))) hm (by ac_rfl))
    replace hm : _ =⋆ (Keyed T k) ⋆ (Entries w p [] 0 ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (T.Key k 0#64 ⋆ (Lost)))))))))))))) := mem_perm hm (by ac_rfl)
    rw [Keyed] at hm
    replace hm := mem_perm (Q := T.Once true ⋆ (Half 1#32 T.okVar ⋆ (Half k T.keyVar ⋆ (Entries w p [] 0 ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (T.Key k 0#64 ⋆ (Lost))))))))))))))))) hm (by ac_rfl)
    refine ac_1226 ext t8 S b xbp H p x14 r15 k (T.Once true ⋆ (Half 1#32 T.okVar ⋆ (Entries w p [] 0 ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (T.Key k 0#64 ⋆ (Lost))))))))))))))) _ _ lits.key_again hs hcs (mem_perm hm (by ac_rfl)) ?_
    intro t9 hcs hdu hs a9rax a9rdi a9rsi a9rdx a9rcx a9r8 a9r9 hm
    replace hdf := hdu.trans hdf
    rw [a8rax] at a9rax
    rw [a8rax] at a9rsi
    replace hm : _ =⋆ (T.Once true ⋆ (Half 1#32 T.okVar ⋆ (Half k T.keyVar))) ⋆ (Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1229).toBitVec) (S - 8#64) ⋆ (Entries w p [] 0 ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (T.Key k 0#64 ⋆ (Lost)))))))))))))) := mem_perm hm (by ac_rfl)
    rw [show (T.Once true ⋆ (Half 1#32 T.okVar ⋆ (Half k T.keyVar))) = Keyed T k from rfl] at hm
    replace hm := mem_perm (Q := Keyed T k ⋆ (Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1229).toBitVec) (S - 8#64) ⋆ (Entries w p [] 0 ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (T.Key k 0#64 ⋆ (Lost))))))))))))))) hm (by ac_rfl)
    replace hm := mem_perm (Q := Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1229).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((T.Key k 0#64) ⋆ (w.lib ⋆ (Keyed T k ⋆ (Entries w p [] 0 ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (Lost))))))))))))))) hm (by ac_rfl)
    refine call_at (P := T.Key k 0#64) (R := Keyed T k ⋆ (Entries w p [] 0 ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (Lost))))))))))) (out.setspecific k 0#64) S (S - 8#64) rfl hal hs hdf (⟨by rw [a9rdi, BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq], rfl⟩) hm ?_
    intro t10 Q hQ hsv hdf hs hm
    replace hcs := hcs.saved hsv
    clear hsv
    obtain ⟨v, hv, hQ⟩ := hQ
    rw [a9rsi] at hv
    rw [hQ] at hm
    replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Keyed T k ⋆ (Entries w p [] 0 ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (Lost ⋆ (T.Key k v))))))))))))))) hm (by ac_rfl)
    refine ac_1229 ext t10 S b xbp H p x14 r15 (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Keyed T k ⋆ (Entries w p [] 0 ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (Lost ⋆ (T.Key k v))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
    intro t11 hcs hdu hs a11rax a11rdi a11rsi a11rdx a11rcx a11r8 a11r9 hm
    replace hdf := hdu.trans hdf
    exact acquire_table ext lay out lim k v p _ _ _ [] hv.symm hr (by decide) (by simp) S H b0 bp0 r12 r13 r14 r15 ra host F post h0 t11 hal hs hdf hcs (by
      rw [show Idles T [] = emp from rfl, emp_sep]
      exact mem_perm hm (by ac_rfl)) hk

set_option maxRecDepth 8000 in
/-- Once the key exists. -/
theorem acquire_known (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled ext))))] {w : World} {T : PoolParts} {d : Nat}
    (lay : PoolLayout w T) (out : LibsPool w T (Headers (Helpers (Put (Pooled ext)))) d) (lim : Limits w ext d)
    (k : BitVec 32) (p b xbp x13 x14 : BitVec 64) (ss : List Slot) (lits : PoolLiterals T ext) (hl : ss.length ≤ 8) (hg : ∀ x ∈ ss, GoodSlot x)
    (S H b0 bp0 r12 r13 r14 r15 : BitVec 64) (ra : Int64) (host : List UInt8) (F : Mem 64 → Prop) (post : MachineState → Prop) (h0 : 0 ∈ host) (t : MachineData)
    (hal : S.toNat % 16 = 0) (hs : t.regs.rsp.toBitVec = S) (hdf : t.df = false) (hcs : CS t b xbp H x13 x14 r15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (w.lib ⋆ (F ⋆ (Keyed T k ⋆ (T.Key k p ⋆ (Table w p ss ⋆ (Idles T ss ⋆ (Lost))))))))))))))))
    (hk : PoolReturns w T d S H b0 bp0 r12 r13 r14 r15 ra host F post) :
    Runs (Headers (Helpers (Put (Pooled ext)))) t (pcAt (Headers (Helpers (Put (Pooled ext)))) 1174) post := by
  replace hm : _ =⋆ (Keyed T k) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (w.lib ⋆ (F ⋆ (T.Key k p ⋆ (Table w p ss ⋆ (Idles T ss ⋆ (Lost))))))))))))))) := mem_perm hm (by ac_rfl)
  rw [Keyed] at hm
  replace hm := mem_perm (Q := T.Once true ⋆ (Half 1#32 T.okVar ⋆ (Half k T.keyVar ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (w.lib ⋆ (F ⋆ (T.Key k p ⋆ (Table w p ss ⋆ (Idles T ss ⋆ (Lost)))))))))))))))))) hm (by ac_rfl)
  refine ac_1174 ext t S b xbp H x13 x14 r15 k (T.Once true ⋆ (Half 1#32 T.okVar ⋆ (Reserve d (S - 8#64) ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (w.lib ⋆ (F ⋆ (T.Key k p ⋆ (Table w p ss ⋆ (Idles T ss ⋆ (Lost)))))))))))))))) _ _ lits.key hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t1 hcs hdu hs a1rax a1rdi a1rsi a1rdx a1rcx a1r8 a1r9 hm
  replace hdf := hdu.trans hdf
  replace hm : _ =⋆ (T.Once true ⋆ (Half 1#32 T.okVar ⋆ (Half k T.keyVar))) ⋆ (Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1176).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (w.lib ⋆ (F ⋆ (T.Key k p ⋆ (Table w p ss ⋆ (Idles T ss ⋆ (Lost))))))))))))))) := mem_perm hm (by ac_rfl)
  rw [show (T.Once true ⋆ (Half 1#32 T.okVar ⋆ (Half k T.keyVar))) = Keyed T k from rfl] at hm
  replace hm := mem_perm (Q := Keyed T k ⋆ (Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1176).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (w.lib ⋆ (F ⋆ (T.Key k p ⋆ (Table w p ss ⋆ (Idles T ss ⋆ (Lost)))))))))))))))) hm (by ac_rfl)
  replace hm := mem_perm (Q := Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1176).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((T.Key k p) ⋆ (w.lib ⋆ (Keyed T k ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (Table w p ss ⋆ (Idles T ss ⋆ (Lost)))))))))))))))) hm (by ac_rfl)
  refine call_at (P := T.Key k p) (R := Keyed T k ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (Table w p ss ⋆ (Idles T ss ⋆ (Lost)))))))))))) (out.getspecific k p) S (S - 8#64) rfl hal hs hdf (⟨by rw [a1rdi, BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq], rfl⟩) hm ?_
  intro t2 Q hQ hsv hdf hs hm
  replace hcs := hcs.saved hsv
  clear hsv
  obtain ⟨hr, hQ⟩ := hQ
  rw [hQ] at hm
  replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Keyed T k ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (Table w p ss ⋆ (Idles T ss ⋆ (Lost ⋆ (T.Key k p)))))))))))))))) hm (by ac_rfl)
  refine ac_1176 ext t2 S b xbp H x13 x14 r15 (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Keyed T k ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (Table w p ss ⋆ (Idles T ss ⋆ (Lost ⋆ (T.Key k p)))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t3 hcs hdu hs a3rax a3rdi a3rsi a3rdx a3rcx a3r8 a3r9 hm
  replace hdf := hdu.trans hdf
  rw [hr] at a3rax
  rw [hr] at hcs
  split
  all_goals rename_i hc
  · skip
    replace hm := mem_perm (Q := Table w p ss ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Keyed T k ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (Idles T ss ⋆ (Lost ⋆ (T.Key k p)))))))))))))))) hm (by ac_rfl)
    have hp0 : p = 0#64 := hr.symm.trans hc
    subst hp0
    rw [Table, ite_eq_left rfl] at hm
    obtain ⟨rfl, hm⟩ := sep_fact hm
    rw [emp_sep, show Idles T [] = emp from rfl] at hm
    replace hm := mem_perm (Q := emp ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Keyed T k ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (Lost ⋆ (T.Key k 0#64))))))))))))))) hm (by ac_rfl)
    rw [emp_sep] at hm
    exact acquire_new ext lay out lim k _ _ _ _ lits S H b0 bp0 r12 r13 r14 r15 ra host F post h0 t3 hal hs hdf hcs (mem_perm hm (by ac_rfl)) hk
  · replace hc : p ≠ 0#64 := fun h => hc (hr.trans h)
    rw [table_some hc] at hm
    exact acquire_table ext lay out lim k p p _ _ _ ss (.inl rfl) hc hl hg S H b0 bp0 r12 r13 r14 r15 ra host F post h0 t3 hal hs hdf hcs (mem_perm hm (by ac_rfl)) hk

/-- What `curl_pool_key_init` leaves: a key, or no key and `g_pool_key_ok` saying so. -/
def KeyMade (w : World) (T : PoolParts) (Q : Mem 64 → Prop) : Prop :=
  (∃ k, Q = Half 1#32 T.okVar ⋆ (Half k T.keyVar ⋆ T.Key k 0#64)) ∨ (w.Fails ∧ Q = Half 0#32 T.okVar ⋆ Owned 4 T.keyVar)

set_option maxRecDepth 8000 in
theorem key_init_run (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled ext))))] {w : World} {T : PoolParts} {d : Nat}
    (out : LibsPool w T (Headers (Helpers (Put (Pooled ext)))) d) (lits : PoolLiterals T ext) (S b bp x12 x13 x14 x15 : BitVec 64) (ra : Int64) (R : Mem 64 → Prop) (post : MachineState → Prop)
    (t : MachineData) (hal : S.toNat % 16 = 0) (hs : t.regs.rsp.toBitVec = S + 0x8#64) (hdf : t.df = false) (hcs : CS t b bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve T.createStack (S - 8#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (Owned 4 T.okVar ⋆ (Owned 4 T.keyVar ⋆ (w.lib ⋆ (R))))))))
    (hk : ∀ (s : MachineData) (Q2 : Mem 64 → Prop), KeyMade w T Q2 → CS s b bp x12 x13 x14 x15 → s.df = false → s.regs.rsp.toBitVec = S + 0x10#64 →
      (s.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve T.createStack (S - 8#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x8#64) ⋆ (Q2 ⋆ (w.lib ⋆ (R))))))) → post ⟨s, ra⟩) :
    Runs (Headers (Helpers (Put (Pooled ext)))) t (pcAt (Headers (Helpers (Put (Pooled ext)))) 1302) post := by
  refine ac_1302 ext t S b bp x12 x13 x14 x15 (Owned 8 (S - 8#64) ⋆ (Reserve T.createStack (S - 8#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (Owned 4 T.okVar ⋆ (Owned 4 T.keyVar ⋆ (w.lib ⋆ (R)))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t1 hcs hdu hs a1rax a1rdi a1rsi a1rdx a1rcx a1r8 a1r9 hm
  replace hdf := hdu.trans hdf
  refine ac_1304 ext t1 _ ?_
  intro t2 hcg hdu hs2 a2rax a2rdi a2rdx a2rcx a2r8 a2r9 a2rsi hmu
  replace hdf := hdu.trans hdf
  replace hcs := hcg _ _ _ _ _ _ hcs
  rw [← hmu] at hm
  replace hs := (congrArg UInt64.toBitVec hs2).trans hs
  refine ac_1305 ext t2 _ ?_
  intro t3 hcg hdu hs2 a3rax a3rsi a3rdx a3rcx a3r8 a3r9 a3rdi hmu
  replace hdf := hdu.trans hdf
  replace hcs := hcg _ _ _ _ _ _ hcs
  rw [← hmu] at hm
  replace a3rsi := (congrArg UInt64.toBitVec a3rsi).trans a2rsi
  replace hs := (congrArg UInt64.toBitVec hs2).trans hs
  refine ac_1306 ext t3 S b bp x12 x13 x14 x15 (Reserve T.createStack (S - 8#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (Owned 4 T.okVar ⋆ (Owned 4 T.keyVar ⋆ (w.lib ⋆ (R))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t4 hcs hdu hs a4rax a4rdi a4rsi a4rdx a4rcx a4r8 a4r9 hm
  replace hdf := hdu.trans hdf
  rw [a3rdi] at a4rdi
  rw [a3rsi] at a4rsi
  replace hm := mem_perm (Q := Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1307).toBitVec) (S - 8#64) ⋆ (Reserve T.createStack (S - 8#64) ⋆ ((Owned 4 T.keyVar) ⋆ (w.lib ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (Owned 4 T.okVar ⋆ (R)))))))) hm (by ac_rfl)
  refine call_at (P := Owned 4 T.keyVar) (R := Owned 8 S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (Owned 4 T.okVar ⋆ (R)))) (out.key_create) S (S - 8#64) rfl hal hs hdf (⟨by rw [a4rdi]; exact lits.key_made, by rw [a4rsi]; exact lits.destroy, rfl⟩) hm ?_
  intro t5 Q hQ hsv hdf hs hm
  replace hcs := hcs.saved hsv
  clear hsv
  obtain ⟨v, Q2, hv, hB, hQ⟩ : ∃ v Q2, (if t5.regs.rax.toBitVec.setWidth 32 = 0#32 then 1#32 else 0#32) = v ∧ KeyMade w T (Half v T.okVar ⋆ Q2) ∧ Q = Q2 := by
    rcases hQ with ⟨h, k, hQ⟩ | ⟨h, hfails, hQ⟩
    · exact ⟨_, _, ite_eq_left h, .inl ⟨k, rfl⟩, hQ⟩
    · exact ⟨_, _, ite_eq_right h, .inr ⟨hfails, rfl⟩, hQ⟩
  rw [hQ] at hm
  replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve T.createStack (S - 8#64) ⋆ (w.lib ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (Owned 4 T.okVar ⋆ (R ⋆ (Q2)))))))) hm (by ac_rfl)
  refine ac_1307 ext t5 S b bp x12 x13 x14 x15 ra (Owned 8 (S - 8#64) ⋆ (Reserve T.createStack (S - 8#64) ⋆ (w.lib ⋆ (Owned 8 S ⋆ (R ⋆ (Q2)))))) _ T.okVar lits.ok_set hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro u hcu hdu hsu hm
  rw [hv] at hm
  replace hm := Owned.intro (n := 8) (mem_perm (Q := Word ra.toBitVec (S + 0x8#64) ⋆ (Half v T.okVar ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve T.createStack (S - 8#64) ⋆ (w.lib ⋆ (Owned 8 S ⋆ (R ⋆ (Q2)))))))) hm (by ac_rfl)) (Int.toBytes_length 8 _)
  exact hk u _ hB hcu (hdu.trans hdf) hsu (mem_perm hm (by ac_rfl))

set_option maxRecDepth 20000 in
theorem key_init_entry (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled ext))))] :
    entry (Headers (Helpers (Put (Pooled ext)))) "curl_pool_key_init" = pcAt (Headers (Helpers (Put (Pooled ext)))) 1302 :=
  Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf (by rfl))

/-- **The compiled `curl_pool_key_init`** makes the key of the pool, or records that it could
    not. `pthread_once` runs it. -/
theorem curl_pool_key_init_correct (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled ext))))] (w : World) {T : PoolParts} {d : Nat}
    (out : LibsPool w T (Headers (Helpers (Put (Pooled ext)))) d) (lits : PoolLiterals T ext) :
    FnAt (Headers (Helpers (Put (Pooled ext)))) w.lib (T.createStack + 0x10) (entry (Headers (Helpers (Put (Pooled ext)))) "curl_pool_key_init")
      (fun _ P => P = Owned 4 T.okVar ⋆ Owned 4 T.keyVar) (fun _ _ Q => KeyMade w T Q) := by
  intro t ra P R hP ⟨hal0, hdf, hm⟩
  subst hP
  rw [key_init_entry]
  have hd := out.create_stack
  obtain ⟨S, hT⟩ : ∃ S, S = t.regs.rsp.toBitVec - 0x8#64 := ⟨_, rfl⟩
  have hs : t.regs.rsp.toBitVec = S + 0x8#64 := by rw [hT]; exact (BitVec.sub_add_cancel _ _).symm
  have hal : S.toNat % 16 = 0 := by
    replace hal0 : t.regs.rsp.toBitVec.toNat % 16 = 8 := hal0
    clear hm; bv_omega
  rw [hs, frame1 T.createStack S (by omega), show RetCell ra (S + 0x8#64) = Word ra.toBitVec (S + 0x8#64) from rfl] at hm
  refine key_init_run ext out lits S _ _ _ _ _ _ ra R _ t hal hs hdf ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (mem_perm hm (by ac_rfl)) ?_
  intro s Q2 hB hcs hdf' hsp hm'
  refine ⟨rfl, Q2, hB, ?_, hdf', ?_, ?_⟩
  · show s.regs.rsp.toBitVec = _
    rw [hsp, hs]; exact (BitVec.add_assoc S 0x8#64 8#64).symm
  · obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hcs
    exact ⟨reg_ext g1, reg_ext g2, reg_ext g3, reg_ext g4, reg_ext g5, reg_ext g6⟩
  · rw [hs, frame1 T.createStack S (by omega)]; exact mem_perm hm' (by ac_rfl)

set_option maxRecDepth 8000 in
/-- From the call on. -/
theorem acquire_start (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled ext))))] {w : World} {T : PoolParts} {d : Nat}
    (lay : PoolLayout w T) (out : LibsPool w T (Headers (Helpers (Put (Pooled ext)))) d) (lim : Limits w ext d)
    (lits : PoolLiterals T ext)
    (S H b0 bp0 r12 r13 r14 r15 : BitVec 64) (ra : Int64) (host : List UInt8) (F : Mem 64 → Prop) (post : MachineState → Prop) (h0 : 0 ∈ host) (t : MachineData)
    (hal : S.toNat % 16 = 0) (hs : t.regs.rsp.toBitVec = S + 0x28#64) (hrdi : t.regs.rdi.toBitVec = H) (hdf : t.df = false) (hcs : CS t b0 bp0 r12 r13 r14 r15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (w.lib ⋆ (F ⋆ (PoolMem w T))))))))))))
    (hk : PoolReturns w T d S H b0 bp0 r12 r13 r14 r15 ra host F post) :
    Runs (Headers (Helpers (Put (Pooled ext)))) t (pcAt (Headers (Helpers (Put (Pooled ext)))) 1161) post := by
  refine ac_1161 ext t S b0 bp0 r12 r13 r14 r15 (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (w.lib ⋆ (F ⋆ (PoolMem w T))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t1 hcs hdu hs a1rax a1rdi a1rsi a1rdx a1rcx a1r8 a1r9 hm
  replace hdf := hdu.trans hdf
  rw [hrdi] at a1rdi
  rw [hrdi] at hcs
  refine ac_1168 ext t1 _ ?_
  intro t2 hcg hdu hs2 a2rax a2rdi a2rdx a2rcx a2r8 a2r9 a2rsi hmu
  replace hdf := hdu.trans hdf
  replace hcs := hcg _ _ _ _ _ _ hcs
  rw [← hmu] at hm
  replace a2rdi := (congrArg UInt64.toBitVec a2rdi).trans a1rdi
  replace hs := (congrArg UInt64.toBitVec hs2).trans hs
  refine ac_1169 ext t2 _ ?_
  intro t3 hcg hdu hs2 a3rax a3rsi a3rdx a3rcx a3r8 a3r9 a3rdi hmu
  replace hdf := hdu.trans hdf
  replace hcs := hcg _ _ _ _ _ _ hcs
  rw [← hmu] at hm
  replace a3rsi := (congrArg UInt64.toBitVec a3rsi).trans a2rsi
  replace hs := (congrArg UInt64.toBitVec hs2).trans hs
  replace hm := mem_perm (Q := PoolMem w T ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (w.lib ⋆ (F)))))))))))) hm (by ac_rfl)
  rcases pool_out hm with hm | ⟨hfails, hm⟩ | ⟨k, p, ss, hl, hg, hm⟩
  · skip
    rw [Unset] at hm
    replace hm := mem_perm (Q := T.Once false ⋆ (Owned 4 T.okVar ⋆ (Owned 4 T.keyVar ⋆ (Lost ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (w.lib ⋆ (F))))))))))))))) hm (by ac_rfl)
    refine ac_1170 ext t3 S b0 bp0 H r13 r14 r15 (T.Once false ⋆ (Owned 4 T.okVar ⋆ (Owned 4 T.keyVar ⋆ (Lost ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (w.lib ⋆ (F)))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
    intro t4 hcs hdu hs a4rax a4rdi a4rsi a4rdx a4rcx a4r8 a4r9 hm
    replace hdf := hdu.trans hdf
    rw [a3rdi] at a4rdi
    rw [a3rsi] at a4rsi
    replace hm := mem_perm (Q := Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1171).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((T.Once false ⋆ (Owned 4 T.okVar ⋆ (Owned 4 T.keyVar))) ⋆ (w.lib ⋆ (Lost ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F))))))))))))) hm (by ac_rfl)
    refine call_at (P := T.Once false ⋆ (Owned 4 T.okVar ⋆ (Owned 4 T.keyVar))) (R := Lost ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F))))))))) (out.once_first _ (KeyMade w T) (curl_pool_key_init_correct ext w out lits)) S (S - 8#64) rfl hal hs hdf (⟨by rw [a4rdi]; exact lits.once, by rw [a4rsi]; exact lits.init, rfl⟩) hm ?_
    intro t5 Q hQ hsv hdf hs hm
    replace hcs := hcs.saved hsv
    clear hsv
    obtain ⟨Q1, hB, hQ⟩ := hQ
    rcases hB with ⟨k, rfl⟩ | ⟨hfails, rfl⟩
    · skip
      rw [hQ] at hm
      replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Lost ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (T.Once true ⋆ (Half 1#32 T.okVar ⋆ (Half k T.keyVar ⋆ (T.Key k 0#64)))))))))))))))) hm (by ac_rfl)
      refine ac_1171 ext t5 S b0 bp0 H r13 r14 r15 1#32 (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Lost ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (T.Once true ⋆ (Half k T.keyVar ⋆ (T.Key k 0#64))))))))))))))) _ _ lits.ok hs hcs (mem_perm hm (by ac_rfl)) ?_
      intro t6 hcs hdu hs a6rax a6rdi a6rsi a6rdx a6rcx a6r8 a6r9 hm
      replace hdf := hdu.trans hdf
      split
      all_goals rename_i hc
      · exact absurd hc (by decide)
      · skip
        replace hm : _ =⋆ (T.Once true ⋆ (Half 1#32 T.okVar ⋆ (Half k T.keyVar))) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Lost ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (T.Key k 0#64))))))))))))) := mem_perm hm (by ac_rfl)
        rw [show (T.Once true ⋆ (Half 1#32 T.okVar ⋆ (Half k T.keyVar))) = Keyed T k from rfl] at hm
        replace hm := mem_perm (Q := Keyed T k ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Lost ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (T.Key k 0#64)))))))))))))) hm (by ac_rfl)
        refine acquire_known ext lay out lim k 0#64 _ _ _ _ [] lits (by decide) (by simp) S H b0 bp0 r12 r13 r14 r15 ra host F post h0 t6 hal hs hdf hcs ?_ hk
        rw [table_none, show Idles T [] = emp from rfl, emp_sep, emp_sep]
        exact mem_perm hm (by ac_rfl)
    · skip
      rw [hQ] at hm
      replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Lost ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (T.Once true ⋆ (Half 0#32 T.okVar ⋆ (Owned 4 T.keyVar))))))))))))))) hm (by ac_rfl)
      refine ac_1171 ext t5 S b0 bp0 H r13 r14 r15 0#32 (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Lost ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (T.Once true ⋆ (Owned 4 T.keyVar)))))))))))))) _ _ lits.ok hs hcs (mem_perm hm (by ac_rfl)) ?_
      intro t7 hcs hdu hs a7rax a7rdi a7rsi a7rdx a7rcx a7r8 a7r9 hm
      replace hdf := hdu.trans hdf
      split
      all_goals rename_i hc
      · skip
        replace hm := mem_perm (Q := T.Once true ⋆ (Half 0#32 T.okVar ⋆ (Owned 4 T.keyVar ⋆ (Lost ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F))))))))))))))) hm (by ac_rfl)
        replace hm := mem_perm (Q := (T.Once true ⋆ (Half 0#32 T.okVar ⋆ (Owned 4 T.keyVar ⋆ (Lost)))) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F)))))))))))) hm (by ac_rfl)
        replace hm := lend_null w T hfails (sep_mono (fun _ hx => .inr (.inl ⟨hfails, hx⟩)) (fun _ h => h) hm)
        exact acquire_leave ext 0#64 0#64 _ _ _ _ S H b0 bp0 r12 r13 r14 r15 ra host F post t7 hs hdf hcs (mem_perm hm (by ac_rfl)) hk
      · exact absurd rfl hc
  · skip
    rw [Keyless] at hm
    replace hm := mem_perm (Q := T.Once true ⋆ (Half 0#32 T.okVar ⋆ (Owned 4 T.keyVar ⋆ (Lost ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (w.lib ⋆ (F))))))))))))))) hm (by ac_rfl)
    refine ac_1170 ext t3 S b0 bp0 H r13 r14 r15 (T.Once true ⋆ (Half 0#32 T.okVar ⋆ (Owned 4 T.keyVar ⋆ (Lost ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (w.lib ⋆ (F)))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
    intro t8 hcs hdu hs a8rax a8rdi a8rsi a8rdx a8rcx a8r8 a8r9 hm
    replace hdf := hdu.trans hdf
    rw [a3rdi] at a8rdi
    rw [a3rsi] at a8rsi
    replace hm := mem_perm (Q := Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1171).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((T.Once true) ⋆ (w.lib ⋆ (Half 0#32 T.okVar ⋆ (Owned 4 T.keyVar ⋆ (Lost ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F))))))))))))))) hm (by ac_rfl)
    refine call_at (P := T.Once true) (R := Half 0#32 T.okVar ⋆ (Owned 4 T.keyVar ⋆ (Lost ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F))))))))))) (out.once_again) S (S - 8#64) rfl hal hs hdf (⟨by rw [a8rdi]; exact lits.once, rfl⟩) hm ?_
    intro t9 Q hQ hsv hdf hs hm
    replace hcs := hcs.saved hsv
    clear hsv
    rw [hQ] at hm
    replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Half 0#32 T.okVar ⋆ (Owned 4 T.keyVar ⋆ (Lost ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (T.Once true))))))))))))))) hm (by ac_rfl)
    refine ac_1171 ext t9 S b0 bp0 H r13 r14 r15 0#32 (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Owned 4 T.keyVar ⋆ (Lost ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (T.Once true)))))))))))))) _ _ lits.ok hs hcs (mem_perm hm (by ac_rfl)) ?_
    intro t10 hcs hdu hs a10rax a10rdi a10rsi a10rdx a10rcx a10r8 a10r9 hm
    replace hdf := hdu.trans hdf
    split
    all_goals rename_i hc
    · skip
      replace hm := mem_perm (Q := T.Once true ⋆ (Half 0#32 T.okVar ⋆ (Owned 4 T.keyVar ⋆ (Lost ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F))))))))))))))) hm (by ac_rfl)
      replace hm := mem_perm (Q := (T.Once true ⋆ (Half 0#32 T.okVar ⋆ (Owned 4 T.keyVar ⋆ (Lost)))) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F)))))))))))) hm (by ac_rfl)
      replace hm := lend_null w T hfails (sep_mono (fun _ hx => .inr (.inl ⟨hfails, hx⟩)) (fun _ h => h) hm)
      exact acquire_leave ext 0#64 0#64 _ _ _ _ S H b0 bp0 r12 r13 r14 r15 ra host F post t10 hs hdf hcs (mem_perm hm (by ac_rfl)) hk
    · exact absurd rfl hc
  · skip
    rw [PoolAt, Keyed] at hm
    replace hm := mem_perm (Q := T.Once true ⋆ (Half 1#32 T.okVar ⋆ (Half k T.keyVar ⋆ (T.Key k p ⋆ (Table w p ss ⋆ (Idles T ss ⋆ (Lost ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (w.lib ⋆ (F)))))))))))))))))) hm (by ac_rfl)
    refine ac_1170 ext t3 S b0 bp0 H r13 r14 r15 (T.Once true ⋆ (Half 1#32 T.okVar ⋆ (Half k T.keyVar ⋆ (T.Key k p ⋆ (Table w p ss ⋆ (Idles T ss ⋆ (Lost ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (w.lib ⋆ (F))))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
    intro t11 hcs hdu hs a11rax a11rdi a11rsi a11rdx a11rcx a11r8 a11r9 hm
    replace hdf := hdu.trans hdf
    rw [a3rdi] at a11rdi
    rw [a3rsi] at a11rsi
    replace hm := mem_perm (Q := Word ((pcAt (Headers (Helpers (Put (Pooled ext)))) 1171).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((T.Once true) ⋆ (w.lib ⋆ (Half 1#32 T.okVar ⋆ (Half k T.keyVar ⋆ (T.Key k p ⋆ (Table w p ss ⋆ (Idles T ss ⋆ (Lost ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F)))))))))))))))))) hm (by ac_rfl)
    refine call_at (P := T.Once true) (R := Half 1#32 T.okVar ⋆ (Half k T.keyVar ⋆ (T.Key k p ⋆ (Table w p ss ⋆ (Idles T ss ⋆ (Lost ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F)))))))))))))) (out.once_again) S (S - 8#64) rfl hal hs hdf (⟨by rw [a11rdi]; exact lits.once, rfl⟩) hm ?_
    intro t12 Q hQ hsv hdf hs hm
    replace hcs := hcs.saved hsv
    clear hsv
    rw [hQ] at hm
    replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Half 1#32 T.okVar ⋆ (Half k T.keyVar ⋆ (T.Key k p ⋆ (Table w p ss ⋆ (Idles T ss ⋆ (Lost ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (T.Once true)))))))))))))))))) hm (by ac_rfl)
    refine ac_1171 ext t12 S b0 bp0 H r13 r14 r15 1#32 (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Half k T.keyVar ⋆ (T.Key k p ⋆ (Table w p ss ⋆ (Idles T ss ⋆ (Lost ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F ⋆ (T.Once true))))))))))))))))) _ _ lits.ok hs hcs (mem_perm hm (by ac_rfl)) ?_
    intro t13 hcs hdu hs a13rax a13rdi a13rsi a13rdx a13rcx a13r8 a13r9 hm
    replace hdf := hdu.trans hdf
    split
    all_goals rename_i hc
    · exact absurd hc (by decide)
    · skip
      replace hm : _ =⋆ (T.Once true ⋆ (Half 1#32 T.okVar ⋆ (Half k T.keyVar))) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (T.Key k p ⋆ (Table w p ss ⋆ (Idles T ss ⋆ (Lost ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F))))))))))))))) := mem_perm hm (by ac_rfl)
      rw [show (T.Once true ⋆ (Half 1#32 T.okVar ⋆ (Half k T.keyVar))) = Keyed T k from rfl] at hm
      replace hm := mem_perm (Q := Keyed T k ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (T.Key k p ⋆ (Table w p ss ⋆ (Idles T ss ⋆ (Lost ⋆ (Word b0 S ⋆ (Word bp0 (S + 0x8#64) ⋆ (Word r12 (S + 0x10#64) ⋆ (Word r13 (S + 0x18#64) ⋆ (Word r14 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Eq (host.At H) ⋆ (F)))))))))))))))) hm (by ac_rfl)
      exact acquire_known ext lay out lim k p _ _ _ _ ss lits hl hg S H b0 bp0 r12 r13 r14 r15 ra host F post h0 t13 hal hs hdf hcs (mem_perm hm (by ac_rfl)) hk

theorem LibsPool.mono {w : World} {T : PoolParts} {ext : Program} [WellFormedLayout (readRangeAsm ++ ext)] {d d' : Nat} (hd : d ≤ d') (hd' : d' ≤ 2 ^ 34)
    (h : LibsPool w T ext d) : LibsPool w T ext d' where
  once_first A B hi := (h.once_first A B hi).mono hd hd'
  once_again := h.once_again.mono hd hd'
  key_create := h.key_create
  create_stack := h.create_stack
  getspecific k v := (h.getspecific k v).mono hd hd'
  setspecific k v := (h.setspecific k v).mono hd hd'
  calloc := h.calloc.mono hd hd'
  strcmp a b ha hb := (h.strcmp a b ha hb).mono hd hd'
  strncpy s hs := (h.strncpy s hs).mono hd hd'
  memmove bs hl := (h.memmove bs hl).mono hd hd'
  init := h.init.mono hd hd'
  reset o s := (h.reset o s).mono hd hd'
  cleanup o s := (h.cleanup o s).mono hd hd'
  setopt_limit o s := (h.setopt_limit o s).mono hd hd'

set_option maxRecDepth 20000 in
theorem pool_entry (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled ext))))] :
    entry (Headers (Helpers (Put (Pooled ext)))) "curl_pool_acquire" = pcAt (Headers (Helpers (Put (Pooled ext)))) 1161 :=
  Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf (by rfl))

/-- `with_limits` leaves the handle as it is and returns it. -/
theorem with_limits_correct (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled ext))))] (w : World) {T : PoolParts} {d : Nat} (hd : d ≤ 2 ^ 34)
    (out : LibsPool w T (Headers (Helpers (Put (Pooled ext)))) d) : Limits w ext (d + 0x10) := by
  intro o status t ra P R hP ⟨hal0, hdf, hm⟩
  subst hP
  obtain ⟨S, hT⟩ : ∃ S, S = t.regs.rsp.toBitVec - 0x8#64 := ⟨_, rfl⟩
  have hs : t.regs.rsp.toBitVec = S + 0x8#64 := by rw [hT]; exact (BitVec.sub_add_cancel _ _).symm
  have hal : S.toNat % 16 = 0 := by
    replace hal0 : t.regs.rsp.toBitVec.toNat % 16 = 8 := hal0
    clear hm; bv_omega
  rw [hs, frame1 d S (by omega), show RetCell ra (S + 0x8#64) = Word ra.toBitVec (S + 0x8#64) from rfl] at hm
  refine limits_run ext out o status S _ _ _ _ _ _ _ ra R _ t hal hs hdf ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl (mem_perm hm (by ac_rfl)) ?_
  intro s hax hcs hdf' hsp hm'
  refine ⟨rfl, _, ⟨hax, rfl⟩, ?_, hdf', ?_, ?_⟩
  · show s.regs.rsp.toBitVec = _
    rw [hsp, hs]; exact (BitVec.add_assoc S 0x8#64 8#64).symm
  · obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hcs
    exact ⟨reg_ext g1, reg_ext g2, reg_ext g3, reg_ext g4, reg_ext g5, reg_ext g6⟩
  · rw [hs, frame1 d S (by omega)]; exact mem_perm hm' (by ac_rfl)

/-- **The compiled `curl_pool_acquire` lends one handle of this thread's pool, with no options
    set.** Or it returns a null pointer, if libcurl had no memory for a
    handle or the setup got no key. This is
    `LibsBefore.acquire`, which the other proofs assume. -/
theorem curl_pool_acquire_correct (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled ext))))] (w : World) {T : PoolParts} {d : Nat} (hd : d ≤ 2 ^ 33)
    (lay : PoolLayout w T) (out : LibsPool w T (Headers (Helpers (Put (Pooled ext)))) d) (lits : PoolLiterals T ext) (host : List UInt8) (h0 : 0 ∈ host) :
    FnAt (Headers (Helpers (Put (Pooled ext)))) w.lib (d + 0x40) (entry (Headers (Helpers (Put (Pooled ext)))) "curl_pool_acquire")
    (fun t P => P = w.Pool ⋆ Eq (host.At t.regs.rdi.toBitVec))
    (fun t s Q => ∃ status, (s.regs.rax.toBitVec = 0#64 → w.Fails) ∧ Q = w.Easy s.regs.rax.toBitVec {} status ⋆ Eq (host.At t.regs.rdi.toBitVec)) := by
  intro t ra P R hP ⟨hal0, hdf, hm⟩
  subst hP
  rw [pool_entry]
  obtain ⟨S, hT⟩ : ∃ S, S = t.regs.rsp.toBitVec - 0x28#64 := ⟨_, rfl⟩
  have hs : t.regs.rsp.toBitVec = S + 0x28#64 := by rw [hT]; exact (BitVec.sub_add_cancel _ _).symm
  have hal : S.toNat % 16 = 0 := by
    replace hal0 : t.regs.rsp.toBitVec.toNat % 16 = 8 := hal0
    clear hm; bv_omega
  rw [hs, show d + 0x40 = (d + 0x10) + 0x30 from rfl, frame5 (d + 0x10) S (by omega), show RetCell ra (S + 0x28#64) = Word ra.toBitVec (S + 0x28#64) from rfl, lay.pool] at hm
  refine acquire_start ext lay (out.mono (by omega) (by omega)) (with_limits_correct ext w (by omega) out) lits S _ _ _ _ _ _ _ ra host R _ h0 t hal hs rfl hdf ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (mem_perm hm (by ac_rfl)) ?_
  intro s status hcs hdf' hsp hm'
  refine ⟨rfl, _, ⟨status, lent_fails (mem_perm (Q := LentMem w T s.regs.rax.toBitVec {} status ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (d + 0x10) (S - 8#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Eq (host.At t.regs.rdi.toBitVec) ⋆ (w.lib ⋆ (R)))))))))))) hm' (by ac_rfl)), rfl⟩, ?_, hdf', ?_, ?_⟩
  · show s.regs.rsp.toBitVec = _
    rw [hsp, hs]; exact (BitVec.add_assoc S 0x28#64 8#64).symm
  · obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hcs
    exact ⟨reg_ext g1, reg_ext g2, reg_ext g3, reg_ext g4, reg_ext g5, reg_ext g6⟩
  · rw [hs, show d + 0x40 = (d + 0x10) + 0x30 from rfl, frame5 (d + 0x10) S (by omega), lay.easy]; exact mem_perm hm' (by ac_rfl)

end LeanS3Kraken.Refinement
