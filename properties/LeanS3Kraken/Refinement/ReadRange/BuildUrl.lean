module

/-
The compiled `build_url` (`kraken/pinned/build_url.S`), linked right after `readRange`.

`build_url_correct`: without an endpoint it returns `objectUrl bucket key region`, or
null if the encoded key does not fit its buffer.
-/
import Kraken.SeparationTactics
import Kraken.Tactics
import Kraken.X64.Parser
import Kraken.X64.Sep
import Std.Tactic.BVDecide
public import LeanS3Kraken.Refinement.ReadRange.BeforeTransfer

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Parser Kraken.X64.Stack Kraken.X64.SysV Std.ExtHashMap

@[expose] public section

namespace LeanS3Kraken.Refinement

open LeanS3Kraken.Spec LeanS3Kraken.Implementation LeanS3Kraken.Assumptions

/-- The instructions of `kraken/pinned/build_url.S`. -/
def buildUrlAsm : Program := ⸨prog|
build_url:
  push %r13
  push %r12
  push %rbp
  push %rbx
  sub $0x2028, %rsp
  mov %rdi, %r13
  mov %rsi, %rbp
  mov %rdx, %rbx
  mov %rcx, %r12
  movq $0x0, 0x2018(%rsp)
  movq $0x0, 0x8(%rsp)
  mov %rsi, %rdi
  call strlen
  mov %rax, %rsi
  lea 0x10(%rsp), %rdx
  lea 0x8(%rsp), %r8
  mov $0x1fff, %ecx
  mov %rbp, %rdi
  call pure_uri_encode_path
  test %eax, %eax
  jne L26aa
  test %r12, %r12
  je L2641
  cmpb $0x0, (%r12)
  jne L2689
L2641:
  test %rbx, %rbx
  lea 0x5a70(%rip), %rax
  cmove %rax, %rbx
  lea 0x2018(%rsp), %rdi
  lea 0x10(%rsp), %r8
  mov %rbx, %rcx
  mov %r13, %rdx
  lea 0x5c3d(%rip), %rsi
  mov $0x0, %eax
  call asprintf
L2673:
  mov 0x2018(%rsp), %rax
L267b:
  add $0x2028, %rsp
  pop %rbx
  pop %rbp
  pop %r12
  pop %r13
  ret
L2689:
  lea 0x2018(%rsp), %rdi
  lea 0x10(%rsp), %r8
  mov %r13, %rcx
  mov %r12, %rdx
  lea 0x5a22(%rip), %rsi
  call asprintf
  jmp L2673
L26aa:
  mov $0x0, %eax
  jmp L267b⸩

theorem bsteps (r : BitVec 64) : r + 0x2048#64 - 8#64 = r + 0x2040#64 ∧ r + 0x2040#64 - 8#64 = r + 0x2038#64 ∧
    r + 0x2038#64 - 8#64 = r + 0x2030#64 ∧ r + 0x2030#64 - 8#64 = r + 0x2028#64 ∧ r + 0x2028#64 - 0x2028#64 = r ∧
    0x2028#64 + r = r + 0x2028#64 ∧ r + 0x2028#64 + 8#64 = r + 0x2030#64 ∧ r + 0x2030#64 + 8#64 = r + 0x2038#64 ∧
    r + 0x2038#64 + 8#64 = r + 0x2040#64 ∧ r + 0x2040#64 + 8#64 = r + 0x2048#64 ∧ r + 0x2048#64 + 8#64 = r + 0x2050#64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_omega

theorem url_frame (e : Nat) (T : BitVec 64) (he : e ≤ 2 ^ 32) : Reserve (e + 0x2050) (T + 0x2048#64) =
    Reserve e (T - 8#64) ⋆ (Owned 8 (T - 8#64) ⋆ (Owned 8 T ⋆ (Owned 8 (T + 0x8#64) ⋆ (Owned 0x1fff (T + 0x10#64) ⋆
    (Owned 9 (T + 0x200f#64) ⋆ (Owned 8 (T + 0x2018#64) ⋆ (Owned 8 (T + 0x2020#64) ⋆ (Owned 8 (T + 0x2028#64) ⋆
    (Owned 8 (T + 0x2030#64) ⋆ (Owned 8 (T + 0x2038#64) ⋆ Owned 8 (T + 0x2040#64))))))))))) := by
  have a0 : T + 0x2048#64 - BitVec.ofNat 64 (e + 0x2050) = T - 8#64 - BitVec.ofNat 64 e := by
    rw [BitVec.ofNat_add]; bv_omega
  have a1 : T - 8#64 - BitVec.ofNat 64 e + BitVec.ofNat 64 e = T - 8#64 := BitVec.sub_add_cancel _ _
  have a2 : T - 8#64 + BitVec.ofNat 64 8 = T := BitVec.sub_add_cancel _ _
  have b (x y n : Nat) (h : x + n = y) : T + BitVec.ofNat 64 x + BitVec.ofNat 64 n = T + BitVec.ofNat 64 y := by
    subst h; rw [BitVec.add_assoc, BitVec.ofNat_add]
  show Owned (e + 0x2050) _ = _
  rw [a0, Owned.split e 0x2050 _ (by omega), a1,
    show Owned 0x2050 (T - 8#64) = Owned (8 + (8 + (8 + (0x1fff + (9 + (8 + (8 + (8 + (8 + (8 + 8)))))))))) (T - 8#64) from rfl,
    Owned.split 8 _ _ (by omega), a2, Owned.split 8 _ T (by omega), Owned.split 8 _ _ (by omega), b 8 0x10 8 rfl,
    Owned.split 0x1fff _ _ (by omega), b 0x10 0x200f 0x1fff rfl, Owned.split 9 _ _ (by omega), b 0x200f 0x2018 9 rfl,
    Owned.split 8 _ _ (by omega), b 0x2018 0x2020 8 rfl, Owned.split 8 _ _ (by omega), b 0x2020 0x2028 8 rfl,
    Owned.split 8 _ _ (by omega), b 0x2028 0x2030 8 rfl, Owned.split 8 _ _ (by omega), b 0x2030 0x2038 8 rfl,
    Owned.split 8 _ _ (by omega), b 0x2038 0x2040 8 rfl]

/-- Plain facts can be taken out of a memory predicate. -/
theorem sep_fact {c : Prop} {P R : Mem 64 → Prop} {m : Mem 64} (h : m =⋆ (fun m => c ∧ P m) ⋆ R) : c ∧ (m =⋆ P ⋆ R) := by
  refine ⟨Classical.byContradiction fun hc => ?_, sep_mono (fun _ hx => hx.2) (fun _ h => h) h⟩
  have h0 : m =⋆ Eq (([0] : List UInt8).At 0#64) ⋆ R := sep_mono (fun _ hx => absurd hx.1 hc) (fun _ h => h) h
  have h1 : m =⋆ Eq (([1] : List UInt8).At 0#64) ⋆ R := sep_mono (fun _ hx => absurd hx.1 hc) (fun _ h => h) h
  have e := (Mem.loadBytes_sep _ _ 1 _ _ h0 rfl (by decide)).symm.trans (Mem.loadBytes_sep _ _ 1 _ _ h1 rfl (by decide))
  exact absurd e (by decide)

theorem mstr_split (w : World) {p : BitVec 64} {s : List UInt8} (hs : s.length < 2 ^ 32) {R : Mem 64 → Prop} {m : Mem 64} :
    (m =⋆ MStr w p s ⋆ R) ↔ p ≠ 0#64 ∧
      (m =⋆ Eq (s.At p) ⋆ (Eq (([0] : List UInt8).At (p + .ofNat 64 s.length)) ⋆ (w.Alloc p (s ++ [0]).length ⋆ R))) := by
  have h := Mem.At_append_sep s [0] p (by simp; omega)
  constructor
  · intro hm
    obtain ⟨hp, hm⟩ := sep_fact hm
    exact ⟨hp, mem_perm hm (by rw [h]; ac_rfl)⟩
  · rintro ⟨hp, hm⟩
    exact sep_mono (fun _ hx => ⟨hp, hx⟩) (fun _ h => h)
      (mem_perm (Q := (Eq ((s ++ [0]).At p) ⋆ w.Alloc p (s ++ [0]).length) ⋆ R) hm (by rw [h]; ac_rfl))
private theorem from_186 (ext : Program) [WellFormedLayout (readRangeAsm ++ (buildUrlAsm ++ ext))] (t : MachineData) (T b bp x12 x13 x14 x15  : BitVec 64)
    (M : Mem 64 → Prop) (post : MachineState → Prop) (hs : t.regs.rsp.toBitVec = T + 0x2048#64)
    (hcs : CS t b bp x12 x13 x14 x15) 
    (hm : t.dmem =⋆ Owned 8 (T + 0x2040#64) ⋆ (Owned 8 (T + 0x2038#64) ⋆ (Owned 8 (T + 0x2030#64) ⋆ (Owned 8 (T + 0x2028#64) ⋆ (Owned 8 (T + 0x2018#64) ⋆ (Owned 8 (T + 0x8#64) ⋆ (Owned 8 (T - 8#64) ⋆ (M))))))))
    (hk : ∀ u : MachineData, CS u t.regs.rdx.toBitVec t.regs.rsi.toBitVec t.regs.rcx.toBitVec t.regs.rdi.toBitVec x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = T - 8#64 →
      u.regs.rdi.toBitVec = t.regs.rsi.toBitVec →
      (u.dmem =⋆ RetCell (pcAt (buildUrlAsm ++ ext) 200) (T - 8#64) ⋆ (Word 0#64 (T + 0x8#64) ⋆ (Word 0#64 (T + 0x2018#64) ⋆ (Word b (T + 0x2028#64) ⋆ (Word bp (T + 0x2030#64) ⋆ (Word x12 (T + 0x2038#64) ⋆ (Word x13 (T + 0x2040#64) ⋆ (M)))))))) →
      Runs (buildUrlAsm ++ ext) u (entry (buildUrlAsm ++ ext) "strlen") post) :
    Runs (buildUrlAsm ++ ext) t (pcAt (buildUrlAsm ++ ext) 186) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (T + 0x2040#64) ⋆ (Owned 8 (T + 0x2038#64) ⋆ (Owned 8 (T + 0x2030#64) ⋆ (Owned 8 (T + 0x2028#64) ⋆ (Owned 8 (T + 0x2018#64) ⋆ (Owned 8 (T + 0x8#64) ⋆ (Owned 8 (T - 8#64) ⋆ (M)))))))) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ (x13).toInt
  replace hm : _ =⋆ Word x13 (T + 0x2040#64) ⋆ (Owned 8 (T + 0x2038#64) ⋆ (Owned 8 (T + 0x2030#64) ⋆ (Owned 8 (T + 0x2028#64) ⋆ (Owned 8 (T + 0x2018#64) ⋆ (Owned 8 (T + 0x8#64) ⋆ (Owned 8 (T - 8#64) ⋆ (M))))))) := hm
  obtain ⟨bs2, hb2, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (T + 0x2038#64) ⋆ (Word x13 (T + 0x2040#64) ⋆ (Owned 8 (T + 0x2030#64) ⋆ (Owned 8 (T + 0x2028#64) ⋆ (Owned 8 (T + 0x2018#64) ⋆ (Owned 8 (T + 0x8#64) ⋆ (Owned 8 (T - 8#64) ⋆ (M)))))))) hm (by ac_rfl))
  have h2 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb2⟩ (x12).toInt
  replace hm : _ =⋆ Word x12 (T + 0x2038#64) ⋆ (Word x13 (T + 0x2040#64) ⋆ (Owned 8 (T + 0x2030#64) ⋆ (Owned 8 (T + 0x2028#64) ⋆ (Owned 8 (T + 0x2018#64) ⋆ (Owned 8 (T + 0x8#64) ⋆ (Owned 8 (T - 8#64) ⋆ (M))))))) := hm
  obtain ⟨bs3, hb3, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (T + 0x2030#64) ⋆ (Word x12 (T + 0x2038#64) ⋆ (Word x13 (T + 0x2040#64) ⋆ (Owned 8 (T + 0x2028#64) ⋆ (Owned 8 (T + 0x2018#64) ⋆ (Owned 8 (T + 0x8#64) ⋆ (Owned 8 (T - 8#64) ⋆ (M)))))))) hm (by ac_rfl))
  have h3 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb3⟩ (bp).toInt
  replace hm : _ =⋆ Word bp (T + 0x2030#64) ⋆ (Word x12 (T + 0x2038#64) ⋆ (Word x13 (T + 0x2040#64) ⋆ (Owned 8 (T + 0x2028#64) ⋆ (Owned 8 (T + 0x2018#64) ⋆ (Owned 8 (T + 0x8#64) ⋆ (Owned 8 (T - 8#64) ⋆ (M))))))) := hm
  obtain ⟨bs4, hb4, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (T + 0x2028#64) ⋆ (Word bp (T + 0x2030#64) ⋆ (Word x12 (T + 0x2038#64) ⋆ (Word x13 (T + 0x2040#64) ⋆ (Owned 8 (T + 0x2018#64) ⋆ (Owned 8 (T + 0x8#64) ⋆ (Owned 8 (T - 8#64) ⋆ (M)))))))) hm (by ac_rfl))
  have h4 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb4⟩ (b).toInt
  replace hm : _ =⋆ Word b (T + 0x2028#64) ⋆ (Word bp (T + 0x2030#64) ⋆ (Word x12 (T + 0x2038#64) ⋆ (Word x13 (T + 0x2040#64) ⋆ (Owned 8 (T + 0x2018#64) ⋆ (Owned 8 (T + 0x8#64) ⋆ (Owned 8 (T - 8#64) ⋆ (M))))))) := hm
  obtain ⟨bs5, hb5, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (T + 0x2018#64) ⋆ (Word b (T + 0x2028#64) ⋆ (Word bp (T + 0x2030#64) ⋆ (Word x12 (T + 0x2038#64) ⋆ (Word x13 (T + 0x2040#64) ⋆ (Owned 8 (T + 0x8#64) ⋆ (Owned 8 (T - 8#64) ⋆ (M)))))))) hm (by ac_rfl))
  have h5 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb5⟩ (0#64).toInt
  replace hm : _ =⋆ Word 0#64 (T + 0x2018#64) ⋆ (Word b (T + 0x2028#64) ⋆ (Word bp (T + 0x2030#64) ⋆ (Word x12 (T + 0x2038#64) ⋆ (Word x13 (T + 0x2040#64) ⋆ (Owned 8 (T + 0x8#64) ⋆ (Owned 8 (T - 8#64) ⋆ (M))))))) := hm
  obtain ⟨bs6, hb6, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (T + 0x8#64) ⋆ (Word 0#64 (T + 0x2018#64) ⋆ (Word b (T + 0x2028#64) ⋆ (Word bp (T + 0x2030#64) ⋆ (Word x12 (T + 0x2038#64) ⋆ (Word x13 (T + 0x2040#64) ⋆ (Owned 8 (T - 8#64) ⋆ (M)))))))) hm (by ac_rfl))
  have h6 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb6⟩ (0#64).toInt
  replace hm : _ =⋆ Word 0#64 (T + 0x8#64) ⋆ (Word 0#64 (T + 0x2018#64) ⋆ (Word b (T + 0x2028#64) ⋆ (Word bp (T + 0x2030#64) ⋆ (Word x12 (T + 0x2038#64) ⋆ (Word x13 (T + 0x2040#64) ⋆ (Owned 8 (T - 8#64) ⋆ (M))))))) := hm
  obtain ⟨bs7, hb7, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (T - 8#64) ⋆ (Word 0#64 (T + 0x8#64) ⋆ (Word 0#64 (T + 0x2018#64) ⋆ (Word b (T + 0x2028#64) ⋆ (Word bp (T + 0x2030#64) ⋆ (Word x12 (T + 0x2038#64) ⋆ (Word x13 (T + 0x2040#64) ⋆ (M)))))))) hm (by ac_rfl))
  have h7 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb7⟩ ((pcAt (buildUrlAsm ++ ext) 200).toBitVec).toInt
  replace hm : _ =⋆ RetCell (pcAt (buildUrlAsm ++ ext) 200) (T - 8#64) ⋆ (Word 0#64 (T + 0x8#64) ⋆ (Word 0#64 (T + 0x2018#64) ⋆ (Word b (T + 0x2028#64) ⋆ (Word bp (T + 0x2030#64) ⋆ (Word x12 (T + 0x2038#64) ⋆ (Word x13 (T + 0x2040#64) ⋆ (M))))))) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hs, wrap, rt, bsteps]; exact h1
  case h_len => exact hb1
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hs, wrap, rt, bsteps]; exact h2
  case h_len => exact hb2
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hs, wrap, rt, bsteps]; exact h3
  case h_len => exact hb3
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hs, wrap, rt, bsteps]; exact h4
  case h_len => exact hb4
  kstep 6
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hs, wrap, rt, bsteps]; exact h5
  case h_len => exact hb5
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hs, wrap, rt, bsteps]; exact h6
  case h_len => exact hb6
  kstep 2
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hs, wrap, rt, bsteps]; exact h7
  case h_len => exact hb7
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (simp (config := { zetaDelta := true }) [hs, wrap, rt, bsteps]; done) | (simpa (config := { zetaDelta := true }) [hs, wrap, rt, bsteps] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [hs, wrap, rt, bsteps]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [hs, wrap, rt, bsteps]; omega) | skip

private theorem from_200 (ext : Program) [WellFormedLayout (readRangeAsm ++ (buildUrlAsm ++ ext))] (t : MachineData) (T b bp x12 x13 x14 x15  : BitVec 64)
    (M : Mem 64 → Prop) (post : MachineState → Prop) (hs : t.regs.rsp.toBitVec = T)
    (hcs : CS t b bp x12 x13 x14 x15) 
    (hm : t.dmem =⋆ Owned 8 (T - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = T - 8#64 →
      u.regs.rdi.toBitVec = bp →
      u.regs.rsi.toBitVec = t.regs.rax.toBitVec →
      u.regs.rdx.toBitVec = T + 0x10#64 →
      u.regs.rcx.toBitVec = 0x1fff#64 →
      u.regs.r8.toBitVec = T + 0x8#64 →
      (u.dmem =⋆ RetCell (pcAt (buildUrlAsm ++ ext) 206) (T - 8#64) ⋆ (M)) →
      Runs (buildUrlAsm ++ ext) u (entry (buildUrlAsm ++ ext) "pure_uri_encode_path") post) :
    Runs (buildUrlAsm ++ ext) t (pcAt (buildUrlAsm ++ ext) 200) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (T - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (buildUrlAsm ++ ext) 206).toBitVec).toInt
  replace hm : _ =⋆ RetCell (pcAt (buildUrlAsm ++ ext) 206) (T - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 6
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | skip

private theorem from_206 (ext : Program) [WellFormedLayout (readRangeAsm ++ (buildUrlAsm ++ ext))] (t : MachineData) (T b bp x12 x13 x14 x15  : BitVec 64)
    (M : Mem 64 → Prop) (post : MachineState → Prop) (hs : t.regs.rsp.toBitVec = T)
    (hcs : CS t b bp x12 x13 x14 x15) 
    (hm : t.dmem =⋆ M)
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = T →
      (u.dmem =⋆ M) →
      if ¬ t.regs.rax.toBitVec.setWidth 32 = 0#32 then Runs (buildUrlAsm ++ ext) u (pcAt (buildUrlAsm ++ ext) 240) post else Runs (buildUrlAsm ++ ext) u (pcAt (buildUrlAsm ++ ext) 208) post) :
    Runs (buildUrlAsm ++ ext) t (pcAt (buildUrlAsm ++ ext) 206) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  tactic =>
  have hr : BitVec.ofNat 32 t.regs.rax.toNat = t.regs.rax.toBitVec.setWidth 32 := by
    apply BitVec.eq_of_toNat_eq; simp
  refine all_ite (fun hc => ?_) (fun hc => ?_)
  · simp (config := { zetaDelta := true }) [wrap, rt, hr] at hc
    refine (ite_eq_left (hc)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm)
  · simp (config := { zetaDelta := true }) [wrap, rt, hr] at hc
    refine (ite_eq_right (fun h => h hc)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm)

private theorem from_208 (ext : Program) [WellFormedLayout (readRangeAsm ++ (buildUrlAsm ++ ext))] (t : MachineData) (T b bp x12 x13 x14 x15  : BitVec 64)
    (M : Mem 64 → Prop) (post : MachineState → Prop) (hs : t.regs.rsp.toBitVec = T)
    (hcs : CS t b bp x12 x13 x14 x15) 
    (hm : t.dmem =⋆ M)
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = T →
      (u.dmem =⋆ M) →
      if x12 = 0#64 then Runs (buildUrlAsm ++ ext) u (pcAt (buildUrlAsm ++ ext) 212) post else Runs (buildUrlAsm ++ ext) u (pcAt (buildUrlAsm ++ ext) 210) post) :
    Runs (buildUrlAsm ++ ext) t (pcAt (buildUrlAsm ++ ext) 208) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  tactic =>
  refine all_ite (fun hc => ?_) (fun hc => ?_)
  · simp (config := { zetaDelta := true }) [wrap, rt] at hc
    refine (ite_eq_left (by simpa using hc)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm)
  · simp (config := { zetaDelta := true }) [wrap, rt] at hc
    refine (ite_eq_right (by simpa using hc)).mp (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_)
    all_goals first | (with_reducible assumption) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm)

private theorem from_210 (ext : Program) [WellFormedLayout (readRangeAsm ++ (buildUrlAsm ++ ext))] (t : MachineData) (T b bp x12 x13 x14 x15  : BitVec 64)
    (M : Mem 64 → Prop) (post : MachineState → Prop) (hs : t.regs.rsp.toBitVec = T)
    (hcs : CS t b bp x12 x13 x14 x15) 
    (hm : t.dmem =⋆ Eq (([0] : List UInt8).At x12) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = T →
      (u.dmem =⋆ Eq (([0] : List UInt8).At x12) ⋆ (M)) →
      Runs (buildUrlAsm ++ ext) u (pcAt (buildUrlAsm ++ ext) 212) post) :
    Runs (buildUrlAsm ++ ext) t (pcAt (buildUrlAsm ++ ext) 210) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact hm
  case h_len => exact rfl
  kstep 1
  tactic =>
  refine all_ite (fun hc => ?_) (fun hc => ?_)
  · exfalso
    simp (config := { zetaDelta := true }) at hc
    exact hc (by decide)
  · exact hk _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl hm

private theorem from_212 (ext : Program) [WellFormedLayout (readRangeAsm ++ (buildUrlAsm ++ ext))] (t : MachineData) (T b bp x12 x13 x14 x15  : BitVec 64)
    (M : Mem 64 → Prop) (post : MachineState → Prop) (hs : t.regs.rsp.toBitVec = T)
    (hcs : CS t b bp x12 x13 x14 x15) (hb : b ≠ 0#64)
    (hm : t.dmem =⋆ M)
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = T →
      (u.dmem =⋆ M) →
      Runs (buildUrlAsm ++ ext) u (pcAt (buildUrlAsm ++ ext) 216) post) :
    Runs (buildUrlAsm ++ ext) t (pcAt (buildUrlAsm ++ ext) 212) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 3
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl rfl hm
  all_goals first | rfl | (simp (config := { zetaDelta := true }) [hb]; done)

private theorem from_216 (ext : Program) [WellFormedLayout (readRangeAsm ++ (buildUrlAsm ++ ext))] (t : MachineData) (T b bp x12 x13 x14 x15  : BitVec 64)
    (M : Mem 64 → Prop) (post : MachineState → Prop) (hs : t.regs.rsp.toBitVec = T)
    (hcs : CS t b bp x12 x13 x14 x15) 
    (hm : t.dmem =⋆ Owned 8 (T - 8#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = T - 8#64 →
      u.regs.rdi.toBitVec = T + 0x2018#64 →
      u.regs.rsi.toBitVec = (pcAt (buildUrlAsm ++ ext) 221).toBitVec + 0x5c3d#64 →
      u.regs.rdx.toBitVec = x13 →
      u.regs.rcx.toBitVec = b →
      u.regs.r8.toBitVec = T + 0x10#64 →
      (u.dmem =⋆ RetCell (pcAt (buildUrlAsm ++ ext) 223) (T - 8#64) ⋆ (M)) →
      Runs (buildUrlAsm ++ ext) u (entry (buildUrlAsm ++ ext) "asprintf") post) :
    Runs (buildUrlAsm ++ ext) t (pcAt (buildUrlAsm ++ ext) 216) post := by
  obtain ⟨bs1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (T - 8#64) ⋆ (M)) hm (by ac_rfl))
  have h1 := hm
  replace hm := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ ((pcAt (buildUrlAsm ++ ext) 223).toBitVec).toInt
  replace hm : _ =⋆ RetCell (pcAt (buildUrlAsm ++ ext) 223) (T - 8#64) ⋆ (M) := hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 7
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | skip

private theorem from_223 (ext : Program) [WellFormedLayout (readRangeAsm ++ (buildUrlAsm ++ ext))] (t : MachineData) (T b bp x12 x13 x14 x15 v : BitVec 64)
    (M : Mem 64 → Prop) (post : MachineState → Prop) (hs : t.regs.rsp.toBitVec = T)
    (hcs : CS t b bp x12 x13 x14 x15) 
    (hm : t.dmem =⋆ Word v (T + 0x2018#64) ⋆ (M))
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = T →
      u.regs.rax.toBitVec = v →
      (u.dmem =⋆ Word v (T + 0x2018#64) ⋆ (M)) →
      Runs (buildUrlAsm ++ ext) u (pcAt (buildUrlAsm ++ ext) 225) post) :
    Runs (buildUrlAsm ++ ext) t (pcAt (buildUrlAsm ++ ext) 223) post := by
  have h1 := mem_perm (Q := Word v (T + 0x2018#64) ⋆ (M)) hm (by ac_rfl)
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt]; exact h1
  case h_len => exact Int.toBytes_length 8 _
  kstep 0
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | skip

private theorem from_225 (ext : Program) [WellFormedLayout (readRangeAsm ++ (buildUrlAsm ++ ext))] (t : MachineData) (T b bp x12 x13 x14 x15 v1 v2 v3 v4 : BitVec 64)
    (M : Mem 64 → Prop) (post : MachineState → Prop) (hs : t.regs.rsp.toBitVec = T)
    (hcs : CS t b bp x12 x13 x14 x15) (ra : Int64)
    (hm : t.dmem =⋆ Word v1 (T + 0x2028#64) ⋆ (Word v2 (T + 0x2030#64) ⋆ (Word v3 (T + 0x2038#64) ⋆ (Word v4 (T + 0x2040#64) ⋆ (RetCell ra (T + 0x2048#64) ⋆ (M))))))
    (hk : ∀ u : MachineData, CS u v1 v2 v3 v4 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = T + 0x2050#64 →
      u.regs.rax = t.regs.rax →
      (u.dmem =⋆ Word v1 (T + 0x2028#64) ⋆ (Word v2 (T + 0x2030#64) ⋆ (Word v3 (T + 0x2038#64) ⋆ (Word v4 (T + 0x2040#64) ⋆ (RetCell ra (T + 0x2048#64) ⋆ (M)))))) →
      post ⟨u, ra⟩) :
    Runs (buildUrlAsm ++ ext) t (pcAt (buildUrlAsm ++ ext) 225) post := by
  have h1 := mem_perm (Q := Word v1 (T + 0x2028#64) ⋆ (Word v2 (T + 0x2030#64) ⋆ (Word v3 (T + 0x2038#64) ⋆ (Word v4 (T + 0x2040#64) ⋆ (RetCell ra (T + 0x2048#64) ⋆ (M)))))) hm (by ac_rfl)
  have h2 := mem_perm (Q := Word v2 (T + 0x2030#64) ⋆ (Word v1 (T + 0x2028#64) ⋆ (Word v3 (T + 0x2038#64) ⋆ (Word v4 (T + 0x2040#64) ⋆ (RetCell ra (T + 0x2048#64) ⋆ (M)))))) hm (by ac_rfl)
  have h3 := mem_perm (Q := Word v3 (T + 0x2038#64) ⋆ (Word v1 (T + 0x2028#64) ⋆ (Word v2 (T + 0x2030#64) ⋆ (Word v4 (T + 0x2040#64) ⋆ (RetCell ra (T + 0x2048#64) ⋆ (M)))))) hm (by ac_rfl)
  have h4 := mem_perm (Q := Word v4 (T + 0x2040#64) ⋆ (Word v1 (T + 0x2028#64) ⋆ (Word v2 (T + 0x2030#64) ⋆ (Word v3 (T + 0x2038#64) ⋆ (RetCell ra (T + 0x2048#64) ⋆ (M)))))) hm (by ac_rfl)
  have h5 := mem_perm (Q := RetCell ra (T + 0x2048#64) ⋆ (Word v1 (T + 0x2028#64) ⋆ (Word v2 (T + 0x2030#64) ⋆ (Word v3 (T + 0x2038#64) ⋆ (Word v4 (T + 0x2040#64) ⋆ (M)))))) hm (by ac_rfl)
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt, bsteps]; exact h1
  case h_len => exact Int.toBytes_length 8 _
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt, bsteps]; exact h2
  case h_len => exact Int.toBytes_length 8 _
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt, bsteps]; exact h3
  case h_len => exact Int.toBytes_length 8 _
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt, bsteps]; exact h4
  case h_len => exact Int.toBytes_length 8 _
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt, bsteps]; exact h5
  case h_len => exact Int.toBytes_length 8 _
  kstep 0
  tactic =>
  rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl ra.toBitVec, Int64.ofBitVec_toBitVec]
  refine .done _ (hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ rfl hm)
  all_goals first | (simp (config := { zetaDelta := true }) [wrap, rt, bsteps]; done) | exact rt _

private theorem from_240 (ext : Program) [WellFormedLayout (readRangeAsm ++ (buildUrlAsm ++ ext))] (t : MachineData) (T b bp x12 x13 x14 x15  : BitVec 64)
    (M : Mem 64 → Prop) (post : MachineState → Prop) (hs : t.regs.rsp.toBitVec = T)
    (hcs : CS t b bp x12 x13 x14 x15) 
    (hm : t.dmem =⋆ M)
    (hk : ∀ u : MachineData, CS u b bp x12 x13 x14 x15 →
      u.df = t.df →
      u.regs.rsp.toBitVec = T →
      u.regs.rax.toBitVec = 0#64 →
      (u.dmem =⋆ M) →
      Runs (buildUrlAsm ++ ext) u (pcAt (buildUrlAsm ++ ext) 225) post) :
    Runs (buildUrlAsm ++ ext) t (pcAt (buildUrlAsm ++ ext) 240) post := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcs
  subst hs
  sym =>
  kstep 2
  tactic =>
  refine hk _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl ?_ ?_ ?_
  all_goals first | (with_reducible assumption) | (simp (config := { zetaDelta := true }) [wrap, rt]; done) | (simpa (config := { zetaDelta := true }) [wrap, rt] using hm) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; done) | (apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [wrap, rt]; omega) | skip

/-- The epilogue of `build_url`. -/
theorem url_done (ext : Program) [WellFormedLayout (readRangeAsm ++ (buildUrlAsm ++ ext))] (w : World) {e : Nat} (he : e ≤ 2 ^ 32)
    (t t0 : MachineData) (ra : Int64) (T pb pk pr pe n : BitVec 64) (bucket key region out : List UInt8)
    (endpoint : Option (List UInt8)) (R : Mem 64 → Prop) (post : MachineState → Prop)
    (z4 : key.length < 2 ^ 32) (hpk : pk ≠ 0#64) (hol : out.length = 0x1fff)
    (hs : t.regs.rsp.toBitVec = T) (hdf : t.df = false)
    (hcs : CS t pr pk pe pb t0.regs.r14.toBitVec t0.regs.r15.toBitVec)
    (p p2 : BitVec 64) (url : Option (List UInt8)) (hu : (url = none ∧ (w.Fails ∨ 0x1fff ≤ (encodeBytes key).length)) ∨ url = some (objectUrl bucket key region))
    (hrax : t.regs.rax.toBitVec = p)
    (hm : t.dmem =⋆ Owned 8 (T - 8#64) ⋆ (Reserve e (T - 8#64) ⋆ (Word t0.regs.rbx.toBitVec (T + 0x2028#64) ⋆ (Word t0.regs.rbp.toBitVec (T + 0x2030#64) ⋆ (Word t0.regs.r12.toBitVec (T + 0x2038#64) ⋆ (Word t0.regs.r13.toBitVec (T + 0x2040#64) ⋆ (RetCell ra (T + 0x2048#64) ⋆ (Owned 8 T ⋆ (Word n (T + 0x8#64) ⋆ (Eq (out.At (T + 0x10#64)) ⋆ (Owned 9 (T + 0x200f#64) ⋆ (Word p2 (T + 0x2018#64) ⋆ (Owned 8 (T + 0x2020#64) ⋆ (Eq (key.At pk) ⋆ (Eq (([0] : List UInt8).At (pk + .ofNat 64 key.length)) ⋆ (w.Alloc pk (key ++ [0]).length ⋆ (MStr w pb bucket ⋆ (MStr w pr region ⋆ (OStr w pe endpoint ⋆ (w.lib ⋆ (R ⋆ (OStr w p url))))))))))))))))))))))
    (hk : ∀ (s : MachineData) (p : BitVec 64) (url : Option (List UInt8)),
      ((url = none ∧ (w.Fails ∨ 0x1fff ≤ (encodeBytes key).length)) ∨ url = some (objectUrl bucket key region)) → s.regs.rax.toBitVec = p →
      s.regs.rsp.toBitVec = T + 0x2050#64 → s.df = false → SavedRegs t0 s →
      (s.dmem =⋆ Owned 8 (T + 0x2048#64) ⋆ (Reserve (e + 0x2050) (T + 0x2048#64) ⋆ ((OStr w p url ⋆ (MStr w pb bucket ⋆ (MStr w pk key ⋆ (MStr w pr region ⋆ (OStr w pe endpoint))))) ⋆ (w.lib ⋆ R)))) → post ⟨s, ra⟩) :
    Runs (buildUrlAsm ++ ext) t (pcAt (buildUrlAsm ++ ext) 225) post := by
  replace hm := (mstr_split w z4).mpr ⟨hpk, mem_perm (Q := Eq (key.At pk) ⋆ (Eq (([0] : List UInt8).At (pk + .ofNat 64 key.length)) ⋆ (w.Alloc pk (key ++ [0]).length ⋆ (Owned 8 (T - 8#64) ⋆ (Reserve e (T - 8#64) ⋆ (Word t0.regs.rbx.toBitVec (T + 0x2028#64) ⋆ (Word t0.regs.rbp.toBitVec (T + 0x2030#64) ⋆ (Word t0.regs.r12.toBitVec (T + 0x2038#64) ⋆ (Word t0.regs.r13.toBitVec (T + 0x2040#64) ⋆ (RetCell ra (T + 0x2048#64) ⋆ (Owned 8 T ⋆ (Word n (T + 0x8#64) ⋆ (Eq (out.At (T + 0x10#64)) ⋆ (Owned 9 (T + 0x200f#64) ⋆ (Word p2 (T + 0x2018#64) ⋆ (Owned 8 (T + 0x2020#64) ⋆ (MStr w pb bucket ⋆ (MStr w pr region ⋆ (OStr w pe endpoint ⋆ (w.lib ⋆ (R ⋆ (OStr w p url)))))))))))))))))))))) hm (by ac_rfl)⟩
  refine from_225 ext t T pr pk pe pb t0.regs.r14.toBitVec t0.regs.r15.toBitVec t0.regs.rbx.toBitVec t0.regs.rbp.toBitVec t0.regs.r12.toBitVec t0.regs.r13.toBitVec (MStr w pk key ⋆ (Owned 8 (T - 8#64) ⋆ (Reserve e (T - 8#64) ⋆ (Owned 8 T ⋆ (Word n (T + 0x8#64) ⋆ (Eq (out.At (T + 0x10#64)) ⋆ (Owned 9 (T + 0x200f#64) ⋆ (Word p2 (T + 0x2018#64) ⋆ (Owned 8 (T + 0x2020#64) ⋆ (MStr w pb bucket ⋆ (MStr w pr region ⋆ (OStr w pe endpoint ⋆ (w.lib ⋆ (R ⋆ (OStr w p url))))))))))))))) _ hs hcs ra (mem_perm hm (by ac_rfl)) ?_
  intro s hcz hds hrs hax hm
  replace hm := word_owned (mem_perm (Q := Word t0.regs.rbx.toBitVec (T + 0x2028#64) ⋆ (Word t0.regs.rbp.toBitVec (T + 0x2030#64) ⋆ (Word t0.regs.r12.toBitVec (T + 0x2038#64) ⋆ (Word t0.regs.r13.toBitVec (T + 0x2040#64) ⋆ (RetCell ra (T + 0x2048#64) ⋆ (MStr w pk key ⋆ (Owned 8 (T - 8#64) ⋆ (Reserve e (T - 8#64) ⋆ (Owned 8 T ⋆ (Word n (T + 0x8#64) ⋆ (Eq (out.At (T + 0x10#64)) ⋆ (Owned 9 (T + 0x200f#64) ⋆ (Word p2 (T + 0x2018#64) ⋆ (Owned 8 (T + 0x2020#64) ⋆ (MStr w pb bucket ⋆ (MStr w pr region ⋆ (OStr w pe endpoint ⋆ (w.lib ⋆ (R ⋆ (OStr w p url)))))))))))))))))))) hm (by ac_rfl))
  replace hm := word_owned (mem_perm (Q := Word t0.regs.rbp.toBitVec (T + 0x2030#64) ⋆ (Owned 8 (T + 0x2028#64) ⋆ (Word t0.regs.r12.toBitVec (T + 0x2038#64) ⋆ (Word t0.regs.r13.toBitVec (T + 0x2040#64) ⋆ (RetCell ra (T + 0x2048#64) ⋆ (MStr w pk key ⋆ (Owned 8 (T - 8#64) ⋆ (Reserve e (T - 8#64) ⋆ (Owned 8 T ⋆ (Word n (T + 0x8#64) ⋆ (Eq (out.At (T + 0x10#64)) ⋆ (Owned 9 (T + 0x200f#64) ⋆ (Word p2 (T + 0x2018#64) ⋆ (Owned 8 (T + 0x2020#64) ⋆ (MStr w pb bucket ⋆ (MStr w pr region ⋆ (OStr w pe endpoint ⋆ (w.lib ⋆ (R ⋆ (OStr w p url)))))))))))))))))))) hm (by ac_rfl))
  replace hm := word_owned (mem_perm (Q := Word t0.regs.r12.toBitVec (T + 0x2038#64) ⋆ (Owned 8 (T + 0x2030#64) ⋆ (Owned 8 (T + 0x2028#64) ⋆ (Word t0.regs.r13.toBitVec (T + 0x2040#64) ⋆ (RetCell ra (T + 0x2048#64) ⋆ (MStr w pk key ⋆ (Owned 8 (T - 8#64) ⋆ (Reserve e (T - 8#64) ⋆ (Owned 8 T ⋆ (Word n (T + 0x8#64) ⋆ (Eq (out.At (T + 0x10#64)) ⋆ (Owned 9 (T + 0x200f#64) ⋆ (Word p2 (T + 0x2018#64) ⋆ (Owned 8 (T + 0x2020#64) ⋆ (MStr w pb bucket ⋆ (MStr w pr region ⋆ (OStr w pe endpoint ⋆ (w.lib ⋆ (R ⋆ (OStr w p url)))))))))))))))))))) hm (by ac_rfl))
  replace hm := word_owned (mem_perm (Q := Word t0.regs.r13.toBitVec (T + 0x2040#64) ⋆ (Owned 8 (T + 0x2038#64) ⋆ (Owned 8 (T + 0x2030#64) ⋆ (Owned 8 (T + 0x2028#64) ⋆ (RetCell ra (T + 0x2048#64) ⋆ (MStr w pk key ⋆ (Owned 8 (T - 8#64) ⋆ (Reserve e (T - 8#64) ⋆ (Owned 8 T ⋆ (Word n (T + 0x8#64) ⋆ (Eq (out.At (T + 0x10#64)) ⋆ (Owned 9 (T + 0x200f#64) ⋆ (Word p2 (T + 0x2018#64) ⋆ (Owned 8 (T + 0x2020#64) ⋆ (MStr w pb bucket ⋆ (MStr w pr region ⋆ (OStr w pe endpoint ⋆ (w.lib ⋆ (R ⋆ (OStr w p url)))))))))))))))))))) hm (by ac_rfl))
  replace hm := word_owned (mem_perm (Q := RetCell ra (T + 0x2048#64) ⋆ (Owned 8 (T + 0x2040#64) ⋆ (Owned 8 (T + 0x2038#64) ⋆ (Owned 8 (T + 0x2030#64) ⋆ (Owned 8 (T + 0x2028#64) ⋆ (MStr w pk key ⋆ (Owned 8 (T - 8#64) ⋆ (Reserve e (T - 8#64) ⋆ (Owned 8 T ⋆ (Word n (T + 0x8#64) ⋆ (Eq (out.At (T + 0x10#64)) ⋆ (Owned 9 (T + 0x200f#64) ⋆ (Word p2 (T + 0x2018#64) ⋆ (Owned 8 (T + 0x2020#64) ⋆ (MStr w pb bucket ⋆ (MStr w pr region ⋆ (OStr w pe endpoint ⋆ (w.lib ⋆ (R ⋆ (OStr w p url)))))))))))))))))))) hm (by ac_rfl))
  replace hm := word_owned (mem_perm (Q := Word n (T + 0x8#64) ⋆ (Owned 8 (T + 0x2048#64) ⋆ (Owned 8 (T + 0x2040#64) ⋆ (Owned 8 (T + 0x2038#64) ⋆ (Owned 8 (T + 0x2030#64) ⋆ (Owned 8 (T + 0x2028#64) ⋆ (MStr w pk key ⋆ (Owned 8 (T - 8#64) ⋆ (Reserve e (T - 8#64) ⋆ (Owned 8 T ⋆ (Eq (out.At (T + 0x10#64)) ⋆ (Owned 9 (T + 0x200f#64) ⋆ (Word p2 (T + 0x2018#64) ⋆ (Owned 8 (T + 0x2020#64) ⋆ (MStr w pb bucket ⋆ (MStr w pr region ⋆ (OStr w pe endpoint ⋆ (w.lib ⋆ (R ⋆ (OStr w p url)))))))))))))))))))) hm (by ac_rfl))
  replace hm := word_owned (mem_perm (Q := Word p2 (T + 0x2018#64) ⋆ (Owned 8 (T + 0x8#64) ⋆ (Owned 8 (T + 0x2048#64) ⋆ (Owned 8 (T + 0x2040#64) ⋆ (Owned 8 (T + 0x2038#64) ⋆ (Owned 8 (T + 0x2030#64) ⋆ (Owned 8 (T + 0x2028#64) ⋆ (MStr w pk key ⋆ (Owned 8 (T - 8#64) ⋆ (Reserve e (T - 8#64) ⋆ (Owned 8 T ⋆ (Eq (out.At (T + 0x10#64)) ⋆ (Owned 9 (T + 0x200f#64) ⋆ (Owned 8 (T + 0x2020#64) ⋆ (MStr w pb bucket ⋆ (MStr w pr region ⋆ (OStr w pe endpoint ⋆ (w.lib ⋆ (R ⋆ (OStr w p url)))))))))))))))))))) hm (by ac_rfl))
  replace hm := Owned.intro (n := 0x1fff) (mem_perm (Q := Eq (out.At (T + 0x10#64)) ⋆ (Owned 8 (T + 0x2018#64) ⋆ (Owned 8 (T + 0x8#64) ⋆ (Owned 8 (T + 0x2048#64) ⋆ (Owned 8 (T + 0x2040#64) ⋆ (Owned 8 (T + 0x2038#64) ⋆ (Owned 8 (T + 0x2030#64) ⋆ (Owned 8 (T + 0x2028#64) ⋆ (MStr w pk key ⋆ (Owned 8 (T - 8#64) ⋆ (Reserve e (T - 8#64) ⋆ (Owned 8 T ⋆ (Owned 9 (T + 0x200f#64) ⋆ (Owned 8 (T + 0x2020#64) ⋆ (MStr w pb bucket ⋆ (MStr w pr region ⋆ (OStr w pe endpoint ⋆ (w.lib ⋆ (R ⋆ (OStr w p url)))))))))))))))))))) hm (by ac_rfl)) hol
  refine hk s p url hu ((congrArg UInt64.toBitVec hax).trans hrax) hrs (hds.trans hdf) ⟨UInt64.eq_of_toBitVec_eq hcz.1, UInt64.eq_of_toBitVec_eq hcz.2.1, UInt64.eq_of_toBitVec_eq hcz.2.2.1, UInt64.eq_of_toBitVec_eq hcz.2.2.2.1, UInt64.eq_of_toBitVec_eq hcz.2.2.2.2.1, UInt64.eq_of_toBitVec_eq hcz.2.2.2.2.2⟩ ?_
  rw [url_frame e T he]; exact mem_perm hm (by ac_rfl)

theorem amz : ascii ".amazonaws.com/" = ascii ".amazonaws.com" ++ [0x2F] := by decide

theorem mstr_ne (w : World) {p : BitVec 64} {s : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ MStr w p s ⋆ R) : p ≠ 0#64 := (sep_fact h).1

/-- The formatting of the URL in `build_url`, and its return. -/
theorem url_print (ext : Program) [WellFormedLayout (readRangeAsm ++ (buildUrlAsm ++ ext))] (w : World) {e : Nat} (he : e ≤ 2 ^ 32)
    (t t0 : MachineData) (ra : Int64) (T pb pk pr pe n : BitVec 64) (bucket key region out : List UInt8)
    (endpoint : Option (List UInt8)) (R : Mem 64 → Prop) (post : MachineState → Prop)
    (z4 : key.length < 2 ^ 32) (hpk : pk ≠ 0#64) (hol : out.length = 0x1fff)
    (hs : t.regs.rsp.toBitVec = T) (hdf : t.df = false)
    (hcs : CS t pr pk pe pb t0.regs.r14.toBitVec t0.regs.r15.toBitVec)
    (ou : OutsideUrl w (buildUrlAsm ++ ext) e) (hlit : w.Lit ((pcAt (buildUrlAsm ++ ext) 221).toBitVec + 0x5c3d#64) (ascii "https://%s.s3.%s.amazonaws.com/%s"))
    (hal : T.toNat % 16 = 0) (z1 : 0 ∉ bucket) (z3 : 0 ∉ region) (pad : List UInt8) (hout : out = encodeBytes key ++ 0 :: pad)
    (hm : t.dmem =⋆ Owned 8 (T - 8#64) ⋆ (Reserve e (T - 8#64) ⋆ (Word t0.regs.rbx.toBitVec (T + 0x2028#64) ⋆ (Word t0.regs.rbp.toBitVec (T + 0x2030#64) ⋆ (Word t0.regs.r12.toBitVec (T + 0x2038#64) ⋆ (Word t0.regs.r13.toBitVec (T + 0x2040#64) ⋆ (RetCell ra (T + 0x2048#64) ⋆ (Owned 8 T ⋆ (Word n (T + 0x8#64) ⋆ (Eq (out.At (T + 0x10#64)) ⋆ (Owned 9 (T + 0x200f#64) ⋆ (Word 0#64 (T + 0x2018#64) ⋆ (Owned 8 (T + 0x2020#64) ⋆ (Eq (key.At pk) ⋆ (Eq (([0] : List UInt8).At (pk + .ofNat 64 key.length)) ⋆ (w.Alloc pk (key ++ [0]).length ⋆ (MStr w pb bucket ⋆ (MStr w pr region ⋆ (OStr w pe endpoint ⋆ (w.lib ⋆ (R)))))))))))))))))))))
    (hk : ∀ (s : MachineData) (p : BitVec 64) (url : Option (List UInt8)),
      ((url = none ∧ (w.Fails ∨ 0x1fff ≤ (encodeBytes key).length)) ∨ url = some (objectUrl bucket key region)) → s.regs.rax.toBitVec = p →
      s.regs.rsp.toBitVec = T + 0x2050#64 → s.df = false → SavedRegs t0 s →
      (s.dmem =⋆ Owned 8 (T + 0x2048#64) ⋆ (Reserve (e + 0x2050) (T + 0x2048#64) ⋆ ((OStr w p url ⋆ (MStr w pb bucket ⋆ (MStr w pk key ⋆ (MStr w pr region ⋆ (OStr w pe endpoint))))) ⋆ (w.lib ⋆ R)))) → post ⟨s, ra⟩) :
    Runs (buildUrlAsm ++ ext) t (pcAt (buildUrlAsm ++ ext) 212) post := by
  subst hout
  have hpr := mstr_ne w (mem_perm (Q := MStr w pr region ⋆ (Owned 8 (T - 8#64) ⋆ (Reserve e (T - 8#64) ⋆ (Word t0.regs.rbx.toBitVec (T + 0x2028#64) ⋆ (Word t0.regs.rbp.toBitVec (T + 0x2030#64) ⋆ (Word t0.regs.r12.toBitVec (T + 0x2038#64) ⋆ (Word t0.regs.r13.toBitVec (T + 0x2040#64) ⋆ (RetCell ra (T + 0x2048#64) ⋆ (Owned 8 T ⋆ (Word n (T + 0x8#64) ⋆ (Eq ((encodeBytes key ++ 0 :: pad).At (T + 0x10#64)) ⋆ (Owned 9 (T + 0x200f#64) ⋆ (Word 0#64 (T + 0x2018#64) ⋆ (Owned 8 (T + 0x2020#64) ⋆ (Eq (key.At pk) ⋆ (Eq (([0] : List UInt8).At (pk + .ofNat 64 key.length)) ⋆ (w.Alloc pk (key ++ [0]).length ⋆ (MStr w pb bucket ⋆ (OStr w pe endpoint ⋆ (w.lib ⋆ (R))))))))))))))))))))) hm (by ac_rfl))
  refine from_212 ext t T pr pk pe pb t0.regs.r14.toBitVec t0.regs.r15.toBitVec  (Owned 8 (T - 8#64) ⋆ (Reserve e (T - 8#64) ⋆ (Word t0.regs.rbx.toBitVec (T + 0x2028#64) ⋆ (Word t0.regs.rbp.toBitVec (T + 0x2030#64) ⋆ (Word t0.regs.r12.toBitVec (T + 0x2038#64) ⋆ (Word t0.regs.r13.toBitVec (T + 0x2040#64) ⋆ (RetCell ra (T + 0x2048#64) ⋆ (Owned 8 T ⋆ (Word n (T + 0x8#64) ⋆ (Eq ((encodeBytes key ++ 0 :: pad).At (T + 0x10#64)) ⋆ (Owned 9 (T + 0x200f#64) ⋆ (Word 0#64 (T + 0x2018#64) ⋆ (Owned 8 (T + 0x2020#64) ⋆ (Eq (key.At pk) ⋆ (Eq (([0] : List UInt8).At (pk + .ofNat 64 key.length)) ⋆ (w.Alloc pk (key ++ [0]).length ⋆ (MStr w pb bucket ⋆ (MStr w pr region ⋆ (OStr w pe endpoint ⋆ (w.lib ⋆ (R))))))))))))))))))))) _ hs hcs hpr (mem_perm hm (by ac_rfl)) ?_
  intro u hcu hdu hur  hum
  replace hdu := hdu.trans hdf
  replace hm := hum
  replace hcs := hcu
  replace hdf := hdu
  have hs := hur
  clear hum hcu hdu hur
  refine from_216 ext u T pr pk pe pb t0.regs.r14.toBitVec t0.regs.r15.toBitVec  (Reserve e (T - 8#64) ⋆ (Word t0.regs.rbx.toBitVec (T + 0x2028#64) ⋆ (Word t0.regs.rbp.toBitVec (T + 0x2030#64) ⋆ (Word t0.regs.r12.toBitVec (T + 0x2038#64) ⋆ (Word t0.regs.r13.toBitVec (T + 0x2040#64) ⋆ (RetCell ra (T + 0x2048#64) ⋆ (Owned 8 T ⋆ (Word n (T + 0x8#64) ⋆ (Eq ((encodeBytes key ++ 0 :: pad).At (T + 0x10#64)) ⋆ (Owned 9 (T + 0x200f#64) ⋆ (Word 0#64 (T + 0x2018#64) ⋆ (Owned 8 (T + 0x2020#64) ⋆ (Eq (key.At pk) ⋆ (Eq (([0] : List UInt8).At (pk + .ofNat 64 key.length)) ⋆ (w.Alloc pk (key ++ [0]).length ⋆ (MStr w pb bucket ⋆ (MStr w pr region ⋆ (OStr w pe endpoint ⋆ (w.lib ⋆ (R)))))))))))))))))))) _ hs hcs  (mem_perm hm (by ac_rfl)) ?_
  intro u hcu hdu hur f1 f2 f3 f4 f5 hum
  replace hdu := hdu.trans hdf
  replace hum := mem_perm (Q := RetCell (pcAt (buildUrlAsm ++ ext) 223) (T - 8#64) ⋆ (Reserve e (T - 8#64) ⋆ ((Word 0#64 (T + 0x2018#64) ⋆ (MStr w pb bucket ⋆ (MStr w pr region ⋆ (Eq ((encodeBytes key ++ 0 :: pad).At (T + 0x10#64)))))) ⋆ (w.lib ⋆ (Word t0.regs.rbx.toBitVec (T + 0x2028#64) ⋆ (Word t0.regs.rbp.toBitVec (T + 0x2030#64) ⋆ (Word t0.regs.r12.toBitVec (T + 0x2038#64) ⋆ (Word t0.regs.r13.toBitVec (T + 0x2040#64) ⋆ (RetCell ra (T + 0x2048#64) ⋆ (Owned 8 T ⋆ (Word n (T + 0x8#64) ⋆ (Owned 9 (T + 0x200f#64) ⋆ (Owned 8 (T + 0x2020#64) ⋆ (Eq (key.At pk) ⋆ (Eq (([0] : List UInt8).At (pk + .ofNat 64 key.length)) ⋆ (w.Alloc pk (key ++ [0]).length ⋆ (OStr w pe endpoint ⋆ (R)))))))))))))))))) hum (by ac_rfl)
  refine call_fn (P := Word 0#64 (T + 0x2018#64) ⋆ (MStr w pb bucket ⋆ (MStr w pr region ⋆ (Eq ((encodeBytes key ++ 0 :: pad).At (T + 0x10#64)))))) (R := Word t0.regs.rbx.toBitVec (T + 0x2028#64) ⋆ (Word t0.regs.rbp.toBitVec (T + 0x2030#64) ⋆ (Word t0.regs.r12.toBitVec (T + 0x2038#64) ⋆ (Word t0.regs.r13.toBitVec (T + 0x2040#64) ⋆ (RetCell ra (T + 0x2048#64) ⋆ (Owned 8 T ⋆ (Word n (T + 0x8#64) ⋆ (Owned 9 (T + 0x200f#64) ⋆ (Owned 8 (T + 0x2020#64) ⋆ (Eq (key.At pk) ⋆ (Eq (([0] : List UInt8).At (pk + .ofNat 64 key.length)) ⋆ (w.Alloc pk (key ++ [0]).length ⋆ (OStr w pe endpoint ⋆ (R)))))))))))))) (ou.asprintf bucket region (encodeBytes key) pad z1 z3 (fun h => (encodeBytes_clean key 0 h).2.2 rfl)) hal hur hdu (⟨by rw [f2]; exact hlit, by rw [f1, f3, f4, f5]⟩) hum ?_
  intro t2 Q hQ hsv hdf hs hm
  replace hcs := hcu.saved hsv
  obtain ⟨p, url, hu, hQ⟩ := hQ
  rw [f1, f3, f4, f5] at hQ
  rw [hQ] at hm
  clear hQ hsv hcu hdu hur hum
  refine from_223 ext t2 T pr pk pe pb t0.regs.r14.toBitVec t0.regs.r15.toBitVec p (OStr w p url ⋆ (MStr w pb bucket ⋆ (MStr w pr region ⋆ (Eq ((encodeBytes key ++ 0 :: pad).At (T + 0x10#64)) ⋆ (Owned 8 (T - 8#64) ⋆ (Reserve e (T - 8#64) ⋆ (Word t0.regs.rbx.toBitVec (T + 0x2028#64) ⋆ (Word t0.regs.rbp.toBitVec (T + 0x2030#64) ⋆ (Word t0.regs.r12.toBitVec (T + 0x2038#64) ⋆ (Word t0.regs.r13.toBitVec (T + 0x2040#64) ⋆ (RetCell ra (T + 0x2048#64) ⋆ (Owned 8 T ⋆ (Word n (T + 0x8#64) ⋆ (Owned 9 (T + 0x200f#64) ⋆ (Owned 8 (T + 0x2020#64) ⋆ (Eq (key.At pk) ⋆ (Eq (([0] : List UInt8).At (pk + .ofNat 64 key.length)) ⋆ (w.Alloc pk (key ++ [0]).length ⋆ (OStr w pe endpoint ⋆ (w.lib ⋆ (R))))))))))))))))))))) _ hs hcs  (mem_perm hm (by ac_rfl)) ?_
  intro u hcu hdu hur hrax hum
  replace hdu := hdu.trans hdf
  replace hm := hum
  replace hcs := hcu
  replace hdf := hdu
  have hs := hur
  clear hum hcu hdu hur
  refine url_done ext w he u t0 ra T pb pk pr pe n bucket key region _ endpoint R post z4 hpk hol hs hdf hcs p p url ?_ hrax (mem_perm hm (by ac_rfl)) hk
  rcases hu with hu | hu
  · exact .inl ⟨hu.1, .inl hu.2⟩
  · exact .inr (hu.trans (by rw [objectUrl, amz]; simp only [List.append_assoc, List.cons_append, List.nil_append]))

theorem null_eq (w : World) {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64} (h : m =⋆ OStr w p none ⋆ R) : p = 0#64 := (sep_fact h).1

theorem mstr_nil (w : World) {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64} :
    (m =⋆ MStr w p [] ⋆ R) ↔ p ≠ 0#64 ∧ (m =⋆ Eq (([0] : List UInt8).At p) ⋆ (w.Alloc p 1 ⋆ R)) := by
  constructor
  · intro hm
    obtain ⟨hp, hm⟩ := sep_fact hm
    exact ⟨hp, mem_perm hm (sep_assoc _ _ _)⟩
  · rintro ⟨hp, hm⟩
    exact sep_mono (fun _ hx => ⟨hp, hx⟩) (fun _ h => h)
      (mem_perm (Q := (Eq (([0] : List UInt8).At p) ⋆ w.Alloc p 1) ⋆ R) hm (sep_assoc _ _ _).symm)

/-- `build_url` from entry to return. -/
theorem url_run (ext : Program) [WellFormedLayout (readRangeAsm ++ (buildUrlAsm ++ ext))] (w : World) {e : Nat} (he : e ≤ 2 ^ 32)
    (t0 : MachineData) (ra : Int64) (T pb pk pr pe : BitVec 64) (bucket key region : List UInt8)
    (endpoint : Option (List UInt8)) (R : Mem 64 → Prop) (post : MachineState → Prop)
    (z1 : 0 ∉ bucket) (z2 : 0 ∉ key) (z3 : 0 ∉ region) (z4 : key.length < 2 ^ 32) (hep : endpoint = none ∨ endpoint = some [])
    (enc : Encodes w (buildUrlAsm ++ ext) e) (ou : OutsideUrl w (buildUrlAsm ++ ext) e) (hlit : w.Lit ((pcAt (buildUrlAsm ++ ext) 221).toBitVec + 0x5c3d#64) (ascii "https://%s.s3.%s.amazonaws.com/%s"))
    (hal : T.toNat % 16 = 0) (hs0 : t0.regs.rsp.toBitVec = T + 0x2048#64) (hdf : t0.df = false)
    (e4 : t0.regs.rdi.toBitVec = pb) (e2 : t0.regs.rsi.toBitVec = pk) (e1 : t0.regs.rdx.toBitVec = pr) (e3 : t0.regs.rcx.toBitVec = pe)
    (hm : t0.dmem =⋆ Reserve e (T - 8#64) ⋆ (Owned 8 (T - 8#64) ⋆ (Owned 8 T ⋆ (Owned 8 (T + 0x8#64) ⋆ (Owned 0x1fff (T + 0x10#64) ⋆ (Owned 9 (T + 0x200f#64) ⋆ (Owned 8 (T + 0x2018#64) ⋆ (Owned 8 (T + 0x2020#64) ⋆ (Owned 8 (T + 0x2028#64) ⋆ (Owned 8 (T + 0x2030#64) ⋆ (Owned 8 (T + 0x2038#64) ⋆ (Owned 8 (T + 0x2040#64) ⋆ (RetCell ra (T + 0x2048#64) ⋆ (MStr w pb bucket ⋆ (MStr w pk key ⋆ (MStr w pr region ⋆ (OStr w pe endpoint ⋆ (w.lib ⋆ (R)))))))))))))))))))
    (hk : ∀ (s : MachineData) (p : BitVec 64) (url : Option (List UInt8)),
      ((url = none ∧ (w.Fails ∨ 0x1fff ≤ (encodeBytes key).length)) ∨ url = some (objectUrl bucket key region)) → s.regs.rax.toBitVec = p →
      s.regs.rsp.toBitVec = T + 0x2050#64 → s.df = false → SavedRegs t0 s →
      (s.dmem =⋆ Owned 8 (T + 0x2048#64) ⋆ (Reserve (e + 0x2050) (T + 0x2048#64) ⋆ ((OStr w p url ⋆ (MStr w pb bucket ⋆ (MStr w pk key ⋆ (MStr w pr region ⋆ (OStr w pe endpoint))))) ⋆ (w.lib ⋆ R)))) → post ⟨s, ra⟩) :
    Runs (buildUrlAsm ++ ext) t0 (pcAt (buildUrlAsm ++ ext) 186) post := by
  have hcs : CS t0 t0.regs.rbx.toBitVec t0.regs.rbp.toBitVec t0.regs.r12.toBitVec t0.regs.r13.toBitVec t0.regs.r14.toBitVec t0.regs.r15.toBitVec := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine from_186 ext t0 T t0.regs.rbx.toBitVec t0.regs.rbp.toBitVec t0.regs.r12.toBitVec t0.regs.r13.toBitVec t0.regs.r14.toBitVec t0.regs.r15.toBitVec  (Reserve e (T - 8#64) ⋆ (Owned 8 T ⋆ (Owned 0x1fff (T + 0x10#64) ⋆ (Owned 9 (T + 0x200f#64) ⋆ (Owned 8 (T + 0x2020#64) ⋆ (RetCell ra (T + 0x2048#64) ⋆ (MStr w pb bucket ⋆ (MStr w pk key ⋆ (MStr w pr region ⋆ (OStr w pe endpoint ⋆ (w.lib ⋆ (R)))))))))))) _ hs0 hcs  (mem_perm hm (by ac_rfl)) ?_
  intro u hcu hdu hur f1 hum
  replace hdu := hdu.trans hdf
  rw [e1, e2, e3, e4] at hcu
  rw [e2] at f1
  replace hum := mem_perm (Q := RetCell (pcAt (buildUrlAsm ++ ext) 200) (T - 8#64) ⋆ (Reserve e (T - 8#64) ⋆ ((MStr w pk key) ⋆ (w.lib ⋆ (Word t0.regs.r13.toBitVec (T + 0x2040#64) ⋆ (Word t0.regs.r12.toBitVec (T + 0x2038#64) ⋆ (Word t0.regs.rbp.toBitVec (T + 0x2030#64) ⋆ (Word t0.regs.rbx.toBitVec (T + 0x2028#64) ⋆ (Word 0#64 (T + 0x2018#64) ⋆ (Word 0#64 (T + 0x8#64) ⋆ (Owned 8 T ⋆ (Owned 0x1fff (T + 0x10#64) ⋆ (Owned 9 (T + 0x200f#64) ⋆ (Owned 8 (T + 0x2020#64) ⋆ (RetCell ra (T + 0x2048#64) ⋆ (MStr w pb bucket ⋆ (MStr w pr region ⋆ (OStr w pe endpoint ⋆ (R))))))))))))))))))) hum (by ac_rfl)
  refine call_fn (P := MStr w pk key) (R := Word t0.regs.r13.toBitVec (T + 0x2040#64) ⋆ (Word t0.regs.r12.toBitVec (T + 0x2038#64) ⋆ (Word t0.regs.rbp.toBitVec (T + 0x2030#64) ⋆ (Word t0.regs.rbx.toBitVec (T + 0x2028#64) ⋆ (Word 0#64 (T + 0x2018#64) ⋆ (Word 0#64 (T + 0x8#64) ⋆ (Owned 8 T ⋆ (Owned 0x1fff (T + 0x10#64) ⋆ (Owned 9 (T + 0x200f#64) ⋆ (Owned 8 (T + 0x2020#64) ⋆ (RetCell ra (T + 0x2048#64) ⋆ (MStr w pb bucket ⋆ (MStr w pr region ⋆ (OStr w pe endpoint ⋆ (R))))))))))))))) (ou.strlen key z2) hal hur hdu (by rw [f1]) hum ?_
  intro t1 Q hQ hsv hdf hs hm
  replace hcs := hcu.saved hsv
  obtain ⟨hlen, hQ⟩ := hQ
  rw [f1] at hQ
  rw [hQ] at hm
  clear hQ hsv hcu hdu hur hum
  obtain ⟨hpk, hm2⟩ := (mstr_split w z4).mp (mem_perm (Q := MStr w pk key ⋆ (Word t0.regs.r13.toBitVec (T + 0x2040#64) ⋆ (Word t0.regs.r12.toBitVec (T + 0x2038#64) ⋆ (Word t0.regs.rbp.toBitVec (T + 0x2030#64) ⋆ (Word t0.regs.rbx.toBitVec (T + 0x2028#64) ⋆ (Word 0#64 (T + 0x2018#64) ⋆ (Word 0#64 (T + 0x8#64) ⋆ (Owned 8 (T - 8#64) ⋆ (Reserve e (T - 8#64) ⋆ (Owned 8 T ⋆ (Owned 0x1fff (T + 0x10#64) ⋆ (Owned 9 (T + 0x200f#64) ⋆ (Owned 8 (T + 0x2020#64) ⋆ (RetCell ra (T + 0x2048#64) ⋆ (MStr w pb bucket ⋆ (MStr w pr region ⋆ (OStr w pe endpoint ⋆ (w.lib ⋆ (R))))))))))))))))))) hm (by ac_rfl))
  replace hm := hm2; clear hm2
  refine from_200 ext t1 T pr pk pe pb t0.regs.r14.toBitVec t0.regs.r15.toBitVec  (Eq (key.At pk) ⋆ (Eq (([0] : List UInt8).At (pk + .ofNat 64 key.length)) ⋆ (w.Alloc pk (key ++ [0]).length ⋆ (Word t0.regs.r13.toBitVec (T + 0x2040#64) ⋆ (Word t0.regs.r12.toBitVec (T + 0x2038#64) ⋆ (Word t0.regs.rbp.toBitVec (T + 0x2030#64) ⋆ (Word t0.regs.rbx.toBitVec (T + 0x2028#64) ⋆ (Word 0#64 (T + 0x2018#64) ⋆ (Word 0#64 (T + 0x8#64) ⋆ (Reserve e (T - 8#64) ⋆ (Owned 8 T ⋆ (Owned 0x1fff (T + 0x10#64) ⋆ (Owned 9 (T + 0x200f#64) ⋆ (Owned 8 (T + 0x2020#64) ⋆ (RetCell ra (T + 0x2048#64) ⋆ (MStr w pb bucket ⋆ (MStr w pr region ⋆ (OStr w pe endpoint ⋆ (w.lib ⋆ (R)))))))))))))))))))) _ hs hcs  (mem_perm hm (by ac_rfl)) ?_
  intro u hcu hdu hur f1 f2 f3 f4 f5 hum
  replace hdu := hdu.trans hdf
  replace hum := mem_perm (Q := RetCell (pcAt (buildUrlAsm ++ ext) 206) (T - 8#64) ⋆ (Reserve e (T - 8#64) ⋆ ((Eq (key.At pk) ⋆ (Owned 0x1fff (T + 0x10#64) ⋆ (Word 0#64 (T + 0x8#64)))) ⋆ (w.lib ⋆ (Eq (([0] : List UInt8).At (pk + .ofNat 64 key.length)) ⋆ (w.Alloc pk (key ++ [0]).length ⋆ (Word t0.regs.r13.toBitVec (T + 0x2040#64) ⋆ (Word t0.regs.r12.toBitVec (T + 0x2038#64) ⋆ (Word t0.regs.rbp.toBitVec (T + 0x2030#64) ⋆ (Word t0.regs.rbx.toBitVec (T + 0x2028#64) ⋆ (Word 0#64 (T + 0x2018#64) ⋆ (Owned 8 T ⋆ (Owned 9 (T + 0x200f#64) ⋆ (Owned 8 (T + 0x2020#64) ⋆ (RetCell ra (T + 0x2048#64) ⋆ (MStr w pb bucket ⋆ (MStr w pr region ⋆ (OStr w pe endpoint ⋆ (R))))))))))))))))))) hum (by ac_rfl)
  refine call_fn (P := Eq (key.At pk) ⋆ (Owned 0x1fff (T + 0x10#64) ⋆ (Word 0#64 (T + 0x8#64)))) (R := Eq (([0] : List UInt8).At (pk + .ofNat 64 key.length)) ⋆ (w.Alloc pk (key ++ [0]).length ⋆ (Word t0.regs.r13.toBitVec (T + 0x2040#64) ⋆ (Word t0.regs.r12.toBitVec (T + 0x2038#64) ⋆ (Word t0.regs.rbp.toBitVec (T + 0x2030#64) ⋆ (Word t0.regs.rbx.toBitVec (T + 0x2028#64) ⋆ (Word 0#64 (T + 0x2018#64) ⋆ (Owned 8 T ⋆ (Owned 9 (T + 0x200f#64) ⋆ (Owned 8 (T + 0x2020#64) ⋆ (RetCell ra (T + 0x2048#64) ⋆ (MStr w pb bucket ⋆ (MStr w pr region ⋆ (OStr w pe endpoint ⋆ (R))))))))))))))) (enc key 0x1fff 0#64 z4 (by omega)) hal hur hdu (⟨f2.trans hlen, f4, by rw [f1, f3, f5]⟩) hum ?_
  intro t2 Q hQ hsv hdf hs hm
  replace hcs := hcu.saved hsv
  obtain ⟨out, n, hol, henc, hfull, hQ⟩ := hQ
  rw [f1, f3, f5] at hQ
  rw [hQ] at hm
  clear hQ hsv hcu hdu hur hum
  refine from_206 ext t2 T pr pk pe pb t0.regs.r14.toBitVec t0.regs.r15.toBitVec  (Eq (key.At pk) ⋆ (Eq (out.At (T + 0x10#64)) ⋆ (Word n (T + 0x8#64) ⋆ (Owned 8 (T - 8#64) ⋆ (Eq (([0] : List UInt8).At (pk + .ofNat 64 key.length)) ⋆ (w.Alloc pk (key ++ [0]).length ⋆ (Word t0.regs.r13.toBitVec (T + 0x2040#64) ⋆ (Word t0.regs.r12.toBitVec (T + 0x2038#64) ⋆ (Word t0.regs.rbp.toBitVec (T + 0x2030#64) ⋆ (Word t0.regs.rbx.toBitVec (T + 0x2028#64) ⋆ (Word 0#64 (T + 0x2018#64) ⋆ (Reserve e (T - 8#64) ⋆ (Owned 8 T ⋆ (Owned 9 (T + 0x200f#64) ⋆ (Owned 8 (T + 0x2020#64) ⋆ (RetCell ra (T + 0x2048#64) ⋆ (MStr w pb bucket ⋆ (MStr w pr region ⋆ (OStr w pe endpoint ⋆ (w.lib ⋆ (R))))))))))))))))))))) _ hs hcs  (mem_perm hm (by ac_rfl)) ?_
  intro u hcu hdu hur  hum
  replace hdu := hdu.trans hdf
  split
  · rename_i hz
    replace hm := hum
    replace hcs := hcu
    replace hdf := hdu
    have hs := hur
    clear hum hcu hdu hur
    refine from_240 ext u T pr pk pe pb t0.regs.r14.toBitVec t0.regs.r15.toBitVec  (Eq (key.At pk) ⋆ (Eq (out.At (T + 0x10#64)) ⋆ (Word n (T + 0x8#64) ⋆ (Owned 8 (T - 8#64) ⋆ (Eq (([0] : List UInt8).At (pk + .ofNat 64 key.length)) ⋆ (w.Alloc pk (key ++ [0]).length ⋆ (Word t0.regs.r13.toBitVec (T + 0x2040#64) ⋆ (Word t0.regs.r12.toBitVec (T + 0x2038#64) ⋆ (Word t0.regs.rbp.toBitVec (T + 0x2030#64) ⋆ (Word t0.regs.rbx.toBitVec (T + 0x2028#64) ⋆ (Word 0#64 (T + 0x2018#64) ⋆ (Reserve e (T - 8#64) ⋆ (Owned 8 T ⋆ (Owned 9 (T + 0x200f#64) ⋆ (Owned 8 (T + 0x2020#64) ⋆ (RetCell ra (T + 0x2048#64) ⋆ (MStr w pb bucket ⋆ (MStr w pr region ⋆ (OStr w pe endpoint ⋆ (w.lib ⋆ (R))))))))))))))))))))) _ hs hcs  (mem_perm hm (by ac_rfl)) ?_
    intro u hcu hdu hur hrax hum
    replace hdu := hdu.trans hdf
    replace hm := hum
    replace hcs := hcu
    replace hdf := hdu
    have hs := hur
    clear hum hcu hdu hur
    replace hm := null_str w hm
    exact url_done ext w he u t0 ra T pb pk pr pe n bucket key region out endpoint R post z4 hpk hol hs hdf hcs 0#64 0#64 none (.inl ⟨rfl, .inr (hfull hz)⟩) hrax (mem_perm hm (by ac_rfl)) hk
  · rename_i hz
    obtain ⟨pad, hout⟩ := henc (Decidable.not_not.mp hz)
    replace hm := hum
    replace hcs := hcu
    replace hdf := hdu
    have hs := hur
    clear hum hcu hdu hur
    refine from_208 ext u T pr pk pe pb t0.regs.r14.toBitVec t0.regs.r15.toBitVec  (Eq (key.At pk) ⋆ (Eq (out.At (T + 0x10#64)) ⋆ (Word n (T + 0x8#64) ⋆ (Owned 8 (T - 8#64) ⋆ (Eq (([0] : List UInt8).At (pk + .ofNat 64 key.length)) ⋆ (w.Alloc pk (key ++ [0]).length ⋆ (Word t0.regs.r13.toBitVec (T + 0x2040#64) ⋆ (Word t0.regs.r12.toBitVec (T + 0x2038#64) ⋆ (Word t0.regs.rbp.toBitVec (T + 0x2030#64) ⋆ (Word t0.regs.rbx.toBitVec (T + 0x2028#64) ⋆ (Word 0#64 (T + 0x2018#64) ⋆ (Reserve e (T - 8#64) ⋆ (Owned 8 T ⋆ (Owned 9 (T + 0x200f#64) ⋆ (Owned 8 (T + 0x2020#64) ⋆ (RetCell ra (T + 0x2048#64) ⋆ (MStr w pb bucket ⋆ (MStr w pr region ⋆ (OStr w pe endpoint ⋆ (w.lib ⋆ (R))))))))))))))))))))) _ hs hcs  (mem_perm hm (by ac_rfl)) ?_
    intro u hcu hdu hur  hum
    replace hdu := hdu.trans hdf
    split
    · skip
      replace hm := hum
      replace hcs := hcu
      replace hdf := hdu
      have hs := hur
      clear hum hcu hdu hur
      exact url_print ext w he u t0 ra T pb pk pr pe n bucket key region out endpoint R post z4 hpk hol hs hdf hcs ou hlit hal z1 z3 pad hout (mem_perm hm (by ac_rfl)) hk
    · rename_i hne
      replace hm := hum
      replace hcs := hcu
      replace hdf := hdu
      have hs := hur
      clear hum hcu hdu hur
      rcases hep with rfl | rfl
      · exact absurd (null_eq w (mem_perm (Q := OStr w pe none ⋆ (Eq (key.At pk) ⋆ (Eq (out.At (T + 0x10#64)) ⋆ (Word n (T + 0x8#64) ⋆ (Owned 8 (T - 8#64) ⋆ (Eq (([0] : List UInt8).At (pk + .ofNat 64 key.length)) ⋆ (w.Alloc pk (key ++ [0]).length ⋆ (Word t0.regs.r13.toBitVec (T + 0x2040#64) ⋆ (Word t0.regs.r12.toBitVec (T + 0x2038#64) ⋆ (Word t0.regs.rbp.toBitVec (T + 0x2030#64) ⋆ (Word t0.regs.rbx.toBitVec (T + 0x2028#64) ⋆ (Word 0#64 (T + 0x2018#64) ⋆ (Reserve e (T - 8#64) ⋆ (Owned 8 T ⋆ (Owned 9 (T + 0x200f#64) ⋆ (Owned 8 (T + 0x2020#64) ⋆ (RetCell ra (T + 0x2048#64) ⋆ (MStr w pb bucket ⋆ (MStr w pr region ⋆ (w.lib ⋆ (R))))))))))))))))))))) hm (by ac_rfl))) hne
      · have hm3 := (mstr_nil w).mp (mem_perm (Q := MStr w pe [] ⋆ (Eq (key.At pk) ⋆ (Eq (out.At (T + 0x10#64)) ⋆ (Word n (T + 0x8#64) ⋆ (Owned 8 (T - 8#64) ⋆ (Eq (([0] : List UInt8).At (pk + .ofNat 64 key.length)) ⋆ (w.Alloc pk (key ++ [0]).length ⋆ (Word t0.regs.r13.toBitVec (T + 0x2040#64) ⋆ (Word t0.regs.r12.toBitVec (T + 0x2038#64) ⋆ (Word t0.regs.rbp.toBitVec (T + 0x2030#64) ⋆ (Word t0.regs.rbx.toBitVec (T + 0x2028#64) ⋆ (Word 0#64 (T + 0x2018#64) ⋆ (Reserve e (T - 8#64) ⋆ (Owned 8 T ⋆ (Owned 9 (T + 0x200f#64) ⋆ (Owned 8 (T + 0x2020#64) ⋆ (RetCell ra (T + 0x2048#64) ⋆ (MStr w pb bucket ⋆ (MStr w pr region ⋆ (w.lib ⋆ (R))))))))))))))))))))) hm (by show _ = _; rw [show OStr w pe (some []) = MStr w pe [] from rfl]; ac_rfl))
        refine from_210 ext u T pr pk pe pb t0.regs.r14.toBitVec t0.regs.r15.toBitVec (w.Alloc pe 1 ⋆ (Eq (key.At pk) ⋆ (Eq (out.At (T + 0x10#64)) ⋆ (Word n (T + 0x8#64) ⋆ (Owned 8 (T - 8#64) ⋆ (Eq (([0] : List UInt8).At (pk + .ofNat 64 key.length)) ⋆ (w.Alloc pk (key ++ [0]).length ⋆ (Word t0.regs.r13.toBitVec (T + 0x2040#64) ⋆ (Word t0.regs.r12.toBitVec (T + 0x2038#64) ⋆ (Word t0.regs.rbp.toBitVec (T + 0x2030#64) ⋆ (Word t0.regs.rbx.toBitVec (T + 0x2028#64) ⋆ (Word 0#64 (T + 0x2018#64) ⋆ (Reserve e (T - 8#64) ⋆ (Owned 8 T ⋆ (Owned 9 (T + 0x200f#64) ⋆ (Owned 8 (T + 0x2020#64) ⋆ (RetCell ra (T + 0x2048#64) ⋆ (MStr w pb bucket ⋆ (MStr w pr region ⋆ (w.lib ⋆ (R))))))))))))))))))))) _ hs hcs hm3.2 ?_
        intro u hcu hdu hur hum
        replace hum := (mstr_nil w).mpr ⟨hm3.1, hum⟩
        replace hdu := hdu.trans hdf
        clear hm3
        replace hm := hum
        replace hcs := hcu
        replace hdf := hdu
        have hs := hur
        clear hum hcu hdu hur
        exact url_print ext w he u t0 ra T pb pk pr pe n bucket key region out (some []) R post z4 hpk hol hs hdf hcs ou hlit hal z1 z3 pad hout (mem_perm hm (by rw [show OStr w pe (some []) = MStr w pe [] from rfl]; ac_rfl)) hk

set_option maxRecDepth 8000 in
theorem build_url_entry (ext : Program) [WellFormedLayout (readRangeAsm ++ (buildUrlAsm ++ ext))] : entry (buildUrlAsm ++ ext) "build_url" = pcAt (buildUrlAsm ++ ext) 186 :=
  Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf (by
    rfl))

/-- **The compiled `build_url` makes the object's URL**, or returns null. -/
theorem build_url_correct (ext : Program) [WellFormedLayout (readRangeAsm ++ (buildUrlAsm ++ ext))] (w : World) {e : Nat} (he : e ≤ 2 ^ 32)
    (enc : Encodes w (buildUrlAsm ++ ext) e) (ou : OutsideUrl w (buildUrlAsm ++ ext) e) (hlit : w.Lit ((pcAt (buildUrlAsm ++ ext) 221).toBitVec + 0x5c3d#64) (ascii "https://%s.s3.%s.amazonaws.com/%s")) : BuildUrl w (buildUrlAsm ++ ext) (e + 0x2050) := by
  intro bucket key region endpoint z1 z2 z3 z4 hep t ra P R hP ⟨hal, hdf, hm⟩
  subst hP
  obtain ⟨T, hT⟩ : ∃ T, T = t.regs.rsp.toBitVec - 0x2048#64 := ⟨_, rfl⟩
  have hE : t.regs.rsp.toBitVec = T + 0x2048#64 := by rw [hT]; exact (BitVec.sub_add_cancel _ _).symm
  have hal' : T.toNat % 16 = 0 := by
    replace hal : t.regs.rsp.toBitVec.toNat % 16 = 8 := hal
    clear hm; bv_omega
  rw [hE] at hm
  rw [build_url_entry]
  refine url_run ext w he t ra T _ _ _ _ bucket key region endpoint R _ z1 z2 z3 z4 hep enc ou hlit hal' hE hdf rfl rfl rfl rfl
    (mem_perm hm (by rw [url_frame e T he]; ac_rfl)) ?_
  intro s p url hu hax hrs hds hsv hm
  refine ⟨rfl, _, ⟨url, hu, rfl⟩, ?_, hds, hsv, ?_⟩
  · rw [hrs, hE]; exact (bsteps T).2.2.2.2.2.2.2.2.2.2.symm
  · rw [hE, hax]; exact hm

end LeanS3Kraken.Refinement
