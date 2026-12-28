module

/-
The compiled key encoder (`kraken/pinned/pure_uri_encode_path.S`), linked right after
`build_url`.

`encodes_correct`: if it returns zero, it has written the percent-encoded key.
`enc_N` runs one stretch of code from the `N`th directive of the linked program.
-/
import Kraken.SeparationTactics
import Kraken.Tactics
import Kraken.X64.Parser
import Kraken.X64.Sep
import Std.Tactic.BVDecide
public import LeanS3Kraken.Refinement.ReadRange.BuildUrl

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Parser Kraken.X64.Stack Kraken.X64.SysV Std.ExtHashMap

@[expose] public section

namespace LeanS3Kraken.Refinement

open LeanS3Kraken.Spec LeanS3Kraken.Implementation LeanS3Kraken.Assumptions

/-- The instructions of `kraken/pinned/pure_uri_encode_path.S`. -/
def uriEncodeAsm : Program := ⸨prog|
pure_uri_encode_path:
  mov %rdx, %r9
  mov %rcx, %r10
  test %rsi, %rsi
  je Lempty_src
  push %rbp
  push %rbx
  mov %rdi, %rdx
  add %rsi, %rdi
  mov $0x0, %esi
  lea 0x5eb2(%rip), %rbx
  movabs $0x23ffffff43ffffff, %r11
  jmp Lloop_head
Lescape_byte:
  cmp $0x2c, %al
  ja Lkeep_byte
Lescape_body:
  lea 0x3(%rsi), %rbp
  cmp %r10, %rbp
  jae Loverflow3
  movb $0x25, (%r9, %rsi, 1)
  mov %eax, %ecx
  shr $0x4, %cl
  and $0xf, %ecx
  movzbl (%rbx, %rcx, 1), %ecx
  mov %cl, 0x1(%r9, %rsi, 1)
  and $0xf, %eax
  movzbl (%rbx, %rax, 1), %eax
  mov %al, 0x2(%r9, %rsi, 1)
  mov %rbp, %rsi
  jmp Ladvance
Lletter_check:
  lea -0x41(%rax), %ecx
  bt %rcx, %r11
  jae Lescape_body
Lkeep_byte:
  lea 0x1(%rsi), %rcx
  cmp %r10, %rcx
  jae Loverflow1
  mov %al, (%r9, %rsi, 1)
  mov %rcx, %rsi
Ladvance:
  add $0x1, %rdx
  cmp %rdi, %rdx
  je Lflush_null
Lloop_head:
  movzbl (%rdx), %eax
  cmp $0x7e, %al
  ja Lbig_byte
  cmp $0x40, %al
  ja Lletter_check
  cmp $0x2e, %al
  jbe Lescape_byte
  lea -0x30(%rax), %ecx
  cmp $0x9, %cl
  jbe Lkeep_byte
Lbig_byte:
  cmp $0x2f, %al
  jne Lescape_body
  jmp Lkeep_byte
Lflush_null:
  lea 0x1(%rsi), %rax
  cmp %r10, %rax
  ja Loverflow0
  movb $0x0, (%r9, %rsi, 1)
  mov %rsi, (%r8)
  mov $0x0, %eax
Lepilogue:
  pop %rbx
  pop %rbp
  ret
Loverflow1:
  mov $0xffffffff, %eax
  jmp Lepilogue
Loverflow3:
  mov $0xffffffff, %eax
  jmp Lepilogue
Loverflow0:
  mov $0xffffffff, %eax
  jmp Lepilogue
Lempty_src:
  lea 0x1(%rsi), %rax
  cmp %rcx, %rax
  ja Lempty_overflow
  movb $0x0, (%rdx, %rsi, 1)
  mov %rsi, (%r8)
  mov $0x0, %eax
  ret
Lempty_overflow:
  mov $0xffffffff, %eax
  ret⸩

/-- What follows `readRange` in the linked program. -/
abbrev Link (ext : Program) : Program := buildUrlAsm ++ (uriEncodeAsm ++ ext)

/-- Only `rax`, `rcx` and the flags differ. -/
structure Keep (t u : MachineData) : Prop where
  rbx : u.regs.rbx = t.regs.rbx
  rbp : u.regs.rbp = t.regs.rbp
  rsp : u.regs.rsp = t.regs.rsp
  rsi : u.regs.rsi = t.regs.rsi
  rdi : u.regs.rdi = t.regs.rdi
  rdx : u.regs.rdx = t.regs.rdx
  r8 : u.regs.r8 = t.regs.r8
  r9 : u.regs.r9 = t.regs.r9
  r10 : u.regs.r10 = t.regs.r10
  r11 : u.regs.r11 = t.regs.r11
  r12 : u.regs.r12 = t.regs.r12
  r13 : u.regs.r13 = t.regs.r13
  r14 : u.regs.r14 = t.regs.r14
  r15 : u.regs.r15 = t.regs.r15
  df : u.df = t.df
  dmem : u.dmem = t.dmem

theorem Keep.trans {t u v : MachineData} (a : Keep t u) (b : Keep u v) : Keep t v :=
  ⟨b.rbx.trans a.rbx, b.rbp.trans a.rbp, b.rsp.trans a.rsp, b.rsi.trans a.rsi, b.rdi.trans a.rdi, b.rdx.trans a.rdx, b.r8.trans a.r8, b.r9.trans a.r9, b.r10.trans a.r10, b.r11.trans a.r11, b.r12.trans a.r12, b.r13.trans a.r13, b.r14.trans a.r14, b.r15.trans a.r15, b.df.trans a.df, b.dmem.trans a.dmem⟩

/-- After `rcx` is loaded with an address, forget how it was computed. -/
theorem set_rcx {ext : Program} [WellFormedLayout (readRangeAsm ++ ext)] {t : MachineData} {v : _} {pc : Int64}
    {post : MachineState → Prop}
    (h : ∀ u : MachineData, Keep t u → u.regs.rax = t.regs.rax → u.regs.rcx = v → Runs ext u pc post) :
    Runs ext { t with regs := { t.regs with rcx := v } } pc post :=
  h _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl

theorem low8 (c : UInt8) : BitVec.ofNat 8 (c.toBitVec.setWidth 64).toNat = c.toBitVec := by
  apply BitVec.eq_of_toNat_eq; simp

theorem above8 (k x : BitVec 8) : (¬(x - k).unsigned = x.unsigned - k.unsigned ∨ x - k = 0#8) ↔ x.toNat ≤ k.toNat := by
  simp only [BitVec.unsigned]
  constructor
  · intro h; rcases h with h | h <;> bv_omega
  · intro h; by_cases e : x.toNat = k.toNat
    · right; bv_omega
    · left; bv_omega
theorem above8' (k x : BitVec 8) : ((x - k).unsigned = x.unsigned - k.unsigned ∧ ¬x - k = 0#8) ↔ k.toNat < x.toNat := by
  have := above8 k x
  constructor
  · intro ⟨a, b⟩; exact Nat.lt_of_not_le fun h => (this.mpr h).elim (fun h => h a) b
  · intro h
    have h := mt this.mp (Nat.not_le.mpr h)
    exact ⟨Classical.byContradiction fun a => h (.inl a), fun b => h (.inr b)⟩
theorem equal8 (k x : BitVec 8) : x - k = 0#8 ↔ x.toNat = k.toNat := by
  constructor <;> intro h <;> bv_omega

/-- The registers the loop does not change. -/
structure Rest (t u : MachineData) : Prop where
  rbx : u.regs.rbx = t.regs.rbx
  rdi : u.regs.rdi = t.regs.rdi
  rsp : u.regs.rsp = t.regs.rsp
  r8 : u.regs.r8 = t.regs.r8
  r9 : u.regs.r9 = t.regs.r9
  r10 : u.regs.r10 = t.regs.r10
  r11 : u.regs.r11 = t.regs.r11
  r12 : u.regs.r12 = t.regs.r12
  r13 : u.regs.r13 = t.regs.r13
  r14 : u.regs.r14 = t.regs.r14
  r15 : u.regs.r15 = t.regs.r15
  df : u.df = t.df

theorem Rest.trans {t u v : MachineData} (a : Rest t u) (b : Rest u v) : Rest t v :=
  ⟨b.rbx.trans a.rbx, b.rdi.trans a.rdi, b.rsp.trans a.rsp, b.r8.trans a.r8, b.r9.trans a.r9, b.r10.trans a.r10, b.r11.trans a.r11, b.r12.trans a.r12, b.r13.trans a.r13, b.r14.trans a.r14, b.r15.trans a.r15, b.df.trans a.df⟩
theorem Keep.rest {t u : MachineData} (a : Keep t u) : Rest t u :=
  ⟨a.rbx, a.rdi, a.rsp, a.r8, a.r9, a.r10, a.r11, a.r12, a.r13, a.r14, a.r15, a.df⟩

/-- `cmp` on 64-bit registers. -/
theorem above64 (k x : BitVec 64) : (¬(x - k).unsigned = x.unsigned - k.unsigned ∨ x - k = 0#64) ↔ x.toNat ≤ k.toNat := by
  simp only [BitVec.unsigned]
  constructor
  · intro h; rcases h with h | h <;> bv_omega
  · intro h; by_cases e : x.toNat = k.toNat
    · right; bv_omega
    · left; bv_omega
theorem above64' (k x : BitVec 64) : ((x - k).unsigned = x.unsigned - k.unsigned ∧ ¬x - k = 0#64) ↔ k.toNat < x.toNat := by
  have := above64 k x
  constructor
  · intro ⟨a, b⟩; exact Nat.lt_of_not_le fun h => (this.mpr h).elim (fun h => h a) b
  · intro h
    have h := mt this.mp (Nat.not_le.mpr h)
    exact ⟨Classical.byContradiction fun a => h (.inl a), fun b => h (.inr b)⟩
theorem borrow64 (k x : BitVec 64) : (x - k).unsigned = x.unsigned - k.unsigned ↔ k.toNat ≤ x.toNat := by
  simp only [BitVec.unsigned]
  constructor <;> intro h <;> bv_omega

set_option maxRecDepth 8000 in
theorem byte_toBytes (c : UInt8) : Int.toBytes 1 c.toBitVec.toInt = [c] := by
  have h : ∀ x : BitVec 8, Int.toBytes 1 x.toInt = [⟨x⟩] := by decide +kernel
  exact h c.toBitVec

private theorem enc_292 (ext : Program) [WellFormedLayout (readRangeAsm ++ Link ext)] (t : MachineData) (post : MachineState → Prop) (c : UInt8) (hax : t.regs.rax.toBitVec = c.toBitVec.setWidth 64)
    (hy : 0x40 < c.toNat → ∀ u, Keep t u → u.regs.rax = t.regs.rax → Runs (Link ext) u (pcAt (Link ext) 274) post)
    (hn : ¬ 0x40 < c.toNat → ∀ u, Keep t u → u.regs.rax = t.regs.rax → Runs (Link ext) u (pcAt (Link ext) 294) post) :
    Runs (Link ext) t (pcAt (Link ext) 292) post := by
  have hr : BitVec.ofNat 8 t.regs.rax.toNat = c.toBitVec := by
    rw [show t.regs.rax.toNat = t.regs.rax.toBitVec.toNat from rfl, hax]; exact low8 c
  sym =>
  kstep 2
  tactic =>
  refine all_ite (fun hc => ?_) (fun hc => ?_)
  · simp (config := { zetaDelta := true }) [hr, -BitVec.toNat_ofNat] at hc
    exact hy (by have hc' := (above8' _ _).mp hc; simpa using hc') _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl
  · simp (config := { zetaDelta := true }) [hr, -BitVec.toNat_ofNat] at hc
    exact hn (by have hc' := (above8 _ _).mp <| Decidable.not_or_of_imp hc; simpa using hc') _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl

private theorem enc_294 (ext : Program) [WellFormedLayout (readRangeAsm ++ Link ext)] (t : MachineData) (post : MachineState → Prop) (c : UInt8) (hax : t.regs.rax.toBitVec = c.toBitVec.setWidth 64)
    (hy : c.toNat ≤ 0x2e → ∀ u, Keep t u → u.regs.rax = t.regs.rax → Runs (Link ext) u (pcAt (Link ext) 256) post)
    (hn : ¬ c.toNat ≤ 0x2e → ∀ u, Keep t u → u.regs.rax = t.regs.rax → Runs (Link ext) u (pcAt (Link ext) 296) post) :
    Runs (Link ext) t (pcAt (Link ext) 294) post := by
  have hr : BitVec.ofNat 8 t.regs.rax.toNat = c.toBitVec := by
    rw [show t.regs.rax.toNat = t.regs.rax.toBitVec.toNat from rfl, hax]; exact low8 c
  sym =>
  kstep 2
  tactic =>
  refine all_ite (fun hc => ?_) (fun hc => ?_)
  · simp (config := { zetaDelta := true }) [hr, -BitVec.toNat_ofNat] at hc
    exact hy (by have hc' := (above8 _ _).mp hc; simpa using hc') _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl
  · simp (config := { zetaDelta := true }) [hr, -BitVec.toNat_ofNat] at hc
    exact hn (by have hc' := (above8' _ _).mp hc; simpa using hc') _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl

private theorem enc_299 (ext : Program) [WellFormedLayout (readRangeAsm ++ Link ext)] (t : MachineData) (post : MachineState → Prop) (c : UInt8) (hax : t.regs.rax.toBitVec = c.toBitVec.setWidth 64)
    (hy : c.toNat ≠ 0x2f → ∀ u, Keep t u → u.regs.rax = t.regs.rax → Runs (Link ext) u (pcAt (Link ext) 259) post)
    (hn : ¬ c.toNat ≠ 0x2f → ∀ u, Keep t u → u.regs.rax = t.regs.rax → Runs (Link ext) u (pcAt (Link ext) 302) post) :
    Runs (Link ext) t (pcAt (Link ext) 299) post := by
  have hr : BitVec.ofNat 8 t.regs.rax.toNat = c.toBitVec := by
    rw [show t.regs.rax.toNat = t.regs.rax.toBitVec.toNat from rfl, hax]; exact low8 c
  sym =>
  kstep 2
  tactic =>
  refine all_ite (fun hc => ?_) (fun hc => ?_)
  · simp (config := { zetaDelta := true }) [hr, -BitVec.toNat_ofNat] at hc
    exact hy (by have hc' := mt (equal8 _ _).mpr hc; simpa using hc') _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl
  · simp (config := { zetaDelta := true }) [hr, -BitVec.toNat_ofNat] at hc
    exact hn (by have hc' := (equal8 _ _).mp hc; simpa using hc') _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl

private theorem enc_256 (ext : Program) [WellFormedLayout (readRangeAsm ++ Link ext)] (t : MachineData) (post : MachineState → Prop) (c : UInt8) (hax : t.regs.rax.toBitVec = c.toBitVec.setWidth 64)
    (hy : 0x2c < c.toNat → ∀ u, Keep t u → u.regs.rax = t.regs.rax → Runs (Link ext) u (pcAt (Link ext) 278) post)
    (hn : ¬ 0x2c < c.toNat → ∀ u, Keep t u → u.regs.rax = t.regs.rax → Runs (Link ext) u (pcAt (Link ext) 259) post) :
    Runs (Link ext) t (pcAt (Link ext) 256) post := by
  have hr : BitVec.ofNat 8 t.regs.rax.toNat = c.toBitVec := by
    rw [show t.regs.rax.toNat = t.regs.rax.toBitVec.toNat from rfl, hax]; exact low8 c
  sym =>
  kstep 2
  tactic =>
  refine all_ite (fun hc => ?_) (fun hc => ?_)
  · simp (config := { zetaDelta := true }) [hr, -BitVec.toNat_ofNat] at hc
    exact hy (by have hc' := (above8' _ _).mp hc; simpa using hc') _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl
  · simp (config := { zetaDelta := true }) [hr, -BitVec.toNat_ofNat] at hc
    exact hn (by have hc' := (above8 _ _).mp <| Decidable.not_or_of_imp hc; simpa using hc') _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl

private theorem enc_296 (ext : Program) [WellFormedLayout (readRangeAsm ++ Link ext)] (t : MachineData) (post : MachineState → Prop) (c : UInt8) (hax : t.regs.rax.toBitVec = c.toBitVec.setWidth 64)
    (hk : ∀ u, Keep t u → u.regs.rax = t.regs.rax → u.regs.rcx.toBitVec = (c.toBitVec.setWidth 32 - 0x30#32).setWidth 64 → Runs (Link ext) u (pcAt (Link ext) 297) post) :
    Runs (Link ext) t (pcAt (Link ext) 296) post := by
  sym =>
  kstep 1
  tactic =>
  refine set_rcx (t := t) fun u h1 h2 h3 => hk u h1 h2 ?_
  rw [h3]
  show BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofInt 64 (BitVec.ofNat 64 t.regs.rax.toBitVec.toNat).toInt +
    BitVec.ofInt 64 0 + BitVec.ofInt 64 (-48))) = _
  rw [hax]
  generalize c.toBitVec = x
  revert x
  decide +kernel

private theorem enc_274 (ext : Program) [WellFormedLayout (readRangeAsm ++ Link ext)] (t : MachineData) (post : MachineState → Prop) (c : UInt8) (hax : t.regs.rax.toBitVec = c.toBitVec.setWidth 64)
    (hk : ∀ u, Keep t u → u.regs.rax = t.regs.rax → u.regs.rcx.toBitVec = (c.toBitVec.setWidth 32 - 0x41#32).setWidth 64 → Runs (Link ext) u (pcAt (Link ext) 276) post) :
    Runs (Link ext) t (pcAt (Link ext) 274) post := by
  sym =>
  kstep 1
  tactic =>
  refine set_rcx (t := t) fun u h1 h2 h3 => hk u h1 h2 ?_
  rw [h3]
  show BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofInt 64 (BitVec.ofNat 64 t.regs.rax.toBitVec.toNat).toInt +
    BitVec.ofInt 64 0 + BitVec.ofInt 64 (-65))) = _
  rw [hax]
  generalize c.toBitVec = x
  revert x
  decide +kernel

private theorem enc_297 (ext : Program) [WellFormedLayout (readRangeAsm ++ Link ext)] (t : MachineData) (post : MachineState → Prop) (x : BitVec 8) (hcx : BitVec.ofNat 8 t.regs.rcx.toNat = x)
    (hy : x.toNat ≤ 9 → ∀ u, Keep t u → u.regs.rax = t.regs.rax → Runs (Link ext) u (pcAt (Link ext) 278) post)
    (hn : 9 < x.toNat → ∀ u, Keep t u → u.regs.rax = t.regs.rax → Runs (Link ext) u (pcAt (Link ext) 299) post) :
    Runs (Link ext) t (pcAt (Link ext) 297) post := by
  sym =>
  kstep 2
  tactic =>
  refine all_ite (fun hc => ?_) (fun hc => ?_)
  · simp (config := { zetaDelta := true }) [hcx, -BitVec.toNat_ofNat] at hc
    exact hy ((above8 _ _).mp hc) _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl
  · simp (config := { zetaDelta := true }) [hcx, -BitVec.toNat_ofNat] at hc
    exact hn ((above8' _ _).mp hc) _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl

private theorem enc_276 (ext : Program) [WellFormedLayout (readRangeAsm ++ Link ext)] (t : MachineData) (post : MachineState → Prop)
    (h : ∀ u, Keep t u → u.regs.rax = t.regs.rax → if t.regs.r11.toBitVec.getLsbD (t.regs.rcx.toNat % 64) then Runs (Link ext) u (pcAt (Link ext) 278) post else Runs (Link ext) u (pcAt (Link ext) 259) post) :
    Runs (Link ext) t (pcAt (Link ext) 276) post := by
  sym =>
  kstep 2
  tactic =>
  refine all_ite (fun hc => ?_) (fun hc => ?_)
  · simp (config := { zetaDelta := true }) at hc
    exact (ite_eq_right (by simp [hc])).mp (h _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl)
  · simp (config := { zetaDelta := true }) at hc
    exact (ite_eq_left (by simp [hc])).mp (h _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl)

private theorem enc_302 (ext : Program) [WellFormedLayout (readRangeAsm ++ Link ext)] (t : MachineData) (post : MachineState → Prop)
    (h : ∀ u, Keep t u → u.regs.rax = t.regs.rax → Runs (Link ext) u (pcAt (Link ext) 278) post) :
    Runs (Link ext) t (pcAt (Link ext) 302) post := by
  sym =>
  kstep 1
  kstep 0
  tactic => exact h _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl

private theorem enc_288 (ext : Program) [WellFormedLayout (readRangeAsm ++ Link ext)] (t : MachineData) (post : MachineState → Prop) (c : UInt8) (R : Mem 64 → Prop) (hm : t.dmem =⋆ Eq ([c].At t.regs.rdx.toBitVec) ⋆ R)
    (hy : 0x7e < c.toNat → ∀ u, Keep t u → u.regs.rax.toBitVec = c.toBitVec.setWidth 64 → Runs (Link ext) u (pcAt (Link ext) 299) post)
    (hn : c.toNat ≤ 0x7e → ∀ u, Keep t u → u.regs.rax.toBitVec = c.toBitVec.setWidth 64 → Runs (Link ext) u (pcAt (Link ext) 292) post) :
    Runs (Link ext) t (pcAt (Link ext) 288) post := by
  have hz : BitVec.ofInt 8 (Int.ofBytes [c]) = c.toBitVec := by
    have := c.toNat_lt
    apply BitVec.eq_of_toNat_eq; simp [Int.ofBytes]; try omega
  have hv : BitVec.ofNat 8 ((Int.ofBytes [c] % 256).toNat % 18446744073709551616) = c.toBitVec := by
    have := c.toNat_lt
    apply BitVec.eq_of_toNat_eq; simp [Int.ofBytes]; try omega
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }); exact hm
  case h_len => exact rfl
  kstep 2
  tactic =>
  refine all_ite (fun hc => ?_) (fun hc => ?_)
  · simp (config := { zetaDelta := true }) [hv, -BitVec.toNat_ofNat] at hc
    refine hy (by simpa using (above8' _ _).mp hc) _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_
    simp (config := { zetaDelta := true }) [hz]
  · simp (config := { zetaDelta := true }) [hv, -BitVec.toNat_ofNat] at hc
    refine hn (by simpa using (above8 _ _).mp (Decidable.not_or_of_imp hc)) _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_
    simp (config := { zetaDelta := true }) [hz]

/-- The mask in `r11` has a bit for each letter, `_` and `~`, counted from `A`. -/
theorem mask_bit : ∀ x : BitVec 8, 0x40 < x.toNat → x.toNat ≤ 0x7e →
    (0x23ffffff43ffffff#64).getLsbD (((x.setWidth 32 - 0x41#32).setWidth 64).toNat % 64) = isUnreserved ⟨x⟩ := by
  decide +kernel
theorem big_byte : ∀ x : BitVec 8, 0x7e < x.toNat → isUnreserved ⟨x⟩ = false := by decide +kernel
theorem digit_byte : ∀ x : BitVec 8, 0x2e < x.toNat → x.toNat ≤ 0x40 → (x - 0x30#8).toNat ≤ 9 → isUnreserved ⟨x⟩ = true := by decide +kernel
theorem mid_byte : ∀ x : BitVec 8, 0x2e < x.toNat → x.toNat ≤ 0x40 → 9 < (x - 0x30#8).toNat → x.toNat ≠ 0x2f → isUnreserved ⟨x⟩ = false := by decide +kernel
theorem dash_byte : ∀ x : BitVec 8, 0x2c < x.toNat → x.toNat ≤ 0x2e → isUnreserved ⟨x⟩ = true := by decide +kernel
theorem low_byte : ∀ x : BitVec 8, x.toNat ≤ 0x2c → isUnreserved ⟨x⟩ = false := by decide +kernel
theorem slash_byte : ∀ x : BitVec 8, x.toNat = 0x2f → isUnreserved ⟨x⟩ = true := by decide +kernel
theorem low_digit : ∀ x : BitVec 8, BitVec.ofNat 8 ((x.setWidth 32 - 0x30#32).setWidth 64).toNat = x - 0x30#8 := by decide +kernel

/-- From the head of the loop, the code finds out whether the next byte is kept as it is. -/
theorem enc_classify (ext : Program) [WellFormedLayout (readRangeAsm ++ Link ext)] (t : MachineData) (post : MachineState → Prop) (c : UInt8) (R : Mem 64 → Prop) (hm : t.dmem =⋆ Eq ([c].At t.regs.rdx.toBitVec) ⋆ R)
    (hmask : t.regs.r11.toBitVec = 0x23ffffff43ffffff#64)
    (hy : isUnreserved c = true → ∀ u, Keep t u → u.regs.rax.toBitVec = c.toBitVec.setWidth 64 → Runs (Link ext) u (pcAt (Link ext) 278) post)
    (hn : isUnreserved c = false → ∀ u, Keep t u → u.regs.rax.toBitVec = c.toBitVec.setWidth 64 → Runs (Link ext) u (pcAt (Link ext) 259) post) :
    Runs (Link ext) t (pcAt (Link ext) 288) post := by
  have big : ∀ u, Keep t u → u.regs.rax.toBitVec = c.toBitVec.setWidth 64 → (c.toNat ≠ 0x2f → isUnreserved c = false) →
      Runs (Link ext) u (pcAt (Link ext) 299) post := by
    intro u k hax h
    refine enc_299 ext u post c hax (fun hc v k' h' => hn (h hc) v (k.trans k') (by rw [h']; exact hax)) (fun hc v k' h' => ?_)
    exact enc_302 ext v post fun w k'' h'' =>
      hy (slash_byte c.toBitVec (Decidable.not_not.mp hc)) w ((k.trans k').trans k'') (by rw [h'', h']; exact hax)
  refine enc_288 ext t post c R hm (fun h1 u k hax => big u k hax fun _ => big_byte c.toBitVec h1) fun h1 u k hax => ?_
  refine enc_292 ext u post c hax (fun h2 v k2 e2 => ?_) (fun h2 v k2 e2 => ?_)
  · refine enc_274 ext v post c (by rw [e2]; exact hax) fun w k3 e3 hcx => ?_
    refine enc_276 ext w post fun x k4 e4 => ?_
    have hb := mask_bit c.toBitVec h2 h1
    have kk := ((k.trans k2).trans k3)
    have ha : x.regs.rax.toBitVec = c.toBitVec.setWidth 64 := by rw [e4, e3, e2]; exact hax
    rw [kk.r11, hmask, show w.regs.rcx.toNat = w.regs.rcx.toBitVec.toNat from rfl, hcx, hb]
    by_cases hu : isUnreserved c = true
    · exact (ite_eq_left hu).mpr (hy hu x (kk.trans k4) ha)
    · exact (ite_eq_right hu).mpr (hn (by simpa using hu) x (kk.trans k4) ha)
  · have h2 := Nat.le_of_not_lt h2
    refine enc_294 ext v post c (by rw [e2]; exact hax) (fun h3 w k3 e3 => ?_) (fun h3 w k3 e3 => ?_)
    · have ha : w.regs.rax.toBitVec = c.toBitVec.setWidth 64 := by rw [e3, e2]; exact hax
      refine enc_256 ext w post c ha (fun h4 x k4 e4 => ?_) (fun h4 x k4 e4 => ?_)
      · exact hy (dash_byte c.toBitVec h4 h3) x (((k.trans k2).trans k3).trans k4) (by rw [e4]; exact ha)
      · exact hn (low_byte c.toBitVec (Nat.le_of_not_lt h4)) x (((k.trans k2).trans k3).trans k4) (by rw [e4]; exact ha)
    · have ha : w.regs.rax.toBitVec = c.toBitVec.setWidth 64 := by rw [e3, e2]; exact hax
      have h3 := Nat.lt_of_not_le h3
      refine enc_296 ext w post c ha fun x k4 e4 hcx => ?_
      refine enc_297 ext x post (c.toBitVec - 0x30#8) (by rw [show x.regs.rcx.toNat = x.regs.rcx.toBitVec.toNat from rfl, hcx]; exact low_digit _)
        (fun h5 y k5 e5 => ?_) (fun h5 y k5 e5 => ?_)
      · exact hy (digit_byte c.toBitVec h3 h2 h5) y ((((k.trans k2).trans k3).trans k4).trans k5) (by rw [e5, e4]; exact ha)
      · exact big y ((((k.trans k2).trans k3).trans k4).trans k5) (by rw [e5, e4]; exact ha) fun h6 => mid_byte c.toBitVec h3 h2 h5 h6

private theorem enc_278 (ext : Program) [WellFormedLayout (readRangeAsm ++ Link ext)] (t : MachineData) (post : MachineState → Prop)
    (hy : t.regs.r10.toBitVec.toNat ≤ (t.regs.rsi.toBitVec + 1#64).toNat → ∀ u, Rest t u → u.dmem = t.dmem → u.regs.rsi = t.regs.rsi → u.regs.rdx = t.regs.rdx → u.regs.rbp = t.regs.rbp → u.regs.rax = t.regs.rax → u.regs.rcx.toBitVec = t.regs.rsi.toBitVec + 1#64 → Runs (Link ext) u (pcAt (Link ext) 314) post)
    (hn : ¬ t.regs.r10.toBitVec.toNat ≤ (t.regs.rsi.toBitVec + 1#64).toNat → ∀ u, Rest t u → u.dmem = t.dmem → u.regs.rsi = t.regs.rsi → u.regs.rdx = t.regs.rdx → u.regs.rbp = t.regs.rbp → u.regs.rax = t.regs.rax → u.regs.rcx.toBitVec = t.regs.rsi.toBitVec + 1#64 → Runs (Link ext) u (pcAt (Link ext) 282) post) :
    Runs (Link ext) t (pcAt (Link ext) 278) post := by
  have w1 : BitVec.ofNat 64 ((t.regs.rsi.toNat + 1) % 18446744073709551616) = t.regs.rsi.toBitVec + 1#64 := wrap _ 1
  have w3 : BitVec.ofNat 64 ((t.regs.rsi.toNat + 3) % 18446744073709551616) = t.regs.rsi.toBitVec + 3#64 := wrap _ 3
  have wd : BitVec.ofNat 64 ((1 + t.regs.rdx.toNat) % 18446744073709551616) = t.regs.rdx.toBitVec + 1#64 := by
    rw [Nat.add_comm]; exact wrap _ 1
  sym =>
  kstep 3
  tactic =>
  refine all_ite (fun hc => ?_) (fun hc => ?_)
  · simp (config := { zetaDelta := true }) [w1, w3, wd, -BitVec.toNat_ofNat] at hc
    refine hy ((borrow64 _ _).mp hc) _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl (by first | (simp (config := { zetaDelta := true }) [w1, w3, wd]; done) | (simp (config := { zetaDelta := true }) [w1, w3, wd]; exact BitVec.add_comm _ _))
  · simp (config := { zetaDelta := true }) [w1, w3, wd, -BitVec.toNat_ofNat] at hc
    refine hn (fun h => hc ((borrow64 _ _).mpr h)) _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl (by first | (simp (config := { zetaDelta := true }) [w1, w3, wd]; done) | (simp (config := { zetaDelta := true }) [w1, w3, wd]; exact BitVec.add_comm _ _))

private theorem enc_259 (ext : Program) [WellFormedLayout (readRangeAsm ++ Link ext)] (t : MachineData) (post : MachineState → Prop)
    (hy : t.regs.r10.toBitVec.toNat ≤ (t.regs.rsi.toBitVec + 3#64).toNat → ∀ u, Rest t u → u.dmem = t.dmem → u.regs.rsi = t.regs.rsi → u.regs.rdx = t.regs.rdx → u.regs.rax = t.regs.rax → u.regs.rbp.toBitVec = t.regs.rsi.toBitVec + 3#64 → Runs (Link ext) u (pcAt (Link ext) 317) post)
    (hn : ¬ t.regs.r10.toBitVec.toNat ≤ (t.regs.rsi.toBitVec + 3#64).toNat → ∀ u, Rest t u → u.dmem = t.dmem → u.regs.rsi = t.regs.rsi → u.regs.rdx = t.regs.rdx → u.regs.rax = t.regs.rax → u.regs.rbp.toBitVec = t.regs.rsi.toBitVec + 3#64 → Runs (Link ext) u (pcAt (Link ext) 263) post) :
    Runs (Link ext) t (pcAt (Link ext) 259) post := by
  have w1 : BitVec.ofNat 64 ((t.regs.rsi.toNat + 1) % 18446744073709551616) = t.regs.rsi.toBitVec + 1#64 := wrap _ 1
  have w3 : BitVec.ofNat 64 ((t.regs.rsi.toNat + 3) % 18446744073709551616) = t.regs.rsi.toBitVec + 3#64 := wrap _ 3
  have wd : BitVec.ofNat 64 ((1 + t.regs.rdx.toNat) % 18446744073709551616) = t.regs.rdx.toBitVec + 1#64 := by
    rw [Nat.add_comm]; exact wrap _ 1
  sym =>
  kstep 3
  tactic =>
  refine all_ite (fun hc => ?_) (fun hc => ?_)
  · simp (config := { zetaDelta := true }) [w1, w3, wd, -BitVec.toNat_ofNat] at hc
    refine hy ((borrow64 _ _).mp hc) _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl (by first | (simp (config := { zetaDelta := true }) [w1, w3, wd]; done) | (simp (config := { zetaDelta := true }) [w1, w3, wd]; exact BitVec.add_comm _ _))
  · simp (config := { zetaDelta := true }) [w1, w3, wd, -BitVec.toNat_ofNat] at hc
    refine hn (fun h => hc ((borrow64 _ _).mpr h)) _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl (by first | (simp (config := { zetaDelta := true }) [w1, w3, wd]; done) | (simp (config := { zetaDelta := true }) [w1, w3, wd]; exact BitVec.add_comm _ _))

private theorem enc_284 (ext : Program) [WellFormedLayout (readRangeAsm ++ Link ext)] (t : MachineData) (post : MachineState → Prop)
    (hy : t.regs.rdx.toBitVec + 1#64 = t.regs.rdi.toBitVec → ∀ u, Rest t u → u.dmem = t.dmem → u.regs.rsi = t.regs.rsi → u.regs.rbp = t.regs.rbp → u.regs.rdx.toBitVec = t.regs.rdx.toBitVec + 1#64 → Runs (Link ext) u (pcAt (Link ext) 303) post)
    (hn : ¬ t.regs.rdx.toBitVec + 1#64 = t.regs.rdi.toBitVec → ∀ u, Rest t u → u.dmem = t.dmem → u.regs.rsi = t.regs.rsi → u.regs.rbp = t.regs.rbp → u.regs.rdx.toBitVec = t.regs.rdx.toBitVec + 1#64 → Runs (Link ext) u (pcAt (Link ext) 288) post) :
    Runs (Link ext) t (pcAt (Link ext) 284) post := by
  have w1 : BitVec.ofNat 64 ((t.regs.rsi.toNat + 1) % 18446744073709551616) = t.regs.rsi.toBitVec + 1#64 := wrap _ 1
  have w3 : BitVec.ofNat 64 ((t.regs.rsi.toNat + 3) % 18446744073709551616) = t.regs.rsi.toBitVec + 3#64 := wrap _ 3
  have wd : BitVec.ofNat 64 ((1 + t.regs.rdx.toNat) % 18446744073709551616) = t.regs.rdx.toBitVec + 1#64 := by
    rw [Nat.add_comm]; exact wrap _ 1
  sym =>
  kstep 3
  tactic =>
  refine all_ite (fun hc => ?_) (fun hc => ?_)
  · simp (config := { zetaDelta := true }) [w1, w3, wd, -BitVec.toNat_ofNat] at hc
    refine hy (by bv_omega) _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl (by first | (simp (config := { zetaDelta := true }) [w1, w3, wd]; done) | (simp (config := { zetaDelta := true }) [w1, w3, wd]; exact BitVec.add_comm _ _))
  · simp (config := { zetaDelta := true }) [w1, w3, wd, -BitVec.toNat_ofNat] at hc
    refine hn (by bv_omega) _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl (by first | (simp (config := { zetaDelta := true }) [w1, w3, wd]; done) | (simp (config := { zetaDelta := true }) [w1, w3, wd]; exact BitVec.add_comm _ _))

private theorem enc_303 (ext : Program) [WellFormedLayout (readRangeAsm ++ Link ext)] (t : MachineData) (post : MachineState → Prop)
    (hy : t.regs.r10.toBitVec.toNat < (t.regs.rsi.toBitVec + 1#64).toNat → ∀ u, Rest t u → u.dmem = t.dmem → u.regs.rsi = t.regs.rsi → u.regs.rbp = t.regs.rbp → Runs (Link ext) u (pcAt (Link ext) 320) post)
    (hn : ¬ t.regs.r10.toBitVec.toNat < (t.regs.rsi.toBitVec + 1#64).toNat → ∀ u, Rest t u → u.dmem = t.dmem → u.regs.rsi = t.regs.rsi → u.regs.rbp = t.regs.rbp → Runs (Link ext) u (pcAt (Link ext) 307) post) :
    Runs (Link ext) t (pcAt (Link ext) 303) post := by
  have w1 : BitVec.ofNat 64 ((t.regs.rsi.toNat + 1) % 18446744073709551616) = t.regs.rsi.toBitVec + 1#64 := wrap _ 1
  have w3 : BitVec.ofNat 64 ((t.regs.rsi.toNat + 3) % 18446744073709551616) = t.regs.rsi.toBitVec + 3#64 := wrap _ 3
  have wd : BitVec.ofNat 64 ((1 + t.regs.rdx.toNat) % 18446744073709551616) = t.regs.rdx.toBitVec + 1#64 := by
    rw [Nat.add_comm]; exact wrap _ 1
  sym =>
  kstep 3
  tactic =>
  refine all_ite (fun hc => ?_) (fun hc => ?_)
  · simp (config := { zetaDelta := true }) [w1, w3, wd, -BitVec.toNat_ofNat] at hc
    refine hy ((above64' _ _).mp hc) _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl
  · simp (config := { zetaDelta := true }) [w1, w3, wd, -BitVec.toNat_ofNat] at hc
    refine hn (Nat.not_lt.mpr ((above64 _ _).mp (Decidable.not_or_of_imp hc))) _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl

private theorem enc_323 (ext : Program) [WellFormedLayout (readRangeAsm ++ Link ext)] (t : MachineData) (post : MachineState → Prop)
    (hy : t.regs.rcx.toBitVec.toNat < (t.regs.rsi.toBitVec + 1#64).toNat → ∀ u, Rest t u → u.dmem = t.dmem → u.regs.rsi = t.regs.rsi → u.regs.rbp = t.regs.rbp → u.regs.rdx = t.regs.rdx → u.regs.rcx = t.regs.rcx → Runs (Link ext) u (pcAt (Link ext) 331) post)
    (hn : ¬ t.regs.rcx.toBitVec.toNat < (t.regs.rsi.toBitVec + 1#64).toNat → ∀ u, Rest t u → u.dmem = t.dmem → u.regs.rsi = t.regs.rsi → u.regs.rbp = t.regs.rbp → u.regs.rdx = t.regs.rdx → u.regs.rcx = t.regs.rcx → Runs (Link ext) u (pcAt (Link ext) 327) post) :
    Runs (Link ext) t (pcAt (Link ext) 323) post := by
  have w1 : BitVec.ofNat 64 ((t.regs.rsi.toNat + 1) % 18446744073709551616) = t.regs.rsi.toBitVec + 1#64 := wrap _ 1
  have w3 : BitVec.ofNat 64 ((t.regs.rsi.toNat + 3) % 18446744073709551616) = t.regs.rsi.toBitVec + 3#64 := wrap _ 3
  have wd : BitVec.ofNat 64 ((1 + t.regs.rdx.toNat) % 18446744073709551616) = t.regs.rdx.toBitVec + 1#64 := by
    rw [Nat.add_comm]; exact wrap _ 1
  sym =>
  kstep 3
  tactic =>
  refine all_ite (fun hc => ?_) (fun hc => ?_)
  · simp (config := { zetaDelta := true }) [w1, w3, wd, -BitVec.toNat_ofNat] at hc
    refine hy ((above64' _ _).mp hc) _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl
  · simp (config := { zetaDelta := true }) [w1, w3, wd, -BitVec.toNat_ofNat] at hc
    refine hn (Nat.not_lt.mpr ((above64 _ _).mp (Decidable.not_or_of_imp hc))) _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl

private theorem enc_314 (ext : Program) [WellFormedLayout (readRangeAsm ++ Link ext)] (t : MachineData) (post : MachineState → Prop)
    (h : ∀ u, Rest t u → u.dmem = t.dmem → u.regs.rax.toBitVec.setWidth 32 = 0xffffffff#32 → Runs (Link ext) u (pcAt (Link ext) 310) post) :
    Runs (Link ext) t (pcAt (Link ext) 314) post := by
  sym =>
  kstep 2
  kstep 0
  tactic => exact h _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl (by simp (config := { zetaDelta := true }))

private theorem enc_317 (ext : Program) [WellFormedLayout (readRangeAsm ++ Link ext)] (t : MachineData) (post : MachineState → Prop)
    (h : ∀ u, Rest t u → u.dmem = t.dmem → u.regs.rax.toBitVec.setWidth 32 = 0xffffffff#32 → Runs (Link ext) u (pcAt (Link ext) 310) post) :
    Runs (Link ext) t (pcAt (Link ext) 317) post := by
  sym =>
  kstep 2
  kstep 0
  tactic => exact h _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl (by simp (config := { zetaDelta := true }))

private theorem enc_320 (ext : Program) [WellFormedLayout (readRangeAsm ++ Link ext)] (t : MachineData) (post : MachineState → Prop)
    (h : ∀ u, Rest t u → u.dmem = t.dmem → u.regs.rax.toBitVec.setWidth 32 = 0xffffffff#32 → Runs (Link ext) u (pcAt (Link ext) 310) post) :
    Runs (Link ext) t (pcAt (Link ext) 320) post := by
  sym =>
  kstep 2
  kstep 0
  tactic => exact h _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl (by simp (config := { zetaDelta := true }))

private theorem enc_282 (ext : Program) [WellFormedLayout (readRangeAsm ++ Link ext)] (t : MachineData) (post : MachineState → Prop) (c : UInt8) (R : Mem 64 → Prop) (hax : t.regs.rax.toBitVec = c.toBitVec.setWidth 64)
    (hm : t.dmem =⋆ Owned 1 (t.regs.r9.toBitVec + t.regs.rsi.toBitVec) ⋆ R)
    (h : ∀ u, Rest t u → u.regs.rbp = t.regs.rbp → u.regs.rdx = t.regs.rdx → u.regs.rsi = t.regs.rcx →
      (u.dmem =⋆ Eq ([c].At (t.regs.r9.toBitVec + t.regs.rsi.toBitVec)) ⋆ R) → Runs (Link ext) u (pcAt (Link ext) 284) post) :
    Runs (Link ext) t (pcAt (Link ext) 282) post := by
  obtain ⟨b, hb, hm⟩ := Owned.elim hm
  have hst := Mem.storeInt_sep _ 1 _ _ _ ⟨hm, hb⟩ (c.toBitVec).toInt
  have hc : Int.toBytes 1 c.toBitVec.toInt = [c] := byte_toBytes c
  rw [hc] at hst
  have hr : BitVec.ofNat 8 t.regs.rax.toNat = c.toBitVec := by
    rw [show t.regs.rax.toNat = t.regs.rax.toBitVec.toNat from rfl, hax]; exact low8 c
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }); exact hm
  case h_len => exact hb
  kstep 1
  tactic => exact h _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl (by simpa (config := { zetaDelta := true }) [hr, -BitVec.toNat_ofNat] using hst)

private theorem enc_310 (ext : Program) [WellFormedLayout (readRangeAsm ++ Link ext)] (t : MachineData) (post : MachineState → Prop) (ra : Int64) (T b bp : BitVec 64) (R : Mem 64 → Prop) (hs : t.regs.rsp.toBitVec = T)
    (hm : t.dmem =⋆ Word b T ⋆ (Word bp (T + 8#64) ⋆ (RetCell ra (T + 16#64) ⋆ R)))
    (h : ∀ u, u.regs.rax = t.regs.rax → u.dmem = t.dmem → u.df = t.df → u.regs.rbx.toBitVec = b → u.regs.rbp.toBitVec = bp →
      u.regs.r12 = t.regs.r12 → u.regs.r13 = t.regs.r13 → u.regs.r14 = t.regs.r14 → u.regs.r15 = t.regs.r15 →
      u.regs.rsp.toBitVec = T + 24#64 → post ⟨u, ra⟩) :
    Runs (Link ext) t (pcAt (Link ext) 310) post := by
  have h2 := mem_perm (Q := Word bp (T + 8#64) ⋆ (Word b T ⋆ (RetCell ra (T + 16#64) ⋆ R))) hm (by ac_rfl)
  have h3 := mem_perm (Q := RetCell ra (T + 16#64) ⋆ (Word b T ⋆ (Word bp (T + 8#64) ⋆ R))) hm (by ac_rfl)
  subst hs
  sym =>
  kstep 1
  kstep 1
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, rt, BitVec.add_assoc]; exact h3
  case h_len => exact Int.toBytes_length 8 _
  kstep 0
  tactic =>
  rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl ra.toBitVec, Int64.ofBitVec_toBitVec]
  refine .done _ (h _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  all_goals first | rfl | (simp (config := { zetaDelta := true }) [wrap, rt, BitVec.add_assoc]; done)

private theorem enc_263 (ext : Program) [WellFormedLayout (readRangeAsm ++ Link ext)] (t : MachineData) (post : MachineState → Prop) (c : UInt8) (R : Mem 64 → Prop) (hax : t.regs.rax.toBitVec = c.toBitVec.setWidth 64)
    (hm : t.dmem =⋆ Owned 1 (t.regs.r9.toBitVec + t.regs.rsi.toBitVec) ⋆ R)
    (h : ∀ u, Rest t u → u.regs.rbp = t.regs.rbp → u.regs.rdx = t.regs.rdx → u.regs.rsi = t.regs.rsi → u.regs.rax = t.regs.rax → u.regs.rcx.toBitVec = (c >>> 4).toBitVec.setWidth 64 →
      (u.dmem =⋆ Eq ([0x25].At (t.regs.r9.toBitVec + t.regs.rsi.toBitVec)) ⋆ R) → Runs (Link ext) u (pcAt (Link ext) 267) post) :
    Runs (Link ext) t (pcAt (Link ext) 263) post := by
  obtain ⟨b, hb, hm⟩ := Owned.elim hm
  have hst := Mem.storeInt_sep _ 1 _ _ _ ⟨hm, hb⟩ ((0x25 : UInt8).toBitVec).toInt
  rw [byte_toBytes] at hst
  have hn : t.regs.rax.toNat = c.toBitVec.toNat := by
    rw [show t.regs.rax.toNat = t.regs.rax.toBitVec.toNat from rfl, hax]; have := c.toNat_lt; simp
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }); exact hm
  case h_len => exact hb
  kstep 3
  tactic =>
  refine h _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl ?_ (by simpa (config := { zetaDelta := true }) using hst)
  simp (config := { zetaDelta := true }) [hn, -UInt8.toNat_toBitVec]
  generalize c.toBitVec = x
  revert x
  decide +kernel

private theorem enc_267 (ext : Program) [WellFormedLayout (readRangeAsm ++ Link ext)] (t : MachineData) (post : MachineState → Prop) (d : UInt8) (R : Mem 64 → Prop)
    (hm : t.dmem =⋆ Eq ([d].At (t.regs.rbx.toBitVec + t.regs.rcx.toBitVec)) ⋆ (Owned 1 (t.regs.r9.toBitVec + t.regs.rsi.toBitVec + 1#64) ⋆ R))
    (h : ∀ u, Rest t u → u.regs.rbp = t.regs.rbp → u.regs.rdx = t.regs.rdx → u.regs.rsi = t.regs.rsi → u.regs.rax = t.regs.rax →
      (u.dmem =⋆ Eq ([d].At (t.regs.r9.toBitVec + t.regs.rsi.toBitVec + 1#64)) ⋆ (Eq ([d].At (t.regs.rbx.toBitVec + t.regs.rcx.toBitVec)) ⋆ R)) → Runs (Link ext) u (pcAt (Link ext) 269) post) :
    Runs (Link ext) t (pcAt (Link ext) 267) post := by
  have h1 := hm
  obtain ⟨b, hb, hm⟩ := Owned.elim (mem_perm (Q := Owned 1 (t.regs.r9.toBitVec + t.regs.rsi.toBitVec + 1#64) ⋆ (Eq ([d].At (t.regs.rbx.toBitVec + t.regs.rcx.toBitVec)) ⋆ R)) hm (by ac_rfl))
  have hst := Mem.storeInt_sep _ 1 _ _ _ ⟨hm, hb⟩ (d.toBitVec).toInt
  rw [byte_toBytes] at hst
  have hz : BitVec.ofInt 8 (Int.ofBytes [d]) = d.toBitVec := by
    have := d.toNat_lt
    apply BitVec.eq_of_toNat_eq; simp [Int.ofBytes]; try omega
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }); exact h1
  case h_len => exact rfl
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap]; exact hm
  case h_len => exact hb
  kstep 0
  tactic =>
  refine h _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl ?_
  simp (config := { zetaDelta := true }) [hz, wrap]
  exact hst

private theorem enc_269 (ext : Program) [WellFormedLayout (readRangeAsm ++ Link ext)] (t : MachineData) (post : MachineState → Prop) (c : UInt8) (hax : t.regs.rax.toBitVec = c.toBitVec.setWidth 64)
    (h : ∀ u, Rest t u → u.dmem = t.dmem → u.regs.rbp = t.regs.rbp → u.regs.rdx = t.regs.rdx → u.regs.rsi = t.regs.rsi → u.regs.rax.toBitVec = (c &&& 0xF).toBitVec.setWidth 64 → Runs (Link ext) u (pcAt (Link ext) 270) post) :
    Runs (Link ext) t (pcAt (Link ext) 269) post := by
  have hn : t.regs.rax.toNat = c.toBitVec.toNat := by
    rw [show t.regs.rax.toNat = t.regs.rax.toBitVec.toNat from rfl, hax]; have := c.toNat_lt; simp
  sym =>
  kstep 1
  tactic =>
  refine h _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl ?_
  simp (config := { zetaDelta := true }) [hn, -UInt8.toNat_toBitVec]
  generalize c.toBitVec = x
  revert x
  decide +kernel

private theorem enc_270 (ext : Program) [WellFormedLayout (readRangeAsm ++ Link ext)] (t : MachineData) (post : MachineState → Prop) (d : UInt8) (R : Mem 64 → Prop)
    (hm : t.dmem =⋆ Eq ([d].At (t.regs.rbx.toBitVec + t.regs.rax.toBitVec)) ⋆ (Owned 1 (t.regs.r9.toBitVec + t.regs.rsi.toBitVec + 2#64) ⋆ R))
    (h : ∀ u, Rest t u → u.regs.rbp = t.regs.rbp → u.regs.rdx = t.regs.rdx → u.regs.rsi = t.regs.rbp →
      (u.dmem =⋆ Eq ([d].At (t.regs.r9.toBitVec + t.regs.rsi.toBitVec + 2#64)) ⋆ (Eq ([d].At (t.regs.rbx.toBitVec + t.regs.rax.toBitVec)) ⋆ R)) → Runs (Link ext) u (pcAt (Link ext) 284) post) :
    Runs (Link ext) t (pcAt (Link ext) 270) post := by
  have h1 := hm
  obtain ⟨b, hb, hm⟩ := Owned.elim (mem_perm (Q := Owned 1 (t.regs.r9.toBitVec + t.regs.rsi.toBitVec + 2#64) ⋆ (Eq ([d].At (t.regs.rbx.toBitVec + t.regs.rax.toBitVec)) ⋆ R)) hm (by ac_rfl))
  have hst := Mem.storeInt_sep _ 1 _ _ _ ⟨hm, hb⟩ (d.toBitVec).toInt
  rw [byte_toBytes] at hst
  have hz : BitVec.ofInt 8 (Int.ofBytes [d]) = d.toBitVec := by
    have := d.toNat_lt
    apply BitVec.eq_of_toNat_eq; simp [Int.ofBytes]; try omega
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }); exact h1
  case h_len => exact rfl
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap]; exact hm
  case h_len => exact hb
  kstep 2
  kstep 0
  tactic =>
  refine h _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl ?_
  simp (config := { zetaDelta := true }) [hz, wrap]
  exact hst

private theorem enc_307 (ext : Program) [WellFormedLayout (readRangeAsm ++ Link ext)] (t : MachineData) (post : MachineState → Prop) (old : BitVec 64) (R : Mem 64 → Prop)
    (hm : t.dmem =⋆ Owned 1 (t.regs.r9.toBitVec + t.regs.rsi.toBitVec) ⋆ (Word old t.regs.r8.toBitVec ⋆ R))
    (h : ∀ u, Rest t u → u.regs.rax.toBitVec.setWidth 32 = 0#32 →
      (u.dmem =⋆ Word t.regs.rsi.toBitVec t.regs.r8.toBitVec ⋆ (Eq ([0].At (t.regs.r9.toBitVec + t.regs.rsi.toBitVec)) ⋆ R)) → Runs (Link ext) u (pcAt (Link ext) 310) post) :
    Runs (Link ext) t (pcAt (Link ext) 307) post := by
  obtain ⟨b, hb, hm⟩ := Owned.elim hm
  have hst := Mem.storeInt_sep _ 1 _ _ _ ⟨hm, hb⟩ ((0 : UInt8).toBitVec).toInt
  rw [byte_toBytes] at hst
  have h2 := mem_perm (Q := Word old t.regs.r8.toBitVec ⋆ (Eq ([0].At (t.regs.r9.toBitVec + t.regs.rsi.toBitVec)) ⋆ R)) hst (by ac_rfl)
  have h3 : _ =⋆ Word t.regs.rsi.toBitVec t.regs.r8.toBitVec ⋆ (Eq ([0].At (t.regs.r9.toBitVec + t.regs.rsi.toBitVec)) ⋆ R) := Mem.storeInt_sep _ 8 _ _ _ ⟨h2, Int.toBytes_length 8 _⟩ t.regs.rsi.toBitVec.toInt
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }); exact hm
  case h_len => exact hb
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }); exact h2
  case h_len => exact Int.toBytes_length 8 _
  kstep 1
  kstep 0
  tactic =>
  refine h _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by simp (config := { zetaDelta := true })) ?_
  simp (config := { zetaDelta := true })
  exact h3

private theorem enc_331 (ext : Program) [WellFormedLayout (readRangeAsm ++ Link ext)] (t : MachineData) (post : MachineState → Prop) (ra : Int64) (R : Mem 64 → Prop) (hm : t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ R)
    (h : ∀ u, SavedRegs t u → u.df = t.df → u.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 → u.regs.rax.toBitVec.setWidth 32 = 0xffffffff#32 →
      u.dmem = t.dmem → post ⟨u, ra⟩) :
    Runs (Link ext) t (pcAt (Link ext) 331) post := by
  sym =>
  kstep 2
  kstep 0
  tactic =>
  rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl ra.toBitVec, Int64.ofBitVec_toBitVec]
  exact .done _ (h _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl (by simp (config := { zetaDelta := true }) [wrap]) (by simp (config := { zetaDelta := true })) rfl)

private theorem enc_327 (ext : Program) [WellFormedLayout (readRangeAsm ++ Link ext)] (t : MachineData) (post : MachineState → Prop) (ra : Int64) (old : BitVec 64) (R : Mem 64 → Prop)
    (hm : t.dmem =⋆ Owned 1 (t.regs.rdx.toBitVec + t.regs.rsi.toBitVec) ⋆ (Word old t.regs.r8.toBitVec ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ R)))
    (h : ∀ u, SavedRegs t u → u.df = t.df → u.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 → u.regs.rax.toBitVec.setWidth 32 = 0#32 →
      (u.dmem =⋆ Word t.regs.rsi.toBitVec t.regs.r8.toBitVec ⋆ (Eq ([0].At (t.regs.rdx.toBitVec + t.regs.rsi.toBitVec)) ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ R))) → post ⟨u, ra⟩) :
    Runs (Link ext) t (pcAt (Link ext) 327) post := by
  obtain ⟨b, hb, hm⟩ := Owned.elim hm
  have hst := Mem.storeInt_sep _ 1 _ _ _ ⟨hm, hb⟩ ((0 : UInt8).toBitVec).toInt
  rw [byte_toBytes] at hst
  have h2 := mem_perm (Q := Word old t.regs.r8.toBitVec ⋆ (Eq ([0].At (t.regs.rdx.toBitVec + t.regs.rsi.toBitVec)) ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ R))) hst (by ac_rfl)
  have h3 : _ =⋆ Word t.regs.rsi.toBitVec t.regs.r8.toBitVec ⋆ (Eq ([0].At (t.regs.rdx.toBitVec + t.regs.rsi.toBitVec)) ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ R)) := Mem.storeInt_sep _ 8 _ _ _ ⟨h2, Int.toBytes_length 8 _⟩ t.regs.rsi.toBitVec.toInt
  have h4 := mem_perm (Q := RetCell ra t.regs.rsp.toBitVec ⋆ (Word t.regs.rsi.toBitVec t.regs.r8.toBitVec ⋆ (Eq ([0].At (t.regs.rdx.toBitVec + t.regs.rsi.toBitVec)) ⋆ R))) h3 (by ac_rfl)
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }); exact hm
  case h_len => exact hb
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }); exact h2
  case h_len => exact Int.toBytes_length 8 _
  kstep 2
  case h_mem => tactic => simp (config := { zetaDelta := true }); exact h4
  case h_len => exact Int.toBytes_length 8 _
  kstep 0
  tactic =>
  rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl ra.toBitVec, Int64.ofBitVec_toBitVec]
  refine .done _ (h _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl (by simp (config := { zetaDelta := true }) [wrap]) (by simp (config := { zetaDelta := true })) ?_)
  simp (config := { zetaDelta := true })
  exact h3

private theorem enc_243 (ext : Program) [WellFormedLayout (readRangeAsm ++ Link ext)] (t : MachineData) (post : MachineState → Prop)
    (hy : t.regs.rsi.toBitVec = 0#64 → ∀ u, u.regs.rbx = t.regs.rbx → u.regs.rbp = t.regs.rbp → u.regs.rsp = t.regs.rsp → u.regs.rsi = t.regs.rsi → u.regs.rdi = t.regs.rdi → u.regs.rdx = t.regs.rdx → u.regs.rcx = t.regs.rcx → u.regs.r8 = t.regs.r8 → u.regs.r11 = t.regs.r11 → u.regs.r12 = t.regs.r12 → u.regs.r13 = t.regs.r13 → u.regs.r14 = t.regs.r14 → u.regs.r15 = t.regs.r15 → u.df = t.df → u.dmem = t.dmem → u.regs.r9 = t.regs.rdx → u.regs.r10 = t.regs.rcx → Runs (Link ext) u (pcAt (Link ext) 323) post)
    (hn : t.regs.rsi.toBitVec ≠ 0#64 → ∀ u, u.regs.rbx = t.regs.rbx → u.regs.rbp = t.regs.rbp → u.regs.rsp = t.regs.rsp → u.regs.rsi = t.regs.rsi → u.regs.rdi = t.regs.rdi → u.regs.rdx = t.regs.rdx → u.regs.rcx = t.regs.rcx → u.regs.r8 = t.regs.r8 → u.regs.r11 = t.regs.r11 → u.regs.r12 = t.regs.r12 → u.regs.r13 = t.regs.r13 → u.regs.r14 = t.regs.r14 → u.regs.r15 = t.regs.r15 → u.df = t.df → u.dmem = t.dmem → u.regs.r9 = t.regs.rdx → u.regs.r10 = t.regs.rcx → Runs (Link ext) u (pcAt (Link ext) 248) post) :
    Runs (Link ext) t (pcAt (Link ext) 243) post := by
  sym =>
  kstep 4
  tactic =>
  refine all_ite (fun hc => ?_) (fun hc => ?_)
  · simp (config := { zetaDelta := true }) at hc
    exact hy (by simpa using hc) _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · simp (config := { zetaDelta := true }) at hc
    exact hn (by simpa using hc) _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

private theorem enc_248 (ext : Program) [WellFormedLayout (readRangeAsm ++ Link ext)] (t : MachineData) (post : MachineState → Prop) (T : BitVec 64) (R : Mem 64 → Prop) (hs : t.regs.rsp.toBitVec = T)
    (hm : t.dmem =⋆ Owned 8 (T - 8#64) ⋆ (Owned 8 (T - 16#64) ⋆ R))
    (h : ∀ u, u.regs.rbx = t.regs.rbx → u.regs.rbp = t.regs.rbp → u.regs.rcx = t.regs.rcx → u.regs.r8 = t.regs.r8 → u.regs.r9 = t.regs.r9 → u.regs.r10 = t.regs.r10 → u.regs.r11 = t.regs.r11 → u.regs.r12 = t.regs.r12 → u.regs.r13 = t.regs.r13 → u.regs.r14 = t.regs.r14 → u.regs.r15 = t.regs.r15 → u.df = t.df → u.regs.rsp.toBitVec = T - 16#64 → u.regs.rdx = t.regs.rdi →
      u.regs.rdi.toBitVec = t.regs.rdi.toBitVec + t.regs.rsi.toBitVec → u.regs.rsi.toBitVec = 0#64 →
      (u.dmem =⋆ Word t.regs.rbx.toBitVec (T - 16#64) ⋆ (Word t.regs.rbp.toBitVec (T - 8#64) ⋆ R)) → Runs (Link ext) u (pcAt (Link ext) 253) post) :
    Runs (Link ext) t (pcAt (Link ext) 248) post := by
  obtain ⟨b1, hb1, hm⟩ := Owned.elim hm
  have h1 := hm
  replace hm : _ =⋆ Word t.regs.rbp.toBitVec (T - 8#64) ⋆ (Owned 8 (T - 16#64) ⋆ R) :=
    Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb1⟩ t.regs.rbp.toBitVec.toInt
  obtain ⟨b2, hb2, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 (T - 16#64) ⋆ (Word t.regs.rbp.toBitVec (T - 8#64) ⋆ R)) hm (by ac_rfl))
  have h2 := hm
  replace hm : _ =⋆ Word t.regs.rbx.toBitVec (T - 16#64) ⋆ (Word t.regs.rbp.toBitVec (T - 8#64) ⋆ R) :=
    Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb2⟩ t.regs.rbx.toBitVec.toInt
  subst hs
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [BitVec.sub_sub]; exact h2
  case h_len => exact hb2
  kstep 3
  tactic =>
  refine h _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_ rfl ?_ ?_ ?_
  · simp (config := { zetaDelta := true }) [BitVec.sub_sub]
  · simp (config := { zetaDelta := true }); try exact BitVec.add_comm _ _
  · simp (config := { zetaDelta := true })
  · simp (config := { zetaDelta := true }) [BitVec.sub_sub]
    simpa using hm

theorem set_rbx {ext : Program} [WellFormedLayout (readRangeAsm ++ ext)] {t : MachineData} {v : _} {pc : Int64}
    {post : MachineState → Prop}
    (h : ∀ u : MachineData, u.regs.rbp = t.regs.rbp → u.regs.rsp = t.regs.rsp → u.regs.rsi = t.regs.rsi → u.regs.rdi = t.regs.rdi → u.regs.rdx = t.regs.rdx → u.regs.rcx = t.regs.rcx → u.regs.r8 = t.regs.r8 → u.regs.r9 = t.regs.r9 → u.regs.r10 = t.regs.r10 → u.regs.r11 = t.regs.r11 → u.regs.r12 = t.regs.r12 → u.regs.r13 = t.regs.r13 → u.regs.r14 = t.regs.r14 → u.regs.r15 = t.regs.r15 → u.df = t.df → u.dmem = t.dmem → u.regs.rbx = v → Runs ext u pc post) :
    Runs ext { t with regs := { t.regs with rbx := v } } pc post :=
  h _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

private theorem enc_253 (ext : Program) [WellFormedLayout (readRangeAsm ++ Link ext)] (t : MachineData) (post : MachineState → Prop)
    (h : ∀ u, u.regs.rbp = t.regs.rbp → u.regs.rsp = t.regs.rsp → u.regs.rsi = t.regs.rsi → u.regs.rdi = t.regs.rdi → u.regs.rdx = t.regs.rdx → u.regs.rcx = t.regs.rcx → u.regs.r8 = t.regs.r8 → u.regs.r9 = t.regs.r9 → u.regs.r10 = t.regs.r10 → u.regs.r11 = t.regs.r11 → u.regs.r12 = t.regs.r12 → u.regs.r13 = t.regs.r13 → u.regs.r14 = t.regs.r14 → u.regs.r15 = t.regs.r15 → u.df = t.df → u.dmem = t.dmem → u.regs.rbx.toBitVec = (pcAt (Link ext) 254).toBitVec + 0x5eb2#64 → Runs (Link ext) u (pcAt (Link ext) 254) post) :
    Runs (Link ext) t (pcAt (Link ext) 253) post := by
  sym =>
  kstep 1
  tactic =>
  refine set_rbx (t := t) fun v g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 gm gv => h v g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 gm ?_
  rw [gv]
  simp; try bv_omega

private theorem enc_254 (ext : Program) [WellFormedLayout (readRangeAsm ++ Link ext)] (t : MachineData) (post : MachineState → Prop)
    (h : ∀ u, u.regs.rbx = t.regs.rbx → u.regs.rbp = t.regs.rbp → u.regs.rsp = t.regs.rsp → u.regs.rsi = t.regs.rsi → u.regs.rdi = t.regs.rdi → u.regs.rdx = t.regs.rdx → u.regs.rcx = t.regs.rcx → u.regs.r8 = t.regs.r8 → u.regs.r9 = t.regs.r9 → u.regs.r10 = t.regs.r10 → u.regs.r12 = t.regs.r12 → u.regs.r13 = t.regs.r13 → u.regs.r14 = t.regs.r14 → u.regs.r15 = t.regs.r15 → u.df = t.df → u.dmem = t.dmem → u.regs.r11.toBitVec = 0x23ffffff43ffffff#64 → Runs (Link ext) u (pcAt (Link ext) 288) post) :
    Runs (Link ext) t (pcAt (Link ext) 254) post := by
  sym =>
  kstep 2
  kstep 0
  tactic => exact h _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by simp (config := { zetaDelta := true }))

/-- The table of hex digits. -/
def hexDigits : List UInt8 := ascii "0123456789ABCDEF"

theorem hex_digit : ∀ x : BitVec 4, hexDigits[x.toNat]? = some (hexDigitUpper ⟨x.setWidth 8⟩) := by decide +kernel

theorem hi_lt : ∀ x : BitVec 8, ((⟨x⟩ : UInt8) >>> 4).toBitVec.toNat < 16 := by decide +kernel
theorem lo_lt : ∀ x : BitVec 8, ((⟨x⟩ : UInt8) &&& 0xF).toBitVec.toNat < 16 := by decide +kernel

/-- One element of a list in memory, and the rest. -/
theorem at_mid (a b : List UInt8) (c : UInt8) (p : BitVec 64) (h : (a ++ c :: b).length ≤ 2 ^ 64) :
    Eq ((a ++ c :: b).At p) = Eq ([c].At (p + .ofNat 64 a.length)) ⋆ (Eq (a.At p) ⋆ Eq (b.At (p + .ofNat 64 a.length + 1#64))) := by
  have h' : a.length + (b.length + 1) ≤ 2 ^ 64 := by simpa using h
  rw [Mem.At_append_sep a (c :: b) p (by simpa using h'), show c :: b = [c] ++ b from rfl,
    Mem.At_append_sep [c] b _ (by simp; omega)]
  show _ = _
  rw [show BitVec.ofNat 64 [c].length = 1#64 from rfl]
  ac_rfl

/-- The digit for the lower half of `x`, and the rest of the table. -/
theorem hex_at (n : BitVec 8) (hn : n.toNat < 16) (p : BitVec 64) :
    ∃ F, Eq (hexDigits.At p) = Eq ([hexDigitUpper ⟨n⟩].At (p + n.setWidth 64)) ⋆ F := by
  have hd := hex_digit (n.setWidth 4)
  have e1 : (n.setWidth 4).toNat = n.toNat := by simp; omega
  have e2 : (n.setWidth 4).setWidth 8 = n := by apply BitVec.eq_of_toNat_eq; simp; omega
  rw [e1, e2] at hd
  obtain ⟨hl, hg⟩ := List.getElem?_eq_some_iff.mp hd
  have hs : hexDigits = hexDigits.take n.toNat ++ hexDigitUpper ⟨n⟩ :: hexDigits.drop (n.toNat + 1) := by
    rw [← hg, List.getElem_cons_drop, List.take_append_drop]
  have h16 : hexDigits.length = 16 := by decide
  have ht : (hexDigits.take n.toNat).length = n.toNat := by rw [List.length_take]; omega
  have hp : BitVec.ofNat 64 n.toNat = n.setWidth 64 := by apply BitVec.eq_of_toNat_eq; simp
  have h := at_mid (hexDigits.take n.toNat) (hexDigits.drop (n.toNat + 1)) (hexDigitUpper ⟨n⟩) p (by rw [← hs, h16]; decide)
  rw [← hs, ht, hp] at h
  exact ⟨_, h⟩

theorem encodeBytes_append (a b : List UInt8) : encodeBytes (a ++ b) = encodeBytes a ++ encodeBytes b := by
  simp [encodeBytes]
theorem encode_kept {c : UInt8} (a : List UInt8) (h : isUnreserved c = true) : encodeBytes (a ++ [c]) = encodeBytes a ++ [c] := by
  simp [encodeBytes, encodeByte, h]
theorem encode_escaped {c : UInt8} (a : List UInt8) (h : isUnreserved c = false) :
    encodeBytes (a ++ [c]) = encodeBytes a ++ [0x25, hexDigitUpper (c >>> 4), hexDigitUpper (c &&& 0x0F)] := by
  simp [encodeBytes, encodeByte, h]

/-- The memory at the end: the key and the table as before, `out'` in the buffer. -/
abbrev Done (key out' : List UInt8) (n kp out tbl r8 : BitVec 64) (F : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (out'.At out) ⋆ (Word n r8 ⋆ (Eq (key.At kp) ⋆ (Eq (hexDigits.At tbl) ⋆ F)))

/-- The loop, from its head with `done` encoded and `c :: rest` to go. -/
theorem enc_loop (ext : Program) [WellFormedLayout (readRangeAsm ++ Link ext)] (post : MachineState → Prop)
    (key : List UInt8) (cap : Nat) (kp out tbl r8 old : BitVec 64) (F : Mem 64 → Prop)
    (hkey : key.length < 2 ^ 32) (hcap : cap < 2 ^ 32) (t0 : MachineData)
    (h0 : t0.regs.r9.toBitVec = out ∧ t0.regs.r10.toBitVec = .ofNat 64 cap ∧ t0.regs.r8.toBitVec = r8 ∧
      t0.regs.r11.toBitVec = 0x23ffffff43ffffff#64 ∧ t0.regs.rbx.toBitVec = tbl ∧
      t0.regs.rdi.toBitVec = kp + .ofNat 64 key.length)
    (hk : ∀ u out' n, Rest t0 u → out'.length = cap →
      (u.regs.rax.toBitVec.setWidth 32 = 0#32 → ∃ pad, out' = encodeBytes key ++ 0 :: pad) →
      (u.regs.rax.toBitVec.setWidth 32 ≠ 0#32 → cap ≤ (encodeBytes key).length) →
      (u.dmem =⋆ Done key out' n kp out tbl r8 F) → Runs (Link ext) u (pcAt (Link ext) 310) post) :
    ∀ (rest : List UInt8) (c : UInt8) (done : List UInt8) (t : MachineData), key = done ++ c :: rest → Rest t0 t →
      t.regs.rdx.toBitVec = kp + .ofNat 64 done.length → t.regs.rsi.toBitVec = .ofNat 64 (encodeBytes done).length →
      (encodeBytes done).length ≤ cap →
      (t.dmem =⋆ Eq ((encodeBytes done).At out) ⋆ (Owned (cap - (encodeBytes done).length) (out + .ofNat 64 (encodeBytes done).length) ⋆
        (Word old r8 ⋆ (Eq (key.At kp) ⋆ (Eq (hexDigits.At tbl) ⋆ F))))) →
      Runs (Link ext) t (pcAt (Link ext) 288) post := by
  obtain ⟨e9, e10, e8, e11, eb, ed⟩ := h0
  -- `M e`: `e` is in the buffer so far
  obtain ⟨M, hM⟩ : ∃ M : List UInt8 → Mem 64 → Prop, ∀ e, M e = Eq (e.At out) ⋆ (Owned (cap - e.length) (out + .ofNat 64 e.length) ⋆
        (Word old r8 ⋆ (Eq (key.At kp) ⋆ (Eq (hexDigits.At tbl) ⋆ F)))) := ⟨_, fun _ => rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : List UInt8 → Mem 64 → Prop, ∀ e, G e = Owned (cap - e.length - 1) (out + .ofNat 64 e.length + 1#64) ⋆ (Eq (e.At out) ⋆
        (Word old r8 ⋆ (Eq (key.At kp) ⋆ (Eq (hexDigits.At tbl) ⋆ F)))) := ⟨_, fun _ => rfl⟩
  have open1 : ∀ e, e.length < cap → M e = Owned 1 (out + .ofNat 64 e.length) ⋆ G e := by
    intro e h
    rw [hM, hG, show cap - e.length = 1 + (cap - e.length - 1) from by omega, Owned.split 1 _ _ (by omega),
      show 1 + (cap - e.length - 1) - 1 = cap - e.length - 1 from by omega]
    ac_rfl
  have close1 : ∀ e (x : UInt8), e.length < cap → Eq ([x].At (out + .ofNat 64 e.length)) ⋆ G e = M (e ++ [x]) := by
    intro e x h
    rw [hM, hG, Mem.At_append_sep e [x] out (by simp; omega), List.length_append, show [x].length = 1 from rfl,
      show cap - (e.length + 1) = cap - e.length - 1 from by omega, BitVec.ofNat_add, ← BitVec.add_assoc]
    ac_rfl
  -- giving up leaves `out'` of the right length
  have fail : ∀ (u : MachineData) (e : List UInt8), Rest t0 u → e.length ≤ cap → cap ≤ (encodeBytes key).length → u.regs.rax.toBitVec.setWidth 32 = 0xffffffff#32 →
      (u.dmem =⋆ M e) → Runs (Link ext) u (pcAt (Link ext) 310) post := by
    intro u e r hl hbig ha hm
    rw [hM] at hm
    obtain ⟨b, hb, hm⟩ := Owned.elim (mem_perm (Q := Owned (cap - e.length) (out + .ofNat 64 e.length) ⋆ (Eq (e.At out) ⋆
        (Word old r8 ⋆ (Eq (key.At kp) ⋆ (Eq (hexDigits.At tbl) ⋆ F))))) hm (by ac_rfl))
    refine hk u (e ++ b) old r (by simp; omega) (fun h => absurd (ha.symm.trans h) (by decide)) (fun _ => hbig) (mem_perm hm ?_)
    rw [Done, Mem.At_append_sep e b out (by omega)]; ac_rfl
  have c10 : (BitVec.ofNat 64 cap).toNat = cap := by simp; omega
  have plus : ∀ n k : Nat, n ≤ cap → k ≤ 3 → (BitVec.ofNat 64 n + BitVec.ofNat 64 k).toNat = n + k := by
    intro n k h1 h2; rw [← BitVec.ofNat_add]; simp; omega
  -- one round, up to `Ladvance`
  have step : ∀ (c : UInt8) (rest done : List UInt8) (t : MachineData), key = done ++ c :: rest → Rest t0 t →
      t.regs.rdx.toBitVec = kp + .ofNat 64 done.length → t.regs.rsi.toBitVec = .ofNat 64 (encodeBytes done).length →
      (encodeBytes done).length ≤ cap → (t.dmem =⋆ M (encodeBytes done)) →
      (∀ u, Rest t0 u → u.regs.rdx.toBitVec = kp + .ofNat 64 done.length →
        u.regs.rsi.toBitVec = .ofNat 64 (encodeBytes (done ++ [c])).length → (encodeBytes (done ++ [c])).length ≤ cap →
        (u.dmem =⋆ M (encodeBytes (done ++ [c]))) → Runs (Link ext) u (pcAt (Link ext) 284) post) →
      Runs (Link ext) t (pcAt (Link ext) 288) post := by
    intro c rest done t hk' r hdx hsi hn hm adv
    have hsplit := at_mid done rest c kp (by rw [← hk']; omega)
    rw [← hk'] at hsplit
    obtain ⟨X, hX⟩ : ∃ X, M (encodeBytes done) = Eq ([c].At (kp + .ofNat 64 done.length)) ⋆ X := by
      refine ⟨Eq (done.At kp) ⋆ (Eq (rest.At (kp + .ofNat 64 done.length + 1#64)) ⋆ (Eq ((encodeBytes done).At out) ⋆
        (Owned (cap - (encodeBytes done).length) (out + .ofNat 64 (encodeBytes done).length) ⋆ (Word old r8 ⋆ (Eq (hexDigits.At tbl) ⋆ F))))), ?_⟩
      rw [hM, hsplit]; ac_rfl
    refine enc_classify ext t post c X (by rw [hdx, ← hX]; exact hm) (by rw [r.r11, e11]) (fun hu u ku hax => ?_) (fun hu u ku hax => ?_)
    · -- the byte is kept
      have whole : (encodeBytes key).length = (encodeBytes done).length + 1 + (encodeBytes rest).length := by
        rw [hk', show done ++ c :: rest = (done ++ [c]) ++ rest from by simp, encodeBytes_append, encode_kept done hu]; simp; omega
      have ru := r.trans ku.rest
      have es : u.regs.rsi.toBitVec = .ofNat 64 (encodeBytes done).length := by rw [ku.rsi]; exact hsi
      have hv : u.regs.r10.toBitVec = .ofNat 64 cap := by rw [ru.r10]; exact e10
      have hl := plus (encodeBytes done).length 1 hn (by decide)
      refine enc_278 ext u post (fun hge v rv dm _ _ _ _ _ => ?_) (fun hlt v rv dm s1 s2 s3 s4 s5 => ?_)
      · exact enc_314 ext v post fun w rw' dm' ha =>
          fail w (encodeBytes done) ((ru.trans rv).trans rw') hn (by rw [es, hv, c10, hl] at hge; have := whole; omega) ha (by rw [dm', dm, ku.dmem]; exact hm)
      · rw [es, hv, c10, hl] at hlt
        have hlt : (encodeBytes done).length + 1 < cap := Nat.lt_of_not_le hlt
        have rv' := ru.trans rv
        have ea : v.regs.r9.toBitVec + v.regs.rsi.toBitVec = out + .ofNat 64 (encodeBytes done).length := by
          rw [rv'.r9, e9, s1, es]
        refine enc_282 ext v post c (G (encodeBytes done)) (by rw [s4]; exact hax)
          (by rw [ea, ← open1 _ (by omega), dm, ku.dmem]; exact hm) fun w rw' _ w2 w3 w4 => ?_
        have he := encode_kept done hu
        have hlen : (encodeBytes (done ++ [c])).length = (encodeBytes done).length + 1 := by rw [he]; simp
        refine adv w (rv'.trans rw') (by rw [w2, s2, ku.rdx]; exact hdx) ?_ (by omega) ?_
        · rw [w3, s5, es, hlen, BitVec.ofNat_add]
        · rw [he, ← close1 _ _ (by omega), ← ea]; exact w4
    · -- the byte becomes `%XX`
      have whole : (encodeBytes key).length = (encodeBytes done).length + 3 + (encodeBytes rest).length := by
        rw [hk', show done ++ c :: rest = (done ++ [c]) ++ rest from by simp, encodeBytes_append, encode_escaped done hu]; simp; omega
      have ru := r.trans ku.rest
      have es : u.regs.rsi.toBitVec = .ofNat 64 (encodeBytes done).length := by rw [ku.rsi]; exact hsi
      have hv : u.regs.r10.toBitVec = .ofNat 64 cap := by rw [ru.r10]; exact e10
      have hl := plus (encodeBytes done).length 3 hn (by decide)
      refine enc_259 ext u post (fun hge v rv dm _ _ _ _ => ?_) (fun hlt v rv dm s1 s2 s3 s4 => ?_)
      · exact enc_317 ext v post fun w rw' dm' ha =>
          fail w (encodeBytes done) ((ru.trans rv).trans rw') hn (by rw [es, hv, c10, hl] at hge; have := whole; omega) ha (by rw [dm', dm, ku.dmem]; exact hm)
      · rw [es, hv, c10, hl] at hlt
        have hlt : (encodeBytes done).length + 3 < cap := Nat.lt_of_not_le hlt
        have rv' := ru.trans rv
        obtain ⟨e, hE⟩ : ∃ e, e = encodeBytes done := ⟨_, rfl⟩
        have he := encode_escaped done hu
        rw [← hE] at he hlt es hm
        have ea : v.regs.r9.toBitVec + v.regs.rsi.toBitVec = out + .ofNat 64 e.length := by
          rw [rv'.r9, e9, s1, es]
        refine enc_263 ext v post c (G e) (by rw [s3]; exact hax)
          (by rw [ea, ← open1 _ (by omega), dm, ku.dmem]; exact hm) fun w rw' w1 w2 w3 w4 w5 w6 => ?_
        have rw2 := rv'.trans rw'
        rw [ea, close1 _ _ (by omega)] at w6
        have l1 : (e ++ [(0x25 : UInt8)]).length = e.length + 1 := by simp
        have ea1 : w.regs.r9.toBitVec + w.regs.rsi.toBitVec + 1#64 = out + .ofNat 64 (e ++ [(0x25 : UInt8)]).length := by
          rw [rw2.r9, e9, w3, s1, es, l1, BitVec.ofNat_add, BitVec.add_assoc]
        obtain ⟨F1, hF1⟩ := hex_at (c >>> 4).toBitVec (hi_lt c.toBitVec) tbl
        have pull : ∀ (e : List UInt8) (d : UInt8) (a : BitVec 64) (F1 : Mem 64 → Prop), e.length < cap → Eq (hexDigits.At tbl) = Eq ([d].At a) ⋆ F1 →
            ∃ X, M e = Eq ([d].At a) ⋆ (Owned 1 (out + .ofNat 64 e.length) ⋆ X) ∧ G e = Eq ([d].At a) ⋆ X := by
          intro e d a F1 hl h
          refine ⟨Owned (cap - e.length - 1) (out + .ofNat 64 e.length + 1#64) ⋆ (Eq (e.At out) ⋆
            (Word old r8 ⋆ (Eq (key.At kp) ⋆ (F1 ⋆ F)))), ?_, ?_⟩
          · rw [open1 e hl, hG, h]; ac_rfl
          · rw [hG, h]; ac_rfl
        obtain ⟨X1, hx1, hg1⟩ := pull (e ++ [(0x25 : UInt8)]) _ _ F1 (by omega) hF1
        have eb1 : w.regs.rbx.toBitVec + w.regs.rcx.toBitVec = tbl + (c >>> 4).toBitVec.setWidth 64 := by rw [rw2.rbx, eb, w5]
        refine enc_267 ext w post (hexDigitUpper (c >>> 4)) X1 (by rw [eb1, ea1, ← hx1]; exact w6) fun x rx x1 x2 x3 x4 x5 => ?_
        rw [eb1, ea1, ← hg1, close1 _ _ (by omega)] at x5
        have rx2 := rw2.trans rx
        refine enc_269 ext x post c (by rw [x4, w4, s3]; exact hax) fun y ry y0 y1 y2 y3 y4 => ?_
        have ry2 := rx2.trans ry
        have l2 : (e ++ [(0x25 : UInt8)] ++ [hexDigitUpper (c >>> 4)]).length = e.length + 2 := by simp
        have ea2 : y.regs.r9.toBitVec + y.regs.rsi.toBitVec + 2#64 = out + .ofNat 64 (e ++ [(0x25 : UInt8)] ++ [hexDigitUpper (c >>> 4)]).length := by
          rw [ry2.r9, e9, y3, x3, w3, s1, es, l2, BitVec.ofNat_add, BitVec.add_assoc]
        obtain ⟨F2, hF2⟩ := hex_at (c &&& 0xF).toBitVec (lo_lt c.toBitVec) tbl
        obtain ⟨X2, hx2, hg2⟩ := pull (e ++ [(0x25 : UInt8)] ++ [hexDigitUpper (c >>> 4)]) _ _ F2 (by omega) hF2
        have eb2 : y.regs.rbx.toBitVec + y.regs.rax.toBitVec = tbl + (c &&& 0xF).toBitVec.setWidth 64 := by rw [ry2.rbx, eb, y4]
        refine enc_270 ext y post (hexDigitUpper (c &&& 0xF)) X2 (by rw [eb2, ea2, ← hx2, y0]; exact x5) fun z rz _ z2 z3 z4 => ?_
        rw [eb2, ea2, ← hg2, close1 _ _ (by omega)] at z4
        have he' : encodeBytes (done ++ [c]) = e ++ [(0x25 : UInt8)] ++ [hexDigitUpper (c >>> 4)] ++ [hexDigitUpper (c &&& 0xF)] := by rw [he]; simp
        have hlen : (encodeBytes (done ++ [c])).length = e.length + 3 := by rw [he]; simp
        refine adv z (ry2.trans rz) (by rw [z2, y2, x2, w2, s2, ku.rdx]; exact hdx) ?_ (by omega) (by rw [he']; exact z4)
        rw [z3, y1, x1, w1, s4, es, hlen, BitVec.ofNat_add]
  intro rest
  induction rest with
  | nil =>
    intro c done t hk' r hdx hsi hn hm
    refine step c [] done t hk' r hdx hsi hn (by rw [hM]; exact hm) fun u ru hd hs hl hmu => ?_
    rw [← hk'] at hs hl hmu
    refine enc_284 ext u post (fun _ v rv dm s1 _ _ => ?_) (fun h => absurd ?_ h)
    · have rv' := ru.trans rv
      have hl1 := plus (encodeBytes key).length 1 hl (by decide)
      have es : v.regs.rsi.toBitVec = .ofNat 64 (encodeBytes key).length := by rw [s1]; exact hs
      have hv : v.regs.r10.toBitVec = .ofNat 64 cap := by rw [rv'.r10]; exact e10
      refine enc_303 ext v post (fun hge w rw' dm' _ _ => ?_) (fun hlt w rw' dm' s2 _ => ?_)
      · exact enc_320 ext w post fun x rx dx ha =>
          fail x (encodeBytes key) ((rv'.trans rw').trans rx) hl (by rw [es, hv, c10, hl1] at hge; omega) ha (by rw [dx, dm', dm]; exact hmu)
      · rw [es, hv, c10, hl1] at hlt
        have hlt : (encodeBytes key).length < cap := by omega
        have rw2 := rv'.trans rw'
        have ea : w.regs.r9.toBitVec + w.regs.rsi.toBitVec = out + .ofNat 64 (encodeBytes key).length := by
          rw [rw2.r9, e9, s2, es]
        have e8' : w.regs.r8.toBitVec = r8 := by rw [rw2.r8]; exact e8
        refine enc_307 ext w post old (Owned (cap - (encodeBytes key).length - 1) (out + .ofNat 64 (encodeBytes key).length + 1#64) ⋆
          (Eq ((encodeBytes key).At out) ⋆ (Eq (key.At kp) ⋆ (Eq (hexDigits.At tbl) ⋆ F)))) ?_ fun x rx ha hx => ?_
        · rw [ea, e8', dm', dm]
          refine mem_perm hmu ?_
          rw [open1 _ hlt, hG]; ac_rfl
        · rw [ea, e8'] at hx
          obtain ⟨pad, hp, hx⟩ := Owned.elim (mem_perm (Q := Owned (cap - (encodeBytes key).length - 1) (out + .ofNat 64 (encodeBytes key).length + 1#64) ⋆
            (Eq ([0].At (out + .ofNat 64 (encodeBytes key).length)) ⋆ (Word w.regs.rsi.toBitVec r8 ⋆
            (Eq ((encodeBytes key).At out) ⋆ (Eq (key.At kp) ⋆ (Eq (hexDigits.At tbl) ⋆ F)))))) hx (by ac_rfl))
          refine hk x (encodeBytes key ++ 0 :: pad) w.regs.rsi.toBitVec (rw2.trans rx) (by simp; omega) (fun _ => ⟨pad, rfl⟩) (fun h => absurd ha h) (mem_perm hx ?_)
          rw [Done, at_mid _ _ _ _ (by simp; omega)]; ac_rfl
    · rw [hd, ru.rdi, ed, hk', List.length_append, BitVec.ofNat_add, BitVec.add_assoc]; rfl
  | cons c' rest ih =>
    intro c done t hk' r hdx hsi hn hm
    refine step c (c' :: rest) done t hk' r hdx hsi hn (by rw [hM]; exact hm) fun u ru hd hs hl hmu => ?_
    refine enc_284 ext u post (fun h => absurd h ?_) (fun _ v rv dm s1 _ s3 => ?_)
    · have hlen : key.length = done.length + (rest.length + 2) := by rw [hk']; simp
      rw [hd, ru.rdi, ed]
      clear hm hmu
      intro h
      rw [hlen] at h hkey
      bv_omega
    · have hk2 : key = (done ++ [c]) ++ c' :: rest := by rw [hk']; simp
      refine ih c' (done ++ [c]) v hk2 (ru.trans rv) ?_ (by rw [s1]; exact hs) hl (by rw [dm, ← hM]; exact hmu)
      rw [s3, hd, List.length_append, BitVec.ofNat_add, BitVec.add_assoc]; rfl

theorem at_nil (p : BitVec 64) : Eq (([] : List UInt8).At p) = emp := by
  have h := Mem.At_append_sep [] [] p (by simp)
  have h0 := Owned.zero p
  rw [← h0]; funext m; apply propext
  constructor
  · intro h; exact ⟨[], rfl, h⟩
  · rintro ⟨bs, hl, h⟩; rw [List.eq_nil_of_length_eq_zero hl] at h; exact h

set_option maxRecDepth 8000 in
theorem encode_entry (ext : Program) [WellFormedLayout (readRangeAsm ++ Link ext)] :
    entry (Link ext) "pure_uri_encode_path" = pcAt (Link ext) 243 :=
  Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf (by rfl))

theorem reserve16 (e : Nat) (r : BitVec 64) (he : e ≤ 2 ^ 34) :
    Reserve (e + 16) r = Reserve e (r - 16#64) ⋆ (Owned 8 (r - 16#64) ⋆ Owned 8 (r - 8#64)) := by
  have a0 : r - BitVec.ofNat 64 (e + 16) = r - 16#64 - BitVec.ofNat 64 e := by rw [BitVec.ofNat_add]; bv_omega
  have a1 : r - 16#64 - BitVec.ofNat 64 e + BitVec.ofNat 64 e = r - 16#64 := BitVec.sub_add_cancel _ _
  have a2 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by bv_omega
  show Owned (e + 16) _ = _
  rw [a0, Owned.split e 16 _ (by omega), a1, show Owned 16 (r - 16#64) = Owned (8 + 8) (r - 16#64) from rfl,
    Owned.split 8 8 _ (by omega), a2]

theorem reg_ext {a b : UInt64} (h : a.toBitVec = b.toBitVec) : a = b := UInt64.toBitVec_inj.mp h

/-- **The compiled key encoder writes the percent-encoded key** if it returns zero. The table of hex digits is one of the constants `lib` holds. -/
theorem encodes_correct (ext : Program) [WellFormedLayout (readRangeAsm ++ Link ext)] (w : World) {e : Nat} (he : e ≤ 2 ^ 34)
    (hhex : ∃ L, w.lib = Eq (hexDigits.At ((pcAt (Link ext) 254).toBitVec + 0x5eb2#64)) ⋆ L) :
    Encodes w (Link ext) (e + 16) := by
  obtain ⟨L, hL⟩ := hhex
  intro key cap old hkl hcl t ra P R ⟨a1, a2, hP⟩ ⟨hal, hdf, hm⟩
  subst hP
  rw [encode_entry]
  obtain ⟨T, hT⟩ : ∃ T, T = t.regs.rsp.toBitVec := ⟨_, rfl⟩
  rw [← hT, reserve16 e T he, hL] at hm
  have c10 : (BitVec.ofNat 64 cap).toNat = cap := by simp; omega
  refine enc_243 ext t _ (fun hz u b bp sp si di dx cx r8 r11 r12 r13 r14 r15 df dm n9 n10 => ?_)
    (fun hz u b bp sp si di dx cx r8 r11 r12 r13 r14 r15 df dm n9 n10 => ?_)
  · -- the empty key
    have hkey : key = [] := by
      rw [a1] at hz
      have := congrArg BitVec.toNat hz
      simp at this
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst hkey
    refine enc_323 ext u _ (fun hge v rv dv vsi vbp vdx vcx => ?_) (fun hlt v rv dv vsi vbp vdx vcx => ?_)
    · refine enc_331 ext v _ ra (Reserve e (T - 16#64) ⋆ (Owned 8 (T - 16#64) ⋆ Owned 8 (T - 8#64)) ⋆
        ((Eq (([] : List UInt8).At t.regs.rdi.toBitVec) ⋆ (Owned cap t.regs.rdx.toBitVec ⋆ Word old t.regs.r8.toBitVec)) ⋆ (w.lib ⋆ R)))
        (by rw [rv.rsp, sp, ← hT, dv, dm, hL]; exact mem_perm hm (by ac_rfl)) fun x sx dx rx ax mx => ?_
      obtain ⟨b1, hb1, hm⟩ := Owned.elim (mem_perm (Q := Owned cap t.regs.rdx.toBitVec ⋆ (RetCell ra T ⋆ (Reserve e (T - 16#64) ⋆ (Owned 8 (T - 16#64) ⋆ Owned 8 (T - 8#64)) ⋆
        ((Eq (([] : List UInt8).At t.regs.rdi.toBitVec) ⋆ Word old t.regs.r8.toBitVec) ⋆ (w.lib ⋆ R))))) hm (by rw [hL]; ac_rfl))
      refine ⟨rfl, _, ⟨b1, old, hb1, fun h => absurd (ax.symm.trans h) (by decide), fun _ => by
        rw [cx, a2, c10, si, a1] at hge; simp at hge; omega, rfl⟩, ?_, ?_, ?_, ?_⟩
      · rw [rx, rv.rsp, sp]; rfl
      · rw [dx, rv.df, df]; exact hdf
      · exact ⟨sx.1.trans (rv.rbx.trans b), sx.2.1.trans (vbp.trans bp), sx.2.2.1.trans (rv.r12.trans r12), sx.2.2.2.1.trans (rv.r13.trans r13), sx.2.2.2.2.1.trans (rv.r14.trans r14), sx.2.2.2.2.2.trans (rv.r15.trans r15)⟩
      · rw [mx, dv, dm, ← hT, reserve16 e T he]
        exact word_owned (mem_perm (Q := RetCell ra T ⋆ ((Reserve e (T - 16#64) ⋆ (Owned 8 (T - 16#64) ⋆ Owned 8 (T - 8#64))) ⋆
          ((Eq (([] : List UInt8).At t.regs.rdi.toBitVec) ⋆ (Eq (b1.At t.regs.rdx.toBitVec) ⋆ Word old t.regs.r8.toBitVec)) ⋆ (w.lib ⋆ R)))) hm (by ac_rfl))
    · have hcap : 1 ≤ cap := by
        rw [cx, a2, c10, si, a1] at hlt
        simp at hlt; omega
      have e0 : v.regs.rdx.toBitVec + v.regs.rsi.toBitVec = t.regs.rdx.toBitVec := by
        rw [vdx, dx, vsi, si, a1]; simp
      have e8 : v.regs.r8.toBitVec = t.regs.r8.toBitVec := by rw [rv.r8, r8]
      have esp : v.regs.rsp.toBitVec = T := by rw [rv.rsp, sp, hT]
      have ho : Owned cap t.regs.rdx.toBitVec = Owned 1 t.regs.rdx.toBitVec ⋆ Owned (cap - 1) (t.regs.rdx.toBitVec + 1#64) := by
        rw [← Owned.split 1 (cap - 1) _ (by omega), show 1 + (cap - 1) = cap from by omega]
      refine enc_327 ext v _ ra old (Owned (cap - 1) (t.regs.rdx.toBitVec + 1#64) ⋆ (Reserve e (T - 16#64) ⋆ (Owned 8 (T - 16#64) ⋆ Owned 8 (T - 8#64)) ⋆
        (Eq (([] : List UInt8).At t.regs.rdi.toBitVec) ⋆ (w.lib ⋆ R))))
        (by rw [e0, e8, esp, dv, dm, hL]; exact mem_perm hm (by rw [ho]; ac_rfl)) fun x sx dx' rx ax mx => ?_
      rw [e0, e8, esp] at mx
      obtain ⟨pad, hp, mx⟩ := Owned.elim (mem_perm (Q := Owned (cap - 1) (t.regs.rdx.toBitVec + 1#64) ⋆ (RetCell ra T ⋆ (Reserve e (T - 16#64) ⋆ (Owned 8 (T - 16#64) ⋆ Owned 8 (T - 8#64)) ⋆
        ((Eq (([] : List UInt8).At t.regs.rdi.toBitVec) ⋆ (Eq ([0].At t.regs.rdx.toBitVec) ⋆ Word v.regs.rsi.toBitVec t.regs.r8.toBitVec)) ⋆ (w.lib ⋆ R))))) mx (by ac_rfl))
      refine ⟨rfl, _, ⟨0 :: pad, v.regs.rsi.toBitVec, by simp; omega, fun _ => ⟨pad, by simp [encodeBytes]⟩, fun h => absurd ax h, rfl⟩, ?_, ?_, ?_, ?_⟩
      · rw [rx, esp, hT]; rfl
      · rw [dx', rv.df, df]; exact hdf
      · exact ⟨sx.1.trans (rv.rbx.trans b), sx.2.1.trans (vbp.trans bp), sx.2.2.1.trans (rv.r12.trans r12), sx.2.2.2.1.trans (rv.r13.trans r13), sx.2.2.2.2.1.trans (rv.r14.trans r14), sx.2.2.2.2.2.trans (rv.r15.trans r15)⟩
      · rw [← hT, reserve16 e T he]
        refine word_owned (mem_perm (Q := RetCell ra T ⋆ ((Reserve e (T - 16#64) ⋆ (Owned 8 (T - 16#64) ⋆ Owned 8 (T - 8#64))) ⋆
          ((Eq (([] : List UInt8).At t.regs.rdi.toBitVec) ⋆ (Eq ((0 :: pad : List UInt8).At t.regs.rdx.toBitVec) ⋆ Word v.regs.rsi.toBitVec t.regs.r8.toBitVec)) ⋆ (w.lib ⋆ R)))) mx ?_)
        rw [show (0 :: pad : List UInt8) = [0] ++ pad from rfl, Mem.At_append_sep [0] pad _ (by simp; omega),
          show BitVec.ofNat 64 [(0 : UInt8)].length = 1#64 from rfl]
        ac_rfl
  · -- the loop
    obtain ⟨c, rest, hkey⟩ : ∃ c rest, key = c :: rest := by
      cases key with
      | nil => exact absurd a1 hz
      | cons c rest => exact ⟨c, rest, rfl⟩
    refine enc_248 ext u _ T (RetCell ra T ⋆ (Reserve e (T - 16#64) ⋆ ((Eq (key.At t.regs.rdi.toBitVec) ⋆ (Owned cap t.regs.rdx.toBitVec ⋆ Word old t.regs.r8.toBitVec)) ⋆ (w.lib ⋆ R))))
      (by rw [sp, hT]) (by rw [dm, hL]; exact mem_perm hm (by ac_rfl))
      fun v vb vbp vcx vr8 vr9 vr10 vr11 vr12 vr13 vr14 vr15 vdf vsp vdx vdi vsi vm => ?_
    refine enc_253 ext v _ fun x xbp xsp xsi xdi xdx xcx xr8 xr9 xr10 xr11 xr12 xr13 xr14 xr15 xdf xm xb => ?_
    refine enc_254 ext x _ fun y yb ybp ysp ysi ydi ydx ycx yr8 yr9 yr10 yr12 yr13 yr14 yr15 ydf ym y11 => ?_
    refine enc_loop ext _ key cap t.regs.rdi.toBitVec t.regs.rdx.toBitVec ((pcAt (Link ext) 254).toBitVec + 0x5eb2#64) t.regs.r8.toBitVec old
      (L ⋆ (R ⋆ (Reserve e (T - 16#64) ⋆ (Word u.regs.rbx.toBitVec (T - 16#64) ⋆ (Word u.regs.rbp.toBitVec (T - 8#64) ⋆ RetCell ra T)))))
      hkl hcl y ⟨by rw [yr9, xr9, vr9, n9], by rw [yr10, xr10, vr10, n10, a2], by rw [yr8, xr8, vr8, r8], y11, by rw [yb, xb],
        by rw [ydi, xdi, vdi, di, si, a1]⟩ (fun z out' n rz hol hs hs' hmz => ?_) rest c [] y hkey
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by rw [ydx, xdx, vdx, di]; simp) (by rw [ysi, xsi, vsi]; simp [encodeBytes])
      (by simp [encodeBytes]) ?_
    · refine enc_310 ext z _ ra (T - 16#64) u.regs.rbx.toBitVec u.regs.rbp.toBitVec
        (Eq (out'.At t.regs.rdx.toBitVec) ⋆ (Word n t.regs.r8.toBitVec ⋆ (Eq (key.At t.regs.rdi.toBitVec) ⋆ (w.lib ⋆ (R ⋆ Reserve e (T - 16#64))))))
        (by rw [rz.rsp, ysp, xsp, vsp]) ?_ fun q qa qm qd qb qbp q12 q13 q14 q15 qsp => ?_
      · rw [show T - 16#64 + 8#64 = T - 8#64 from by bv_omega, show T - 16#64 + 16#64 = T from by bv_omega, hL]
        exact mem_perm hmz (by rw [Done]; ac_rfl)
      · refine ⟨rfl, _, ⟨out', n, hol, fun h => hs (by rw [← qa]; exact h), fun h => hs' (by rw [← qa]; exact h), rfl⟩, ?_, ?_, ?_, ?_⟩
        · rw [qsp, ← hT]; bv_omega
        · rw [qd, rz.df, ydf, xdf, vdf, df]; exact hdf
        · exact ⟨(reg_ext qb).trans b, (reg_ext qbp).trans bp, by rw [q12, rz.r12, yr12, xr12, vr12, r12], by rw [q13, rz.r13, yr13, xr13, vr13, r13],
            by rw [q14, rz.r14, yr14, xr14, vr14, r14], by rw [q15, rz.r15, yr15, xr15, vr15, r15]⟩
        · rw [qm, ← hT, reserve16 e T he]
          have h1 := word_owned (mem_perm (Q := Word u.regs.rbx.toBitVec (T - 16#64) ⋆ (Word u.regs.rbp.toBitVec (T - 8#64) ⋆ (RetCell ra T ⋆
            (Eq (out'.At t.regs.rdx.toBitVec) ⋆ (Word n t.regs.r8.toBitVec ⋆ (Eq (key.At t.regs.rdi.toBitVec) ⋆ (w.lib ⋆ (R ⋆ Reserve e (T - 16#64))))))))) hmz (by rw [Done, hL]; ac_rfl))
          have h2 := word_owned (mem_perm (Q := Word u.regs.rbp.toBitVec (T - 8#64) ⋆ (RetCell ra T ⋆ (Owned 8 (T - 16#64) ⋆
            (Eq (out'.At t.regs.rdx.toBitVec) ⋆ (Word n t.regs.r8.toBitVec ⋆ (Eq (key.At t.regs.rdi.toBitVec) ⋆ (w.lib ⋆ (R ⋆ Reserve e (T - 16#64))))))))) h1 (by ac_rfl))
          have h3 := word_owned (mem_perm (Q := RetCell ra T ⋆ (Owned 8 (T - 8#64) ⋆ (Owned 8 (T - 16#64) ⋆
            (Eq (out'.At t.regs.rdx.toBitVec) ⋆ (Word n t.regs.r8.toBitVec ⋆ (Eq (key.At t.regs.rdi.toBitVec) ⋆ (w.lib ⋆ (R ⋆ Reserve e (T - 16#64))))))))) h2 (by ac_rfl))
          exact mem_perm h3 (by ac_rfl)
    · rw [ym, xm]
      refine mem_perm vm ?_
      rw [hL, show encodeBytes ([] : List UInt8) = [] from rfl, List.length_nil, Nat.sub_zero, BitVec.add_zero,
        show Eq (([] : List UInt8).At t.regs.rdx.toBitVec) = emp from at_nil _, emp_sep]
      ac_rfl

end LeanS3Kraken.Refinement
