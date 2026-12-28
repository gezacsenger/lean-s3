module

/-
The small C functions `jthrow`, `jstr`, `jarg` and `build_host` (`kraken/pinned/`), linked after
`sign_and_apply_headers`, and what their proofs assume of the JVM and libc (`Jni`, `OutsideHelpers`).
-/
import Kraken.SeparationTactics
import Kraken.Tactics
import Kraken.X64.Parser
import Kraken.X64.Sep
import Std.Tactic.BVDecide
public import LeanS3Kraken.Refinement.SignedRead

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Parser Kraken.X64.Stack Kraken.X64.SysV Std.ExtHashMap

@[expose] public section

namespace LeanS3Kraken.Refinement

open LeanS3Kraken.Spec LeanS3Kraken.Implementation LeanS3Kraken.Assumptions

/-- The instructions of `kraken/pinned/jthrow.S`. -/
def jthrowAsm : Program := ⸨prog|
jthrow:
  push %rbp
  push %rbx
  sub $0x8, %rsp
  mov %rdi, %rbx
  mov %rsi, %rbp
  mov (%rdi), %rax
  lea 0x50ee(%rip), %rsi
  call *0x30(%rax)
  test %rax, %rax
  je L23c6
  mov %rax, %rsi
  mov (%rbx), %rax
  mov %rbp, %rdx
  mov %rbx, %rdi
  call *0x70(%rax)
L23c6:
  add $0x8, %rsp
  pop %rbx
  pop %rbp
  ret⸩

/-- The instructions of `kraken/pinned/jstr.S`. -/
def jstrAsm : Program := ⸨prog|
jstr:
  push %r13
  push %r12
  push %rbp
  push %rbx
  sub $0x8, %rsp
  mov %rsi, %rbp
  test %rsi, %rsi
  je L262c
  mov %rdi, %rbx
  mov (%rdi), %rax
  call *0x720(%rax)
  test %al, %al
  jne L2631
  mov (%rbx), %rax
  mov $0x0, %edx
  mov %rbp, %rsi
  mov %rbx, %rdi
  call *0x548(%rax)
  mov %rax, %r12
  test %rax, %rax
  je L25f7
  mov %rax, %rdi
  call strdup
  mov %rax, %r13
  mov (%rbx), %rax
  mov %r12, %rdx
  mov %rbp, %rsi
  mov %rbx, %rdi
  call *0x550(%rax)
  test %r13, %r13
  je L261b
L25e9:
  mov %r13, %rax
  add $0x8, %rsp
  pop %rbx
  pop %rbp
  pop %r12
  pop %r13
  ret
L25f7:
  mov (%rbx), %rax
  mov %rbx, %rdi
  call *0x720(%rax)
  mov %r12, %r13
  test %al, %al
  jne L25e9
  lea 0x5054(%rip), %rsi
  mov %rbx, %rdi
  call jthrow
  jmp L25e9
L261b:
  lea 0x5043(%rip), %rsi
  mov %rbx, %rdi
  call jthrow
  jmp L25e9
L262c:
  mov %rsi, %r13
  jmp L25e9
L2631:
  mov $0x0, %r13d
  jmp L25e9⸩

/-- The instructions of `kraken/pinned/jarg.S`. -/
def jargAsm : Program := ⸨prog|
jarg:
  push %rbp
  push %rbx
  sub $0x8, %rsp
  mov %rdi, %rbp
  mov %rsi, %rbx
  test %rsi, %rsi
  je L265c
L264a:
  mov %rbx, %rsi
  mov %rbp, %rdi
  call jstr
  add $0x8, %rsp
  pop %rbx
  pop %rbp
  ret
L265c:
  mov (%rdi), %rax
  call *0x720(%rax)
  test %al, %al
  jne L264a
  lea 0x500c(%rip), %rsi
  mov %rbp, %rdi
  call jthrow
  jmp L264a⸩

/-- The instructions of `kraken/pinned/build_host.S`. -/
def buildHostAsm : Program := ⸨prog|
build_host:
  push %r12
  push %rbp
  push %rbx
  mov %rdi, %r12
  mov %rsi, %rbp
  test %r8, %r8
  je L2798
  mov %r8, %rbx
  cmpb $0x0, (%r8)
  je L2798
  lea 0x5010(%rip), %rsi
  mov %r8, %rdi
  call strstr
  lea 0x3(%rax), %rdx
  test %rax, %rax
  cmovne %rdx, %rbx
  mov %rbx, %rcx
  lea 0x51b9(%rip), %rdx
  mov %rbp, %rsi
  mov %r12, %rdi
  mov $0x0, %eax
  call snprintf
  jmp L27c0
L2798:
  test %rcx, %rcx
  lea 0x4fc4(%rip), %r8
  cmovne %rcx, %r8
  mov %rdx, %rcx
  lea 0x4fcd(%rip), %rdx
  mov %rbp, %rsi
  mov %r12, %rdi
  mov $0x0, %eax
  call snprintf
L27c0:
  movb $0x0, -0x1(%r12, %rbp, 1)
  pop %rbx
  pop %rbp
  pop %r12
  ret⸩

abbrev Helpers (ext : Program) : Program := jthrowAsm ++ (jstrAsm ++ (jargAsm ++ (buildHostAsm ++ ext)))

/-! ### The functions they call -/

/-- The entries of the JNI function table that `World` does not name, and what they work on. -/
structure Jni where
  findClass : BitVec 64
  throwNew : BitVec 64
  getChars : BitVec 64
  releaseChars : BitVec 64
  /-- The rest of the thread's state. -/
  Thread : BitVec 64 → Bool → Mem 64 → Prop
  /-- What the JVM keeps for a string it has lent out. -/
  Lent : BitVec 64 → Nat → Mem 64 → Prop
  /-- A reference to the class `java.io.IOException`. -/
  IOException : BitVec 64 → Prop

/-- A string lent by the JVM. -/
def Chars (j : Jni) (p : BitVec 64) (s : List UInt8) : Mem 64 → Prop :=
  Eq ((s ++ [0]).At p) ⋆ j.Lent p s.length

/-- What is assumed about the JVM and libc, besides `OutsideSign`. -/
structure OutsideHelpers (w : World) (j : Jni) (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (d : Nat) : Prop where
  /-- These functions are in the table. -/
  table : ∀ env b, w.JvmState env b = Word j.findClass (w.jniTable + 0x30#64) ⋆ (Word j.throwNew (w.jniTable + 0x70#64) ⋆
    (Word j.getChars (w.jniTable + 0x548#64) ⋆ (Word j.releaseChars (w.jniTable + 0x550#64) ⋆ j.Thread env b)))
  /-- Returns the class, or null with an exception pending. None may be before. -/
  findClass : FnAt ext w.lib d (Int64.ofBitVec j.findClass)
    (fun t P => w.Lit t.regs.rsi.toBitVec (ascii "java/io/IOException") ∧ P = Jvm w t.regs.rdi.toBitVec false)
    (fun t s Q => (s.regs.rax.toBitVec = 0#64 ∧ Q = Jvm w t.regs.rdi.toBitVec true) ∨
      (s.regs.rax.toBitVec ≠ 0#64 ∧ j.IOException s.regs.rax.toBitVec ∧ Q = Jvm w t.regs.rdi.toBitVec false))
  /-- Leaves an exception pending: the new one, or the error that stopped it. -/
  throwNew : ∀ (M : Mem 64 → Prop) (msg : List UInt8), FnAt ext w.lib d (Int64.ofBitVec j.throwNew)
    (fun t P => j.IOException t.regs.rsi.toBitVec ∧ (w.Lit t.regs.rdx.toBitVec msg ∨ Holds M t.regs.rdx.toBitVec (msg ++ [0])) ∧
      P = Jvm w t.regs.rdi.toBitVec false ⋆ M)
    (fun t _ Q => Q = Jvm w t.regs.rdi.toBitVec true ⋆ M)
  /-- Lends the string's bytes, none of them zero. Or returns null, with an exception pending
      or without: JNI promises neither. -/
  getChars : ∀ s, FnAt ext w.lib d (Int64.ofBitVec j.getChars)
    (fun t P => w.JStr t.regs.rsi.toBitVec (some s) ∧ t.regs.rdx.toBitVec = 0#64 ∧ P = Jvm w t.regs.rdi.toBitVec false)
    (fun t r Q => (r.regs.rax.toBitVec = 0#64 ∧ w.Fails ∧ ∃ b, Q = Jvm w t.regs.rdi.toBitVec b) ∨
      (r.regs.rax.toBitVec ≠ 0#64 ∧ 0 ∉ s ∧ s.length < 2 ^ 63 ∧
        Q = Jvm w t.regs.rdi.toBitVec false ⋆ Chars j r.regs.rax.toBitVec s))
  releaseChars : ∀ s, FnAt ext w.lib d (Int64.ofBitVec j.releaseChars)
    (fun t P => w.JStr t.regs.rsi.toBitVec (some s) ∧ P = Jvm w t.regs.rdi.toBitVec false ⋆ Chars j t.regs.rdx.toBitVec s)
    (fun t _ Q => Q = Jvm w t.regs.rdi.toBitVec false)
  /-- Only the null reference is a null string. -/
  null : ∀ p o, w.JStr p o → (p = 0#64 ↔ o = none)
  /-- Returns a copy, or null. -/
  strdup : ∀ (M : Mem 64 → Prop) (s : List UInt8), FnAt ext w.lib d (entry ext "strdup")
    (fun t P => Str w M t.regs.rdi.toBitVec s ∧ P = M)
    (fun _ r Q => ∃ v, ((v = none ∧ w.Fails) ∨ v = some s) ∧ Q = OStr w r.regs.rax.toBitVec v ⋆ M)

theorem OutsideHelpers.mono {ext : Program} [WellFormedLayout (readRangeAsm ++ ext)] {w : World} {j : Jni} {d d' : Nat}
    (hd : d ≤ d') (hd' : d' ≤ 2 ^ 34) (h : OutsideHelpers w j ext d) : OutsideHelpers w j ext d' where
  table := h.table
  findClass := h.findClass.mono hd hd'
  throwNew a b := (h.throwNew a b).mono hd hd'
  getChars a := (h.getChars a).mono hd hd'
  releaseChars a := (h.releaseChars a).mono hd hd'
  null := h.null
  strdup a b := (h.strdup a b).mono hd hd'

/-- What `ExceptionCheck` does, as in `LibsBefore`. -/
def Checks (w : World) (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (d : Nat) : Prop :=
  ∀ b, FnAt ext w.lib d (Int64.ofBitVec w.checkException)
    (fun t P => P = Jvm w t.regs.rdi.toBitVec b)
    (fun t s Q => (s.regs.rax.toBitVec.setWidth 8 = 0#8 ↔ b = false) ∧ Q = Jvm w t.regs.rdi.toBitVec b)

/-- The constants the code points to. -/
structure HelperLiterals (w : World) (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers ext))] : Prop where
  ioException : w.Lit ((pcAt (Headers (Helpers ext)) 795).toBitVec + 0x50ee#64) (ascii "java/io/IOException")
  memory : w.Lit ((pcAt (Headers (Helpers ext)) 856).toBitVec + 0x5054#64) (ascii "lean-s3: out of memory")
  memory2 : w.Lit ((pcAt (Headers (Helpers ext)) 861).toBitVec + 0x5043#64) (ascii "lean-s3: out of memory")
  missing : w.Lit ((pcAt (Headers (Helpers ext)) 892).toBitVec + 0x500c#64) (ascii "lean-s3: missing argument")
  host : w.Lit ((pcAt (Headers (Helpers ext)) 925).toBitVec + 0x4fcd#64) (ascii "%s.s3.%s.amazonaws.com")

end LeanS3Kraken.Refinement
