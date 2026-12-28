module

/-
`copy_env` and `load_creds` in `csrc/transport.c`: the instructions, and what is assumed about
the functions they call.
-/
import Kraken.SeparationTactics
import Kraken.Tactics
import Kraken.X64.Parser
import Kraken.X64.Sep
import Std.Tactic.BVDecide
public import LeanS3Kraken.Refinement.Pool.Contracts

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Parser Kraken.X64.Stack Kraken.X64.SysV Std.ExtHashMap

@[expose] public section

namespace LeanS3Kraken.Refinement

open LeanS3Kraken.Spec LeanS3Kraken.Implementation LeanS3Kraken.Assumptions

/-- The instructions of `kraken/pinned/copy_env.S`. -/
def copyEnvAsm : Program := ⸨prog|
copy_env:
  push %r12
  push %rbp
  push %rbx
  mov %rdi, %r12
  mov %rsi, %rbp
  mov %rdx, %rdi
  call getenv
  mov %rax, %rbx
  test %rax, %rax
  lea 0x4acc(%rip), %rax
  cmove %rax, %rbx
  mov %rbx, %rdi
  call strlen
  cmp %rbp, %rax
  jae L2716
  lea 0x1(%rax), %rdx
  mov %rbx, %rsi
  mov %r12, %rdi
  call memcpy
  mov $0x0, %eax
L2711:
  pop %rbx
  pop %rbp
  pop %r12
  ret
L2716:
  mov $0xffffffff, %eax
  jmp L2711
⸩

/-- The instructions of `kraken/pinned/load_creds.S`. -/
def loadCredsAsm : Program := ⸨prog|
load_creds:
  push %rbx
  mov %rdi, %rbx
  lea 0x496b(%rip), %rdx
  mov $0x80, %esi
  call copy_env
  mov %eax, %edx
  lea 0x4b3d(%rip), %rax
  test %edx, %edx
  je L2721
L271f:
  pop %rbx
  ret
L2721:
  lea 0x80(%rbx), %rdi
  lea 0x4956(%rip), %rdx
  mov $0x80, %esi
  call copy_env
  mov %eax, %edx
  lea 0x4b16(%rip), %rax
  test %edx, %edx
  jne L271f
  lea 0x100(%rbx), %rdi
  lea 0x4947(%rip), %rdx
  mov $0x1400, %esi
  call copy_env
  mov %eax, %edx
  lea 0x4af1(%rip), %rax
  test %edx, %edx
  jne L271f
  cmpb $0x0, 0x100(%rbx)
  setne %al
  movzbl %al, %eax
  mov %eax, 0x1500(%rbx)
  lea 0x4d3b(%rip), %rax
  cmpb $0x0, (%rbx)
  je L271f
  cmpb $0x0, 0x80(%rbx)
  mov $0x0, %edx
  cmovne %rdx, %rax
  jmp L271f
⸩

/-- The last of our code that is proved, in the order it has in the library. -/
abbrev Keys (ext : Program) : Program := copyEnvAsm ++ (loadCredsAsm ++ ext)

/-- What is assumed about libc and the environment. `Lit` also stands for the values in the
    environment: nothing changes them during a call. -/
structure LibsCreds (w : World) (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (d : Nat) : Prop where
  /-- The value of the variable, or null if it is not set. -/
  getenv : ∀ name, FnAt ext w.lib d (entry ext "getenv")
    (fun t P => w.Lit t.regs.rdi.toBitVec name ∧ P = emp)
    (fun _ s Q => ((s.regs.rax.toBitVec = 0#64 ∧ w.env name = none) ∨
      (s.regs.rax.toBitVec ≠ 0#64 ∧ ∃ v, w.env name = some v ∧ 0 ∉ v ∧ w.Lit s.regs.rax.toBitVec v)) ∧ Q = emp)
  strlen_env : ∀ v : List UInt8, 0 ∉ v → FnAt ext w.lib d (entry ext "strlen")
    (fun t P => w.Lit t.regs.rdi.toBitVec v ∧ P = emp)
    (fun _ s Q => s.regs.rax.toBitVec = .ofNat 64 v.length ∧ v.length < 2 ^ 64 ∧ Q = emp)
  /-- Copies a value and the zero after it. -/
  memcpy_env : ∀ v : List UInt8, v.length < 2 ^ 32 → FnAt ext w.lib d (entry ext "memcpy")
    (fun t P => t.regs.rdx.toBitVec = .ofNat 64 (v.length + 1) ∧ w.Lit t.regs.rsi.toBitVec v ∧ P = Owned (v.length + 1) t.regs.rdi.toBitVec)
    (fun t _ Q => Q = Eq ((v ++ [0]).At t.regs.rdi.toBitVec))

/-- The strings the code points to. The addresses it returns are not null. -/
structure CredsLiterals (w : World) (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled (Keys ext)))))] : Prop where
  empty : w.Lit ((pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1324).toBitVec + 0x4acc#64) []
  key : w.Lit ((pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1346).toBitVec + 0x496b#64) (ascii "AWS_ACCESS_KEY_ID")
  long_key : w.Lit ((pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1350).toBitVec + 0x4b3d#64) (ascii "AWS credentials in the environment are too long") ∧ (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1350).toBitVec + 0x4b3d#64 ≠ 0#64
  secret : w.Lit ((pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1358).toBitVec + 0x4956#64) (ascii "AWS_SECRET_ACCESS_KEY")
  long_secret : w.Lit ((pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1362).toBitVec + 0x4b16#64) (ascii "AWS credentials in the environment are too long") ∧ (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1362).toBitVec + 0x4b16#64 ≠ 0#64
  token : w.Lit ((pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1366).toBitVec + 0x4947#64) (ascii "AWS_SESSION_TOKEN")
  long_token : w.Lit ((pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1370).toBitVec + 0x4af1#64) (ascii "AWS credentials in the environment are too long") ∧ (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1370).toBitVec + 0x4af1#64 ≠ 0#64
  missing : w.Lit ((pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1377).toBitVec + 0x4d3b#64) (ascii "AWS credentials not found in the environment") ∧ (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1377).toBitVec + 0x4d3b#64 ≠ 0#64

end LeanS3Kraken.Refinement
