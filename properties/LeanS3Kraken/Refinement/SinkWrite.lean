module

/-
`sink_write`, the libcurl write callback of the GET path in `csrc/transport.c`,
as compiled in `kraken/pinned/sink_write.S`. This is the code that puts response
bytes into the caller's buffer. The proof is in `Callbacks/Sink.lean`.
-/
import Kraken.SeparationTactics
import Kraken.Tactics
import Kraken.X64.Parser
import Kraken.X64.Sep
public import Kraken.X64.OmniSemantics
public import Kraken.X64.SysV
public import LeanS3Kraken.Implementation.GetRequest

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Parser Kraken.X64.Stack Kraken.X64.SysV Std.ExtHashMap

public section

namespace LeanS3Kraken.Refinement

/-- The instructions of `kraken/pinned/sink_write.S`. -/
@[expose] def sinkWriteAsm : Program := ⸨prog|
sink_write:
  push %r12
  push %rbp
  push %rbx
  mov %rdi, %rax
  mov %rcx, %rbx
  imul %rdx, %rsi
  mov %rsi, %r12
  mov 0x8(%rcx), %rdx
  mov 0x10(%rcx), %rdi
  mov %rdx, %rbp
  sub %rdi, %rbp
  cmp %rdi, %rdx
  mov $0x0, %edx
  cmovbe %rdx, %rbp
  cmp %rsi, %rbp
  cmova %rsi, %rbp
  add (%rcx), %rdi
  mov %rbp, %rdx
  mov %rax, %rsi
  call memcpy
  add %rbp, 0x10(%rbx)
  mov %r12, %rax
  pop %rbx
  pop %rbp
  pop %r12
  ret⸩
/-- The 8-byte word `v` at address `a`. -/
abbrev Word (v a : BitVec 64) : Mem 64 → Prop := Eq ((Int.toBytes 8 v.toInt).At a)

/-- `struct mem_sink { uint8_t *buf; size_t cap; size_t len; }` at `p`. -/
abbrev Sink (p buf : BitVec 64) (cap len : Nat) : Mem 64 → Prop :=
  Word buf p ⋆ (Word (.ofNat 64 cap) (p + 8#64) ⋆ Word (.ofNat 64 len) (p + 16#64))

end LeanS3Kraken.Refinement
