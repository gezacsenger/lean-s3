module

/-
`src_read`, the libcurl read callback of the PUT path in `csrc/transport.c`, as compiled
in `kraken/pinned/src_read.S`. This is the code that hands the caller's bytes to libcurl.
The proof is in `Callbacks/Source.lean`.
-/
import Kraken.SeparationTactics
import Kraken.Tactics
import Kraken.X64.Parser
import Kraken.X64.Sep
import Std.Tactic.BVDecide
public import LeanS3Kraken.Refinement.ReadRange.Contracts

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Parser Kraken.X64.Stack Kraken.X64.SysV Std.ExtHashMap

public section

namespace LeanS3Kraken.Refinement

/-- The instructions of `kraken/pinned/src_read.S`. -/
@[expose] def srcReadAsm : Program := ⸨prog|
src_read:
  push %rbp
  push %rbx
  sub $0x8, %rsp
  mov %rcx, %rbp
  mov 0x10(%rcx), %rax
  mov 0x8(%rcx), %rbx
  sub %rax, %rbx
  imul %rdx, %rsi
  cmp %rsi, %rbx
  cmova %rsi, %rbx
  add (%rcx), %rax
  mov %rax, %rsi
  mov %rbx, %rdx
  call memcpy
  add %rbx, 0x10(%rbp)
  mov %rbx, %rax
  add $0x8, %rsp
  pop %rbx
  pop %rbp
  ret⸩

/-- `struct mem_src { const uint8_t *buf; size_t len; size_t off; }` at `p`. -/
abbrev Src (p buf : BitVec 64) (len off : Nat) : Mem 64 → Prop :=
  Word buf p ⋆ (Word (.ofNat 64 len) (p + 8#64) ⋆ Word (.ofNat 64 off) (p + 16#64))

/-- The bytes one call hands over: the next ones of the body, at most `room`. -/
@[expose] def srcStep (data : List UInt8) (off room : Nat) : List UInt8 := (data.drop off).take room

end LeanS3Kraken.Refinement
