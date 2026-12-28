module

/-
`curl_pool_acquire`, `with_limits` and `curl_pool_key_init` in `csrc/transport.c`: the instructions, what the pool
is in memory, and what is assumed about the functions they call.
-/
import Kraken.SeparationTactics
import Kraken.Tactics
import Kraken.X64.Parser
import Kraken.X64.Sep
import Std.Tactic.BVDecide
public import LeanS3Kraken.Refinement.Put.Contracts

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Parser Kraken.X64.Stack Kraken.X64.SysV Std.ExtHashMap

@[expose] public section

namespace LeanS3Kraken.Refinement

open LeanS3Kraken.Spec LeanS3Kraken.Implementation LeanS3Kraken.Assumptions

/-- The instructions of `kraken/pinned/curl_pool_acquire.S`. -/
def poolAcquireAsm : Program := ⸨prog|
curl_pool_acquire:
  push %r14
  push %r13
  push %r12
  push %rbp
  push %rbx
  mov %rdi, %r12
  lea 0x209(%rip), %rsi
  lea 0x6c8b(%rip), %rdi
  call pthread_once
  mov $0x0, %ebx
  cmpl $0x0, 0x6c7e(%rip)
  je L3686
  mov 0x6c76(%rip), %edi
  call pthread_getspecific
  mov %rax, %r13
  test %rax, %rax
  je L3622
L357b:
  mov 0x840(%r13), %r14d
  test %r14d, %r14d
  jle L35b1
  mov %r13, %rbp
  mov $0x0, %ebx
L358f:
  mov %r12, %rsi
  mov %rbp, %rdi
  call strcmp
  test %eax, %eax
  je L365e
  add $0x1, %ebx
  add $0x108, %rbp
  cmp %r14d, %ebx
  jne L358f
L35b1:
  call curl_easy_init
  mov %rax, %rbx
  test %rax, %rax
  je L3686
  mov 0x840(%r13), %eax
  cmp $0x7, %eax
  jle L3692
  mov 0x100(%r13), %rdi
  call curl_easy_cleanup
  lea 0x108(%r13), %rsi
  mov $0x738, %edx
  mov %r13, %rdi
  call memmove
  lea 0x738(%r13), %rdi
  mov $0xff, %edx
  mov %r12, %rsi
  call strncpy
  movb $0x0, 0x837(%r13)
  mov %rbx, 0x838(%r13)
  mov %rbx, %rdi
  call with_limits
  mov %rax, %rbx
  jmp L3686
L3622:
  mov $0x848, %esi
  mov $0x1, %edi
  call calloc
  mov %rax, %r13
  test %rax, %rax
  je L364c
  mov %rax, %rsi
  mov 0x6b9e(%rip), %edi
  call pthread_setspecific
  jmp L357b
L364c:
  call curl_easy_init
  mov %rax, %rdi
  call with_limits
  mov %rax, %rbx
  jmp L3686
L365e:
  movslq %ebx, %rbx
  mov %rbx, %rax
  shl $0x5, %rax
  add %rbx, %rax
  mov 0x100(%r13, %rax, 8), %rbx
  mov %rbx, %rdi
  call curl_easy_reset
  mov %rbx, %rdi
  call with_limits
  mov %rax, %rbx
L3686:
  mov %rbx, %rax
  pop %rbx
  pop %rbp
  pop %r12
  pop %r13
  pop %r14
  ret
L3692:
  cltq
  mov %rax, %rdx
  shl $0x5, %rdx
  add %rdx, %rax
  lea 0x0(%r13, %rax, 8), %rdi
  mov $0xff, %edx
  mov %r12, %rsi
  call strncpy
  mov 0x840(%r13), %eax
  movslq %eax, %rcx
  mov %rcx, %rdx
  shl $0x5, %rdx
  lea (%rdx, %rcx, 1), %rsi
  movb $0x0, 0xff(%r13, %rsi, 8)
  mov %rbx, 0x100(%r13, %rsi, 8)
  add $0x1, %eax
  mov %eax, 0x840(%r13)
  mov %rbx, %rdi
  call with_limits
  mov %rax, %rbx
  jmp L3686⸩

/-- The instructions of `kraken/pinned/with_limits.S`. -/
def withLimitsAsm : Program := ⸨prog|
with_limits:
  push %rbx
  mov %rdi, %rbx
  mov $0x1, %edx
  mov $0x63, %esi
  mov $0x0, %eax
  call curl_easy_setopt
  mov $0xa, %edx
  mov $0x4e, %esi
  mov %rbx, %rdi
  mov $0x0, %eax
  call curl_easy_setopt
  mov $0x1, %edx
  mov $0x13, %esi
  mov %rbx, %rdi
  mov $0x0, %eax
  call curl_easy_setopt
  mov $0x1e, %edx
  mov $0x14, %esi
  mov %rbx, %rdi
  mov $0x0, %eax
  call curl_easy_setopt
  mov %rbx, %rax
  pop %rbx
  ret⸩

/-- The instructions of `kraken/pinned/curl_pool_key_init.S`. -/
def keyInitAsm : Program := ⸨prog|
curl_pool_key_init:
  sub $0x8, %rsp
  lea 0x37f(%rip), %rsi
  lea 0x6a7f(%rip), %rdi
  call pthread_key_create
  test %eax, %eax
  sete %al
  movzbl %al, %eax
  mov %eax, 0x6a68(%rip)
  add $0x8, %rsp
  ret
⸩

/-- All of our code that is proved, in the order it has in the library. -/
abbrev Pooled (ext : Program) : Program := poolAcquireAsm ++ (withLimitsAsm ++ (keyInitAsm ++ ext))

/-! ### The pool in memory -/

/-- A 32-bit number at this address. -/
abbrev Half (v : BitVec 32) (a : BitVec 64) : Mem 64 → Prop := Eq ((Int.toBytes 4 v.toInt).At a)

/-- What libcurl and pthreads keep, and where our global variables are. -/
structure PoolParts where
  /-- A curl handle from `curl_easy_init` with these options, whose last response had this
      status. -/
  Curl : BitVec 64 → CurlOpts → BitVec 64 → Mem 64 → Prop
  /-- `g_pool_once`, before or after `pthread_once` ran the setup. -/
  Once : Bool → Mem 64 → Prop
  /-- This key exists, and this is the thread's value for it. -/
  Key : BitVec 32 → BitVec 64 → Mem 64 → Prop
  /-- The addresses of `g_pool_once`, `g_pool_key_ok`, `g_pool_key` and `curl_pool_destroy`. -/
  onceVar : BitVec 64
  okVar : BitVec 64
  keyVar : BitVec 64
  destroy : BitVec 64
  /-- The stack `pthread_key_create` needs. -/
  createStack : Nat

/-- One entry of the pool: the 256 bytes of `host`, and the handle. -/
abbrev Slot : Type := List UInt8 × BitVec 64

def slotBytes (s : Slot) : List UInt8 := s.1 ++ Int.toBytes 8 s.2.toInt

def GoodSlot (s : Slot) : Prop := s.1.length = 256 ∧ 0 ∈ s.1 ∧ s.2 ≠ 0#64

section
variable (w : World) (T : PoolParts)

/-- A handle nobody is using. -/
def Idle (h : BitVec 64) : Mem 64 → Prop := fun m => ∃ o status, T.Curl h o status m

def Idles : List Slot → Mem 64 → Prop
  | [] => emp
  | s :: ss => Idle T s.2 ⋆ Idles ss

/-- `struct curl_pool` at `p`, with these entries in use. A null pointer is no pool. -/
def Table (p : BitVec 64) (ss : List Slot) : Mem 64 → Prop :=
  if p = 0#64 then fun m => ss = [] ∧ emp m else
    Eq ((ss.flatMap slotBytes).At p) ⋆ (Owned (264 * (8 - ss.length)) (p + .ofNat 64 (264 * ss.length)) ⋆
      (Half (.ofNat 32 ss.length) (p + 0x840#64) ⋆ (Owned 4 (p + 0x844#64) ⋆ w.Alloc p 0x848)))

/-- Memory nobody has a pointer to any more. The C code loses the handle or the pool if
    there is no memory for the pool or for the thread's pointer to it. -/
def Lost : Mem 64 → Prop := fun _ => True

/-- The setup has run and made this key. -/
def Keyed (k : BitVec 32) : Mem 64 → Prop := T.Once true ⋆ (Half 1#32 T.okVar ⋆ Half k T.keyVar)

/-- The setup has not run yet. -/
def Unset : Mem 64 → Prop := T.Once false ⋆ (Owned 4 T.okVar ⋆ (Owned 4 T.keyVar ⋆ Lost))

/-- The setup has run, and there was no key to be had. This process has no pool. -/
def Keyless : Mem 64 → Prop := T.Once true ⋆ (Half 0#32 T.okVar ⋆ (Owned 4 T.keyVar ⋆ Lost))

/-- This thread's pool once the key exists. -/
def PoolAt (k : BitVec 32) (p : BitVec 64) (ss : List Slot) : Mem 64 → Prop :=
  Keyed T k ⋆ (T.Key k p ⋆ (Table w p ss ⋆ (Idles T ss ⋆ Lost)))

/-- This thread's pool, with every handle in it. It has no key only if making one failed. -/
def PoolMem : Mem 64 → Prop := fun m =>
  Unset T m ∨ (w.Fails ∧ Keyless T m) ∨ ∃ k p ss, ss.length ≤ 8 ∧ (∀ s ∈ ss, GoodSlot s) ∧ PoolAt w T k p ss m

/-- A handle taken from the pool, and the rest: memory that is a pool again once the handle
    is back. If libcurl had no memory for a handle, a null pointer and the pool. -/
def LentMem (h : BitVec 64) (o : CurlOpts) (status : BitVec 64) : Mem 64 → Prop := fun m =>
  (h = 0#64 ∧ w.Fails ∧ PoolMem w T m) ∨
    (h ≠ 0#64 ∧ ∃ rest : Mem 64 → Prop, (∀ m, (Idle T h ⋆ rest) m → PoolMem w T m) ∧ (T.Curl h o status ⋆ rest) m)

/-- `World.giveBack` holds for these. -/
theorem lent_back (h : BitVec 64) (o : CurlOpts) (status : BitVec 64) (m : Mem 64) (hm : LentMem w T h o status m) : PoolMem w T m := by
  rcases hm with ⟨_, _, hm⟩ | ⟨_, rest, back, hm⟩
  · exact hm
  · exact back m (sep_mono (fun _ hx => ⟨o, status, hx⟩) (fun _ h => h) hm)

/-- The pool the other proofs talk about is this one. -/
structure PoolLayout : Prop where
  pool : w.Pool = PoolMem w T
  easy : w.Easy = LentMem w T

/-- What is assumed about libc and libcurl for the pool. -/
structure LibsPool (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (d : Nat) : Prop where
  /-- The first time, `pthread_once` runs the function it is given, here our own setup. So
      if that works for `A` and `B`, the call does. -/
  once_first : ∀ (A : Mem 64 → Prop) (B : (Mem 64 → Prop) → Prop),
    FnAt ext w.lib (T.createStack + 0x10) (entry ext "curl_pool_key_init") (fun _ P => P = A) (fun _ _ Q => B Q) →
    FnAt ext w.lib d (entry ext "pthread_once")
      (fun t P => t.regs.rdi.toBitVec = T.onceVar ∧ t.regs.rsi.toBitVec = (entry ext "curl_pool_key_init").toBitVec ∧ P = T.Once false ⋆ A)
      (fun _ _ Q => ∃ Q', B Q' ∧ Q = T.Once true ⋆ Q')
  /-- After that it does nothing. -/
  once_again : FnAt ext w.lib d (entry ext "pthread_once")
    (fun t P => t.regs.rdi.toBitVec = T.onceVar ∧ P = T.Once true) (fun _ _ Q => Q = T.Once true)
  /-- Makes a key, for which no thread has a value yet, or fails. -/
  key_create : FnAt ext w.lib T.createStack (entry ext "pthread_key_create")
    (fun t P => t.regs.rdi.toBitVec = T.keyVar ∧ t.regs.rsi.toBitVec = T.destroy ∧ P = Owned 4 T.keyVar)
    (fun _ s Q => (s.regs.rax.toBitVec.setWidth 32 = 0#32 ∧ ∃ k, Q = Half k T.keyVar ⋆ T.Key k 0#64) ∨
      (s.regs.rax.toBitVec.setWidth 32 ≠ 0#32 ∧ w.Fails ∧ Q = Owned 4 T.keyVar))
  create_stack : T.createStack ≤ 2 ^ 32
  getspecific : ∀ k v, FnAt ext w.lib d (entry ext "pthread_getspecific")
    (fun t P => t.regs.rdi.toBitVec.setWidth 32 = k ∧ P = T.Key k v)
    (fun _ s Q => s.regs.rax.toBitVec = v ∧ Q = T.Key k v)
  /-- Sets the value, or fails and leaves the old one. -/
  setspecific : ∀ k v, FnAt ext w.lib d (entry ext "pthread_setspecific")
    (fun t P => t.regs.rdi.toBitVec.setWidth 32 = k ∧ P = T.Key k v)
    (fun t _ Q => ∃ v', (v' = v ∨ v' = t.regs.rsi.toBitVec) ∧ Q = T.Key k v')
  calloc : FnAt ext w.lib d (entry ext "calloc")
    (fun t P => t.regs.rdi.toBitVec = 1#64 ∧ t.regs.rsi.toBitVec = 0x848#64 ∧ P = emp)
    (fun _ s Q => (s.regs.rax.toBitVec = 0#64 ∧ Q = emp) ∨ (s.regs.rax.toBitVec ≠ 0#64 ∧
      Q = Eq ((List.replicate 0x848 0).At s.regs.rax.toBitVec) ⋆ w.Alloc s.regs.rax.toBitVec 0x848))
  /-- Reads two terminated strings. What it returns decides only which handle is used. -/
  strcmp : ∀ a b : List UInt8, 0 ∈ a → 0 ∈ b → FnAt ext w.lib d (entry ext "strcmp")
    (fun t P => P = Eq (a.At t.regs.rdi.toBitVec) ⋆ Eq (b.At t.regs.rsi.toBitVec))
    (fun t _ Q => Q = Eq (a.At t.regs.rdi.toBitVec) ⋆ Eq (b.At t.regs.rsi.toBitVec))
  /-- Reads a terminated string and writes 255 bytes. -/
  strncpy : ∀ src : List UInt8, 0 ∈ src → FnAt ext w.lib d (entry ext "strncpy")
    (fun t P => t.regs.rdx.toBitVec = 0xff#64 ∧ P = Owned 255 t.regs.rdi.toBitVec ⋆ Eq (src.At t.regs.rsi.toBitVec))
    (fun t _ Q => Q = Owned 255 t.regs.rdi.toBitVec ⋆ Eq (src.At t.regs.rsi.toBitVec))
  /-- Moves the last 7 of 8 entries to the front. -/
  memmove : ∀ bs : List UInt8, bs.length = 0x840 → FnAt ext w.lib d (entry ext "memmove")
    (fun t P => t.regs.rsi.toBitVec = t.regs.rdi.toBitVec + 0x108#64 ∧ t.regs.rdx.toBitVec = 0x738#64 ∧ P = Eq (bs.At t.regs.rdi.toBitVec))
    (fun t _ Q => ∃ tail : List UInt8, tail.length = 0x108 ∧ Q = Eq ((bs.drop 0x108 ++ tail).At t.regs.rdi.toBitVec))
  init : FnAt ext w.lib d (entry ext "curl_easy_init") (fun _ P => P = emp)
    (fun _ s Q => (s.regs.rax.toBitVec = 0#64 ∧ w.Fails ∧ Q = emp) ∨
      (s.regs.rax.toBitVec ≠ 0#64 ∧ ∃ status, Q = T.Curl s.regs.rax.toBitVec {} status))
  /-- Forgets all options. -/
  reset : ∀ o status, FnAt ext w.lib d (entry ext "curl_easy_reset")
    (fun t P => P = T.Curl t.regs.rdi.toBitVec o status) (fun t _ Q => ∃ status', Q = T.Curl t.regs.rdi.toBitVec {} status')
  cleanup : ∀ o status, FnAt ext w.lib d (entry ext "curl_easy_cleanup")
    (fun t P => P = T.Curl t.regs.rdi.toBitVec o status) (fun _ _ Q => Q = emp)
  /-- `CURLOPT_NOSIGNAL`, `CURLOPT_CONNECTTIMEOUT`, `CURLOPT_LOW_SPEED_LIMIT` and
      `CURLOPT_LOW_SPEED_TIME`. `CurlOpts` leaves them out: `perform` may fail for any reason. -/
  setopt_limit : ∀ o status, FnAt ext w.lib d (entry ext "curl_easy_setopt")
    (fun t P => (t.regs.rsi.toBitVec, t.regs.rdx.toBitVec) ∈ [(0x63#64, 1#64), (0x4e#64, 10#64), (0x13#64, 1#64), (0x14#64, 30#64)] ∧
      P = w.Easy t.regs.rdi.toBitVec o status)
    (fun t _ Q => Q = w.Easy t.regs.rdi.toBitVec o status)

/-- The addresses the code computes. -/
structure PoolLiterals (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled ext))))] : Prop where
  init : (pcAt (Headers (Helpers (Put (Pooled ext)))) 1169).toBitVec + 0x209#64 = (entry (Headers (Helpers (Put (Pooled ext)))) "curl_pool_key_init").toBitVec
  once : (pcAt (Headers (Helpers (Put (Pooled ext)))) 1170).toBitVec + 0x6c8b#64 = T.onceVar
  ok : (pcAt (Headers (Helpers (Put (Pooled ext)))) 1173).toBitVec + 0x6c7e#64 = T.okVar
  key : (pcAt (Headers (Helpers (Put (Pooled ext)))) 1175).toBitVec + 0x6c76#64 = T.keyVar
  key_again : (pcAt (Headers (Helpers (Put (Pooled ext)))) 1228).toBitVec + 0x6b9e#64 = T.keyVar
  destroy : (pcAt (Headers (Helpers (Put (Pooled ext)))) 1305).toBitVec + 0x37f#64 = T.destroy
  key_made : (pcAt (Headers (Helpers (Put (Pooled ext)))) 1306).toBitVec + 0x6a7f#64 = T.keyVar
  ok_set : (pcAt (Headers (Helpers (Put (Pooled ext)))) 1311).toBitVec + 0x6a68#64 = T.okVar

end

end LeanS3Kraken.Refinement
