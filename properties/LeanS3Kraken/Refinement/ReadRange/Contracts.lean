module

/-
The compiled `readRangeNative` (`kraken/pinned/lean_s3_get.S`), and what the proofs
about it assume of the functions it calls.

The code is linked with any program `ext`. `FnAt` says what a function in `ext` does; a
contract is a value of it. The contracts are hypotheses of the theorems, not axioms:

* `Outside`: the functions called after the transfer.
* `OutsideBefore`, `Signs`: the functions called before it, and the transfer.
* `OutsideUrl`: the functions `build_url` calls. `build_url` itself is proved, and so is
  the key encoder it calls (`Encodes`).
-/
import Kraken.SeparationTactics
import Kraken.Tactics
import Kraken.X64.Parser
import Kraken.X64.Sep
import Std.Tactic.BVDecide
public import Kraken.X64.OmniSemantics
public import Kraken.X64.SysV
public import LeanS3Kraken.Properties.GetExactness
public import LeanS3Kraken.Refinement.SinkWrite

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Parser Kraken.X64.Stack Kraken.X64.SysV Std.ExtHashMap

@[expose] public section

namespace LeanS3Kraken.Refinement

open LeanS3Kraken.Spec LeanS3Kraken.Implementation LeanS3Kraken.Assumptions

/-- The instructions of `kraken/pinned/lean_s3_get.S`. -/
def readRangeAsm : Program := ⸨prog|
readRangeNative:
  push %r15
  push %r14
  push %r13
  push %r12
  push %rbp
  push %rbx
  sub $0x228, %rsp
  mov %rdi, %rbx
  mov %rdx, %rsi
  mov %rcx, %rbp
  mov %r8, 0x10(%rsp)
  mov %r9, %r15
  call jarg
  mov %rax, %r12
  mov %rbp, %rsi
  mov %rbx, %rdi
  call jarg
  mov %rax, %r13
  mov 0x260(%rsp), %rsi
  mov %rbx, %rdi
  call jarg
  mov %rax, %rbp
  mov 0x268(%rsp), %rsi
  mov %rbx, %rdi
  call jstr
  mov %rax, %r14
  movq $0x0, 0x200(%rsp)
  movq $0x0, 0x208(%rsp)
  movq $0x0, 0x210(%rsp)
  mov (%rbx), %rax
  mov %rbx, %rdi
  call *0x720(%rax)
  movq $0x0, 0x8(%rsp)
  test %al, %al
  je L3d03
L3cc0:
  mov 0x8(%rsp), %rdi
  call free
  mov %r12, %rdi
  call free
  mov %r13, %rdi
  call free
  mov %rbp, %rdi
  call free
  mov %r14, %rdi
  call free
  mov 0x210(%rsp), %eax
  add $0x228, %rsp
  pop %rbx
  pop %rbp
  pop %r12
  pop %r13
  pop %r14
  pop %r15
  ret
L3d03:
  mov %r14, %rcx
  mov %rbp, %rdx
  mov %r13, %rsi
  mov %r12, %rdi
  call build_url
  mov %rax, 0x8(%rsp)
  mov (%rbx), %rax
  mov %r15, %rsi
  mov %rbx, %rdi
  call *0x730(%rax)
  mov %rax, 0x18(%rsp)
  mov (%rbx), %rax
  mov %r15, %rsi
  mov %rbx, %rdi
  call *0x738(%rax)
  mov %rax, %r15
  mov 0x18(%rsp), %rax
  mov %rax, 0x200(%rsp)
  test %rax, %rax
  je L3e15
  test %r15, %r15
  jle L3e15
  mov %r15, 0x208(%rsp)
  lea 0x100(%rsp), %rax
  mov %r14, %r8
  mov %rbp, %rcx
  mov %r12, %rdx
  mov $0x100, %esi
  mov %rax, 0x18(%rsp)
  mov %rax, %rdi
  call build_host
  mov 0x18(%rsp), %rdi
  call curl_pool_acquire
  mov %rax, 0x18(%rsp)
  movq $0x0, 0xf8(%rsp)
  lea 0xb0(%rsp), %rdi
  mov 0x10(%rsp), %rcx
  lea -0x1(%r15, %rcx, 1), %r8
  lea 0x5ddb(%rip), %rdx
  mov $0x40, %esi
  mov $0x0, %eax
  call snprintf
  lea 0xf8(%rsp), %rdx
  lea 0x606a(%rip), %rcx
  push %rcx
  push %rbp
  mov %r13, %r9
  mov %r12, %r8
  lea 0x5dc5(%rip), %rcx
  mov 0x28(%rsp), %rsi
  mov %rbx, %rdi
  call sign_and_apply_headers
  add $0x10, %rsp
  test %eax, %eax
  je L3e29
L3e03:
  mov 0xf8(%rsp), %rdi
  call curl_slist_free_all
  jmp L3cc0
L3e15:
  lea 0x5e55(%rip), %rsi
  mov %rbx, %rdi
  call jthrow
  jmp L3cc0
L3e29:
  lea 0xb0(%rsp), %rsi
  mov 0xf8(%rsp), %rdi
  call curl_slist_append
  mov %rax, %r15
  test %rax, %rax
  je L3edb
  mov %rax, 0xf8(%rsp)
  mov 0x8(%rsp), %rdx
  mov $0x2712, %esi
  mov 0x18(%rsp), %rdi
  mov $0x0, %eax
  call curl_easy_setopt
  mov %r15, %rdx
  mov $0x2727, %esi
  mov 0x18(%rsp), %r15
  mov %r15, %rdi
  mov $0x0, %eax
  call curl_easy_setopt
  lea 0x15c2(%rip), %rdx
  mov $0x4e2b, %esi
  mov %r15, %rdi
  mov $0x0, %eax
  call curl_easy_setopt
  lea 0x200(%rsp), %rdx
  mov $0x2711, %esi
  mov %r15, %rdi
  mov $0x0, %eax
  call curl_easy_setopt
  mov %r15, %rdi
  call curl_easy_perform
  test %eax, %eax
  je L3eef
  mov %eax, %edi
  call curl_easy_strerror
  mov %rax, %rsi
  mov %rbx, %rdi
  call jthrow
  jmp L3e03
L3edb:
  lea 0x5b1b(%rip), %rsi
  mov %rbx, %rdi
  call jthrow
  jmp L3e03
L3eef:
  movq $0x0, 0x28(%rsp)
  lea 0x28(%rsp), %rdx
  mov $0x200002, %esi
  mov 0x18(%rsp), %rdi
  mov $0x0, %eax
  call curl_easy_getinfo
  mov 0x28(%rsp), %r8
  cmp $0xce, %r8
  je L3e03
  lea 0x30(%rsp), %r15
  mov %r13, %rcx
  lea 0x5c85(%rip), %rdx
  mov $0x80, %esi
  mov %r15, %rdi
  mov $0x0, %eax
  call snprintf
  mov %r15, %rsi
  mov %rbx, %rdi
  call jthrow
  jmp L3e03⸩

/-- Running from `pc` reaches a state satisfying `post`. -/
abbrev Runs (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (t : MachineData) (pc : Int64)
    (post : MachineState → Prop) : Prop :=
  Eventually (step1 (readRangeAsm ++ ext).toExecutable) post ⟨t, pc⟩

abbrev pcAt (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (k : Nat) : Int64 :=
  (readRangeAsm ++ ext).toExecutable.addrOf k

/-- The address of the function `f`. -/
abbrev entry (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (f : Kraken.Label) : Int64 :=
  letI := (readRangeAsm ++ ext).toExecutable.labels
  Kraken.label! f

theorem rt (x : BitVec 64) : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 x.toInt)) = x :=
  BitVec.ofInt_ofBytes_toBytes 64 8 rfl x

/-- Same callee-saved registers, stack pointer and direction flag. -/
abbrev Same (t u : MachineData) : Prop := SavedRegs t u ∧ u.df = t.df
section
variable (a b c d e f g h i : Mem 64 → Prop)
theorem bring3 : a ⋆ (b ⋆ (c ⋆ (d))) = c ⋆ (a ⋆ (b ⋆ (d))) := by rw [sep_comm_l b c, sep_comm_l]
theorem bring4 : a ⋆ (b ⋆ (c ⋆ (d ⋆ (e)))) = d ⋆ (a ⋆ (b ⋆ (c ⋆ (e)))) := by rw [bring3 b c d, sep_comm_l]
theorem bring5 : a ⋆ (b ⋆ (c ⋆ (d ⋆ (e ⋆ (f))))) = e ⋆ (a ⋆ (b ⋆ (c ⋆ (d ⋆ (f))))) := by rw [bring4 b c d e, sep_comm_l]
theorem bring6 : a ⋆ (b ⋆ (c ⋆ (d ⋆ (e ⋆ (f ⋆ (g)))))) = f ⋆ (a ⋆ (b ⋆ (c ⋆ (d ⋆ (e ⋆ (g)))))) := by rw [bring5 b c d e f, sep_comm_l]
theorem bring7 : a ⋆ (b ⋆ (c ⋆ (d ⋆ (e ⋆ (f ⋆ (g ⋆ (h))))))) = g ⋆ (a ⋆ (b ⋆ (c ⋆ (d ⋆ (e ⋆ (f ⋆ (h))))))) := by rw [bring6 b c d e f g, sep_comm_l]
theorem bring8 : a ⋆ (b ⋆ (c ⋆ (d ⋆ (e ⋆ (f ⋆ (g ⋆ (h ⋆ (i)))))))) = h ⋆ (a ⋆ (b ⋆ (c ⋆ (d ⋆ (e ⋆ (f ⋆ (g ⋆ (i)))))))) := by rw [bring7 b c d e f g h, sep_comm_l]
end
theorem add_add (r a b c : BitVec 64) (h : a + b = c) : r + a + b = r + c := by subst h; exact BitVec.add_assoc r a b
theorem all_ite {c : Bool} {P : MachineState → Prop} {a b : MachineState}
    (h1 : c = true → P a) (h2 : c = false → P b) :
    Kraken.Effects.All P (if c = true then .done a else .done b) := by
  cases c
  · exact h2 rfl
  · exact h1 rfl

instance : Std.Associative (α := Mem 64 → Prop) (· ⋆ ·) := ⟨sep_assoc⟩
instance : Std.Commutative (α := Mem 64 → Prop) (· ⋆ ·) := ⟨sep_comm⟩
theorem mem_perm {P Q : Mem 64 → Prop} {m : Mem 64} (h : m =⋆ P) (e : P = Q) : m =⋆ Q := e ▸ h

/-- What the function at `a` does. Called under the System V convention with `d`
    bytes of stack, in a state where `Pre` holds of the memory `P` it works on, it
    returns, and `Post` holds of the memory `Q` it leaves. It may also change `lib`, the
    libraries' own state. Other memory `R` is untouched. -/
def FnAt (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (lib : Mem 64 → Prop) (d : Nat) (a : Int64)
    (Pre : MachineData → (Mem 64 → Prop) → Prop)
    (Post : MachineData → MachineData → (Mem 64 → Prop) → Prop) : Prop :=
  ∀ (t : MachineData) (ra : Int64) (P R : Mem 64 → Prop), Pre t P → SysV.Call d (P ⋆ (lib ⋆ R)) ra t →
    Runs ext t a fun st => st.pc = ra ∧ ∃ Q, Post t st.data Q ∧ SysV.Ret d (Q ⋆ (lib ⋆ R)) ra t st.data

theorem call_fn {ext : Program} [WellFormedLayout (readRangeAsm ++ ext)] {lib : Mem 64 → Prop} {d : Nat} {a : Int64}
    {Pre : MachineData → (Mem 64 → Prop) → Prop} {Post : MachineData → MachineData → (Mem 64 → Prop) → Prop}
    (hf : FnAt ext lib d a Pre Post) {u : MachineData} {S : BitVec 64} {ra : Int64} {P R : Mem 64 → Prop}
    {post : MachineState → Prop}
    (hal : S.toNat % 16 = 0) (hr : u.regs.rsp.toBitVec = S - 8#64) (hdf : u.df = false) (hP : Pre u P)
    (hm : u.dmem =⋆ RetCell ra (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (P ⋆ (lib ⋆ R))))
    (hk : ∀ s Q, Post u s Q → SavedRegs u s → s.df = false → s.regs.rsp.toBitVec = S →
      (s.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Q ⋆ (lib ⋆ R)))) → Runs ext s ra post) :
    Runs ext u a post := by
  have hal' : EntryAligned u := by
    show u.regs.rsp.toBitVec.toNat % 16 = 8
    clear hm hk hP hf
    rw [hr]; bv_omega
  refine eventually_trans _ _ _ _ (hf u ra P R hP ⟨hal', hdf, by rw [hr]; exact hm⟩) ?_
  rintro ⟨s, pc⟩ ⟨hpc, Q, hQ, hrsp, hdf', hsv, hm'⟩
  dsimp only at hpc hrsp hdf' hsv hm' hQ
  subst hpc
  rw [hr] at hrsp hm'
  exact hk s Q hQ hsv hdf' (hrsp.trans (BitVec.sub_add_cancel S 8#64)) hm'

/-- The options of a curl handle that `readRange` and `writeNative` set. -/
structure CurlOpts where
  url : Option (List UInt8) := none
  pathAsIs : Bool := false
  headers : BitVec 64 := 0
  writeFn : BitVec 64 := 0
  writeData : BitVec 64 := 0
  upload : Bool := false
  readFn : BitVec 64 := 0
  readData : BitVec 64 := 0
  size : BitVec 64 := 0

/-- The things outside functions work on. -/
structure World where
  /-- Something outside our code failed, in this call or an earlier one: no memory, or libc,
      libcurl or the JVM reported an error. While this is false, none of the functions below
      may fail. -/
  Fails : Prop
  /-- The value of an environment variable, `none` if it is not set. -/
  env : List UInt8 → Option (List UInt8)
  /-- State private to libc, libcurl and the JVM. -/
  lib : Mem 64 → Prop
  /-- What `malloc` keeps for a block of this size. -/
  Alloc : BitVec 64 → Nat → Mem 64 → Prop
  /-- A curl header list holding these lines. -/
  Slist : BitVec 64 → List (List UInt8) → Mem 64 → Prop
  /-- A curl handle with these options, whose last response had this status. It may be the
      null pointer: libcurl then fails every call, which the contracts allow. -/
  Easy : BitVec 64 → CurlOpts → BitVec 64 → Mem 64 → Prop
  /-- This thread's pool of curl handles, with every handle in it. While a call uses a handle,
      `Easy` stands for that handle and the rest of the pool. -/
  Pool : Mem 64 → Prop
  /-- A handle the code is done with is back in the pool. The C code does nothing for this. -/
  giveBack : ∀ h o status m, Easy h o status m → Pool m
  /-- The state of the JVM's thread, and whether an exception is pending. -/
  JvmState : BitVec 64 → Bool → Mem 64 → Prop
  /-- The address of `sink_write` in the library. -/
  sinkWrite : BitVec 64
  /-- The address of `src_read`. -/
  srcRead : BitVec 64 := 0
  /-- The JNI function table, and its `ExceptionCheck`, `GetDirectBufferAddress` and
      `GetDirectBufferCapacity`. -/
  jniTable : BitVec 64
  checkException : BitVec 64
  getAddress : BitVec 64
  getCapacity : BitVec 64
  /-- This constant string is at this address. -/
  Lit : BitVec 64 → List UInt8 → Prop
  /-- A Java string reference and its bytes, `none` for null. -/
  JStr : BitVec 64 → Option (List UInt8) → Prop
  /-- A `ByteBuffer` reference and what the JVM reports as its address and capacity. -/
  JBuf : BitVec 64 → BitVec 64 → BitVec 64 → Prop

section
variable (w : World)

/-- A block from `malloc` holding some bytes, or a null pointer. -/
def Block (p : BitVec 64) : Mem 64 → Prop :=
  fun m => (p = 0#64 ∧ emp m) ∨ ∃ bs : List UInt8, (Eq (bs.At p) ⋆ w.Alloc p bs.length) m

/-- A block from `malloc` holding this string and its terminator. -/
def MStr (p : BitVec 64) (s : List UInt8) : Mem 64 → Prop :=
  fun m => p ≠ 0#64 ∧ (Eq ((s ++ [0]).At p) ⋆ w.Alloc p (s ++ [0]).length) m

theorem mstr_block {p : BitVec 64} {s : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ MStr w p s ⋆ R) : m =⋆ Block w p ⋆ R :=
  sep_mono (fun _ hx => .inr ⟨s ++ [0], hx.2⟩) (fun _ h => h) h

/-- A `JNIEnv`, and whether an exception is pending on it. -/
def Jvm (env : BitVec 64) (thrown : Bool) : Mem 64 → Prop :=
  Word w.jniTable env ⋆ (Word w.checkException (w.jniTable + 0x720#64) ⋆
    (Word w.getAddress (w.jniTable + 0x730#64) ⋆
    (Word w.getCapacity (w.jniTable + 0x738#64) ⋆ w.JvmState env thrown)))

/-- `CURLINFO_RESPONSE_CODE` -/
abbrev responseCode : BitVec 64 := 0x200002#64

/-- What is assumed about libc and libcurl after the transfer. -/
structure LibsAfter (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (d : Nat) : Prop where
  free : FnAt ext w.lib d (entry ext "free") (fun t P => P = Block w t.regs.rdi.toBitVec) (fun _ _ Q => Q = emp)
  slist_free_all : ∀ lines, FnAt ext w.lib d (entry ext "curl_slist_free_all")
    (fun t P => P = w.Slist t.regs.rdi.toBitVec lines) (fun _ _ Q => Q = emp)
  strerror : FnAt ext w.lib d (entry ext "curl_easy_strerror") (fun _ P => P = emp)
    (fun _ s Q => Q = emp ∧ ∃ msg, w.Lit s.regs.rax.toBitVec msg)
  /-- Stores the status, or fails and stores nothing. -/
  getinfo : ∀ o status old, FnAt ext w.lib d (entry ext "curl_easy_getinfo")
    (fun t P => t.regs.rsi.toBitVec = responseCode ∧
      P = w.Easy t.regs.rdi.toBitVec o status ⋆ Word old t.regs.rdx.toBitVec)
    (fun t _ Q => ∃ v, (v = status ∨ (v = old ∧ w.Fails)) ∧
      Q = w.Easy t.regs.rdi.toBitVec o status ⋆ Word v t.regs.rdx.toBitVec)
  /-- Writes a terminated string into the 128 bytes it is given. -/
  snprintf_msg : ∀ key, FnAt ext w.lib d (entry ext "snprintf")
    (fun t P => t.regs.rsi.toBitVec = 128#64 ∧ w.Lit t.regs.rdx.toBitVec (ascii "GET %s: HTTP %ld") ∧
      P = Owned 128 t.regs.rdi.toBitVec ⋆ MStr w t.regs.rcx.toBitVec key)
    (fun t _ Q => ∃ msg : List UInt8, msg.length = 128 ∧ 0 ∈ msg ∧
      Q = Eq (msg.At t.regs.rdi.toBitVec) ⋆ MStr w t.regs.rcx.toBitVec key)

/-- The same with `jthrow`, which is ours. -/
structure Outside (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (d : Nat) : Prop extends LibsAfter w ext d where
  /-- Leaves an exception pending. None may be before: JNI forbids most calls then. The message is a constant string or one in memory. -/
  jthrow_const : FnAt ext w.lib d (entry ext "jthrow")
    (fun t P => (∃ msg, w.Lit t.regs.rsi.toBitVec msg) ∧ P = Jvm w t.regs.rdi.toBitVec false)
    (fun t _ Q => Q = Jvm w t.regs.rdi.toBitVec true)
  jthrow_msg : ∀ msg : List UInt8, msg.length = 128 → 0 ∈ msg → FnAt ext w.lib d (entry ext "jthrow")
    (fun t P => P = Jvm w t.regs.rdi.toBitVec false ⋆ Eq (msg.At t.regs.rsi.toBitVec))
    (fun t _ Q => Q = Jvm w t.regs.rdi.toBitVec true ⋆ Eq (msg.At t.regs.rsi.toBitVec))

/-- A string from `malloc`, or a null pointer. -/
def OStr (p : BitVec 64) : Option (List UInt8) → Mem 64 → Prop
  | some s => MStr w p s
  | none => fun m => p = 0#64 ∧ emp m

theorem ostr_block {p : BitVec 64} {o : Option (List UInt8)} {R : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ OStr w p o ⋆ R) : m =⋆ Block w p ⋆ R := by
  cases o with
  | some s => exact mstr_block w h
  | none => exact sep_mono (fun _ hx => .inl hx) (fun _ h => h) h

/-- What `build_url` does. Null means that a call failed or that the key is too long. -/
def BuildUrl (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (d : Nat) : Prop :=
  ∀ bucket key region endpoint, 0 ∉ bucket → 0 ∉ key → 0 ∉ region → key.length < 2 ^ 32 → (endpoint = none ∨ endpoint = some []) →
    FnAt ext w.lib d (entry ext "build_url")
      (fun t P => P = MStr w t.regs.rdi.toBitVec bucket ⋆ (MStr w t.regs.rsi.toBitVec key ⋆
        (MStr w t.regs.rdx.toBitVec region ⋆ OStr w t.regs.rcx.toBitVec endpoint)))
      (fun t s Q => ∃ url, ((url = none ∧ (w.Fails ∨ 0x1fff ≤ (encodeBytes key).length)) ∨ url = some (objectUrl bucket key region)) ∧
        Q = OStr w s.regs.rax.toBitVec url ⋆ (MStr w t.regs.rdi.toBitVec bucket ⋆ (MStr w t.regs.rsi.toBitVec key ⋆
          (MStr w t.regs.rdx.toBitVec region ⋆ OStr w t.regs.rcx.toBitVec endpoint))))

/-- What copying a Java string does. If no exception is pending after it, none was before
    and the string was copied. A null string is an error only if the string is `needed`. -/
def Copies (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (d : Nat) (f : Kraken.Label) (needed : Prop) : Prop :=
  ∀ o b, FnAt ext w.lib d (entry ext f)
    (fun t P => w.JStr t.regs.rsi.toBitVec o ∧ P = Jvm w t.regs.rdi.toBitVec b)
    (fun t s Q => ∃ v b', (b' = false → b = false ∧ v = o) ∧ (b' = true → b = true ∨ w.Fails ∨ (o = none ∧ needed)) ∧
      Q = OStr w s.regs.rax.toBitVec v ⋆ Jvm w t.regs.rdi.toBitVec b')

/-- What is assumed about the functions called before and for the transfer. `serve st` is
    S3 at the time of the request. Each function that allocates may run out of memory. -/
structure LibsTransfer (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (d : Nat)
    (serve : Service) (st : S3State) : Prop where
  /-- Returns a `jboolean`, which is the low byte of `rax`. -/
  checkException : ∀ b, FnAt ext w.lib d (Int64.ofBitVec w.checkException)
    (fun t P => P = Jvm w t.regs.rdi.toBitVec b)
    (fun t s Q => (s.regs.rax.toBitVec.setWidth 8 = 0#8 ↔ b = false) ∧ Q = Jvm w t.regs.rdi.toBitVec b)
  getAddress : ∀ buf cap, FnAt ext w.lib d (Int64.ofBitVec w.getAddress)
    (fun t P => w.JBuf t.regs.rsi.toBitVec buf cap ∧ P = Jvm w t.regs.rdi.toBitVec false)
    (fun t s Q => s.regs.rax.toBitVec = buf ∧ Q = Jvm w t.regs.rdi.toBitVec false)
  getCapacity : ∀ buf cap, FnAt ext w.lib d (Int64.ofBitVec w.getCapacity)
    (fun t P => w.JBuf t.regs.rsi.toBitVec buf cap ∧ P = Jvm w t.regs.rdi.toBitVec false)
    (fun t s Q => s.regs.rax.toBitVec = cap ∧ Q = Jvm w t.regs.rdi.toBitVec false)
  /-- Two numbers in decimal, cut to 63 bytes and terminated. -/
  snprintf_range : ∀ a b, a < 2 ^ 63 → b < 2 ^ 63 → FnAt ext w.lib d (entry ext "snprintf")
    (fun t P => t.regs.rsi.toBitVec = 64#64 ∧ w.Lit t.regs.rdx.toBitVec (ascii "Range: bytes=%lld-%lld") ∧
      t.regs.rcx.toBitVec = .ofNat 64 a ∧ t.regs.r8.toBitVec = .ofNat 64 b ∧ P = Owned 64 t.regs.rdi.toBitVec)
    (fun t _ Q => ∃ pad : List UInt8, ((rangeLine a b).take 63 ++ 0 :: pad).length = 64 ∧
      Q = Eq (((rangeLine a b).take 63 ++ 0 :: pad).At t.regs.rdi.toBitVec))
  /-- Returns the longer list. Or returns null, and the list is as it was. -/
  append : ∀ lines line pad, 0 ∉ line → FnAt ext w.lib d (entry ext "curl_slist_append")
    (fun t P => P = w.Slist t.regs.rdi.toBitVec lines ⋆ Eq ((line ++ 0 :: pad).At t.regs.rsi.toBitVec))
    (fun t s Q => (s.regs.rax.toBitVec = 0#64 → w.Fails) ∧ Q = (if s.regs.rax.toBitVec = 0#64 then w.Slist t.regs.rdi.toBitVec lines
      else w.Slist s.regs.rax.toBitVec (lines ++ [line])) ⋆ Eq ((line ++ 0 :: pad).At t.regs.rsi.toBitVec))
  /-- `CURLOPT_URL` copies the string, or fails and leaves no URL. -/
  setopt_url : ∀ o status url, FnAt ext w.lib d (entry ext "curl_easy_setopt")
    (fun t P => t.regs.rsi.toBitVec = 0x2712#64 ∧ P = w.Easy t.regs.rdi.toBitVec o status ⋆ OStr w t.regs.rdx.toBitVec url)
    (fun t _ Q => ∃ v, ((v = none ∧ w.Fails) ∨ v = url) ∧
      Q = w.Easy t.regs.rdi.toBitVec { o with url := v } status ⋆ OStr w t.regs.rdx.toBitVec url)
  /-- `CURLOPT_HTTPHEADER` -/
  setopt_headers : ∀ o status, FnAt ext w.lib d (entry ext "curl_easy_setopt")
    (fun t P => t.regs.rsi.toBitVec = 0x2727#64 ∧ P = w.Easy t.regs.rdi.toBitVec o status)
    (fun t _ Q => Q = w.Easy t.regs.rdi.toBitVec { o with headers := t.regs.rdx.toBitVec } status)
  /-- `CURLOPT_WRITEFUNCTION` -/
  setopt_write : ∀ o status, FnAt ext w.lib d (entry ext "curl_easy_setopt")
    (fun t P => t.regs.rsi.toBitVec = 0x4e2b#64 ∧ P = w.Easy t.regs.rdi.toBitVec o status)
    (fun t _ Q => Q = w.Easy t.regs.rdi.toBitVec { o with writeFn := t.regs.rdx.toBitVec } status)
  /-- `CURLOPT_WRITEDATA` -/
  setopt_data : ∀ o status, FnAt ext w.lib d (entry ext "curl_easy_setopt")
    (fun t P => t.regs.rsi.toBitVec = 0x2711#64 ∧ P = w.Easy t.regs.rdi.toBitVec o status)
    (fun t _ Q => Q = w.Easy t.regs.rdi.toBitVec { o with writeData := t.regs.rdx.toBitVec } status)

/-- The same with `curl_pool_acquire` and `sink_write`, which are ours. `acquire` is proved in
    `Pool/Acquire.lean`, and `perform` in `Callbacks/Curl.lean`. -/
structure LibsBefore (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (d : Nat)
    (serve : Service) (st : S3State) : Prop extends LibsTransfer w ext d serve st where
  /-- Returns a handle with none of the options in `CurlOpts` set, or null. The time limits it
      sets are not modelled: a transfer that hits one has failed. It takes the whole pool, so a
      caller cannot ask for a second handle while it still has one. -/
  acquire : ∀ host : List UInt8, 0 ∈ host → FnAt ext w.lib d (entry ext "curl_pool_acquire")
    (fun t P => P = w.Pool ⋆ Eq (host.At t.regs.rdi.toBitVec))
    (fun t s Q => ∃ status, (s.regs.rax.toBitVec = 0#64 → w.Fails) ∧ Q = w.Easy s.regs.rax.toBitVec {} status ⋆ Eq (host.At t.regs.rdi.toBitVec))
  /-- With `sink_write` as callback on a sink of `data.length` bytes, leaves in the sink
      what `receive` computes from the chunks it delivers. If it reports success, a URL
      was set, S3 got the request `curlRequest` describes, and the status and chunks
      are those of S3's answer. With a handle and an `https` URL it reports anything else
      only if something failed. An answer with an error status is a success here. -/
  perform : ∀ o status lines (buf : BitVec 64) (data : List UInt8), o.pathAsIs = true → o.upload = false →
    o.writeFn = w.sinkWrite → FnAt ext w.lib d (entry ext "curl_easy_perform")
    (fun t P => P = w.Easy t.regs.rdi.toBitVec o status ⋆ (w.Slist o.headers lines ⋆ (Word buf o.writeData ⋆
      (Word (.ofNat 64 data.length) (o.writeData + 8#64) ⋆ (Word 0#64 (o.writeData + 16#64) ⋆ Eq (data.At buf))))))
    (fun t s Q => ∃ (chunks : List (List UInt8)) (rest : List UInt8) (status' : BitVec 64),
      (receive data.length chunks ++ rest).length = data.length ∧
      (s.regs.rax.toBitVec.setWidth 32 = 0#32 → ∃ url, o.url = some url ∧
        ∀ req, curlRequest url lines = some req →
          status'.toNat = (serve st req).1.status ∧ CurlDelivers (serve st req).1 chunks) ∧
      (s.regs.rax.toBitVec.setWidth 32 ≠ 0#32 → w.Fails ∨ t.regs.rdi.toBitVec = 0#64 ∨ ¬ ∃ url req, o.url = some url ∧ curlRequest url lines = some req) ∧
      Q = w.Easy t.regs.rdi.toBitVec o status' ⋆ (w.Slist o.headers lines ⋆ (Word buf o.writeData ⋆
        (Word (.ofNat 64 data.length) (o.writeData + 8#64) ⋆
        (Word (.ofNat 64 (receive data.length chunks).length) (o.writeData + 16#64) ⋆
        Eq ((receive data.length chunks ++ rest).At buf))))))

/-- The same with `jarg`, `jstr` and `build_host`, which are ours. -/
structure OutsideBefore (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (d : Nat)
    (serve : Service) (st : S3State) : Prop extends LibsBefore w ext d serve st where
  jarg : Copies w ext d "jarg" True
  jstr : Copies w ext d "jstr" False
  /-- Writes some string into the 256 bytes. It only picks the pooled handle. -/
  build_host : ∀ bucket region endpoint, 0 ∉ bucket → 0 ∉ region → bucket.length < 2 ^ 32 → region.length < 2 ^ 32 →
    (endpoint = none ∨ endpoint = some []) → FnAt ext w.lib d (entry ext "build_host")
    (fun t P => t.regs.rsi.toBitVec = 256#64 ∧ P = Owned 256 t.regs.rdi.toBitVec ⋆ (MStr w t.regs.rdx.toBitVec bucket ⋆
      (MStr w t.regs.rcx.toBitVec region ⋆ OStr w t.regs.r8.toBitVec endpoint)))
    (fun t _ Q => ∃ host : List UInt8, host.length = 256 ∧ 0 ∈ host ∧ Q = Eq (host.At t.regs.rdi.toBitVec) ⋆
      (MStr w t.regs.rdx.toBitVec bucket ⋆ (MStr w t.regs.rcx.toBitVec region ⋆ OStr w t.regs.r8.toBitVec endpoint)))

/-- The SHA-256 of the empty string, in hex. -/
def emptySha : List UInt8 := ascii "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"

/-- What `readRange` needs of `sign_and_apply_headers`: it adds the header lines that `Signed`
    describes, none of them a `Range`, and tells libcurl to take the path as it is. If it
    returns nonzero, an exception is pending, and something failed or it `Refuses` these arguments. Its last two arguments are on the stack. Proved in
    `Headers/SignHeaders.lean`. -/
def Signs (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (d : Nat)
    (Signed : List UInt8 → List UInt8 → List UInt8 → List (List UInt8) → Prop)
    (Refuses : List UInt8 → List UInt8 → List UInt8 → Prop) : Prop :=
  ∀ o status bucket key region (pr sha : BitVec 64), w.Lit sha emptySha → 0 ∉ bucket → 0 ∉ key → 0 ∉ region →
    bucket.length < 2 ^ 32 → key.length < 2 ^ 32 → region.length < 2 ^ 32 →
    FnAt ext w.lib d (entry ext "sign_and_apply_headers")
    (fun t P => 0x3748 ≤ t.regs.rsp.toBitVec.toNat ∧ w.Lit t.regs.rcx.toBitVec (ascii "GET") ∧
      P = Word pr (t.regs.rsp.toBitVec + 8#64) ⋆ (Word sha (t.regs.rsp.toBitVec + 16#64) ⋆
        (Jvm w t.regs.rdi.toBitVec false ⋆ (w.Easy t.regs.rsi.toBitVec o status ⋆ (Word 0#64 t.regs.rdx.toBitVec ⋆
        (MStr w t.regs.r8.toBitVec bucket ⋆ (MStr w t.regs.r9.toBitVec key ⋆ MStr w pr region)))))))
    (fun t s Q => ∃ (hdrs : BitVec 64) (lines : List (List UInt8)) (status' : BitVec 64) (thrown : Bool),
      (if s.regs.rax.toBitVec.setWidth 32 = 0#32
        then thrown = false ∧ Signed bucket key region lines ∧ ∀ l ∈ lines, (parseHeader l).1 ≠ hdrRange
        else thrown = true ∧ (w.Fails ∨ Refuses bucket key region)) ∧
      Q = Owned 8 (t.regs.rsp.toBitVec + 8#64) ⋆ (Owned 8 (t.regs.rsp.toBitVec + 16#64) ⋆
        (Jvm w t.regs.rdi.toBitVec thrown ⋆ (w.Easy t.regs.rsi.toBitVec { o with pathAsIs := true } status' ⋆
        (Word hdrs t.regs.rdx.toBitVec ⋆ (w.Slist hdrs lines ⋆
        (MStr w t.regs.r8.toBitVec bucket ⋆ (MStr w t.regs.r9.toBitVec key ⋆ MStr w pr region))))))))

/-- What the key encoder does, proved in `UriEncode.lean`: if it returns zero, it has
    written the encoded key and its terminator, and otherwise there was no room for them. -/
def Encodes (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (d : Nat) : Prop :=
  ∀ (key : List UInt8) (cap : Nat) (old : BitVec 64), key.length < 2 ^ 32 → cap < 2 ^ 32 →
    FnAt ext w.lib d (entry ext "pure_uri_encode_path")
      (fun t P => t.regs.rsi.toBitVec = .ofNat 64 key.length ∧ t.regs.rcx.toBitVec = .ofNat 64 cap ∧
        P = Eq (key.At t.regs.rdi.toBitVec) ⋆ (Owned cap t.regs.rdx.toBitVec ⋆ Word old t.regs.r8.toBitVec))
      (fun t s Q => ∃ (out : List UInt8) (n : BitVec 64), out.length = cap ∧
        (s.regs.rax.toBitVec.setWidth 32 = 0#32 → ∃ pad, out = encodeBytes key ++ 0 :: pad) ∧
        (s.regs.rax.toBitVec.setWidth 32 ≠ 0#32 → cap ≤ (encodeBytes key).length) ∧
        Q = Eq (key.At t.regs.rdi.toBitVec) ⋆ (Eq (out.At t.regs.rdx.toBitVec) ⋆ Word n t.regs.r8.toBitVec))

/-- What is assumed about the libc functions `build_url` calls. -/
structure OutsideUrl (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (d : Nat) : Prop where
  strlen : ∀ s : List UInt8, 0 ∉ s → FnAt ext w.lib d (entry ext "strlen")
    (fun t P => P = MStr w t.regs.rdi.toBitVec s)
    (fun t r Q => r.regs.rax.toBitVec = .ofNat 64 s.length ∧ Q = MStr w t.regs.rdi.toBitVec s)
  /-- Stores a new string made from the three arguments, or leaves the pointer null. -/
  asprintf : ∀ a b c pad : List UInt8, 0 ∉ a → 0 ∉ b → 0 ∉ c → FnAt ext w.lib d (entry ext "asprintf")
    (fun t P => w.Lit t.regs.rsi.toBitVec (ascii "https://%s.s3.%s.amazonaws.com/%s") ∧
      P = Word 0#64 t.regs.rdi.toBitVec ⋆ (MStr w t.regs.rdx.toBitVec a ⋆ (MStr w t.regs.rcx.toBitVec b ⋆
        Eq ((c ++ 0 :: pad).At t.regs.r8.toBitVec))))
    (fun t _ Q => ∃ p url, ((url = none ∧ w.Fails) ∨ url = some (ascii "https://" ++ a ++ ascii ".s3." ++ b ++ ascii ".amazonaws.com/" ++ c)) ∧
      Q = Word p t.regs.rdi.toBitVec ⋆ (OStr w p url ⋆ (MStr w t.regs.rdx.toBitVec a ⋆ (MStr w t.regs.rcx.toBitVec b ⋆
        Eq ((c ++ 0 :: pad).At t.regs.r8.toBitVec)))))

end

/-- More stack than a function needs does no harm. -/
theorem FnAt.more_stack {ext : Program} [WellFormedLayout (readRangeAsm ++ ext)] {lib : Mem 64 → Prop} {d : Nat} {a : Int64}
    {Pre : MachineData → (Mem 64 → Prop) → Prop} {Post : MachineData → MachineData → (Mem 64 → Prop) → Prop}
    (h : FnAt ext lib d a Pre Post) (k : Nat) (hk : k + d ≤ 2 ^ 63) : FnAt ext lib (d + k) a Pre Post := by
  intro t ra P R hP ⟨hal, hdf, hm⟩
  have e0 : t.regs.rsp.toBitVec - BitVec.ofNat 64 (d + k) + BitVec.ofNat 64 k = t.regs.rsp.toBitVec - BitVec.ofNat 64 d := by
    rw [BitVec.ofNat_add]; bv_omega
  have e : Reserve (d + k) t.regs.rsp.toBitVec =
      Owned k (t.regs.rsp.toBitVec - BitVec.ofNat 64 (d + k)) ⋆ Reserve d t.regs.rsp.toBitVec := by
    show Owned (d + k) _ = _
    rw [Nat.add_comm d k, Owned.split k d _ (by omega), Nat.add_comm k d, e0]
  rw [e] at hm
  refine eventually_trans _ _ _ _ (h t ra P (R ⋆ Owned k (t.regs.rsp.toBitVec - BitVec.ofNat 64 (d + k))) hP ⟨hal, hdf, mem_perm hm (by ac_rfl)⟩) ?_
  rintro ⟨s, pc⟩ ⟨hpc, Q, hQ, hrsp, hdf', hsv, hm'⟩
  exact .done _ ⟨hpc, Q, hQ, hrsp, hdf', hsv, mem_perm hm' (by rw [e]; ac_rfl)⟩

/-- A contract with some stack also holds with more. -/
theorem FnAt.mono {ext : Program} [WellFormedLayout (readRangeAsm ++ ext)] {lib : Mem 64 → Prop} {d d' : Nat} {a : Int64}
    {Pre : MachineData → (Mem 64 → Prop) → Prop} {Post : MachineData → MachineData → (Mem 64 → Prop) → Prop}
    (hd : d ≤ d') (hd' : d' ≤ 2 ^ 34) (h : FnAt ext lib d a Pre Post) : FnAt ext lib d' a Pre Post := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  have hs (r : BitVec 64) : Reserve (d + k) r = Reserve d r ⋆ Owned k (r - BitVec.ofNat 64 (d + k)) := by
    show Owned (d + k) _ = _
    have a : r - BitVec.ofNat 64 (d + k) + BitVec.ofNat 64 k = r - BitVec.ofNat 64 d := by
      rw [BitVec.ofNat_add]; bv_omega
    rw [Nat.add_comm d k, Owned.split k d _ (by omega), Nat.add_comm k d, a, sep_comm]
  intro t ra P R hP ⟨hal, hdf, hm⟩
  refine eventually_trans _ _ _ _ (h t ra P (Owned k (t.regs.rsp.toBitVec - BitVec.ofNat 64 (d + k)) ⋆ R) hP
    ⟨hal, hdf, mem_perm hm (by rw [hs]; ac_rfl)⟩) ?_
  rintro ⟨s, pc⟩ ⟨hpc, Q, hQ, h1, h2, h3, hm'⟩
  exact .done _ ⟨hpc, Q, hQ, h1, h2, h3, mem_perm hm' (by rw [hs]; ac_rfl)⟩

theorem word_owned {v a : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64} (h : m =⋆ Word v a ⋆ R) : m =⋆ Owned 8 a ⋆ R :=
  Owned.intro h (Int.toBytes_length 8 _)

theorem pooled_some {w : World} {h s : BitVec 64} {o : CurlOpts} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : m =⋆ w.Easy h o s ⋆ R) : m =⋆ w.Pool ⋆ R :=
  sep_mono (w.giveBack h o s) (fun _ h => h) hm

theorem null_str (w : World) {R : Mem 64 → Prop} {m : Mem 64} (h : m =⋆ R) : m =⋆ OStr w 0#64 none ⋆ R :=
  sep_mono (fun _ hx => ⟨rfl, hx⟩) (fun _ h => h) (mem_perm (Q := emp ⋆ R) h (emp_sep R).symm)

theorem reserve_split (e : Nat) (S : BitVec 64) (he : e ≤ 2 ^ 32) : Reserve (e + 32) (S - 8#64) =
    Owned 8 (S - 16#64) ⋆ (Owned 8 (S - 24#64) ⋆ (Owned 8 (S - 32#64) ⋆ (Owned 8 (S - 40#64) ⋆ Reserve e (S - 40#64)))) := by
  have a0 : S - 8#64 - BitVec.ofNat 64 (e + 32) = S - 40#64 - BitVec.ofNat 64 e := by
    rw [BitVec.ofNat_add]; bv_omega
  have a1 : S - 40#64 - BitVec.ofNat 64 e + BitVec.ofNat 64 e = S - 40#64 := BitVec.sub_add_cancel _ _
  have a2 : S - 40#64 + BitVec.ofNat 64 8 = S - 32#64 := by bv_omega
  have a3 : S - 32#64 + BitVec.ofNat 64 8 = S - 24#64 := by bv_omega
  have a4 : S - 24#64 + BitVec.ofNat 64 8 = S - 16#64 := by bv_omega
  show Owned (e + 32) _ = _
  rw [a0, Owned.split e 32 _ (by omega), a1, show Owned 32 (S - 40#64) = Owned (8 + (8 + (8 + 8))) (S - 40#64) from rfl,
    Owned.split 8 _ _ (by omega), a2, Owned.split 8 _ _ (by omega), a3, Owned.split 8 _ _ (by omega), a4]
  simp only [Reserve]
  ac_rfl

/-- The room under the two stack arguments of `sign_and_apply_headers`. -/
theorem reserve_pair (e : Nat) (S : BitVec 64) (he : e ≤ 2 ^ 32) : Reserve (e + 32) (S - 8#64) =
    Owned 8 (S - 16#64) ⋆ (Owned 8 (S - 24#64) ⋆ Reserve (e + 16) (S - 24#64)) := by
  have a0 : S - 8#64 - BitVec.ofNat 64 (e + 32) = S - 24#64 - BitVec.ofNat 64 (e + 16) := by
    rw [BitVec.ofNat_add, BitVec.ofNat_add]; bv_omega
  have a1 : S - 24#64 - BitVec.ofNat 64 (e + 16) + BitVec.ofNat 64 (e + 16) = S - 24#64 := BitVec.sub_add_cancel _ _
  have a2 : S - 24#64 + BitVec.ofNat 64 8 = S - 16#64 := by bv_omega
  show Owned (e + 32) _ = _
  rw [a0, show e + 32 = (e + 16) + 16 from by omega, Owned.split (e + 16) 16 _ (by omega), a1, show Owned 16 (S - 24#64) = Owned (8 + 8) (S - 24#64) from rfl,
    Owned.split 8 _ _ (by omega), a2]
  simp only [Reserve]
  ac_rfl

theorem sub16 (S : BitVec 64) : S - 16#64 - 8#64 = S - 24#64 ∧ S - 24#64 + 8#64 = S - 16#64 ∧ S - 24#64 + 16#64 = S - 8#64 := by
  refine ⟨?_, ?_, ?_⟩ <;> bv_omega

theorem last_byte (S : BitVec 64) (a n : Nat) (hn : 0 < n) :
    BitVec.ofNat 64 n + BitVec.ofNat 64 a - 1#64 = BitVec.ofNat 64 (a + n - 1) := by
  apply BitVec.eq_of_toNat_eq; simp; omega

end LeanS3Kraken.Refinement
