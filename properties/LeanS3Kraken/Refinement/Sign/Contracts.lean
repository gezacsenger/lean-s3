module

/-
The compiled `pure_sign_request` (`kraken/pinned/pure_sign_request.S`), linked after
`hex_encode`, and what the proof assumes of the functions it calls (`OutsideSign`).

The strings to sign are in memory the function only reads, so two arguments may be the
same string, or parts of one. Such memory is a predicate `M`; `Holds M p bs` says that
the bytes `bs` are at `p` in it.
-/
import Kraken.SeparationTactics
import Kraken.Tactics
import Kraken.X64.Parser
import Kraken.X64.Sep
import Std.Tactic.BVDecide
public import LeanS3Kraken.Refinement.Sign.HexEncode

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Parser Kraken.X64.Stack Kraken.X64.SysV Std.ExtHashMap

@[expose] public section

namespace LeanS3Kraken.Refinement

open LeanS3Kraken.Spec LeanS3Kraken.Implementation LeanS3Kraken.Assumptions

/-- The instructions of `kraken/pinned/pure_sign_request.S`. -/
def pureSignRequestAsm : Program := ⸨prog|
pure_sign_request:
  push %r15
  push %r14
  push %r13
  push %r12
  push %rbp
  push %rbx
  sub $0xa528, %rsp
  mov %rdi, %rbx
  mov %rsi, %r13
  mov 0x50(%rdi), %rax
  test %rax, %rax
  je L46a9
  cmpb $0x0, (%rax)
  jne L4976
L46a9:
  mov 0x8(%rbx), %rcx
  lea 0x8520(%rsp), %rdi
  mov 0x20(%rbx), %r9
  mov 0x58(%rbx), %r8
  lea 0x5b80(%rip), %rdx
  mov $0x2000, %esi
  mov $0x0, %eax
  call snprintf
  movabs $0x612d783b74736f68, %rsi
  movabs $0x65746e6f632d7a6d, %rdi
  mov %rsi, 0x8420(%rsp)
  mov %rdi, 0x8428(%rsp)
  movabs $0x35326168732d746e, %rsi
  movabs $0x2d7a6d612d783b36, %rdi
  mov %rsi, 0x8430(%rsp)
  mov %rdi, 0x8438(%rsp)
  movl $0x65746164, 0x8440(%rsp)
  movb $0x0, 0x8444(%rsp)
L472e:
  cmp $0x1fff, %eax
  ja L4a48
  lea 0x420(%rsp), %rdi
  sub $0x8, %rsp
  push 0x58(%rbx)
  lea 0x8430(%rsp), %rax
  push %rax
  lea 0x8538(%rsp), %rax
  push %rax
  mov 0x18(%rbx), %r9
  mov 0x10(%rbx), %r8
  mov (%rbx), %rcx
  lea 0x59b7(%rip), %rdx
  mov $0x8000, %esi
  mov $0x0, %eax
  call snprintf
  mov %eax, %edx
  add $0x20, %rsp
  cmp $0x7fff, %eax
  ja L4a52
  lea 0x420(%rsp), %rsi
  mov %rsp, %r12
  mov %r12, %rdi
  call Hacl_Hash_SHA2_hash_256
  lea 0x3d0(%rsp), %rbp
  mov %rbp, %rdx
  mov $0x20, %esi
  mov %r12, %rdi
  call hex_encode
  mov 0x20(%rbx), %rcx
  lea 0x1d0(%rsp), %rdi
  push %rbp
  push 0x38(%rbx)
  mov 0x30(%rbx), %r9
  mov 0x28(%rbx), %r8
  lea 0x5a9e(%rip), %rdx
  mov $0x200, %esi
  mov $0x0, %eax
  call snprintf
  mov %eax, %r12d
  add $0x10, %rsp
  cmp $0x1ff, %eax
  ja L4a5c
  mov 0x48(%rbx), %r14
  mov %r14, %rdi
  call strlen
  mov %rax, %rbp
  cmp $0xfc, %rax
  ja L4a66
  lea 0xd0(%rsp), %r15
  movl $0x34535741, 0xd0(%rsp)
  lea 0xd4(%rsp), %rdi
  mov %rax, %rdx
  mov %r14, %rsi
  call memcpy
  mov 0x28(%rbx), %r14
  mov %r14, %rdi
  call strlen
  lea 0x4(%rbp), %edx
  lea 0xb0(%rsp), %rbp
  mov %eax, %r8d
  mov %r14, %rcx
  mov %r15, %rsi
  mov %rbp, %rdi
  call Hacl_HMAC_compute_sha2_256
  mov 0x30(%rbx), %r15
  mov %r15, %rdi
  call strlen
  lea 0x90(%rsp), %r14
  mov %eax, %r8d
  mov %r15, %rcx
  mov $0x20, %edx
  mov %rbp, %rsi
  mov %r14, %rdi
  call Hacl_HMAC_compute_sha2_256
  mov 0x38(%rbx), %r15
  mov %r15, %rdi
  call strlen
  mov %eax, %r8d
  mov %r15, %rcx
  mov $0x20, %edx
  mov %r14, %rsi
  mov %rbp, %rdi
  call Hacl_HMAC_compute_sha2_256
  mov $0xc, %r8d
  lea 0x587c(%rip), %rcx
  mov $0x20, %edx
  mov %rbp, %rsi
  mov %r14, %rdi
  call Hacl_HMAC_compute_sha2_256
  lea 0x1d0(%rsp), %rcx
  lea 0x70(%rsp), %rbp
  mov %r12d, %r8d
  mov $0x20, %edx
  mov %r14, %rsi
  mov %rbp, %rdi
  call Hacl_HMAC_compute_sha2_256
  lea 0x20(%rsp), %rdx
  mov $0x20, %esi
  mov %rbp, %rdi
  call hex_encode
  mov $0x400, %edi
  call malloc
  mov %rax, %rbp
  test %rax, %rax
  je L4a70
  mov 0x40(%rbx), %rcx
  sub $0x8, %rsp
  lea 0x28(%rsp), %rax
  push %rax
  lea 0x8430(%rsp), %rax
  push %rax
  push 0x38(%rbx)
  mov 0x30(%rbx), %r9
  mov 0x28(%rbx), %r8
  lea 0x596a(%rip), %rdx
  mov $0x400, %esi
  mov %rbp, %rdi
  mov $0x0, %eax
  call snprintf
  add $0x20, %rsp
  cmp $0x3ff, %eax
  ja L4a36
  mov %rbp, 0x0(%r13)
  mov $0x0, %eax
L4964:
  add $0xa528, %rsp
  pop %rbx
  pop %rbp
  pop %r12
  pop %r13
  pop %r14
  pop %r15
  ret
L4976:
  mov 0x8(%rdi), %rcx
  lea 0x8520(%rsp), %rdi
  sub $0x8, %rsp
  push %rax
  mov 0x20(%rbx), %r9
  mov 0x58(%rbx), %r8
  lea 0x5866(%rip), %rdx
  mov $0x2000, %esi
  mov $0x0, %eax
  call snprintf
  movabs $0x612d783b74736f68, %rsi
  movabs $0x65746e6f632d7a6d, %rdi
  mov %rsi, 0x8430(%rsp)
  mov %rdi, 0x8438(%rsp)
  movabs $0x35326168732d746e, %rsi
  movabs $0x2d7a6d612d783b36, %rdi
  mov %rsi, 0x8440(%rsp)
  mov %rdi, 0x8448(%rsp)
  movabs $0x612d783b65746164, %rsi
  movabs $0x72756365732d7a6d, %rdi
  mov %rsi, 0x8450(%rsp)
  mov %rdi, 0x8458(%rsp)
  movabs $0x656b6f742d797469, %rcx
  mov %rcx, 0x8460(%rsp)
  movw $0x6e, 0x8468(%rsp)
  add $0x10, %rsp
  jmp L472e
L4a36:
  mov %rbp, %rdi
  call free
  mov $0xffffffff, %eax
  jmp L4964
L4a48:
  mov $0xffffffff, %eax
  jmp L4964
L4a52:
  mov $0xffffffff, %eax
  jmp L4964
L4a5c:
  mov $0xffffffff, %eax
  jmp L4964
L4a66:
  mov $0xffffffff, %eax
  jmp L4964
L4a70:
  mov $0xffffffff, %eax
  jmp L4964⸩

/-- What `readRange` is linked with, up to and including the signer. -/
abbrev Signer (ext : Program) : Program := Link (hexEncodeAsm ++ (pureSignRequestAsm ++ ext))

/-! ### Memory that is only read -/

/-- The bytes `bs` are at `p` in `M`. -/
def Holds (M : Mem 64 → Prop) (p : BitVec 64) (bs : List UInt8) : Prop :=
  bs.length ≤ 2 ^ 64 ∧ ∀ m, M m → (Eq (bs.At p) ⋆ fun _ => True) m

theorem holds_read {M R : Mem 64 → Prop} {p : BitVec 64} {bs : List UInt8} (h : Holds M p bs) {m : Mem 64}
    (hm : m =⋆ M ⋆ R) : m =⋆ Eq (bs.At p) ⋆ ((fun _ => True) ⋆ R) :=
  mem_perm (sep_mono h.2 (fun _ h => h) hm) (by ac_rfl)

theorem Holds.frame {M : Mem 64 → Prop} {p : BitVec 64} {bs : List UInt8} (h : Holds M p bs) (X : Mem 64 → Prop) :
    Holds (M ⋆ X) p bs :=
  ⟨h.1, fun _ hm => sep_mono (fun _ h => h) (fun _ _ => trivial) (holds_read h hm)⟩

theorem holds_self (p : BitVec 64) (bs : List UInt8) (X : Mem 64 → Prop) (hl : bs.length ≤ 2 ^ 64) : Holds (X ⋆ Eq (bs.At p)) p bs :=
  ⟨hl, fun _ hm => sep_mono (fun _ h => h) (fun _ _ => trivial) (mem_perm (Q := Eq (bs.At p) ⋆ X) hm (by ac_rfl))⟩

theorem Holds.take {M : Mem 64 → Prop} {p : BitVec 64} {a b : List UInt8} (h : Holds M p (a ++ b)) : Holds M p a := by
  have hl : a.length + b.length ≤ 2 ^ 64 := by simpa using h.1
  refine ⟨by omega, fun m hm => ?_⟩
  have := h.2 m hm
  rw [Mem.At_append_sep a b p hl, sep_assoc] at this
  exact sep_mono (fun _ h => h) (fun _ _ => trivial) this

/-- A terminated string: a constant of the library, or in `M`. -/
def Str (w : World) (M : Mem 64 → Prop) (p : BitVec 64) (s : List UInt8) : Prop :=
  0 ∉ s ∧ (w.Lit p s ∨ Holds M p (s ++ [0]))

theorem Str.frame {w : World} {M : Mem 64 → Prop} {p : BitVec 64} {s : List UInt8} (h : Str w M p s) (X : Mem 64 → Prop) :
    Str w (M ⋆ X) p s :=
  ⟨h.1, h.2.imp id fun h => h.frame X⟩

/-! ### The functions it calls -/

/-- What `printf` makes of a format whose only conversions are `%s`. `none` if it has
    others, or not as many as there are arguments. -/
def render : List UInt8 → List (List UInt8) → Option (List UInt8)
  | [], [] => some []
  | [], _ :: _ => none
  | 0x25 :: 0x73 :: f, a :: as => (render f as).map (a ++ ·)
  | 0x25 :: _, _ => none
  | c :: f, as => (render f as).map (c :: ·)

/-- Arguments on the stack. -/
def Pushed (a : BitVec 64) : List (BitVec 64) → Mem 64 → Prop
  | [] => emp
  | p :: ps => Word p a ⋆ Pushed (a + 8#64) ps

/-- The place of `n` arguments on the stack. A function may overwrite its own. -/
def Popped (a : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => Owned 8 a ⋆ Popped (a + 8#64) n

section
variable (w : World)

/-- What is assumed about libc and HACL*. -/
structure OutsideSign (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (d : Nat) : Prop where
  /-- Fails with a negative result, or writes the text, cut to fit and terminated, and
      returns the length of the whole text. -/
  snprintf : ∀ (M : Mem 64 → Prop) (n : Nat) (fmt text : List UInt8) (args : List (BitVec 64 × List UInt8)) (stack : List (BitVec 64)),
    0 < n → n < 2 ^ 31 → render fmt (args.map (·.2)) = some text → (∀ a ∈ args, Str w M a.1 a.2) →
    FnAt ext w.lib d (entry ext "snprintf")
      (fun t P => t.regs.rsi.toBitVec = .ofNat 64 n ∧ w.Lit t.regs.rdx.toBitVec fmt ∧ t.regs.rax.toBitVec = 0#64 ∧
        args.map (·.1) = [t.regs.rcx.toBitVec, t.regs.r8.toBitVec, t.regs.r9.toBitVec].take args.length ++ stack ∧
        P = Owned n t.regs.rdi.toBitVec ⋆ (Pushed (t.regs.rsp.toBitVec + 8#64) stack ⋆ M))
      (fun t s Q => ∃ out : List UInt8, out.length = n ∧
        (((s.regs.rax.toBitVec.setWidth 32).toInt < 0 ∧ (w.Fails ∨ 2 ^ 31 ≤ text.length)) ∨
          (text.length < 2 ^ 31 ∧ s.regs.rax.toBitVec.setWidth 32 = .ofNat 32 text.length ∧
            ∃ pad, out = text.take (n - 1) ++ 0 :: pad)) ∧
        Q = Eq (out.At t.regs.rdi.toBitVec) ⋆ (Popped (t.regs.rsp.toBitVec + 8#64) stack.length ⋆ M))
  strlen : ∀ (M : Mem 64 → Prop) (s : List UInt8), FnAt ext w.lib d (entry ext "strlen")
    (fun t P => Str w M t.regs.rdi.toBitVec s ∧ P = M)
    (fun _ r Q => r.regs.rax.toBitVec.toNat = s.length ∧ Q = M)
  memcpy : ∀ (M : Mem 64 → Prop) (s : List UInt8), FnAt ext w.lib d (entry ext "memcpy")
    (fun t P => Str w M t.regs.rsi.toBitVec s ∧ t.regs.rdx.toBitVec.toNat = s.length ∧ P = Owned s.length t.regs.rdi.toBitVec ⋆ M)
    (fun t _ Q => Q = Eq (s.At t.regs.rdi.toBitVec) ⋆ M)
  /-- Returns null, or a new block. -/
  malloc : ∀ n : Nat, n < 2 ^ 31 → FnAt ext w.lib d (entry ext "malloc")
    (fun t P => t.regs.rdi.toBitVec = .ofNat 64 n ∧ P = emp)
    (fun _ r Q => (r.regs.rax.toBitVec = 0#64 ∧ w.Fails ∧ Q = emp) ∨
      (r.regs.rax.toBitVec ≠ 0#64 ∧ Q = Owned n r.regs.rax.toBitVec ⋆ w.Alloc r.regs.rax.toBitVec n))
  free : FnAt ext w.lib d (entry ext "free") (fun t P => P = Block w t.regs.rdi.toBitVec) (fun _ _ Q => Q = emp)
  /-- HACL*'s SHA-256 (proved in F*, not here). -/
  sha256 : ∀ (M : Mem 64 → Prop) (msg : List UInt8), msg.length < 2 ^ 32 → FnAt ext w.lib d (entry ext "Hacl_Hash_SHA2_hash_256")
    (fun t P => Holds M t.regs.rsi.toBitVec msg ∧ t.regs.rdx.toBitVec.setWidth 32 = .ofNat 32 msg.length ∧
      P = Owned 32 t.regs.rdi.toBitVec ⋆ M)
    (fun t _ Q => Q = Eq ((Spec.sha256 msg).At t.regs.rdi.toBitVec) ⋆ M)
  /-- HACL*'s HMAC-SHA-256 (proved in F*, not here). The output is apart from the key and
      the message, as HACL* requires. -/
  hmac : ∀ (M : Mem 64 → Prop) (key msg : List UInt8), key.length < 2 ^ 31 → msg.length < 2 ^ 31 →
    FnAt ext w.lib d (entry ext "Hacl_HMAC_compute_sha2_256")
    (fun t P => Holds M t.regs.rsi.toBitVec key ∧ t.regs.rdx.toBitVec.setWidth 32 = .ofNat 32 key.length ∧
      Str w M t.regs.rcx.toBitVec msg ∧ t.regs.r8.toBitVec.setWidth 32 = .ofNat 32 msg.length ∧
      P = Owned 32 t.regs.rdi.toBitVec ⋆ M)
    (fun t _ Q => Q = Eq ((hmac_sha256 key msg).At t.regs.rdi.toBitVec) ⋆ M)

/-- The formats and the constant the code points to. -/
structure SignLiterals (ext : Program) [WellFormedLayout (readRangeAsm ++ Signer ext)] : Prop where
  headers : w.Lit ((pcAt (Signer ext) 376).toBitVec + 0x5b80#64) (ascii "host:%s\nx-amz-content-sha256:%s\nx-amz-date:%s\n")
  headersToken : w.Lit ((pcAt (Signer ext) 532).toBitVec + 0x5866#64) (ascii "host:%s\nx-amz-content-sha256:%s\nx-amz-date:%s\nx-amz-security-token:%s\n")
  request : w.Lit ((pcAt (Signer ext) 403).toBitVec + 0x59b7#64) (ascii "%s\n%s\n%s\n%s\n%s\n%s")
  toSign : w.Lit ((pcAt (Signer ext) 426).toBitVec + 0x5a9e#64) (ascii "AWS4-HMAC-SHA256\n%s\n%s/%s/%s/aws4_request\n%s")
  terminator : w.Lit ((pcAt (Signer ext) 476).toBitVec + 0x587c#64) (ascii "aws4_request")
  authorization : w.Lit ((pcAt (Signer ext) 506).toBitVec + 0x596a#64) (ascii "AWS4-HMAC-SHA256 Credential=%s/%s/%s/%s/aws4_request, SignedHeaders=%s, Signature=%s")
  digits : ∃ L, w.lib = Eq (hexLowers.At ((pcAt (Signer ext) 339).toBitVec + 0x5db4#64)) ⋆ L
end

/-! ### The argument -/

/-- `pure_sign_request_t` at `p`: twelve pointers. -/
def Request (p : BitVec 64) (f : Nat → BitVec 64) : Mem 64 → Prop :=
  Word (f 0) p ⋆ (Word (f 1) (p + 0x8#64) ⋆ (Word (f 2) (p + 0x10#64) ⋆ (Word (f 3) (p + 0x18#64) ⋆
  (Word (f 4) (p + 0x20#64) ⋆ (Word (f 5) (p + 0x28#64) ⋆ (Word (f 6) (p + 0x30#64) ⋆ (Word (f 7) (p + 0x38#64) ⋆
  (Word (f 8) (p + 0x40#64) ⋆ (Word (f 9) (p + 0x48#64) ⋆ (Word (f 10) (p + 0x50#64) ⋆ Word (f 11) (p + 0x58#64)))))))))))

/-- The pointers lead to the strings of `i`. The session token may be a null pointer. -/
structure Fields (w : World) (M : Mem 64 → Prop) (f : Nat → BitVec 64) (i : SignInput) : Prop where
  method : Str w M (f 0) i.method
  host : Str w M (f 1) i.host
  path : Str w M (f 2) i.path
  query : Str w M (f 3) i.query
  amzDate : Str w M (f 4) i.amzDate
  dateStamp : Str w M (f 5) i.dateStamp
  region : Str w M (f 6) i.region
  service : Str w M (f 7) i.service
  accessKey : Str w M (f 8) i.accessKey
  secretKey : Str w M (f 9) i.secretKey
  sessionToken : (f 10 = 0#64 ∧ i.sessionToken = []) ∨ (f 10 ≠ 0#64 ∧ 0 ∉ i.sessionToken ∧ Holds M (f 10) (i.sessionToken ++ [0]))
  payloadHash : Str w M (f 11) i.payloadHash

/-- The texts fit the buffers `pure_sign_request` has for them. -/
structure Fits (i : SignInput) : Prop where
  headers : (canonicalHeaders i).length < 8192
  request : (canonicalRequest i).length < 32768
  toSign : (stringToSign i).length < 512
  secret : i.secretKey.length ≤ 252
  authorization : (pureSignRequest i).authorization.length < 1024

/-- One field of the argument, and the others. -/
theorem req_0 (p : BitVec 64) (f : Nat → BitVec 64) : ∃ X, Request p f = Word (f 0) p ⋆ X :=
  ⟨Word (f 1) (p + 0x8#64) ⋆ (Word (f 2) (p + 0x10#64) ⋆ (Word (f 3) (p + 0x18#64) ⋆ (Word (f 4) (p + 0x20#64) ⋆ (Word (f 5) (p + 0x28#64) ⋆ (Word (f 6) (p + 0x30#64) ⋆ (Word (f 7) (p + 0x38#64) ⋆ (Word (f 8) (p + 0x40#64) ⋆ (Word (f 9) (p + 0x48#64) ⋆ (Word (f 10) (p + 0x50#64) ⋆ (Word (f 11) (p + 0x58#64))))))))))), by unfold Request; ac_rfl⟩
theorem req_1 (p : BitVec 64) (f : Nat → BitVec 64) : ∃ X, Request p f = Word (f 1) (p + 0x8#64) ⋆ X :=
  ⟨Word (f 0) p ⋆ (Word (f 2) (p + 0x10#64) ⋆ (Word (f 3) (p + 0x18#64) ⋆ (Word (f 4) (p + 0x20#64) ⋆ (Word (f 5) (p + 0x28#64) ⋆ (Word (f 6) (p + 0x30#64) ⋆ (Word (f 7) (p + 0x38#64) ⋆ (Word (f 8) (p + 0x40#64) ⋆ (Word (f 9) (p + 0x48#64) ⋆ (Word (f 10) (p + 0x50#64) ⋆ (Word (f 11) (p + 0x58#64))))))))))), by unfold Request; ac_rfl⟩
theorem req_2 (p : BitVec 64) (f : Nat → BitVec 64) : ∃ X, Request p f = Word (f 2) (p + 0x10#64) ⋆ X :=
  ⟨Word (f 0) p ⋆ (Word (f 1) (p + 0x8#64) ⋆ (Word (f 3) (p + 0x18#64) ⋆ (Word (f 4) (p + 0x20#64) ⋆ (Word (f 5) (p + 0x28#64) ⋆ (Word (f 6) (p + 0x30#64) ⋆ (Word (f 7) (p + 0x38#64) ⋆ (Word (f 8) (p + 0x40#64) ⋆ (Word (f 9) (p + 0x48#64) ⋆ (Word (f 10) (p + 0x50#64) ⋆ (Word (f 11) (p + 0x58#64))))))))))), by unfold Request; ac_rfl⟩
theorem req_3 (p : BitVec 64) (f : Nat → BitVec 64) : ∃ X, Request p f = Word (f 3) (p + 0x18#64) ⋆ X :=
  ⟨Word (f 0) p ⋆ (Word (f 1) (p + 0x8#64) ⋆ (Word (f 2) (p + 0x10#64) ⋆ (Word (f 4) (p + 0x20#64) ⋆ (Word (f 5) (p + 0x28#64) ⋆ (Word (f 6) (p + 0x30#64) ⋆ (Word (f 7) (p + 0x38#64) ⋆ (Word (f 8) (p + 0x40#64) ⋆ (Word (f 9) (p + 0x48#64) ⋆ (Word (f 10) (p + 0x50#64) ⋆ (Word (f 11) (p + 0x58#64))))))))))), by unfold Request; ac_rfl⟩
theorem req_4 (p : BitVec 64) (f : Nat → BitVec 64) : ∃ X, Request p f = Word (f 4) (p + 0x20#64) ⋆ X :=
  ⟨Word (f 0) p ⋆ (Word (f 1) (p + 0x8#64) ⋆ (Word (f 2) (p + 0x10#64) ⋆ (Word (f 3) (p + 0x18#64) ⋆ (Word (f 5) (p + 0x28#64) ⋆ (Word (f 6) (p + 0x30#64) ⋆ (Word (f 7) (p + 0x38#64) ⋆ (Word (f 8) (p + 0x40#64) ⋆ (Word (f 9) (p + 0x48#64) ⋆ (Word (f 10) (p + 0x50#64) ⋆ (Word (f 11) (p + 0x58#64))))))))))), by unfold Request; ac_rfl⟩
theorem req_5 (p : BitVec 64) (f : Nat → BitVec 64) : ∃ X, Request p f = Word (f 5) (p + 0x28#64) ⋆ X :=
  ⟨Word (f 0) p ⋆ (Word (f 1) (p + 0x8#64) ⋆ (Word (f 2) (p + 0x10#64) ⋆ (Word (f 3) (p + 0x18#64) ⋆ (Word (f 4) (p + 0x20#64) ⋆ (Word (f 6) (p + 0x30#64) ⋆ (Word (f 7) (p + 0x38#64) ⋆ (Word (f 8) (p + 0x40#64) ⋆ (Word (f 9) (p + 0x48#64) ⋆ (Word (f 10) (p + 0x50#64) ⋆ (Word (f 11) (p + 0x58#64))))))))))), by unfold Request; ac_rfl⟩
theorem req_6 (p : BitVec 64) (f : Nat → BitVec 64) : ∃ X, Request p f = Word (f 6) (p + 0x30#64) ⋆ X :=
  ⟨Word (f 0) p ⋆ (Word (f 1) (p + 0x8#64) ⋆ (Word (f 2) (p + 0x10#64) ⋆ (Word (f 3) (p + 0x18#64) ⋆ (Word (f 4) (p + 0x20#64) ⋆ (Word (f 5) (p + 0x28#64) ⋆ (Word (f 7) (p + 0x38#64) ⋆ (Word (f 8) (p + 0x40#64) ⋆ (Word (f 9) (p + 0x48#64) ⋆ (Word (f 10) (p + 0x50#64) ⋆ (Word (f 11) (p + 0x58#64))))))))))), by unfold Request; ac_rfl⟩
theorem req_7 (p : BitVec 64) (f : Nat → BitVec 64) : ∃ X, Request p f = Word (f 7) (p + 0x38#64) ⋆ X :=
  ⟨Word (f 0) p ⋆ (Word (f 1) (p + 0x8#64) ⋆ (Word (f 2) (p + 0x10#64) ⋆ (Word (f 3) (p + 0x18#64) ⋆ (Word (f 4) (p + 0x20#64) ⋆ (Word (f 5) (p + 0x28#64) ⋆ (Word (f 6) (p + 0x30#64) ⋆ (Word (f 8) (p + 0x40#64) ⋆ (Word (f 9) (p + 0x48#64) ⋆ (Word (f 10) (p + 0x50#64) ⋆ (Word (f 11) (p + 0x58#64))))))))))), by unfold Request; ac_rfl⟩
theorem req_8 (p : BitVec 64) (f : Nat → BitVec 64) : ∃ X, Request p f = Word (f 8) (p + 0x40#64) ⋆ X :=
  ⟨Word (f 0) p ⋆ (Word (f 1) (p + 0x8#64) ⋆ (Word (f 2) (p + 0x10#64) ⋆ (Word (f 3) (p + 0x18#64) ⋆ (Word (f 4) (p + 0x20#64) ⋆ (Word (f 5) (p + 0x28#64) ⋆ (Word (f 6) (p + 0x30#64) ⋆ (Word (f 7) (p + 0x38#64) ⋆ (Word (f 9) (p + 0x48#64) ⋆ (Word (f 10) (p + 0x50#64) ⋆ (Word (f 11) (p + 0x58#64))))))))))), by unfold Request; ac_rfl⟩
theorem req_9 (p : BitVec 64) (f : Nat → BitVec 64) : ∃ X, Request p f = Word (f 9) (p + 0x48#64) ⋆ X :=
  ⟨Word (f 0) p ⋆ (Word (f 1) (p + 0x8#64) ⋆ (Word (f 2) (p + 0x10#64) ⋆ (Word (f 3) (p + 0x18#64) ⋆ (Word (f 4) (p + 0x20#64) ⋆ (Word (f 5) (p + 0x28#64) ⋆ (Word (f 6) (p + 0x30#64) ⋆ (Word (f 7) (p + 0x38#64) ⋆ (Word (f 8) (p + 0x40#64) ⋆ (Word (f 10) (p + 0x50#64) ⋆ (Word (f 11) (p + 0x58#64))))))))))), by unfold Request; ac_rfl⟩
theorem req_10 (p : BitVec 64) (f : Nat → BitVec 64) : ∃ X, Request p f = Word (f 10) (p + 0x50#64) ⋆ X :=
  ⟨Word (f 0) p ⋆ (Word (f 1) (p + 0x8#64) ⋆ (Word (f 2) (p + 0x10#64) ⋆ (Word (f 3) (p + 0x18#64) ⋆ (Word (f 4) (p + 0x20#64) ⋆ (Word (f 5) (p + 0x28#64) ⋆ (Word (f 6) (p + 0x30#64) ⋆ (Word (f 7) (p + 0x38#64) ⋆ (Word (f 8) (p + 0x40#64) ⋆ (Word (f 9) (p + 0x48#64) ⋆ (Word (f 11) (p + 0x58#64))))))))))), by unfold Request; ac_rfl⟩
theorem req_11 (p : BitVec 64) (f : Nat → BitVec 64) : ∃ X, Request p f = Word (f 11) (p + 0x58#64) ⋆ X :=
  ⟨Word (f 0) p ⋆ (Word (f 1) (p + 0x8#64) ⋆ (Word (f 2) (p + 0x10#64) ⋆ (Word (f 3) (p + 0x18#64) ⋆ (Word (f 4) (p + 0x20#64) ⋆ (Word (f 5) (p + 0x28#64) ⋆ (Word (f 6) (p + 0x30#64) ⋆ (Word (f 7) (p + 0x38#64) ⋆ (Word (f 8) (p + 0x40#64) ⋆ (Word (f 9) (p + 0x48#64) ⋆ (Word (f 10) (p + 0x50#64))))))))))), by unfold Request; ac_rfl⟩

theorem sha256_length (msg : List UInt8) : (sha256 msg).length = 32 := by
  unfold sha256
  simp only [List.length_flatMap, wordToBytesBE, List.length_cons, List.length_nil]
  decide
theorem hmac_length (k m : List UInt8) : (hmac_sha256 k m).length = 32 := sha256_length _

/-! ### Comparisons and addresses -/

theorem fsteps (r : BitVec 64) : r + 0xa558#64 - 8#64 = r + 0xa550#64 ∧
    r + 0xa550#64 - 8#64 = r + 0xa548#64 ∧
    r + 0xa548#64 - 8#64 = r + 0xa540#64 ∧
    r + 0xa540#64 - 8#64 = r + 0xa538#64 ∧
    r + 0xa538#64 - 8#64 = r + 0xa530#64 ∧
    r + 0xa530#64 - 8#64 = r + 0xa528#64 ∧
    r + 0xa528#64 - 0xa528#64 = r ∧
    0xa528#64 + r = r + 0xa528#64 ∧
    r + 0xa550#64 + 8#64 = r + 0xa558#64 ∧
    r + 0xa548#64 + 8#64 = r + 0xa550#64 ∧
    r + 0xa540#64 + 8#64 = r + 0xa548#64 ∧
    r + 0xa538#64 + 8#64 = r + 0xa540#64 ∧
    r + 0xa530#64 + 8#64 = r + 0xa538#64 ∧
    r + 0xa528#64 + 8#64 = r + 0xa530#64 ∧
    r + 0xa558#64 + 8#64 = r + 0xa560#64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_omega

/-- `cmp` and `ja` on 32-bit registers. -/
theorem above32 (k x : BitVec 32) : (¬(x - k).unsigned = x.unsigned - k.unsigned ∨ x - k = 0#32) ↔ x.toNat ≤ k.toNat := by
  simp only [BitVec.unsigned]
  constructor
  · intro h; rcases h with h | h <;> bv_omega
  · intro h; by_cases e : x.toNat = k.toNat
    · right; bv_omega
    · left; bv_omega
theorem above32' (k x : BitVec 32) : ((x - k).unsigned = x.unsigned - k.unsigned ∧ ¬x - k = 0#32) ↔ k.toNat < x.toNat := by
  have := above32 k x
  constructor
  · intro ⟨a, b⟩; exact Nat.lt_of_not_le fun h => (this.mpr h).elim (fun h => h a) b
  · intro h
    have h := mt this.mp (Nat.not_le.mpr h)
    exact ⟨Classical.byContradiction fun a => h (.inl a), fun b => h (.inr b)⟩
theorem cmp32 (r : UInt64) (k : BitVec 32) :
    ((!(BitVec.ofNat 32 r.toNat - k).unsigned != (BitVec.ofNat 32 r.toNat).unsigned - k.unsigned &&
      !(BitVec.ofNat 32 r.toNat - k) == BitVec.zero 32) = true) ↔ k.toNat < (r.toBitVec.setWidth 32).toNat := by
  rw [show BitVec.ofNat 32 r.toNat = r.toBitVec.setWidth 32 from by apply BitVec.eq_of_toNat_eq; simp]
  generalize r.toBitVec.setWidth 32 = x
  have h := above32' k x
  simpa using h
theorem cmp64 (x k : BitVec 64) :
    ((!(x - k).unsigned != x.unsigned - k.unsigned && !(x - k) == BitVec.zero 64) = true) ↔ k.toNat < x.toNat := by
  have h := above64' k x
  simpa using h

theorem wrapu (a : UInt64) (n : Nat) : BitVec.ofNat 64 ((a.toNat + n) % 18446744073709551616) = a.toBitVec + BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq; simp

/-- The address of a local variable, taken after pushes. -/
theorem pushed8 (r : UInt64) : BitVec.ofNat 64 ((18446744073709551608 + r.toNat + 40) % 18446744073709551616) = r.toBitVec + 0x20#64 := by
  apply BitVec.eq_of_toNat_eq; simp; omega
theorem pushed16 (r : UInt64) : BitVec.ofNat 64 ((18446744073709551600 + r.toNat + 33840) % 18446744073709551616) = r.toBitVec + 0x8420#64 := by
  apply BitVec.eq_of_toNat_eq; simp; omega
theorem pushed24 (r : UInt64) : BitVec.ofNat 64 ((18446744073709551592 + r.toNat + 34104) % 18446744073709551616) = r.toBitVec + 0x8520#64 := by
  apply BitVec.eq_of_toNat_eq; simp; omega

/-- After `rdx` is loaded with an address, forget how it was computed. -/
theorem load_rdx {ext : Program} [WellFormedLayout (readRangeAsm ++ ext)] {t : MachineData} {v : _} {pc : Int64}
    {post : MachineState → Prop}
    (h : ∀ u : MachineData, (∀ b bp x12 x13 x14 x15, CS t b bp x12 x13 x14 x15 → CS u b bp x12 x13 x14 x15) → u.df = t.df →
      u.regs.rsp = t.regs.rsp → u.regs.rax = t.regs.rax → u.regs.rdi = t.regs.rdi → u.regs.rsi = t.regs.rsi → u.regs.rcx = t.regs.rcx → u.regs.r8 = t.regs.r8 → u.regs.r9 = t.regs.r9 → u.regs.rdx = v → u.dmem = t.dmem → Runs ext u pc post) :
    Runs ext { t with regs := { t.regs with rdx := v } } pc post :=
  h _ (fun _ _ _ _ _ _ h => h) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- After `rcx` is loaded with an address, forget how it was computed. -/
theorem load_rcx {ext : Program} [WellFormedLayout (readRangeAsm ++ ext)] {t : MachineData} {v : _} {pc : Int64}
    {post : MachineState → Prop}
    (h : ∀ u : MachineData, (∀ b bp x12 x13 x14 x15, CS t b bp x12 x13 x14 x15 → CS u b bp x12 x13 x14 x15) → u.df = t.df →
      u.regs.rsp = t.regs.rsp → u.regs.rax = t.regs.rax → u.regs.rdi = t.regs.rdi → u.regs.rsi = t.regs.rsi → u.regs.rdx = t.regs.rdx → u.regs.r8 = t.regs.r8 → u.regs.r9 = t.regs.r9 → u.regs.rcx = v → u.dmem = t.dmem → Runs ext u pc post) :
    Runs ext { t with regs := { t.regs with rcx := v } } pc post :=
  h _ (fun _ _ _ _ _ _ h => h) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- After `rax` is loaded with an address, forget how it was computed. -/
theorem load_rax {ext : Program} [WellFormedLayout (readRangeAsm ++ ext)] {t : MachineData} {v : _} {pc : Int64}
    {post : MachineState → Prop}
    (h : ∀ u : MachineData, (∀ b bp x12 x13 x14 x15, CS t b bp x12 x13 x14 x15 → CS u b bp x12 x13 x14 x15) → u.df = t.df →
      u.regs.rsp = t.regs.rsp → u.regs.rdi = t.regs.rdi → u.regs.rsi = t.regs.rsi → u.regs.rdx = t.regs.rdx → u.regs.rcx = t.regs.rcx → u.regs.r8 = t.regs.r8 → u.regs.r9 = t.regs.r9 → u.regs.rax = v → u.dmem = t.dmem → Runs ext u pc post) :
    Runs ext { t with regs := { t.regs with rax := v } } pc post :=
  h _ (fun _ _ _ _ _ _ h => h) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

end LeanS3Kraken.Refinement
