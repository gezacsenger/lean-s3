module

/-
The compiled `writeNative` (`kraken/pinned/lean_s3_put.S`), linked after the code of the GET
path, and what its proof assumes of libcurl besides the assumptions of the GET path
(`LibsPut`).
-/
import Kraken.SeparationTactics
import Kraken.Tactics
import Kraken.X64.Parser
import Kraken.X64.Sep
import Std.Tactic.BVDecide
public import LeanS3Kraken.Refinement.HelpedRead
public import LeanS3Kraken.Refinement.SrcRead

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Parser Kraken.X64.Stack Kraken.X64.SysV Std.ExtHashMap

@[expose] public section

namespace LeanS3Kraken.Refinement

open LeanS3Kraken.Spec LeanS3Kraken.Implementation LeanS3Kraken.Assumptions

/-- The instructions of `kraken/pinned/lean_s3_put.S`. -/
def writeNativeAsm : Program := ⸨prog|
writeNative:
  push %r15
  push %r14
  push %r13
  push %r12
  push %rbp
  push %rbx
  sub $0x238, %rsp
  mov %rdi, %rbx
  mov %rdx, %rsi
  mov %rcx, %r13
  mov %r8, %r15
  mov %r9, %rbp
  call jarg
  mov %rax, %r12
  mov %r13, %rsi
  mov %rbx, %rdi
  call jarg
  mov %rax, %r13
  mov %rbp, %rsi
  mov %rbx, %rdi
  call jarg
  mov %rax, %rbp
  mov 0x270(%rsp), %rsi
  mov %rbx, %rdi
  call jstr
  mov %rax, %r14
  mov (%rbx), %rax
  mov %rbx, %rdi
  call *0x720(%rax)
  movq $0x0, 0x8(%rsp)
  test %al, %al
  je L3218
L31dc:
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
  add $0x238, %rsp
  pop %rbx
  pop %rbp
  pop %r12
  pop %r13
  pop %r14
  pop %r15
  ret
L3218:
  mov %r14, %rcx
  mov %rbp, %rdx
  mov %r13, %rsi
  mov %r12, %rdi
  call build_url
  mov %rax, 0x8(%rsp)
  mov (%rbx), %rax
  mov %r15, 0x10(%rsp)
  mov %r15, %rsi
  mov %rbx, %rdi
  call *0x730(%rax)
  mov %rax, %r15
  mov (%rbx), %rax
  mov 0x10(%rsp), %rsi
  mov %rbx, %rdi
  call *0x738(%rax)
  mov %rax, 0x10(%rsp)
  test %r15, %r15
  je L33c2
  movq $0x0, 0x1e0(%rsp)
  movq $0x0, 0x1e8(%rsp)
  movq $0x0, 0x1f0(%rsp)
  movq $0x0, 0x1f8(%rsp)
  movq $0x0, 0x200(%rsp)
  movq $0x0, 0x208(%rsp)
  movq $0x0, 0x210(%rsp)
  movq $0x0, 0x218(%rsp)
  movb $0x0, 0x220(%rsp)
  lea 0x30(%rsp), %rax
  mov 0x10(%rsp), %edx
  mov %r15, %rsi
  mov %rax, 0x18(%rsp)
  mov %rax, %rdi
  call Hacl_Hash_SHA2_hash_256
  mov 0x18(%rsp), %rcx
  lea 0x1e1(%rsp), %rdx
  lea 0x50(%rsp), %r8
  lea 0x51b4(%rip), %rdi
L32fe:
  movzbl (%rcx), %eax
  mov %eax, %esi
  shr $0x4, %sil
  and $0xf, %esi
  movzbl (%rdi, %rsi, 1), %esi
  mov %sil, -0x1(%rdx)
  and $0xf, %eax
  movzbl (%rdi, %rax, 1), %eax
  mov %al, (%rdx)
  add $0x1, %rcx
  add $0x2, %rdx
  cmp %r8, %rcx
  jne L32fe
  mov %r15, 0x1c0(%rsp)
  mov 0x10(%rsp), %rax
  mov %rax, 0x1c8(%rsp)
  movq $0x0, 0x1d0(%rsp)
  lea 0xc0(%rsp), %r15
  mov %r14, %r8
  mov %rbp, %rcx
  mov %r12, %rdx
  mov $0x100, %esi
  mov %r15, %rdi
  call build_host
  mov %r15, %rdi
  call curl_pool_acquire
  mov %rax, %r15
  movq $0x0, 0xb8(%rsp)
  lea 0xb8(%rsp), %rdx
  lea 0x1e0(%rsp), %rax
  push %rax
  push %rbp
  mov %r13, %r9
  mov %r12, %r8
  lea 0x4f04(%rip), %rcx
  mov %r15, %rsi
  mov %rbx, %rdi
  call sign_and_apply_headers
  add $0x10, %rsp
  test %eax, %eax
  je L33d6
L33b0:
  mov 0xb8(%rsp), %rdi
  call curl_slist_free_all
  jmp L31dc
L33c2:
  lea 0x4fb9(%rip), %rsi
  mov %rbx, %rdi
  call jthrow
  jmp L31dc
L33d6:
  mov 0x8(%rsp), %rdx
  mov $0x2712, %esi
  mov %r15, %rdi
  call curl_easy_setopt
  mov $0x1, %edx
  mov $0x2e, %esi
  mov %r15, %rdi
  mov $0x0, %eax
  call curl_easy_setopt
  mov 0xb8(%rsp), %rdx
  mov $0x2727, %esi
  mov %r15, %rdi
  mov $0x0, %eax
  call curl_easy_setopt
  lea 0xcf(%rip), %rdx
  mov $0x4e2c, %esi
  mov %r15, %rdi
  mov $0x0, %eax
  call curl_easy_setopt
  lea 0x1c0(%rsp), %rdx
  mov $0x2719, %esi
  mov %r15, %rdi
  mov $0x0, %eax
  call curl_easy_setopt
  mov 0x10(%rsp), %rdx
  mov $0x75a3, %esi
  mov %r15, %rdi
  mov $0x0, %eax
  call curl_easy_setopt
  mov %r15, %rdi
  call curl_easy_perform
  test %eax, %eax
  je L3486
  mov %eax, %edi
  call curl_easy_strerror
  mov %rax, %rsi
  mov %rbx, %rdi
  call jthrow
  jmp L33b0
L3486:
  movq $0x0, 0x28(%rsp)
  lea 0x28(%rsp), %rdx
  mov $0x200002, %esi
  mov %r15, %rdi
  mov $0x0, %eax
  call curl_easy_getinfo
  mov 0x28(%rsp), %r8
  mov %r8, %rax
  and $0xfffffffffffffffb, %rax
  cmp $0xc8, %rax
  je L33b0
  lea 0x30(%rsp), %r15
  mov %r13, %rcx
  lea 0x4dd8(%rip), %rdx
  mov $0x80, %esi
  mov %r15, %rdi
  mov $0x0, %eax
  call snprintf
  mov %r15, %rsi
  mov %rbx, %rdi
  call jthrow
  jmp L33b0⸩

/-- What the code of the GET path is linked with for PUT. -/
abbrev Put (ext : Program) : Program := writeNativeAsm ++ (srcReadAsm ++ ext)

/-! ### What libcurl sends -/

/-- What `src_read` hands over when it is called with room for `rooms` bytes, one call after
    the other. `src_read_correct` proves what one call does. -/
def sent (data : List UInt8) : Nat → List Nat → List UInt8
  | _, [] => []
  | off, room :: rooms => srcStep data off room ++ sent data (off + (srcStep data off room).length) rooms

theorem sent_take (data : List UInt8) : ∀ (rooms : List Nat) (off : Nat), ∃ n, sent data off rooms = (data.drop off).take n
  | [], _ => ⟨0, by simp [sent]⟩
  | room :: rooms, off => by
    obtain ⟨n, hn⟩ := sent_take data rooms (off + (srcStep data off room).length)
    refine ⟨(srcStep data off room).length + n, ?_⟩
    have h : srcStep data off room = (data.drop off).take (srcStep data off room).length := by
      rw [srcStep]; exact List.take_eq_take_iff.mpr (by simp)
    rw [sent, hn, List.take_add, ← h, List.drop_drop]

/-- If as many bytes were handed over as the body has, they are the body. -/
theorem sent_all {data : List UInt8} {rooms : List Nat} (h : (sent data 0 rooms).length = data.length) : sent data 0 rooms = data := by
  obtain ⟨n, hn⟩ := sent_take data rooms 0
  rw [hn] at h ⊢
  rw [List.drop_zero] at h ⊢
  exact List.take_of_length_le (by rw [List.length_take] at h; omega)

/-- What is assumed about libcurl and libc, besides the assumptions of the GET path. -/
structure LibsUpload (w : World) (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (d : Nat)
  : Prop where
  /-- `CURLOPT_UPLOAD` -/
  setopt_upload : ∀ o status, FnAt ext w.lib d (entry ext "curl_easy_setopt")
    (fun t P => t.regs.rsi.toBitVec = 0x2e#64 ∧ t.regs.rdx.toBitVec = 1#64 ∧ P = w.Easy t.regs.rdi.toBitVec o status)
    (fun t _ Q => Q = w.Easy t.regs.rdi.toBitVec { o with upload := true } status)
  /-- `CURLOPT_READFUNCTION` -/
  setopt_read : ∀ o status, FnAt ext w.lib d (entry ext "curl_easy_setopt")
    (fun t P => t.regs.rsi.toBitVec = 0x4e2c#64 ∧ P = w.Easy t.regs.rdi.toBitVec o status)
    (fun t _ Q => Q = w.Easy t.regs.rdi.toBitVec { o with readFn := t.regs.rdx.toBitVec } status)
  /-- `CURLOPT_READDATA` -/
  setopt_source : ∀ o status, FnAt ext w.lib d (entry ext "curl_easy_setopt")
    (fun t P => t.regs.rsi.toBitVec = 0x2719#64 ∧ P = w.Easy t.regs.rdi.toBitVec o status)
    (fun t _ Q => Q = w.Easy t.regs.rdi.toBitVec { o with readData := t.regs.rdx.toBitVec } status)
  /-- `CURLOPT_INFILESIZE_LARGE` -/
  setopt_size : ∀ o status, FnAt ext w.lib d (entry ext "curl_easy_setopt")
    (fun t P => t.regs.rsi.toBitVec = 0x75a3#64 ∧ P = w.Easy t.regs.rdi.toBitVec o status)
    (fun t _ Q => Q = w.Easy t.regs.rdi.toBitVec { o with size := t.regs.rdx.toBitVec } status)
  /-- Writes a terminated string into the 128 bytes it is given. -/
  snprintf_put : ∀ key, FnAt ext w.lib d (entry ext "snprintf")
    (fun t P => t.regs.rsi.toBitVec = 128#64 ∧ w.Lit t.regs.rdx.toBitVec (ascii "PUT %s: HTTP %ld") ∧
      P = Owned 128 t.regs.rdi.toBitVec ⋆ MStr w t.regs.rcx.toBitVec key)
    (fun t _ Q => ∃ msg : List UInt8, msg.length = 128 ∧ 0 ∈ msg ∧
      Q = Eq (msg.At t.regs.rdi.toBitVec) ⋆ MStr w t.regs.rcx.toBitVec key)

/-- The same with `src_read`, which is ours. `serve st` is S3 at the time of the request, and
    `Sent req` says that `req` was sent and answered. -/
structure LibsPut (w : World) (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (d : Nat)
    (serve : Service) (st : S3State) (Sent : HttpRequest → Prop) : Prop extends LibsUpload w ext d where
  /-- Proved in `Callbacks/Curl.lean`. With `src_read` as callback on a source of `data`, takes the body from it. If it
      reports success, a URL was set, S3 got the request `curlUpload` describes, with as
      many bytes of body as `CURLOPT_INFILESIZE_LARGE` said, and the status is that of S3's
      answer. If it reports failure, something failed or it was asked for no valid request. -/
  upload : ∀ o status lines (buf : BitVec 64) (data : List UInt8), o.pathAsIs = true → o.upload = true →
    o.readFn = w.srcRead → FnAt ext w.lib d (entry ext "curl_easy_perform")
    (fun t P => P = w.Easy t.regs.rdi.toBitVec o status ⋆ (w.Slist o.headers lines ⋆ (Word buf o.readData ⋆
      (Word (.ofNat 64 data.length) (o.readData + 8#64) ⋆ (Word 0#64 (o.readData + 16#64) ⋆ Eq (data.At buf))))))
    (fun t s Q => ∃ (rooms : List Nat) (off status' : BitVec 64),
      (s.regs.rax.toBitVec.setWidth 32 = 0#32 → (sent data 0 rooms).length = o.size.toNat ∧ ∃ url, o.url = some url ∧
        ∀ req, curlUpload url lines (sent data 0 rooms) = some req → Sent req ∧ status'.toNat = (serve st req).1.status) ∧
      (s.regs.rax.toBitVec.setWidth 32 ≠ 0#32 → w.Fails ∨ t.regs.rdi.toBitVec = 0#64 ∨ o.size.toNat ≠ data.length ∨
        ¬ ∃ url req, o.url = some url ∧ curlUpload url lines data = some req) ∧
      Q = w.Easy t.regs.rdi.toBitVec o status' ⋆ (w.Slist o.headers lines ⋆ (Word buf o.readData ⋆
        (Word (.ofNat 64 data.length) (o.readData + 8#64) ⋆ (Word off (o.readData + 16#64) ⋆ Eq (data.At buf))))))

theorem LibsUpload.mono {w : World} {ext : Program} [WellFormedLayout (readRangeAsm ++ ext)] {d d' : Nat}
    (hd : d ≤ d') (hd' : d' ≤ 2 ^ 34) (h : LibsUpload w ext d) : LibsUpload w ext d' where
  setopt_upload a b := (h.setopt_upload a b).mono hd hd'
  setopt_read a b := (h.setopt_read a b).mono hd hd'
  setopt_source a b := (h.setopt_source a b).mono hd hd'
  setopt_size a b := (h.setopt_size a b).mono hd hd'
  snprintf_put a := (h.snprintf_put a).mono hd hd'

theorem LibsPut.mono {w : World} {ext : Program} [WellFormedLayout (readRangeAsm ++ ext)] {d d' : Nat} {serve : Service} {st : S3State}
    {Sent : HttpRequest → Prop} (hd : d ≤ d') (hd' : d' ≤ 2 ^ 34) (h : LibsPut w ext d serve st Sent) : LibsPut w ext d' serve st Sent where
  toLibsUpload := h.toLibsUpload.mono hd hd'
  upload a b c e f hp hu hr := (h.upload a b c e f hp hu hr).mono hd hd'

/-- The constants the code points to. -/
structure PutLiterals (w : World) (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put ext)))] : Prop where
  put : w.Lit ((pcAt (Headers (Helpers (Put ext))) 1062).toBitVec + 0x4f04#64) (ascii "PUT")
  buffer : w.Lit ((pcAt (Headers (Helpers (Put ext))) 1074).toBitVec + 0x4fb9#64) (ascii "writeNative: direct ByteBuffer required")
  message : w.Lit ((pcAt (Headers (Helpers (Put ext))) 1132).toBitVec + 0x4dd8#64) (ascii "PUT %s: HTTP %ld")
  source : (pcAt (Headers (Helpers (Put ext))) 1093).toBitVec + 0xcf#64 = w.srcRead
  /-- The digits of the body's hash are read from memory, so `lib` holds them. -/
  digits : ∃ L, w.lib = Eq (hexLowers.At ((pcAt (Headers (Helpers (Put ext))) 1026).toBitVec + 0x51b4#64)) ⋆ L

end LeanS3Kraken.Refinement
