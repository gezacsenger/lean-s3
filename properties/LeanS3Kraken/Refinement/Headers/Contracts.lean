module

/-
The compiled `sign_and_apply_headers` (`kraken/pinned/sign_and_apply_headers.S`) with its
helpers `add_field` and `pure_sign_result_free`, linked after `pure_sign_request`, and what
the proof assumes of the other functions they call (`OutsideHeaders`).
-/
import Kraken.SeparationTactics
import Kraken.Tactics
import Kraken.X64.Parser
import Kraken.X64.Sep
import Std.Tactic.BVDecide
public import LeanS3Kraken.Refinement.SignRequest

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Parser Kraken.X64.Stack Kraken.X64.SysV Std.ExtHashMap

@[expose] public section

namespace LeanS3Kraken.Refinement

open LeanS3Kraken.Spec LeanS3Kraken.Implementation LeanS3Kraken.Assumptions

/-- The instructions of `kraken/pinned/add_field.S`. -/
def addFieldAsm : Program := ⸨prog|
add_field:
  push %rbp
  push %rbx
  sub $0x1808, %rsp
  mov %rdi, %rbp
  mov %rsi, %rbx
  mov %rcx, %r8
  mov %rsp, %rdi
  mov %rdx, %rcx
  lea 0x5528(%rip), %rdx
  mov $0x1800, %esi
  mov $0x0, %eax
  call snprintf
  cmp $0x17ff, %eax
  ja L2afd
  mov %rsp, %rsi
  mov (%rbx), %rdi
  call curl_slist_append
  test %rax, %rax
  je L2b13
  mov %rax, (%rbx)
  mov $0x0, %eax
L2af3:
  add $0x1808, %rsp
  pop %rbx
  pop %rbp
  ret
L2afd:
  lea 0x54f0(%rip), %rsi
  mov %rbp, %rdi
  call jthrow
  mov $0xffffffff, %eax
  jmp L2af3
L2b13:
  lea 0x543a(%rip), %rsi
  mov %rbp, %rdi
  call jthrow
  mov $0xffffffff, %eax
  jmp L2af3⸩

/-- The instructions of `kraken/pinned/pure_sign_result_free.S`. -/
def signResultFreeAsm : Program := ⸨prog|
pure_sign_result_free:
  test %rdi, %rdi
  je L4b35
  push %rbx
  mov %rdi, %rbx
  mov (%rdi), %rdi
  call free
  movq $0x0, (%rbx)
  pop %rbx
  ret
L4b35:
  ret⸩

/-- The instructions of `kraken/pinned/sign_and_apply_headers.S`. -/
def signAndApplyAsm : Program := ⸨prog|
sign_and_apply_headers:
  push %r15
  push %r14
  push %r13
  push %r12
  push %rbp
  push %rbx
  sub $0x3718, %rsp
  mov %rdi, %r12
  mov %rsi, %rdi
  mov %rdx, %r13
  mov %rcx, %r14
  mov %r8, 0x8(%rsp)
  mov %r9, %rbp
  mov $0x1, %edx
  mov $0xea, %esi
  mov $0x0, %eax
  call curl_easy_setopt
  lea 0x2200(%rsp), %rdi
  call load_creds
  mov %rax, %rbx
  test %rax, %rax
  jne L35b4
  mov $0x0, %edi
  call time
  mov %rax, 0x18(%rsp)
  lea 0x20(%rsp), %r15
  lea 0x18(%rsp), %rdi
  mov %r15, %rsi
  call gmtime_r
  lea 0x21e0(%rsp), %rdi
  mov %r15, %rcx
  lea 0x5444(%rip), %rdx
  mov $0x20, %esi
  call strftime
  lea 0x21d0(%rsp), %rdi
  mov %r15, %rcx
  lea 0x5437(%rip), %rdx
  mov $0x10, %esi
  call strftime
  movq $0x0, 0x1c8(%rsp)
  movb $0x2f, 0x1d0(%rsp)
  mov %rbp, %rdi
  call strlen
  mov %rax, %rsi
  lea 0x1d1(%rsp), %rdx
  lea 0x1c8(%rsp), %r8
  mov $0x1fff, %ecx
  mov %rbp, %rdi
  call pure_uri_encode_path
  test %eax, %eax
  jne L35c6
  lea 0xc0(%rsp), %rdi
  mov 0x3750(%rsp), %r8
  mov 0x8(%rsp), %rcx
  lea 0x534d(%rip), %rdx
  mov $0x100, %esi
  mov $0x0, %eax
  call snprintf
  cmp $0xff, %eax
  ja L35dc
  mov %r14, 0x60(%rsp)
  lea 0xc0(%rsp), %rax
  mov %rax, 0x68(%rsp)
  lea 0x1d0(%rsp), %rax
  mov %rax, 0x70(%rsp)
  lea 0x5449(%rip), %rax
  mov %rax, 0x78(%rsp)
  lea 0x21e0(%rsp), %rax
  mov %rax, 0x80(%rsp)
  lea 0x21d0(%rsp), %rax
  mov %rax, 0x88(%rsp)
  mov 0x3750(%rsp), %rax
  mov %rax, 0x90(%rsp)
  lea 0x5388(%rip), %rax
  mov %rax, 0x98(%rsp)
  lea 0x2200(%rsp), %rax
  mov %rax, 0xa0(%rsp)
  lea 0x2280(%rsp), %rax
  mov %rax, 0xa8(%rsp)
  cmpl $0x0, 0x3700(%rsp)
  je L353f
  lea 0x2300(%rsp), %rbx
L353f:
  mov %rbx, 0xb0(%rsp)
  mov 0x3758(%rsp), %rax
  mov %rax, 0xb8(%rsp)
  movq $0x0, 0x58(%rsp)
  lea 0x58(%rsp), %rsi
  lea 0x60(%rsp), %rdi
  call pure_sign_request
  test %eax, %eax
  jne L35f2
  lea 0x21e0(%rsp), %rcx
  lea 0x5327(%rip), %rdx
  mov %r13, %rsi
  mov %r12, %rdi
  call add_field
  mov $0xffffffff, %ebx
  test %eax, %eax
  je L3608
L3596:
  lea 0x58(%rsp), %rdi
  call pure_sign_result_free
L35a0:
  mov %ebx, %eax
  add $0x3718, %rsp
  pop %rbx
  pop %rbp
  pop %r12
  pop %r13
  pop %r14
  pop %r15
  ret
L35b4:
  mov %rax, %rsi
  mov %r12, %rdi
  call jthrow
  mov $0xffffffff, %ebx
  jmp L35a0
L35c6:
  lea 0x5290(%rip), %rsi
  mov %r12, %rdi
  call jthrow
  mov $0xffffffff, %ebx
  jmp L35a0
L35dc:
  lea 0x528e(%rip), %rsi
  mov %r12, %rdi
  call jthrow
  mov $0xffffffff, %ebx
  jmp L35a0
L35f2:
  lea 0x5297(%rip), %rsi
  mov %r12, %rdi
  call jthrow
  mov $0xffffffff, %ebx
  jmp L35a0
L3608:
  mov 0x3758(%rsp), %rcx
  lea 0x529d(%rip), %rdx
  mov %r13, %rsi
  mov %r12, %rdi
  call add_field
  test %eax, %eax
  jne L3596
  cmpl $0x0, 0x3700(%rsp)
  je L3656
  lea 0x2300(%rsp), %rcx
  lea 0x5286(%rip), %rdx
  mov %r13, %rsi
  mov %r12, %rdi
  call add_field
  test %eax, %eax
  jne L3596
L3656:
  mov 0x58(%rsp), %rcx
  lea 0x527c(%rip), %rdx
  mov %r13, %rsi
  mov %r12, %rdi
  call add_field
  neg %eax
  sbb %ebx, %ebx
  jmp L3596⸩

/-- What `readRange` is linked with, up to and including `sign_and_apply_headers`. -/
abbrev Headers (ext : Program) : Program := Signer (addFieldAsm ++ (signResultFreeAsm ++ (signAndApplyAsm ++ ext)))

/-! ### The functions they call -/

/-- `struct creds` at `p`: three strings in buffers of 128, 128 and 5120 bytes, and whether
    there is a session token. The 12 bytes after it are not part of it. -/
def Creds (p : BitVec 64) (access secret token : List UInt8) (have_ : BitVec 32) : Mem 64 → Prop := fun m =>
  ∃ p1 p2 p3 : List UInt8, (access ++ 0 :: p1).length = 128 ∧ (secret ++ 0 :: p2).length = 128 ∧ (token ++ 0 :: p3).length = 5120 ∧
    (Eq ((access ++ 0 :: p1).At p) ⋆ (Eq ((secret ++ 0 :: p2).At (p + 0x80#64)) ⋆ (Eq ((token ++ 0 :: p3).At (p + 0x100#64)) ⋆
      (Eq ((Int.toBytes 4 have_.toInt).At (p + 0x1500#64)) ⋆ Owned 12 (p + 0x1504#64))))) m

/-- The value of an environment variable, empty if it is not set. -/
def envValue (w : World) (name : List UInt8) : List UInt8 := (w.env name).getD []

/-- The credentials in the environment: the key, the secret, and the session token or nothing. -/
def envAccess (w : World) : List UInt8 := envValue w (ascii "AWS_ACCESS_KEY_ID")
def envSecret (w : World) : List UInt8 := envValue w (ascii "AWS_SECRET_ACCESS_KEY")
def envToken (w : World) : List UInt8 := envValue w (ascii "AWS_SESSION_TOKEN")

/-- The key and the secret are set, and everything fits `struct creds`. -/
structure CredsFit (w : World) : Prop where
  access : envAccess w ≠ [] ∧ (envAccess w).length < 128
  secret : envSecret w ≠ [] ∧ (envSecret w).length < 128
  token : (envToken w).length < 5120

/-- What is assumed about libc and libcurl, besides `OutsideSign`.
    `Tm tm ts` says that the bytes `tm` are a `struct tm` for the time `ts`, written
    `YYYYMMDDTHHMMSSZ`. -/
structure LibsClock (w : World) (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (d : Nat)
    (Tm : List UInt8 → List UInt8 → Prop) : Prop where
  /-- `CURLOPT_PATH_AS_IS` -/
  setopt_path : ∀ o status, FnAt ext w.lib d (entry ext "curl_easy_setopt")
    (fun t P => t.regs.rsi.toBitVec = 0xea#64 ∧ t.regs.rdx.toBitVec = 1#64 ∧ P = w.Easy t.regs.rdi.toBitVec o status)
    (fun t _ Q => Q = w.Easy t.regs.rdi.toBitVec { o with pathAsIs := true } status)
  time : FnAt ext w.lib d (entry ext "time") (fun t P => t.regs.rdi.toBitVec = 0#64 ∧ P = emp) (fun _ _ Q => Q = emp)
  /-- Assumes a year with four digits. -/
  gmtime_r : ∀ now, FnAt ext w.lib d (entry ext "gmtime_r")
    (fun t P => P = Word now t.regs.rdi.toBitVec ⋆ Owned 56 t.regs.rsi.toBitVec)
    (fun t _ Q => ∃ tm ts : List UInt8, tm.length = 56 ∧ Tm tm ts ∧ ts.length = 16 ∧ 0 ∉ ts ∧
      Q = Word now t.regs.rdi.toBitVec ⋆ Eq (tm.At t.regs.rsi.toBitVec))
  strftime_time : ∀ tm ts, Tm tm ts → FnAt ext w.lib d (entry ext "strftime")
    (fun t P => t.regs.rsi.toBitVec = 32#64 ∧ w.Lit t.regs.rdx.toBitVec (ascii "%Y%m%dT%H%M%SZ") ∧
      P = Owned 32 t.regs.rdi.toBitVec ⋆ Eq (tm.At t.regs.rcx.toBitVec))
    (fun t _ Q => ∃ pad, (ts ++ 0 :: pad).length = 32 ∧
      Q = Eq ((ts ++ 0 :: pad).At t.regs.rdi.toBitVec) ⋆ Eq (tm.At t.regs.rcx.toBitVec))
  strftime_date : ∀ tm ts, Tm tm ts → FnAt ext w.lib d (entry ext "strftime")
    (fun t P => t.regs.rsi.toBitVec = 16#64 ∧ w.Lit t.regs.rdx.toBitVec (ascii "%Y%m%d") ∧
      P = Owned 16 t.regs.rdi.toBitVec ⋆ Eq (tm.At t.regs.rcx.toBitVec))
    (fun t _ Q => ∃ pad, (ts.take 8 ++ 0 :: pad).length = 16 ∧
      Q = Eq ((ts.take 8 ++ 0 :: pad).At t.regs.rdi.toBitVec) ⋆ Eq (tm.At t.regs.rcx.toBitVec))
  /-- The null pointer is the empty list. -/
  no_lines : w.Slist 0#64 [] = emp
  /-- Returns the longer list. Or returns null, and the list is as it was. -/
  append : ∀ lines line pad, 0 ∉ line → FnAt ext w.lib d (entry ext "curl_slist_append")
    (fun t P => P = w.Slist t.regs.rdi.toBitVec lines ⋆ Eq ((line ++ 0 :: pad).At t.regs.rsi.toBitVec))
    (fun t s Q => (s.regs.rax.toBitVec = 0#64 → w.Fails) ∧ Q = (if s.regs.rax.toBitVec = 0#64 then w.Slist t.regs.rdi.toBitVec lines
      else w.Slist s.regs.rax.toBitVec (lines ++ [line])) ⋆ Eq ((line ++ 0 :: pad).At t.regs.rsi.toBitVec))

/-- The same with `load_creds`, which is ours. Proved in `Creds/Load.lean`. -/
structure LibsHeaders (w : World) (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (d : Nat)
    (Tm : List UInt8 → List UInt8 → Prop) : Prop extends LibsClock w ext d Tm where
  /-- Fills in the struct from the environment and returns null, or returns an error message
      if the credentials are missing or too long. -/
  load_creds : FnAt ext w.lib d (entry ext "load_creds")
    (fun t P => P = Owned 0x1510 t.regs.rdi.toBitVec)
    (fun t s Q => (s.regs.rax.toBitVec = 0#64 ∧ CredsFit w ∧ ∃ have_, (have_ = 0#32 ↔ envToken w = []) ∧
        0 ∉ envAccess w ∧ 0 ∉ envSecret w ∧ 0 ∉ envToken w ∧ Q = Creds t.regs.rdi.toBitVec (envAccess w) (envSecret w) (envToken w) have_) ∨
      (s.regs.rax.toBitVec ≠ 0#64 ∧ ¬ CredsFit w ∧ (∃ msg, w.Lit s.regs.rax.toBitVec msg) ∧ Q = Owned 0x1510 t.regs.rdi.toBitVec))

/-- The same with `jthrow`, which is ours. -/
structure OutsideHeaders (w : World) (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (d : Nat)
    (Tm : List UInt8 → List UInt8 → Prop) : Prop extends LibsHeaders w ext d Tm where
  /-- Leaves an exception pending, with a constant message. -/
  jthrow : FnAt ext w.lib d (entry ext "jthrow")
    (fun t P => (∃ msg, w.Lit t.regs.rsi.toBitVec msg) ∧ P = Jvm w t.regs.rdi.toBitVec false)
    (fun t _ Q => Q = Jvm w t.regs.rdi.toBitVec true)

/-- The constants the code points to. -/
structure HeaderLiterals (w : World) (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] : Prop where
  field : w.Lit ((pcAt (Headers ext) 582).toBitVec + 0x5528#64) (ascii "%s: %s")
  longField : w.Lit ((pcAt (Headers ext) 601).toBitVec + 0x54f0#64) (ascii "lean-s3: header too long")
  noMemory : w.Lit ((pcAt (Headers ext) 607).toBitVec + 0x543a#64) (ascii "lean-s3: out of memory")
  timeFormat : w.Lit ((pcAt (Headers ext) 656).toBitVec + 0x5444#64) (ascii "%Y%m%dT%H%M%SZ")
  dateFormat : w.Lit ((pcAt (Headers ext) 661).toBitVec + 0x5437#64) (ascii "%Y%m%d")
  hostFormat : w.Lit ((pcAt (Headers ext) 679).toBitVec + 0x534d#64) (ascii "%s.s3.%s.amazonaws.com")
  noQuery : w.Lit ((pcAt (Headers ext) 690).toBitVec + 0x5449#64) []
  service : w.Lit ((pcAt (Headers ext) 698).toBitVec + 0x5388#64) (ascii "s3")
  date : w.Lit ((pcAt (Headers ext) 718).toBitVec + 0x5327#64) (ascii "x-amz-date")
  keyTooLong : w.Lit ((pcAt (Headers ext) 745).toBitVec + 0x5290#64) (ascii "URI encode overflow")
  hostTooLong : w.Lit ((pcAt (Headers ext) 751).toBitVec + 0x528e#64) (ascii "lean-s3: host name too long")
  signFailed : w.Lit ((pcAt (Headers ext) 757).toBitVec + 0x5297#64) (ascii "pure_sign_request failed")
  sha : w.Lit ((pcAt (Headers ext) 764).toBitVec + 0x529d#64) (ascii "x-amz-content-sha256")
  token : w.Lit ((pcAt (Headers ext) 773).toBitVec + 0x5286#64) (ascii "x-amz-security-token")
  auth : w.Lit ((pcAt (Headers ext) 781).toBitVec + 0x527c#64) (ascii "Authorization")

/-! ### The result -/

/-- The host name of a bucket. -/
def hostName (bucket region : List UInt8) : List UInt8 := bucket ++ ascii ".s3." ++ region ++ ascii ".amazonaws.com"

/-- `sign_and_apply_headers` has room for this request, and credentials for it. -/
structure Signable (w : World) (bucket key region : List UInt8) : Prop where
  creds : CredsFit w
  host : (hostName bucket region).length < 256
  key : (encodeBytes key).length < 0x1fff

/-- The session token in the environment, if there is one. -/
def envSession (w : World) : Option (List UInt8) := if envToken w = [] then none else some (envToken w)

/-- What is signed for a request on an object. -/
def objectInput (method bucket key region payloadHash ts access secret token : List UInt8) : SignInput where
  method := method
  host := hostName bucket region
  path := 0x2F :: encodeBytes key
  query := []
  amzDate := ts
  dateStamp := ts.take 8
  region := region
  service := ascii "s3"
  accessKey := access
  secretKey := secret
  sessionToken := token
  payloadHash := payloadHash

/-- The header lines for it. `token` is `none` without a session token. -/
def signingLines (method bucket key region payloadHash ts access secret : List UInt8) (token : Option (List UInt8)) : List (List UInt8) :=
  [ascii "x-amz-date" ++ ascii ": " ++ ts, ascii "x-amz-content-sha256" ++ ascii ": " ++ payloadHash] ++
  (match token with | some v => [ascii "x-amz-security-token" ++ ascii ": " ++ v] | none => []) ++
  [ascii "Authorization" ++ ascii ": " ++
    (pureSignRequest (objectInput method bucket key region payloadHash ts access secret (token.getD []))).authorization]

end LeanS3Kraken.Refinement
