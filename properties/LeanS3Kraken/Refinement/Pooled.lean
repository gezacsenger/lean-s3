module

/-
`readRange` and `writeNative` with all of our own code: the theorems of `HelpedRead.lean` and
`Put/WriteNative.lean`, with the proofs of `curl_pool_acquire`, `load_creds` and the callbacks put where
they were assumed. What is left to assume is libc, libcurl, the JVM and the two hash functions.
-/
import Kraken.X64.Parser
public import LeanS3Kraken.Refinement.Put.WriteNative
public import LeanS3Kraken.Refinement.Pool.Acquire
public import LeanS3Kraken.Refinement.Creds.Load
public import LeanS3Kraken.Refinement.Callbacks.Curl

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Parser Kraken.X64.Stack Kraken.X64.SysV Std.ExtHashMap

@[expose] public section

namespace LeanS3Kraken.Refinement

open LeanS3Kraken.Spec LeanS3Kraken.Implementation LeanS3Kraken.Assumptions

/-- What follows `load_creds` in the library: `other`, machine code that these proofs do not
    use, then `sink_write`, then anything. -/
abbrev WithSink (other : ByteArray) (ext : Program) : Program := .byteArray other :: (sinkWriteAsm ++ ext)

/-- Everything assumed about the code that all of our proved functions call, with `e` bytes of
    stack for it, and `m` for the `memcpy` that runs under libcurl. -/
structure PooledCallees (ext : Program) (other : ByteArray) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled (Keys (WithSink other ext))))))] (w : World) (T : PoolParts) (j : Jni) (e m : Nat)
    (Tm : List UInt8 → List UInt8 → Prop) (serve : Service) (st : S3State) : Prop where
  literals : Literals (AfterLink (Helpers (Put (Pooled (Keys (WithSink other ext)))))) w
  signLiterals : SignLiterals w (addFieldAsm ++ (signResultFreeAsm ++ (signAndApplyAsm ++ Helpers (Put (Pooled (Keys (WithSink other ext)))))))
  headerLiterals : HeaderLiterals w (Helpers (Put (Pooled (Keys (WithSink other ext)))))
  helperLiterals : HelperLiterals w (Put (Pooled (Keys (WithSink other ext))))
  poolLiterals : PoolLiterals T (Keys (WithSink other ext))
  poolLayout : PoolLayout w T
  transfer : LibsTransfer w (Headers (Helpers (Put (Pooled (Keys (WithSink other ext)))))) e serve st
  curl : LibsCurl w (Headers (Helpers (Put (Pooled (Keys (WithSink other ext)))))) e m serve st
  sink_address : w.sinkWrite = (entry (Headers (Helpers (Put (Pooled (Keys (WithSink other ext)))))) "sink_write").toBitVec
  pool : LibsPool w T (Headers (Helpers (Put (Pooled (Keys (WithSink other ext)))))) e
  sign : OutsideSign w (Headers (Helpers (Put (Pooled (Keys (WithSink other ext)))))) e
  clock : LibsClock w (Headers (Helpers (Put (Pooled (Keys (WithSink other ext)))))) e Tm
  creds : LibsCreds w (Headers (Helpers (Put (Pooled (Keys (WithSink other ext)))))) e
  credsLiterals : CredsLiterals w (WithSink other ext)
  url : OutsideUrl w (Headers (Helpers (Put (Pooled (Keys (WithSink other ext)))))) e
  after : LibsAfter w (Headers (Helpers (Put (Pooled (Keys (WithSink other ext)))))) e
  helpers : OutsideHelpers w j (Headers (Helpers (Put (Pooled (Keys (WithSink other ext)))))) e

/-- The proofs of `curl_pool_acquire`, `load_creds` and `sink_write`, put where they were assumed. -/
theorem PooledCallees.helped {ext : Program} {other : ByteArray} [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled (Keys (WithSink other ext))))))] {w : World} {T : PoolParts} {j : Jni} {e m : Nat}
    {Tm : List UInt8 → List UInt8 → Prop} {serve : Service} {st : S3State} (he : e ≤ 2 ^ 32)
    (c : PooledCallees ext other w T j e m Tm serve st) : HelpedCallees (Put (Pooled (Keys (WithSink other ext)))) w j (e + 0x40) Tm serve st where
  literals := c.literals
  signLiterals := c.signLiterals
  headerLiterals := c.headerLiterals
  helperLiterals := c.helperLiterals
  before := {
    toLibsTransfer := c.transfer.mono (by omega) (by omega)
    acquire := curl_pool_acquire_correct (Keys (WithSink other ext)) w (by omega) c.poolLayout c.pool c.poolLiterals
    perform := fun a b l u v hp hu hw => (c.curl.perform a b l u v hp hu (by
      rw [hw, c.sink_address, Int64.ofBitVec_toBitVec]
      exact sink_write_correct ext other w (Nat.le_trans c.curl.copy_stack (by decide)) c.curl.copy)).mono (by omega) (by omega) }
  sign := c.sign.mono (by omega) (by omega)
  headers := {
    toLibsClock := c.clock.mono (by omega) (by omega)
    load_creds := (load_creds_correct (WithSink other ext) w (by omega) c.creds c.credsLiterals).mono (by omega) (by omega) }
  url := c.url.mono (by omega) (by omega)
  after := c.after.mono (by omega) (by omega)
  helpers := c.helpers.mono (by omega) (by omega)

/-- The proof of `src_read`, put where it was assumed. -/
theorem LibsCurlPut.put {ext : Program} {other : ByteArray} [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled (Keys (WithSink other ext))))))] {w : World} {e m : Nat} {serve : Service} {st : S3State}
    {Sent : HttpRequest → Prop} (h : LibsCurlPut w (Headers (Helpers (Put (Pooled (Keys (WithSink other ext)))))) e m serve st Sent) (hm : m ≤ 2 ^ 32) (copy : Copy w (Headers (Helpers (Put (Pooled (Keys (WithSink other ext)))))) m)
    (address : w.srcRead = (entry (Headers (Helpers (Put (Pooled (Keys (WithSink other ext)))))) "src_read").toBitVec) : LibsPut w (Headers (Helpers (Put (Pooled (Keys (WithSink other ext)))))) e serve st Sent where
  toLibsUpload := h.toLibsUpload
  upload a b l u v hp hu hr := h.upload a b l u v hp hu (by
    rw [hr, address, Int64.ofBitVec_toBitVec]
    exact src_read_correct (Pooled (Keys (WithSink other ext))) w (Nat.le_trans hm (by decide)) copy)

/-- **The compiled `readRange`, with all of our compiled code that it calls to make and send
    the request, returns the bytes that were asked for, or throws for a reason in `ReadFails`.**
    `readRange_compiled_exact` says what that means. It calls no code of ours that is only
    assumed. -/
theorem readRange_pooled_exact (ext : Program) (other : ByteArray) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled (Keys (WithSink other ext))))))] (w : World) {T : PoolParts} (j : Jni) {e m : Nat} (he : e ≤ 2 ^ 28)
    {Tm : List UInt8 → List UInt8 → Prop}
    {region : List UInt8} {serve : Service} (s3 : S3Contract region serve) (st : S3State)
    (callees : PooledCallees ext other w T j e m Tm serve st)
    -- the arguments
    (bucket key : List UInt8) (endpoint : Option (List UInt8)) (position : Nat) (data : List UInt8)
    (hbucket : bucket.all hostByte) (hregion : region.all hostByte)
    (hkey : 0 ∉ key) (hkeylen : key.length < 2 ^ 32) (hbucketlen : bucket.length < 2 ^ 32) (hregionlen : region.length < 2 ^ 32)
    (hendpoint : endpoint = none ∨ endpoint = some [])
    (hposition : position < 2 ^ 63) (hend : position + data.length ≤ 2 ^ 63) (hlen31 : data.length < 2 ^ 31)
    -- the machine at the call
    (t : MachineData) (ra : Int64) (env jbucket jkey dst jr je buf cap : BitVec 64) (F : Mem 64 → Prop)
    (hstack : 0x10000 ≤ t.regs.rsp.toBitVec.toNat)
    (a1 : t.regs.rdi.toBitVec = env) (a2 : t.regs.rdx.toBitVec = jbucket) (a3 : t.regs.rcx.toBitVec = jkey)
    (a4 : t.regs.r8.toBitVec = .ofNat 64 position) (a5 : t.regs.r9.toBitVec = dst)
    (j1 : w.JStr jbucket (some bucket)) (j2 : w.JStr jkey (some key)) (j3 : w.JStr jr (some region))
    (j4 : w.JStr je endpoint) (jb : w.JBuf dst buf cap) (hcap : data.length = cap.toInt.toNat)
    (hcall : SysV.Call (e + 0x10050) ((Jvm w env false ⋆ (w.Pool ⋆ (Eq (data.At buf) ⋆ (Word jr (t.regs.rsp.toBitVec + 8#64) ⋆ Word je (t.regs.rsp.toBitVec + 16#64))))) ⋆ (w.lib ⋆ F)) ra t) :
    Runs (Headers (Helpers (Put (Pooled (Keys (WithSink other ext)))))) t (entry (Headers (Helpers (Put (Pooled (Keys (WithSink other ext)))))) "readRangeNative") fun s => s.pc = ra ∧
      ∃ (thrown : Bool) (data' : List UInt8), data'.length = data.length ∧
        (thrown = false → ∃ bs, st.objects bucket key = some bs ∧
          (∃ rest, data' = (bs.drop position).take data.length ++ rest) ∧
          (s.data.regs.rax.toBitVec.setWidth 32).toInt = ((bs.drop position).take data.length).length) ∧
        (thrown = true → ReadFails w serve st (SignedGet w) (fun bucket key region => ¬ Signable w bucket key region) bucket key region position data.length buf) ∧
        SysV.Ret (e + 0x10050) ((Jvm w env thrown ⋆ (w.Pool ⋆ (Eq (data'.At buf) ⋆ (Word jr (t.regs.rsp.toBitVec + 8#64) ⋆ Word je (t.regs.rsp.toBitVec + 16#64))))) ⋆ (w.lib ⋆ F)) ra t s.data := by
  rw [show e + 0x10050 = e + 0x40 + 0x70 + 0xffa0 from by omega] at hcall ⊢
  exact readRange_helped_exact (Put (Pooled (Keys (WithSink other ext)))) w j (by omega) s3 st (callees.helped (by omega)) bucket key endpoint position data
    hbucket hregion hkey hkeylen hbucketlen hregionlen hendpoint hposition hend hlen31
    t ra env jbucket jkey dst jr je buf cap F hstack a1 a2 a3 a4 a5 j1 j2 j3 j4 jb hcap hcall

/-- **The compiled `writeNative`, with all of our compiled code that it calls to make and send
    the request, stores the bytes it was given, or throws for a reason in `WriteFails`.**
    `writeNative_correct` says what that means. It calls no code of ours that is only assumed. -/
theorem writeNative_pooled_correct (ext : Program) (other : ByteArray) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled (Keys (WithSink other ext))))))] (w : World) {T : PoolParts} (j : Jni) {e m : Nat} (he : e ≤ 2 ^ 28)
    {Tm : List UInt8 → List UInt8 → Prop} {Sent : HttpRequest → Prop}
    {region : List UInt8} {serve : Service} (s3 : S3Contract region serve) (st : S3State)
    (callees : PooledCallees ext other w T j e m Tm serve st) (put : LibsCurlPut w (Headers (Helpers (Put (Pooled (Keys (WithSink other ext)))))) e m serve st Sent)
    (source_address : w.srcRead = (entry (Headers (Helpers (Put (Pooled (Keys (WithSink other ext)))))) "src_read").toBitVec) (lits : PutLiterals w (Pooled (Keys (WithSink other ext))))
    -- the arguments
    (bucket key : List UInt8) (endpoint : Option (List UInt8)) (data : List UInt8)
    (hbucket : bucket.all hostByte) (hregion : region.all hostByte)
    (hkey : 0 ∉ key) (hkeylen : key.length < 2 ^ 32) (hbucketlen : bucket.length < 2 ^ 32) (hregionlen : region.length < 2 ^ 32)
    (hendpoint : endpoint = none ∨ endpoint = some []) (hlen31 : data.length < 2 ^ 31)
    -- the machine at the call
    (t : MachineData) (ra : Int64) (env jbucket jkey src jr je buf cap : BitVec 64) (F : Mem 64 → Prop)
    (hstack : 0x10000 ≤ t.regs.rsp.toBitVec.toNat)
    (a1 : t.regs.rdi.toBitVec = env) (a2 : t.regs.rdx.toBitVec = jbucket) (a3 : t.regs.rcx.toBitVec = jkey)
    (a4 : t.regs.r8.toBitVec = src) (a5 : t.regs.r9.toBitVec = jr)
    (j1 : w.JStr jbucket (some bucket)) (j2 : w.JStr jkey (some key)) (j3 : w.JStr jr (some region))
    (j4 : w.JStr je endpoint) (jb : w.JBuf src buf cap) (hcap : buf ≠ 0#64 → cap = .ofNat 64 data.length)
    (hcall : SysV.Call (e + 0xe010) ((Jvm w env false ⋆ (w.Pool ⋆ (Eq (data.At buf) ⋆ Word je (t.regs.rsp.toBitVec + 8#64)))) ⋆ (w.lib ⋆ F)) ra t) :
    Runs (Headers (Helpers (Put (Pooled (Keys (WithSink other ext)))))) t (entry (Headers (Helpers (Put (Pooled (Keys (WithSink other ext)))))) "writeNative") fun s => s.pc = ra ∧
      ∃ thrown : Bool,
        (thrown = false → ∃ req, Sent req ∧ req.body = data ∧
          headerLookup req.headers hdrContentSha256 = some (bytesToHexLower (sha256 data)) ∧
          (serve st req).2.objects bucket key = some data) ∧
        (thrown = true → WriteFails w serve st Sent bucket key region data buf) ∧
        SysV.Ret (e + 0xe010) ((Jvm w env thrown ⋆ (w.Pool ⋆ (Eq (data.At buf) ⋆ Word je (t.regs.rsp.toBitVec + 8#64)))) ⋆ (w.lib ⋆ F)) ra t s.data := by
  rw [show e + 0xe010 = e + 0x40 + 0xdfd0 from by omega] at hcall ⊢
  exact writeNative_correct (Pooled (Keys (WithSink other ext))) w j (by omega) s3 st (callees.helped (by omega)) ((put.put callees.curl.copy_stack callees.curl.copy source_address).mono (by omega) (by omega)) lits bucket key endpoint data
    hbucket hregion hkey hkeylen hbucketlen hregionlen hendpoint hlen31
    t ra env jbucket jkey src jr je buf cap F hstack a1 a2 a3 a4 a5 j1 j2 j3 j4 jb hcap hcall

end LeanS3Kraken.Refinement
