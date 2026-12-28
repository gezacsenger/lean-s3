module

/-
What is assumed about libcurl's transfers. libcurl calls back into our code, so each assumption
has what the callback does as a premise, and the proofs of the callbacks supply it.
-/
import Kraken.SeparationTactics
import Kraken.Tactics
import Kraken.X64.Parser
import Kraken.X64.Sep
import Std.Tactic.BVDecide
public import LeanS3Kraken.Refinement.Callbacks.Sink
public import LeanS3Kraken.Refinement.Callbacks.Source

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Parser Kraken.X64.Stack Kraken.X64.SysV Std.ExtHashMap

@[expose] public section

namespace LeanS3Kraken.Refinement

open LeanS3Kraken.Spec LeanS3Kraken.Implementation LeanS3Kraken.Assumptions

/-- What is assumed about `curl_easy_perform` and about the `memcpy` that runs under it, which
    needs `m` bytes of stack. `serve st` is S3 at the time of the request. -/
structure LibsCurl (w : World) (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (d m : Nat)
    (serve : Service) (st : S3State) : Prop where
  copy : Copy w ext m
  copy_stack : m ≤ 2 ^ 32
  /-- If the write callback does `sinkStep`, then on a sink of `data.length` bytes the
      transfer leaves in the sink what `receive` computes from the chunks it delivers. If it
      reports success, a URL was set, S3 got the request `curlRequest` describes, and the
      status and chunks are those of S3's answer. With a handle and an `https` URL it reports
      anything else only if something failed. An answer with an error status is a success here. -/
  perform : ∀ o status lines (buf : BitVec 64) (data : List UInt8), o.pathAsIs = true → o.upload = false →
    Appends w ext (m + 32) (Int64.ofBitVec o.writeFn) → FnAt ext w.lib d (entry ext "curl_easy_perform")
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

/-- What is assumed about libcurl and libc for PUT, besides the assumptions of the GET path.
    `Sent req` says that `req` was sent and answered. -/
structure LibsCurlPut (w : World) (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (d m : Nat)
    (serve : Service) (st : S3State) (Sent : HttpRequest → Prop) : Prop extends LibsUpload w ext d where
  /-- If the read callback does `srcStep`, then the transfer takes the body from the source
      of `data`. If it reports success, a URL was set, S3 got the request `curlUpload`
      describes, with as many bytes of body as `CURLOPT_INFILESIZE_LARGE` said, and the
      status is that of S3's answer. If it reports failure, something failed or it was asked
      for no valid request. -/
  upload : ∀ o status lines (buf : BitVec 64) (data : List UInt8), o.pathAsIs = true → o.upload = true →
    HandsOver w ext (m + 32) (Int64.ofBitVec o.readFn) → FnAt ext w.lib d (entry ext "curl_easy_perform")
    (fun t P => P = w.Easy t.regs.rdi.toBitVec o status ⋆ (w.Slist o.headers lines ⋆ (Word buf o.readData ⋆
      (Word (.ofNat 64 data.length) (o.readData + 8#64) ⋆ (Word 0#64 (o.readData + 16#64) ⋆ Eq (data.At buf))))))
    (fun t s Q => ∃ (rooms : List Nat) (off status' : BitVec 64),
      (s.regs.rax.toBitVec.setWidth 32 = 0#32 → (sent data 0 rooms).length = o.size.toNat ∧ ∃ url, o.url = some url ∧
        ∀ req, curlUpload url lines (sent data 0 rooms) = some req → Sent req ∧ status'.toNat = (serve st req).1.status) ∧
      (s.regs.rax.toBitVec.setWidth 32 ≠ 0#32 → w.Fails ∨ t.regs.rdi.toBitVec = 0#64 ∨ o.size.toNat ≠ data.length ∨
        ¬ ∃ url req, o.url = some url ∧ curlUpload url lines data = some req) ∧
      Q = w.Easy t.regs.rdi.toBitVec o status' ⋆ (w.Slist o.headers lines ⋆ (Word buf o.readData ⋆
        (Word (.ofNat 64 data.length) (o.readData + 8#64) ⋆ (Word off (o.readData + 16#64) ⋆ Eq (data.At buf))))))

end LeanS3Kraken.Refinement
