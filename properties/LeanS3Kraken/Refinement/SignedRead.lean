module

/-
`readRange_signed_exact`: `readRange_compiled_exact` with the compiled `sign_and_apply_headers`
in place of an assumption about it.
-/
import Kraken.SeparationTactics
import Kraken.Tactics
import Kraken.X64.Parser
import Kraken.X64.Sep
import Std.Tactic.BVDecide
public import LeanS3Kraken.Refinement.Headers.SignHeaders

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Parser Kraken.X64.Stack Kraken.X64.SysV Std.ExtHashMap

@[expose] public section

namespace LeanS3Kraken.Refinement

open LeanS3Kraken.Spec LeanS3Kraken.Implementation LeanS3Kraken.Assumptions

/-- What `readRange` is linked with after `build_url` and the key encoder. -/
abbrev AfterLink (ext : Program) : Program :=
  hexEncodeAsm ++ (pureSignRequestAsm ++ (addFieldAsm ++ (signResultFreeAsm ++ (signAndApplyAsm ++ ext))))

theorem OutsideUrl.mono {ext : Program} [WellFormedLayout (readRangeAsm ++ ext)] {w : World} {d d' : Nat}
    (hd : d ≤ d') (hd' : d' ≤ 2 ^ 34) (h : OutsideUrl w ext d) : OutsideUrl w ext d' where
  strlen a b := (h.strlen a b).mono hd hd'
  asprintf a b c f g i j := (h.asprintf a b c f g i j).mono hd hd'

/-- Everything assumed about the code that the compiled `readRange` and the compiled signing
    code call, with `e` bytes of stack for it. -/
structure SignedCallees (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (w : World) (e : Nat)
    (Tm : List UInt8 → List UInt8 → Prop) (serve : Service) (st : S3State) : Prop where
  literals : Literals (AfterLink ext) w
  signLiterals : SignLiterals w (addFieldAsm ++ (signResultFreeAsm ++ (signAndApplyAsm ++ ext)))
  headerLiterals : HeaderLiterals w ext
  before : OutsideBefore w (Headers ext) e serve st
  sign : OutsideSign w (Headers ext) e
  headers : OutsideHeaders w (Headers ext) e Tm
  url : OutsideUrl w (Headers ext) e
  after : Outside w (Headers ext) e

/-- **The compiled `readRange`, with the compiled signing code, returns the bytes that were
    asked for.** `readRange_compiled_exact` says what that means. -/
theorem readRange_signed_exact (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (w : World) {e : Nat} (he : e ≤ 2 ^ 30)
    {Tm : List UInt8 → List UInt8 → Prop}
    {region : List UInt8} {serve : Service} (s3 : S3Contract region serve) (st : S3State)
    (callees : SignedCallees ext w e Tm serve st)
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
    (hcall : SysV.Call (e + 0xffa0) ((Jvm w env false ⋆ (w.Pool ⋆ (Eq (data.At buf) ⋆ (Word jr (t.regs.rsp.toBitVec + 8#64) ⋆ Word je (t.regs.rsp.toBitVec + 16#64))))) ⋆ (w.lib ⋆ F)) ra t) :
    Runs (Headers ext) t (entry (Headers ext) "readRangeNative") fun s => s.pc = ra ∧
      ∃ (thrown : Bool) (data' : List UInt8), data'.length = data.length ∧
        (thrown = false → ∃ bs, st.objects bucket key = some bs ∧
          (∃ rest, data' = (bs.drop position).take data.length ++ rest) ∧
          (s.data.regs.rax.toBitVec.setWidth 32).toInt = ((bs.drop position).take data.length).length) ∧
        (thrown = true → ReadFails w serve st (SignedGet w) (fun bucket key region => ¬ Signable w bucket key region) bucket key region position data.length buf) ∧
        SysV.Ret (e + 0xffa0) ((Jvm w env thrown ⋆ (w.Pool ⋆ (Eq (data'.At buf) ⋆ (Word jr (t.regs.rsp.toBitVec + 8#64) ⋆ Word je (t.regs.rsp.toBitVec + 16#64))))) ⋆ (w.lib ⋆ F)) ra t s.data := by
  obtain ⟨lits, slit, hlit, pre, os, oh, ou, out⟩ := callees
  have r := readRange_compiled_exact (AfterLink ext) w (d := e + 0xdcd0) (by omega) (by omega) s3 st
    ⟨lits, pre.mono (by omega) (by omega), signs ext w (by omega) os oh slit hlit lits.hex, ou.mono (by omega) (by omega), out.mono (by omega) (by omega)⟩
    bucket key endpoint position data hbucket hregion hkey hkeylen hbucketlen hregionlen hendpoint hposition hend hlen31
    t ra env jbucket jkey dst jr je buf cap F hstack a1 a2 a3 a4 a5 j1 j2 j3 j4 jb hcap
  rw [show e + 0xdcd0 + 0x22d0 = e + 0xffa0 from by omega] at r
  exact r hcall

end LeanS3Kraken.Refinement
