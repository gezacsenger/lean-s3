module

/-
`readRange_helped_exact`: `readRange_signed_exact` with the compiled `jthrow`, `jstr`, `jarg`
and `build_host` in place of assumptions about them.
-/
import Kraken.SeparationTactics
import Kraken.Tactics
import Kraken.X64.Parser
import Kraken.X64.Sep
import Std.Tactic.BVDecide
public import LeanS3Kraken.Refinement.Helpers.BuildHost

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Parser Kraken.X64.Stack Kraken.X64.SysV Std.ExtHashMap

@[expose] public section

namespace LeanS3Kraken.Refinement

open LeanS3Kraken.Spec LeanS3Kraken.Implementation LeanS3Kraken.Assumptions

theorem msg_split {msg : List UInt8} (h : 0 ∈ msg) : ∃ a b, msg = (a ++ [0]) ++ b := by
  obtain ⟨a, b, rfl⟩ := List.append_of_mem h
  exact ⟨a, b, by simp⟩

/-- Everything assumed about the code that `readRange`, the signing code and the helpers
    call, with `e` bytes of stack for it. -/
structure HelpedCallees (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers ext))] (w : World) (j : Jni) (e : Nat)
    (Tm : List UInt8 → List UInt8 → Prop) (serve : Service) (st : S3State) : Prop where
  literals : Literals (AfterLink (Helpers ext)) w
  signLiterals : SignLiterals w (addFieldAsm ++ (signResultFreeAsm ++ (signAndApplyAsm ++ Helpers ext)))
  headerLiterals : HeaderLiterals w (Helpers ext)
  helperLiterals : HelperLiterals w ext
  before : LibsBefore w (Headers (Helpers ext)) e serve st
  sign : OutsideSign w (Headers (Helpers ext)) e
  headers : LibsHeaders w (Headers (Helpers ext)) e Tm
  url : OutsideUrl w (Headers (Helpers ext)) e
  after : LibsAfter w (Headers (Helpers ext)) e
  helpers : OutsideHelpers w j (Headers (Helpers ext)) e

/-- The proofs of the helpers, put where they were assumed. -/
theorem HelpedCallees.signed {ext : Program} [WellFormedLayout (readRangeAsm ++ Headers (Helpers ext))] {w : World} {j : Jni} {e : Nat}
    {Tm : List UInt8 → List UInt8 → Prop} {serve : Service} {st : S3State} (he : e ≤ 2 ^ 32)
    (c : HelpedCallees ext w j e Tm serve st) : SignedCallees (Helpers ext) w (e + 0x70) Tm serve st := by
  have throw := jthrow_correct ext w (by omega) c.helpers c.helperLiterals
  have const : FnAt (Headers (Helpers ext)) w.lib (e + 0x20) (entry (Headers (Helpers ext)) "jthrow")
      (fun t P => (∃ msg, w.Lit t.regs.rsi.toBitVec msg) ∧ P = Jvm w t.regs.rdi.toBitVec false)
      (fun t _ Q => Q = Jvm w t.regs.rdi.toBitVec true) := by
    intro t ra P R ⟨⟨msg, hl⟩, hP⟩ hc
    refine eventually_trans _ _ _ _ (throw emp msg t ra P R ⟨.inl hl, by rw [hP, sep_comm, emp_sep]⟩ hc) ?_
    rintro s ⟨h1, Q, hQ, h2⟩
    exact .done _ ⟨h1, Q, by rw [hQ, sep_comm, emp_sep], h2⟩
  have check : ∀ {d}, e ≤ d → d ≤ 2 ^ 34 → Checks w (Headers (Helpers ext)) d :=
    fun h h' b => (c.before.checkException b).mono h h'
  have str : Copies w (Headers (Helpers ext)) (e + 0x50) "jstr" False :=
    jstr_correct ext w (d := e + 0x20) (by omega) (c.helpers.mono (by omega) (by omega)) c.helperLiterals (check (by omega) (by omega)) const
  have arg : Copies w (Headers (Helpers ext)) (e + 0x70) "jarg" True :=
    jarg_correct ext w (d := e + 0x50) (by omega) (c.helpers.mono (by omega) (by omega)) c.helperLiterals (check (by omega) (by omega))
      (const.mono (by omega) (by omega)) str
  exact {
    literals := c.literals
    signLiterals := c.signLiterals
    headerLiterals := c.headerLiterals
    before := {
      toLibsBefore := c.before.mono (by omega) (by omega)
      jarg := arg
      jstr := fun o b => (str o b).mono (by omega) (by omega)
      build_host := fun bucket region endpoint z1 z3 l1 l3 hend =>
        (build_host_correct ext w (by omega) c.sign c.helperLiterals bucket region endpoint z1 z3 l1 l3 hend).mono (by omega) (by omega) }
    sign := c.sign.mono (by omega) (by omega)
    headers := { toLibsHeaders := c.headers.mono (by omega) (by omega), jthrow := const.mono (by omega) (by omega) }
    url := c.url.mono (by omega) (by omega)
    after := {
      toLibsAfter := c.after.mono (by omega) (by omega)
      jthrow_const := const.mono (by omega) (by omega)
      jthrow_msg := by
        intro msg hl h0
        obtain ⟨a, b, rfl⟩ := msg_split h0
        refine FnAt.mono (d := e + 0x20) (by omega) (by omega) ?_
        intro t ra P R hP hc
        refine throw (Eq (((a ++ [0]) ++ b).At t.regs.rsi.toBitVec)) a t ra P R ⟨.inr ⟨?_, ?_⟩, hP⟩ hc
        · rw [List.length_append] at hl; omega
        · rintro m rfl
          have := (congrFun (Mem.At_append_sep (a ++ [0]) b t.regs.rsi.toBitVec (by rw [List.length_append] at hl; omega)) _).mp rfl
          exact sep_mono (fun _ h => h) (fun _ _ => trivial) this } }

/-- **The compiled `readRange`, with our compiled signing code and helpers, returns the bytes
    that were asked for.** `readRange_compiled_exact` says what that means. `Pooled.lean` proves
    what is still assumed here of our own code. -/
theorem readRange_helped_exact (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers ext))] (w : World) (j : Jni) {e : Nat} (he : e ≤ 2 ^ 29)
    {Tm : List UInt8 → List UInt8 → Prop}
    {region : List UInt8} {serve : Service} (s3 : S3Contract region serve) (st : S3State)
    (callees : HelpedCallees ext w j e Tm serve st)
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
    (hcall : SysV.Call (e + 0x70 + 0xffa0) ((Jvm w env false ⋆ (w.Pool ⋆ (Eq (data.At buf) ⋆ (Word jr (t.regs.rsp.toBitVec + 8#64) ⋆ Word je (t.regs.rsp.toBitVec + 16#64))))) ⋆ (w.lib ⋆ F)) ra t) :
    Runs (Headers (Helpers ext)) t (entry (Headers (Helpers ext)) "readRangeNative") fun s => s.pc = ra ∧
      ∃ (thrown : Bool) (data' : List UInt8), data'.length = data.length ∧
        (thrown = false → ∃ bs, st.objects bucket key = some bs ∧
          (∃ rest, data' = (bs.drop position).take data.length ++ rest) ∧
          (s.data.regs.rax.toBitVec.setWidth 32).toInt = ((bs.drop position).take data.length).length) ∧
        (thrown = true → ReadFails w serve st (SignedGet w) (fun bucket key region => ¬ Signable w bucket key region) bucket key region position data.length buf) ∧
        SysV.Ret (e + 0x70 + 0xffa0) ((Jvm w env thrown ⋆ (w.Pool ⋆ (Eq (data'.At buf) ⋆ (Word jr (t.regs.rsp.toBitVec + 8#64) ⋆ Word je (t.regs.rsp.toBitVec + 16#64))))) ⋆ (w.lib ⋆ F)) ra t s.data :=
  readRange_signed_exact (Helpers ext) w (by omega) s3 st (callees.signed (by omega)) bucket key endpoint position data
    hbucket hregion hkey hkeylen hbucketlen hregionlen hendpoint hposition hend hlen31
    t ra env jbucket jkey dst jr je buf cap F hstack a1 a2 a3 a4 a5 j1 j2 j3 j4 jb hcap hcall

end LeanS3Kraken.Refinement
