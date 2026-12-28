module

/-
`writeNative_correct`: the compiled `writeNative`, with our compiled signing code and
helpers, stores the bytes it was given.
-/
import Kraken.SeparationTactics
import Kraken.Tactics
import Kraken.X64.Parser
import Kraken.X64.Sep
import Std.Tactic.BVDecide
public import LeanS3Kraken.Refinement.Put.Sign
public import LeanS3Kraken.Refinement.HelpedRead

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Parser Kraken.X64.Stack Kraken.X64.SysV Std.ExtHashMap

@[expose] public section

namespace LeanS3Kraken.Refinement

open LeanS3Kraken.Spec LeanS3Kraken.Implementation LeanS3Kraken.Assumptions

theorem put_frame (e : Nat) (S : BitVec 64) (he : e ≤ 2 ^ 32) : Reserve (e + 0x290) (S + 0x268#64) =
    Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 8 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xb8#64) ⋆ (Owned 256 (S + 0xc0#64) ⋆ (Owned 8 (S + 0x1c0#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (Owned 8 (S + 0x1d0#64) ⋆ (Owned 8 (S + 0x1d8#64) ⋆ (Owned 65 (S + 0x1e0#64) ⋆ (Owned 23 (S + 0x221#64) ⋆ (Owned 8 (S + 0x238#64) ⋆ (Owned 8 (S + 0x240#64) ⋆ (Owned 8 (S + 0x248#64) ⋆ (Owned 8 (S + 0x250#64) ⋆ (Owned 8 (S + 0x258#64) ⋆ (Owned 8 (S + 0x260#64)))))))))))))))))))))))) := by
  have a0 : S + 0x268#64 - BitVec.ofNat 64 (e + 0x290) = S - 8#64 - BitVec.ofNat 64 (e + 32) := by
    rw [BitVec.ofNat_add, BitVec.ofNat_add]; bv_omega
  have a1 : S - 8#64 - BitVec.ofNat 64 (e + 32) + BitVec.ofNat 64 (e + 32) = S - 8#64 := BitVec.sub_add_cancel _ _
  have a2 : S - 8#64 + BitVec.ofNat 64 8 = S := BitVec.sub_add_cancel _ _
  have b (x n y : Nat) (h : x + n = y) : S + BitVec.ofNat 64 x + BitVec.ofNat 64 n = S + BitVec.ofNat 64 y := by
    subst h; rw [BitVec.add_assoc, BitVec.ofNat_add]
  show Owned (e + 0x290) _ = _
  rw [a0, show e + 0x290 = (e + 32) + 0x270 from by omega, Owned.split (e + 32) 0x270 _ (by omega), a1,
    show Owned 0x270 (S - 8#64) = Owned (8 + (8 + (8 + (8 + (8 + (8 + (8 + (128 + (8 + (8 + (256 + (8 + (8 + (8 + (8 + (65 + (23 + (8 + (8 + (8 + (8 + (8 + (8))))))))))))))))))))))) (S - 8#64) from rfl,
    Owned.split 8 _ _ (by omega), a2, Owned.split 8 _ _ (by omega), Owned.split 8 _ _ (by omega), b 8 8 16 rfl, Owned.split 8 _ _ (by omega), b 16 8 24 rfl, Owned.split 8 _ _ (by omega), b 24 8 32 rfl, Owned.split 8 _ _ (by omega), b 32 8 40 rfl, Owned.split 8 _ _ (by omega), b 40 8 48 rfl, Owned.split 128 _ _ (by omega), b 48 128 176 rfl, Owned.split 8 _ _ (by omega), b 176 8 184 rfl, Owned.split 8 _ _ (by omega), b 184 8 192 rfl, Owned.split 256 _ _ (by omega), b 192 256 448 rfl, Owned.split 8 _ _ (by omega), b 448 8 456 rfl, Owned.split 8 _ _ (by omega), b 456 8 464 rfl, Owned.split 8 _ _ (by omega), b 464 8 472 rfl, Owned.split 8 _ _ (by omega), b 472 8 480 rfl, Owned.split 65 _ _ (by omega), b 480 65 545 rfl, Owned.split 23 _ _ (by omega), b 545 23 568 rfl, Owned.split 8 _ _ (by omega), b 568 8 576 rfl, Owned.split 8 _ _ (by omega), b 576 8 584 rfl, Owned.split 8 _ _ (by omega), b 584 8 592 rfl, Owned.split 8 _ _ (by omega), b 592 8 600 rfl, Owned.split 8 _ _ (by omega), b 600 8 608 rfl]
  simp only [Reserve]
  ac_rfl

set_option maxRecDepth 8000 in
/-- The whole of `writeNative`. -/
theorem put_body (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put ext)))] {w : World} {e : Nat}
    {serve : Service} {st : S3State} {Sent : HttpRequest → Prop}
    (hthrow : FnAt (Headers (Helpers (Put ext))) w.lib (e + 32) (pcAt (Headers (Helpers (Put ext))) 787)
      (fun t P => (∃ msg, w.Lit t.regs.rsi.toBitVec msg) ∧ P = Jvm w t.regs.rdi.toBitVec false)
      (fun t _ Q => Q = Jvm w t.regs.rdi.toBitVec true))
    (hthrowm : ∀ msg : List UInt8, msg.length = 128 → 0 ∈ msg → FnAt (Headers (Helpers (Put ext))) w.lib (e + 32) (pcAt (Headers (Helpers (Put ext))) 787)
      (fun t P => P = Jvm w t.regs.rdi.toBitVec false ⋆ Eq (msg.At t.regs.rsi.toBitVec))
      (fun t _ Q => Q = Jvm w t.regs.rdi.toBitVec true ⋆ Eq (msg.At t.regs.rsi.toBitVec)))
    (before : LibsBefore w (Headers (Helpers (Put ext))) (e + 32) serve st) (out : LibsAfter w (Headers (Helpers (Put ext))) (e + 32)) (put : LibsPut w (Headers (Helpers (Put ext))) (e + 32) serve st Sent)
    (lits : PutLiterals w ext) (hsign : SignsPut w ext (e + 16)) (no_lines : w.Slist 0#64 [] = emp) (he : e ≤ 2 ^ 32)
    (harg : ∀ o b, FnAt (Headers (Helpers (Put ext))) w.lib (e + 32) (pcAt (Headers (Helpers (Put ext))) 870)
      (fun t P => w.JStr t.regs.rsi.toBitVec o ∧ P = Jvm w t.regs.rdi.toBitVec b)
      (fun t s Q => ∃ v b', (b' = false → b = false ∧ v = o) ∧ (b' = true → b = true ∨ w.Fails ∨ (o = none ∧ True)) ∧
        Q = OStr w s.regs.rax.toBitVec v ⋆ Jvm w t.regs.rdi.toBitVec b'))
    (hstr : ∀ o b, FnAt (Headers (Helpers (Put ext))) w.lib (e + 32) (pcAt (Headers (Helpers (Put ext))) 808)
      (fun t P => w.JStr t.regs.rsi.toBitVec o ∧ P = Jvm w t.regs.rdi.toBitVec b)
      (fun t s Q => ∃ v b', (b' = false → b = false ∧ v = o) ∧ (b' = true → b = true ∨ w.Fails ∨ (o = none ∧ False)) ∧
        Q = OStr w s.regs.rax.toBitVec v ⋆ Jvm w t.regs.rdi.toBitVec b'))
    (hsha : ∀ (M : Mem 64 → Prop) (msg : List UInt8), msg.length < 2 ^ 32 → FnAt (Headers (Helpers (Put ext))) w.lib (e + 32) (entry (Headers (Helpers (Put ext))) "Hacl_Hash_SHA2_hash_256")
      (fun t P => Holds M t.regs.rsi.toBitVec msg ∧ t.regs.rdx.toBitVec.setWidth 32 = .ofNat 32 msg.length ∧ P = Owned 32 t.regs.rdi.toBitVec ⋆ M)
      (fun t _ Q => Q = Eq ((Spec.sha256 msg).At t.regs.rdi.toBitVec) ⋆ M))
    (hurl : ∀ bucket key region endpoint, 0 ∉ bucket → 0 ∉ key → 0 ∉ region → key.length < 2 ^ 32 → (endpoint = none ∨ endpoint = some []) →
      FnAt (Headers (Helpers (Put ext))) w.lib (e + 32) (pcAt (Headers (Helpers (Put ext))) 186)
        (fun t P => P = MStr w t.regs.rdi.toBitVec bucket ⋆ (MStr w t.regs.rsi.toBitVec key ⋆
          (MStr w t.regs.rdx.toBitVec region ⋆ OStr w t.regs.rcx.toBitVec endpoint)))
        (fun t s Q => ∃ url, ((url = none ∧ (w.Fails ∨ 0x1fff ≤ (encodeBytes key).length)) ∨ url = some (objectUrl bucket key region)) ∧
          Q = OStr w s.regs.rax.toBitVec url ⋆ (MStr w t.regs.rdi.toBitVec bucket ⋆ (MStr w t.regs.rsi.toBitVec key ⋆
            (MStr w t.regs.rdx.toBitVec region ⋆ OStr w t.regs.rcx.toBitVec endpoint)))))
    (t t0 : MachineData) (S E jb jk jd jr je buf cap : BitVec 64) (ra : Int64) (post : MachineState → Prop)
    (endpoint : Option (List UInt8)) (bucket key region data : List UInt8)
    (hstack : 0x3770 ≤ S.toNat) (hcap : buf ≠ 0#64 → cap = .ofNat 64 data.length) (hlen31 : data.length < 2 ^ 31)
    (z1 : 0 ∉ bucket) (z2 : 0 ∉ key) (z3 : 0 ∉ region) (l1 : bucket.length < 2 ^ 32) (l2 : key.length < 2 ^ 32) (l3 : region.length < 2 ^ 32)
    (hend : endpoint = none ∨ endpoint = some [])
    (hhost : FnAt (Headers (Helpers (Put ext))) w.lib (e + 32) (pcAt (Headers (Helpers (Put ext))) 895)
      (fun t P => t.regs.rsi.toBitVec = 256#64 ∧ P = Owned 256 t.regs.rdi.toBitVec ⋆ (MStr w t.regs.rdx.toBitVec bucket ⋆
        (MStr w t.regs.rcx.toBitVec region ⋆ OStr w t.regs.r8.toBitVec endpoint)))
      (fun t _ Q => ∃ host : List UInt8, host.length = 256 ∧ 0 ∈ host ∧ Q = Eq (host.At t.regs.rdi.toBitVec) ⋆
        (MStr w t.regs.rdx.toBitVec bucket ⋆ (MStr w t.regs.rcx.toBitVec region ⋆ OStr w t.regs.r8.toBitVec endpoint))))
    (a1 : t.regs.rdi.toBitVec = E) (a2 : t.regs.rdx.toBitVec = jb) (a3 : t.regs.rcx.toBitVec = jk) (a4 : t.regs.r8.toBitVec = jd) (a5 : t.regs.r9.toBitVec = jr)
    (j1 : w.JStr jb (some bucket)) (j2 : w.JStr jk (some key)) (j3 : w.JStr jr (some region)) (j4 : w.JStr je endpoint) (hbuf : w.JBuf jd buf cap)
    (Good Bad : Prop)
    (hgood : ∀ u lines (s : BitVec 64), u = objectUrl bucket key region →
      SignedPut w bucket key region data lines →
      (∀ req, curlUpload u lines data = some req → Sent req ∧ s.toNat = (serve st req).1.status) →
      s = 200#64 ∨ s = 204#64 → Good)
    (hstatus : ∀ u lines (s : BitVec 64), u = objectUrl bucket key region → SignedPut w bucket key region data lines →
      (∀ req, curlUpload u lines data = some req → Sent req ∧ s.toNat = (serve st req).1.status) →
      ¬ (s = 200#64 ∨ s = 204#64) → Bad)
    (hreqs : ∀ u lines, u = objectUrl bucket key region → ∃ req, curlUpload u lines data = some req)
    (hbufn : buf = 0#64 → Bad) (hfails : w.Fails → Bad) (hrefuse : ¬ Signable w bucket key region → Bad) (F : Mem 64 → Prop)
    (hal : S.toNat % 16 = 0) (hs : t.regs.rsp.toBitVec = S + 0x268#64) (hdf : t.df = false) (hcs : CS t t0.regs.rbx.toBitVec t0.regs.rbp.toBitVec t0.regs.r12.toBitVec t0.regs.r13.toBitVec t0.regs.r14.toBitVec t0.regs.r15.toBitVec)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 8 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xb8#64) ⋆ (Owned 256 (S + 0xc0#64) ⋆ (Owned 8 (S + 0x1c0#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (Owned 8 (S + 0x1d0#64) ⋆ (Owned 8 (S + 0x1d8#64) ⋆ (Owned 65 (S + 0x1e0#64) ⋆ (Owned 23 (S + 0x221#64) ⋆ (Owned 8 (S + 0x238#64) ⋆ (Owned 8 (S + 0x240#64) ⋆ (Owned 8 (S + 0x248#64) ⋆ (Owned 8 (S + 0x250#64) ⋆ (Owned 8 (S + 0x258#64) ⋆ (Owned 8 (S + 0x260#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (Word je (S + 0x270#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ (Jvm w E false ⋆ (w.lib ⋆ (F)))))))))))))))))))))))))))))))
    (hk : ∀ (s : MachineData) (thrown : Bool), CS s t0.regs.rbx.toBitVec t0.regs.rbp.toBitVec t0.regs.r12.toBitVec t0.regs.r13.toBitVec t0.regs.r14.toBitVec t0.regs.r15.toBitVec → s.df = false → s.regs.rsp.toBitVec = S + 0x270#64 → (thrown = false → Good) → (thrown = true → Bad) →
      (s.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 8 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xb8#64) ⋆ (Owned 256 (S + 0xc0#64) ⋆ (Owned 8 (S + 0x1c0#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (Owned 8 (S + 0x1d0#64) ⋆ (Owned 8 (S + 0x1d8#64) ⋆ (Owned 65 (S + 0x1e0#64) ⋆ (Owned 23 (S + 0x221#64) ⋆ (Owned 8 (S + 0x238#64) ⋆ (Owned 8 (S + 0x240#64) ⋆ (Owned 8 (S + 0x248#64) ⋆ (Owned 8 (S + 0x250#64) ⋆ (Owned 8 (S + 0x258#64) ⋆ (Owned 8 (S + 0x260#64) ⋆ (Owned 8 (S + 0x268#64) ⋆ (Word je (S + 0x270#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ (Jvm w E thrown ⋆ (w.lib ⋆ (F))))))))))))))))))))))))))))))) → post ⟨s, ra⟩) :
    Runs (Headers (Helpers (Put ext))) t (pcAt (Headers (Helpers (Put ext))) 935) post := by
  refine pt_935 ext t S t0.regs.rbx.toBitVec t0.regs.rbp.toBitVec t0.regs.r12.toBitVec t0.regs.r13.toBitVec t0.regs.r14.toBitVec t0.regs.r15.toBitVec (Reserve (e + 32) (S - 8#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 8 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xb8#64) ⋆ (Owned 256 (S + 0xc0#64) ⋆ (Owned 8 (S + 0x1c0#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (Owned 8 (S + 0x1d0#64) ⋆ (Owned 8 (S + 0x1d8#64) ⋆ (Owned 65 (S + 0x1e0#64) ⋆ (Owned 23 (S + 0x221#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (Word je (S + 0x270#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ (Jvm w E false ⋆ (w.lib ⋆ (F)))))))))))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t1 hcs hdu hs a1rax a1rdi a1rsi a1rdx a1rcx a1r8 a1r9 hm
  replace hdf := hdu.trans hdf
  rw [a1] at a1rdi
  rw [a2] at a1rsi
  rw [a2] at a1rdx
  rw [a3] at a1rcx
  rw [a4] at a1r8
  rw [a5] at a1r9
  rw [a1] at hcs
  rw [a5] at hcs
  rw [a3] at hcs
  rw [a4] at hcs
  replace hm := mem_perm (Q := Word ((pcAt (Headers (Helpers (Put ext))) 949).toBitVec) (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ ((Jvm w E false) ⋆ (w.lib ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 8 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xb8#64) ⋆ (Owned 256 (S + 0xc0#64) ⋆ (Owned 8 (S + 0x1c0#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (Owned 8 (S + 0x1d0#64) ⋆ (Owned 8 (S + 0x1d8#64) ⋆ (Owned 65 (S + 0x1e0#64) ⋆ (Owned 23 (S + 0x221#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (Word je (S + 0x270#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ (F))))))))))))))))))))))))))))))) hm (by ac_rfl)
  refine call_at (P := Jvm w E false) (R := Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 8 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xb8#64) ⋆ (Owned 256 (S + 0xc0#64) ⋆ (Owned 8 (S + 0x1c0#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (Owned 8 (S + 0x1d0#64) ⋆ (Owned 8 (S + 0x1d8#64) ⋆ (Owned 65 (S + 0x1e0#64) ⋆ (Owned 23 (S + 0x221#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (Word je (S + 0x270#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ (F))))))))))))))))))))))))))) (harg (some bucket) false) S (S - 8#64) rfl hal hs hdf (⟨by rw [a1rsi]; exact j1, by rw [a1rdi]⟩) hm ?_
  intro t2 Q hQ hsv hdf hs hm
  replace hcs := hcs.saved hsv
  clear hsv
  obtain ⟨v1, b1, g1, f1, hQ⟩ := hQ
  rw [a1rdi] at hQ
  obtain ⟨p1, hp1⟩ : ∃ p, t2.regs.rax.toBitVec = p := ⟨_, rfl⟩
  rw [hp1] at hQ
  rw [hQ] at hm
  replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 8 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xb8#64) ⋆ (Owned 256 (S + 0xc0#64) ⋆ (Owned 8 (S + 0x1c0#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (Owned 8 (S + 0x1d0#64) ⋆ (Owned 8 (S + 0x1d8#64) ⋆ (Owned 65 (S + 0x1e0#64) ⋆ (Owned 23 (S + 0x221#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (Word je (S + 0x270#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ (F ⋆ (OStr w p1 v1 ⋆ (Jvm w E b1)))))))))))))))))))))))))))))))) hm (by ac_rfl)
  refine pt_949 ext t2 S E jr t0.regs.r12.toBitVec jk t0.regs.r14.toBitVec jd (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 8 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xb8#64) ⋆ (Owned 256 (S + 0xc0#64) ⋆ (Owned 8 (S + 0x1c0#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (Owned 8 (S + 0x1d0#64) ⋆ (Owned 8 (S + 0x1d8#64) ⋆ (Owned 65 (S + 0x1e0#64) ⋆ (Owned 23 (S + 0x221#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (Word je (S + 0x270#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ (F ⋆ (OStr w p1 v1 ⋆ (Jvm w E b1))))))))))))))))))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t3 hcs hdu hs a3rax a3rdi a3rsi a3rdx a3rcx a3r8 a3r9 hm
  replace hdf := hdu.trans hdf
  rw [hp1] at a3rax
  rw [hp1] at hcs
  replace hm := mem_perm (Q := Word ((pcAt (Headers (Helpers (Put ext))) 953).toBitVec) (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ ((Jvm w E b1) ⋆ (w.lib ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 8 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xb8#64) ⋆ (Owned 256 (S + 0xc0#64) ⋆ (Owned 8 (S + 0x1c0#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (Owned 8 (S + 0x1d0#64) ⋆ (Owned 8 (S + 0x1d8#64) ⋆ (Owned 65 (S + 0x1e0#64) ⋆ (Owned 23 (S + 0x221#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (Word je (S + 0x270#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ (F ⋆ (OStr w p1 v1)))))))))))))))))))))))))))))))) hm (by ac_rfl)
  refine call_at (P := Jvm w E b1) (R := Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 8 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xb8#64) ⋆ (Owned 256 (S + 0xc0#64) ⋆ (Owned 8 (S + 0x1c0#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (Owned 8 (S + 0x1d0#64) ⋆ (Owned 8 (S + 0x1d8#64) ⋆ (Owned 65 (S + 0x1e0#64) ⋆ (Owned 23 (S + 0x221#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (Word je (S + 0x270#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ (F ⋆ (OStr w p1 v1)))))))))))))))))))))))))))) (harg (some key) b1) S (S - 8#64) rfl hal hs hdf (⟨by rw [a3rsi]; exact j2, by rw [a3rdi]⟩) hm ?_
  intro t4 Q hQ hsv hdf hs hm
  replace hcs := hcs.saved hsv
  clear hsv
  obtain ⟨v2, b2, g2, f2, hQ⟩ := hQ
  rw [a3rdi] at hQ
  obtain ⟨p2, hp2⟩ : ∃ p, t4.regs.rax.toBitVec = p := ⟨_, rfl⟩
  rw [hp2] at hQ
  rw [hQ] at hm
  replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 8 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xb8#64) ⋆ (Owned 256 (S + 0xc0#64) ⋆ (Owned 8 (S + 0x1c0#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (Owned 8 (S + 0x1d0#64) ⋆ (Owned 8 (S + 0x1d8#64) ⋆ (Owned 65 (S + 0x1e0#64) ⋆ (Owned 23 (S + 0x221#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (Word je (S + 0x270#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ (F ⋆ (OStr w p1 v1 ⋆ (OStr w p2 v2 ⋆ (Jvm w E b2))))))))))))))))))))))))))))))))) hm (by ac_rfl)
  refine pt_953 ext t4 S E jr p1 jk t0.regs.r14.toBitVec jd (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 8 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xb8#64) ⋆ (Owned 256 (S + 0xc0#64) ⋆ (Owned 8 (S + 0x1c0#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (Owned 8 (S + 0x1d0#64) ⋆ (Owned 8 (S + 0x1d8#64) ⋆ (Owned 65 (S + 0x1e0#64) ⋆ (Owned 23 (S + 0x221#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (Word je (S + 0x270#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ (F ⋆ (OStr w p1 v1 ⋆ (OStr w p2 v2 ⋆ (Jvm w E b2)))))))))))))))))))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t5 hcs hdu hs a5rax a5rdi a5rsi a5rdx a5rcx a5r8 a5r9 hm
  replace hdf := hdu.trans hdf
  rw [hp2] at a5rax
  rw [hp2] at hcs
  replace hm := mem_perm (Q := Word ((pcAt (Headers (Helpers (Put ext))) 957).toBitVec) (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ ((Jvm w E b2) ⋆ (w.lib ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 8 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xb8#64) ⋆ (Owned 256 (S + 0xc0#64) ⋆ (Owned 8 (S + 0x1c0#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (Owned 8 (S + 0x1d0#64) ⋆ (Owned 8 (S + 0x1d8#64) ⋆ (Owned 65 (S + 0x1e0#64) ⋆ (Owned 23 (S + 0x221#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (Word je (S + 0x270#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ (F ⋆ (OStr w p1 v1 ⋆ (OStr w p2 v2))))))))))))))))))))))))))))))))) hm (by ac_rfl)
  refine call_at (P := Jvm w E b2) (R := Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 8 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xb8#64) ⋆ (Owned 256 (S + 0xc0#64) ⋆ (Owned 8 (S + 0x1c0#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (Owned 8 (S + 0x1d0#64) ⋆ (Owned 8 (S + 0x1d8#64) ⋆ (Owned 65 (S + 0x1e0#64) ⋆ (Owned 23 (S + 0x221#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (Word je (S + 0x270#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ (F ⋆ (OStr w p1 v1 ⋆ (OStr w p2 v2))))))))))))))))))))))))))))) (harg (some region) b2) S (S - 8#64) rfl hal hs hdf (⟨by rw [a5rsi]; exact j3, by rw [a5rdi]⟩) hm ?_
  intro t6 Q hQ hsv hdf hs hm
  replace hcs := hcs.saved hsv
  clear hsv
  obtain ⟨v3, b3, g3, f3, hQ⟩ := hQ
  rw [a5rdi] at hQ
  obtain ⟨p3, hp3⟩ : ∃ p, t6.regs.rax.toBitVec = p := ⟨_, rfl⟩
  rw [hp3] at hQ
  rw [hQ] at hm
  replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 8 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xb8#64) ⋆ (Owned 256 (S + 0xc0#64) ⋆ (Owned 8 (S + 0x1c0#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (Owned 8 (S + 0x1d0#64) ⋆ (Owned 8 (S + 0x1d8#64) ⋆ (Owned 65 (S + 0x1e0#64) ⋆ (Owned 23 (S + 0x221#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (Word je (S + 0x270#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ (F ⋆ (OStr w p1 v1 ⋆ (OStr w p2 v2 ⋆ (OStr w p3 v3 ⋆ (Jvm w E b3)))))))))))))))))))))))))))))))))) hm (by ac_rfl)
  refine pt_957 ext t6 S E jr p1 p2 t0.regs.r14.toBitVec jd je (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 8 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xb8#64) ⋆ (Owned 256 (S + 0xc0#64) ⋆ (Owned 8 (S + 0x1c0#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (Owned 8 (S + 0x1d0#64) ⋆ (Owned 8 (S + 0x1d8#64) ⋆ (Owned 65 (S + 0x1e0#64) ⋆ (Owned 23 (S + 0x221#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ (F ⋆ (OStr w p1 v1 ⋆ (OStr w p2 v2 ⋆ (OStr w p3 v3 ⋆ (Jvm w E b3)))))))))))))))))))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t7 hcs hdu hs a7rax a7rdi a7rsi a7rdx a7rcx a7r8 a7r9 hm
  replace hdf := hdu.trans hdf
  rw [hp3] at a7rax
  rw [hp3] at hcs
  replace hm := mem_perm (Q := Word ((pcAt (Headers (Helpers (Put ext))) 961).toBitVec) (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ ((Jvm w E b3) ⋆ (w.lib ⋆ (Word je (S + 0x270#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 8 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xb8#64) ⋆ (Owned 256 (S + 0xc0#64) ⋆ (Owned 8 (S + 0x1c0#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (Owned 8 (S + 0x1d0#64) ⋆ (Owned 8 (S + 0x1d8#64) ⋆ (Owned 65 (S + 0x1e0#64) ⋆ (Owned 23 (S + 0x221#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ (F ⋆ (OStr w p1 v1 ⋆ (OStr w p2 v2 ⋆ (OStr w p3 v3)))))))))))))))))))))))))))))))))) hm (by ac_rfl)
  refine call_at (P := Jvm w E b3) (R := Word je (S + 0x270#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 8 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xb8#64) ⋆ (Owned 256 (S + 0xc0#64) ⋆ (Owned 8 (S + 0x1c0#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (Owned 8 (S + 0x1d0#64) ⋆ (Owned 8 (S + 0x1d8#64) ⋆ (Owned 65 (S + 0x1e0#64) ⋆ (Owned 23 (S + 0x221#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ (F ⋆ (OStr w p1 v1 ⋆ (OStr w p2 v2 ⋆ (OStr w p3 v3)))))))))))))))))))))))))))))) (hstr endpoint b3) S (S - 8#64) rfl hal hs hdf (⟨by rw [a7rsi]; exact j4, by rw [a7rdi]⟩) hm ?_
  intro t8 Q hQ hsv hdf hs hm
  replace hcs := hcs.saved hsv
  clear hsv
  obtain ⟨v4, b4, g4, f4, hQ⟩ := hQ
  rw [a7rdi] at hQ
  obtain ⟨p4, hp4⟩ : ∃ p, t8.regs.rax.toBitVec = p := ⟨_, rfl⟩
  rw [hp4] at hQ
  rw [hQ] at hm
  replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Word je (S + 0x270#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 8 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xb8#64) ⋆ (Owned 256 (S + 0xc0#64) ⋆ (Owned 8 (S + 0x1c0#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (Owned 8 (S + 0x1d0#64) ⋆ (Owned 8 (S + 0x1d8#64) ⋆ (Owned 65 (S + 0x1e0#64) ⋆ (Owned 23 (S + 0x221#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ (F ⋆ (OStr w p1 v1 ⋆ (OStr w p2 v2 ⋆ (OStr w p3 v3 ⋆ (OStr w p4 v4 ⋆ (Jvm w E b4))))))))))))))))))))))))))))))))))) hm (by ac_rfl)
  replace hm := mem_perm (Q := Word w.jniTable E ⋆ (Word w.checkException (w.jniTable + 0x720#64) ⋆ (Word w.getAddress (w.jniTable + 0x730#64) ⋆ (Word w.getCapacity (w.jniTable + 0x738#64) ⋆ (w.JvmState E b4 ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Word je (S + 0x270#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 8 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xb8#64) ⋆ (Owned 256 (S + 0xc0#64) ⋆ (Owned 8 (S + 0x1c0#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (Owned 8 (S + 0x1d0#64) ⋆ (Owned 8 (S + 0x1d8#64) ⋆ (Owned 65 (S + 0x1e0#64) ⋆ (Owned 23 (S + 0x221#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ (F ⋆ (OStr w p1 v1 ⋆ (OStr w p2 v2 ⋆ (OStr w p3 v3 ⋆ (OStr w p4 v4))))))))))))))))))))))))))))))))))))))) hm (by rw [Jvm]; ac_rfl)
  refine pt_961 ext t8 S E p3 p1 p2 t0.regs.r14.toBitVec jd w.jniTable w.checkException (Word w.getAddress (w.jniTable + 0x730#64) ⋆ (Word w.getCapacity (w.jniTable + 0x738#64) ⋆ (w.JvmState E b4 ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Word je (S + 0x270#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 8 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xb8#64) ⋆ (Owned 256 (S + 0xc0#64) ⋆ (Owned 8 (S + 0x1c0#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (Owned 8 (S + 0x1d0#64) ⋆ (Owned 8 (S + 0x1d8#64) ⋆ (Owned 65 (S + 0x1e0#64) ⋆ (Owned 23 (S + 0x221#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ (F ⋆ (OStr w p1 v1 ⋆ (OStr w p2 v2 ⋆ (OStr w p3 v3 ⋆ (OStr w p4 v4)))))))))))))))))))))))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t9 hcs hdu hs a9rax a9rdi a9rsi a9rdx a9rcx a9r8 a9r9 hm
  replace hdf := hdu.trans hdf
  rw [hp4] at hcs
  replace hm := mem_perm (Q := Jvm w E b4 ⋆ (Word ((pcAt (Headers (Helpers (Put ext))) 965).toBitVec) (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Word je (S + 0x270#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 8 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xb8#64) ⋆ (Owned 256 (S + 0xc0#64) ⋆ (Owned 8 (S + 0x1c0#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (Owned 8 (S + 0x1d0#64) ⋆ (Owned 8 (S + 0x1d8#64) ⋆ (Owned 65 (S + 0x1e0#64) ⋆ (Owned 23 (S + 0x221#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ (F ⋆ (OStr w p1 v1 ⋆ (OStr w p2 v2 ⋆ (OStr w p3 v3 ⋆ (OStr w p4 v4))))))))))))))))))))))))))))))))))) hm (by rw [Jvm]; ac_rfl)
  replace hm := mem_perm (Q := Word ((pcAt (Headers (Helpers (Put ext))) 965).toBitVec) (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ ((Jvm w E b4) ⋆ (w.lib ⋆ (Word je (S + 0x270#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 8 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xb8#64) ⋆ (Owned 256 (S + 0xc0#64) ⋆ (Owned 8 (S + 0x1c0#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (Owned 8 (S + 0x1d0#64) ⋆ (Owned 8 (S + 0x1d8#64) ⋆ (Owned 65 (S + 0x1e0#64) ⋆ (Owned 23 (S + 0x221#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ (F ⋆ (OStr w p1 v1 ⋆ (OStr w p2 v2 ⋆ (OStr w p3 v3 ⋆ (OStr w p4 v4))))))))))))))))))))))))))))))))))) hm (by ac_rfl)
  refine call_at (P := Jvm w E b4) (R := Word je (S + 0x270#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 8 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xb8#64) ⋆ (Owned 256 (S + 0xc0#64) ⋆ (Owned 8 (S + 0x1c0#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (Owned 8 (S + 0x1d0#64) ⋆ (Owned 8 (S + 0x1d8#64) ⋆ (Owned 65 (S + 0x1e0#64) ⋆ (Owned 23 (S + 0x221#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ (F ⋆ (OStr w p1 v1 ⋆ (OStr w p2 v2 ⋆ (OStr w p3 v3 ⋆ (OStr w p4 v4))))))))))))))))))))))))))))))) (before.checkException b4) S (S - 8#64) rfl hal hs hdf (by rw [a9rdi]) hm ?_
  intro t10 Q hQ hsv hdf hs hm
  replace hcs := hcs.saved hsv
  clear hsv
  obtain ⟨hz, hQ⟩ := hQ
  rw [a9rdi] at hQ
  rw [hQ] at hm
  replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Word je (S + 0x270#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 8 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xb8#64) ⋆ (Owned 256 (S + 0xc0#64) ⋆ (Owned 8 (S + 0x1c0#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (Owned 8 (S + 0x1d0#64) ⋆ (Owned 8 (S + 0x1d8#64) ⋆ (Owned 65 (S + 0x1e0#64) ⋆ (Owned 23 (S + 0x221#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ (F ⋆ (OStr w p1 v1 ⋆ (OStr w p2 v2 ⋆ (OStr w p3 v3 ⋆ (OStr w p4 v4 ⋆ (Jvm w E b4))))))))))))))))))))))))))))))))))) hm (by ac_rfl)
  have hz2 := hz
  refine pt_965 ext t10 S E p3 p1 p2 p4 jd (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Word je (S + 0x270#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 8 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xb8#64) ⋆ (Owned 256 (S + 0xc0#64) ⋆ (Owned 8 (S + 0x1c0#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (Owned 8 (S + 0x1d0#64) ⋆ (Owned 8 (S + 0x1d8#64) ⋆ (Owned 65 (S + 0x1e0#64) ⋆ (Owned 23 (S + 0x221#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ (F ⋆ (OStr w p1 v1 ⋆ (OStr w p2 v2 ⋆ (OStr w p3 v3 ⋆ (OStr w p4 v4 ⋆ (Jvm w E b4)))))))))))))))))))))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t11 hcs hdu hs a11rax a11rdi a11rsi a11rdx a11rcx a11r8 a11r9 hm
  replace hdf := hdu.trans hdf
  split
  all_goals rename_i hc
  · skip
    obtain ⟨h3, e4⟩ := g4 (hz2.mp hc)
    rw [e4] at hm
    obtain ⟨h2, rfl⟩ := g3 h3
    obtain ⟨h1, rfl⟩ := g2 h2
    obtain ⟨_, rfl⟩ := g1 h1
    have h4 := hz2.mp hc
    subst h4
    replace hm : _ =⋆ Word 0x0#64 (S + 0x8#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Word je (S + 0x270#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 8 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xb8#64) ⋆ (Owned 256 (S + 0xc0#64) ⋆ (Owned 8 (S + 0x1c0#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (Owned 8 (S + 0x1d0#64) ⋆ (Owned 8 (S + 0x1d8#64) ⋆ (Owned 65 (S + 0x1e0#64) ⋆ (Owned 23 (S + 0x221#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ (F ⋆ (MStr w p1 bucket ⋆ (MStr w p2 key ⋆ (MStr w p3 region ⋆ (OStr w p4 endpoint ⋆ (Jvm w E false)))))))))))))))))))))))))))))))))) := hm
    refine pt_987 ext t11 S E p3 p1 p2 p4 jd (Word 0x0#64 (S + 0x8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Word je (S + 0x270#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 8 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xb8#64) ⋆ (Owned 256 (S + 0xc0#64) ⋆ (Owned 8 (S + 0x1c0#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (Owned 8 (S + 0x1d0#64) ⋆ (Owned 8 (S + 0x1d8#64) ⋆ (Owned 65 (S + 0x1e0#64) ⋆ (Owned 23 (S + 0x221#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ (F ⋆ (MStr w p1 bucket ⋆ (MStr w p2 key ⋆ (MStr w p3 region ⋆ (OStr w p4 endpoint ⋆ (Jvm w E false)))))))))))))))))))))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
    intro t12 hcs hdu hs a12rax a12rdi a12rsi a12rdx a12rcx a12r8 a12r9 hm
    replace hdf := hdu.trans hdf
    replace hm := mem_perm (Q := Word ((pcAt (Headers (Helpers (Put ext))) 993).toBitVec) (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ ((MStr w p1 bucket ⋆ (MStr w p2 key ⋆ (MStr w p3 region ⋆ (OStr w p4 endpoint)))) ⋆ (w.lib ⋆ (Word 0x0#64 (S + 0x8#64) ⋆ (Word je (S + 0x270#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 8 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xb8#64) ⋆ (Owned 256 (S + 0xc0#64) ⋆ (Owned 8 (S + 0x1c0#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (Owned 8 (S + 0x1d0#64) ⋆ (Owned 8 (S + 0x1d8#64) ⋆ (Owned 65 (S + 0x1e0#64) ⋆ (Owned 23 (S + 0x221#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ (F ⋆ (Jvm w E false)))))))))))))))))))))))))))))))) hm (by ac_rfl)
    refine call_at (P := MStr w p1 bucket ⋆ (MStr w p2 key ⋆ (MStr w p3 region ⋆ (OStr w p4 endpoint)))) (R := Word 0x0#64 (S + 0x8#64) ⋆ (Word je (S + 0x270#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 8 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xb8#64) ⋆ (Owned 256 (S + 0xc0#64) ⋆ (Owned 8 (S + 0x1c0#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (Owned 8 (S + 0x1d0#64) ⋆ (Owned 8 (S + 0x1d8#64) ⋆ (Owned 65 (S + 0x1e0#64) ⋆ (Owned 23 (S + 0x221#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ (F ⋆ (Jvm w E false)))))))))))))))))))))))))))) (hurl bucket key region endpoint z1 z2 z3 l2 hend) S (S - 8#64) rfl hal hs hdf (by rw [a12rdi, a12rsi, a12rdx, a12rcx]) hm ?_
    intro t13 Q hQ hsv hdf hs hm
    replace hcs := hcs.saved hsv
    clear hsv
    obtain ⟨url, hurl2, hQ⟩ := hQ
    rw [a12rdi, a12rsi, a12rdx, a12rcx] at hQ
    obtain ⟨pu, hpu⟩ : ∃ p, t13.regs.rax.toBitVec = p := ⟨_, rfl⟩
    rw [hpu] at hQ
    rw [hQ] at hm
    replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Word 0x0#64 (S + 0x8#64) ⋆ (Word je (S + 0x270#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 8 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xb8#64) ⋆ (Owned 256 (S + 0xc0#64) ⋆ (Owned 8 (S + 0x1c0#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (Owned 8 (S + 0x1d0#64) ⋆ (Owned 8 (S + 0x1d8#64) ⋆ (Owned 65 (S + 0x1e0#64) ⋆ (Owned 23 (S + 0x221#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ (F ⋆ (Jvm w E false ⋆ (OStr w pu url ⋆ (MStr w p1 bucket ⋆ (MStr w p2 key ⋆ (MStr w p3 region ⋆ (OStr w p4 endpoint)))))))))))))))))))))))))))))))))))) hm (by ac_rfl)
    replace hm := mem_perm (Q := Word w.jniTable E ⋆ (Word w.checkException (w.jniTable + 0x720#64) ⋆ (Word w.getAddress (w.jniTable + 0x730#64) ⋆ (Word w.getCapacity (w.jniTable + 0x738#64) ⋆ (w.JvmState E false ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Word 0x0#64 (S + 0x8#64) ⋆ (Word je (S + 0x270#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 8 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xb8#64) ⋆ (Owned 256 (S + 0xc0#64) ⋆ (Owned 8 (S + 0x1c0#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (Owned 8 (S + 0x1d0#64) ⋆ (Owned 8 (S + 0x1d8#64) ⋆ (Owned 65 (S + 0x1e0#64) ⋆ (Owned 23 (S + 0x221#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ (F ⋆ (OStr w pu url ⋆ (MStr w p1 bucket ⋆ (MStr w p2 key ⋆ (MStr w p3 region ⋆ (OStr w p4 endpoint)))))))))))))))))))))))))))))))))))))))) hm (by rw [Jvm]; ac_rfl)
    replace hm := Owned.intro (n := 8) (mem_perm (Q := Word 0x0#64 (S + 0x8#64) ⋆ (Word w.jniTable E ⋆ (Word w.checkException (w.jniTable + 0x720#64) ⋆ (Word w.getAddress (w.jniTable + 0x730#64) ⋆ (Word w.getCapacity (w.jniTable + 0x738#64) ⋆ (w.JvmState E false ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Word je (S + 0x270#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 8 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xb8#64) ⋆ (Owned 256 (S + 0xc0#64) ⋆ (Owned 8 (S + 0x1c0#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (Owned 8 (S + 0x1d0#64) ⋆ (Owned 8 (S + 0x1d8#64) ⋆ (Owned 65 (S + 0x1e0#64) ⋆ (Owned 23 (S + 0x221#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ (F ⋆ (OStr w pu url ⋆ (MStr w p1 bucket ⋆ (MStr w p2 key ⋆ (MStr w p3 region ⋆ (OStr w p4 endpoint)))))))))))))))))))))))))))))))))))))))) hm (by ac_rfl)) (Int.toBytes_length 8 _)
    refine pt_993 ext t13 S E p3 p1 p2 p4 jd w.jniTable w.getAddress (Word w.checkException (w.jniTable + 0x720#64) ⋆ (Word w.getCapacity (w.jniTable + 0x738#64) ⋆ (w.JvmState E false ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Word je (S + 0x270#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 8 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xb8#64) ⋆ (Owned 256 (S + 0xc0#64) ⋆ (Owned 8 (S + 0x1c0#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (Owned 8 (S + 0x1d0#64) ⋆ (Owned 8 (S + 0x1d8#64) ⋆ (Owned 65 (S + 0x1e0#64) ⋆ (Owned 23 (S + 0x221#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ (F ⋆ (OStr w pu url ⋆ (MStr w p1 bucket ⋆ (MStr w p2 key ⋆ (MStr w p3 region ⋆ (OStr w p4 endpoint))))))))))))))))))))))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
    intro t14 hcs hdu hs a14rax a14rdi a14rsi a14rdx a14rcx a14r8 a14r9 hm
    replace hdf := hdu.trans hdf
    rw [hpu] at hm
    replace hm := mem_perm (Q := Jvm w E false ⋆ (Word ((pcAt (Headers (Helpers (Put ext))) 999).toBitVec) (S - 8#64) ⋆ (Word jd (S + 0x10#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Word je (S + 0x270#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 8 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xb8#64) ⋆ (Owned 256 (S + 0xc0#64) ⋆ (Owned 8 (S + 0x1c0#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (Owned 8 (S + 0x1d0#64) ⋆ (Owned 8 (S + 0x1d8#64) ⋆ (Owned 65 (S + 0x1e0#64) ⋆ (Owned 23 (S + 0x221#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ (F ⋆ (OStr w pu url ⋆ (MStr w p1 bucket ⋆ (MStr w p2 key ⋆ (MStr w p3 region ⋆ (OStr w p4 endpoint)))))))))))))))))))))))))))))))))))) hm (by rw [Jvm]; ac_rfl)
    replace hm := mem_perm (Q := Word ((pcAt (Headers (Helpers (Put ext))) 999).toBitVec) (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ ((Jvm w E false) ⋆ (w.lib ⋆ (Word jd (S + 0x10#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Word je (S + 0x270#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 8 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xb8#64) ⋆ (Owned 256 (S + 0xc0#64) ⋆ (Owned 8 (S + 0x1c0#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (Owned 8 (S + 0x1d0#64) ⋆ (Owned 8 (S + 0x1d8#64) ⋆ (Owned 65 (S + 0x1e0#64) ⋆ (Owned 23 (S + 0x221#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ (F ⋆ (OStr w pu url ⋆ (MStr w p1 bucket ⋆ (MStr w p2 key ⋆ (MStr w p3 region ⋆ (OStr w p4 endpoint)))))))))))))))))))))))))))))))))))) hm (by ac_rfl)
    refine call_at (P := Jvm w E false) (R := Word jd (S + 0x10#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Word je (S + 0x270#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 8 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xb8#64) ⋆ (Owned 256 (S + 0xc0#64) ⋆ (Owned 8 (S + 0x1c0#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (Owned 8 (S + 0x1d0#64) ⋆ (Owned 8 (S + 0x1d8#64) ⋆ (Owned 65 (S + 0x1e0#64) ⋆ (Owned 23 (S + 0x221#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ (F ⋆ (OStr w pu url ⋆ (MStr w p1 bucket ⋆ (MStr w p2 key ⋆ (MStr w p3 region ⋆ (OStr w p4 endpoint)))))))))))))))))))))))))))))))) (before.getAddress buf cap) S (S - 8#64) rfl hal hs hdf (⟨by rw [a14rsi]; exact hbuf, by rw [a14rdi]⟩) hm ?_
    intro t15 Q hQ hsv hdf hs hm
    replace hcs := hcs.saved hsv
    clear hsv
    obtain ⟨hbp, hQ⟩ := hQ
    rw [a14rdi] at hQ
    rw [hQ] at hm
    replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Word jd (S + 0x10#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Word je (S + 0x270#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 8 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xb8#64) ⋆ (Owned 256 (S + 0xc0#64) ⋆ (Owned 8 (S + 0x1c0#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (Owned 8 (S + 0x1d0#64) ⋆ (Owned 8 (S + 0x1d8#64) ⋆ (Owned 65 (S + 0x1e0#64) ⋆ (Owned 23 (S + 0x221#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ (F ⋆ (OStr w pu url ⋆ (MStr w p1 bucket ⋆ (MStr w p2 key ⋆ (MStr w p3 region ⋆ (OStr w p4 endpoint ⋆ (Jvm w E false)))))))))))))))))))))))))))))))))))) hm (by ac_rfl)
    replace hm := mem_perm (Q := Word w.jniTable E ⋆ (Word w.checkException (w.jniTable + 0x720#64) ⋆ (Word w.getAddress (w.jniTable + 0x730#64) ⋆ (Word w.getCapacity (w.jniTable + 0x738#64) ⋆ (w.JvmState E false ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Word jd (S + 0x10#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Word je (S + 0x270#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 8 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xb8#64) ⋆ (Owned 256 (S + 0xc0#64) ⋆ (Owned 8 (S + 0x1c0#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (Owned 8 (S + 0x1d0#64) ⋆ (Owned 8 (S + 0x1d8#64) ⋆ (Owned 65 (S + 0x1e0#64) ⋆ (Owned 23 (S + 0x221#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ (F ⋆ (OStr w pu url ⋆ (MStr w p1 bucket ⋆ (MStr w p2 key ⋆ (MStr w p3 region ⋆ (OStr w p4 endpoint)))))))))))))))))))))))))))))))))))))))) hm (by rw [Jvm]; ac_rfl)
    refine pt_999 ext t15 S E p3 p1 p2 p4 jd w.jniTable jd w.getCapacity (Word w.checkException (w.jniTable + 0x720#64) ⋆ (Word w.getAddress (w.jniTable + 0x730#64) ⋆ (w.JvmState E false ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Word pu (S + 0x8#64) ⋆ (Word je (S + 0x270#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 8 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xb8#64) ⋆ (Owned 256 (S + 0xc0#64) ⋆ (Owned 8 (S + 0x1c0#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (Owned 8 (S + 0x1d0#64) ⋆ (Owned 8 (S + 0x1d8#64) ⋆ (Owned 65 (S + 0x1e0#64) ⋆ (Owned 23 (S + 0x221#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ (F ⋆ (OStr w pu url ⋆ (MStr w p1 bucket ⋆ (MStr w p2 key ⋆ (MStr w p3 region ⋆ (OStr w p4 endpoint)))))))))))))))))))))))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
    intro t16 hcs hdu hs a16rax a16rdi a16rsi a16rdx a16rcx a16r8 a16r9 hm
    replace hdf := hdu.trans hdf
    rw [hbp] at hcs
    replace hm := mem_perm (Q := Jvm w E false ⋆ (Word ((pcAt (Headers (Helpers (Put ext))) 1004).toBitVec) (S - 8#64) ⋆ (Word jd (S + 0x10#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Word pu (S + 0x8#64) ⋆ (Word je (S + 0x270#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 8 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xb8#64) ⋆ (Owned 256 (S + 0xc0#64) ⋆ (Owned 8 (S + 0x1c0#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (Owned 8 (S + 0x1d0#64) ⋆ (Owned 8 (S + 0x1d8#64) ⋆ (Owned 65 (S + 0x1e0#64) ⋆ (Owned 23 (S + 0x221#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ (F ⋆ (OStr w pu url ⋆ (MStr w p1 bucket ⋆ (MStr w p2 key ⋆ (MStr w p3 region ⋆ (OStr w p4 endpoint)))))))))))))))))))))))))))))))))))) hm (by rw [Jvm]; ac_rfl)
    replace hm := mem_perm (Q := Word ((pcAt (Headers (Helpers (Put ext))) 1004).toBitVec) (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ ((Jvm w E false) ⋆ (w.lib ⋆ (Word jd (S + 0x10#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Word je (S + 0x270#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 8 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xb8#64) ⋆ (Owned 256 (S + 0xc0#64) ⋆ (Owned 8 (S + 0x1c0#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (Owned 8 (S + 0x1d0#64) ⋆ (Owned 8 (S + 0x1d8#64) ⋆ (Owned 65 (S + 0x1e0#64) ⋆ (Owned 23 (S + 0x221#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ (F ⋆ (OStr w pu url ⋆ (MStr w p1 bucket ⋆ (MStr w p2 key ⋆ (MStr w p3 region ⋆ (OStr w p4 endpoint)))))))))))))))))))))))))))))))))))) hm (by ac_rfl)
    refine call_at (P := Jvm w E false) (R := Word jd (S + 0x10#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Word je (S + 0x270#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 8 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xb8#64) ⋆ (Owned 256 (S + 0xc0#64) ⋆ (Owned 8 (S + 0x1c0#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (Owned 8 (S + 0x1d0#64) ⋆ (Owned 8 (S + 0x1d8#64) ⋆ (Owned 65 (S + 0x1e0#64) ⋆ (Owned 23 (S + 0x221#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ (F ⋆ (OStr w pu url ⋆ (MStr w p1 bucket ⋆ (MStr w p2 key ⋆ (MStr w p3 region ⋆ (OStr w p4 endpoint)))))))))))))))))))))))))))))))) (before.getCapacity buf cap) S (S - 8#64) rfl hal hs hdf (⟨by rw [a16rsi]; exact hbuf, by rw [a16rdi]⟩) hm ?_
    intro t17 Q hQ hsv hdf hs hm
    replace hcs := hcs.saved hsv
    clear hsv
    obtain ⟨hcp, hQ⟩ := hQ
    rw [a16rdi] at hQ
    rw [hQ] at hm
    replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Word jd (S + 0x10#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Word je (S + 0x270#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 8 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xb8#64) ⋆ (Owned 256 (S + 0xc0#64) ⋆ (Owned 8 (S + 0x1c0#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (Owned 8 (S + 0x1d0#64) ⋆ (Owned 8 (S + 0x1d8#64) ⋆ (Owned 65 (S + 0x1e0#64) ⋆ (Owned 23 (S + 0x221#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ (F ⋆ (OStr w pu url ⋆ (MStr w p1 bucket ⋆ (MStr w p2 key ⋆ (MStr w p3 region ⋆ (OStr w p4 endpoint ⋆ (Jvm w E false)))))))))))))))))))))))))))))))))))) hm (by ac_rfl)
    replace hm := Owned.intro (n := 8) (mem_perm (Q := Word jd (S + 0x10#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Word pu (S + 0x8#64) ⋆ (Word je (S + 0x270#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 8 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xb8#64) ⋆ (Owned 256 (S + 0xc0#64) ⋆ (Owned 8 (S + 0x1c0#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (Owned 8 (S + 0x1d0#64) ⋆ (Owned 8 (S + 0x1d8#64) ⋆ (Owned 65 (S + 0x1e0#64) ⋆ (Owned 23 (S + 0x221#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ (F ⋆ (OStr w pu url ⋆ (MStr w p1 bucket ⋆ (MStr w p2 key ⋆ (MStr w p3 region ⋆ (OStr w p4 endpoint ⋆ (Jvm w E false)))))))))))))))))))))))))))))))))))) hm (by ac_rfl)) (Int.toBytes_length 8 _)
    refine pt_1004 ext t17 S E p3 p1 p2 p4 buf (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Word pu (S + 0x8#64) ⋆ (Word je (S + 0x270#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 8 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xb8#64) ⋆ (Owned 256 (S + 0xc0#64) ⋆ (Owned 8 (S + 0x1c0#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (Owned 8 (S + 0x1d0#64) ⋆ (Owned 8 (S + 0x1d8#64) ⋆ (Owned 65 (S + 0x1e0#64) ⋆ (Owned 23 (S + 0x221#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ (F ⋆ (OStr w pu url ⋆ (MStr w p1 bucket ⋆ (MStr w p2 key ⋆ (MStr w p3 region ⋆ (OStr w p4 endpoint ⋆ (Jvm w E false))))))))))))))))))))))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
    intro t18 hcs hdu hs a18rax a18rdi a18rsi a18rdx a18rcx a18r8 a18r9 hm
    replace hdf := hdu.trans hdf
    rw [hcp] at a18rax
    rw [hcp] at hm
    split
    all_goals rename_i hc
    · skip
      refine pt_1072 ext t18 _ ?_
      intro t19 hcg hdu hs2 a19rax a19rdi a19rdx a19rcx a19r8 a19r9 a19rsi hmu
      replace hdf := hdu.trans hdf
      replace hcs := hcg _ _ _ _ _ _ hcs
      rw [← hmu] at hm
      replace a19rax := (congrArg UInt64.toBitVec a19rax).trans a18rax
      replace hs := (congrArg UInt64.toBitVec hs2).trans hs
      refine pt_1074 ext t19 S E p3 p1 p2 p4 buf (Word cap (S + 0x10#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Word pu (S + 0x8#64) ⋆ (Word je (S + 0x270#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 8 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xb8#64) ⋆ (Owned 256 (S + 0xc0#64) ⋆ (Owned 8 (S + 0x1c0#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (Owned 8 (S + 0x1d0#64) ⋆ (Owned 8 (S + 0x1d8#64) ⋆ (Owned 65 (S + 0x1e0#64) ⋆ (Owned 23 (S + 0x221#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ (F ⋆ (OStr w pu url ⋆ (MStr w p1 bucket ⋆ (MStr w p2 key ⋆ (MStr w p3 region ⋆ (OStr w p4 endpoint ⋆ (Jvm w E false))))))))))))))))))))))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
      intro t20 hcs hdu hs a20rax a20rdi a20rsi a20rdx a20rcx a20r8 a20r9 hm
      replace hdf := hdu.trans hdf
      rw [a19rax] at a20rax
      rw [a19rsi] at a20rsi
      replace hm := mem_perm (Q := Word ((pcAt (Headers (Helpers (Put ext))) 1076).toBitVec) (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ ((Jvm w E false) ⋆ (w.lib ⋆ (Word cap (S + 0x10#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Word je (S + 0x270#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 8 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xb8#64) ⋆ (Owned 256 (S + 0xc0#64) ⋆ (Owned 8 (S + 0x1c0#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (Owned 8 (S + 0x1d0#64) ⋆ (Owned 8 (S + 0x1d8#64) ⋆ (Owned 65 (S + 0x1e0#64) ⋆ (Owned 23 (S + 0x221#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ (F ⋆ (OStr w pu url ⋆ (MStr w p1 bucket ⋆ (MStr w p2 key ⋆ (MStr w p3 region ⋆ (OStr w p4 endpoint)))))))))))))))))))))))))))))))))))) hm (by ac_rfl)
      refine call_at (P := Jvm w E false) (R := Word cap (S + 0x10#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Word je (S + 0x270#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 8 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xb8#64) ⋆ (Owned 256 (S + 0xc0#64) ⋆ (Owned 8 (S + 0x1c0#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (Owned 8 (S + 0x1d0#64) ⋆ (Owned 8 (S + 0x1d8#64) ⋆ (Owned 65 (S + 0x1e0#64) ⋆ (Owned 23 (S + 0x221#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ (F ⋆ (OStr w pu url ⋆ (MStr w p1 bucket ⋆ (MStr w p2 key ⋆ (MStr w p3 region ⋆ (OStr w p4 endpoint)))))))))))))))))))))))))))))))) (hthrow) S (S - 8#64) rfl hal hs hdf (⟨⟨_, by rw [a20rsi]; exact lits.buffer⟩, by rw [a20rdi]⟩) hm ?_
      intro t21 Q hQ hsv hdf hs hm
      replace hcs := hcs.saved hsv
      clear hsv
      rw [a20rdi] at hQ
      rw [hQ] at hm
      replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Word cap (S + 0x10#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Word je (S + 0x270#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 8 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xb8#64) ⋆ (Owned 256 (S + 0xc0#64) ⋆ (Owned 8 (S + 0x1c0#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (Owned 8 (S + 0x1d0#64) ⋆ (Owned 8 (S + 0x1d8#64) ⋆ (Owned 65 (S + 0x1e0#64) ⋆ (Owned 23 (S + 0x221#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ (F ⋆ (OStr w pu url ⋆ (MStr w p1 bucket ⋆ (MStr w p2 key ⋆ (MStr w p3 region ⋆ (OStr w p4 endpoint ⋆ (Jvm w E true)))))))))))))))))))))))))))))))))))) hm (by ac_rfl)
      refine pt_1076 ext t21 S E p3 p1 p2 p4 buf (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Word cap (S + 0x10#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Word je (S + 0x270#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 8 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xb8#64) ⋆ (Owned 256 (S + 0xc0#64) ⋆ (Owned 8 (S + 0x1c0#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (Owned 8 (S + 0x1d0#64) ⋆ (Owned 8 (S + 0x1d8#64) ⋆ (Owned 65 (S + 0x1e0#64) ⋆ (Owned 23 (S + 0x221#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ (F ⋆ (OStr w pu url ⋆ (MStr w p1 bucket ⋆ (MStr w p2 key ⋆ (MStr w p3 region ⋆ (OStr w p4 endpoint ⋆ (Jvm w E true)))))))))))))))))))))))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
      intro t22 hcs hdu hs a22rax a22rdi a22rsi a22rdx a22rcx a22r8 a22r9 hm
      replace hdf := hdu.trans hdf
      replace hm := mstr_block w (mem_perm (Q := MStr w p1 bucket ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Word cap (S + 0x10#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Word je (S + 0x270#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 8 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xb8#64) ⋆ (Owned 256 (S + 0xc0#64) ⋆ (Owned 8 (S + 0x1c0#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (Owned 8 (S + 0x1d0#64) ⋆ (Owned 8 (S + 0x1d8#64) ⋆ (Owned 65 (S + 0x1e0#64) ⋆ (Owned 23 (S + 0x221#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ (F ⋆ (OStr w pu url ⋆ (MStr w p2 key ⋆ (MStr w p3 region ⋆ (OStr w p4 endpoint ⋆ (Jvm w E true)))))))))))))))))))))))))))))))))))) hm (by ac_rfl))
      replace hm := mstr_block w (mem_perm (Q := MStr w p2 key ⋆ (Block w p1 ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Word cap (S + 0x10#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Word je (S + 0x270#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 8 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xb8#64) ⋆ (Owned 256 (S + 0xc0#64) ⋆ (Owned 8 (S + 0x1c0#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (Owned 8 (S + 0x1d0#64) ⋆ (Owned 8 (S + 0x1d8#64) ⋆ (Owned 65 (S + 0x1e0#64) ⋆ (Owned 23 (S + 0x221#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ (F ⋆ (OStr w pu url ⋆ (MStr w p3 region ⋆ (OStr w p4 endpoint ⋆ (Jvm w E true)))))))))))))))))))))))))))))))))))) hm (by ac_rfl))
      replace hm := mstr_block w (mem_perm (Q := MStr w p3 region ⋆ (Block w p2 ⋆ (Block w p1 ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Word cap (S + 0x10#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Word je (S + 0x270#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 8 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xb8#64) ⋆ (Owned 256 (S + 0xc0#64) ⋆ (Owned 8 (S + 0x1c0#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (Owned 8 (S + 0x1d0#64) ⋆ (Owned 8 (S + 0x1d8#64) ⋆ (Owned 65 (S + 0x1e0#64) ⋆ (Owned 23 (S + 0x221#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ (F ⋆ (OStr w pu url ⋆ (OStr w p4 endpoint ⋆ (Jvm w E true)))))))))))))))))))))))))))))))))))) hm (by ac_rfl))
      replace hm := ostr_block w (mem_perm (Q := OStr w p4 endpoint ⋆ (Block w p3 ⋆ (Block w p2 ⋆ (Block w p1 ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Word cap (S + 0x10#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Word je (S + 0x270#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 8 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xb8#64) ⋆ (Owned 256 (S + 0xc0#64) ⋆ (Owned 8 (S + 0x1c0#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (Owned 8 (S + 0x1d0#64) ⋆ (Owned 8 (S + 0x1d8#64) ⋆ (Owned 65 (S + 0x1e0#64) ⋆ (Owned 23 (S + 0x221#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ (F ⋆ (OStr w pu url ⋆ (Jvm w E true)))))))))))))))))))))))))))))))))))) hm (by ac_rfl))
      replace hm := ostr_block w (mem_perm (Q := OStr w pu url ⋆ (Block w p4 ⋆ (Block w p3 ⋆ (Block w p2 ⋆ (Block w p1 ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Word cap (S + 0x10#64) ⋆ (Word pu (S + 0x8#64) ⋆ (Word je (S + 0x270#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 8 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xb8#64) ⋆ (Owned 256 (S + 0xc0#64) ⋆ (Owned 8 (S + 0x1c0#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (Owned 8 (S + 0x1d0#64) ⋆ (Owned 8 (S + 0x1d8#64) ⋆ (Owned 65 (S + 0x1e0#64) ⋆ (Owned 23 (S + 0x221#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ (F ⋆ (Jvm w E true)))))))))))))))))))))))))))))))))))) hm (by ac_rfl))
      replace hm := Owned.intro (n := 8) (mem_perm (Q := Word cap (S + 0x10#64) ⋆ (Block w pu ⋆ (Block w p4 ⋆ (Block w p3 ⋆ (Block w p2 ⋆ (Block w p1 ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Word pu (S + 0x8#64) ⋆ (Word je (S + 0x270#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 8 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xb8#64) ⋆ (Owned 256 (S + 0xc0#64) ⋆ (Owned 8 (S + 0x1c0#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (Owned 8 (S + 0x1d0#64) ⋆ (Owned 8 (S + 0x1d8#64) ⋆ (Owned 65 (S + 0x1e0#64) ⋆ (Owned 23 (S + 0x221#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ (F ⋆ (Jvm w E true)))))))))))))))))))))))))))))))))))) hm (by ac_rfl)) (Int.toBytes_length 8 _)
      refine put_release ext out t22 t0 S E p3 p1 p2 p4 buf pu ra post (Owned 8 (S + 0x10#64) ⋆ (Word je (S + 0x270#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 8 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xb8#64) ⋆ (Owned 256 (S + 0xc0#64) ⋆ (Owned 8 (S + 0x1c0#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (Owned 8 (S + 0x1d0#64) ⋆ (Owned 8 (S + 0x1d8#64) ⋆ (Owned 65 (S + 0x1e0#64) ⋆ (Owned 23 (S + 0x221#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ (F ⋆ (Jvm w E true)))))))))))))))))))) hal hs hdf hcs (mem_perm hm (by ac_rfl)) ?_
      intro s h1 h2 h3 h4
      exact hk s true h1 h2 h3 (fun e => absurd e (by decide)) (fun _ => hbufn hc) (mem_perm h4 (by ac_rfl))
    · skip
      have hurl3 : ∀ u, url = some u → u = objectUrl bucket key region := fun u hu => by
        rcases hurl2 with ⟨h, -⟩ | h
        · rw [h] at hu; cases hu
        · rw [h] at hu; exact (Option.some.inj hu).symm
      exact put_hashed ext hthrow hthrowm before out put lits hsign no_lines he hsha t18 t0 S E p3 p1 p2 p4 pu ra post cap buf url endpoint bucket key region data
        hstack (hcap hc) hlen31 z1 z2 z3 l1 l2 l3 hhost Good Bad
        (fun u lines s hu => hgood u lines s (hurl3 u hu)) (fun u lines s hu => hstatus u lines s (hurl3 u hu))
        (fun u lines hu => hreqs u lines (hurl3 u hu))
        (fun hu => by
          rcases hurl2 with ⟨-, h | h⟩ | h
          · exact hfails h
          · exact hrefuse fun g => absurd g.key (Nat.not_lt.mpr h)
          · rw [h] at hu; cases hu) hfails hrefuse (Word je (S + 0x270#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0xb0#64) ⋆ (Owned 8 (S + 0x1d8#64) ⋆ (Owned 23 (S + 0x221#64) ⋆ (F))))))) hal hs hdf hcs (mem_perm hm (by ac_rfl))
        (fun s thrown h1 h2 h3 h4 h6 h5 => hk s thrown h1 h2 h3 h4 h6 (mem_perm h5 (by ac_rfl)))
  · skip
    have ht : b4 = true := by
      cases h : b4
      · exact absurd (hz2.mpr h) hc
      · rfl
    have k1 : b1 = true → w.Fails := fun h => by
      rcases f1 h with h | h | ⟨h, -⟩
      · cases h
      · exact h
      · cases h
    have k2 : b2 = true → w.Fails := fun h => by
      rcases f2 h with h | h | ⟨h, -⟩
      · exact k1 h
      · exact h
      · cases h
    have k3 : b3 = true → w.Fails := fun h => by
      rcases f3 h with h | h | ⟨h, -⟩
      · exact k2 h
      · exact h
      · cases h
    have hf : w.Fails := by
      rcases f4 ht with h | h | ⟨-, h⟩
      · exact k3 h
      · exact h
      · exact h.elim
    subst ht
    replace hm := ostr_block w (mem_perm (Q := OStr w p1 v1 ⋆ (Word 0x0#64 (S + 0x8#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Word je (S + 0x270#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 8 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xb8#64) ⋆ (Owned 256 (S + 0xc0#64) ⋆ (Owned 8 (S + 0x1c0#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (Owned 8 (S + 0x1d0#64) ⋆ (Owned 8 (S + 0x1d8#64) ⋆ (Owned 65 (S + 0x1e0#64) ⋆ (Owned 23 (S + 0x221#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ (F ⋆ (OStr w p2 v2 ⋆ (OStr w p3 v3 ⋆ (OStr w p4 v4 ⋆ (Jvm w E true))))))))))))))))))))))))))))))))))) hm (by ac_rfl))
    replace hm := ostr_block w (mem_perm (Q := OStr w p2 v2 ⋆ (Block w p1 ⋆ (Word 0x0#64 (S + 0x8#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Word je (S + 0x270#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 8 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xb8#64) ⋆ (Owned 256 (S + 0xc0#64) ⋆ (Owned 8 (S + 0x1c0#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (Owned 8 (S + 0x1d0#64) ⋆ (Owned 8 (S + 0x1d8#64) ⋆ (Owned 65 (S + 0x1e0#64) ⋆ (Owned 23 (S + 0x221#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ (F ⋆ (OStr w p3 v3 ⋆ (OStr w p4 v4 ⋆ (Jvm w E true))))))))))))))))))))))))))))))))))) hm (by ac_rfl))
    replace hm := ostr_block w (mem_perm (Q := OStr w p3 v3 ⋆ (Block w p2 ⋆ (Block w p1 ⋆ (Word 0x0#64 (S + 0x8#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Word je (S + 0x270#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 8 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xb8#64) ⋆ (Owned 256 (S + 0xc0#64) ⋆ (Owned 8 (S + 0x1c0#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (Owned 8 (S + 0x1d0#64) ⋆ (Owned 8 (S + 0x1d8#64) ⋆ (Owned 65 (S + 0x1e0#64) ⋆ (Owned 23 (S + 0x221#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ (F ⋆ (OStr w p4 v4 ⋆ (Jvm w E true))))))))))))))))))))))))))))))))))) hm (by ac_rfl))
    replace hm := ostr_block w (mem_perm (Q := OStr w p4 v4 ⋆ (Block w p3 ⋆ (Block w p2 ⋆ (Block w p1 ⋆ (Word 0x0#64 (S + 0x8#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Word je (S + 0x270#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 8 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xb8#64) ⋆ (Owned 256 (S + 0xc0#64) ⋆ (Owned 8 (S + 0x1c0#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (Owned 8 (S + 0x1d0#64) ⋆ (Owned 8 (S + 0x1d8#64) ⋆ (Owned 65 (S + 0x1e0#64) ⋆ (Owned 23 (S + 0x221#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ (F ⋆ (Jvm w E true))))))))))))))))))))))))))))))))))) hm (by ac_rfl))
    replace hm := ostr_block w (null_str w (R := Block w p4 ⋆ (Block w p3 ⋆ (Block w p2 ⋆ (Block w p1 ⋆ (Word 0x0#64 (S + 0x8#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Word je (S + 0x270#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 8 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xb8#64) ⋆ (Owned 256 (S + 0xc0#64) ⋆ (Owned 8 (S + 0x1c0#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (Owned 8 (S + 0x1d0#64) ⋆ (Owned 8 (S + 0x1d8#64) ⋆ (Owned 65 (S + 0x1e0#64) ⋆ (Owned 23 (S + 0x221#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ (F ⋆ (Jvm w E true))))))))))))))))))))))))))))))))))) hm)
    replace hm : _ =⋆ Block w 0#64 ⋆ (Block w p4 ⋆ (Block w p3 ⋆ (Block w p2 ⋆ (Block w p1 ⋆ (Word 0#64 (S + 0x8#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (e + 32) (S - 8#64) ⋆ (w.lib ⋆ (Word je (S + 0x270#64) ⋆ (Word t0.regs.rbx.toBitVec (S + 0x238#64) ⋆ (Word t0.regs.rbp.toBitVec (S + 0x240#64) ⋆ (Word t0.regs.r12.toBitVec (S + 0x248#64) ⋆ (Word t0.regs.r13.toBitVec (S + 0x250#64) ⋆ (Word t0.regs.r14.toBitVec (S + 0x258#64) ⋆ (Word t0.regs.r15.toBitVec (S + 0x260#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 8 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xb8#64) ⋆ (Owned 256 (S + 0xc0#64) ⋆ (Owned 8 (S + 0x1c0#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (Owned 8 (S + 0x1d0#64) ⋆ (Owned 8 (S + 0x1d8#64) ⋆ (Owned 65 (S + 0x1e0#64) ⋆ (Owned 23 (S + 0x221#64) ⋆ (Word ra.toBitVec (S + 0x268#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ (F ⋆ (Jvm w E true))))))))))))))))))))))))))))))))))) := hm
    refine put_release ext out t11 t0 S E p3 p1 p2 p4 jd 0#64 ra post (Word je (S + 0x270#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 8 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xb8#64) ⋆ (Owned 256 (S + 0xc0#64) ⋆ (Owned 8 (S + 0x1c0#64) ⋆ (Owned 8 (S + 0x1c8#64) ⋆ (Owned 8 (S + 0x1d0#64) ⋆ (Owned 8 (S + 0x1d8#64) ⋆ (Owned 65 (S + 0x1e0#64) ⋆ (Owned 23 (S + 0x221#64) ⋆ (Eq (data.At buf) ⋆ (w.Pool ⋆ (F ⋆ (Jvm w E true)))))))))))))))))))) hal hs hdf hcs (mem_perm hm (by ac_rfl)) ?_
    intro s h1 h2 h3 h4
    exact hk s true h1 h2 h3 (fun e => absurd e (by decide)) (fun _ => hfails hf) (mem_perm h4 (by ac_rfl))

set_option maxRecDepth 20000 in
theorem put_entry (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put ext)))] :
    entry (Headers (Helpers (Put ext))) "writeNative" = pcAt (Headers (Helpers (Put ext))) 935 :=
  Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf (by rfl))

theorem field_value {n : List UInt8} (hn : 0x3A ∉ n) (v : List UInt8) : (parseHeader (n ++ ascii ": " ++ v)).2 = v.dropWhile (· == 0x20) := by
  have h1 : ∀ a ∈ n, (a != 0x3A) = true := fun a ha => by
    simp only [bne_iff_ne]; exact fun h => hn (h ▸ ha)
  simp only [parseHeader, List.append_assoc]
  rw [List.dropWhile_append_of_pos h1, show ascii ": " ++ v = 0x3A :: 0x20 :: v from by rw [show ascii ": " = [0x3A, 0x20] from by decide]; rfl,
    List.dropWhile_cons_of_neg (by decide), List.drop_succ_cons, List.drop_zero, List.dropWhile_cons_of_pos (by decide)]

/-- The signing lines carry the hash they were made with. -/
theorem signing_sha (method bucket key region msg ts access secret : List UInt8) (token : Option (List UInt8)) :
    headerLookup ((signingLines method bucket key region (bytesToHexLower (sha256 msg)) ts access secret token).map parseHeader) hdrContentSha256 =
      some (bytesToHexLower (sha256 msg)) := by
  have hv : (bytesToHexLower (sha256 msg)).dropWhile (· == 0x20) = bytesToHexLower (sha256 msg) := by
    have h : ∀ b : UInt8, (hexLower (UInt8.ofNat (b.toNat / 16)) == 0x20) = false := by
      intro b; obtain ⟨b⟩ := b; revert b; decide +kernel
    cases hs : sha256 msg with
    | nil => rfl
    | cons b l => exact List.dropWhile_cons_of_neg (by rw [h b]; decide)
  have n1 (v : List UInt8) : (parseHeader (ascii "x-amz-date" ++ ascii ": " ++ v)).1 ≠ hdrContentSha256 := by rw [field_name (by decide)]; decide
  have n2 (v : List UInt8) : (parseHeader (ascii "x-amz-content-sha256" ++ ascii ": " ++ v)).1 = hdrContentSha256 := by rw [field_name (by decide)]; decide
  simp only [signingLines, List.cons_append, List.map_cons, headerLookup]
  rw [List.find?_cons_of_neg (by simpa using n1 ts), List.find?_cons_of_pos (by simpa using n2 _), Option.map_some, field_value (by decide), hv]

/-- Why `writeNative` may end with an exception: something outside our code failed, the buffer
    is not direct, `sign_and_apply_headers` has no room or no credentials for the request, or
    S3 answered the signed request with a status other than 200 and 204. -/
def WriteFails (w : World) (serve : Service) (st : S3State) (Sent : HttpRequest → Prop) (bucket key region data : List UInt8) (buf : BitVec 64) : Prop :=
  w.Fails ∨ buf = 0#64 ∨ ¬ Signable w bucket key region ∨
    ∃ lines req, SignedPut w bucket key region data lines ∧ curlUpload (objectUrl bucket key region) lines data = some req ∧
      Sent req ∧ (serve st req).1.status ≠ 200 ∧ (serve st req).1.status ≠ 204

set_option maxRecDepth 4000 in
/-- **The compiled `writeNative` stores the bytes it was given.** It either leaves a Java
    exception pending, and `WriteFails` says why, or it sent S3 a request whose body is the buffer's `data` and whose
    signed `x-amz-content-sha256` header is the hash of `data`, and the object `key` in
    `bucket` is `data` after it. The buffer, the stack arguments and the callee-saved
    registers are as they were, and everything it allocated is freed but the pooled handle.
    `Pooled.lean` proves what is still assumed here of our own code. -/
theorem writeNative_correct (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put ext)))] (w : World) (j : Jni) {e : Nat} (he : e ≤ 2 ^ 29)
    {Tm : List UInt8 → List UInt8 → Prop} {Sent : HttpRequest → Prop}
    {region : List UInt8} {serve : Service} (s3 : S3Contract region serve) (st : S3State)
    (callees : HelpedCallees (Put ext) w j e Tm serve st) (put : LibsPut w (Headers (Helpers (Put ext))) e serve st Sent) (lits : PutLiterals w ext)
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
    (hcall : SysV.Call (e + 0xdfd0) ((Jvm w env false ⋆ (w.Pool ⋆ (Eq (data.At buf) ⋆ Word je (t.regs.rsp.toBitVec + 8#64)))) ⋆ (w.lib ⋆ F)) ra t) :
    Runs (Headers (Helpers (Put ext))) t (entry (Headers (Helpers (Put ext))) "writeNative") fun s => s.pc = ra ∧
      ∃ thrown : Bool,
        (thrown = false → ∃ req, Sent req ∧ req.body = data ∧
          headerLookup req.headers hdrContentSha256 = some (bytesToHexLower (sha256 data)) ∧
          (serve st req).2.objects bucket key = some data) ∧
        (thrown = true → WriteFails w serve st Sent bucket key region data buf) ∧
        SysV.Ret (e + 0xdfd0) ((Jvm w env thrown ⋆ (w.Pool ⋆ (Eq (data.At buf) ⋆ Word je (t.regs.rsp.toBitVec + 8#64)))) ⋆ (w.lib ⋆ F)) ra t s.data := by
  obtain ⟨hal0, hdf, hm⟩ := hcall
  have c := callees.signed (by omega)
  have hthrow := (c.after.jthrow_const).mono (d' := (e + 0x70 + 0xdcd0) + 32) (by omega) (by omega)
  have hthrowm := fun msg h1 h2 => (c.after.jthrow_msg msg h1 h2).mono (d' := (e + 0x70 + 0xdcd0) + 32) (by omega) (by omega)
  have harg := fun o b => (c.before.jarg o b).mono (d' := (e + 0x70 + 0xdcd0) + 32) (by omega) (by omega)
  have hstr := fun o b => (c.before.jstr o b).mono (d' := (e + 0x70 + 0xdcd0) + 32) (by omega) (by omega)
  have hsign : SignsPut w ext ((e + 0x70 + 0xdcd0) + 16) := fun M ez status l lines method b k r sha rg sh hk hml hsl => by
    rw [← headers_entry]
    refine FnAt.mono (d := (e + 0x70 + 0xdcd0)) (by omega) (by omega) ?_
    exact sign_and_apply_headers_correct (Helpers (Put ext)) w (by omega) c.sign c.headers c.signLiterals c.headerLiterals c.literals.hex M ez status l lines method b k r sha rg sh hk hml hsl
  have henc := encodes_correct _ w (e := e + 0x70) (by omega) c.literals.hex
  have hurl := fun a b r f h1 h2 h3 h4 h5 =>
    (build_url_correct _ w (e := e + 0x70 + 16) (by omega) henc (c.url.mono (by omega) (by omega)) c.literals.url a b r f h1 h2 h3 h4 h5).mono (d' := (e + 0x70 + 0xdcd0) + 32) (by omega) (by omega)
  have host0 : ∀ {l : List UInt8}, l.all hostByte → 0 ∉ l := fun h h0 => absurd (List.all_eq_true.mp h 0 h0) (by decide)
  have hhost := (c.before.build_host bucket region endpoint (host0 hbucket) (host0 hregion) hbucketlen hregionlen hendpoint).mono (d' := (e + 0x70 + 0xdcd0) + 32) (by omega) (by omega)
  rw [jthrow_entry (Put ext)] at hthrow
  simp only [jthrow_entry (Put ext)] at hthrowm
  simp only [jarg_entry (Put ext)] at harg
  simp only [jstr_entry (Put ext)] at hstr
  rw [build_host_entry (Put ext)] at hhost
  simp only [build_url_entry] at hurl
  rw [put_entry]
  obtain ⟨S, hT⟩ : ∃ S, S = t.regs.rsp.toBitVec - 0x268#64 := ⟨_, rfl⟩
  have hs : t.regs.rsp.toBitVec = S + 0x268#64 := by rw [hT]; exact (BitVec.sub_add_cancel _ _).symm
  have hal : S.toNat % 16 = 0 := by
    replace hal0 : t.regs.rsp.toBitVec.toNat % 16 = 8 := hal0
    clear hm; bv_omega
  have hlow : 0x3770 ≤ S.toNat := by clear hm; bv_omega
  have q1 := add_add S 0x268#64 8#64 0x270#64 rfl
  rw [show e + 0xdfd0 = (e + 0x70 + 0xdcd0) + 0x290 from by omega] at hm ⊢
  rw [hs, q1, put_frame (e + 0x70 + 0xdcd0) S (by omega), show RetCell ra (S + 0x268#64) = Word ra.toBitVec (S + 0x268#64) from rfl] at hm
  have q2 : t.regs.rsp.toBitVec + 8#64 = S + 0x270#64 := by rw [hs]; exact q1
  rw [q2]
  clear hT
  refine put_body ext hthrow hthrowm (c.before.toLibsBefore.mono (by omega) (by omega)) (c.after.toLibsAfter.mono (by omega) (by omega))
    (put.mono (by omega) (by omega)) lits hsign c.headers.no_lines (by omega) harg hstr (fun M msg h => (c.sign.sha256 M msg h).mono (by omega) (by omega)) hurl
    t t S env jbucket jkey src jr je buf cap ra _ endpoint bucket key region data hlow hcap hlen31 (host0 hbucket) hkey (host0 hregion)
    hbucketlen hkeylen hregionlen hendpoint hhost a1 a2 a3 a4 a5 j1 j2 j3 j4 jb
    (∃ req, Sent req ∧ req.body = data ∧ headerLookup req.headers hdrContentSha256 = some (bytesToHexLower (sha256 data)) ∧
      (serve st req).2.objects bucket key = some data)
    (WriteFails w serve st Sent bucket key region data buf) ?_ ?_ ?_ (fun h => .inr (.inl h)) .inl (fun h => .inr (.inr (.inl h))) F hal hs hdf ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (mem_perm hm (by ac_rfl)) ?_
  · rintro u lines s rfl ⟨ts, _, rfl⟩ hreq hst
    obtain ⟨h1, h2⟩ := hreq _ (by rw [curlUpload, curlRequest_lines hbucket hregion]; rfl)
    refine ⟨_, h1, rfl, signing_sha .., s3.stores_body st _ bucket key rfl ⟨rfl, rfl⟩ ?_⟩
    rw [← h2]
    rcases hst with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
  · rintro u lines s rfl hl hreq hst
    obtain ⟨req, hr⟩ : ∃ req, curlUpload (objectUrl bucket key region) lines data = some req :=
      ⟨_, by rw [curlUpload, curlRequest_lines hbucket hregion]; rfl⟩
    obtain ⟨h1, h2⟩ := hreq _ hr
    refine .inr (.inr (.inr ⟨lines, req, hl, hr, h1, fun g => hst (.inl ?_), fun g => hst (.inr ?_)⟩))
    · exact BitVec.eq_of_toNat_eq (h2.trans g)
    · exact BitVec.eq_of_toNat_eq (h2.trans g)
  · rintro u lines rfl
    exact ⟨_, by rw [curlUpload, curlRequest_lines hbucket hregion]; rfl⟩
  · intro s thrown h1 h2 h3 h4 h6 h5
    refine ⟨rfl, thrown, h4, h6, ?_, h2, ?_, ?_⟩
    · show s.regs.rsp.toBitVec = _
      rw [h3, hs]; exact q1.symm
    · obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h1
      exact ⟨reg_ext g1, reg_ext g2, reg_ext g3, reg_ext g4, reg_ext g5, reg_ext g6⟩
    · rw [hs, put_frame (e + 0x70 + 0xdcd0) S (by omega)]
      exact mem_perm h5 (by ac_rfl)

end LeanS3Kraken.Refinement
