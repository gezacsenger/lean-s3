module

/-
`sign_and_apply_headers_correct`: the compiled `sign_and_apply_headers`, from entry to return,
with the compiled functions it calls: the key encoder, `pure_sign_request`, `add_field` and
`pure_sign_result_free`. `signs` is what `readRange` needs of it.
-/
import Kraken.SeparationTactics
import Kraken.Tactics
import Kraken.X64.Parser
import Kraken.X64.Sep
import Std.Tactic.BVDecide
public import LeanS3Kraken.Refinement.Headers.Core
public import LeanS3Kraken.Refinement.ReadRange

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Parser Kraken.X64.Stack Kraken.X64.SysV Std.ExtHashMap

@[expose] public section

namespace LeanS3Kraken.Refinement

open LeanS3Kraken.Spec LeanS3Kraken.Implementation LeanS3Kraken.Assumptions

theorem OutsideSign.mono {ext : Program} [WellFormedLayout (readRangeAsm ++ ext)] {w : World} {d d' : Nat}
    (hd : d ≤ d') (hd' : d' ≤ 2 ^ 34) (h : OutsideSign w ext d) : OutsideSign w ext d' where
  snprintf a b c f g i j k l m := (h.snprintf a b c f g i j k l m).mono hd hd'
  strlen a b := (h.strlen a b).mono hd hd'
  memcpy a b := (h.memcpy a b).mono hd hd'
  malloc a b := (h.malloc a b).mono hd hd'
  free := h.free.mono hd hd'
  sha256 a b c := (h.sha256 a b c).mono hd hd'
  hmac a b c f g := (h.hmac a b c f g).mono hd hd'

theorem LibsClock.mono {ext : Program} [WellFormedLayout (readRangeAsm ++ ext)] {w : World} {d d' : Nat}
    {Tm : List UInt8 → List UInt8 → Prop} (hd : d ≤ d') (hd' : d' ≤ 2 ^ 34) (h : LibsClock w ext d Tm) : LibsClock w ext d' Tm where
  setopt_path a b := (h.setopt_path a b).mono hd hd'
  time := h.time.mono hd hd'
  gmtime_r a := (h.gmtime_r a).mono hd hd'
  strftime_time a b c := (h.strftime_time a b c).mono hd hd'
  strftime_date a b c := (h.strftime_date a b c).mono hd hd'
  no_lines := h.no_lines
  append a b c f := (h.append a b c f).mono hd hd'

theorem LibsHeaders.mono {ext : Program} [WellFormedLayout (readRangeAsm ++ ext)] {w : World} {d d' : Nat}
    {Tm : List UInt8 → List UInt8 → Prop} (hd : d ≤ d') (hd' : d' ≤ 2 ^ 34) (h : LibsHeaders w ext d Tm) : LibsHeaders w ext d' Tm where
  toLibsClock := h.toLibsClock.mono hd hd'
  load_creds := h.load_creds.mono hd hd'

theorem OutsideHeaders.mono {ext : Program} [WellFormedLayout (readRangeAsm ++ ext)] {w : World} {d d' : Nat}
    {Tm : List UInt8 → List UInt8 → Prop} (hd : d ≤ d') (hd' : d' ≤ 2 ^ 34) (h : OutsideHeaders w ext d Tm) : OutsideHeaders w ext d' Tm where
  toLibsHeaders := h.toLibsHeaders.mono hd hd'
  jthrow := h.jthrow.mono hd hd'

theorem find_after {α : Type} {p : α → Bool} {a b : List α} (n : Nat) {k m : Nat} (ha : a.findIdx? p = none) (hn : a.length = n)
    (hb : b.findIdx? p = some k) (hm : k + n = m) : (a ++ b).findIdx? p = some m := by
  rw [List.findIdx?_append, ha, hb, hn, ← hm]; rfl

set_option maxRecDepth 4000 in
theorem headers_index (ext : Program) : (readRangeAsm ++ Headers ext).findIdx? (·.isLabel "sign_and_apply_headers") = some 623 := by
  have h7 : (signAndApplyAsm ++ ext).findIdx? (·.isLabel "sign_and_apply_headers") = some 0 := rfl
  have h6 := find_after (a := signResultFreeAsm) 12 (m := 12) (by rfl) (by rfl) h7 (by rfl)
  have h5 := find_after (a := addFieldAsm) 39 (m := 51) (by rfl) (by rfl) h6 (by rfl)
  have h4 := find_after (a := pureSignRequestAsm) 217 (m := 268) (by rfl) (by rfl) h5 (by rfl)
  have h3 := find_after (a := hexEncodeAsm) 21 (m := 289) (by rfl) (by rfl) h4 (by rfl)
  have h2 := find_after (a := uriEncodeAsm) 91 (m := 380) (by rfl) (by rfl) h3 (by rfl)
  have h1 := find_after (a := buildUrlAsm) 57 (m := 437) (by rfl) (by rfl) h2 (by rfl)
  exact find_after (a := readRangeAsm) 186 (by rfl) (by rfl) h1 (by rfl)

theorem headers_entry (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] :
    entry (Headers ext) "sign_and_apply_headers" = pcAt (Headers ext) 623 :=
  Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf (headers_index ext))

/-- **The compiled `sign_and_apply_headers` adds the header lines that sign the request**, or
    fails with an exception if a call failed or the request is not `Signable`. The signature is the one `pureSignRequest` specifies, for the
    host name and the encoded key that the URL has. -/
theorem sign_and_apply_headers_correct (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (w : World) {e : Nat} (he : e ≤ 2 ^ 32)
    {Tm : List UInt8 → List UInt8 → Prop} (o : OutsideSign w (Headers ext) e) (h : OutsideHeaders w (Headers ext) e Tm)
    (slit : SignLiterals w (addFieldAsm ++ (signResultFreeAsm ++ (signAndApplyAsm ++ ext)))) (lit : HeaderLiterals w ext)
    (hhex : ∃ L, w.lib = Eq (hexDigits.At ((pcAt (Headers ext) 254).toBitVec + 0x5eb2#64)) ⋆ L)
    (M : Mem 64 → Prop) (ez : CurlOpts) (status : BitVec 64) (l : BitVec 64) (lines : List (List UInt8))
    (method bucket key region sha : List UInt8) (rg sh : BitVec 64) (hkl : key.length < 2 ^ 32) (hml : method.length ≤ 4) (hshl : sha.length ≤ 64) :
    FnAt (Headers ext) w.lib (e + 0xdcd0) (entry (Headers ext) "sign_and_apply_headers")
      (fun t P => 0x3748 ≤ t.regs.rsp.toBitVec.toNat ∧ Str w M t.regs.rcx.toBitVec method ∧ Str w M t.regs.r8.toBitVec bucket ∧
        Str w M t.regs.r9.toBitVec key ∧ Holds M t.regs.r9.toBitVec key ∧ Str w M rg region ∧ Str w M sh sha ∧
        P = Word rg (t.regs.rsp.toBitVec + 8#64) ⋆ (Word sh (t.regs.rsp.toBitVec + 16#64) ⋆ (Jvm w t.regs.rdi.toBitVec false ⋆
          (w.Easy t.regs.rsi.toBitVec ez status ⋆ (Word l t.regs.rdx.toBitVec ⋆ (w.Slist l lines ⋆ M))))))
      (HeadersResult w M ez status lines method bucket key region sha rg sh) := by
  rw [headers_entry, show e + 0xdcd0 = e + 0xa580 + 0x3750 from by omega]
  have enc := encodes_correct (hexEncodeAsm ++ (pureSignRequestAsm ++ (addFieldAsm ++ (signResultFreeAsm ++ (signAndApplyAsm ++ ext))))) w (e := e) (by omega) hhex
  refine headers_core ext w (d := e + 0xa580) (by omega) (o.mono (by omega) (by omega)) (h.mono (by omega) (by omega)) lit
    (fun a b c f g => (enc a b c f g).mono (by omega) (by omega)) ?_ ?_ (fun p => (result_free_correct ext w (by omega) o p).mono (by omega) (by omega))
    M ez status l lines method bucket key region sha rg sh hkl hml hshl
  · intro i f M old fld
    have := pure_sign_request_correct (addFieldAsm ++ (signResultFreeAsm ++ (signAndApplyAsm ++ ext))) w he o slit i f M old fld
    rwa [sign_entry] at this
  · intro M lines l name v hz
    have := (add_field_correct ext w (by omega) o h lit M lines l name v hz).mono (d' := e + 0xa580) (by omega) (by omega)
    rwa [field_entry] at this

/-! ### What `readRange` needs -/

theorem field_name {n : List UInt8} (hn : 0x3A ∉ n) (v : List UInt8) : (parseHeader (n ++ ascii ": " ++ v)).1 = n.map lower := by
  have h1 : ∀ a ∈ n, (a != 0x3A) = true := fun a ha => by
    simp only [bne_iff_ne]; exact fun h => hn (h ▸ ha)
  simp only [parseHeader, List.append_assoc]
  rw [List.takeWhile_append_of_pos h1, show ascii ": " ++ v = 0x3A :: 0x20 :: v from by rw [show ascii ": " = [0x3A, 0x20] from by decide]; rfl,
    List.takeWhile_cons_of_neg (by decide), List.append_nil]

/-- None of the signing lines is a `Range` header. -/
theorem signing_no_range (method bucket key region sha ts access secret : List UInt8) (token : Option (List UInt8)) :
    ∀ l ∈ signingLines method bucket key region sha ts access secret token, (parseHeader l).1 ≠ hdrRange := by
  have h1 (v : List UInt8) : (parseHeader (ascii "x-amz-date" ++ ascii ": " ++ v)).1 ≠ hdrRange := by rw [field_name (by decide)]; decide
  have h2 (v : List UInt8) : (parseHeader (ascii "x-amz-content-sha256" ++ ascii ": " ++ v)).1 ≠ hdrRange := by rw [field_name (by decide)]; decide
  have h3 (v : List UInt8) : (parseHeader (ascii "x-amz-security-token" ++ ascii ": " ++ v)).1 ≠ hdrRange := by rw [field_name (by decide)]; decide
  have h4 (v : List UInt8) : (parseHeader (ascii "Authorization" ++ ascii ": " ++ v)).1 ≠ hdrRange := by rw [field_name (by decide)]; decide
  intro l hl
  simp only [signingLines, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with ((rfl | rfl) | hl) | rfl
  · exact h1 _
  · exact h2 _
  · cases token with
    | none => simp at hl
    | some v => simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; subst hl; exact h3 _
  · exact h4 _

theorem mstr_holds {w : World} {p : BitVec 64} {s : List UInt8} (hl : s.length < 2 ^ 32) : Holds (MStr w p s) p (s ++ [0]) :=
  ⟨by simp; omega, fun _ hm => sep_mono (fun _ h => h) (fun _ _ => trivial) hm.2⟩

/-- The lines a GET is signed with: for the credentials in the environment and a time. -/
def SignedGet (w : World) (bucket key region : List UInt8) (lines : List (List UInt8)) : Prop :=
  ∃ ts : List UInt8, ts.length = 16 ∧
    lines = signingLines (ascii "GET") bucket key region emptySha ts (envAccess w) (envSecret w) (envSession w)

theorem signs (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (w : World) {e : Nat} (he : e ≤ 2 ^ 32)
    {Tm : List UInt8 → List UInt8 → Prop} (o : OutsideSign w (Headers ext) e) (h : OutsideHeaders w (Headers ext) e Tm)
    (slit : SignLiterals w (addFieldAsm ++ (signResultFreeAsm ++ (signAndApplyAsm ++ ext)))) (lit : HeaderLiterals w ext)
    (hhex : ∃ L, w.lib = Eq (hexDigits.At ((pcAt (Headers ext) 254).toBitVec + 0x5eb2#64)) ⋆ L) :
    Signs w (Headers ext) (e + 0xdcd0) (SignedGet w) (fun bucket key region => ¬ Signable w bucket key region) := by
  intro ez status bucket key region pr sha hsha z1 z2 z3 z4 z5 z6 t ra P R ⟨hsp, hget, hP⟩ hcall
  subst hP
  obtain ⟨M, hM⟩ : ∃ M, M = MStr w t.regs.r8.toBitVec bucket ⋆ (MStr w t.regs.r9.toBitVec key ⋆ MStr w pr region) := ⟨_, rfl⟩
  have b1 : Holds M t.regs.r8.toBitVec (bucket ++ [0]) := by
    rw [hM]
    exact (mstr_holds z4).frame _
  have b2 : Holds M t.regs.r9.toBitVec (key ++ [0]) := by
    rw [hM, show ∀ a b c : Mem 64 → Prop, a ⋆ (b ⋆ c) = b ⋆ (a ⋆ c) from fun _ _ _ => by ac_rfl]
    exact (mstr_holds z5).frame _
  have b3 : Holds M pr (region ++ [0]) := by
    rw [hM, show ∀ a b c : Mem 64 → Prop, a ⋆ (b ⋆ c) = c ⋆ (a ⋆ b) from fun _ _ _ => by ac_rfl]
    exact (mstr_holds z6).frame _
  refine eventually_trans _ _ _ _ (sign_and_apply_headers_correct ext w he o h slit lit hhex M ez status 0#64 [] (ascii "GET") bucket key region emptySha pr sha z5 (by decide) (by decide)
    t ra _ R ⟨hsp, .const _ hget (by decide), ⟨z1, .inr b1⟩, ⟨z2, .inr b2⟩, b2.take, ⟨z3, .inr b3⟩, .const _ hsha (by decide), rfl⟩
    ⟨hcall.1, hcall.2.1, mem_perm hcall.2.2 (by rw [h.no_lines, emp_sep, hM])⟩) ?_
  rintro ⟨s, pc⟩ ⟨hpc, Q, ⟨l', lines', b', hres, rfl⟩, h1, h2, h3, hm⟩
  refine .done _ ⟨hpc, _, ⟨l', lines', status, b', ?_, rfl⟩, h1, h2, h3, ?_⟩
  · rcases hres with ⟨hz, rfl, ts, htl, rfl⟩ | ⟨hz, rfl, hwhy⟩
    · rw [ite_eq_left hz]; exact ⟨rfl, ⟨ts, htl, List.nil_append _⟩, by simpa using signing_no_range _ _ _ _ _ ts _ _ _⟩
    · rw [ite_eq_right hz]; exact ⟨rfl, hwhy⟩
  · rw [hM] at hm
    obtain ⟨X, hX⟩ : ∃ X, X = Jvm w t.regs.rdi.toBitVec b' ⋆ (w.Easy t.regs.rsi.toBitVec { ez with pathAsIs := true } status ⋆ (Word l' t.regs.rdx.toBitVec ⋆
      (w.Slist l' lines' ⋆ (MStr w t.regs.r8.toBitVec bucket ⋆ (MStr w t.regs.r9.toBitVec key ⋆ (MStr w pr region ⋆ (w.lib ⋆ (R ⋆
      (Owned 8 t.regs.rsp.toBitVec ⋆ Reserve (e + 0xdcd0) t.regs.rsp.toBitVec))))))))) := ⟨_, rfl⟩
    have g1 := word_owned (mem_perm (Q := Word pr (t.regs.rsp.toBitVec + 8#64) ⋆ (Word sha (t.regs.rsp.toBitVec + 16#64) ⋆ X)) hm (by rw [hX]; ac_rfl))
    have g2 := word_owned (mem_perm (Q := Word sha (t.regs.rsp.toBitVec + 16#64) ⋆ (Owned 8 (t.regs.rsp.toBitVec + 8#64) ⋆ X)) g1 (by ac_rfl))
    exact mem_perm g2 (by rw [hX]; ac_rfl)

end LeanS3Kraken.Refinement
