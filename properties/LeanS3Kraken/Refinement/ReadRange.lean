module

/-
`readRange_compiled_exact`: the compiled `readRange`, from its first instruction to its
return, linked with the compiled `build_url` and key encoder, returns the bytes that were asked for.
-/
import Kraken.SeparationTactics
import Kraken.Tactics
import Kraken.X64.Parser
import Kraken.X64.Sep
import Std.Tactic.BVDecide
public import LeanS3Kraken.Refinement.ReadRange.UriEncode

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Parser Kraken.X64.Stack Kraken.X64.SysV Std.ExtHashMap

@[expose] public section

namespace LeanS3Kraken.Refinement

open LeanS3Kraken.Spec LeanS3Kraken.Implementation LeanS3Kraken.Assumptions

theorem frame_split (d : Nat) (S : BitVec 64) (hd : d ≤ 2 ^ 33) : Reserve (d + 0x260) (S + 0x258#64) =
    Reserve d (S - 8#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x28#64) ⋆ (Owned 128 (S + 0x30#64) ⋆ (Owned 64 (S + 0xb0#64) ⋆ (Owned 8 (S + 0xf0#64) ⋆ (Owned 8 (S + 0xf8#64) ⋆ (Owned 256 (S + 0x100#64) ⋆ (Owned 8 (S + 0x200#64) ⋆ (Owned 8 (S + 0x208#64) ⋆ (Owned 8 (S + 0x210#64) ⋆ (Owned 16 (S + 0x218#64) ⋆ (Owned 8 (S + 0x228#64) ⋆ (Owned 8 (S + 0x230#64) ⋆ (Owned 8 (S + 0x238#64) ⋆ (Owned 8 (S + 0x240#64) ⋆ (Owned 8 (S + 0x248#64) ⋆ (Owned 8 (S + 0x250#64))))))))))))))))))))))) := by
  have a0 : S + 0x258#64 - BitVec.ofNat 64 (d + 0x260) = S - 8#64 - BitVec.ofNat 64 d := by
    rw [BitVec.ofNat_add]; bv_omega
  have a1 : S - 8#64 - BitVec.ofNat 64 d + BitVec.ofNat 64 d = S - 8#64 := BitVec.sub_add_cancel _ _
  have a2 : S - 8#64 + BitVec.ofNat 64 8 = S := BitVec.sub_add_cancel _ _
  have b (x y n : Nat) (h : x + n = y) : S + BitVec.ofNat 64 x + BitVec.ofNat 64 n = S + BitVec.ofNat 64 y := by
    subst h; rw [BitVec.add_assoc, BitVec.ofNat_add]
  have a3 : S + BitVec.ofNat 64 8 = S + 0x8#64 := rfl
  show Owned (d + 0x260) _ = _
  rw [a0, Owned.split d 0x260 _ (by omega), a1,
    show Owned 0x260 (S - 8#64) = Owned (8 + (8 + (8 + (8 + (8 + (8 + (8 + (128 + (64 + (8 + (8 + (256 + (8 + (8 + (8 + (16 + (8 + (8 + (8 + (8 + (8 + (8)))))))))))))))))))))) (S - 8#64) from rfl,
    Owned.split 8 _ _ (by omega), a2, Owned.split 8 _ _ (by omega), a3,
    Owned.split 8 _ _ (by omega), b 8 16 8 rfl,
    Owned.split 8 _ _ (by omega), b 16 24 8 rfl,
    Owned.split 8 _ _ (by omega), b 24 32 8 rfl,
    Owned.split 8 _ _ (by omega), b 32 40 8 rfl,
    Owned.split 8 _ _ (by omega), b 40 48 8 rfl,
    Owned.split 128 _ _ (by omega), b 48 176 128 rfl,
    Owned.split 64 _ _ (by omega), b 176 240 64 rfl,
    Owned.split 8 _ _ (by omega), b 240 248 8 rfl,
    Owned.split 8 _ _ (by omega), b 248 256 8 rfl,
    Owned.split 256 _ _ (by omega), b 256 512 256 rfl,
    Owned.split 8 _ _ (by omega), b 512 520 8 rfl,
    Owned.split 8 _ _ (by omega), b 520 528 8 rfl,
    Owned.split 8 _ _ (by omega), b 528 536 8 rfl,
    Owned.split 16 _ _ (by omega), b 536 552 16 rfl,
    Owned.split 8 _ _ (by omega), b 552 560 8 rfl,
    Owned.split 8 _ _ (by omega), b 560 568 8 rfl,
    Owned.split 8 _ _ (by omega), b 568 576 8 rfl,
    Owned.split 8 _ _ (by omega), b 576 584 8 rfl,
    Owned.split 8 _ _ (by omega), b 584 592 8 rfl]

/-- The constants the code points to. `kraken/check_literals.py` checks them against the
    pinned library. -/
structure Literals (ext : Program) [WellFormedLayout (readRangeAsm ++ Link ext)] (w : World) : Prop where
  range : w.Lit ((pcAt (Link ext) 96).toBitVec + 0x5ddb#64) (ascii "Range: bytes=%lld-%lld")
  sha : w.Lit ((pcAt (Link ext) 101).toBitVec + 0x606a#64) emptySha
  get : w.Lit ((pcAt (Link ext) 106).toBitVec + 0x5dc5#64) (ascii "GET")
  buffer : w.Lit ((pcAt (Link ext) 118).toBitVec + 0x5e55#64) (ascii "readRange: ByteBuffer must be direct and non-empty")
  memory : w.Lit ((pcAt (Link ext) 162).toBitVec + 0x5b1b#64) (ascii "lean-s3: out of memory")
  message : w.Lit ((pcAt (Link ext) 178).toBitVec + 0x5c85#64) (ascii "GET %s: HTTP %ld")
  url : w.Lit ((pcAt (Link ext) 221).toBitVec + 0x5c3d#64) (ascii "https://%s.s3.%s.amazonaws.com/%s")
  /-- The digits `%XX` is made of. They are read from memory, so `lib` holds them. -/
  hex : ∃ L, w.lib = Eq (hexDigits.At ((pcAt (Link ext) 254).toBitVec + 0x5eb2#64)) ⋆ L
  sink : (pcAt (Link ext) 141).toBitVec + 0x15c2#64 = w.sinkWrite

/-- Everything assumed about the code `readRange` calls, with `d` bytes of stack for it. -/
structure Callees (ext : Program) [WellFormedLayout (readRangeAsm ++ Link ext)] (w : World) (d : Nat) (serve : Service) (st : S3State)
    (Signed : List UInt8 → List UInt8 → List UInt8 → List (List UInt8) → Prop) (Refuses : List UInt8 → List UInt8 → List UInt8 → Prop) : Prop where
  literals : Literals ext w
  before : OutsideBefore w (Link ext) d serve st
  /-- Proved in `Headers/SignHeaders.lean`. -/
  sign : Signs w (Link ext) d Signed Refuses
  url : OutsideUrl w (Link ext) d
  after : Outside w (Link ext) d

theorem LibsAfter.mono {ext : Program} [WellFormedLayout (readRangeAsm ++ ext)] {w : World} {d d' : Nat}
    (hd : d ≤ d') (hd' : d' ≤ 2 ^ 34) (h : LibsAfter w ext d) : LibsAfter w ext d' where
  free := h.free.mono hd hd'
  slist_free_all l := (h.slist_free_all l).mono hd hd'
  strerror := h.strerror.mono hd hd'
  getinfo a b c := (h.getinfo a b c).mono hd hd'
  snprintf_msg a := (h.snprintf_msg a).mono hd hd'

theorem Outside.mono {ext : Program} [WellFormedLayout (readRangeAsm ++ ext)] {w : World} {d d' : Nat}
    (hd : d ≤ d') (hd' : d' ≤ 2 ^ 34) (h : Outside w ext d) : Outside w ext d' where
  toLibsAfter := h.toLibsAfter.mono hd hd'
  jthrow_const := h.jthrow_const.mono hd hd'
  jthrow_msg a b c := (h.jthrow_msg a b c).mono hd hd'

theorem LibsTransfer.mono {ext : Program} [WellFormedLayout (readRangeAsm ++ ext)] {w : World} {d d' : Nat}
    {serve : Service} {st : S3State} (hd : d ≤ d') (hd' : d' ≤ 2 ^ 34)
    (h : LibsTransfer w ext d serve st) : LibsTransfer w ext d' serve st where
  checkException a := (h.checkException a).mono hd hd'
  getAddress a b := (h.getAddress a b).mono hd hd'
  getCapacity a b := (h.getCapacity a b).mono hd hd'
  snprintf_range a b ha hb := (h.snprintf_range a b ha hb).mono hd hd'
  append a b c hc := (h.append a b c hc).mono hd hd'
  setopt_url a b c := (h.setopt_url a b c).mono hd hd'
  setopt_headers a b := (h.setopt_headers a b).mono hd hd'
  setopt_write a b := (h.setopt_write a b).mono hd hd'
  setopt_data a b := (h.setopt_data a b).mono hd hd'

theorem LibsBefore.mono {ext : Program} [WellFormedLayout (readRangeAsm ++ ext)] {w : World} {d d' : Nat}
    {serve : Service} {st : S3State} (hd : d ≤ d') (hd' : d' ≤ 2 ^ 34)
    (h : LibsBefore w ext d serve st) : LibsBefore w ext d' serve st where
  toLibsTransfer := h.toLibsTransfer.mono hd hd'
  acquire a b := (h.acquire a b).mono hd hd'
  perform a b c e f hp hu hw := (h.perform a b c e f hp hu hw).mono hd hd'

theorem OutsideBefore.mono {ext : Program} [WellFormedLayout (readRangeAsm ++ ext)] {w : World} {d d' : Nat}
    {serve : Service} {st : S3State} (hd : d ≤ d') (hd' : d' ≤ 2 ^ 34)
    (h : OutsideBefore w ext d serve st) : OutsideBefore w ext d' serve st where
  toLibsBefore := h.toLibsBefore.mono hd hd'
  jarg a b := (h.jarg a b).mono hd hd'
  jstr a b := (h.jstr a b).mono hd hd'
  build_host a b c f g i j k := (h.build_host a b c f g i j k).mono hd hd'

/-- Why `readRange` may end with an exception: something outside our code failed, the buffer is
    not direct or has no room, the signing code refuses the arguments, the key is too long,
    or S3 answered the signed request with a status other than 206. -/
def ReadFails (w : World) (serve : Service) (st : S3State)
    (Signed : List UInt8 → List UInt8 → List UInt8 → List (List UInt8) → Prop) (Refuses : List UInt8 → List UInt8 → List UInt8 → Prop)
    (bucket key region : List UInt8) (position size : Nat) (buf : BitVec 64) : Prop :=
  w.Fails ∨ (buf = 0#64 ∨ size = 0) ∨ Refuses bucket key region ∨ 0x1fff ≤ (encodeBytes key).length ∨
    ∃ lines req, Signed bucket key region lines ∧
      curlRequest (objectUrl bucket key region) (lines ++ [rangeLine position (position + size - 1)]) = some req ∧
      (serve st req).1.status ≠ 206

set_option maxRecDepth 8000 in
theorem readRange_entry (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] :
    entry ext "readRangeNative" = pcAt ext 0 :=
  Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf (by rfl))

/-- **The compiled `readRange` returns the bytes that were asked for.**

    Call it, as the JVM does, for `key` in `bucket` from `position` on, with a buffer of
    `data.length` bytes. It returns to its caller. If no exception is then pending, the
    object exists, the buffer starts with its bytes from `position` on, as many as fit or
    as the object has left, and the result is their number. The rest of the caller's
    memory and its registers are as before.

    If an exception is pending, `ReadFails` says why. Every function that allocates may
    fail, and all this still holds. -/
theorem readRange_compiled_exact (ext : Program) [WellFormedLayout (readRangeAsm ++ Link ext)] (w : World) {d : Nat} (hd16 : 16 ≤ d) (hd : d ≤ 2 ^ 31)
    {region : List UInt8} {serve : Service} (s3 : S3Contract region serve) (st : S3State)
    {Signed : List UInt8 → List UInt8 → List UInt8 → List (List UInt8) → Prop} {Refuses : List UInt8 → List UInt8 → List UInt8 → Prop}
    (callees : Callees ext w d serve st Signed Refuses)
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
    (hcall : SysV.Call (d + 0x22d0) ((Jvm w env false ⋆ (w.Pool ⋆ (Eq (data.At buf) ⋆ (Word jr (t.regs.rsp.toBitVec + 8#64) ⋆ Word je (t.regs.rsp.toBitVec + 16#64))))) ⋆ (w.lib ⋆ F)) ra t) :
    Runs (Link ext) t (entry (Link ext) "readRangeNative") fun s => s.pc = ra ∧
      ∃ (thrown : Bool) (data' : List UInt8), data'.length = data.length ∧
        (thrown = false → ∃ bs, st.objects bucket key = some bs ∧
          (∃ rest, data' = (bs.drop position).take data.length ++ rest) ∧
          (s.data.regs.rax.toBitVec.setWidth 32).toInt = ((bs.drop position).take data.length).length) ∧
        (thrown = true → ReadFails w serve st Signed Refuses bucket key region position data.length buf) ∧
        SysV.Ret (d + 0x22d0) ((Jvm w env thrown ⋆ (w.Pool ⋆ (Eq (data'.At buf) ⋆ (Word jr (t.regs.rsp.toBitVec + 8#64) ⋆ Word je (t.regs.rsp.toBitVec + 16#64))))) ⋆ (w.lib ⋆ F)) ra t s.data := by
  obtain ⟨hal, hdf, hm⟩ := hcall
  obtain ⟨lits, pre, sign, ou, out⟩ := callees
  obtain ⟨S, hS⟩ : ∃ S, S = t.regs.rsp.toBitVec - 0x258#64 := ⟨_, rfl⟩
  have hE : t.regs.rsp.toBitVec = S + 0x258#64 := by rw [hS]; exact (BitVec.sub_add_cancel _ _).symm
  have hal' : S.toNat % 16 = 0 := by
    replace hal : t.regs.rsp.toBitVec.toNat % 16 = 8 := hal
    clear hm; bv_omega
  have hbig : 0x4000 ≤ S.toNat := by clear hm; bv_omega
  have q1 := add_add S 0x258#64 8#64 0x260#64 rfl
  have q2 := add_add S 0x258#64 16#64 0x268#64 rfl
  have host0 : ∀ {l : List UInt8}, l.all hostByte → 0 ∉ l := fun h h0 =>
    absurd (List.all_eq_true.mp h 0 h0) (by decide)
  have he : d + 0x2050 ≤ 2 ^ 32 := by omega
  have henc : Encodes w (Link ext) d := by
    have h := encodes_correct ext w (e := d - 16) (by omega) lits.hex
    rwa [Nat.sub_add_cancel hd16] at h
  have hurl : BuildUrl w (Link ext) (d + 0x2050 + 32) := fun a b c f h1 h2 h3 h4 h5 =>
    (build_url_correct (uriEncodeAsm ++ ext) w (by omega) henc ou lits.url a b c f h1 h2 h3 h4 h5).mono (by omega) (by omega)
  have pre' := pre.mono (d' := d + 0x2050 + 32) (by omega) (by omega)
  rw [hE, q1, q2] at hm
  rw [readRange_entry]
  have hf := frame_split (d + 0x2050 + 32) S (by omega)
  have hfd : d + 0x2050 + 32 + 0x260 = d + 0x22d0 := by omega
  rw [hfd] at hf
  have out' : Outside w (Link ext) (d + 0x2050 + 32) := out.mono (by omega) (by omega)
  have hk : Returns w (d + 0x2050 + 32) t ra S env jr je buf data
      (Owned 8 S ⋆ (Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0xf0#64) ⋆ (Owned 16 (S + 0x218#64) ⋆ (F)))))
      (fun s => s.pc = ra ∧ ∃ (thrown : Bool) (data' : List UInt8), data'.length = data.length ∧
        (thrown = false → ∃ bs, st.objects bucket key = some bs ∧
          (∃ rest, data' = (bs.drop position).take data.length ++ rest) ∧
          (s.data.regs.rax.toBitVec.setWidth 32).toInt = ((bs.drop position).take data.length).length) ∧
        (thrown = true → ReadFails w serve st Signed Refuses bucket key region position data.length buf) ∧
        SysV.Ret (d + 0x22d0) ((Jvm w env thrown ⋆ (w.Pool ⋆ (Eq (data'.At buf) ⋆ (Word jr (t.regs.rsp.toBitVec + 8#64) ⋆ Word je (t.regs.rsp.toBitVec + 16#64))))) ⋆ (w.lib ⋆ F)) ra t s.data)
      (fun s data' => ∃ bs, st.objects bucket key = some bs ∧
          (∃ rest, data' = (bs.drop position).take data.length ++ rest) ∧
          (s.regs.rax.toBitVec.setWidth 32).toInt = ((bs.drop position).take data.length).length)
      (ReadFails w serve st Signed Refuses bucket key region position data.length buf) := by
    intro s thrown data' g1 g2 g3 g4 g5 g6 hm
    refine ⟨rfl, thrown, data', g4, g5, g6, ?_, g2, g3, ?_⟩
    · rw [g1, hE]; exact (add_add S 0x258#64 8#64 0x260#64 rfl).symm
    · rw [hE, q1, q2, hf]; exact mem_perm hm (by ac_rfl)
  refine setup_strings (Link ext) out' pre' hurl t ra (host0 hbucket) hkey (host0 hregion) hkeylen hendpoint
    a1 a2 a3 a4 a5 j1 j2 j3 j4 jb hal' hdf hE ?_ (mem_perm hm (by rw [hf]; ac_rfl)) .inl hk
  intro t' pb pk pr pe pu url hu hdf' hs hcs hc hm
  refine from_buffer (Link ext) out' pre' (fun a b c f g h i hl y1 y2 y3 y4 y5 y6 => (sign a b c f g h i hl y1 y2 y3 y4 y5 y6).mono (by omega) (by omega)) he
    t' t ra lits.buffer lits.memory lits.range lits.sha lits.get lits.message lits.sink hcap rfl hend hposition hu (host0 hbucket) hkey (host0 hregion) hbucketlen hkeylen hregionlen hendpoint hbig hal' hs hdf' hcs hc ?_ .inl (fun h => .inr (.inl h)) (fun h => .inr (.inr (.inl h))) (fun h => .inr (.inr (.inr (.inl h))))
    (fun lines => ⟨_, curlRequest_lines hbucket hregion key lines⟩)
    (fun lines req h1 h2 h3 => .inr (.inr (.inr (.inr ⟨lines, req, h1, h2, h3⟩)))) hm hk
  intro hn v url lines lines2 chunks rest s2 a s hv hu hl hr hrl hperf hok hax
  obtain ⟨u, hvu, hreq⟩ := hperf hok.1
  have huu : u = objectUrl bucket key region := by
    rcases hv with ⟨rfl, -⟩ | rfl
    · cases hvu
    · rcases hu with ⟨rfl, -⟩ | rfl
      · cases hvu
      · exact (Option.some.inj hvu).symm
  subst huu; subst hl
  obtain ⟨hst, hcurl⟩ := hreq _ (curlRequest_objectUrl hbucket hregion key position data.length lines)
  rw [hok.2] at hst
  replace hst : _ = 206 := hst.symm
  obtain ⟨bs, hobj, hbytes⟩ := LeanS3Kraken.Properties.readRange_exact s3 st bucket key position data.length hn (lines.map parseHeader)
    (by intro p hp; obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hp; exact hr l hl) _ rfl chunks hcurl
    (receive data.length chunks) (by rw [finishRead, ite_eq_left hst])
  refine ⟨bs, hobj, ⟨rest, by rw [hbytes]⟩, ?_⟩
  rw [← hbytes, hax]
  have : (receive data.length chunks).length ≤ data.length := by
    have hle := hrl; rw [List.length_append] at hle; omega
  simp only [BitVec.toInt_eq_toNat_bmod, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Int.bmod]
  split <;> omega

end LeanS3Kraken.Refinement
