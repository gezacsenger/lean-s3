module

/-
The compiled `hex_encode` (`kraken/pinned/hex_encode.S`), linked right after
`pure_uri_encode_path`.

`hex_encode_correct`: it writes the lowercase hex digits of its input and a terminator.
`hx_N` runs one stretch of code from the `N`th directive of the linked program.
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

/-- The instructions of `kraken/pinned/hex_encode.S`. -/
def hexEncodeAsm : Program := ⸨prog|
hex_encode:
  test %rsi, %rsi
  je L458b
  mov $0x0, %eax
  lea 0x5db4(%rip), %r8
L4560:
  movzbl (%rdi, %rax, 1), %ecx
  shr $0x4, %cl
  and $0xf, %ecx
  movzbl (%r8, %rcx, 1), %ecx
  mov %cl, (%rdx, %rax, 2)
  movzbl (%rdi, %rax, 1), %ecx
  and $0xf, %ecx
  movzbl (%r8, %rcx, 1), %ecx
  mov %cl, 0x1(%rdx, %rax, 2)
  add $0x1, %rax
  cmp %rax, %rsi
  jne L4560
L458b:
  movb $0x0, (%rdx, %rsi, 2)
  ret⸩

/-- What `hex_encode` leaves alone. -/
structure Hx (t u : MachineData) : Prop where
  rbx : u.regs.rbx = t.regs.rbx
  rbp : u.regs.rbp = t.regs.rbp
  rsp : u.regs.rsp = t.regs.rsp
  rsi : u.regs.rsi = t.regs.rsi
  rdi : u.regs.rdi = t.regs.rdi
  rdx : u.regs.rdx = t.regs.rdx
  r12 : u.regs.r12 = t.regs.r12
  r13 : u.regs.r13 = t.regs.r13
  r14 : u.regs.r14 = t.regs.r14
  r15 : u.regs.r15 = t.regs.r15
  df : u.df = t.df

theorem Hx.trans {t u v : MachineData} (a : Hx t u) (b : Hx u v) : Hx t v :=
  ⟨b.rbx.trans a.rbx, b.rbp.trans a.rbp, b.rsp.trans a.rsp, b.rsi.trans a.rsi, b.rdi.trans a.rdi, b.rdx.trans a.rdx,
    b.r12.trans a.r12, b.r13.trans a.r13, b.r14.trans a.r14, b.r15.trans a.r15, b.df.trans a.df⟩

theorem hx_r8 {ext : Program} [WellFormedLayout (readRangeAsm ++ ext)] {t : MachineData} {v : _} {pc : Int64}
    {post : MachineState → Prop}
    (h : ∀ u : MachineData, Hx t u → u.regs.rax = t.regs.rax → u.dmem = t.dmem → u.regs.r8 = v → Runs ext u pc post) :
    Runs ext { t with regs := { t.regs with r8 := v } } pc post :=
  h _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl

theorem times2 (x : BitVec 64) : BitVec.ofInt 64 (x.toInt * 2) = x * 2#64 := by
  rw [BitVec.ofInt_mul, BitVec.ofInt_toInt]; rfl

private theorem hx_335 (ext : Program) [WellFormedLayout (readRangeAsm ++ Link (hexEncodeAsm ++ ext))] (t : MachineData) (post : MachineState → Prop)
    (h0 : t.regs.rsi.toBitVec ≠ 0#64)
    (h : ∀ u, Hx t u → u.dmem = t.dmem → u.regs.rax.toBitVec = 0#64 → Runs (Link (hexEncodeAsm ++ ext)) u (pcAt (Link (hexEncodeAsm ++ ext)) 338) post) :
    Runs (Link (hexEncodeAsm ++ ext)) t (pcAt (Link (hexEncodeAsm ++ ext)) 334) post := by
  sym =>
  kstep 2
  tactic =>
  refine all_ite (fun hc => ?_) (fun hc => ?_)
  · simp (config := { zetaDelta := true }) at hc
    exact absurd (by simpa using hc) h0
  · simp (config := { zetaDelta := true }) at hc
    show Runs (Link (hexEncodeAsm ++ ext)) _ (pcAt (Link (hexEncodeAsm ++ ext)) 337) post
    sym =>
    kstep 1
    tactic => exact h _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl (by simp (config := { zetaDelta := true }))

private theorem hx_338 (ext : Program) [WellFormedLayout (readRangeAsm ++ Link (hexEncodeAsm ++ ext))] (t : MachineData) (post : MachineState → Prop)
    (h : ∀ u, Hx t u → u.dmem = t.dmem → u.regs.rax = t.regs.rax → u.regs.r8.toBitVec = (pcAt (Link (hexEncodeAsm ++ ext)) 339).toBitVec + 0x5db4#64 → Runs (Link (hexEncodeAsm ++ ext)) u (pcAt (Link (hexEncodeAsm ++ ext)) 339) post) :
    Runs (Link (hexEncodeAsm ++ ext)) t (pcAt (Link (hexEncodeAsm ++ ext)) 338) post := by
  sym =>
  kstep 1
  tactic =>
  refine hx_r8 (t := t) fun v g1 g2 g3 g4 => h v g1 g3 g2 ?_
  rw [g4]
  simp; try bv_omega

private theorem hx_339 (ext : Program) [WellFormedLayout (readRangeAsm ++ Link (hexEncodeAsm ++ ext))] (t : MachineData) (post : MachineState → Prop) (c : UInt8) (R : Mem 64 → Prop)
    (hm : t.dmem =⋆ Eq ([c].At (t.regs.rdi.toBitVec + t.regs.rax.toBitVec)) ⋆ R)
    (h : ∀ u, Hx t u → u.dmem = t.dmem → u.regs.rax = t.regs.rax → u.regs.r8 = t.regs.r8 → u.regs.rcx.toBitVec = (c >>> 4).toBitVec.setWidth 64 → Runs (Link (hexEncodeAsm ++ ext)) u (pcAt (Link (hexEncodeAsm ++ ext)) 343) post) :
    Runs (Link (hexEncodeAsm ++ ext)) t (pcAt (Link (hexEncodeAsm ++ ext)) 339) post := by
  have hz : BitVec.ofInt 8 (Int.ofBytes [c]) = c.toBitVec := by
    have := c.toNat_lt
    apply BitVec.eq_of_toNat_eq; simp [Int.ofBytes]; try omega
  have hv : (Int.ofBytes [c]) = (c.toBitVec.toNat : Int) := by simp [Int.ofBytes]
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }); exact hm
  case h_len => exact rfl
  kstep 2
  tactic =>
  refine h _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl ?_
  simp (config := { zetaDelta := true }) [hz, hv, -UInt8.toNat_toBitVec]
  generalize c.toBitVec = x
  revert x
  decide +kernel

private theorem hx_345 (ext : Program) [WellFormedLayout (readRangeAsm ++ Link (hexEncodeAsm ++ ext))] (t : MachineData) (post : MachineState → Prop) (c : UInt8) (R : Mem 64 → Prop)
    (hm : t.dmem =⋆ Eq ([c].At (t.regs.rdi.toBitVec + t.regs.rax.toBitVec)) ⋆ R)
    (h : ∀ u, Hx t u → u.dmem = t.dmem → u.regs.rax = t.regs.rax → u.regs.r8 = t.regs.r8 → u.regs.rcx.toBitVec = (c &&& 0xF).toBitVec.setWidth 64 → Runs (Link (hexEncodeAsm ++ ext)) u (pcAt (Link (hexEncodeAsm ++ ext)) 347) post) :
    Runs (Link (hexEncodeAsm ++ ext)) t (pcAt (Link (hexEncodeAsm ++ ext)) 345) post := by
  have hz : BitVec.ofInt 8 (Int.ofBytes [c]) = c.toBitVec := by
    have := c.toNat_lt
    apply BitVec.eq_of_toNat_eq; simp [Int.ofBytes]; try omega
  have hv : (Int.ofBytes [c]) = (c.toBitVec.toNat : Int) := by simp [Int.ofBytes]
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }); exact hm
  case h_len => exact rfl
  kstep 1
  tactic =>
  refine h _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl ?_
  simp (config := { zetaDelta := true }) [hz, hv, -UInt8.toNat_toBitVec]
  generalize c.toBitVec = x
  revert x
  decide +kernel

private theorem hx_343 (ext : Program) [WellFormedLayout (readRangeAsm ++ Link (hexEncodeAsm ++ ext))] (t : MachineData) (post : MachineState → Prop) (d : UInt8) (R : Mem 64 → Prop)
    (hm : t.dmem =⋆ Eq ([d].At (t.regs.r8.toBitVec + t.regs.rcx.toBitVec)) ⋆ (Owned 1 (t.regs.rdx.toBitVec + t.regs.rax.toBitVec * 2#64) ⋆ R))
    (h : ∀ u, Hx t u → u.regs.rax = t.regs.rax → u.regs.r8 = t.regs.r8 →
      (u.dmem =⋆ Eq ([d].At (t.regs.rdx.toBitVec + t.regs.rax.toBitVec * 2#64)) ⋆ (Eq ([d].At (t.regs.r8.toBitVec + t.regs.rcx.toBitVec)) ⋆ R)) → Runs (Link (hexEncodeAsm ++ ext)) u (pcAt (Link (hexEncodeAsm ++ ext)) 345) post) :
    Runs (Link (hexEncodeAsm ++ ext)) t (pcAt (Link (hexEncodeAsm ++ ext)) 343) post := by
  have h1 := hm
  obtain ⟨b, hb, hm⟩ := Owned.elim (mem_perm (Q := Owned 1 (t.regs.rdx.toBitVec + t.regs.rax.toBitVec * 2#64) ⋆ (Eq ([d].At (t.regs.r8.toBitVec + t.regs.rcx.toBitVec)) ⋆ R)) hm (by ac_rfl))
  have hst := Mem.storeInt_sep _ 1 _ _ _ ⟨hm, hb⟩ (d.toBitVec).toInt
  rw [byte_toBytes] at hst
  have hz : BitVec.ofInt 8 (Int.ofBytes [d]) = d.toBitVec := by
    have := d.toNat_lt
    apply BitVec.eq_of_toNat_eq; simp [Int.ofBytes]; try omega
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }); exact h1
  case h_len => exact rfl
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, times2]; exact hm
  case h_len => exact hb
  kstep 0
  tactic =>
  refine h _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl ?_
  simp (config := { zetaDelta := true }) [hz, wrap, times2]
  exact hst

private theorem hx_347 (ext : Program) [WellFormedLayout (readRangeAsm ++ Link (hexEncodeAsm ++ ext))] (t : MachineData) (post : MachineState → Prop) (d : UInt8) (R : Mem 64 → Prop)
    (hm : t.dmem =⋆ Eq ([d].At (t.regs.r8.toBitVec + t.regs.rcx.toBitVec)) ⋆ (Owned 1 (t.regs.rdx.toBitVec + t.regs.rax.toBitVec * 2#64 + 1#64) ⋆ R))
    (h : ∀ u, Hx t u → u.regs.rax = t.regs.rax → u.regs.r8 = t.regs.r8 →
      (u.dmem =⋆ Eq ([d].At (t.regs.rdx.toBitVec + t.regs.rax.toBitVec * 2#64 + 1#64)) ⋆ (Eq ([d].At (t.regs.r8.toBitVec + t.regs.rcx.toBitVec)) ⋆ R)) → Runs (Link (hexEncodeAsm ++ ext)) u (pcAt (Link (hexEncodeAsm ++ ext)) 349) post) :
    Runs (Link (hexEncodeAsm ++ ext)) t (pcAt (Link (hexEncodeAsm ++ ext)) 347) post := by
  have h1 := hm
  obtain ⟨b, hb, hm⟩ := Owned.elim (mem_perm (Q := Owned 1 (t.regs.rdx.toBitVec + t.regs.rax.toBitVec * 2#64 + 1#64) ⋆ (Eq ([d].At (t.regs.r8.toBitVec + t.regs.rcx.toBitVec)) ⋆ R)) hm (by ac_rfl))
  have hst := Mem.storeInt_sep _ 1 _ _ _ ⟨hm, hb⟩ (d.toBitVec).toInt
  rw [byte_toBytes] at hst
  have hz : BitVec.ofInt 8 (Int.ofBytes [d]) = d.toBitVec := by
    have := d.toNat_lt
    apply BitVec.eq_of_toNat_eq; simp [Int.ofBytes]; try omega
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }); exact h1
  case h_len => exact rfl
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [wrap, times2]; exact hm
  case h_len => exact hb
  kstep 0
  tactic =>
  refine h _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl ?_
  simp (config := { zetaDelta := true }) [hz, wrap, times2]
  exact hst

private theorem hx_349 (ext : Program) [WellFormedLayout (readRangeAsm ++ Link (hexEncodeAsm ++ ext))] (t : MachineData) (post : MachineState → Prop)
    (hy : t.regs.rsi.toBitVec = t.regs.rax.toBitVec + 1#64 → ∀ u, Hx t u → u.dmem = t.dmem → Runs (Link (hexEncodeAsm ++ ext)) u (pcAt (Link (hexEncodeAsm ++ ext)) 352) post)
    (hn : t.regs.rsi.toBitVec ≠ t.regs.rax.toBitVec + 1#64 → ∀ u, Hx t u → u.dmem = t.dmem → u.regs.r8 = t.regs.r8 →
      u.regs.rax.toBitVec = t.regs.rax.toBitVec + 1#64 → Runs (Link (hexEncodeAsm ++ ext)) u (pcAt (Link (hexEncodeAsm ++ ext)) 339) post) :
    Runs (Link (hexEncodeAsm ++ ext)) t (pcAt (Link (hexEncodeAsm ++ ext)) 349) post := by
  have hx : ∀ (a : BitVec 64) (b : UInt64), a - BitVec.ofNat 64 ((1 + b.toNat) % 18446744073709551616) = 0#64 ↔ a = b.toBitVec + 1#64 := by
    intro a b
    have e : BitVec.ofNat 64 ((1 + b.toNat) % 18446744073709551616) = b.toBitVec + 1#64 := by
      apply BitVec.eq_of_toNat_eq; simp; omega
    rw [e]; constructor <;> intro h <;> bv_omega
  sym =>
  kstep 3
  tactic =>
  refine all_ite (fun hc => ?_) (fun hc => ?_)
  · simp (config := { zetaDelta := true }) [wrap] at hc
    exact hn (fun e => absurd ((hx _ _).mpr e) (by simpa using hc)) _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl (by simp (config := { zetaDelta := true }); try bv_omega)
  · simp (config := { zetaDelta := true }) [wrap] at hc
    exact hy ((hx _ _).mp (by simpa using hc)) _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl

private theorem hx_352 (ext : Program) [WellFormedLayout (readRangeAsm ++ Link (hexEncodeAsm ++ ext))] (t : MachineData) (post : MachineState → Prop) (ra : Int64) (R : Mem 64 → Prop)
    (hm : t.dmem =⋆ Owned 1 (t.regs.rdx.toBitVec + t.regs.rsi.toBitVec * 2#64) ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ R))
    (h : ∀ u, SavedRegs t u → u.df = t.df → u.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 →
      (u.dmem =⋆ Eq ([0].At (t.regs.rdx.toBitVec + t.regs.rsi.toBitVec * 2#64)) ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ R)) → post ⟨u, ra⟩) :
    Runs (Link (hexEncodeAsm ++ ext)) t (pcAt (Link (hexEncodeAsm ++ ext)) 352) post := by
  obtain ⟨b, hb, hm⟩ := Owned.elim hm
  have hst := Mem.storeInt_sep _ 1 _ _ _ ⟨hm, hb⟩ ((0 : UInt8).toBitVec).toInt
  rw [byte_toBytes] at hst
  have h4 := mem_perm (Q := RetCell ra t.regs.rsp.toBitVec ⋆ (Eq ([0].At (t.regs.rdx.toBitVec + t.regs.rsi.toBitVec * 2#64)) ⋆ R)) hst (by ac_rfl)
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [times2]; exact hm
  case h_len => exact hb
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [times2]; exact h4
  case h_len => exact Int.toBytes_length 8 _
  kstep 0
  tactic =>
  rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl ra.toBitVec, Int64.ofBitVec_toBitVec]
  refine .done _ (h _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl (by simp (config := { zetaDelta := true }) [wrap]) ?_)
  simp (config := { zetaDelta := true }) [times2]
  exact hst

/-- The table `hex_encode` reads. -/
def hexLowers : List UInt8 := ascii "0123456789abcdef"

theorem lower_digit : ∀ x : BitVec 4, hexLowers[x.toNat]? = some (hexLower ⟨x.setWidth 8⟩) := by decide +kernel
theorem lower_hi : ∀ x : BitVec 8, hexLower (UInt8.ofNat (x.toNat / 16)) = hexLower ((⟨x⟩ : UInt8) >>> 4) := by decide +kernel
theorem lower_lo : ∀ x : BitVec 8, hexLower (UInt8.ofNat (x.toNat % 16)) = hexLower ((⟨x⟩ : UInt8) &&& 0xF) := by decide +kernel

theorem lower_at (n : BitVec 8) (hn : n.toNat < 16) (p : BitVec 64) :
    ∃ F, Eq (hexLowers.At p) = Eq ([hexLower ⟨n⟩].At (p + n.setWidth 64)) ⋆ F := by
  have hd := lower_digit (n.setWidth 4)
  have e1 : (n.setWidth 4).toNat = n.toNat := by simp; omega
  have e2 : (n.setWidth 4).setWidth 8 = n := by apply BitVec.eq_of_toNat_eq; simp; omega
  rw [e1, e2] at hd
  obtain ⟨hl, hg⟩ := List.getElem?_eq_some_iff.mp hd
  have hs : hexLowers = hexLowers.take n.toNat ++ hexLower ⟨n⟩ :: hexLowers.drop (n.toNat + 1) := by
    rw [← hg, List.getElem_cons_drop, List.take_append_drop]
  have h16 : hexLowers.length = 16 := by decide
  have ht : (hexLowers.take n.toNat).length = n.toNat := by rw [List.length_take]; omega
  have hp : BitVec.ofNat 64 n.toNat = n.setWidth 64 := by apply BitVec.eq_of_toNat_eq; simp
  have h := at_mid (hexLowers.take n.toNat) (hexLowers.drop (n.toNat + 1)) (hexLower ⟨n⟩) p (by rw [← hs, h16]; decide)
  rw [← hs, ht, hp] at h
  exact ⟨_, h⟩

theorem hex_length (bs : List UInt8) : (bytesToHexLower bs).length = 2 * bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => rw [show b :: bs = [b] ++ bs from rfl, bytesToHexLower, List.flatMap_append, List.length_append]; simp [bytesToHexLower] at ih ⊢; omega

theorem hex_snoc (bs : List UInt8) (c : UInt8) :
    bytesToHexLower (bs ++ [c]) = bytesToHexLower bs ++ [hexLower (c >>> 4)] ++ [hexLower (c &&& 0xF)] := by
  rw [bytesToHexLower, List.flatMap_append, ← bytesToHexLower]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, List.cons_append, List.nil_append]
  rw [show c.toNat = c.toBitVec.toNat from rfl, lower_hi, lower_lo]

/-- The loop: `done` is written and `c :: rest` is left. -/
theorem hx_loop (ext : Program) [WellFormedLayout (readRangeAsm ++ Link (hexEncodeAsm ++ ext))] (post : MachineState → Prop)
    (bs : List UInt8) (ip out tbl : BitVec 64) (F : Mem 64 → Prop) (hlen : bs.length < 2 ^ 32) (t0 : MachineData)
    (h0 : t0.regs.rdi.toBitVec = ip ∧ t0.regs.rdx.toBitVec = out ∧ t0.regs.rsi.toBitVec = .ofNat 64 bs.length)
    (hk : ∀ u, Hx t0 u → (u.dmem =⋆ Eq ((bytesToHexLower bs).At out) ⋆ (Owned 1 (out + .ofNat 64 (2 * bs.length)) ⋆
      (Eq (bs.At ip) ⋆ (Eq (hexLowers.At tbl) ⋆ F)))) → Runs (Link (hexEncodeAsm ++ ext)) u (pcAt (Link (hexEncodeAsm ++ ext)) 352) post) :
    ∀ (rest : List UInt8) (c : UInt8) (done : List UInt8) (t : MachineData), bs = done ++ c :: rest → Hx t0 t →
      t.regs.rax.toBitVec = .ofNat 64 done.length → t.regs.r8.toBitVec = tbl →
      (t.dmem =⋆ Eq ((bytesToHexLower done).At out) ⋆ (Owned (2 * rest.length + 3) (out + .ofNat 64 (2 * done.length)) ⋆
        (Eq (bs.At ip) ⋆ (Eq (hexLowers.At tbl) ⋆ F)))) →
      Runs (Link (hexEncodeAsm ++ ext)) t (pcAt (Link (hexEncodeAsm ++ ext)) 339) post := by
  obtain ⟨ei, eo, en⟩ := h0
  -- one round, up to the test
  have round : ∀ (c : UInt8) (rest done : List UInt8) (t : MachineData), bs = done ++ c :: rest → Hx t0 t →
      t.regs.rax.toBitVec = .ofNat 64 done.length → t.regs.r8.toBitVec = tbl →
      (t.dmem =⋆ Eq ((bytesToHexLower done).At out) ⋆ (Owned (2 * rest.length + 3) (out + .ofNat 64 (2 * done.length)) ⋆
        (Eq (bs.At ip) ⋆ (Eq (hexLowers.At tbl) ⋆ F)))) →
      (∀ u, Hx t0 u → u.regs.rax.toBitVec = .ofNat 64 done.length → u.regs.r8.toBitVec = tbl →
        (u.dmem =⋆ Eq ((bytesToHexLower (done ++ [c])).At out) ⋆ (Owned (2 * rest.length + 1) (out + .ofNat 64 (2 * (done ++ [c]).length)) ⋆
          (Eq (bs.At ip) ⋆ (Eq (hexLowers.At tbl) ⋆ F)))) → Runs (Link (hexEncodeAsm ++ ext)) u (pcAt (Link (hexEncodeAsm ++ ext)) 349) post) →
      Runs (Link (hexEncodeAsm ++ ext)) t (pcAt (Link (hexEncodeAsm ++ ext)) 339) post := by
    intro c rest done t hb r hax h8 hm next
    have hl : bs.length = done.length + (rest.length + 1) := by rw [hb]; simp
    have hin := at_mid done rest c ip (by rw [← hb]; omega)
    rw [← hb] at hin
    obtain ⟨X, hX⟩ : ∃ X, Eq (bs.At ip) = Eq ([c].At (ip + .ofNat 64 done.length)) ⋆ X := ⟨_, hin⟩
    obtain ⟨a, ha⟩ : ∃ a, a = out + .ofNat 64 (2 * done.length) := ⟨_, rfl⟩
    have h2 : BitVec.ofNat 64 done.length * 2#64 = .ofNat 64 (2 * done.length) := by
      rw [Nat.mul_comm, BitVec.ofNat_mul]
    have ho : Owned (2 * rest.length + 3) a = Owned 1 a ⋆ (Owned 1 (a + 1#64) ⋆ Owned (2 * rest.length + 1) (a + 2#64)) := by
      rw [show 2 * rest.length + 3 = 1 + (1 + (2 * rest.length + 1)) from by omega, Owned.split 1 _ _ (by omega),
        Owned.split 1 _ _ (by omega), show BitVec.ofNat 64 1 = 1#64 from rfl, add_add a 1#64 1#64 2#64 rfl]
    rw [← ha, ho] at hm
    have ai : ∀ u, Hx t0 u → u.regs.rax.toBitVec = .ofNat 64 done.length → u.regs.rdi.toBitVec + u.regs.rax.toBitVec = ip + .ofNat 64 done.length := by
      intro u ru hu; rw [ru.rdi, ei, hu]
    have ao : ∀ u, Hx t0 u → u.regs.rax.toBitVec = .ofNat 64 done.length → u.regs.rdx.toBitVec + u.regs.rax.toBitVec * 2#64 = a := by
      intro u ru hu; rw [ru.rdx, eo, hu, h2, ha]
    -- the first digit
    refine hx_339 ext t post c (X ⋆ (Eq ((bytesToHexLower done).At out) ⋆ ((Owned 1 a ⋆ (Owned 1 (a + 1#64) ⋆ Owned (2 * rest.length + 1) (a + 2#64))) ⋆ (Eq (hexLowers.At tbl) ⋆ F))))
      (by rw [ai t r hax]; exact mem_perm hm (by rw [hX]; ac_rfl)) fun u ku um ux u8 uc => ?_
    have ru := r.trans ku
    have hux : u.regs.rax.toBitVec = .ofNat 64 done.length := by rw [ux]; exact hax
    obtain ⟨F1, hF1⟩ := lower_at (c >>> 4).toBitVec (hi_lt c.toBitVec) tbl
    rw [show (⟨(c >>> 4).toBitVec⟩ : UInt8) = c >>> 4 from rfl] at hF1
    have e1 : u.regs.r8.toBitVec + u.regs.rcx.toBitVec = tbl + (c >>> 4).toBitVec.setWidth 64 := by rw [u8, h8, uc]
    refine hx_343 ext u post (hexLower (c >>> 4)) (Eq (bs.At ip) ⋆ (Eq ((bytesToHexLower done).At out) ⋆ ((Owned 1 (a + 1#64) ⋆ Owned (2 * rest.length + 1) (a + 2#64)) ⋆ (F1 ⋆ F))))
      (by rw [e1, ao u ru hux, um]; exact mem_perm hm (by rw [hF1]; ac_rfl)) fun v kv vx v8 vm => ?_
    rw [e1, ao u ru hux] at vm
    replace vm := mem_perm (Q := Eq (bs.At ip) ⋆ (Eq ([hexLower (c >>> 4)].At a) ⋆ (Eq ((bytesToHexLower done).At out) ⋆ ((Owned 1 (a + 1#64) ⋆ Owned (2 * rest.length + 1) (a + 2#64)) ⋆ (Eq (hexLowers.At tbl) ⋆ F))))) vm
      (by rw [hF1]; ac_rfl)
    have rv := ru.trans kv
    have hvx : v.regs.rax.toBitVec = .ofNat 64 done.length := by rw [vx]; exact hux
    -- the second digit
    refine hx_345 ext v post c (X ⋆ (Eq ([hexLower (c >>> 4)].At a) ⋆ (Eq ((bytesToHexLower done).At out) ⋆ ((Owned 1 (a + 1#64) ⋆ Owned (2 * rest.length + 1) (a + 2#64)) ⋆ (Eq (hexLowers.At tbl) ⋆ F)))))
      (by rw [ai v rv hvx]; exact mem_perm vm (by rw [hX]; ac_rfl)) fun x kx xm xx x8 xc => ?_
    have rx := rv.trans kx
    have hxx : x.regs.rax.toBitVec = .ofNat 64 done.length := by rw [xx]; exact hvx
    obtain ⟨F2, hF2⟩ := lower_at (c &&& 0xF).toBitVec (lo_lt c.toBitVec) tbl
    rw [show (⟨(c &&& 0xF).toBitVec⟩ : UInt8) = c &&& 0xF from rfl] at hF2
    have e8 : x.regs.r8.toBitVec = tbl := by rw [x8, v8, u8, h8]
    have e2 : x.regs.r8.toBitVec + x.regs.rcx.toBitVec = tbl + (c &&& 0xF).toBitVec.setWidth 64 := by rw [e8, xc]
    refine hx_347 ext x post (hexLower (c &&& 0xF)) (Eq (bs.At ip) ⋆ (Eq ([hexLower (c >>> 4)].At a) ⋆ (Eq ((bytesToHexLower done).At out) ⋆ (Owned (2 * rest.length + 1) (a + 2#64) ⋆ (F2 ⋆ F)))))
      (by rw [e2, ao x rx hxx, xm]; exact mem_perm vm (by rw [hF2]; ac_rfl)) fun y ky yx y8 ym => ?_
    rw [e2, ao x rx hxx] at ym
    refine next y (rx.trans ky) (by rw [yx]; exact hxx) (by rw [y8]; exact e8) (mem_perm ym ?_)
    have l1 : (bytesToHexLower done ++ [hexLower (c >>> 4)]).length = 2 * done.length + 1 := by simp [hex_length]
    have a2 : out + BitVec.ofNat 64 (2 * (done ++ [c]).length) = a + 2#64 := by
      rw [ha, List.length_append, show 2 * (done.length + [c].length) = 2 * done.length + 2 from by simp; omega, BitVec.ofNat_add, BitVec.add_assoc]
    have a1 : out + BitVec.ofNat 64 (2 * done.length + 1) = a + 1#64 := by rw [ha, BitVec.ofNat_add, BitVec.add_assoc]
    rw [hex_snoc, Mem.At_append_sep _ _ _ (by rw [l1]; simp; omega), l1, Mem.At_append_sep _ _ _ (by rw [hex_length]; simp; omega), hex_length, ← ha, a1, a2, hF2]
    ac_rfl
  intro rest
  induction rest with
  | nil =>
    intro c done t hb r hax h8 hm
    refine round c [] done t hb r hax h8 hm fun u ru ux u8 um => ?_
    rw [← hb, show 2 * ([] : List UInt8).length + 1 = 1 from rfl] at um
    refine hx_349 ext u post (fun _ v kv vm => hk v (ru.trans kv) (by rw [vm]; exact um)) (fun h => absurd ?_ h)
    rw [ru.rsi, en, ux, hb, List.length_append, BitVec.ofNat_add]; rfl
  | cons c' rest ih =>
    intro c done t hb r hax h8 hm
    have hb2 : bs = (done ++ [c]) ++ c' :: rest := by rw [hb]; simp
    refine round c (c' :: rest) done t hb r hax h8 hm fun u ru ux u8 um => ?_
    refine hx_349 ext u post (fun h => absurd h ?_) (fun _ v kv vm v8 vx => ?_)
    · have hl : bs.length = done.length + (rest.length + 2) := by rw [hb]; simp
      rw [ru.rsi, en, ux]
      clear hm um
      intro h; rw [hl] at h hlen; bv_omega
    · refine ih c' (done ++ [c]) v hb2 (ru.trans kv) ?_ (by rw [v8]; exact u8) (by rw [vm]; exact um)
      rw [vx, ux, List.length_append, BitVec.ofNat_add]; rfl

set_option maxRecDepth 8000 in
theorem hex_entry (ext : Program) [WellFormedLayout (readRangeAsm ++ Link (hexEncodeAsm ++ ext))] :
    entry (Link (hexEncodeAsm ++ ext)) "hex_encode" = pcAt (Link (hexEncodeAsm ++ ext)) 334 :=
  Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf (by rfl))

/-- What `hex_encode` does. -/
def HexEncodes (w : World) (ext : Program) [WellFormedLayout (readRangeAsm ++ ext)] (d : Nat) : Prop :=
  ∀ bs : List UInt8, 0 < bs.length → bs.length < 2 ^ 32 → FnAt ext w.lib d (entry ext "hex_encode")
    (fun t P => t.regs.rsi.toBitVec = .ofNat 64 bs.length ∧
      P = Eq (bs.At t.regs.rdi.toBitVec) ⋆ Owned (2 * bs.length + 1) t.regs.rdx.toBitVec)
    (fun t _ Q => Q = Eq (bs.At t.regs.rdi.toBitVec) ⋆ Eq ((bytesToHexLower bs ++ [0]).At t.regs.rdx.toBitVec))

/-- **The compiled `hex_encode` writes the lowercase hex digits of its input.** -/
theorem hex_encode_correct (ext : Program) [WellFormedLayout (readRangeAsm ++ Link (hexEncodeAsm ++ ext))] (w : World) (d : Nat)
    (hhex : ∃ L, w.lib = Eq (hexLowers.At ((pcAt (Link (hexEncodeAsm ++ ext)) 339).toBitVec + 0x5db4#64)) ⋆ L) :
    HexEncodes w (Link (hexEncodeAsm ++ ext)) d := by
  obtain ⟨L, hL⟩ := hhex
  intro bs h0 hlen t ra P R ⟨en, hP⟩ ⟨hal, hdf, hm⟩
  subst hP
  rw [hex_entry]
  obtain ⟨c, rest, hb⟩ : ∃ c rest, bs = c :: rest := by
    cases bs with
    | nil => simp at h0
    | cons c rest => exact ⟨c, rest, rfl⟩
  have hl : bs.length = rest.length + 1 := by rw [hb]; rfl
  rw [hL] at hm
  refine hx_335 ext t _ (by rw [en]; intro h; have := congrArg BitVec.toNat h; simp at this; omega) fun u ku um ux => ?_
  refine hx_338 ext u _ fun v kv vm vx v8 => ?_
  have rv := ku.trans kv
  refine hx_loop ext _ bs t.regs.rdi.toBitVec t.regs.rdx.toBitVec _ (L ⋆ (R ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ Reserve d t.regs.rsp.toBitVec))) hlen v
    ⟨by rw [rv.rdi], by rw [rv.rdx], by rw [rv.rsi]; exact en⟩ (fun x kx xm => ?_) rest c [] v hb
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by rw [vx, ux]; rfl) v8 ?_
  · have rx := rv.trans kx
    have h2 : BitVec.ofNat 64 bs.length * 2#64 = .ofNat 64 (2 * bs.length) := by rw [Nat.mul_comm, BitVec.ofNat_mul]
    have ea : x.regs.rdx.toBitVec + x.regs.rsi.toBitVec * 2#64 = t.regs.rdx.toBitVec + .ofNat 64 (2 * bs.length) := by rw [rx.rdx, rx.rsi, en, h2]
    refine hx_352 ext x _ ra (Eq ((bytesToHexLower bs).At t.regs.rdx.toBitVec) ⋆ (Eq (bs.At t.regs.rdi.toBitVec) ⋆ (w.lib ⋆ (R ⋆ Reserve d t.regs.rsp.toBitVec))))
      (by rw [ea, rx.rsp, hL]; exact mem_perm xm (by ac_rfl)) fun y sy dy ry ym => ?_
    rw [ea, rx.rsp] at ym
    refine ⟨rfl, _, rfl, by rw [ry, rx.rsp]; rfl, dy.trans (rx.df.trans hdf), ?_, ?_⟩
    · exact ⟨sy.1.trans rx.rbx, sy.2.1.trans rx.rbp, sy.2.2.1.trans rx.r12, sy.2.2.2.1.trans rx.r13, sy.2.2.2.2.1.trans rx.r14, sy.2.2.2.2.2.trans rx.r15⟩
    · refine Owned.intro (bs := Int.toBytes 8 ra.toBitVec.toInt) (mem_perm (Q := RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve d t.regs.rsp.toBitVec ⋆
        ((Eq (bs.At t.regs.rdi.toBitVec) ⋆ Eq ((bytesToHexLower bs ++ [0]).At t.regs.rdx.toBitVec)) ⋆ (w.lib ⋆ R)))) ym ?_) (Int.toBytes_length 8 _)
      rw [Mem.At_append_sep _ [0] _ (by rw [hex_length]; simp; omega), hex_length]
      ac_rfl
  · rw [vm, um]
    refine mem_perm hm ?_
    rw [show bytesToHexLower ([] : List UInt8) = [] from rfl, at_nil, show 2 * bs.length + 1 = 2 * rest.length + 3 from by omega,
      show t.regs.rdx.toBitVec + BitVec.ofNat 64 (2 * ([] : List UInt8).length) = t.regs.rdx.toBitVec from by simp, emp_sep]
    ac_rfl

end LeanS3Kraken.Refinement
