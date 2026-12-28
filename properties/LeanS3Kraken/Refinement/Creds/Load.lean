module

/-
`load_creds_correct`: the compiled `load_creds` fills in the struct from the environment, or
returns an error message.
-/
import Kraken.SeparationTactics
import Kraken.Tactics
import Kraken.X64.Parser
import Kraken.X64.Sep
import Std.Tactic.BVDecide
public import LeanS3Kraken.Refinement.Creds.Steps
public import LeanS3Kraken.Refinement.Pool.Acquire

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Parser Kraken.X64.Stack Kraken.X64.SysV Std.ExtHashMap

@[expose] public section

namespace LeanS3Kraken.Refinement

open LeanS3Kraken.Spec LeanS3Kraken.Implementation LeanS3Kraken.Assumptions

theorem copy_frame (d : Nat) (S : BitVec 64) (hd : d ≤ 2 ^ 34) :
    Reserve (d + 0x20) (S + 0x18#64) = Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x8#64) ⋆ Owned 8 (S + 0x10#64)))) := by
  have a0 : S + 0x18#64 - BitVec.ofNat 64 (d + 0x20) = S - 8#64 - BitVec.ofNat 64 d := by
    rw [BitVec.ofNat_add]; bv_omega
  have a1 : S - 8#64 - BitVec.ofNat 64 d + BitVec.ofNat 64 d = S - 8#64 := BitVec.sub_add_cancel _ _
  have a2 : S - 8#64 + BitVec.ofNat 64 8 = S := by bv_omega
  have a3 : S + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 = S + 0x10#64 := by bv_omega
  show Owned (d + (8 + (8 + (8 + 8)))) _ = _
  rw [a0, Owned.split d _ _ (by omega), a1, Owned.split 8 _ _ (by omega), a2, Owned.split 8 _ _ (by omega), Owned.split 8 8 _ (by omega), a3]
  simp only [Reserve]; ac_rfl

theorem low_twice (r : BitVec 64) : ((r.setWidth 32).setWidth 64).setWidth 32 = r.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq; simp

/-- The first byte apart from the rest. -/
theorem first_byte (v pad : List UInt8) (n : Nat) (hn : n ≤ 2 ^ 32) (hl : (v ++ 0 :: pad).length = n) (hz : 0 ∉ v) :
    ∃ (c : UInt8) (rest : List UInt8), (c = 0 ↔ v = []) ∧ ∀ p : BitVec 64, Eq ((v ++ 0 :: pad).At p) = Eq ([c].At p) ⋆ Eq (rest.At (p + 1#64)) := by
  obtain ⟨c, rest, h, h0⟩ : ∃ c rest, v ++ 0 :: pad = c :: rest ∧ (c = 0 ↔ v = []) := by
    cases v with
    | nil => exact ⟨_, _, rfl, by simp⟩
    | cons a v => exact ⟨_, _, rfl, by simp only [reduceCtorEq, iff_false]; exact fun e => hz (e ▸ List.mem_cons_self)⟩
  refine ⟨c, rest, h0, fun p => ?_⟩
  rw [h] at hl ⊢
  exact Mem.At_append_sep [c] rest p (by simp at hl ⊢; omega)

theorem LibsCreds.mono {w : World} {ext : Program} [WellFormedLayout (readRangeAsm ++ ext)] {d d' : Nat} (hd : d ≤ d') (hd' : d' ≤ 2 ^ 34)
    (h : LibsCreds w ext d) : LibsCreds w ext d' where
  getenv n := (h.getenv n).mono hd hd'
  strlen_env v hv := (h.strlen_env v hv).mono hd hd'
  memcpy_env v hv := (h.memcpy_env v hv).mono hd hd'

/-- What `copy_env` leaves in the `n` bytes at `D`: `v` and a zero, or, if `r` says that it
    was too long, any bytes. -/
def Copied (v : List UInt8) (n : Nat) (D r : BitVec 64) (Q : Mem 64 → Prop) : Prop :=
  (r.setWidth 32 = 0#32 ∧ ∃ pad : List UInt8, 0 ∉ v ∧ (v ++ 0 :: pad).length = n ∧ Q = Eq ((v ++ 0 :: pad).At D)) ∨
    (r.setWidth 32 ≠ 0#32 ∧ n ≤ v.length ∧ Q = Owned n D)

set_option maxRecDepth 8000 in
theorem copy_run (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled (Keys ext)))))] {w : World} {d : Nat}
    (out : LibsCreds w (Headers (Helpers (Put (Pooled (Keys ext))))) d) (lits : CredsLiterals w ext) (n : Nat) (hn : n ≤ 2 ^ 31) (S D N b bp x12 x13 x14 x15 : BitVec 64) (name : List UInt8) (hN : w.Lit N name)
    (ra : Int64) (R : Mem 64 → Prop) (post : MachineState → Prop)
    (t : MachineData) (hal : S.toNat % 16 = 0) (hs : t.regs.rsp.toBitVec = S + 0x18#64) (hdf : t.df = false) (hcs : CS t b bp x12 x13 x14 x15)
    (hrdi : t.regs.rdi.toBitVec = D) (hrsi : t.regs.rsi.toBitVec = BitVec.ofNat 64 n) (hrdx : t.regs.rdx.toBitVec = N)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (Owned n D ⋆ (w.lib ⋆ (R)))))))))
    (hk : ∀ (s : MachineData) (Q : Mem 64 → Prop), Copied (envValue w name) n D s.regs.rax.toBitVec Q → CS s b bp x12 x13 x14 x15 → s.df = false → s.regs.rsp.toBitVec = S + 0x20#64 →
      (s.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Q ⋆ (w.lib ⋆ (R))))))))) → post ⟨s, ra⟩) :
    Runs (Headers (Helpers (Put (Pooled (Keys ext))))) t (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1313) post := by
  refine cr_1313 ext t S b bp x12 x13 x14 x15 (Reserve d (S - 8#64) ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (Owned n D ⋆ (w.lib ⋆ (R))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t1 hcs hdu hs a1rax a1rdi a1rsi a1rdx a1rcx a1r8 a1r9 hm
  replace hdf := hdu.trans hdf
  rw [hrdx] at a1rdi
  rw [hrsi] at a1rsi
  rw [hrdx] at a1rdx
  rw [hrsi] at hcs
  rw [hrdi] at hcs
  replace hm := mem_perm (Q := Word ((pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1321).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((emp) ⋆ (w.lib ⋆ (Word b S ⋆ (Word bp (S + 0x8#64) ⋆ (Word x12 (S + 0x10#64) ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (Owned n D ⋆ (R)))))))))) hm (by rw [emp_sep]; try ac_rfl)
  refine call_at (P := emp) (R := Word b S ⋆ (Word bp (S + 0x8#64) ⋆ (Word x12 (S + 0x10#64) ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (Owned n D ⋆ (R)))))) (out.getenv name) S (S - 8#64) rfl hal hs hdf (⟨by rw [a1rdi]; exact hN, rfl⟩) hm ?_
  intro t2 Q hQ hsv hdf hs hm
  replace hcs := hcs.saved hsv
  clear hsv
  obtain ⟨hv, hQ⟩ := hQ
  rw [hQ] at hm
  rw [emp_sep] at hm
  replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word b S ⋆ (Word bp (S + 0x8#64) ⋆ (Word x12 (S + 0x10#64) ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (Owned n D ⋆ (R))))))))) hm (by ac_rfl)
  obtain ⟨p, val, hval, hp0, hp1, hz, hl⟩ : ∃ p val, val = envValue w name ∧ (t2.regs.rax.toBitVec = 0#64 → p = (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1324).toBitVec + 0x4acc#64) ∧ (t2.regs.rax.toBitVec ≠ 0#64 → p = t2.regs.rax.toBitVec) ∧ 0 ∉ val ∧ w.Lit p val := by
    by_cases h : t2.regs.rax.toBitVec = 0#64
    · exact ⟨_, [], by
        simp [envValue, (hv.resolve_right (fun g => g.1 h)).2], fun _ => rfl, fun g => absurd h g, by simp, lits.empty⟩
    · obtain ⟨-, val, he, hz, hl⟩ := hv.resolve_left (fun g => h g.1)
      exact ⟨_, val, by simp [envValue, he], fun g => absurd g h, fun _ => rfl, hz, hl⟩
  refine cr_1321 ext t2 S b (BitVec.ofNat 64 n) D x13 x14 x15 _ p rfl hp0 hp1 (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word b S ⋆ (Word bp (S + 0x8#64) ⋆ (Word x12 (S + 0x10#64) ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (Owned n D ⋆ (R)))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t3 hcs hdu hs hrdi2 hm
  replace hdf := hdu.trans hdf
  replace hm := mem_perm (Q := Word ((pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1327).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((emp) ⋆ (w.lib ⋆ (Word b S ⋆ (Word bp (S + 0x8#64) ⋆ (Word x12 (S + 0x10#64) ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (Owned n D ⋆ (R)))))))))) hm (by rw [emp_sep]; try ac_rfl)
  refine call_at (P := emp) (R := Word b S ⋆ (Word bp (S + 0x8#64) ⋆ (Word x12 (S + 0x10#64) ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (Owned n D ⋆ (R)))))) (out.strlen_env val hz) S (S - 8#64) rfl hal hs hdf (⟨by rw [hrdi2]; exact hl, rfl⟩) hm ?_
  intro t4 Q hQ hsv hdf hs hm
  replace hcs := hcs.saved hsv
  clear hsv
  obtain ⟨hlen, hlt, hQ⟩ := hQ
  rw [hQ] at hm
  rw [emp_sep] at hm
  replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word b S ⋆ (Word bp (S + 0x8#64) ⋆ (Word x12 (S + 0x10#64) ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (Owned n D ⋆ (R))))))))) hm (by ac_rfl)
  refine cr_1327 ext t4 S p (BitVec.ofNat 64 n) D x13 x14 x15  (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word b S ⋆ (Word bp (S + 0x8#64) ⋆ (Word x12 (S + 0x10#64) ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (Owned n D ⋆ (R))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t5 hcs hdu hs hrax hmu
  replace hdf := hdu.trans hdf
  rw [← hmu] at hm
  replace hrax := hrax.trans hlen
  have hc : (BitVec.ofNat 64 n).toNat ≤ t4.regs.rax.toBitVec.toNat ↔ n ≤ val.length := by
    rw [hlen, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hlt]
  by_cases h : n ≤ val.length
  · rw [ite_eq_left (hc.mpr h)]
    refine cr_1339 ext t5 S p (BitVec.ofNat 64 n) D x13 x14 x15 (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word b S ⋆ (Word bp (S + 0x8#64) ⋆ (Word x12 (S + 0x10#64) ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (Owned n D ⋆ (R))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
    intro t6 hcs hdu hs a6rax a6rdi a6rsi a6rdx a6rcx a6r8 a6r9 hm
    replace hdf := hdu.trans hdf
    refine cr_1334 ext t6 S b bp x12 x13 x14 x15 ra (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Owned n D ⋆ (R))))) _ hs hcs.2.2.2.1 hcs.2.2.2.2.1 hcs.2.2.2.2.2 (mem_perm hm (by ac_rfl)) ?_
    intro v1 hcv hdv hsv hax hmv
    rw [← hmv] at hm
    replace hm := Owned.intro (n := 8) (mem_perm (Q := Word b S ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word bp (S + 0x8#64) ⋆ (Word x12 (S + 0x10#64) ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (Owned n D ⋆ (R))))))))) hm (by ac_rfl)) (Int.toBytes_length 8 _)
    replace hm := Owned.intro (n := 8) (mem_perm (Q := Word bp (S + 0x8#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word x12 (S + 0x10#64) ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (Owned n D ⋆ (R))))))))) hm (by ac_rfl)) (Int.toBytes_length 8 _)
    replace hm := Owned.intro (n := 8) (mem_perm (Q := Word x12 (S + 0x10#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (Owned n D ⋆ (R))))))))) hm (by ac_rfl)) (Int.toBytes_length 8 _)
    replace hm := Owned.intro (n := 8) (mem_perm (Q := Word ra.toBitVec (S + 0x18#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Owned n D ⋆ (R))))))))) hm (by ac_rfl)) (Int.toBytes_length 8 _)
    exact hk v1 _ (.inr ⟨by rw [hax.trans a6rax]; decide, hval ▸ h, rfl⟩) hcv (hdv.trans hdf) hsv (mem_perm hm (by ac_rfl))
  · rw [ite_eq_right (fun g => h (hc.mp g))]
    obtain ⟨k, hk1⟩ : ∃ k, n = val.length + 1 + k := ⟨n - (val.length + 1), by omega⟩
    replace hm := mem_perm (Q := Owned (val.length + 1) D ⋆ (Owned k (D + BitVec.ofNat 64 (val.length + 1)) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word b S ⋆ (Word bp (S + 0x8#64) ⋆ (Word x12 (S + 0x10#64) ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (R)))))))))) hm (by rw [show Owned n D = Owned (val.length + 1) D ⋆ (Owned k (D + BitVec.ofNat 64 (val.length + 1))) from by rw [hk1]; exact Owned.split _ _ _ (by omega)]; try ac_rfl)
    refine cr_1329 ext t5 S p (BitVec.ofNat 64 n) D x13 x14 x15 (Owned (val.length + 1) D ⋆ (Owned k (D + BitVec.ofNat 64 (val.length + 1)) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word b S ⋆ (Word bp (S + 0x8#64) ⋆ (Word x12 (S + 0x10#64) ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (R))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
    intro t7 hcs hdu hs a7rax a7rdi a7rsi a7rdx a7rcx a7r8 a7r9 hm
    replace hdf := hdu.trans hdf
    rw [hrax] at a7rax
    rw [hrax] at a7rdx
    replace hm := mem_perm (Q := Word ((pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1333).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((Owned (val.length + 1) D) ⋆ (w.lib ⋆ (Owned k (D + BitVec.ofNat 64 (val.length + 1)) ⋆ (Word b S ⋆ (Word bp (S + 0x8#64) ⋆ (Word x12 (S + 0x10#64) ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (R)))))))))) hm (by ac_rfl)
    refine call_at (P := Owned (val.length + 1) D) (R := Owned k (D + BitVec.ofNat 64 (val.length + 1)) ⋆ (Word b S ⋆ (Word bp (S + 0x8#64) ⋆ (Word x12 (S + 0x10#64) ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (R)))))) (out.memcpy_env val (by omega)) S (S - 8#64) rfl hal hs hdf (⟨by rw [a7rdx]; exact (BitVec.ofNat_add _ _).symm, by rw [a7rsi]; exact hl, by rw [a7rdi]⟩) hm ?_
    intro t8 Q hQ hsv hdf hs hm
    replace hcs := hcs.saved hsv
    clear hsv
    rw [a7rdi] at hQ
    rw [hQ] at hm
    replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Owned k (D + BitVec.ofNat 64 (val.length + 1)) ⋆ (Word b S ⋆ (Word bp (S + 0x8#64) ⋆ (Word x12 (S + 0x10#64) ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (R ⋆ (Eq ((val ++ [0]).At D))))))))))) hm (by ac_rfl)
    obtain ⟨pad, hpad, hm⟩ := Owned.elim (mem_perm (Q := Owned k (D + BitVec.ofNat 64 (val.length + 1)) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word b S ⋆ (Word bp (S + 0x8#64) ⋆ (Word x12 (S + 0x10#64) ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (R ⋆ (Eq ((val ++ [0]).At D))))))))))) hm (by ac_rfl))
    have hall : Eq ((val ++ 0 :: pad).At D) = Eq ((val ++ [0]).At D) ⋆ Eq (pad.At (D + BitVec.ofNat 64 (val.length + 1))) := by
      rw [show val ++ 0 :: pad = (val ++ [0]) ++ pad from by simp, Mem.At_append_sep _ _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)]
      simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
    replace hm := mem_perm (Q := Eq ((val ++ 0 :: pad).At D) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word b S ⋆ (Word bp (S + 0x8#64) ⋆ (Word x12 (S + 0x10#64) ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (R))))))))) hm (by rw [hall]; try ac_rfl)
    refine cr_1333 ext t8 S p (BitVec.ofNat 64 n) D x13 x14 x15 (Eq ((val ++ 0 :: pad).At D) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word b S ⋆ (Word bp (S + 0x8#64) ⋆ (Word x12 (S + 0x10#64) ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (R))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
    intro t9 hcs hdu hs a9rax a9rdi a9rsi a9rdx a9rcx a9r8 a9r9 hm
    replace hdf := hdu.trans hdf
    refine cr_1334 ext t9 S b bp x12 x13 x14 x15 ra (Eq ((val ++ 0 :: pad).At D) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (R))))) _ hs hcs.2.2.2.1 hcs.2.2.2.2.1 hcs.2.2.2.2.2 (mem_perm hm (by ac_rfl)) ?_
    intro v1 hcv hdv hsv hax hmv
    rw [← hmv] at hm
    replace hm := Owned.intro (n := 8) (mem_perm (Q := Word b S ⋆ (Eq ((val ++ 0 :: pad).At D) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word bp (S + 0x8#64) ⋆ (Word x12 (S + 0x10#64) ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (R))))))))) hm (by ac_rfl)) (Int.toBytes_length 8 _)
    replace hm := Owned.intro (n := 8) (mem_perm (Q := Word bp (S + 0x8#64) ⋆ (Owned 8 S ⋆ (Eq ((val ++ 0 :: pad).At D) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word x12 (S + 0x10#64) ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (R))))))))) hm (by ac_rfl)) (Int.toBytes_length 8 _)
    replace hm := Owned.intro (n := 8) (mem_perm (Q := Word x12 (S + 0x10#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 S ⋆ (Eq ((val ++ 0 :: pad).At D) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (R))))))))) hm (by ac_rfl)) (Int.toBytes_length 8 _)
    replace hm := Owned.intro (n := 8) (mem_perm (Q := Word ra.toBitVec (S + 0x18#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 S ⋆ (Eq ((val ++ 0 :: pad).At D) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (R))))))))) hm (by ac_rfl)) (Int.toBytes_length 8 _)
    have hcp : Copied (envValue w name) n D v1.regs.rax.toBitVec (Eq ((val ++ 0 :: pad).At D)) := by
      rw [← hval]
      exact .inl ⟨by rw [hax.trans a9rax]; decide, pad, hz, by simp only [List.length_append, List.length_cons]; omega, rfl⟩
    exact hk v1 _ hcp hcv (hdv.trans hdf) hsv (mem_perm hm (by ac_rfl))

/-- **The compiled `copy_env`** copies the variable, or an empty string if it is not set, or
    reports that it does not fit. -/
theorem copy_env_correct (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled (Keys ext)))))] (w : World) {d : Nat} (hd : d ≤ 2 ^ 33)
    (out : LibsCreds w (Headers (Helpers (Put (Pooled (Keys ext))))) d) (lits : CredsLiterals w ext) (n : Nat) (hn : n ≤ 2 ^ 31) (name : List UInt8) :
    FnAt (Headers (Helpers (Put (Pooled (Keys ext))))) w.lib (d + 0x20) (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1313)
      (fun t P => w.Lit t.regs.rdx.toBitVec name ∧ t.regs.rsi.toBitVec = BitVec.ofNat 64 n ∧ P = Owned n t.regs.rdi.toBitVec)
      (fun t s Q => Copied (envValue w name) n t.regs.rdi.toBitVec s.regs.rax.toBitVec Q) := by
  intro t ra P R hP ⟨hal0, hdf, hm⟩
  obtain ⟨S, hT⟩ : ∃ S, S = t.regs.rsp.toBitVec - 0x18#64 := ⟨_, rfl⟩
  have hs : t.regs.rsp.toBitVec = S + 0x18#64 := by rw [hT]; exact (BitVec.sub_add_cancel _ _).symm
  have hal : S.toNat % 16 = 0 := by
    replace hal0 : t.regs.rsp.toBitVec.toNat % 16 = 8 := hal0
    clear hm; bv_omega
  rw [hs, copy_frame d S (by omega), show RetCell ra (S + 0x18#64) = Word ra.toBitVec (S + 0x18#64) from rfl] at hm
  obtain ⟨hN, hrsi, rfl⟩ := hP
  refine copy_run ext out lits n hn S _ _ _ _ _ _ _ _ name hN ra R _ t hal hs hdf ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl hrsi rfl (mem_perm hm (by ac_rfl)) ?_
  intro s Q hB hcs hdf' hsp hm'
  refine ⟨rfl, Q, hB, ?_, hdf', ?_, ?_⟩
  · show s.regs.rsp.toBitVec = _
    rw [hsp, hs]; exact (BitVec.add_assoc S 0x18 8#64).symm
  · obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hcs
    exact ⟨reg_ext g1, reg_ext g2, reg_ext g3, reg_ext g4, reg_ext g5, reg_ext g6⟩
  · rw [hs, copy_frame d S (by omega)]; exact mem_perm hm' (by ac_rfl)

/-- What `load_creds` leaves in the struct at `p` if it returns `r`. -/
def Loaded (w : World) (p r : BitVec 64) (Q : Mem 64 → Prop) : Prop :=
  (r = 0#64 ∧ CredsFit w ∧ ∃ have_, (have_ = 0#32 ↔ envToken w = []) ∧
      0 ∉ envAccess w ∧ 0 ∉ envSecret w ∧ 0 ∉ envToken w ∧ Q = Creds p (envAccess w) (envSecret w) (envToken w) have_) ∨
    (r ≠ 0#64 ∧ ¬ CredsFit w ∧ (∃ msg, w.Lit r msg) ∧ Q = Owned 0x1510 p)

/-- `load_creds` may return in this state. -/
def LoadReturns (w : World) (d : Nat) (S p b bp x12 x13 x14 x15 : BitVec 64) (ra : Int64) (R : Mem 64 → Prop) (post : MachineState → Prop) : Prop :=
  ∀ (s : MachineData) (Q : Mem 64 → Prop), Loaded w p s.regs.rax.toBitVec Q → CS s b bp x12 x13 x14 x15 → s.df = false → s.regs.rsp.toBitVec = S + 0x10#64 →
    (s.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve (d + 0x20) (S - 8#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x8#64) ⋆ (Q ⋆ (w.lib ⋆ (R))))))) → post ⟨s, ra⟩

theorem struct_split (p : BitVec 64) : Owned 0x1510 p = Owned 128 p ⋆ (Owned 128 (p + 0x80#64) ⋆ (Owned 5120 (p + 0x100#64) ⋆ (Owned 4 (p + 0x1500#64) ⋆ (Owned 12 (p + 0x1504#64))))) := by
  have a1 : p + 0x80#64 + 0x80#64 = p + 0x100#64 := by bv_omega
  have a2 : p + 0x100#64 + 0x1400#64 = p + 0x1500#64 := by bv_omega
  have a3 : p + 0x1500#64 + 0x4#64 = p + 0x1504#64 := by bv_omega
  show Owned (128 + (128 + (5120 + (4 + 12)))) _ = _
  rw [Owned.split 128 _ _ (by omega), Owned.split 128 _ _ (by omega), Owned.split 5120 _ _ (by omega), Owned.split 4 12 _ (by omega), a1, a2, a3]

theorem load_leave (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled (Keys ext)))))] {w : World} {d : Nat}
    (S p b bp x12 x13 x14 x15 : BitVec 64) (ra : Int64) (R : Mem 64 → Prop) (post : MachineState → Prop) (t : MachineData) (Q : Mem 64 → Prop) (hQ : Loaded w p t.regs.rax.toBitVec Q)
    (hs : t.regs.rsp.toBitVec = S) (hdf : t.df = false) {q : BitVec 64} (hcs : CS t q bp x12 x13 x14 x15)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve (d + 0x20) (S - 8#64) ⋆ (Word b S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (Q ⋆ (w.lib ⋆ (R)))))))
    (hk : LoadReturns w d S p b bp x12 x13 x14 x15 ra R post) :
    Runs (Headers (Helpers (Put (Pooled (Keys ext))))) t (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1352) post := by
  refine cr_1352 ext t S b bp x12 x13 x14 x15 ra (Owned 8 (S - 8#64) ⋆ (Reserve (d + 0x20) (S - 8#64) ⋆ (Q ⋆ (w.lib ⋆ (R))))) _ hs hcs.2.1 hcs.2.2.1 hcs.2.2.2.1 hcs.2.2.2.2.1 hcs.2.2.2.2.2 (mem_perm hm (by ac_rfl)) ?_
  intro v1 hcv hdv hsv hax hmv
  rw [← hmv] at hm
  replace hm := Owned.intro (n := 8) (mem_perm (Q := Word b S ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (d + 0x20) (S - 8#64) ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (Q ⋆ (w.lib ⋆ (R))))))) hm (by ac_rfl)) (Int.toBytes_length 8 _)
  replace hm := Owned.intro (n := 8) (mem_perm (Q := Word ra.toBitVec (S + 0x8#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (d + 0x20) (S - 8#64) ⋆ (Q ⋆ (w.lib ⋆ (R))))))) hm (by ac_rfl)) (Int.toBytes_length 8 _)
  exact hk v1 _ (by rw [hax]; exact hQ) hcv (hdv.trans hdf) hsv (mem_perm hm (by ac_rfl))

set_option maxRecDepth 8000 in
theorem load_run (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled (Keys ext)))))] {w : World} {d : Nat}
    (out : LibsCreds w (Headers (Helpers (Put (Pooled (Keys ext))))) d) (hd : d ≤ 2 ^ 32) (lits : CredsLiterals w ext) (S p b bp x12 x13 x14 x15 : BitVec 64) (ra : Int64) (R : Mem 64 → Prop) (post : MachineState → Prop) (t : MachineData)
    (hal : S.toNat % 16 = 0) (hs : t.regs.rsp.toBitVec = S + 0x8#64) (hdf : t.df = false) (hcs : CS t b bp x12 x13 x14 x15) (hrdi : t.regs.rdi.toBitVec = p)
    (hm : t.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve (d + 0x20) (S - 8#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (Owned 0x1510 p ⋆ (w.lib ⋆ (R)))))))
    (hk : LoadReturns w d S p b bp x12 x13 x14 x15 ra R post) :
    Runs (Headers (Helpers (Put (Pooled (Keys ext))))) t (pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1342) post := by
  refine cr_1342 ext t S b bp x12 x13 x14 x15 (Owned 8 (S - 8#64) ⋆ (Reserve (d + 0x20) (S - 8#64) ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (Owned 0x1510 p ⋆ (w.lib ⋆ (R)))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t1 hcs hdu hs a1rax a1rdi a1rsi a1rdx a1rcx a1r8 a1r9 hm
  replace hdf := hdu.trans hdf
  rw [hrdi] at a1rdi
  rw [hrdi] at hcs
  replace hm := mem_perm (Q := Owned 128 p ⋆ (Owned 128 (p + 0x80#64) ⋆ (Owned 5120 (p + 0x100#64) ⋆ (Owned 4 (p + 0x1500#64) ⋆ (Owned 12 (p + 0x1504#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (d + 0x20) (S - 8#64) ⋆ (w.lib ⋆ (Word b S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (R))))))))))) hm (by rw [struct_split]; try ac_rfl)
  refine cr_1345 ext t1 _ ?_
  intro t6 hcg hdu hs2 a6rax a6rdi a6rsi a6rcx a6r8 a6r9 a6rdx hmu
  replace hdf := hdu.trans hdf
  replace hcs := hcg _ _ _ _ _ _ hcs
  rw [← hmu] at hm
  replace hs := (congrArg UInt64.toBitVec hs2).trans hs
  refine cr_1346 ext t6 S p bp x12 x13 x14 x15 (Owned 128 p ⋆ (Owned 128 (p + 0x80#64) ⋆ (Owned 5120 (p + 0x100#64) ⋆ (Owned 4 (p + 0x1500#64) ⋆ (Owned 12 (p + 0x1504#64) ⋆ (Reserve (d + 0x20) (S - 8#64) ⋆ (w.lib ⋆ (Word b S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (R)))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t7 hcs hdu hs a7rax a7rdi a7rsi a7rdx a7rcx a7r8 a7r9 hm
  replace hdf := hdu.trans hdf
  rw [a6rdx] at a7rdx
  rw [a6rdi, a1rdi] at a7rdi
  replace hm := mem_perm (Q := Word ((pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1348).toBitVec) (S - 8#64) ⋆ (Reserve (d + 0x20) (S - 8#64) ⋆ ((Owned 128 p) ⋆ (w.lib ⋆ (Owned 128 (p + 0x80#64) ⋆ (Owned 5120 (p + 0x100#64) ⋆ (Owned 4 (p + 0x1500#64) ⋆ (Owned 12 (p + 0x1504#64) ⋆ (Word b S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (R))))))))))) hm (by ac_rfl)
  refine call_at (P := Owned 128 p) (R := Owned 128 (p + 0x80#64) ⋆ (Owned 5120 (p + 0x100#64) ⋆ (Owned 4 (p + 0x1500#64) ⋆ (Owned 12 (p + 0x1504#64) ⋆ (Word b S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (R))))))) (copy_env_correct ext w (by omega) out lits 128 (by decide) (ascii "AWS_ACCESS_KEY_ID")) S (S - 8#64) rfl hal hs hdf (⟨by rw [a7rdx]; exact lits.key, by rw [a7rsi], by rw [a7rdi]⟩) hm ?_
  intro t8 Q hQ hsv hdf hs hm
  replace hcs := hcs.saved hsv
  clear hsv
  rw [a7rdi] at hQ
  obtain ⟨r0, hr0⟩ : ∃ r, t8.regs.rax.toBitVec = r := ⟨_, rfl⟩
  rw [hr0] at hQ
  refine cr_1348 ext t8 S p bp x12 x13 x14 x15 (Owned 8 (S - 8#64) ⋆ (Reserve (d + 0x20) (S - 8#64) ⋆ (Q ⋆ (w.lib ⋆ (Owned 128 (p + 0x80#64) ⋆ (Owned 5120 (p + 0x100#64) ⋆ (Owned 4 (p + 0x1500#64) ⋆ (Owned 12 (p + 0x1504#64) ⋆ (Word b S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (R))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t9 hcs hdu hs a9rax a9rdi a9rsi a9rdx a9rcx a9r8 a9r9 hm
  replace hdf := hdu.trans hdf
  rw [hr0] at a9rax
  rw [hr0] at a9rdx
  refine cr_1349 ext t9 _ ?_
  intro t10 hcg hdu hs2 a10rdi a10rsi a10rdx a10rcx a10r8 a10r9 a10rax hmu
  replace hdf := hdu.trans hdf
  replace hcs := hcg _ _ _ _ _ _ hcs
  rw [← hmu] at hm
  replace a10rdx := (congrArg UInt64.toBitVec a10rdx).trans a9rdx
  replace hs := (congrArg UInt64.toBitVec hs2).trans hs
  refine cr_1350 ext t10 S p bp x12 x13 x14 x15 (Owned 8 (S - 8#64) ⋆ (Reserve (d + 0x20) (S - 8#64) ⋆ (Q ⋆ (w.lib ⋆ (Owned 128 (p + 0x80#64) ⋆ (Owned 5120 (p + 0x100#64) ⋆ (Owned 4 (p + 0x1500#64) ⋆ (Owned 12 (p + 0x1504#64) ⋆ (Word b S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (R))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t11 hcs hdu hs a11rax a11rdi a11rsi a11rdx a11rcx a11r8 a11r9 hm
  replace hdf := hdu.trans hdf
  rw [a10rax] at a11rax
  rw [a10rdx] at a11rdx
  split
  all_goals rename_i hc
  all_goals rw [a10rdx, low_twice] at hc
  · obtain ⟨v0, hv0⟩ : ∃ v, v = envAccess w := ⟨_, rfl⟩
    change Copied (envAccess w) _ _ _ _ at hQ
    rw [← hv0] at hQ
    obtain ⟨-, pad0, hz0, hl0, hQ⟩ := hQ.resolve_right (fun g => g.1 hc)
    have hlt0 : v0.length < 128 := by simp at hl0; omega
    rw [hQ] at hm
    replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve (d + 0x20) (S - 8#64) ⋆ (w.lib ⋆ (Owned 128 (p + 0x80#64) ⋆ (Owned 5120 (p + 0x100#64) ⋆ (Owned 4 (p + 0x1500#64) ⋆ (Owned 12 (p + 0x1504#64) ⋆ (Word b S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (R ⋆ (Eq ((v0 ++ 0 :: pad0).At p)))))))))))) hm (by ac_rfl)
    refine cr_1355 ext t11 S p bp x12 x13 x14 x15 (Owned 8 (S - 8#64) ⋆ (Reserve (d + 0x20) (S - 8#64) ⋆ (w.lib ⋆ (Owned 128 (p + 0x80#64) ⋆ (Owned 5120 (p + 0x100#64) ⋆ (Owned 4 (p + 0x1500#64) ⋆ (Owned 12 (p + 0x1504#64) ⋆ (Word b S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (R ⋆ (Eq ((v0 ++ 0 :: pad0).At p)))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
    intro t12 hcs hdu hs a12rax a12rdi a12rsi a12rdx a12rcx a12r8 a12r9 hm
    replace hdf := hdu.trans hdf
    rw [a11rax] at a12rax
    rw [a11rdx] at a12rdx
    refine cr_1357 ext t12 _ ?_
    intro t13 hcg hdu hs2 a13rax a13rdi a13rsi a13rcx a13r8 a13r9 a13rdx hmu
    replace hdf := hdu.trans hdf
    replace hcs := hcg _ _ _ _ _ _ hcs
    rw [← hmu] at hm
    replace a13rax := (congrArg UInt64.toBitVec a13rax).trans a12rax
    replace a13rdi := (congrArg UInt64.toBitVec a13rdi).trans a12rdi
    replace hs := (congrArg UInt64.toBitVec hs2).trans hs
    refine cr_1358 ext t13 S p bp x12 x13 x14 x15 (Reserve (d + 0x20) (S - 8#64) ⋆ (w.lib ⋆ (Owned 128 (p + 0x80#64) ⋆ (Owned 5120 (p + 0x100#64) ⋆ (Owned 4 (p + 0x1500#64) ⋆ (Owned 12 (p + 0x1504#64) ⋆ (Word b S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (R ⋆ (Eq ((v0 ++ 0 :: pad0).At p))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
    intro t14 hcs hdu hs a14rax a14rdi a14rsi a14rdx a14rcx a14r8 a14r9 hm
    replace hdf := hdu.trans hdf
    rw [a13rax] at a14rax
    rw [a13rdi] at a14rdi
    rw [a13rdx] at a14rdx
    replace hm := mem_perm (Q := Word ((pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1360).toBitVec) (S - 8#64) ⋆ (Reserve (d + 0x20) (S - 8#64) ⋆ ((Owned 128 (p + 0x80#64)) ⋆ (w.lib ⋆ (Owned 5120 (p + 0x100#64) ⋆ (Owned 4 (p + 0x1500#64) ⋆ (Owned 12 (p + 0x1504#64) ⋆ (Word b S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (R ⋆ (Eq ((v0 ++ 0 :: pad0).At p)))))))))))) hm (by ac_rfl)
    refine call_at (P := Owned 128 (p + 0x80#64)) (R := Owned 5120 (p + 0x100#64) ⋆ (Owned 4 (p + 0x1500#64) ⋆ (Owned 12 (p + 0x1504#64) ⋆ (Word b S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (R ⋆ (Eq ((v0 ++ 0 :: pad0).At p)))))))) (copy_env_correct ext w (by omega) out lits 128 (by decide) (ascii "AWS_SECRET_ACCESS_KEY")) S (S - 8#64) rfl hal hs hdf (⟨by rw [a14rdx]; exact lits.secret, by rw [a14rsi], by rw [a14rdi]⟩) hm ?_
    intro t15 Q hQ hsv hdf hs hm
    replace hcs := hcs.saved hsv
    clear hsv
    rw [a14rdi] at hQ
    obtain ⟨r1, hr1⟩ : ∃ r, t15.regs.rax.toBitVec = r := ⟨_, rfl⟩
    rw [hr1] at hQ
    refine cr_1360 ext t15 S p bp x12 x13 x14 x15 (Owned 8 (S - 8#64) ⋆ (Reserve (d + 0x20) (S - 8#64) ⋆ (Q ⋆ (w.lib ⋆ (Owned 5120 (p + 0x100#64) ⋆ (Owned 4 (p + 0x1500#64) ⋆ (Owned 12 (p + 0x1504#64) ⋆ (Word b S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (R ⋆ (Eq ((v0 ++ 0 :: pad0).At p)))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
    intro t16 hcs hdu hs a16rax a16rdi a16rsi a16rdx a16rcx a16r8 a16r9 hm
    replace hdf := hdu.trans hdf
    rw [hr1] at a16rax
    rw [hr1] at a16rdx
    refine cr_1361 ext t16 _ ?_
    intro t17 hcg hdu hs2 a17rdi a17rsi a17rdx a17rcx a17r8 a17r9 a17rax hmu
    replace hdf := hdu.trans hdf
    replace hcs := hcg _ _ _ _ _ _ hcs
    rw [← hmu] at hm
    replace a17rdx := (congrArg UInt64.toBitVec a17rdx).trans a16rdx
    replace hs := (congrArg UInt64.toBitVec hs2).trans hs
    refine cr_1362 ext t17 S p bp x12 x13 x14 x15 (Owned 8 (S - 8#64) ⋆ (Reserve (d + 0x20) (S - 8#64) ⋆ (Q ⋆ (w.lib ⋆ (Owned 5120 (p + 0x100#64) ⋆ (Owned 4 (p + 0x1500#64) ⋆ (Owned 12 (p + 0x1504#64) ⋆ (Word b S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (R ⋆ (Eq ((v0 ++ 0 :: pad0).At p)))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
    intro t18 hcs hdu hs a18rax a18rdi a18rsi a18rdx a18rcx a18r8 a18r9 hm
    replace hdf := hdu.trans hdf
    rw [a17rax] at a18rax
    rw [a17rdx] at a18rdx
    split
    all_goals rename_i hc
    all_goals rw [a17rdx, low_twice] at hc
    · obtain ⟨v1, hv1⟩ : ∃ v, v = envSecret w := ⟨_, rfl⟩
      change Copied (envSecret w) _ _ _ _ at hQ
      rw [← hv1] at hQ
      obtain ⟨-, pad1, hz1, hl1, hQ⟩ := hQ.resolve_right (fun g => g.1 hc)
      have hlt1 : v1.length < 128 := by simp at hl1; omega
      rw [hQ] at hm
      replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve (d + 0x20) (S - 8#64) ⋆ (w.lib ⋆ (Owned 5120 (p + 0x100#64) ⋆ (Owned 4 (p + 0x1500#64) ⋆ (Owned 12 (p + 0x1504#64) ⋆ (Word b S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (R ⋆ (Eq ((v0 ++ 0 :: pad0).At p) ⋆ (Eq ((v1 ++ 0 :: pad1).At (p + 0x80#64))))))))))))) hm (by ac_rfl)
      refine cr_1364 ext t18 S p bp x12 x13 x14 x15 (Owned 8 (S - 8#64) ⋆ (Reserve (d + 0x20) (S - 8#64) ⋆ (w.lib ⋆ (Owned 5120 (p + 0x100#64) ⋆ (Owned 4 (p + 0x1500#64) ⋆ (Owned 12 (p + 0x1504#64) ⋆ (Word b S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (R ⋆ (Eq ((v0 ++ 0 :: pad0).At p) ⋆ (Eq ((v1 ++ 0 :: pad1).At (p + 0x80#64))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
      intro t19 hcs hdu hs a19rax a19rdi a19rsi a19rdx a19rcx a19r8 a19r9 hm
      replace hdf := hdu.trans hdf
      rw [a18rax] at a19rax
      rw [a18rdx] at a19rdx
      refine cr_1365 ext t19 _ ?_
      intro t20 hcg hdu hs2 a20rax a20rdi a20rsi a20rcx a20r8 a20r9 a20rdx hmu
      replace hdf := hdu.trans hdf
      replace hcs := hcg _ _ _ _ _ _ hcs
      rw [← hmu] at hm
      replace a20rax := (congrArg UInt64.toBitVec a20rax).trans a19rax
      replace a20rdi := (congrArg UInt64.toBitVec a20rdi).trans a19rdi
      replace hs := (congrArg UInt64.toBitVec hs2).trans hs
      refine cr_1366 ext t20 S p bp x12 x13 x14 x15 (Reserve (d + 0x20) (S - 8#64) ⋆ (w.lib ⋆ (Owned 5120 (p + 0x100#64) ⋆ (Owned 4 (p + 0x1500#64) ⋆ (Owned 12 (p + 0x1504#64) ⋆ (Word b S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (R ⋆ (Eq ((v0 ++ 0 :: pad0).At p) ⋆ (Eq ((v1 ++ 0 :: pad1).At (p + 0x80#64)))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
      intro t21 hcs hdu hs a21rax a21rdi a21rsi a21rdx a21rcx a21r8 a21r9 hm
      replace hdf := hdu.trans hdf
      rw [a20rax] at a21rax
      rw [a20rdi] at a21rdi
      rw [a20rdx] at a21rdx
      replace hm := mem_perm (Q := Word ((pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1368).toBitVec) (S - 8#64) ⋆ (Reserve (d + 0x20) (S - 8#64) ⋆ ((Owned 5120 (p + 0x100#64)) ⋆ (w.lib ⋆ (Owned 4 (p + 0x1500#64) ⋆ (Owned 12 (p + 0x1504#64) ⋆ (Word b S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (R ⋆ (Eq ((v0 ++ 0 :: pad0).At p) ⋆ (Eq ((v1 ++ 0 :: pad1).At (p + 0x80#64))))))))))))) hm (by ac_rfl)
      refine call_at (P := Owned 5120 (p + 0x100#64)) (R := Owned 4 (p + 0x1500#64) ⋆ (Owned 12 (p + 0x1504#64) ⋆ (Word b S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (R ⋆ (Eq ((v0 ++ 0 :: pad0).At p) ⋆ (Eq ((v1 ++ 0 :: pad1).At (p + 0x80#64))))))))) (copy_env_correct ext w (by omega) out lits 5120 (by decide) (ascii "AWS_SESSION_TOKEN")) S (S - 8#64) rfl hal hs hdf (⟨by rw [a21rdx]; exact lits.token, by rw [a21rsi], by rw [a21rdi]⟩) hm ?_
      intro t22 Q hQ hsv hdf hs hm
      replace hcs := hcs.saved hsv
      clear hsv
      rw [a21rdi] at hQ
      obtain ⟨r2, hr2⟩ : ∃ r, t22.regs.rax.toBitVec = r := ⟨_, rfl⟩
      rw [hr2] at hQ
      refine cr_1368 ext t22 S p bp x12 x13 x14 x15 (Owned 8 (S - 8#64) ⋆ (Reserve (d + 0x20) (S - 8#64) ⋆ (Q ⋆ (w.lib ⋆ (Owned 4 (p + 0x1500#64) ⋆ (Owned 12 (p + 0x1504#64) ⋆ (Word b S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (R ⋆ (Eq ((v0 ++ 0 :: pad0).At p) ⋆ (Eq ((v1 ++ 0 :: pad1).At (p + 0x80#64))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
      intro t23 hcs hdu hs a23rax a23rdi a23rsi a23rdx a23rcx a23r8 a23r9 hm
      replace hdf := hdu.trans hdf
      rw [hr2] at a23rax
      rw [hr2] at a23rdx
      refine cr_1369 ext t23 _ ?_
      intro t24 hcg hdu hs2 a24rdi a24rsi a24rdx a24rcx a24r8 a24r9 a24rax hmu
      replace hdf := hdu.trans hdf
      replace hcs := hcg _ _ _ _ _ _ hcs
      rw [← hmu] at hm
      replace a24rdx := (congrArg UInt64.toBitVec a24rdx).trans a23rdx
      replace hs := (congrArg UInt64.toBitVec hs2).trans hs
      refine cr_1370 ext t24 S p bp x12 x13 x14 x15 (Owned 8 (S - 8#64) ⋆ (Reserve (d + 0x20) (S - 8#64) ⋆ (Q ⋆ (w.lib ⋆ (Owned 4 (p + 0x1500#64) ⋆ (Owned 12 (p + 0x1504#64) ⋆ (Word b S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (R ⋆ (Eq ((v0 ++ 0 :: pad0).At p) ⋆ (Eq ((v1 ++ 0 :: pad1).At (p + 0x80#64))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
      intro t25 hcs hdu hs a25rax a25rdi a25rsi a25rdx a25rcx a25r8 a25r9 hm
      replace hdf := hdu.trans hdf
      rw [a24rax] at a25rax
      rw [a24rdx] at a25rdx
      split
      all_goals rename_i hc
      all_goals rw [a24rdx, low_twice] at hc
      · obtain ⟨v2, hv2⟩ : ∃ v, v = envToken w := ⟨_, rfl⟩
        change Copied (envToken w) _ _ _ _ at hQ
        rw [← hv2] at hQ
        obtain ⟨-, pad2, hz2, hl2, hQ⟩ := hQ.resolve_right (fun g => g.1 hc)
        have hlt2 : v2.length < 5120 := by simp at hl2; omega
        rw [hQ] at hm
        replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve (d + 0x20) (S - 8#64) ⋆ (w.lib ⋆ (Owned 4 (p + 0x1500#64) ⋆ (Owned 12 (p + 0x1504#64) ⋆ (Word b S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (R ⋆ (Eq ((v0 ++ 0 :: pad0).At p) ⋆ (Eq ((v1 ++ 0 :: pad1).At (p + 0x80#64)) ⋆ (Eq ((v2 ++ 0 :: pad2).At (p + 0x100#64))))))))))))) hm (by ac_rfl)
        obtain ⟨c2, rest2, he2, hf2⟩ := first_byte v2 pad2 _ (by decide) hl2 hz2
        replace hm := mem_perm (Q := Eq ([c2].At (p + 0x100#64)) ⋆ (Eq (rest2.At ((p + 0x100#64) + 1#64)) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (d + 0x20) (S - 8#64) ⋆ (w.lib ⋆ (Owned 4 (p + 0x1500#64) ⋆ (Owned 12 (p + 0x1504#64) ⋆ (Word b S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (R ⋆ (Eq ((v0 ++ 0 :: pad0).At p) ⋆ (Eq ((v1 ++ 0 :: pad1).At (p + 0x80#64)))))))))))))) hm (by rw [hf2 (p + 0x100#64)]; try ac_rfl)
        refine cr_1372 ext t25 S p bp x12 x13 x14 x15 c2 (Eq (rest2.At ((p + 0x100#64) + 1#64)) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (d + 0x20) (S - 8#64) ⋆ (w.lib ⋆ (Owned 12 (p + 0x1504#64) ⋆ (Word b S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (R ⋆ (Eq ((v0 ++ 0 :: pad0).At p) ⋆ (Eq ((v1 ++ 0 :: pad1).At (p + 0x80#64)))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
        intro t26 hcs hdu hs hm
        replace hdf := hdu.trans hdf
        replace hm := mem_perm (Q := Eq ((v2 ++ 0 :: pad2).At (p + 0x100#64)) ⋆ (Half (if c2 = 0 then 0#32 else 1#32) (p + 0x1500#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (d + 0x20) (S - 8#64) ⋆ (w.lib ⋆ (Owned 12 (p + 0x1504#64) ⋆ (Word b S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (R ⋆ (Eq ((v0 ++ 0 :: pad0).At p) ⋆ (Eq ((v1 ++ 0 :: pad1).At (p + 0x80#64))))))))))))) hm (by rw [hf2 (p + 0x100#64)]; try ac_rfl)
        refine cr_1376 ext t26 _ ?_
        intro t27 hcg hdu hs2 a27rdi a27rsi a27rdx a27rcx a27r8 a27r9 a27rax hmu
        replace hdf := hdu.trans hdf
        replace hcs := hcg _ _ _ _ _ _ hcs
        rw [← hmu] at hm
        replace hs := (congrArg UInt64.toBitVec hs2).trans hs
        obtain ⟨c0, rest0, he0, hf0⟩ := first_byte v0 pad0 _ (by decide) hl0 hz0
        replace hm := mem_perm (Q := Eq ([c0].At p) ⋆ (Eq (rest0.At (p + 1#64)) ⋆ (Eq ((v2 ++ 0 :: pad2).At (p + 0x100#64)) ⋆ (Half (if c2 = 0 then 0#32 else 1#32) (p + 0x1500#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (d + 0x20) (S - 8#64) ⋆ (w.lib ⋆ (Owned 12 (p + 0x1504#64) ⋆ (Word b S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (R ⋆ (Eq ((v1 ++ 0 :: pad1).At (p + 0x80#64)))))))))))))) hm (by rw [hf0 p]; try ac_rfl)
        refine cr_1377 ext t27 S p bp x12 x13 x14 x15 c0 (Eq (rest0.At (p + 1#64)) ⋆ (Eq ((v2 ++ 0 :: pad2).At (p + 0x100#64)) ⋆ (Half (if c2 = 0 then 0#32 else 1#32) (p + 0x1500#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (d + 0x20) (S - 8#64) ⋆ (w.lib ⋆ (Owned 12 (p + 0x1504#64) ⋆ (Word b S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (R ⋆ (Eq ((v1 ++ 0 :: pad1).At (p + 0x80#64))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
        intro t28 hcs hdu hs hrax hmu
        replace hdf := hdu.trans hdf
        rw [← hmu] at hm
        replace hrax := hrax.trans a27rax
        replace hm := mem_perm (Q := Eq ((v0 ++ 0 :: pad0).At p) ⋆ (Eq ((v2 ++ 0 :: pad2).At (p + 0x100#64)) ⋆ (Half (if c2 = 0 then 0#32 else 1#32) (p + 0x1500#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (d + 0x20) (S - 8#64) ⋆ (w.lib ⋆ (Owned 12 (p + 0x1504#64) ⋆ (Word b S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (R ⋆ (Eq ((v1 ++ 0 :: pad1).At (p + 0x80#64))))))))))))) hm (by rw [hf0 p]; try ac_rfl)
        by_cases h0 : c0 = 0
        · rw [ite_eq_left h0]
          replace hm := Owned.intro (n := 4) (mem_perm (Q := Half (if c2 = 0 then 0#32 else 1#32) (p + 0x1500#64) ⋆ (Eq ((v0 ++ 0 :: pad0).At p) ⋆ (Eq ((v2 ++ 0 :: pad2).At (p + 0x100#64)) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (d + 0x20) (S - 8#64) ⋆ (w.lib ⋆ (Owned 12 (p + 0x1504#64) ⋆ (Word b S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (R ⋆ (Eq ((v1 ++ 0 :: pad1).At (p + 0x80#64))))))))))))) hm (by ac_rfl)) (Int.toBytes_length 4 _)
          replace hm := Owned.intro (n := 128) (mem_perm (Q := Eq ((v0 ++ 0 :: pad0).At p) ⋆ (Owned 4 (p + 0x1500#64) ⋆ (Eq ((v2 ++ 0 :: pad2).At (p + 0x100#64)) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (d + 0x20) (S - 8#64) ⋆ (w.lib ⋆ (Owned 12 (p + 0x1504#64) ⋆ (Word b S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (R ⋆ (Eq ((v1 ++ 0 :: pad1).At (p + 0x80#64))))))))))))) hm (by ac_rfl)) (hl0)
          replace hm := Owned.intro (n := 128) (mem_perm (Q := Eq ((v1 ++ 0 :: pad1).At (p + 0x80#64)) ⋆ (Owned 128 p ⋆ (Owned 4 (p + 0x1500#64) ⋆ (Eq ((v2 ++ 0 :: pad2).At (p + 0x100#64)) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (d + 0x20) (S - 8#64) ⋆ (w.lib ⋆ (Owned 12 (p + 0x1504#64) ⋆ (Word b S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (R))))))))))) hm (by ac_rfl)) (hl1)
          replace hm := Owned.intro (n := 5120) (mem_perm (Q := Eq ((v2 ++ 0 :: pad2).At (p + 0x100#64)) ⋆ (Owned 128 (p + 0x80#64) ⋆ (Owned 128 p ⋆ (Owned 4 (p + 0x1500#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (d + 0x20) (S - 8#64) ⋆ (w.lib ⋆ (Owned 12 (p + 0x1504#64) ⋆ (Word b S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (R))))))))))) hm (by ac_rfl)) (hl2)
          replace hm := mem_perm (Q := Owned 0x1510 p ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (d + 0x20) (S - 8#64) ⋆ (w.lib ⋆ (Word b S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (R))))))) hm (by rw [struct_split]; try ac_rfl)
          exact load_leave ext S p b bp x12 x13 x14 x15 ra R post t28 _ (.inr ⟨by rw [hrax]; exact lits.missing.2, fun g => g.access.1 (hv0 ▸ he0.mp h0), ⟨_, by rw [hrax]; exact lits.missing.1⟩, rfl⟩) hs hdf hcs (mem_perm hm (by ac_rfl)) hk
        · rw [ite_eq_right h0]
          obtain ⟨c1, rest1, he1, hf1⟩ := first_byte v1 pad1 _ (by decide) hl1 hz1
          replace hm := mem_perm (Q := Eq ([c1].At (p + 0x80#64)) ⋆ (Eq (rest1.At ((p + 0x80#64) + 1#64)) ⋆ (Eq ((v0 ++ 0 :: pad0).At p) ⋆ (Eq ((v2 ++ 0 :: pad2).At (p + 0x100#64)) ⋆ (Half (if c2 = 0 then 0#32 else 1#32) (p + 0x1500#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (d + 0x20) (S - 8#64) ⋆ (w.lib ⋆ (Owned 12 (p + 0x1504#64) ⋆ (Word b S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (R)))))))))))) hm (by rw [hf1 (p + 0x80#64)]; try ac_rfl)
          refine cr_1379 ext t28 S p bp x12 x13 x14 x15 c1 (Eq (rest1.At ((p + 0x80#64) + 1#64)) ⋆ (Eq ((v0 ++ 0 :: pad0).At p) ⋆ (Eq ((v2 ++ 0 :: pad2).At (p + 0x100#64)) ⋆ (Half (if c2 = 0 then 0#32 else 1#32) (p + 0x1500#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (d + 0x20) (S - 8#64) ⋆ (w.lib ⋆ (Owned 12 (p + 0x1504#64) ⋆ (Word b S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (R))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
          intro t29 hcs hdu hs hrax2 hmu
          replace hdf := hdu.trans hdf
          rw [← hmu] at hm
          replace hm := mem_perm (Q := Eq ((v1 ++ 0 :: pad1).At (p + 0x80#64)) ⋆ (Eq ((v0 ++ 0 :: pad0).At p) ⋆ (Eq ((v2 ++ 0 :: pad2).At (p + 0x100#64)) ⋆ (Half (if c2 = 0 then 0#32 else 1#32) (p + 0x1500#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (d + 0x20) (S - 8#64) ⋆ (w.lib ⋆ (Owned 12 (p + 0x1504#64) ⋆ (Word b S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (R))))))))))) hm (by rw [hf1 (p + 0x80#64)]; try ac_rfl)
          by_cases h1 : c1 = 0
          · rw [ite_eq_left h1, hrax] at hrax2
            replace hm := Owned.intro (n := 4) (mem_perm (Q := Half (if c2 = 0 then 0#32 else 1#32) (p + 0x1500#64) ⋆ (Eq ((v1 ++ 0 :: pad1).At (p + 0x80#64)) ⋆ (Eq ((v0 ++ 0 :: pad0).At p) ⋆ (Eq ((v2 ++ 0 :: pad2).At (p + 0x100#64)) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (d + 0x20) (S - 8#64) ⋆ (w.lib ⋆ (Owned 12 (p + 0x1504#64) ⋆ (Word b S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (R))))))))))) hm (by ac_rfl)) (Int.toBytes_length 4 _)
            replace hm := Owned.intro (n := 128) (mem_perm (Q := Eq ((v0 ++ 0 :: pad0).At p) ⋆ (Owned 4 (p + 0x1500#64) ⋆ (Eq ((v1 ++ 0 :: pad1).At (p + 0x80#64)) ⋆ (Eq ((v2 ++ 0 :: pad2).At (p + 0x100#64)) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (d + 0x20) (S - 8#64) ⋆ (w.lib ⋆ (Owned 12 (p + 0x1504#64) ⋆ (Word b S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (R))))))))))) hm (by ac_rfl)) (hl0)
            replace hm := Owned.intro (n := 128) (mem_perm (Q := Eq ((v1 ++ 0 :: pad1).At (p + 0x80#64)) ⋆ (Owned 128 p ⋆ (Owned 4 (p + 0x1500#64) ⋆ (Eq ((v2 ++ 0 :: pad2).At (p + 0x100#64)) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (d + 0x20) (S - 8#64) ⋆ (w.lib ⋆ (Owned 12 (p + 0x1504#64) ⋆ (Word b S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (R))))))))))) hm (by ac_rfl)) (hl1)
            replace hm := Owned.intro (n := 5120) (mem_perm (Q := Eq ((v2 ++ 0 :: pad2).At (p + 0x100#64)) ⋆ (Owned 128 (p + 0x80#64) ⋆ (Owned 128 p ⋆ (Owned 4 (p + 0x1500#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (d + 0x20) (S - 8#64) ⋆ (w.lib ⋆ (Owned 12 (p + 0x1504#64) ⋆ (Word b S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (R))))))))))) hm (by ac_rfl)) (hl2)
            replace hm := mem_perm (Q := Owned 0x1510 p ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (d + 0x20) (S - 8#64) ⋆ (w.lib ⋆ (Word b S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (R))))))) hm (by rw [struct_split]; try ac_rfl)
            exact load_leave ext S p b bp x12 x13 x14 x15 ra R post t29 _ (.inr ⟨by rw [hrax2]; exact lits.missing.2, fun g => g.secret.1 (hv1 ▸ he1.mp h1), ⟨_, by rw [hrax2]; exact lits.missing.1⟩, rfl⟩) hs hdf hcs (mem_perm hm (by ac_rfl)) hk
          · rw [ite_eq_right h1] at hrax2
            replace hm : t29.dmem =⋆ Creds p v0 v1 v2 (if c2 = 0 then 0#32 else 1#32) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (d + 0x20) (S - 8#64) ⋆ (w.lib ⋆ (Word b S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (R)))))) := sep_mono (fun _ hx => ⟨pad0, pad1, pad2, hl0, hl1, hl2, hx⟩) (fun _ hx => hx) (mem_perm (Q := (Eq ((v0 ++ 0 :: pad0).At p) ⋆ (Eq ((v1 ++ 0 :: pad1).At (p + 0x80#64)) ⋆ (Eq ((v2 ++ 0 :: pad2).At (p + 0x100#64)) ⋆ (Half (if c2 = 0 then 0#32 else 1#32) (p + 0x1500#64) ⋆ (Owned 12 (p + 0x1504#64)))))) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (d + 0x20) (S - 8#64) ⋆ (w.lib ⋆ (Word b S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (R))))))) hm (by ac_rfl))
            have hQe : Creds p v0 v1 v2 (if c2 = 0 then 0#32 else 1#32) = Creds p (envAccess w) (envSecret w) (envToken w) (if c2 = 0 then 0#32 else 1#32) := by
              rw [← hv0, ← hv1, ← hv2]
            exact load_leave ext S p b bp x12 x13 x14 x15 ra R post t29 _ (.inl ⟨hrax2, ⟨⟨hv0 ▸ fun g => h0 (he0.mpr g), hv0 ▸ hlt0⟩, ⟨hv1 ▸ fun g => h1 (he1.mpr g), hv1 ▸ hlt1⟩, hv2 ▸ hlt2⟩, (if c2 = 0 then 0#32 else 1#32),
              by rw [← hv2, ← he2]; by_cases h : c2 = 0 <;> simp [h], hv0 ▸ hz0, hv1 ▸ hz1, hv2 ▸ hz2, hQe⟩) hs hdf hcs (mem_perm hm (by ac_rfl)) hk
      · obtain ⟨-, hlong, hQ⟩ := hQ.resolve_left (fun g => hc g.1)
        rw [hQ] at hm
        replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve (d + 0x20) (S - 8#64) ⋆ (w.lib ⋆ (Owned 4 (p + 0x1500#64) ⋆ (Owned 12 (p + 0x1504#64) ⋆ (Word b S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (R ⋆ (Eq ((v0 ++ 0 :: pad0).At p) ⋆ (Eq ((v1 ++ 0 :: pad1).At (p + 0x80#64)) ⋆ (Owned 5120 (p + 0x100#64)))))))))))) hm (by ac_rfl)
        replace hm := Owned.intro (n := 128) (mem_perm (Q := Eq ((v0 ++ 0 :: pad0).At p) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (d + 0x20) (S - 8#64) ⋆ (w.lib ⋆ (Owned 4 (p + 0x1500#64) ⋆ (Owned 12 (p + 0x1504#64) ⋆ (Word b S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (R ⋆ (Eq ((v1 ++ 0 :: pad1).At (p + 0x80#64)) ⋆ (Owned 5120 (p + 0x100#64)))))))))))) hm (by ac_rfl)) (hl0)
        replace hm := Owned.intro (n := 128) (mem_perm (Q := Eq ((v1 ++ 0 :: pad1).At (p + 0x80#64)) ⋆ (Owned 128 p ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (d + 0x20) (S - 8#64) ⋆ (w.lib ⋆ (Owned 4 (p + 0x1500#64) ⋆ (Owned 12 (p + 0x1504#64) ⋆ (Word b S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (R ⋆ (Owned 5120 (p + 0x100#64)))))))))))) hm (by ac_rfl)) (hl1)
        replace hm := mem_perm (Q := Owned 0x1510 p ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (d + 0x20) (S - 8#64) ⋆ (w.lib ⋆ (Word b S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (R))))))) hm (by rw [struct_split]; try ac_rfl)
        exact load_leave ext S p b bp x12 x13 x14 x15 ra R post t25 _ (.inr ⟨by rw [a25rax]; exact lits.long_token.2, fun g => absurd g.token (Nat.not_lt.mpr hlong), ⟨_, by rw [a25rax]; exact lits.long_token.1⟩, rfl⟩) hs hdf hcs (mem_perm hm (by ac_rfl)) hk
    · obtain ⟨-, hlong, hQ⟩ := hQ.resolve_left (fun g => hc g.1)
      rw [hQ] at hm
      replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve (d + 0x20) (S - 8#64) ⋆ (w.lib ⋆ (Owned 5120 (p + 0x100#64) ⋆ (Owned 4 (p + 0x1500#64) ⋆ (Owned 12 (p + 0x1504#64) ⋆ (Word b S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (R ⋆ (Eq ((v0 ++ 0 :: pad0).At p) ⋆ (Owned 128 (p + 0x80#64)))))))))))) hm (by ac_rfl)
      replace hm := Owned.intro (n := 128) (mem_perm (Q := Eq ((v0 ++ 0 :: pad0).At p) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (d + 0x20) (S - 8#64) ⋆ (w.lib ⋆ (Owned 5120 (p + 0x100#64) ⋆ (Owned 4 (p + 0x1500#64) ⋆ (Owned 12 (p + 0x1504#64) ⋆ (Word b S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (R ⋆ (Owned 128 (p + 0x80#64)))))))))))) hm (by ac_rfl)) (hl0)
      replace hm := mem_perm (Q := Owned 0x1510 p ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (d + 0x20) (S - 8#64) ⋆ (w.lib ⋆ (Word b S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (R))))))) hm (by rw [struct_split]; try ac_rfl)
      exact load_leave ext S p b bp x12 x13 x14 x15 ra R post t18 _ (.inr ⟨by rw [a18rax]; exact lits.long_secret.2, fun g => absurd g.secret.2 (Nat.not_lt.mpr hlong), ⟨_, by rw [a18rax]; exact lits.long_secret.1⟩, rfl⟩) hs hdf hcs (mem_perm hm (by ac_rfl)) hk
  · obtain ⟨-, hlong, hQ⟩ := hQ.resolve_left (fun g => hc g.1)
    rw [hQ] at hm
    replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve (d + 0x20) (S - 8#64) ⋆ (w.lib ⋆ (Owned 128 (p + 0x80#64) ⋆ (Owned 5120 (p + 0x100#64) ⋆ (Owned 4 (p + 0x1500#64) ⋆ (Owned 12 (p + 0x1504#64) ⋆ (Word b S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (R ⋆ (Owned 128 p))))))))))) hm (by ac_rfl)
    replace hm := mem_perm (Q := Owned 0x1510 p ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve (d + 0x20) (S - 8#64) ⋆ (w.lib ⋆ (Word b S ⋆ (Word ra.toBitVec (S + 0x8#64) ⋆ (R))))))) hm (by rw [struct_split]; try ac_rfl)
    exact load_leave ext S p b bp x12 x13 x14 x15 ra R post t11 _ (.inr ⟨by rw [a11rax]; exact lits.long_key.2, fun g => absurd g.access.2 (Nat.not_lt.mpr hlong), ⟨_, by rw [a11rax]; exact lits.long_key.1⟩, rfl⟩) hs hdf hcs (mem_perm hm (by ac_rfl)) hk

set_option maxRecDepth 20000 in
theorem load_entry (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled (Keys ext)))))] :
    entry (Headers (Helpers (Put (Pooled (Keys ext))))) "load_creds" = pcAt (Headers (Helpers (Put (Pooled (Keys ext))))) 1342 :=
  Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf (by rfl))

/-- **The compiled `load_creds`** fills in the struct from the environment and returns null, or
    returns an error message if they are missing or too long. -/
theorem load_creds_correct (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers (Put (Pooled (Keys ext)))))] (w : World) {d : Nat} (hd : d ≤ 2 ^ 32)
    (out : LibsCreds w (Headers (Helpers (Put (Pooled (Keys ext))))) d) (lits : CredsLiterals w ext) :
    FnAt (Headers (Helpers (Put (Pooled (Keys ext))))) w.lib (d + 0x30) (entry (Headers (Helpers (Put (Pooled (Keys ext))))) "load_creds")
      (fun t P => P = Owned 0x1510 t.regs.rdi.toBitVec) (fun t s Q => Loaded w t.regs.rdi.toBitVec s.regs.rax.toBitVec Q) := by
  rw [load_entry]
  intro t ra P R hP ⟨hal0, hdf, hm⟩
  obtain ⟨S, hT⟩ : ∃ S, S = t.regs.rsp.toBitVec - 0x8#64 := ⟨_, rfl⟩
  have hs : t.regs.rsp.toBitVec = S + 0x8#64 := by rw [hT]; exact (BitVec.sub_add_cancel _ _).symm
  have hal : S.toNat % 16 = 0 := by
    replace hal0 : t.regs.rsp.toBitVec.toNat % 16 = 8 := hal0
    clear hm; bv_omega
  rw [hs, frame1 (d + 0x20) S (by omega), show RetCell ra (S + 0x8#64) = Word ra.toBitVec (S + 0x8#64) from rfl] at hm
  subst hP
  refine load_run ext out hd lits S _ _ _ _ _ _ _ ra R _ t hal hs hdf ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl (mem_perm hm (by ac_rfl)) ?_
  intro s Q hB hcs hdf' hsp hm'
  refine ⟨rfl, Q, hB, ?_, hdf', ?_, ?_⟩
  · show s.regs.rsp.toBitVec = _
    rw [hsp, hs]; exact (BitVec.add_assoc S 0x8 8#64).symm
  · obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hcs
    exact ⟨reg_ext g1, reg_ext g2, reg_ext g3, reg_ext g4, reg_ext g5, reg_ext g6⟩
  · rw [hs, frame1 (d + 0x20) S (by omega)]; exact mem_perm hm' (by ac_rfl)

end LeanS3Kraken.Refinement
