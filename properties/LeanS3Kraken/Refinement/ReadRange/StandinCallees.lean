module

/-
The stand-ins in `Standins.lean` meet every contract in `Callees`: `standins_callees`.
-/
import Kraken.SeparationTactics
import Kraken.Tactics
import Kraken.X64.Parser
import Kraken.X64.Sep
import Std.Tactic.BVDecide
public import LeanS3Kraken.Refinement.ReadRange.StandinCalls

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Parser Kraken.X64.Stack Kraken.X64.SysV Std.ExtHashMap

@[expose] public section

namespace LeanS3Kraken.Refinement

open LeanS3Kraken.Spec LeanS3Kraken.Implementation LeanS3Kraken.Assumptions

set_option maxRecDepth 8000

section
variable [WellFormedLayout (readRangeAsm ++ Link standins)]

theorem FnAt.weaken {d : Nat} {a : Int64} {Pre : MachineData → (Mem 64 → Prop) → Prop} {Post Post' : MachineData → MachineData → (Mem 64 → Prop) → Prop}
    (h : FnAt (Link standins) standinWorld.lib d a Pre Post) (hi : ∀ t s Q, Post t s Q → Post' t s Q) :
    FnAt (Link standins) standinWorld.lib d a Pre Post' := by
  intro t ra P R hP hc
  refine eventually_trans _ _ _ _ (h t ra P R hP hc) ?_
  rintro s ⟨h1, Q, hQ, h2⟩
  exact .done _ ⟨h1, Q, hi _ _ _ hQ, h2⟩

/-- A function that only sets registers, `V` being what it says about them. -/
theorem fn_of_run {d : Nat} {a : Int64} {V : MachineData → MachineData → Prop}
    {Pre : MachineData → (Mem 64 → Prop) → Prop} {Post : MachineData → MachineData → (Mem 64 → Prop) → Prop}
    (run : ∀ (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) (post : MachineState → Prop),
      (t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ R) →
      (∀ u : MachineData, u.dmem = t.dmem → u.df = t.df → SavedRegs t u →
        u.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8 → V t u → post ⟨u, ra⟩) → Runs (Link standins) t a post)
    (h : ∀ t P, Pre t P → ∃ Q, (∀ (m : Mem 64) R, (m =⋆ P ⋆ (standinWorld.lib ⋆ R)) → m =⋆ Q ⋆ (standinWorld.lib ⋆ R)) ∧
      ∀ u, V t u → Post t u Q) : FnAt (Link standins) standinWorld.lib d a Pre Post := by
  rintro t ra P R hP ⟨-, hdf, hm⟩
  obtain ⟨Q, hPQ, hQ⟩ := h t P hP
  refine run t ra _ _ hm fun u um ud us ur uv => ⟨rfl, Q, hQ u uv, ur, ud.trans hdf, us, ?_⟩
  rw [um]
  have := hPQ t.dmem (RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve d t.regs.rsp.toBitVec ⋆ R)) (mem_perm hm (by ac_rfl))
  exact Owned.intro (mem_perm (Q := RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve d t.regs.rsp.toBitVec ⋆ (Q ⋆ (standinWorld.lib ⋆ R)))) this (by ac_rfl))
    (Int.toBytes_length 8 _)

theorem same_mem {P Q : Mem 64 → Prop} (h : P = Q) (m : Mem 64) (R : Mem 64 → Prop)
    (hm : m =⋆ P ⋆ (standinWorld.lib ⋆ R)) : m =⋆ Q ⋆ (standinWorld.lib ⋆ R) := h ▸ hm

theorem any_ret {k : Nat} {f : Kraken.Label} (h : entry (Link standins) f = pcAt (Link standins) k) (hk : pcAt (Link standins) k = pcAt (Link standins) 334)
    (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) (post : MachineState → Prop)
    (hm : t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ R)
    (hp : ∀ u : MachineData, u.dmem = t.dmem → u.df = t.df → SavedRegs t u →
      u.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8 → True → post ⟨u, ra⟩) : Runs (Link standins) t (entry (Link standins) f) post := by
  rw [h, hk]; exact ret_any t ra R post hm fun u a b c d => hp u a b c d trivial

theorem pc335 : pcAt (Link standins) 335 = pcAt (Link standins) 334 := pc_label (l := "free") rfl
theorem pc336 : pcAt (Link standins) 336 = pcAt (Link standins) 334 := (pc_label (l := "curl_slist_free_all") rfl).trans pc335
theorem pc337 : pcAt (Link standins) 337 = pcAt (Link standins) 334 := (pc_label (l := "curl_easy_strerror") rfl).trans pc336
theorem pc395 : pcAt (Link standins) 395 = pcAt (Link standins) 394 := pc_label (l := "Sterm") rfl

/-- `Sterm`: terminates the string at `rdi` and returns. -/
theorem run_end {d : Nat} (t0 t : MachineData) (ra : Int64) (b : List UInt8) (hb : b.length = 1) (Q : Mem 64 → Prop) (R : Mem 64 → Prop)
    (Post : (Mem 64 → Prop) → Prop) (hQ : Post Q) (hsv : SavedRegs t0 t) (hsp : t.regs.rsp = t0.regs.rsp) (hdf : t.df = false)
    (hm : t.dmem =⋆ Eq (b.At t.regs.rdi.toBitVec) ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ R))
    (hR : Eq ([0].At t.regs.rdi.toBitVec) ⋆ R = Reserve d t0.regs.rsp.toBitVec ⋆ Q) :
    Runs (Link standins) t (pcAt (Link standins) 394) fun st => st.pc = ra ∧ ∃ Q', Q' = Q ∧ Post Q ∧
      SysV.Ret d Q ra t0 st.data := by
  refine run_term t _ b hb _ hm fun u ur ud um => ?_
  have hz : Int.toBytes 1 (0x0#8).toInt = [0] := by decide
  rw [hz] at um
  have um' : u.dmem =⋆ RetCell ra u.regs.rsp.toBitVec ⋆ (Reserve d t0.regs.rsp.toBitVec ⋆ Q) := by
    rw [ur, ← hR]; exact mem_perm um (by ac_rfl)
  refine ret_term u ra _ _ um' fun v vm vd vs vr => ⟨rfl, Q, rfl, hQ, ?_, vd.trans (ud.trans hdf), saved_trans hsv (saved_trans (by rw [SavedRegs, ur]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) vs), ?_⟩
  · rw [vr, ur, hsp]
  · rw [vm, ← hsp, ← ur]
    exact Owned.intro (by rw [ur, hsp] at um' ⊢; exact um') (Int.toBytes_length 8 _)

end
section
variable [WellFormedLayout (readRangeAsm ++ Link standins)]

theorem run_strlen (t : MachineData) (ra : Int64) (v : BitVec 64) (R R' : Mem 64 → Prop) {post : MachineState → Prop}
    (hv : t.dmem =⋆ Word v (t.regs.rdi.toBitVec + 0xfffffffffffffff8#64) ⋆ R')
    (hm : t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ R)
    (h : ∀ u : MachineData, u.dmem = t.dmem → u.df = t.df → SavedRegs t u →
      u.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8 → u.regs.rax.toBitVec = v - 1#64 → post ⟨u, ra⟩) :
    Runs (Link standins) t (pcAt (Link standins) 347) post := by
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }); exact hv
  case h_len => exact Int.toBytes_length 8 _
  kstep 2
  kstep 0
  tactic =>
  rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl ra.toBitVec, Int64.ofBitVec_toBitVec]
  exact .done _ (h _ rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (by simp (config := { zetaDelta := true })) (by simp (config := { zetaDelta := true }) [rt]))

omit [WellFormedLayout (readRangeAsm ++ Link standins)] in
theorem cut (i j : Nat) (a : BitVec 64) (h : i + j ≤ 64) : Owned (i + j) a = Owned i a ⋆ Owned j (a + .ofNat 64 i) :=
  Owned.split i j a (by omega)

theorem run_range {d : Nat} (a b : Nat) (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) (t : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (h64 : t.regs.rsi.toBitVec = 64#64) (hrc : t.regs.rcx.toBitVec = .ofNat 64 a) (hr8 : t.regs.r8.toBitVec = .ofNat 64 b) (hdf : t.df = false)
    (hm : t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve d t.regs.rsp.toBitVec ⋆ (Owned 64 t.regs.rdi.toBitVec ⋆ (standinWorld.lib ⋆ R)))) :
    Runs (Link standins) t (pcAt (Link standins) 359) fun st => st.pc = ra ∧ ∃ Q, (∃ pad : List UInt8, ((rangeLine a b).take 63 ++ 0 :: pad).length = 64 ∧
      Q = Eq (((rangeLine a b).take 63 ++ 0 :: pad).At t.regs.rdi.toBitVec)) ∧ SysV.Ret d (Q ⋆ (standinWorld.lib ⋆ R)) ra t st.data := by
  obtain ⟨la, -⟩ := natToBytes_bound ha
  obtain ⟨lb, -⟩ := natToBytes_bound hb
  obtain ⟨r, hr⟩ : ∃ r, 64 = 8 + (4 + (1 + ((natToBytes a).length + (1 + ((natToBytes b).length + (1 + r)))))) := ⟨64 - (15 + (natToBytes a).length + (natToBytes b).length), by omega⟩
  generalize hD : t.regs.rdi.toBitVec = D at hm ⊢
  generalize hG : Reserve d t.regs.rsp.toBitVec ⋆ (standinWorld.lib ⋆ R) = G
  have hm : t.dmem =⋆ Owned 64 D ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ G) := mem_perm hm (by rw [← hG]; ac_rfl)
  obtain ⟨A3, h3⟩ : ∃ A, A = D + .ofNat 64 8 + .ofNat 64 4 := ⟨_, rfl⟩
  obtain ⟨A4, h4⟩ : ∃ A, A = A3 + .ofNat 64 1 := ⟨_, rfl⟩
  obtain ⟨A5, h5⟩ : ∃ A, A = A4 + .ofNat 64 (natToBytes a).length := ⟨_, rfl⟩
  obtain ⟨A6, h6⟩ : ∃ A, A = A5 + .ofNat 64 1 := ⟨_, rfl⟩
  obtain ⟨A7, h7⟩ : ∃ A, A = A6 + .ofNat 64 (natToBytes b).length := ⟨_, rfl⟩
  obtain ⟨A8, h8⟩ : ∃ A, A = A7 + .ofNat 64 1 := ⟨_, rfl⟩
  have e3 : D + 12#64 = A3 := by rw [h3, BitVec.add_assoc]; rfl
  have e4 : D + 13#64 = A4 := by rw [h4, h3, BitVec.add_assoc, BitVec.add_assoc]; rfl
  rw [show Owned 64 D = Owned (8 + (4 + (1 + ((natToBytes a).length + (1 + ((natToBytes b).length + (1 + r))))))) D from congrArg (Owned · D) hr, cut 8 _ _ (by omega), cut 4 _ _ (by omega), ← h3, cut 1 _ A3 (by omega), ← h4,
    cut (natToBytes a).length _ A4 (by omega), ← h5, cut 1 _ A5 (by omega), ← h6, cut (natToBytes b).length _ A6 (by omega), ← h7, cut 1 r A7 (by omega), ← h8] at hm
  have text : ∀ pad : List UInt8, pad.length = r → Eq (((rangeLine a b).take 63 ++ 0 :: pad).At D) =
      Eq ((ascii "Range: b").At D) ⋆ (Eq ((ascii "ytes").At (D + .ofNat 64 8)) ⋆ (Eq ([0x3d].At A3) ⋆ (Eq ((natToBytes a).At A4) ⋆ (Eq ([0x2d].At A5) ⋆
        (Eq ((natToBytes b).At A6) ⋆ (Eq ([0].At A7) ⋆ Eq (pad.At A8))))))) := by
    intro pad hp
    have hs : (rangeLine a b).take 63 ++ 0 :: pad = ascii "Range: b" ++ (ascii "ytes" ++ ([0x3d] ++ (natToBytes a ++ ([0x2d] ++ (natToBytes b ++ ([0] ++ pad)))))) := by
      have e : rangeLine a b = ascii "Range: b" ++ (ascii "ytes" ++ ([0x3d] ++ (natToBytes a ++ ([0x2d] ++ natToBytes b)))) := by
        rw [rangeLine, rangeHeaderBytes, show ascii "Range: " = [82, 97, 110, 103, 101, 58, 32] by decide, show ascii "bytes=" = [98, 121, 116, 101, 115, 61] by decide,
          show ascii "Range: b" = [82, 97, 110, 103, 101, 58, 32, 98] by decide, show ascii "ytes" = [121, 116, 101, 115] by decide]
        simp
      have l1 : (ascii "Range: b").length = 8 := by decide
      have l2 : (ascii "ytes").length = 4 := by decide
      rw [List.take_of_length_le (by rw [e]; simp only [List.length_append, l1, l2, List.length_singleton]; omega), e]
      simp
    have l1 : (ascii "Range: b").length = 8 := by decide
    have l2 : (ascii "ytes").length = 4 := by decide
    have sp := fun (x y : List UInt8) (z : BitVec 64) (h : x.length + y.length ≤ 64) => Mem.At_append_sep x y z (by omega)
    rw [hs, sp _ _ _ (by simp only [List.length_append, l1, l2, List.length_singleton]; omega), l1,
      sp _ _ _ (by simp only [List.length_append, l2, List.length_singleton]; omega), l2, ← h3,
      sp _ _ _ (by simp only [List.length_append, List.length_singleton]; omega), show [(0x3d : UInt8)].length = 1 from rfl, ← h4,
      sp _ _ _ (by simp only [List.length_append, List.length_singleton]; omega), ← h5,
      sp _ _ _ (by simp only [List.length_append, List.length_singleton]; omega), show [(0x2d : UInt8)].length = 1 from rfl, ← h6,
      sp _ _ _ (by simp only [List.length_append, List.length_singleton]; omega), ← h7,
      sp _ _ _ (by simp only [List.length_singleton]; omega), show [(0 : UInt8)].length = 1 from rfl, ← h8]
  have b1 : Int.toBytes 8 (0x62203a65676e6152#64).toInt = ascii "Range: b" := by decide +kernel
  have b2 : Int.toBytes 4 (0x73657479#32).toInt = ascii "ytes" := by decide +kernel
  have b3 : Int.toBytes 1 (0x3d#8).toInt = [0x3d] := by decide +kernel
  have b5 : Int.toBytes 1 (0x2d#8).toInt = [0x2d] := by decide +kernel
  generalize hT : RetCell ra t.regs.rsp.toBitVec = T at hm
  refine run_is64 t _ h64 fun u0 r0 d0 m0 => ?_
  rw [← m0] at hm
  obtain ⟨x, hx, hm⟩ := Owned.elim (mem_perm (Q := Owned 8 D ⋆ (Owned 4 (D + .ofNat 64 8) ⋆ (Owned 1 A3 ⋆ (Owned (natToBytes a).length A4 ⋆ (Owned 1 A5 ⋆ (Owned (natToBytes b).length A6 ⋆ (Owned 1 A7 ⋆ (Owned r A8 ⋆ (T ⋆ G))))))))) hm (by ac_rfl))
  refine run_text u0 _ x hx _ (by rw [r0, hD]; exact hm) fun u1 s1 p1 i1 si1 c1 e1 d1 m1 => ?_
  rw [r0, hD, b1] at m1
  obtain ⟨x, hx, hm⟩ := Owned.elim (mem_perm (Q := Owned 4 (D + .ofNat 64 8) ⋆ (Eq ((ascii "Range: b").At D) ⋆ (Owned 1 A3 ⋆ (Owned (natToBytes a).length A4 ⋆ (Owned 1 A5 ⋆ (Owned (natToBytes b).length A6 ⋆ (Owned 1 A7 ⋆ (Owned r A8 ⋆ (T ⋆ G))))))))) m1 (by ac_rfl))
  refine run_ytes u1 _ x hx _ (by rw [i1, r0, hD]; exact hm) fun u2 r2 d2 m2 => ?_
  rw [i1, r0, hD, b2] at m2
  obtain ⟨x, hx, hm⟩ := Owned.elim (mem_perm (Q := Owned 1 A3 ⋆ (Eq ((ascii "ytes").At (D + .ofNat 64 8)) ⋆ (Eq ((ascii "Range: b").At D) ⋆ (Owned (natToBytes a).length A4 ⋆ (Owned 1 A5 ⋆ (Owned (natToBytes b).length A6 ⋆ (Owned 1 A7 ⋆ (Owned r A8 ⋆ (T ⋆ G))))))))) m2 (by ac_rfl))
  refine run_equals u2 _ x hx _ (by rw [r2, i1, r0, hD, e3]; exact hm) fun u3 r3 d3 m3 => ?_
  rw [r2, i1, r0, hD, e3, b3] at m3
  refine run_first u3 _ fun u4 s4 p4 si4 g4 d4 m4 i4 x4 c4 => ?_
  rw [r3, r2, i1, r0, hD, e4] at i4
  rw [← m4] at m3
  refine run_number u4 _ a (Eq ([0x3d].At A3) ⋆ (Eq ((ascii "ytes").At (D + .ofNat 64 8)) ⋆ (Eq ((ascii "Range: b").At D) ⋆ (Owned 1 A5 ⋆ (Owned (natToBytes b).length A6 ⋆ (Owned 1 A7 ⋆ (Owned r A8 ⋆ (T ⋆ G))))))))
    (by rw [x4, r3, r2, c1, r0, hrc]; exact small (by omega)) c4 (by omega) (by rw [i4]; exact mem_perm m3 (by ac_rfl)) fun u5 q5 i5 m5 => ?_
  rw [i4, ← h5] at i5
  rw [i4] at m5
  have si5 : u5.regs.rsi.toBitVec = 64#64 := by rw [q5.rsi, si4, r3, r2, si1, r0, h64]
  refine run_more u5 _ (fun _ u6 r6 d6 m6 => ?_) (fun h0 => absurd (si5.symm.trans h0) (by decide))
  rw [← m6] at m5
  obtain ⟨x, hx, hm⟩ := Owned.elim (mem_perm (Q := Owned 1 A5 ⋆ (Eq ((natToBytes a).At A4) ⋆ (Eq ([0x3d].At A3) ⋆ (Eq ((ascii "ytes").At (D + .ofNat 64 8)) ⋆ (Eq ((ascii "Range: b").At D) ⋆ (Owned (natToBytes b).length A6 ⋆ (Owned 1 A7 ⋆ (Owned r A8 ⋆ (T ⋆ G))))))))) m5 (by ac_rfl))
  refine run_dash u6 _ x hx _ (by rw [r6, i5]; exact hm) fun u7 r7 d7 m7 => ?_
  rw [r6, i5, b5] at m7
  refine run_second u7 _ fun u8 s8 p8 c8 d8 m8 i8 x8 si8 => ?_
  rw [r7, r6, i5] at i8
  replace i8 : u8.regs.rdi.toBitVec = A6 := i8.trans h6.symm
  rw [← m8] at m7
  refine run_number u8 _ b (Eq ([0x2d].At A5) ⋆ (Eq ((natToBytes a).At A4) ⋆ (Eq ([0x3d].At A3) ⋆ (Eq ((ascii "ytes").At (D + .ofNat 64 8)) ⋆ (Eq ((ascii "Range: b").At D) ⋆ (Owned 1 A7 ⋆ (Owned r A8 ⋆ (T ⋆ G))))))))
    (by rw [x8, r7, r6, q5.r8, g4, r3, r2, e1, r0, hr8]; exact small (by omega)) (by rw [c8, r7, r6, q5.rcx]; exact c4) (by omega) (by rw [i8]; exact mem_perm m7 (by ac_rfl)) fun u9 q9 i9 m9 => ?_
  rw [i8, ← h7] at i9
  rw [i8] at m9
  refine run_more u9 _ (fun h0 => absurd (by rw [q9.rsi]; exact si8) h0) (fun _ v rv dv mv => ?_)
  rw [← mv] at m9
  obtain ⟨pad, hp, hm⟩ := Owned.elim (mem_perm (Q := Owned r A8 ⋆ (Owned 1 A7 ⋆ (Eq ((natToBytes b).At A6) ⋆ (Eq ([0x2d].At A5) ⋆ (Eq ((natToBytes a).At A4) ⋆ (Eq ([0x3d].At A3) ⋆ (Eq ((ascii "ytes").At (D + .ofNat 64 8)) ⋆ (Eq ((ascii "Range: b").At D) ⋆ (T ⋆ G))))))))) m9 (by ac_rfl))
  obtain ⟨x, hx, hm⟩ := Owned.elim (mem_perm (Q := Owned 1 A7 ⋆ (Eq (pad.At A8) ⋆ (Eq ((natToBytes b).At A6) ⋆ (Eq ([0x2d].At A5) ⋆ (Eq ((natToBytes a).At A4) ⋆ (Eq ([0x3d].At A3) ⋆ (Eq ((ascii "ytes").At (D + .ofNat 64 8)) ⋆ (Eq ((ascii "Range: b").At D) ⋆ (T ⋆ G))))))))) hm (by ac_rfl))
  have sv : SavedRegs t v := by
    have a0 : SavedRegs t u0 := by rw [SavedRegs, r0]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    have a2 : SavedRegs u1 u3 := by rw [SavedRegs, r3, r2]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    have a6 : SavedRegs u5 u7 := by rw [SavedRegs, r7, r6]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    have a9 : SavedRegs u9 v := by rw [SavedRegs, rv]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact saved_trans a0 (saved_trans s1 (saved_trans a2 (saved_trans s4 (saved_trans q5.saved (saved_trans a6 (saved_trans s8 (saved_trans q9.saved a9)))))))
  have sp : v.regs.rsp = t.regs.rsp := by rw [rv, q9.rsp, p8, r7, r6, q5.rsp, p4, r3, r2, p1, r0]
  have dv' : v.df = false := by rw [dv, q9.df, d8, d7, d6, q5.df, d4, d3, d2, d1, d0, hdf]
  have vi : v.regs.rdi.toBitVec = A7 := by rw [rv, i9]
  refine eventually_trans _ _ _ _ (run_end (d := d) t v ra x hx (Eq (((rangeLine a b).take 63 ++ 0 :: pad).At D) ⋆ (standinWorld.lib ⋆ R))
    (Eq (pad.At A8) ⋆ (Eq ((natToBytes b).At A6) ⋆ (Eq ([0x2d].At A5) ⋆ (Eq ((natToBytes a).At A4) ⋆ (Eq ([0x3d].At A3) ⋆ (Eq ((ascii "ytes").At (D + .ofNat 64 8)) ⋆ (Eq ((ascii "Range: b").At D) ⋆ G)))))))
    (fun _ => True) trivial sv sp dv' (by rw [vi, sp, hT]; exact mem_perm hm (by ac_rfl)) (by rw [vi, text pad hp, ← hG]; ac_rfl)) ?_
  rintro s ⟨k1, -, rfl, -, k2⟩
  refine .done _ ⟨k1, _, ⟨pad, ?_, rfl⟩, k2⟩
  have l0 : ((rangeLine a b).take 63).length = 15 + (natToBytes a).length + (natToBytes b).length - 1 := by
    have : (rangeLine a b).length = 14 + (natToBytes a).length + (natToBytes b).length := by
      rw [rangeLine, rangeHeaderBytes, List.length_append, List.length_append, List.length_append, List.length_cons,
        show (ascii "Range: ").length = 7 by decide, show (ascii "bytes=").length = 6 by decide]; omega
    rw [List.length_take]; omega
  rw [List.length_append, List.length_cons, l0, hp]; omega

theorem ret_done {d : Nat} {t s : MachineData} {ra : Int64} {P Q R : Mem 64 → Prop}
    {Post : (Mem 64 → Prop) → Prop} (hQ : Post Q)
    (h1 : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8) (h2 : s.df = false) (h3 : SavedRegs t s)
    (hm : s.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve d t.regs.rsp.toBitVec ⋆ (Q ⋆ R))) :
    ∃ Q, Post Q ∧ SysV.Ret d (Q ⋆ R) ra t s :=
  ⟨Q, hQ, h1, h2, h3, Owned.intro hm (Int.toBytes_length 8 _)⟩

theorem run_flag (t : MachineData) (ra : Int64) (v : BitVec 64) (R R' : Mem 64 → Prop) {post : MachineState → Prop}
    (hv : t.dmem =⋆ Word v (t.regs.rdi.toBitVec + 8#64) ⋆ R')
    (hm : t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ R)
    (h : ∀ u : MachineData, u.dmem = t.dmem → u.df = t.df → SavedRegs t u →
      u.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8 → u.regs.rax.toBitVec = v → post ⟨u, ra⟩) :
    Runs (Link standins) t (pcAt (Link standins) 351) post := by
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }); exact hv
  case h_len => exact Int.toBytes_length 8 _
  kstep 1
  kstep 0
  tactic =>
  rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl ra.toBitVec, Int64.ofBitVec_toBitVec]
  exact .done _ (h _ rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (by simp (config := { zetaDelta := true })) (by simp (config := { zetaDelta := true }) [rt]))

theorem run_fail (t : MachineData) (old : BitVec 64) (R : Mem 64 → Prop)
    (post : MachineState → Prop) (hm : t.dmem =⋆ Word old (t.regs.rdi.toBitVec + 8#64) ⋆ R)
    (h : ∀ u : MachineData, (u.dmem =⋆ Word 1#64 (t.regs.rdi.toBitVec + 8#64) ⋆ R) → u.df = t.df → SavedRegs t u →
      u.regs.rsp = t.regs.rsp → u.regs.rax.toBitVec = 0#64 → Runs (Link standins) u (pcAt (Link standins) 358) post) :
    Runs (Link standins) t (pcAt (Link standins) 354) post := by
  have hst := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, Int.toBytes_length 8 _⟩ (1#64).toInt
  sym =>
  kstep 2
  case h_mem => tactic => simp (config := { zetaDelta := true }); exact hm
  case h_len => exact Int.toBytes_length 8 _
  kstep 0
  tactic => exact h _ (by simpa (config := { zetaDelta := true }) [rt, LeanS3Kraken.Refinement.Word] using hst) rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl (by simp (config := { zetaDelta := true }))

/-- `jarg` and `jstr` out of memory: null, and an exception is pending. -/
theorem copy_fails {d : Nat} {b : Bool} {o : Option (List UInt8)} {t w : MachineData} {ra : Int64} {R : Mem 64 → Prop} (hs : Still t w) (hdi : w.regs.rdi = t.regs.rdi) (hdf : t.df = false)
    (hm : w.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve d t.regs.rsp.toBitVec ⋆ (Jvm standinWorld t.regs.rdi.toBitVec b ⋆ (standinWorld.lib ⋆ R)))) :
    Runs (Link standins) w (pcAt (Link standins) 354) fun st => st.pc = ra ∧ ∃ Q, (∃ v b', (b' = false → b = false ∧ v = o) ∧
      Q = OStr standinWorld st.data.regs.rax.toBitVec v ⋆ Jvm standinWorld t.regs.rdi.toBitVec b') ∧ SysV.Ret d (Q ⋆ (standinWorld.lib ⋆ R)) ra t st.data := by
  refine run_fail w (if b then 1#64 else 0#64) (RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve d t.regs.rsp.toBitVec ⋆ (Word standinWorld.jniTable t.regs.rdi.toBitVec ⋆ (Word standinWorld.checkException (standinWorld.jniTable + 0x720#64) ⋆ (Word standinWorld.getAddress (standinWorld.jniTable + 0x730#64) ⋆ (Word standinWorld.getCapacity (standinWorld.jniTable + 0x738#64) ⋆ ((standinWorld.lib ⋆ R)))))))) _
    (mem_perm hm (by simp only [Jvm]; rw [show standinWorld.JvmState t.regs.rdi.toBitVec b = Word (if b then 1#64 else 0#64) (t.regs.rdi.toBitVec + 8#64) from rfl, hdi]; ac_rfl)) ?_
  intro u hm2 hd hsv hr hx
  have hm3 : u.dmem =⋆ RetCell ra u.regs.rsp.toBitVec ⋆ (Reserve d u.regs.rsp.toBitVec ⋆ (Jvm standinWorld t.regs.rdi.toBitVec true ⋆ (standinWorld.lib ⋆ R))) := by
    rw [hr, hs.2.1]; exact mem_perm hm2 (by simp only [Jvm]; rw [show standinWorld.JvmState t.regs.rdi.toBitVec true = Word 1#64 (t.regs.rdi.toBitVec + 8#64) from rfl, hdi]; ac_rfl)
  refine ret_jthrow u ra _ _ hm3 fun v h1 h2 h3 h4 h5 => ⟨rfl, ?_⟩
  exact ret_done (P := emp) ⟨none, true, fun e => (nomatch e), by rw [h5, hx, no_string, emp_sep]⟩ (by rw [h4, hr, hs.2.1]) (h2.trans (hd.trans (hs.2.2.trans hdf)))
    (saved_trans hs.1 (saved_trans hsv h3)) (by rw [h1, ← hs.2.1, ← hr]; exact hm3)

theorem standins_copy {d : Nat} {f : Kraken.Label} {needed : Prop} (hf : entry (Link standins) f = pcAt (Link standins) 400) :
    Copies standinWorld (Link standins) d f needed := by
  suffices h : ∀ o b, FnAt (Link standins) standinWorld.lib d (entry (Link standins) f)
      (fun t P => standinWorld.JStr t.regs.rsi.toBitVec o ∧ P = Jvm standinWorld t.regs.rdi.toBitVec b)
      (fun t s Q => ∃ v b', (b' = false → b = false ∧ v = o) ∧ Q = OStr standinWorld s.regs.rax.toBitVec v ⋆ Jvm standinWorld t.regs.rdi.toBitVec b') from
    fun o b => (h o b).weaken fun _ _ _ ⟨v, b', h1, h2⟩ => ⟨v, b', h1, fun _ => .inr (.inl trivial), h2⟩
  rintro o b t ra P R ⟨ho, rfl⟩ ⟨-, hdf, hm⟩
  rw [hf]
  refine test_zero t _ (fun h0 u ur ud um => ?_) (fun hne u ur ud um => ?_)
  · have hnone : o = none := by
      rcases ho with ⟨-, h⟩ | ⟨c, hc, h, -⟩
      · exact h
      · refine absurd (UInt8.toBitVec_inj.mp ?_) hc
        have := congrArg (BitVec.setWidth 8) (h.symm.trans h0)
        simpa using this
    refine finish ret420 d ra R (OStr standinWorld 0#64 none ⋆ Jvm standinWorld t.regs.rdi.toBitVec b) (same (still_refl t), ur, ud) hdf (by rw [um, no_string, emp_sep]; exact hm)
      fun s hr hp hret => ⟨hp, _, ⟨none, b, fun h => ⟨h, hnone.symm⟩, ?_⟩, hret⟩
    rw [hr, ur]; show _ = OStr standinWorld t.regs.rsi.toBitVec none ⋆ _; rw [h0]
  obtain ⟨c, hc, hsi, rfl⟩ : ∃ c : UInt8, c ≠ 0 ∧ t.regs.rsi.toBitVec = c.toBitVec.setWidth 64 ∧ o = some [c] := by
    rcases ho with ⟨h, -⟩ | h
    · exact absurd h hne
    · exact h
  have q0 : Still t u := same (still_refl t), ur, ud
  obtain ⟨J, hJ⟩ : ∃ J, J = Jvm standinWorld t.regs.rdi.toBitVec b := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = J ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ Reserve d t.regs.rsp.toBitVec ⋆ R) := ⟨_, rfl⟩
  obtain ⟨L, m1, hL⟩ := lib_open (mem_perm (Q := standinWorld.lib ⋆ T) hm (by rw [hT, hJ]; ac_rfl))
  obtain ⟨v, ⟨B0, m2, -⟩, hfree⟩ := arena_open m1
  refine arena1 u _ v (B0 ⋆ (L ⋆ T)) (by rw [um]; exact m2) (fun _ w wr wd wm => ?_) (fun hv w wr wd wm => ?_)
  · exact copy_fails (same q0, wr, wd) (by rw [wr]; show u.regs.rdi = _; rw [ur]) hdf (by rw [wm, um]; exact hm)
  obtain ⟨hv0, B1, m3, hback⟩ := hfree hv
  have q1 : Still t w := same q0, wr, wd
  refine take1 w _ v (Free v ⋆ (B1 ⋆ (L ⋆ T))) (by rw [wr]) (by rw [wm, um]; exact m3) fun u1 r1 d1 n1 => ?_
  have q2 : Still t u1 := same q1, r1, d1
  have x1 : u1.regs.rax.toBitVec = v + 8#64 := by rw [r1, wr]
  have i1 : u1.regs.rsi = t.regs.rsi := by rw [r1]; show w.regs.rsi = _; rw [wr]; show u.regs.rsi = _; rw [ur]
  rw [show w.regs.rax.toBitVec = v from by rw [wr]] at n1
  have m4 : u1.dmem =⋆ Free v ⋆ (standinWorld.lib ⋆ T) := by
    rw [← hL]
    exact mem_perm (sep_mono (P := Word (v + 0x40#64) 0x102340#64 ⋆ B1) hback (fun _ h => h) (mem_perm (Q := (Word (v + 0x40#64) 0x102340#64 ⋆ B1) ⋆ (Free v ⋆ (L ⋆ T))) n1 (by ac_rfl))) (by ac_rfl)
  rw [Free] at m4
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = Owned 8 (v + 16#64) ⋆ (Owned 8 (v + 24#64) ⋆ (Owned 8 (v + 32#64) ⋆ Owned 24 (v + 40#64))) := ⟨_, rfl⟩
  refine put410 u1 _ (Owned 8 (v + 8#64) ⋆ (Z ⋆ (standinWorld.lib ⋆ T))) (by rw [x1, back8]; exact mem_perm m4 (by rw [hZ]; ac_rfl)) fun u2 r2 d2 n2 => ?_
  rw [x1, back8] at n2
  refine put411 u2 _ (Word 2#64 v ⋆ (Z ⋆ (standinWorld.lib ⋆ T))) (by rw [r2, x1]; exact mem_perm n2 (by ac_rfl)) fun u3 r3 d3 n3 => ?_
  rw [r2, x1, i1, hsi] at n3
  have hbytes : Word (c.toBitVec.setWidth 64) (v + 8#64) = Eq (([c] ++ [0]).At (v + 8#64)) ⋆ Eq ((List.replicate 6 (0 : UInt8)).At (v + 8#64 + 2#64)) := by
    have e : ∀ x : BitVec 8, Int.toBytes 8 (x.setWidth 64).toInt = ([UInt8.ofBitVec x] ++ [0]) ++ List.replicate 6 0 := by decide +kernel
    show Eq _ = _
    rw [e c.toBitVec, at_append _ _ _ (by simp)]; rfl
  have hstr : OStr standinWorld (v + 8#64) (some [c]) = Eq (([c] ++ [0]).At (v + 8#64)) ⋆ Word 2#64 v := by
    rw [show OStr standinWorld (v + 8#64) (some [c]) = MStr standinWorld (v + 8#64) [c] from rfl, mstr_eq hv0, back8]; rfl
  have m5 := absorb (P := Eq ((List.replicate 6 (0 : UInt8)).At (v + 8#64 + 2#64)) ⋆ Z) (Q := OStr standinWorld (v + 8#64) (some [c])) (R := T)
    (mem_perm n3 (by rw [hstr, hbytes]; ac_rfl))
  refine finish ret420 d ra R (OStr standinWorld (v + 8#64) (some [c]) ⋆ Jvm standinWorld t.regs.rdi.toBitVec b) (same (same q2, r2, d2), r3, d3) hdf (mem_perm m5 (by rw [hT, hJ]; ac_rfl))
    fun s hr hp hret => ⟨hp, _, ⟨some [c], b, fun h => ⟨h, rfl⟩, ?_⟩, hret⟩
  rw [hr, r3, r2, x1]

theorem standins_before (d : Nat) : OutsideBefore standinWorld (Link standins) d (refServe (ascii "r")) exState where
  jarg := standins_copy ((entry_at (k := 398) rfl).trans pc398)
  jstr := standins_copy ((entry_at (k := 399) rfl).trans pc399)
  checkException b := by
    rintro t ra P R rfl ⟨-, hdf, hm⟩
    rw [show Int64.ofBitVec standinWorld.checkException = pcAt (Link standins) 351 from Int64.ofBitVec_toBitVec _]
    refine run_flag t ra (if b then 1#64 else 0#64) (Reserve d t.regs.rsp.toBitVec ⋆ (Jvm standinWorld t.regs.rdi.toBitVec b ⋆ (standinWorld.lib ⋆ R)))
      (RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve d t.regs.rsp.toBitVec ⋆ (Word standinWorld.jniTable t.regs.rdi.toBitVec ⋆ (Word standinWorld.checkException (standinWorld.jniTable + 0x720#64) ⋆ (Word standinWorld.getAddress (standinWorld.jniTable + 0x730#64) ⋆ (Word standinWorld.getCapacity (standinWorld.jniTable + 0x738#64) ⋆ ((standinWorld.lib ⋆ R))))))))
      (mem_perm hm (by simp only [Jvm]; rw [show standinWorld.JvmState t.regs.rdi.toBitVec b = Word (if b then 1#64 else 0#64) (t.regs.rdi.toBitVec + 8#64) from rfl]; ac_rfl)) hm fun u um ud us ur ux => ⟨rfl, _, ⟨?_, rfl⟩, ur, ud.trans hdf, us, ?_⟩
    · rw [ux]; cases b <;> decide
    · rw [um]; exact Owned.intro (bs := Int.toBytes 8 ra.toBitVec.toInt) hm (Int.toBytes_length 8 _)
  getAddress buf cap := by
    refine fn_of_run (V := fun t u => u.regs.rax.toBitVec = t.regs.rsi.toBitVec)
      (by rw [show Int64.ofBitVec standinWorld.getAddress = pcAt (Link standins) 338 from (Int64.ofBitVec_toBitVec _).trans rfl]; exact ret_rsi) ?_
    rintro t P ⟨h, rfl⟩
    exact ⟨_, same_mem rfl, fun u hu => ⟨hu.trans h.1, rfl⟩⟩
  getCapacity buf cap := by
    refine fn_of_run (V := fun t u => u.regs.rax.toBitVec = 8#64)
      (by rw [show Int64.ofBitVec standinWorld.getCapacity = pcAt (Link standins) 341 from Int64.ofBitVec_toBitVec _]; exact ret_cap) ?_
    rintro t P ⟨h, rfl⟩
    exact ⟨_, same_mem rfl, fun u hu => ⟨hu.trans h.2.symm, rfl⟩⟩
  build_host bucket region endpoint _ _ _ _ _ := by
    rintro t ra P R ⟨-, rfl⟩ ⟨-, hdf, hm⟩
    rw [entry_at (k := 395) rfl, pc395]
    generalize hK : MStr standinWorld t.regs.rdx.toBitVec bucket ⋆ (MStr standinWorld t.regs.rcx.toBitVec region ⋆ OStr standinWorld t.regs.r8.toBitVec endpoint) = K at hm ⊢
    obtain ⟨bs, hbs, hm⟩ := Owned.elim (mem_perm (Q := Owned 256 t.regs.rdi.toBitVec ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve d t.regs.rsp.toBitVec ⋆ (K ⋆ (standinWorld.lib ⋆ R))))) hm (by ac_rfl))
    obtain ⟨x, tl, rfl⟩ : ∃ x tl, bs = x :: tl := by cases bs with | nil => simp at hbs | cons x tl => exact ⟨x, tl, rfl⟩
    have sp : ∀ y : UInt8, Eq ((y :: tl).At t.regs.rdi.toBitVec) = Eq ([y].At t.regs.rdi.toBitVec) ⋆ Eq (tl.At (t.regs.rdi.toBitVec + .ofNat 64 1)) :=
      fun y => Mem.At_append_sep [y] tl t.regs.rdi.toBitVec (by simp at hbs ⊢; omega)
    rw [sp] at hm
    refine eventually_trans _ _ _ _ (run_end (d := d) t t ra [x] rfl ((Eq ((0 :: tl).At t.regs.rdi.toBitVec) ⋆ K) ⋆ (standinWorld.lib ⋆ R)) (Eq (tl.At (t.regs.rdi.toBitVec + .ofNat 64 1)) ⋆ (Reserve d t.regs.rsp.toBitVec ⋆ (K ⋆ (standinWorld.lib ⋆ R)))) (fun _ => True) trivial ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl hdf (mem_perm hm (by ac_rfl)) (by rw [sp]; ac_rfl)) ?_
    rintro s ⟨h1, -, rfl, -, h2⟩
    exact .done _ ⟨h1, _, ⟨0 :: tl, hbs, by simp, by rw [hK]⟩, h2⟩
  acquire host _ := (standin_acquire d host).weaken fun _ _ _ ⟨st, h⟩ => ⟨st, fun _ => trivial, h⟩
  snprintf_range a b ha hb := by
    rintro t ra P R ⟨h64, -, hrc, hr8, rfl⟩ ⟨-, hdf, hm⟩
    rw [entry_at (k := 359) rfl]
    exact run_range a b ha hb t ra R h64 hrc hr8 hdf hm
  append lines line pad h := (standin_append d lines line pad h).weaken fun _ _ _ h => ⟨fun _ => trivial, h⟩
  setopt_url o status url := (standin_url d o status url).weaken fun _ _ _ ⟨v, hv, h⟩ => ⟨v, hv.imp_left (⟨·, trivial⟩), h⟩
  setopt_headers o status := standin_headers d o status
  setopt_write o status := standin_write d o status
  setopt_data o status := standin_data d o status
  perform o status lines buf data _ _ _ := (standin_perform d o status lines buf data).weaken
    fun _ _ _ ⟨a, b, c, h1, h2, h3⟩ => ⟨a, b, c, h1, h2, fun _ => .inl trivial, h3⟩

theorem standins_sign (d : Nat) : Signs standinWorld (Link standins) d (fun _ _ _ lines => lines = []) (fun _ _ _ => False) := by
  intro o status bucket key region pr sha _ _ _ _ _ _ _
  refine fn_of_run (V := fun t u => u.regs.rax.toBitVec = 0#64) (by rw [entry_at (k := 344) rfl]; exact ret_zero) ?_
  rintro t P ⟨-, -, rfl⟩
  refine ⟨_, fun m R hm => ?_, fun u h => ⟨0#64, [], status, false, by rw [h]; exact ⟨rfl, rfl, by simp⟩, rfl⟩⟩
  refine sep_mono (fun _ h => ?_) (fun _ h => h) hm
  refine sep_mono (fun _ => word_owned') (fun _ h => ?_) h
  refine sep_mono (fun _ => word_owned') (fun _ h => ?_) h
  rw [slist_eq (.inl ⟨rfl, rfl⟩), emp_sep]
  exact h

theorem standins_url (d : Nat) : OutsideUrl standinWorld (Link standins) d where
  strlen s _ := by
    rintro t ra P R rfl ⟨-, hdf, hm⟩
    rw [entry_at (k := 347) rfl]
    obtain ⟨hp, hm2⟩ : t.regs.rdi.toBitVec ≠ 0#64 ∧ (t.dmem =⋆ (Eq ((s ++ [0]).At t.regs.rdi.toBitVec) ⋆ Word (.ofNat 64 (s ++ [0]).length) (t.regs.rdi.toBitVec + 0xfffffffffffffff8#64)) ⋆
        (RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve d t.regs.rsp.toBitVec ⋆ (standinWorld.lib ⋆ R)))) := by
      exact sep_fact (mem_perm (Q := MStr standinWorld t.regs.rdi.toBitVec s ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve d t.regs.rsp.toBitVec ⋆ (standinWorld.lib ⋆ R)))) hm (by ac_rfl))
    refine run_strlen t ra (.ofNat 64 (s ++ [0]).length) _ (Eq ((s ++ [0]).At t.regs.rdi.toBitVec) ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve d t.regs.rsp.toBitVec ⋆ (standinWorld.lib ⋆ R)))) (mem_perm hm2 (by ac_rfl)) (mem_perm (Q := RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve d t.regs.rsp.toBitVec ⋆ (MStr standinWorld t.regs.rdi.toBitVec s ⋆ (standinWorld.lib ⋆ R)))) hm (by ac_rfl)) fun u um ud us ur ux => ⟨rfl, _, ⟨?_, rfl⟩, ur, ud.trans hdf, us, ?_⟩
    · rw [ux, List.length_append, List.length_singleton, BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ _
    · rw [um]; exact Owned.intro (bs := Int.toBytes 8 ra.toBitVec.toInt) hm (Int.toBytes_length 8 _)
  asprintf a b c pad _ _ hc := (standin_asprintf d a b c pad hc).weaken
    fun _ _ _ ⟨p, url, hu, h⟩ => ⟨p, url, hu.imp_left (⟨·, trivial⟩), h⟩

theorem standins_literals : Literals standins standinWorld where
  range := trivial
  sha := trivial
  get := trivial
  buffer := trivial
  memory := trivial
  message := trivial
  url := trivial
  hex := ⟨_, rfl⟩
  sink := rfl

theorem run_jthrow [WellFormedLayout (readRangeAsm ++ Link standins)] (t : MachineData) (old : BitVec 64) (R : Mem 64 → Prop)
    (post : MachineState → Prop) (hm : t.dmem =⋆ Word old (t.regs.rdi.toBitVec + 8#64) ⋆ R)
    (h : ∀ u : MachineData, (u.dmem =⋆ Word 1#64 (t.regs.rdi.toBitVec + 8#64) ⋆ R) → u.df = t.df → SavedRegs t u →
      u.regs.rsp = t.regs.rsp → Runs (Link standins) u (pcAt (Link standins) 358) post) :
    Runs (Link standins) t (pcAt (Link standins) 356) post := by
  have hst := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, Int.toBytes_length 8 _⟩ (1#64).toInt
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }); exact hm
  case h_len => exact Int.toBytes_length 8 _
  kstep 0
  tactic => exact h _ (by simpa (config := { zetaDelta := true }) [rt, LeanS3Kraken.Refinement.Word] using hst) rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl



theorem standins_after (d : Nat) : Outside standinWorld (Link standins) d where
  free := by
    refine fn_of_run (any_ret (entry_at (k := 334) rfl) rfl) ?_
    rintro t P rfl
    exact ⟨_, fun m R => absorb_lib, fun u _ => rfl⟩
  slist_free_all lines := by
    refine fn_of_run (any_ret (entry_at (k := 335) rfl) pc335) ?_
    rintro t P rfl
    exact ⟨_, fun m R h => sep_mono (fun _ h => h.2) (fun _ h => h) h, fun u _ => rfl⟩
  strerror := by
    refine fn_of_run (any_ret (entry_at (k := 336) rfl) pc336) ?_
    rintro t P rfl
    exact ⟨_, same_mem rfl, fun u _ => ⟨rfl, [], trivial⟩⟩
  getinfo o status old := (standin_getinfo d o status old).weaken fun _ _ _ ⟨v, hv, h⟩ => ⟨v, hv.imp_right (⟨·, trivial⟩), h⟩
  jthrow_const := by
    rintro t ra P R ⟨-, rfl⟩ ⟨-, hdf, hm⟩
    rw [entry_at (k := 356) rfl]
    refine run_jthrow t (if false then 1#64 else 0#64) (RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve d t.regs.rsp.toBitVec ⋆ (Word standinWorld.jniTable t.regs.rdi.toBitVec ⋆ (Word standinWorld.checkException (standinWorld.jniTable + 0x720#64) ⋆ (Word standinWorld.getAddress (standinWorld.jniTable + 0x730#64) ⋆ (Word standinWorld.getCapacity (standinWorld.jniTable + 0x738#64) ⋆ ((standinWorld.lib ⋆ R)))))))) _
      (mem_perm hm (by simp only [Jvm]; rw [show standinWorld.JvmState t.regs.rdi.toBitVec false = Word (if false then 1#64 else 0#64) (t.regs.rdi.toBitVec + 8#64) from rfl]; ac_rfl)) ?_
    intro u hm2 hd hsv hr
    have hm3 : u.dmem =⋆ RetCell ra u.regs.rsp.toBitVec ⋆ (Reserve d u.regs.rsp.toBitVec ⋆ (Jvm standinWorld t.regs.rdi.toBitVec true ⋆ (standinWorld.lib ⋆ R))) := by
      rw [hr]; exact mem_perm hm2 (by simp only [Jvm]; rw [show standinWorld.JvmState t.regs.rdi.toBitVec true = Word 1#64 (t.regs.rdi.toBitVec + 8#64) from rfl]; ac_rfl)
    refine ret_jthrow u ra _ _ hm3 fun v h1 h2 h3 h4 _ => ⟨rfl, ?_⟩
    exact ret_done (P := emp) rfl (by rw [h4, hr]) (h2.trans (hd.trans hdf))
      (saved_trans hsv h3) (by rw [h1, ← hr]; exact hm3)
  jthrow_msg := by
    rintro msg - - t ra P R rfl ⟨-, hdf, hm⟩
    rw [entry_at (k := 356) rfl]
    refine run_jthrow t (if false then 1#64 else 0#64) (RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve d t.regs.rsp.toBitVec ⋆ (Word standinWorld.jniTable t.regs.rdi.toBitVec ⋆ (Word standinWorld.checkException (standinWorld.jniTable + 0x720#64) ⋆ (Word standinWorld.getAddress (standinWorld.jniTable + 0x730#64) ⋆ (Word standinWorld.getCapacity (standinWorld.jniTable + 0x738#64) ⋆ (Eq (msg.At t.regs.rsi.toBitVec) ⋆ (standinWorld.lib ⋆ R)))))))) _
      (mem_perm hm (by simp only [Jvm]; rw [show standinWorld.JvmState t.regs.rdi.toBitVec false = Word (if false then 1#64 else 0#64) (t.regs.rdi.toBitVec + 8#64) from rfl]; ac_rfl)) ?_
    intro u hm2 hd hsv hr
    have hm3 : u.dmem =⋆ RetCell ra u.regs.rsp.toBitVec ⋆ (Reserve d u.regs.rsp.toBitVec ⋆ ((Jvm standinWorld t.regs.rdi.toBitVec true ⋆ Eq (msg.At t.regs.rsi.toBitVec)) ⋆ (standinWorld.lib ⋆ R))) := by
      rw [hr]; exact mem_perm hm2 (by simp only [Jvm]; rw [show standinWorld.JvmState t.regs.rdi.toBitVec true = Word 1#64 (t.regs.rdi.toBitVec + 8#64) from rfl]; ac_rfl)
    refine ret_jthrow u ra _ _ hm3 fun v h1 h2 h3 h4 _ => ⟨rfl, ?_⟩
    exact ret_done (P := emp) rfl (by rw [h4, hr]) (h2.trans (hd.trans hdf))
      (saved_trans hsv h3) (by rw [h1, ← hr]; exact hm3)
  snprintf_msg := by
    rintro key t ra P R ⟨h128, -, rfl⟩ ⟨-, hdf, hm⟩
    rw [entry_at (k := 359) rfl]
    generalize hK : MStr standinWorld t.regs.rcx.toBitVec key = K at hm ⊢
    refine run_is128 t _ h128 fun u ur ud um => ?_
    obtain ⟨bs, hbs, hm⟩ := Owned.elim (mem_perm (Q := Owned 128 t.regs.rdi.toBitVec ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve d t.regs.rsp.toBitVec ⋆ (K ⋆ (standinWorld.lib ⋆ R))))) hm (by ac_rfl))
    obtain ⟨x, tl, rfl⟩ : ∃ x tl, bs = x :: tl := by cases bs with | nil => simp at hbs | cons x tl => exact ⟨x, tl, rfl⟩
    have sp : ∀ y : UInt8, Eq ((y :: tl).At t.regs.rdi.toBitVec) = Eq ([y].At t.regs.rdi.toBitVec) ⋆ Eq (tl.At (t.regs.rdi.toBitVec + .ofNat 64 1)) :=
      fun y => Mem.At_append_sep [y] tl t.regs.rdi.toBitVec (by simp at hbs ⊢; omega)
    rw [sp, ← um] at hm
    refine eventually_trans _ _ _ _ (run_end (d := d) t u ra [x] rfl ((Eq ((0 :: tl).At t.regs.rdi.toBitVec) ⋆ K) ⋆ (standinWorld.lib ⋆ R))
      (Eq (tl.At (t.regs.rdi.toBitVec + .ofNat 64 1)) ⋆ (Reserve d t.regs.rsp.toBitVec ⋆ (K ⋆ (standinWorld.lib ⋆ R)))) (fun _ => True) trivial
      (by rw [SavedRegs, ur]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) (by rw [ur]) (ud.trans hdf) (by rw [ur]; exact mem_perm hm (by ac_rfl)) (by rw [ur, sp]; ac_rfl)) ?_
    rintro s ⟨h1, -, rfl, -, h2⟩
    exact .done _ ⟨h1, _, ⟨0 :: tl, hbs, by simp, by rw [hK]⟩, h2⟩

/-- **Every assumption on the called code holds at once**, for these stand-ins and an S3 that
    has the object. -/
theorem standins_callees (d : Nat) : Callees standins standinWorld d (refServe (ascii "r")) exState (fun _ _ _ lines => lines = []) (fun _ _ _ => False) :=
  ⟨standins_literals, standins_before d, standins_sign d, standins_url d, standins_after d⟩

end

end LeanS3Kraken.Refinement
