module

/-
The compiled `jthrow`, from entry to return, and what the other helpers share with it.
-/
import Kraken.SeparationTactics
import Kraken.Tactics
import Kraken.X64.Parser
import Kraken.X64.Sep
import Std.Tactic.BVDecide
public import LeanS3Kraken.Refinement.Helpers.Steps

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Parser Kraken.X64.Stack Kraken.X64.SysV Std.ExtHashMap

@[expose] public section

namespace LeanS3Kraken.Refinement

open LeanS3Kraken.Spec LeanS3Kraken.Implementation LeanS3Kraken.Assumptions

section
variable (a b c e f1 f2 f3 f4 f5 : Mem 64 → Prop)
theorem show_rest_findClass : a ⋆ (b ⋆ (c ⋆ (e ⋆ (f1 ⋆ (f2 ⋆ (f3 ⋆ (f4 ⋆ f5))))))) = a ⋆ (f1 ⋆ (b ⋆ (c ⋆ (e ⋆ (f2 ⋆ (f3 ⋆ (f4 ⋆ (f5)))))))) := by ac_rfl
theorem show_rest_throwNew : a ⋆ (b ⋆ (c ⋆ (e ⋆ (f1 ⋆ (f2 ⋆ (f3 ⋆ (f4 ⋆ f5))))))) = a ⋆ (f2 ⋆ (b ⋆ (c ⋆ (e ⋆ (f1 ⋆ (f3 ⋆ (f4 ⋆ (f5)))))))) := by ac_rfl
theorem show_rest_getChars : a ⋆ (b ⋆ (c ⋆ (e ⋆ (f1 ⋆ (f2 ⋆ (f3 ⋆ (f4 ⋆ f5))))))) = a ⋆ (f3 ⋆ (b ⋆ (c ⋆ (e ⋆ (f1 ⋆ (f2 ⋆ (f4 ⋆ (f5)))))))) := by ac_rfl
theorem show_rest_releaseChars : a ⋆ (b ⋆ (c ⋆ (e ⋆ (f1 ⋆ (f2 ⋆ (f3 ⋆ (f4 ⋆ f5))))))) = a ⋆ (f4 ⋆ (b ⋆ (c ⋆ (e ⋆ (f1 ⋆ (f2 ⋆ (f3 ⋆ (f5)))))))) := by ac_rfl
theorem show_rest_checkException : a ⋆ (b ⋆ (c ⋆ (e ⋆ (f1 ⋆ (f2 ⋆ (f3 ⋆ (f4 ⋆ f5))))))) = a ⋆ (b ⋆ (c ⋆ (e ⋆ (f1 ⋆ (f2 ⋆ (f3 ⋆ (f4 ⋆ (f5)))))))) := by ac_rfl
end

section
variable {w : World} {j : Jni} {ext : Program} [WellFormedLayout (readRangeAsm ++ ext)] {d : Nat}
theorem jvm_findClass (h : OutsideHelpers w j ext d) (E : BitVec 64) (b : Bool) : ∃ K : Mem 64 → Prop,
    Jvm w E b = Word w.jniTable E ⋆ (Word j.findClass (w.jniTable + 0x30#64) ⋆ K) :=
  ⟨_, by rw [Jvm, h.table]; first | done | exact show_rest_findClass _ _ _ _ _ _ _ _ _⟩
theorem jvm_throwNew (h : OutsideHelpers w j ext d) (E : BitVec 64) (b : Bool) : ∃ K : Mem 64 → Prop,
    Jvm w E b = Word w.jniTable E ⋆ (Word j.throwNew (w.jniTable + 0x70#64) ⋆ K) :=
  ⟨_, by rw [Jvm, h.table]; first | done | exact show_rest_throwNew _ _ _ _ _ _ _ _ _⟩
theorem jvm_getChars (h : OutsideHelpers w j ext d) (E : BitVec 64) (b : Bool) : ∃ K : Mem 64 → Prop,
    Jvm w E b = Word w.jniTable E ⋆ (Word j.getChars (w.jniTable + 0x548#64) ⋆ K) :=
  ⟨_, by rw [Jvm, h.table]; first | done | exact show_rest_getChars _ _ _ _ _ _ _ _ _⟩
theorem jvm_releaseChars (h : OutsideHelpers w j ext d) (E : BitVec 64) (b : Bool) : ∃ K : Mem 64 → Prop,
    Jvm w E b = Word w.jniTable E ⋆ (Word j.releaseChars (w.jniTable + 0x550#64) ⋆ K) :=
  ⟨_, by rw [Jvm, h.table]; first | done | exact show_rest_releaseChars _ _ _ _ _ _ _ _ _⟩
theorem jvm_checkException (h : OutsideHelpers w j ext d) (E : BitVec 64) (b : Bool) : ∃ K : Mem 64 → Prop,
    Jvm w E b = Word w.jniTable E ⋆ (Word w.checkException (w.jniTable + 0x720#64) ⋆ K) :=
  ⟨_, by rw [Jvm, h.table]; first | done | exact show_rest_checkException _ _ _ _ _ _ _ _ _⟩
end

theorem frame3 (d : Nat) (S : BitVec 64) (hd : d ≤ 2 ^ 34) : Reserve (d + 0x20) (S + 0x18#64) =
    Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S + 0x10#64))))) := by
  have a0 : S + 0x18#64 - BitVec.ofNat 64 (d + 0x20) = S - 8#64 - BitVec.ofNat 64 d := by
    rw [BitVec.ofNat_add]; bv_omega
  have a1 : S - 8#64 - BitVec.ofNat 64 d + BitVec.ofNat 64 d = S - 8#64 := BitVec.sub_add_cancel _ _
  have a2 : S - 8#64 + BitVec.ofNat 64 8 = S := BitVec.sub_add_cancel _ _
  have b (x y n : Nat) (h : x + n = y) : S + BitVec.ofNat 64 x + BitVec.ofNat 64 n = S + BitVec.ofNat 64 y := by
    subst h; rw [BitVec.add_assoc, BitVec.ofNat_add]
  show Owned (d + 0x20) _ = _
  rw [a0, Owned.split d 0x20 _ (by omega), a1,
    show Owned 0x20 (S - 8#64) = Owned (8 + (8 + (8 + (8)))) (S - 8#64) from rfl,
    Owned.split 8 _ _ (by omega), a2, Owned.split 8 _ _ (by omega), Owned.split 8 _ _ (by omega), b 8 16 8 rfl]
  simp only [Reserve]
  ac_rfl

theorem frame5 (d : Nat) (S : BitVec 64) (hd : d ≤ 2 ^ 34) : Reserve (d + 0x30) (S + 0x28#64) =
    Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x20#64))))))) := by
  have a0 : S + 0x28#64 - BitVec.ofNat 64 (d + 0x30) = S - 8#64 - BitVec.ofNat 64 d := by
    rw [BitVec.ofNat_add]; bv_omega
  have a1 : S - 8#64 - BitVec.ofNat 64 d + BitVec.ofNat 64 d = S - 8#64 := BitVec.sub_add_cancel _ _
  have a2 : S - 8#64 + BitVec.ofNat 64 8 = S := BitVec.sub_add_cancel _ _
  have b (x y n : Nat) (h : x + n = y) : S + BitVec.ofNat 64 x + BitVec.ofNat 64 n = S + BitVec.ofNat 64 y := by
    subst h; rw [BitVec.add_assoc, BitVec.ofNat_add]
  show Owned (d + 0x30) _ = _
  rw [a0, Owned.split d 0x30 _ (by omega), a1,
    show Owned 0x30 (S - 8#64) = Owned (8 + (8 + (8 + (8 + (8 + (8)))))) (S - 8#64) from rfl,
    Owned.split 8 _ _ (by omega), a2, Owned.split 8 _ _ (by omega), Owned.split 8 _ _ (by omega), b 8 16 8 rfl, Owned.split 8 _ _ (by omega), b 16 24 8 rfl, Owned.split 8 _ _ (by omega), b 24 32 8 rfl]
  simp only [Reserve]
  ac_rfl

set_option maxRecDepth 8000 in
theorem jthrow_entry (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers ext))] :
    entry (Headers (Helpers ext)) "jthrow" = pcAt (Headers (Helpers ext)) 787 :=
  Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf (by rfl))

set_option maxRecDepth 8000 in
theorem jstr_entry (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers ext))] :
    entry (Headers (Helpers ext)) "jstr" = pcAt (Headers (Helpers ext)) 808 :=
  Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf (by rfl))

set_option maxRecDepth 8000 in
theorem jarg_entry (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers ext))] :
    entry (Headers (Helpers ext)) "jarg" = pcAt (Headers (Helpers ext)) 870 :=
  Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf (by rfl))

set_option maxRecDepth 8000 in
theorem build_host_entry (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers ext))] :
    entry (Headers (Helpers ext)) "build_host" = pcAt (Headers (Helpers ext)) 895 :=
  Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf (by rfl))

/-- **The compiled `jthrow` leaves an exception pending.** The message is a constant, or in `M`. -/
theorem jthrow_correct (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers ext))] (w : World) {j : Jni} {d : Nat} (hd : d ≤ 2 ^ 34)
    (h : OutsideHelpers w j (Headers (Helpers ext)) d) (lit : HelperLiterals w ext) (M : Mem 64 → Prop) (msg : List UInt8) :
    FnAt (Headers (Helpers ext)) w.lib (d + 0x20) (entry (Headers (Helpers ext)) "jthrow")
      (fun t P => (w.Lit t.regs.rsi.toBitVec msg ∨ Holds M t.regs.rsi.toBitVec (msg ++ [0])) ∧ P = Jvm w t.regs.rdi.toBitVec false ⋆ M)
      (fun t _ Q => Q = Jvm w t.regs.rdi.toBitVec true ⋆ M) := by
  obtain ⟨Post, hPost⟩ : ∃ Post : MachineData → MachineData → (Mem 64 → Prop) → Prop,
      Post = fun t _ Q => Q = Jvm w t.regs.rdi.toBitVec true ⋆ M := ⟨_, rfl⟩
  rw [← hPost]
  intro t ra P R ⟨hmsg, hP⟩ ⟨hal0, hdf, hm⟩
  subst hP
  rw [jthrow_entry]
  obtain ⟨S, hT⟩ : ∃ S, S = t.regs.rsp.toBitVec - 0x18#64 := ⟨_, rfl⟩
  have hs : t.regs.rsp.toBitVec = S + 0x18#64 := by rw [hT]; exact (BitVec.sub_add_cancel _ _).symm
  have hal : S.toNat % 16 = 0 := by
    replace hal0 : t.regs.rsp.toBitVec.toNat % 16 = 8 := hal0
    clear hm; bv_omega
  obtain ⟨E, hE⟩ : ∃ E, E = t.regs.rdi.toBitVec := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = t.regs.rsi.toBitVec := ⟨_, rfl⟩
  rw [← hp] at hmsg
  rw [← hE] at hm
  have hP0 : ∀ s Q, Q = Jvm w E true ⋆ M → Post t s Q := by intro s Q hQ; rw [hPost]; show Q = _; rw [hQ, hE]
  rw [hs, frame3 d S hd, show RetCell ra (S + 0x18#64) = Word ra.toBitVec (S + 0x18#64) from rfl] at hm
  clear hT
  replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (Jvm w E false ⋆ (M ⋆ (w.lib ⋆ (R)))))))))) hm (by ac_rfl)
  have hcs : CS t t.regs.rbx.toBitVec t.regs.rbp.toBitVec t.regs.r12.toBitVec t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have leave : ∀ (u : MachineData) (Q : Mem 64 → Prop), u.df = false → u.regs.rsp.toBitVec = S →
      u.regs.r12.toBitVec = t.regs.r12.toBitVec → u.regs.r13.toBitVec = t.regs.r13.toBitVec → u.regs.r14.toBitVec = t.regs.r14.toBitVec → u.regs.r15.toBitVec = t.regs.r15.toBitVec → 
      (∀ s : MachineData, s.regs.rax.toBitVec = u.regs.rax.toBitVec → Post t s Q) → (u.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 S ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (Q ⋆ (w.lib ⋆ (R))))))))) →
      Runs (Headers (Helpers ext)) u (pcAt (Headers (Helpers ext)) 803) fun st => st.pc = ra ∧ ∃ Q, Post t st.data Q ∧
        SysV.Ret (d + 0x20) (Q ⋆ (w.lib ⋆ R)) ra t st.data := by
    intro u Q hud hus hr12 hr13 hr14 hr15 hQ hum
    refine hd_803 ext u S t.regs.rbx.toBitVec t.regs.rbp.toBitVec t.regs.r12.toBitVec t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec ra
      (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 S ⋆ (Q ⋆ (w.lib ⋆ (R)))))) _ hus hr12 hr13 hr14 hr15 (mem_perm hum (by ac_rfl)) ?_
    intro v hcv hdv hsv hax hmv
    refine ⟨rfl, Q, hQ v hax, ?_, hdv.trans hud, ?_, ?_⟩
    · show v.regs.rsp.toBitVec = _
      rw [hsv, hs]; exact (BitVec.add_assoc S 0x18#64 8#64).symm
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hcv
      exact ⟨reg_ext h1, reg_ext h2, reg_ext h3, reg_ext h4, reg_ext h5, reg_ext h6⟩
    · rw [← hmv] at hum
      replace hum := word_owned (mem_perm (Q := Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 S ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (Q ⋆ (w.lib ⋆ (R))))))))) hum (by ac_rfl))
      replace hum := word_owned (mem_perm (Q := Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (Q ⋆ (w.lib ⋆ (R))))))))) hum (by ac_rfl))
      replace hum := word_owned (mem_perm (Q := Word ra.toBitVec (S + 0x18#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 S ⋆ (Q ⋆ (w.lib ⋆ (R))))))))) hum (by ac_rfl))
      rw [hs, frame3 d S hd]
      exact mem_perm hum (by ac_rfl)
  obtain ⟨K1, hK1⟩ := jvm_findClass h E false
  replace hm := mem_perm (Q := Word w.jniTable E ⋆ (Word j.findClass (w.jniTable + 0x30#64) ⋆ (K1 ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (M ⋆ (w.lib ⋆ (R)))))))))))) hm (by rw [hK1]; ac_rfl)
  refine hd_787 ext t S t.regs.rbx.toBitVec t.regs.rbp.toBitVec t.regs.r12.toBitVec t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec w.jniTable (Word j.findClass (w.jniTable + 0x30#64) ⋆ (K1 ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (M ⋆ (w.lib ⋆ (R))))))))) _ hs hcs (mem_perm hm (by rw [hE.symm]; ac_rfl)) ?_
  intro t1 hcs hdu hs a1rax a1rdi a1rsi a1rdx a1rcx a1r8 a1r9 hm
  replace hdf := hdu.trans hdf
  rw [hE.symm] at a1rdi
  rw [hp.symm] at a1rsi
  rw [hE.symm] at hcs
  rw [hp.symm] at hcs
  rw [hE.symm] at hm
  refine hd_794 ext t1 _ ?_
  intro t2 hcg hdu hs2 a2rax a2rdi a2rdx a2rcx a2r8 a2r9 a2rsi hmu
  replace hdf := hdu.trans hdf
  replace hcs := hcg _ _ _ _ _ _ hcs
  rw [← hmu] at hm
  replace a2rax := (congrArg UInt64.toBitVec a2rax).trans a1rax
  replace a2rdi := (congrArg UInt64.toBitVec a2rdi).trans a1rdi
  replace hs := (congrArg UInt64.toBitVec hs2).trans hs
  refine hd_795 ext t2 S E p t.regs.r12.toBitVec t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec j.findClass (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Word w.jniTable E ⋆ (K1 ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (M ⋆ (w.lib ⋆ (R)))))))))) _ hs hcs (mem_perm hm (by rw [a2rax]; ac_rfl)) ?_
  intro t3 hcs hdu hs a3rax a3rdi a3rsi a3rdx a3rcx a3r8 a3r9 hm
  replace hdf := hdu.trans hdf
  rw [a2rax] at a3rax
  rw [a2rdi] at a3rdi
  rw [a2rsi] at a3rsi
  rw [a2rax] at hm
  replace hm := mem_perm (Q := Jvm w E false ⋆ (Word ((pcAt (Headers (Helpers ext)) 796).toBitVec) (S - 8#64) ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (M ⋆ (w.lib ⋆ (R)))))))))) hm (by rw [hK1]; ac_rfl)
  replace hm := mem_perm (Q := Word ((pcAt (Headers (Helpers ext)) 796).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((Jvm w E false) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (M ⋆ (R)))))))))) hm (by ac_rfl)
  refine call_at (P := Jvm w E false) (R := Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (M ⋆ (R)))))) (h.findClass) S (S - 8#64) rfl hal hs hdf (⟨by rw [a3rsi]; exact lit.ioException, by rw [a3rdi]⟩) hm ?_
  intro t4 Q hQ hsv hdf hs hm
  replace hcs := hcs.saved hsv
  clear hsv
  rw [a3rdi] at hQ
  obtain ⟨cl, hcl⟩ : ∃ cl, cl = t4.regs.rax.toBitVec := ⟨_, rfl⟩
  rw [← hcl] at hQ
  rcases hQ with ⟨h0, hQ⟩ | ⟨h0, hio, hQ⟩
  · skip
    rw [hQ] at hm
    replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (M ⋆ (R ⋆ (Jvm w E true)))))))))) hm (by ac_rfl)
    refine hd_796 ext t4 S E p t.regs.r12.toBitVec t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (M ⋆ (R ⋆ (Jvm w E true)))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
    intro t5 hcs hdu hs a5rax a5rdi a5rsi a5rdx a5rcx a5r8 a5r9 hm
    replace hdf := hdu.trans hdf
    rw [hcl.symm] at a5rax
    split
    all_goals rename_i hc
    · refine leave t5 (Jvm w E true ⋆ (M)) hdf hs hcs.2.2.1 hcs.2.2.2.1 hcs.2.2.2.2.1 hcs.2.2.2.2.2 (fun s hsr => hP0 _ _ rfl) (mem_perm hm (by ac_rfl))
    · exact absurd (hcl.symm.trans h0) hc
  rw [hQ] at hm
  replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (M ⋆ (R ⋆ (Jvm w E false)))))))))) hm (by ac_rfl)
  refine hd_796 ext t4 S E p t.regs.r12.toBitVec t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (M ⋆ (R ⋆ (Jvm w E false)))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t6 hcs hdu hs a6rax a6rdi a6rsi a6rdx a6rcx a6r8 a6r9 hm
  replace hdf := hdu.trans hdf
  rw [hcl.symm] at a6rax
  split
  all_goals rename_i hc
  · exact absurd (hcl.trans hc) h0
  obtain ⟨K2, hK2⟩ := jvm_throwNew h E false
  replace hm := mem_perm (Q := Word w.jniTable E ⋆ (Word j.throwNew (w.jniTable + 0x70#64) ⋆ (K2 ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (M ⋆ (R)))))))))))) hm (by rw [hK2]; ac_rfl)
  refine hd_798 ext t6 S E p t.regs.r12.toBitVec t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec w.jniTable j.throwNew (K2 ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (M ⋆ (R))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t7 hcs hdu hs a7rax a7rdi a7rsi a7rdx a7rcx a7r8 a7r9 hm
  replace hdf := hdu.trans hdf
  rw [a6rax] at a7rsi
  replace hm := mem_perm (Q := Jvm w E false ⋆ (Word ((pcAt (Headers (Helpers ext)) 803).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (M ⋆ (R)))))))))) hm (by rw [hK2]; ac_rfl)
  replace hm := mem_perm (Q := Word ((pcAt (Headers (Helpers ext)) 803).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((Jvm w E false ⋆ (M)) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (R))))))))) hm (by ac_rfl)
  refine call_at (P := Jvm w E false ⋆ (M)) (R := Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (R))))) (h.throwNew M msg) S (S - 8#64) rfl hal hs hdf (⟨by rw [a7rsi]; exact hio, by rw [a7rdx]; exact hmsg, by rw [a7rdi]⟩) hm ?_
  intro t8 Q hQ hsv hdf hs hm
  replace hcs := hcs.saved hsv
  clear hsv
  rw [a7rdi] at hQ
  rw [hQ] at hm
  replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (R ⋆ (Jvm w E true ⋆ (M)))))))))) hm (by ac_rfl)
  refine leave t8 (Jvm w E true ⋆ (M)) hdf hs hcs.2.2.1 hcs.2.2.2.1 hcs.2.2.2.2.1 hcs.2.2.2.2.2 (fun s hsr => hP0 _ _ rfl) (mem_perm hm (by ac_rfl))

end LeanS3Kraken.Refinement
