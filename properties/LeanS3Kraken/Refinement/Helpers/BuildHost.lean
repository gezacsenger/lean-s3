module

/-
The compiled `build_host`, from entry to return.
-/
import Kraken.SeparationTactics
import Kraken.Tactics
import Kraken.X64.Parser
import Kraken.X64.Sep
import Std.Tactic.BVDecide
public import LeanS3Kraken.Refinement.Helpers.Strings

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Parser Kraken.X64.Stack Kraken.X64.SysV Std.ExtHashMap

@[expose] public section

namespace LeanS3Kraken.Refinement

open LeanS3Kraken.Spec LeanS3Kraken.Implementation LeanS3Kraken.Assumptions

set_option maxRecDepth 8000 in
/-- **The compiled `build_host` writes a terminated string into its buffer.** -/
theorem build_host_correct (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers ext))] (w : World) {d : Nat} (hd : d ≤ 2 ^ 34)
    (o : OutsideSign w (Headers (Helpers ext)) d) (lit : HelperLiterals w ext) (bucket region : List UInt8) (endpoint : Option (List UInt8))
    (z1 : 0 ∉ bucket) (z3 : 0 ∉ region) (l1 : bucket.length < 2 ^ 32) (l3 : region.length < 2 ^ 32) (hend : endpoint = none ∨ endpoint = some []) :
    FnAt (Headers (Helpers ext)) w.lib (d + 0x20) (entry (Headers (Helpers ext)) "build_host")
    (fun t P => t.regs.rsi.toBitVec = 256#64 ∧ P = Owned 256 t.regs.rdi.toBitVec ⋆ (MStr w t.regs.rdx.toBitVec bucket ⋆
      (MStr w t.regs.rcx.toBitVec region ⋆ OStr w t.regs.r8.toBitVec endpoint)))
    (fun t _ Q => ∃ host : List UInt8, host.length = 256 ∧ 0 ∈ host ∧ Q = Eq (host.At t.regs.rdi.toBitVec) ⋆
      (MStr w t.regs.rdx.toBitVec bucket ⋆ (MStr w t.regs.rcx.toBitVec region ⋆ OStr w t.regs.r8.toBitVec endpoint))) := by
  obtain ⟨Post, hPost⟩ : ∃ Post : MachineData → MachineData → (Mem 64 → Prop) → Prop,
      Post = fun t _ Q => ∃ host : List UInt8, host.length = 256 ∧ 0 ∈ host ∧ Q = Eq (host.At t.regs.rdi.toBitVec) ⋆
        (MStr w t.regs.rdx.toBitVec bucket ⋆ (MStr w t.regs.rcx.toBitVec region ⋆ OStr w t.regs.r8.toBitVec endpoint)) := ⟨_, rfl⟩
  rw [← hPost]
  intro t ra P R ⟨h256, hP⟩ ⟨hal0, hdf, hm⟩
  subst hP
  rw [build_host_entry]
  obtain ⟨S, hT⟩ : ∃ S, S = t.regs.rsp.toBitVec - 0x18#64 := ⟨_, rfl⟩
  have hs : t.regs.rsp.toBitVec = S + 0x18#64 := by rw [hT]; exact (BitVec.sub_add_cancel _ _).symm
  have hal : S.toNat % 16 = 0 := by
    replace hal0 : t.regs.rsp.toBitVec.toNat % 16 = 8 := hal0
    clear hm; bv_omega
  obtain ⟨E, hE⟩ : ∃ E, E = t.regs.rdi.toBitVec := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = t.regs.rsi.toBitVec := ⟨_, rfl⟩
  obtain rfl : p = 256#64 := hp.trans h256
  obtain ⟨bp, hbp⟩ : ∃ q, q = t.regs.rdx.toBitVec := ⟨_, rfl⟩
  obtain ⟨rp, hrp⟩ : ∃ q, q = t.regs.rcx.toBitVec := ⟨_, rfl⟩
  obtain ⟨ep, hep⟩ : ∃ q, q = t.regs.r8.toBitVec := ⟨_, rfl⟩
  rw [← hE, ← hbp, ← hrp, ← hep] at hm
  have hP0 : ∀ s Q (host : List UInt8), host.length = 256 → 0 ∈ host → Q = Eq (host.At E) ⋆ (MStr w bp bucket ⋆ (MStr w rp region ⋆ OStr w ep endpoint)) → Post t s Q := by
    intro s Q host h1 h2 h3; rw [hPost]; exact ⟨host, h1, h2, by rw [h3, hE, hbp, hrp, hep]⟩
  rw [hs, frame3 d S hd, show RetCell ra (S + 0x18#64) = Word ra.toBitVec (S + 0x18#64) from rfl] at hm
  clear hT
  replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (Owned 256 E ⋆ (MStr w bp bucket ⋆ (MStr w rp region ⋆ (OStr w ep endpoint ⋆ (w.lib ⋆ (R)))))))))))) hm (by ac_rfl)
  have hcs : CS t t.regs.rbx.toBitVec t.regs.rbp.toBitVec t.regs.r12.toBitVec t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have leave : ∀ (u : MachineData) (Q : Mem 64 → Prop), u.df = false → u.regs.rsp.toBitVec = S →
      u.regs.r13.toBitVec = t.regs.r13.toBitVec → u.regs.r14.toBitVec = t.regs.r14.toBitVec → u.regs.r15.toBitVec = t.regs.r15.toBitVec → 
      (∀ s : MachineData, s.regs.rax.toBitVec = u.regs.rax.toBitVec → Post t s Q) → (u.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word t.regs.rbx.toBitVec S ⋆ (Word t.regs.rbp.toBitVec (S + 0x8#64) ⋆ (Word t.regs.r12.toBitVec (S + 0x10#64) ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (Q ⋆ (w.lib ⋆ (R))))))))) →
      Runs (Headers (Helpers ext)) u (pcAt (Headers (Helpers ext)) 931) fun st => st.pc = ra ∧ ∃ Q, Post t st.data Q ∧
        SysV.Ret (d + 0x20) (Q ⋆ (w.lib ⋆ R)) ra t st.data := by
    intro u Q hud hus hr13 hr14 hr15 hQ hum
    refine hd_931 ext u S t.regs.rbx.toBitVec t.regs.rbp.toBitVec t.regs.r12.toBitVec t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec ra
      (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Q ⋆ (w.lib ⋆ (R))))) _ hus hr13 hr14 hr15 (mem_perm hum (by ac_rfl)) ?_
    intro v hcv hdv hsv hax hmv
    refine ⟨rfl, Q, hQ v hax, ?_, hdv.trans hud, ?_, ?_⟩
    · show v.regs.rsp.toBitVec = _
      rw [hsv, hs]; exact (BitVec.add_assoc S 0x18#64 8#64).symm
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hcv
      exact ⟨reg_ext h1, reg_ext h2, reg_ext h3, reg_ext h4, reg_ext h5, reg_ext h6⟩
    · rw [← hmv] at hum
      replace hum := word_owned (mem_perm (Q := Word t.regs.rbx.toBitVec S ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x8#64) ⋆ (Word t.regs.r12.toBitVec (S + 0x10#64) ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (Q ⋆ (w.lib ⋆ (R))))))))) hum (by ac_rfl))
      replace hum := word_owned (mem_perm (Q := Word t.regs.rbp.toBitVec (S + 0x8#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word t.regs.r12.toBitVec (S + 0x10#64) ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (Q ⋆ (w.lib ⋆ (R))))))))) hum (by ac_rfl))
      replace hum := word_owned (mem_perm (Q := Word t.regs.r12.toBitVec (S + 0x10#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (Q ⋆ (w.lib ⋆ (R))))))))) hum (by ac_rfl))
      replace hum := word_owned (mem_perm (Q := Word ra.toBitVec (S + 0x18#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Q ⋆ (w.lib ⋆ (R))))))))) hum (by ac_rfl))
      rw [hs, frame3 d S hd]
      exact mem_perm hum (by ac_rfl)
  have main : ∀ (u : MachineData) (x : BitVec 64), CS u x 256#64 E t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec → u.df = false → u.regs.rsp.toBitVec = S →
      u.regs.rcx.toBitVec = rp → u.regs.rdx.toBitVec = bp → (u.dmem =⋆ Word t.regs.rbx.toBitVec S ⋆ (Word t.regs.rbp.toBitVec (S + 0x8#64) ⋆ (Word t.regs.r12.toBitVec (S + 0x10#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (Owned 256 E ⋆ (MStr w bp bucket ⋆ (MStr w rp region ⋆ (OStr w ep endpoint ⋆ (w.lib ⋆ (R)))))))))))) →
      Runs (Headers (Helpers ext)) u (pcAt (Headers (Helpers ext)) 919) fun st => st.pc = ra ∧ ∃ Q, Post t st.data Q ∧ SysV.Ret (d + 0x20) (Q ⋆ (w.lib ⋆ R)) ra t st.data := by
    clear hdf hs hm hcs
    intro t0 x hcs hdf hs f1 f2 hm
    have hrn : rp ≠ 0#64 := mstr_ne w (mem_perm (Q := MStr w rp region ⋆ (Word t.regs.rbx.toBitVec S ⋆ (Word t.regs.rbp.toBitVec (S + 0x8#64) ⋆ (Word t.regs.r12.toBitVec (S + 0x10#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (Owned 256 E ⋆ (MStr w bp bucket ⋆ (OStr w ep endpoint ⋆ (w.lib ⋆ (R)))))))))))) hm (by ac_rfl))
    refine hd_919 ext t0 S x 256#64 E t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec (Word t.regs.rbx.toBitVec S ⋆ (Word t.regs.rbp.toBitVec (S + 0x8#64) ⋆ (Word t.regs.r12.toBitVec (S + 0x10#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (Owned 256 E ⋆ (MStr w bp bucket ⋆ (MStr w rp region ⋆ (OStr w ep endpoint ⋆ (w.lib ⋆ (R)))))))))))) _ hs hcs (by rw [f1]; exact hrn) ?_
    intro t1 hcs hdu hs a1r8 a1rcx hmu
    replace hdf := hdu.trans hdf
    rw [f1] at a1r8
    rw [f2] at a1rcx
    rw [← hmu] at hm
    refine hd_924 ext t1 _ ?_
    intro t2 hcg hdu hs2 a2rax a2rdi a2rsi a2rcx a2r8 a2r9 a2rdx hmu
    replace hdf := hdu.trans hdf
    replace hcs := hcg _ _ _ _ _ _ hcs
    rw [← hmu] at hm
    replace a2rcx := (congrArg UInt64.toBitVec a2rcx).trans a1rcx
    replace a2r8 := (congrArg UInt64.toBitVec a2r8).trans a1r8
    replace hs := (congrArg UInt64.toBitVec hs2).trans hs
    refine hd_925 ext t2 S x 256#64 E t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec (Word t.regs.rbx.toBitVec S ⋆ (Word t.regs.rbp.toBitVec (S + 0x8#64) ⋆ (Word t.regs.r12.toBitVec (S + 0x10#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (Owned 256 E ⋆ (MStr w bp bucket ⋆ (MStr w rp region ⋆ (OStr w ep endpoint ⋆ (w.lib ⋆ (R))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
    intro t9 hcs hdu hs a9rdi a9rsi a9rax a9rdx a9rcx a9r8 a9r9 hm
    replace hdf := hdu.trans hdf
    replace a9rdx := (congrArg UInt64.toBitVec a9rdx).trans a2rdx
    replace a9rcx := (congrArg UInt64.toBitVec a9rcx).trans a2rcx
    replace a9r8 := (congrArg UInt64.toBitVec a9r8).trans a2r8
    have hstr : ∀ a ∈ [(bp, bucket), (rp, region)], Str w (MStr w bp bucket ⋆ (MStr w rp region ⋆ (OStr w ep endpoint))) a.1 a.2 := by
      simp only [List.forall_mem_cons]
      refine ⟨⟨z1, .inr ((mstr_holds l1).frame _)⟩, ⟨z3, .inr ?_⟩, by simp⟩
      have := (mstr_holds (w := w) (p := rp) l3).frame (MStr w bp bucket ⋆ OStr w ep endpoint)
      rwa [show MStr w rp region ⋆ (MStr w bp bucket ⋆ OStr w ep endpoint) = MStr w bp bucket ⋆ (MStr w rp region ⋆ (OStr w ep endpoint)) from by ac_rfl] at this
    replace hm := mem_perm (Q := Word (pcAt (Headers (Helpers ext)) 929).toBitVec (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((Owned 256 E ⋆ (MStr w bp bucket ⋆ (MStr w rp region ⋆ (OStr w ep endpoint)))) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec S ⋆ (Word t.regs.rbp.toBitVec (S + 0x8#64) ⋆ (Word t.regs.r12.toBitVec (S + 0x10#64) ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (R))))))))) hm (by ac_rfl)
    refine call_at (P := Owned 256 E ⋆ (MStr w bp bucket ⋆ (MStr w rp region ⋆ (OStr w ep endpoint)))) (R := Word t.regs.rbx.toBitVec S ⋆ (Word t.regs.rbp.toBitVec (S + 0x8#64) ⋆ (Word t.regs.r12.toBitVec (S + 0x10#64) ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (R))))) (o.snprintf (MStr w bp bucket ⋆ (MStr w rp region ⋆ (OStr w ep endpoint))) 256 _ _ [(bp, bucket), (rp, region)] [] (by decide) (by decide) (ren_host bucket region) hstr) S (S - 8#64) rfl hal hs hdf (⟨a9rsi, by rw [a9rdx]; exact lit.host, a9rax, by rw [a9rcx, a9r8]; rfl, by rw [a9rdi]; simp only [Pushed, emp_sep]⟩) hm ?_
    intro t10 Q hQ hsv hdf hs hm
    replace hcs := hcs.saved hsv
    clear hsv
    obtain ⟨out, hol, -, hQ⟩ := hQ
    rw [a9rdi] at hQ
    simp only [List.length_nil, Popped, emp_sep] at hQ
    obtain ⟨f, y, rfl, hfl⟩ : ∃ f y, out = f ++ [y] ∧ f.length = 255 := by
      have hne : out ≠ [] := by rintro rfl; simp at hol
      exact ⟨out.dropLast, out.getLast hne, (List.dropLast_concat_getLast hne).symm, by rw [List.length_dropLast, hol]⟩
    have sp : ∀ z : UInt8, Eq ((f ++ [z]).At E) = Eq (f.At E) ⋆ Eq ([z].At (E + 255#64)) := by
      intro z
      have := Mem.At_append_sep f [z] E (by simp [hfl])
      rwa [hfl] at this
    rw [sp] at hQ
    rw [hQ] at hm
    replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec S ⋆ (Word t.regs.rbp.toBitVec (S + 0x8#64) ⋆ (Word t.regs.r12.toBitVec (S + 0x10#64) ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (R ⋆ (Eq (f.At E) ⋆ (Eq ([y].At (E + 255#64)) ⋆ (MStr w bp bucket ⋆ (MStr w rp region ⋆ (OStr w ep endpoint))))))))))))) hm (by ac_rfl)
    refine hd_929 ext t10 S x E t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec y (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec S ⋆ (Word t.regs.rbp.toBitVec (S + 0x8#64) ⋆ (Word t.regs.r12.toBitVec (S + 0x10#64) ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (R ⋆ (Eq (f.At E) ⋆ (MStr w bp bucket ⋆ (MStr w rp region ⋆ (OStr w ep endpoint)))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
    intro t20 hcs hdu hs hm
    replace hdf := hdu.trans hdf
    refine leave t20 (Eq ((f ++ [0]).At E) ⋆ (MStr w bp bucket ⋆ (MStr w rp region ⋆ (OStr w ep endpoint)))) hdf hs hcs.2.2.2.1 hcs.2.2.2.2.1 hcs.2.2.2.2.2 (fun s _ => hP0 s _ (f ++ [0]) (by simp [hfl]) (by simp) rfl) (mem_perm hm (by rw [sp]; ac_rfl))
  refine hd_895 ext t S t.regs.rbx.toBitVec t.regs.rbp.toBitVec t.regs.r12.toBitVec t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (Owned 256 E ⋆ (MStr w bp bucket ⋆ (MStr w rp region ⋆ (OStr w ep endpoint ⋆ (w.lib ⋆ (R))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro u hcs hdu hs b1 b2 b3 hm
  replace hdf := hdu.trans hdf
  rw [← hp, ← hE] at hcs
  replace b1 := (congrArg UInt64.toBitVec b1).trans hrp.symm
  replace b2 := (congrArg UInt64.toBitVec b2).trans hbp.symm
  replace b3 := (congrArg UInt64.toBitVec b3).trans hep.symm
  split
  · exact main u _ hcs hdf hs b1 b2 hm
  rename_i hc
  have hen : ep ≠ 0#64 := fun e => hc (hep.symm.trans e)
  rcases hend with rfl | rfl
  · exact absurd rfl (ostr_pos hen (mem_perm (Q := OStr w ep none ⋆ (Word t.regs.rbx.toBitVec S ⋆ (Word t.regs.rbp.toBitVec (S + 0x8#64) ⋆ (Word t.regs.r12.toBitVec (S + 0x10#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (Owned 256 E ⋆ (MStr w bp bucket ⋆ (MStr w rp region ⋆ (w.lib ⋆ (R)))))))))))) hm (by ac_rfl)))
  obtain ⟨-, hz⟩ := (mstr_nil w).mp (mem_perm (Q := MStr w ep [] ⋆ (Word t.regs.rbx.toBitVec S ⋆ (Word t.regs.rbp.toBitVec (S + 0x8#64) ⋆ (Word t.regs.r12.toBitVec (S + 0x10#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (Owned 256 E ⋆ (MStr w bp bucket ⋆ (MStr w rp region ⋆ (w.lib ⋆ (R)))))))))))) hm (by simp only [OStr]; ac_rfl))
  refine hd_903 ext u t.regs.rbx.toBitVec 256#64 E t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec (w.Alloc ep 1 ⋆ (Word t.regs.rbx.toBitVec S ⋆ (Word t.regs.rbp.toBitVec (S + 0x8#64) ⋆ (Word t.regs.r12.toBitVec (S + 0x10#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (Owned 256 E ⋆ (MStr w bp bucket ⋆ (MStr w rp region ⋆ (w.lib ⋆ (R)))))))))))) _ hcs (by rw [b3]; exact hz) ?_
  intro v hcs hdu hs2 c1 c2 hmu
  refine main v _ hcs (hdu.trans hdf) ((congrArg UInt64.toBitVec hs2).trans hs) ((congrArg UInt64.toBitVec c1).trans b1) ((congrArg UInt64.toBitVec c2).trans b2) (by rw [hmu]; exact hm)

end LeanS3Kraken.Refinement
