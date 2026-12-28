module

/-
The compiled `jstr` and `jarg`, from entry to return.
-/
import Kraken.SeparationTactics
import Kraken.Tactics
import Kraken.X64.Parser
import Kraken.X64.Sep
import Std.Tactic.BVDecide
public import LeanS3Kraken.Refinement.Helpers.Throw

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Parser Kraken.X64.Stack Kraken.X64.SysV Std.ExtHashMap

@[expose] public section

namespace LeanS3Kraken.Refinement

open LeanS3Kraken.Spec LeanS3Kraken.Implementation LeanS3Kraken.Assumptions

theorem ostr_none (w : World) : OStr w 0#64 none = emp := by
  funext m; exact propext ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩

theorem ostr_zero {w : World} {v : Option (List UInt8)} {R : Mem 64 → Prop} {m : Mem 64} (h : m =⋆ OStr w 0#64 v ⋆ R) : v = none := by
  cases v with
  | none => rfl
  | some s => exact absurd rfl (sep_fact h).1

theorem ostr_pos {w : World} {p : BitVec 64} (hp : p ≠ 0#64) {v : Option (List UInt8)} {R : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ OStr w p v ⋆ R) : v ≠ none := by
  rintro rfl
  exact hp (sep_fact h).1

theorem chars_holds {j : Jni} {p : BitVec 64} {s : List UInt8} (hl : s.length < 2 ^ 63) : Holds (Chars j p s) p (s ++ [0]) :=
  ⟨by simp; omega, fun _ hm => sep_mono (fun _ h => h) (fun _ _ => trivial) hm⟩

set_option maxRecDepth 8000 in
/-- **The compiled `jstr` copies a Java string**, or leaves an exception pending. -/
theorem jstr_correct (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers ext))] (w : World) {j : Jni} {d : Nat} (hd : d ≤ 2 ^ 34)
    (h : OutsideHelpers w j (Headers (Helpers ext)) d) (lit : HelperLiterals w ext)
    (hcheck : Checks w (Headers (Helpers ext)) d) (hthrow : FnAt (Headers (Helpers ext)) w.lib d (entry (Headers (Helpers ext)) "jthrow")
      (fun t P => (∃ msg, w.Lit t.regs.rsi.toBitVec msg) ∧ P = Jvm w t.regs.rdi.toBitVec false)
      (fun t _ Q => Q = Jvm w t.regs.rdi.toBitVec true)) : Copies w (Headers (Helpers ext)) (d + 0x30) "jstr" False := by
  intro o b
  obtain ⟨Post, hPost⟩ : ∃ Post : MachineData → MachineData → (Mem 64 → Prop) → Prop,
      Post = fun t s Q => ∃ v b', (b' = false → b = false ∧ v = o) ∧ (b' = true → b = true ∨ w.Fails ∨ (o = none ∧ False)) ∧
        Q = OStr w s.regs.rax.toBitVec v ⋆ Jvm w t.regs.rdi.toBitVec b' := ⟨_, rfl⟩
  rw [← hPost]
  intro t ra P R ⟨hstr, hP⟩ ⟨hal0, hdf, hm⟩
  subst hP
  rw [jthrow_entry] at hthrow
  rw [jstr_entry]
  obtain ⟨S, hT⟩ : ∃ S, S = t.regs.rsp.toBitVec - 0x28#64 := ⟨_, rfl⟩
  have hs : t.regs.rsp.toBitVec = S + 0x28#64 := by rw [hT]; exact (BitVec.sub_add_cancel _ _).symm
  have hal : S.toNat % 16 = 0 := by
    replace hal0 : t.regs.rsp.toBitVec.toNat % 16 = 8 := hal0
    clear hm; bv_omega
  obtain ⟨E, hE⟩ : ∃ E, E = t.regs.rdi.toBitVec := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = t.regs.rsi.toBitVec := ⟨_, rfl⟩
  rw [← hp] at hstr
  rw [← hE] at hm
  have hP0 : ∀ (s : MachineData) Q v b', (b' = false → b = false ∧ v = o) → (b' = true → b = true ∨ w.Fails ∨ (o = none ∧ False)) → Q = OStr w s.regs.rax.toBitVec v ⋆ Jvm w E b' → Post t s Q := by
    intro s Q v b' h1 h3 h2; rw [hPost]; exact ⟨v, b', h1, h3, by rw [h2, hE]⟩
  rw [hs, frame5 d S hd, show RetCell ra (S + 0x28#64) = Word ra.toBitVec (S + 0x28#64) from rfl] at hm
  clear hT
  replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Jvm w E b ⋆ (w.lib ⋆ (R))))))))))) hm (by ac_rfl)
  have hcs : CS t t.regs.rbx.toBitVec t.regs.rbp.toBitVec t.regs.r12.toBitVec t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have leave : ∀ (u : MachineData) (Q : Mem 64 → Prop), u.df = false → u.regs.rsp.toBitVec = S →
      u.regs.r14.toBitVec = t.regs.r14.toBitVec → u.regs.r15.toBitVec = t.regs.r15.toBitVec → 
      (∀ s : MachineData, s.regs.rax.toBitVec = u.regs.rax.toBitVec → Post t s Q) → (u.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 S ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Word t.regs.r12.toBitVec (S + 0x18#64) ⋆ (Word t.regs.r13.toBitVec (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Q ⋆ (w.lib ⋆ (R))))))))))) →
      Runs (Headers (Helpers ext)) u (pcAt (Headers (Helpers ext)) 842) fun st => st.pc = ra ∧ ∃ Q, Post t st.data Q ∧
        SysV.Ret (d + 0x30) (Q ⋆ (w.lib ⋆ R)) ra t st.data := by
    intro u Q hud hus hr14 hr15 hQ hum
    refine hd_842 ext u S t.regs.rbx.toBitVec t.regs.rbp.toBitVec t.regs.r12.toBitVec t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec ra
      (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 S ⋆ (Q ⋆ (w.lib ⋆ (R)))))) _ hus hr14 hr15 (mem_perm hum (by ac_rfl)) ?_
    intro v hcv hdv hsv hax hmv
    refine ⟨rfl, Q, hQ v hax, ?_, hdv.trans hud, ?_, ?_⟩
    · show v.regs.rsp.toBitVec = _
      rw [hsv, hs]; exact (BitVec.add_assoc S 0x28#64 8#64).symm
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hcv
      exact ⟨reg_ext h1, reg_ext h2, reg_ext h3, reg_ext h4, reg_ext h5, reg_ext h6⟩
    · rw [← hmv] at hum
      replace hum := word_owned (mem_perm (Q := Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 S ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Word t.regs.r12.toBitVec (S + 0x18#64) ⋆ (Word t.regs.r13.toBitVec (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Q ⋆ (w.lib ⋆ (R))))))))))) hum (by ac_rfl))
      replace hum := word_owned (mem_perm (Q := Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 S ⋆ (Word t.regs.r12.toBitVec (S + 0x18#64) ⋆ (Word t.regs.r13.toBitVec (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Q ⋆ (w.lib ⋆ (R))))))))))) hum (by ac_rfl))
      replace hum := word_owned (mem_perm (Q := Word t.regs.r12.toBitVec (S + 0x18#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 S ⋆ (Word t.regs.r13.toBitVec (S + 0x20#64) ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Q ⋆ (w.lib ⋆ (R))))))))))) hum (by ac_rfl))
      replace hum := word_owned (mem_perm (Q := Word t.regs.r13.toBitVec (S + 0x20#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Q ⋆ (w.lib ⋆ (R))))))))))) hum (by ac_rfl))
      replace hum := word_owned (mem_perm (Q := Word ra.toBitVec (S + 0x28#64) ⋆ (Owned 8 (S + 0x20#64) ⋆ (Owned 8 (S + 0x18#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 S ⋆ (Q ⋆ (w.lib ⋆ (R))))))))))) hum (by ac_rfl))
      rw [hs, frame5 d S hd]
      exact mem_perm hum (by ac_rfl)
  refine hd_808 ext t S t.regs.rbx.toBitVec t.regs.rbp.toBitVec t.regs.r12.toBitVec t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Jvm w E b ⋆ (w.lib ⋆ (R))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t1 hcs hdu hs a1rax a1rdi a1rsi a1rdx a1rcx a1r8 a1r9 hm
  replace hdf := hdu.trans hdf
  rw [hE.symm] at a1rdi
  rw [hp.symm] at a1rsi
  rw [hp.symm] at hcs
  split
  all_goals rename_i hc
  · skip
    have hon : o = none := (h.null p o hstr).mp (hp.trans hc)
    have hp0 : p = 0#64 := hp.trans hc
    refine hd_864 ext t1 S t.regs.rbx.toBitVec p t.regs.r12.toBitVec t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Word t.regs.r12.toBitVec (S + 0x18#64) ⋆ (Word t.regs.r13.toBitVec (S + 0x20#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Jvm w E b ⋆ (w.lib ⋆ (R))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
    intro t2 hcs hdu hs a2rax a2rdi a2rsi a2rdx a2rcx a2r8 a2r9 hm
    replace hdf := hdu.trans hdf
    rw [a1rdi] at a2rdi
    rw [a1rsi] at a2rsi
    rw [a1rsi] at hcs
    refine hd_840 ext t2 S t.regs.rbx.toBitVec p t.regs.r12.toBitVec p t.regs.r14.toBitVec t.regs.r15.toBitVec (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Word t.regs.r12.toBitVec (S + 0x18#64) ⋆ (Word t.regs.r13.toBitVec (S + 0x20#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (Jvm w E b ⋆ (w.lib ⋆ (R))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
    intro t3 hcs hdu hs a3rax a3rdi a3rsi a3rdx a3rcx a3r8 a3r9 hm
    replace hdf := hdu.trans hdf
    rw [a2rdi] at a3rdi
    rw [a2rsi] at a3rsi
    refine leave t3 (Jvm w E b) hdf hs hcs.2.2.2.2.1 hcs.2.2.2.2.2 (fun s hsr => hP0 s _ none b (fun hb => ⟨hb, hon.symm⟩) .inl (by rw [hsr, a3rax, hp0, ostr_none, emp_sep])) (mem_perm hm (by ac_rfl))
  obtain ⟨str, hstr0⟩ : ∃ str, o = some str := by
    cases o with
    | none => exact absurd (hp.symm.trans ((h.null p none hstr).mpr rfl)) hc
    | some x => exact ⟨x, rfl⟩
  subst hstr0
  have hp0 : p ≠ 0#64 := fun e => hc (hp.symm.trans e)
  obtain ⟨K1, hK1⟩ := jvm_checkException h E b
  replace hm := mem_perm (Q := Word w.jniTable E ⋆ (Word w.checkException (w.jniTable + 0x720#64) ⋆ (K1 ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Word t.regs.r12.toBitVec (S + 0x18#64) ⋆ (Word t.regs.r13.toBitVec (S + 0x20#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (w.lib ⋆ (R))))))))))))) hm (by rw [hK1]; ac_rfl)
  refine hd_817 ext t1 S t.regs.rbx.toBitVec p t.regs.r12.toBitVec t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec w.jniTable w.checkException (K1 ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Word t.regs.r12.toBitVec (S + 0x18#64) ⋆ (Word t.regs.r13.toBitVec (S + 0x20#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (w.lib ⋆ (R)))))))))) _ hs hcs (mem_perm hm (by rw [a1rdi]; ac_rfl)) ?_
  intro t4 hcs hdu hs a4rax a4rdi a4rsi a4rdx a4rcx a4r8 a4r9 hm
  replace hdf := hdu.trans hdf
  rw [a1rdi] at a4rdi
  rw [a1rsi] at a4rsi
  rw [a1rdi] at hcs
  rw [a1rdi] at hm
  replace hm := mem_perm (Q := Jvm w E b ⋆ (Word ((pcAt (Headers (Helpers ext)) 820).toBitVec) (S - 8#64) ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Word t.regs.r12.toBitVec (S + 0x18#64) ⋆ (Word t.regs.r13.toBitVec (S + 0x20#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (w.lib ⋆ (R))))))))))) hm (by rw [hK1]; ac_rfl)
  replace hm := mem_perm (Q := Word ((pcAt (Headers (Helpers ext)) 820).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((Jvm w E b) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Word t.regs.r12.toBitVec (S + 0x18#64) ⋆ (Word t.regs.r13.toBitVec (S + 0x20#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (R))))))))))) hm (by ac_rfl)
  refine call_at (P := Jvm w E b) (R := Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Word t.regs.r12.toBitVec (S + 0x18#64) ⋆ (Word t.regs.r13.toBitVec (S + 0x20#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (R))))))) (hcheck b) S (S - 8#64) rfl hal hs hdf (by rw [a4rdi]) hm ?_
  intro t5 Q hQ hsv hdf hs hm
  replace hcs := hcs.saved hsv
  clear hsv
  obtain ⟨hz, hQ⟩ := hQ
  rw [a4rdi] at hQ
  rw [hQ] at hm
  replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Word t.regs.r12.toBitVec (S + 0x18#64) ⋆ (Word t.regs.r13.toBitVec (S + 0x20#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (R ⋆ (Jvm w E b))))))))))) hm (by ac_rfl)
  refine hd_820 ext t5 S E p t.regs.r12.toBitVec t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Word t.regs.r12.toBitVec (S + 0x18#64) ⋆ (Word t.regs.r13.toBitVec (S + 0x20#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (R ⋆ (Jvm w E b))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t6 hcs hdu hs a6rax a6rdi a6rsi a6rdx a6rcx a6r8 a6r9 hm
  replace hdf := hdu.trans hdf
  split
  all_goals rename_i hc
  rotate_left
  · skip
    refine hd_867 ext t6 S E p t.regs.r12.toBitVec t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Word t.regs.r12.toBitVec (S + 0x18#64) ⋆ (Word t.regs.r13.toBitVec (S + 0x20#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (R ⋆ (Jvm w E b))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
    intro t7 hcs hdu hs a7rax a7rdi a7rsi a7rdx a7rcx a7r8 a7r9 hm
    replace hdf := hdu.trans hdf
    rw [a6rax] at a7rax
    refine hd_840 ext t7 S E p t.regs.r12.toBitVec 0x0#64 t.regs.r14.toBitVec t.regs.r15.toBitVec (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Word t.regs.r12.toBitVec (S + 0x18#64) ⋆ (Word t.regs.r13.toBitVec (S + 0x20#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (R ⋆ (Jvm w E b))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
    intro t8 hcs hdu hs a8rax a8rdi a8rsi a8rdx a8rcx a8r8 a8r9 hm
    replace hdf := hdu.trans hdf
    refine leave t8 (Jvm w E b) hdf hs hcs.2.2.2.2.1 hcs.2.2.2.2.2 (fun s hsr => hP0 s _ none b (fun hb => absurd (hz.mpr hb) hc) .inl (by rw [hsr, a8rax, ostr_none, emp_sep])) (mem_perm hm (by ac_rfl))
  have hb0 : b = false := hz.mp hc
  subst hb0
  obtain ⟨K2, hK2⟩ := jvm_getChars h E false
  replace hm := mem_perm (Q := Word w.jniTable E ⋆ (Word j.getChars (w.jniTable + 0x548#64) ⋆ (K2 ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Word t.regs.r12.toBitVec (S + 0x18#64) ⋆ (Word t.regs.r13.toBitVec (S + 0x20#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (R))))))))))))) hm (by rw [hK2]; ac_rfl)
  refine hd_822 ext t6 S E p t.regs.r12.toBitVec t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec w.jniTable j.getChars (K2 ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Word t.regs.r12.toBitVec (S + 0x18#64) ⋆ (Word t.regs.r13.toBitVec (S + 0x20#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (R)))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t9 hcs hdu hs a9rax a9rdi a9rsi a9rdx a9rcx a9r8 a9r9 hm
  replace hdf := hdu.trans hdf
  replace hm := mem_perm (Q := Jvm w E false ⋆ (Word ((pcAt (Headers (Helpers ext)) 827).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Word t.regs.r12.toBitVec (S + 0x18#64) ⋆ (Word t.regs.r13.toBitVec (S + 0x20#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (R))))))))))) hm (by rw [hK2]; ac_rfl)
  replace hm := mem_perm (Q := Word ((pcAt (Headers (Helpers ext)) 827).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((Jvm w E false) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Word t.regs.r12.toBitVec (S + 0x18#64) ⋆ (Word t.regs.r13.toBitVec (S + 0x20#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (R))))))))))) hm (by ac_rfl)
  refine call_at (P := Jvm w E false) (R := Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Word t.regs.r12.toBitVec (S + 0x18#64) ⋆ (Word t.regs.r13.toBitVec (S + 0x20#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (R))))))) (h.getChars str) S (S - 8#64) rfl hal hs hdf (⟨by rw [a9rsi]; exact hstr, a9rdx, by rw [a9rdi]⟩) hm ?_
  intro t10 Q hQ hsv hdf hs hm
  replace hcs := hcs.saved hsv
  clear hsv
  rw [a9rdi] at hQ
  obtain ⟨u0, hu0⟩ : ∃ u0, u0 = t10.regs.rax.toBitVec := ⟨_, rfl⟩
  rw [← hu0] at hQ
  rcases hQ with ⟨h0, hfails, b1, hQ⟩ | ⟨h0, hnz, hlen, hQ⟩
  · skip
    rw [hQ] at hm
    replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Word t.regs.r12.toBitVec (S + 0x18#64) ⋆ (Word t.regs.r13.toBitVec (S + 0x20#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (R ⋆ (Jvm w E b1))))))))))) hm (by ac_rfl)
    refine hd_827 ext t10 S E p t.regs.r12.toBitVec t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Word t.regs.r12.toBitVec (S + 0x18#64) ⋆ (Word t.regs.r13.toBitVec (S + 0x20#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (R ⋆ (Jvm w E b1))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
    intro t11 hcs hdu hs a11rax a11rdi a11rsi a11rdx a11rcx a11r8 a11r9 hm
    replace hdf := hdu.trans hdf
    rw [hu0.symm] at a11rax
    rw [hu0.symm] at hcs
    split
    all_goals rename_i hc
    rotate_left
    · exact absurd (hu0.symm.trans h0) hc
    obtain ⟨K3, hK3⟩ := jvm_checkException h E b1
    replace hm := mem_perm (Q := Word w.jniTable E ⋆ (Word w.checkException (w.jniTable + 0x720#64) ⋆ (K3 ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Word t.regs.r12.toBitVec (S + 0x18#64) ⋆ (Word t.regs.r13.toBitVec (S + 0x20#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (R))))))))))))) hm (by rw [hK3]; ac_rfl)
    refine hd_848 ext t11 S E p u0 t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec w.jniTable w.checkException (K3 ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Word t.regs.r12.toBitVec (S + 0x18#64) ⋆ (Word t.regs.r13.toBitVec (S + 0x20#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (R)))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
    intro t12 hcs hdu hs a12rax a12rdi a12rsi a12rdx a12rcx a12r8 a12r9 hm
    replace hdf := hdu.trans hdf
    replace hm := mem_perm (Q := Jvm w E b1 ⋆ (Word ((pcAt (Headers (Helpers ext)) 852).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Word t.regs.r12.toBitVec (S + 0x18#64) ⋆ (Word t.regs.r13.toBitVec (S + 0x20#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (R))))))))))) hm (by rw [hK3]; ac_rfl)
    replace hm := mem_perm (Q := Word ((pcAt (Headers (Helpers ext)) 852).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((Jvm w E b1) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Word t.regs.r12.toBitVec (S + 0x18#64) ⋆ (Word t.regs.r13.toBitVec (S + 0x20#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (R))))))))))) hm (by ac_rfl)
    refine call_at (P := Jvm w E b1) (R := Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Word t.regs.r12.toBitVec (S + 0x18#64) ⋆ (Word t.regs.r13.toBitVec (S + 0x20#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (R))))))) (hcheck b1) S (S - 8#64) rfl hal hs hdf (by rw [a12rdi]) hm ?_
    intro t13 Q hQ hsv hdf hs hm
    replace hcs := hcs.saved hsv
    clear hsv
    obtain ⟨hz, hQ⟩ := hQ
    rw [a12rdi] at hQ
    rw [hQ] at hm
    replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Word t.regs.r12.toBitVec (S + 0x18#64) ⋆ (Word t.regs.r13.toBitVec (S + 0x20#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (R ⋆ (Jvm w E b1))))))))))) hm (by ac_rfl)
    refine hd_852 ext t13 S E p u0 t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Word t.regs.r12.toBitVec (S + 0x18#64) ⋆ (Word t.regs.r13.toBitVec (S + 0x20#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (R ⋆ (Jvm w E b1))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
    intro t14 hcs hdu hs a14rax a14rdi a14rsi a14rdx a14rcx a14r8 a14r9 hm
    replace hdf := hdu.trans hdf
    split
    all_goals rename_i hc
    rotate_left
    · skip
      refine hd_840 ext t14 S E p u0 u0 t.regs.r14.toBitVec t.regs.r15.toBitVec (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Word t.regs.r12.toBitVec (S + 0x18#64) ⋆ (Word t.regs.r13.toBitVec (S + 0x20#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (R ⋆ (Jvm w E b1))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
      intro t15 hcs hdu hs a15rax a15rdi a15rsi a15rdx a15rcx a15r8 a15r9 hm
      replace hdf := hdu.trans hdf
      refine leave t15 (Jvm w E b1) hdf hs hcs.2.2.2.2.1 hcs.2.2.2.2.2 (fun s hsr => hP0 s _ none b1 (fun hb => absurd (hz.mpr hb) hc) (fun _ => .inr (.inl hfails)) (by rw [hsr, a15rax, h0, ostr_none, emp_sep])) (mem_perm hm (by ac_rfl))
    have hb1 : b1 = false := hz.mp hc
    subst hb1
    refine hd_855 ext t14 _ ?_
    intro t16 hcg hdu hs2 a16rax a16rdi a16rdx a16rcx a16r8 a16r9 a16rsi hmu
    replace hdf := hdu.trans hdf
    replace hcs := hcg _ _ _ _ _ _ hcs
    rw [← hmu] at hm
    replace a16rax := (congrArg UInt64.toBitVec a16rax).trans a14rax
    replace hs := (congrArg UInt64.toBitVec hs2).trans hs
    refine hd_856 ext t16 S E p u0 u0 t.regs.r14.toBitVec t.regs.r15.toBitVec (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Word t.regs.r12.toBitVec (S + 0x18#64) ⋆ (Word t.regs.r13.toBitVec (S + 0x20#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (R ⋆ (Jvm w E false)))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
    intro t17 hcs hdu hs a17rax a17rdi a17rsi a17rdx a17rcx a17r8 a17r9 hm
    replace hdf := hdu.trans hdf
    rw [a16rax] at a17rax
    rw [a16rsi] at a17rsi
    replace hm := mem_perm (Q := Word ((pcAt (Headers (Helpers ext)) 858).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((Jvm w E false) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Word t.regs.r12.toBitVec (S + 0x18#64) ⋆ (Word t.regs.r13.toBitVec (S + 0x20#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (R))))))))))) hm (by ac_rfl)
    refine call_at (P := Jvm w E false) (R := Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Word t.regs.r12.toBitVec (S + 0x18#64) ⋆ (Word t.regs.r13.toBitVec (S + 0x20#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (R))))))) (hthrow) S (S - 8#64) rfl hal hs hdf (⟨⟨_, by rw [a17rsi]; exact lit.memory⟩, by rw [a17rdi]⟩) hm ?_
    intro t18 Q hQ hsv hdf hs hm
    replace hcs := hcs.saved hsv
    clear hsv
    rw [a17rdi] at hQ
    rw [hQ] at hm
    replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Word t.regs.r12.toBitVec (S + 0x18#64) ⋆ (Word t.regs.r13.toBitVec (S + 0x20#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (R ⋆ (Jvm w E true))))))))))) hm (by ac_rfl)
    refine hd_858 ext t18 S E p u0 u0 t.regs.r14.toBitVec t.regs.r15.toBitVec (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Word t.regs.r12.toBitVec (S + 0x18#64) ⋆ (Word t.regs.r13.toBitVec (S + 0x20#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (R ⋆ (Jvm w E true))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
    intro t19 hcs hdu hs a19rax a19rdi a19rsi a19rdx a19rcx a19r8 a19r9 hm
    replace hdf := hdu.trans hdf
    refine hd_840 ext t19 S E p u0 u0 t.regs.r14.toBitVec t.regs.r15.toBitVec (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Word t.regs.r12.toBitVec (S + 0x18#64) ⋆ (Word t.regs.r13.toBitVec (S + 0x20#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (R ⋆ (Jvm w E true))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
    intro t20 hcs hdu hs a20rax a20rdi a20rsi a20rdx a20rcx a20r8 a20r9 hm
    replace hdf := hdu.trans hdf
    refine leave t20 (Jvm w E true) hdf hs hcs.2.2.2.2.1 hcs.2.2.2.2.2 (fun s hsr => hP0 s _ none true (fun hb => absurd hb (by decide)) (fun _ => .inr (.inl hfails)) (by rw [hsr, a20rax, h0, ostr_none, emp_sep])) (mem_perm hm (by ac_rfl))
  rw [hQ] at hm
  replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Word t.regs.r12.toBitVec (S + 0x18#64) ⋆ (Word t.regs.r13.toBitVec (S + 0x20#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (R ⋆ (Jvm w E false ⋆ (Chars j u0 str)))))))))))) hm (by ac_rfl)
  refine hd_827 ext t10 S E p t.regs.r12.toBitVec t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Word t.regs.r12.toBitVec (S + 0x18#64) ⋆ (Word t.regs.r13.toBitVec (S + 0x20#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (R ⋆ (Jvm w E false ⋆ (Chars j u0 str)))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t21 hcs hdu hs a21rax a21rdi a21rsi a21rdx a21rcx a21r8 a21r9 hm
  replace hdf := hdu.trans hdf
  rw [hu0.symm] at a21rax
  rw [hu0.symm] at hcs
  split
  all_goals rename_i hc
  · exact absurd (hu0.trans hc) h0
  refine hd_830 ext t21 S E p u0 t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Word t.regs.r12.toBitVec (S + 0x18#64) ⋆ (Word t.regs.r13.toBitVec (S + 0x20#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (R ⋆ (Jvm w E false ⋆ (Chars j u0 str))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t22 hcs hdu hs a22rax a22rdi a22rsi a22rdx a22rcx a22r8 a22r9 hm
  replace hdf := hdu.trans hdf
  rw [a21rax] at a22rax
  rw [a21rax] at a22rdi
  replace hm := mem_perm (Q := Word ((pcAt (Headers (Helpers ext)) 832).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((Chars j u0 str) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Word t.regs.r12.toBitVec (S + 0x18#64) ⋆ (Word t.regs.r13.toBitVec (S + 0x20#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (R ⋆ (Jvm w E false)))))))))))) hm (by ac_rfl)
  refine call_at (P := Chars j u0 str) (R := Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Word t.regs.r12.toBitVec (S + 0x18#64) ⋆ (Word t.regs.r13.toBitVec (S + 0x20#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (R ⋆ (Jvm w E false)))))))) (h.strdup (Chars j u0 str) str) S (S - 8#64) rfl hal hs hdf (⟨by rw [a22rdi]; exact ⟨hnz, .inr (chars_holds hlen)⟩, rfl⟩) hm ?_
  intro t23 Q hQ hsv hdf hs hm
  replace hcs := hcs.saved hsv
  clear hsv
  obtain ⟨dp, hdp⟩ : ∃ dp, dp = t23.regs.rax.toBitVec := ⟨_, rfl⟩
  rw [← hdp] at hQ
  obtain ⟨v, hv, hQ⟩ := hQ
  rw [hQ] at hm
  replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Word t.regs.r12.toBitVec (S + 0x18#64) ⋆ (Word t.regs.r13.toBitVec (S + 0x20#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (R ⋆ (Jvm w E false ⋆ (OStr w dp v ⋆ (Chars j u0 str))))))))))))) hm (by ac_rfl)
  obtain ⟨K4, hK4⟩ := jvm_releaseChars h E false
  replace hm := mem_perm (Q := Word w.jniTable E ⋆ (Word j.releaseChars (w.jniTable + 0x550#64) ⋆ (K4 ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Word t.regs.r12.toBitVec (S + 0x18#64) ⋆ (Word t.regs.r13.toBitVec (S + 0x20#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (R ⋆ (OStr w dp v ⋆ (Chars j u0 str))))))))))))))) hm (by rw [hK4]; ac_rfl)
  refine hd_832 ext t23 S E p u0 t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec w.jniTable j.releaseChars (K4 ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Word t.regs.r12.toBitVec (S + 0x18#64) ⋆ (Word t.regs.r13.toBitVec (S + 0x20#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (R ⋆ (OStr w dp v ⋆ (Chars j u0 str)))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t24 hcs hdu hs a24rax a24rdi a24rsi a24rdx a24rcx a24r8 a24r9 hm
  replace hdf := hdu.trans hdf
  rw [hdp.symm] at hcs
  replace hm := mem_perm (Q := Jvm w E false ⋆ (Word ((pcAt (Headers (Helpers ext)) 838).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Word t.regs.r12.toBitVec (S + 0x18#64) ⋆ (Word t.regs.r13.toBitVec (S + 0x20#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (R ⋆ (OStr w dp v ⋆ (Chars j u0 str))))))))))))) hm (by rw [hK4]; ac_rfl)
  replace hm := mem_perm (Q := Word ((pcAt (Headers (Helpers ext)) 838).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((Jvm w E false ⋆ (Chars j u0 str)) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Word t.regs.r12.toBitVec (S + 0x18#64) ⋆ (Word t.regs.r13.toBitVec (S + 0x20#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (R ⋆ (OStr w dp v)))))))))))) hm (by ac_rfl)
  refine call_at (P := Jvm w E false ⋆ (Chars j u0 str)) (R := Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Word t.regs.r12.toBitVec (S + 0x18#64) ⋆ (Word t.regs.r13.toBitVec (S + 0x20#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (R ⋆ (OStr w dp v)))))))) (h.releaseChars str) S (S - 8#64) rfl hal hs hdf (⟨by rw [a24rsi]; exact hstr, by rw [a24rdi, a24rdx]⟩) hm ?_
  intro t25 Q hQ hsv hdf hs hm
  replace hcs := hcs.saved hsv
  clear hsv
  rw [a24rdi] at hQ
  rw [hQ] at hm
  replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Word t.regs.r12.toBitVec (S + 0x18#64) ⋆ (Word t.regs.r13.toBitVec (S + 0x20#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (R ⋆ (OStr w dp v ⋆ (Jvm w E false)))))))))))) hm (by ac_rfl)
  refine hd_838 ext t25 S E p u0 dp t.regs.r14.toBitVec t.regs.r15.toBitVec (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Word t.regs.r12.toBitVec (S + 0x18#64) ⋆ (Word t.regs.r13.toBitVec (S + 0x20#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (R ⋆ (OStr w dp v ⋆ (Jvm w E false)))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t26 hcs hdu hs a26rax a26rdi a26rsi a26rdx a26rcx a26r8 a26r9 hm
  replace hdf := hdu.trans hdf
  split
  all_goals rename_i hc
  · skip
    have hd0 : dp = 0#64 := hc
    rw [hd0] at hm
    obtain rfl := ostr_zero (mem_perm (Q := OStr w 0#64 v ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Word t.regs.r12.toBitVec (S + 0x18#64) ⋆ (Word t.regs.r13.toBitVec (S + 0x20#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (R ⋆ (Jvm w E false)))))))))))) hm (by ac_rfl))
    rw [ostr_none] at hm
    replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Word t.regs.r12.toBitVec (S + 0x18#64) ⋆ (Word t.regs.r13.toBitVec (S + 0x20#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (R ⋆ (Jvm w E false))))))))))) hm (by simp only [emp_sep])
    refine hd_859 ext t26 _ ?_
    intro t27 hcg hdu hs2 a27rax a27rdi a27rdx a27rcx a27r8 a27r9 a27rsi hmu
    replace hdf := hdu.trans hdf
    replace hcs := hcg _ _ _ _ _ _ hcs
    rw [← hmu] at hm
    replace hs := (congrArg UInt64.toBitVec hs2).trans hs
    refine hd_861 ext t27 S E p u0 dp t.regs.r14.toBitVec t.regs.r15.toBitVec (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Word t.regs.r12.toBitVec (S + 0x18#64) ⋆ (Word t.regs.r13.toBitVec (S + 0x20#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (R ⋆ (Jvm w E false)))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
    intro t28 hcs hdu hs a28rax a28rdi a28rsi a28rdx a28rcx a28r8 a28r9 hm
    replace hdf := hdu.trans hdf
    rw [a27rsi] at a28rsi
    replace hm := mem_perm (Q := Word ((pcAt (Headers (Helpers ext)) 863).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((Jvm w E false) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Word t.regs.r12.toBitVec (S + 0x18#64) ⋆ (Word t.regs.r13.toBitVec (S + 0x20#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (R))))))))))) hm (by ac_rfl)
    refine call_at (P := Jvm w E false) (R := Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Word t.regs.r12.toBitVec (S + 0x18#64) ⋆ (Word t.regs.r13.toBitVec (S + 0x20#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (R))))))) (hthrow) S (S - 8#64) rfl hal hs hdf (⟨⟨_, by rw [a28rsi]; exact lit.memory2⟩, by rw [a28rdi]⟩) hm ?_
    intro t29 Q hQ hsv hdf hs hm
    replace hcs := hcs.saved hsv
    clear hsv
    rw [a28rdi] at hQ
    rw [hQ] at hm
    replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Word t.regs.r12.toBitVec (S + 0x18#64) ⋆ (Word t.regs.r13.toBitVec (S + 0x20#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (R ⋆ (Jvm w E true))))))))))) hm (by ac_rfl)
    refine hd_863 ext t29 S E p u0 dp t.regs.r14.toBitVec t.regs.r15.toBitVec (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Word t.regs.r12.toBitVec (S + 0x18#64) ⋆ (Word t.regs.r13.toBitVec (S + 0x20#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (R ⋆ (Jvm w E true))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
    intro t30 hcs hdu hs a30rax a30rdi a30rsi a30rdx a30rcx a30r8 a30r9 hm
    replace hdf := hdu.trans hdf
    refine hd_840 ext t30 S E p u0 dp t.regs.r14.toBitVec t.regs.r15.toBitVec (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Word t.regs.r12.toBitVec (S + 0x18#64) ⋆ (Word t.regs.r13.toBitVec (S + 0x20#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (R ⋆ (Jvm w E true))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
    intro t31 hcs hdu hs a31rax a31rdi a31rsi a31rdx a31rcx a31r8 a31r9 hm
    replace hdf := hdu.trans hdf
    refine leave t31 (Jvm w E true) hdf hs hcs.2.2.2.2.1 hcs.2.2.2.2.2 (fun s hsr => hP0 s _ none true (fun hb => absurd hb (by decide)) (fun _ => .inr (.inl (hv.resolve_right (by simp)).2)) (by rw [hsr, a31rax, hd0, ostr_none, emp_sep])) (mem_perm hm (by ac_rfl))
  have hd0 : dp ≠ 0#64 := hc
  obtain rfl : v = some str := by
    rcases hv with ⟨rfl, -⟩ | rfl
    · exact absurd rfl (ostr_pos hd0 (mem_perm (Q := OStr w dp none ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Word t.regs.r12.toBitVec (S + 0x18#64) ⋆ (Word t.regs.r13.toBitVec (S + 0x20#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (R ⋆ (Jvm w E false)))))))))))) hm (by ac_rfl)))
    · rfl
  replace hm := mem_perm (Q := OStr w dp (some str) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Word t.regs.r12.toBitVec (S + 0x18#64) ⋆ (Word t.regs.r13.toBitVec (S + 0x20#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (R ⋆ (Jvm w E false)))))))))))) hm (by ac_rfl)
  refine hd_840 ext t26 S E p u0 dp t.regs.r14.toBitVec t.regs.r15.toBitVec (OStr w dp (some str) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Word t.regs.r12.toBitVec (S + 0x18#64) ⋆ (Word t.regs.r13.toBitVec (S + 0x20#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x28#64) ⋆ (R ⋆ (Jvm w E false)))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t32 hcs hdu hs a32rax a32rdi a32rsi a32rdx a32rcx a32r8 a32r9 hm
  replace hdf := hdu.trans hdf
  refine leave t32 (OStr w dp (some str) ⋆ (Jvm w E false)) hdf hs hcs.2.2.2.2.1 hcs.2.2.2.2.2 (fun s hsr => hP0 s _ (some str) false (fun _ => ⟨rfl, rfl⟩) (fun hb => absurd hb (by decide)) (by rw [hsr, a32rax])) (mem_perm hm (by ac_rfl))

set_option maxRecDepth 8000 in
/-- **The compiled `jarg` copies a Java string that must not be null**, or leaves an exception pending. -/
theorem jarg_correct (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers (Helpers ext))] (w : World) {j : Jni} {d : Nat} (hd : d ≤ 2 ^ 34)
    (h : OutsideHelpers w j (Headers (Helpers ext)) d) (lit : HelperLiterals w ext)
    (hcheck : Checks w (Headers (Helpers ext)) d) (hthrow : FnAt (Headers (Helpers ext)) w.lib d (entry (Headers (Helpers ext)) "jthrow")
      (fun t P => (∃ msg, w.Lit t.regs.rsi.toBitVec msg) ∧ P = Jvm w t.regs.rdi.toBitVec false)
      (fun t _ Q => Q = Jvm w t.regs.rdi.toBitVec true))
    (hjstr : Copies w (Headers (Helpers ext)) d "jstr" False) : Copies w (Headers (Helpers ext)) (d + 0x20) "jarg" True := by
  intro o b
  obtain ⟨Post, hPost⟩ : ∃ Post : MachineData → MachineData → (Mem 64 → Prop) → Prop,
      Post = fun t s Q => ∃ v b', (b' = false → b = false ∧ v = o) ∧ (b' = true → b = true ∨ w.Fails ∨ (o = none ∧ True)) ∧
        Q = OStr w s.regs.rax.toBitVec v ⋆ Jvm w t.regs.rdi.toBitVec b' := ⟨_, rfl⟩
  rw [← hPost]
  intro t ra P R ⟨hstr, hP⟩ ⟨hal0, hdf, hm⟩
  subst hP
  rw [jthrow_entry] at hthrow
  replace hjstr : ∀ o b, FnAt (Headers (Helpers ext)) w.lib d (pcAt (Headers (Helpers ext)) 808) _ _ := fun o b => jstr_entry ext ▸ hjstr o b
  rw [jarg_entry]
  obtain ⟨S, hT⟩ : ∃ S, S = t.regs.rsp.toBitVec - 0x18#64 := ⟨_, rfl⟩
  have hs : t.regs.rsp.toBitVec = S + 0x18#64 := by rw [hT]; exact (BitVec.sub_add_cancel _ _).symm
  have hal : S.toNat % 16 = 0 := by
    replace hal0 : t.regs.rsp.toBitVec.toNat % 16 = 8 := hal0
    clear hm; bv_omega
  obtain ⟨E, hE⟩ : ∃ E, E = t.regs.rdi.toBitVec := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = t.regs.rsi.toBitVec := ⟨_, rfl⟩
  rw [← hp] at hstr
  rw [← hE] at hm
  have hP0 : ∀ (s : MachineData) Q v b', (b' = false → b = false ∧ v = o) → (b' = true → b = true ∨ w.Fails ∨ (o = none ∧ True)) → Q = OStr w s.regs.rax.toBitVec v ⋆ Jvm w E b' → Post t s Q := by
    intro s Q v b' h1 h3 h2; rw [hPost]; exact ⟨v, b', h1, h3, by rw [h2, hE]⟩
  rw [hs, frame3 d S hd, show RetCell ra (S + 0x18#64) = Word ra.toBitVec (S + 0x18#64) from rfl] at hm
  clear hT
  replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 S ⋆ (Owned 8 (S + 0x8#64) ⋆ (Owned 8 (S + 0x10#64) ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (Jvm w E b ⋆ (w.lib ⋆ (R))))))))) hm (by ac_rfl)
  have hcs : CS t t.regs.rbx.toBitVec t.regs.rbp.toBitVec t.regs.r12.toBitVec t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have leave : ∀ (u : MachineData) (Q : Mem 64 → Prop), u.df = false → u.regs.rsp.toBitVec = S →
      u.regs.r12.toBitVec = t.regs.r12.toBitVec → u.regs.r13.toBitVec = t.regs.r13.toBitVec → u.regs.r14.toBitVec = t.regs.r14.toBitVec → u.regs.r15.toBitVec = t.regs.r15.toBitVec → 
      (∀ s : MachineData, s.regs.rax.toBitVec = u.regs.rax.toBitVec → Post t s Q) → (u.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 S ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (Q ⋆ (w.lib ⋆ (R))))))))) →
      Runs (Headers (Helpers ext)) u (pcAt (Headers (Helpers ext)) 882) fun st => st.pc = ra ∧ ∃ Q, Post t st.data Q ∧
        SysV.Ret (d + 0x20) (Q ⋆ (w.lib ⋆ R)) ra t st.data := by
    intro u Q hud hus hr12 hr13 hr14 hr15 hQ hum
    refine hd_882 ext u S t.regs.rbx.toBitVec t.regs.rbp.toBitVec t.regs.r12.toBitVec t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec ra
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
  refine hd_870 ext t S t.regs.rbx.toBitVec t.regs.rbp.toBitVec t.regs.r12.toBitVec t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (Jvm w E b ⋆ (w.lib ⋆ (R))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t1 hcs hdu hs a1rax a1rdi a1rsi a1rdx a1rcx a1r8 a1r9 hm
  replace hdf := hdu.trans hdf
  rw [hE.symm] at a1rdi
  rw [hp.symm] at a1rsi
  rw [hp.symm] at hcs
  rw [hE.symm] at hcs
  split
  all_goals rename_i hc
  rotate_left
  · skip
    refine hd_878 ext t1 S p E t.regs.r12.toBitVec t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (Jvm w E b ⋆ (w.lib ⋆ (R)))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
    intro t2 hcs hdu hs a2rax a2rdi a2rsi a2rdx a2rcx a2r8 a2r9 hm
    replace hdf := hdu.trans hdf
    replace hm := mem_perm (Q := Word ((pcAt (Headers (Helpers ext)) 882).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((Jvm w E b) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (R))))))))) hm (by ac_rfl)
    refine call_at (P := Jvm w E b) (R := Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (R))))) (hjstr o b) S (S - 8#64) rfl hal hs hdf (⟨by rw [a2rsi]; exact hstr, by rw [a2rdi]⟩) hm ?_
    intro t3 Q hQ hsv hdf hs hm
    replace hcs := hcs.saved hsv
    clear hsv
    rw [a2rdi] at hQ
    obtain ⟨v, b2, hb2, hb3, hQ⟩ := hQ
    rw [hQ] at hm
    replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (R ⋆ (OStr w t3.regs.rax.toBitVec v ⋆ (Jvm w E b2)))))))))) hm (by ac_rfl)
    refine leave t3 (OStr w t3.regs.rax.toBitVec v ⋆ (Jvm w E b2)) hdf hs hcs.2.2.1 hcs.2.2.2.1 hcs.2.2.2.2.1 hcs.2.2.2.2.2 (fun s hsr => hP0 s _ v b2 (fun hb => hb2 hb) (fun hb => (hb3 hb).imp_right (.imp_right fun g => g.2.elim)) (by rw [hsr])) (mem_perm hm (by ac_rfl))
  have hon : o = none := (h.null p o hstr).mp (hp.trans hc)
  obtain ⟨K1, hK1⟩ := jvm_checkException h E b
  replace hm := mem_perm (Q := Word w.jniTable E ⋆ (Word w.checkException (w.jniTable + 0x720#64) ⋆ (K1 ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (w.lib ⋆ (R))))))))))) hm (by rw [hK1]; ac_rfl)
  refine hd_886 ext t1 S p E t.regs.r12.toBitVec t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec w.jniTable w.checkException (K1 ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (w.lib ⋆ (R)))))))) _ hs hcs (mem_perm hm (by rw [a1rdi]; ac_rfl)) ?_
  intro t4 hcs hdu hs a4rax a4rdi a4rsi a4rdx a4rcx a4r8 a4r9 hm
  replace hdf := hdu.trans hdf
  rw [a1rdi] at a4rdi
  rw [a1rsi] at a4rsi
  rw [a1rdi] at hm
  replace hm := mem_perm (Q := Jvm w E b ⋆ (Word ((pcAt (Headers (Helpers ext)) 889).toBitVec) (S - 8#64) ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (w.lib ⋆ (R))))))))) hm (by rw [hK1]; ac_rfl)
  replace hm := mem_perm (Q := Word ((pcAt (Headers (Helpers ext)) 889).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((Jvm w E b) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (R))))))))) hm (by ac_rfl)
  refine call_at (P := Jvm w E b) (R := Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (R))))) (hcheck b) S (S - 8#64) rfl hal hs hdf (by rw [a4rdi]) hm ?_
  intro t5 Q hQ hsv hdf hs hm
  replace hcs := hcs.saved hsv
  clear hsv
  obtain ⟨hz, hQ⟩ := hQ
  rw [a4rdi] at hQ
  rw [hQ] at hm
  replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (R ⋆ (Jvm w E b))))))))) hm (by ac_rfl)
  refine hd_889 ext t5 S p E t.regs.r12.toBitVec t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (R ⋆ (Jvm w E b))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t6 hcs hdu hs a6rax a6rdi a6rsi a6rdx a6rcx a6r8 a6r9 hm
  replace hdf := hdu.trans hdf
  split
  all_goals rename_i hc
  rotate_left
  · skip
    refine hd_878 ext t6 S p E t.regs.r12.toBitVec t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (R ⋆ (Jvm w E b)))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
    intro t7 hcs hdu hs a7rax a7rdi a7rsi a7rdx a7rcx a7r8 a7r9 hm
    replace hdf := hdu.trans hdf
    rw [a6rax] at a7rax
    replace hm := mem_perm (Q := Word ((pcAt (Headers (Helpers ext)) 882).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((Jvm w E b) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (R))))))))) hm (by ac_rfl)
    refine call_at (P := Jvm w E b) (R := Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (R))))) (hjstr o b) S (S - 8#64) rfl hal hs hdf (⟨by rw [a7rsi]; exact hstr, by rw [a7rdi]⟩) hm ?_
    intro t8 Q hQ hsv hdf hs hm
    replace hcs := hcs.saved hsv
    clear hsv
    rw [a7rdi] at hQ
    obtain ⟨v, b2, hb2, hb3, hQ⟩ := hQ
    rw [hQ] at hm
    replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (R ⋆ (OStr w t8.regs.rax.toBitVec v ⋆ (Jvm w E b2)))))))))) hm (by ac_rfl)
    refine leave t8 (OStr w t8.regs.rax.toBitVec v ⋆ (Jvm w E b2)) hdf hs hcs.2.2.1 hcs.2.2.2.1 hcs.2.2.2.2.1 hcs.2.2.2.2.2 (fun s hsr => hP0 s _ v b2 (fun hb => hb2 hb) (fun hb => (hb3 hb).imp_right (.imp_right fun g => g.2.elim)) (by rw [hsr])) (mem_perm hm (by ac_rfl))
  have hb0 : b = false := hz.mp hc
  subst hb0
  refine hd_891 ext t6 _ ?_
  intro t9 hcg hdu hs2 a9rax a9rdi a9rdx a9rcx a9r8 a9r9 a9rsi hmu
  replace hdf := hdu.trans hdf
  replace hcs := hcg _ _ _ _ _ _ hcs
  rw [← hmu] at hm
  replace a9rax := (congrArg UInt64.toBitVec a9rax).trans a6rax
  replace hs := (congrArg UInt64.toBitVec hs2).trans hs
  refine hd_892 ext t9 S p E t.regs.r12.toBitVec t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (R ⋆ (Jvm w E false)))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t10 hcs hdu hs a10rax a10rdi a10rsi a10rdx a10rcx a10r8 a10r9 hm
  replace hdf := hdu.trans hdf
  rw [a9rax] at a10rax
  rw [a9rsi] at a10rsi
  replace hm := mem_perm (Q := Word ((pcAt (Headers (Helpers ext)) 894).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((Jvm w E false) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (R))))))))) hm (by ac_rfl)
  refine call_at (P := Jvm w E false) (R := Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (R))))) (hthrow) S (S - 8#64) rfl hal hs hdf (⟨⟨_, by rw [a10rsi]; exact lit.missing⟩, by rw [a10rdi]⟩) hm ?_
  intro t11 Q hQ hsv hdf hs hm
  replace hcs := hcs.saved hsv
  clear hsv
  rw [a10rdi] at hQ
  rw [hQ] at hm
  replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (R ⋆ (Jvm w E true))))))))) hm (by ac_rfl)
  refine hd_894 ext t11 S p E t.regs.r12.toBitVec t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (R ⋆ (Jvm w E true))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t12 hcs hdu hs a12rax a12rdi a12rsi a12rdx a12rcx a12r8 a12r9 hm
  replace hdf := hdu.trans hdf
  refine hd_878 ext t12 S p E t.regs.r12.toBitVec t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (R ⋆ (Jvm w E true)))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t13 hcs hdu hs a13rax a13rdi a13rsi a13rdx a13rcx a13r8 a13r9 hm
  replace hdf := hdu.trans hdf
  replace hm := mem_perm (Q := Word ((pcAt (Headers (Helpers ext)) 882).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((Jvm w E true) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (R))))))))) hm (by ac_rfl)
  refine call_at (P := Jvm w E true) (R := Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (R))))) (hjstr o true) S (S - 8#64) rfl hal hs hdf (⟨by rw [a13rsi]; exact hstr, by rw [a13rdi]⟩) hm ?_
  intro t14 Q hQ hsv hdf hs hm
  replace hcs := hcs.saved hsv
  clear hsv
  rw [a13rdi] at hQ
  obtain ⟨v, b2, hb2, hb3, hQ⟩ := hQ
  rw [hQ] at hm
  replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x8#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x10#64) ⋆ (Owned 8 S ⋆ (Word ra.toBitVec (S + 0x18#64) ⋆ (R ⋆ (OStr w t14.regs.rax.toBitVec v ⋆ (Jvm w E b2)))))))))) hm (by ac_rfl)
  refine leave t14 (OStr w t14.regs.rax.toBitVec v ⋆ (Jvm w E b2)) hdf hs hcs.2.2.1 hcs.2.2.2.1 hcs.2.2.2.2.1 hcs.2.2.2.2.2 (fun s hsr => hP0 s _ v b2 (fun hb => absurd (hb2 hb).1 (by decide)) (fun _ => .inr (.inr ⟨hon, trivial⟩)) (by rw [hsr])) (mem_perm hm (by ac_rfl))

end LeanS3Kraken.Refinement
