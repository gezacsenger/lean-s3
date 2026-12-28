module

/-
The compiled `add_field` and `pure_sign_result_free`, from entry to return.
-/
import Kraken.SeparationTactics
import Kraken.Tactics
import Kraken.X64.Parser
import Kraken.X64.Sep
import Std.Tactic.BVDecide
public import LeanS3Kraken.Refinement.Headers.StepsBefore

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Parser Kraken.X64.Stack Kraken.X64.SysV Std.ExtHashMap

@[expose] public section

namespace LeanS3Kraken.Refinement

open LeanS3Kraken.Spec LeanS3Kraken.Implementation LeanS3Kraken.Assumptions

theorem ren_field (n v : List UInt8) : render (ascii "%s: %s") [n, v] = some (n ++ ascii ": " ++ v) := by
  rw [show ascii "%s: %s" = 0x25 :: 0x73 :: (ascii ": " ++ 0x25 :: 0x73 :: []) from by decide +kernel,
    ren_arg _ _ _ _ (ren_lit _ (by decide) _ _ _ (ren_arg _ _ _ _ ren_nil))]
  simp only [List.append_assoc, List.append_nil]

theorem Str.const {w : World} {p : BitVec 64} {s : List UInt8} (M : Mem 64 → Prop) (h : w.Lit p s) (h0 : 0 ∉ s) : Str w M p s :=
  ⟨h0, .inl h⟩

set_option maxRecDepth 8000 in
theorem field_entry (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] :
    entry (Headers ext) "add_field" = pcAt (Headers ext) 572 :=
  Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf (by rfl))

/-- The stack `add_field` uses. `S` is the stack pointer after its prologue. -/
theorem field_frame (d : Nat) (S : BitVec 64) (hd : d ≤ 2 ^ 33) : Reserve (d + 0x1820) (S + 0x1818#64) =
    Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 0x1800 S ⋆ (Owned 8 (S + 0x1800#64) ⋆ (Owned 8 (S + 0x1808#64) ⋆ Owned 8 (S + 0x1810#64))))) := by
  have a0 : S + 0x1818#64 - BitVec.ofNat 64 (d + 0x1820) = S - 8#64 - BitVec.ofNat 64 d := by
    rw [BitVec.ofNat_add]; bv_omega
  have a1 : S - 8#64 - BitVec.ofNat 64 d + BitVec.ofNat 64 d = S - 8#64 := BitVec.sub_add_cancel _ _
  have a2 : S - 8#64 + BitVec.ofNat 64 8 = S := BitVec.sub_add_cancel _ _
  have b (x y n : Nat) (h : x + n = y) : S + BitVec.ofNat 64 x + BitVec.ofNat 64 n = S + BitVec.ofNat 64 y := by
    subst h; rw [BitVec.add_assoc, BitVec.ofNat_add]
  show Owned (d + 0x1820) _ = _
  rw [a0, Owned.split d 0x1820 _ (by omega), a1,
    show Owned 0x1820 (S - 8#64) = Owned (8 + (0x1800 + (8 + (8 + 8)))) (S - 8#64) from rfl,
    Owned.split 8 _ _ (by omega), a2, Owned.split 0x1800 _ S (by omega), Owned.split 8 _ _ (by omega), b 0x1800 0x1808 8 rfl,
    Owned.split 8 _ _ (by omega), b 0x1808 0x1810 8 rfl]
  simp only [Reserve]
  ac_rfl

/-- What `add_field` leaves: the list with one more line, or the same list and an exception,
    because a call failed or the line is too long. -/
def FieldResult (w : World) (M : Mem 64 → Prop) (l : BitVec 64) (lines : List (List UInt8)) (name v : List UInt8)
    (t s : MachineData) (Q : Mem 64 → Prop) : Prop :=
  (s.regs.rax.toBitVec.setWidth 32 = 0#32 ∧ ∃ l' : BitVec 64, Q = Jvm w t.regs.rdi.toBitVec false ⋆ (Word l' t.regs.rsi.toBitVec ⋆
    (w.Slist l' (lines ++ [name ++ ascii ": " ++ v]) ⋆ M))) ∨
  (s.regs.rax.toBitVec.setWidth 32 ≠ 0#32 ∧ (w.Fails ∨ 0x1800 ≤ (name ++ ascii ": " ++ v).length) ∧ Q = Jvm w t.regs.rdi.toBitVec true ⋆ (Word l t.regs.rsi.toBitVec ⋆
    (w.Slist l lines ⋆ M)))

/-- **The compiled `add_field` appends the line `NAME: VALUE`**, or throws. -/
theorem add_field_correct (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (w : World) {d : Nat} (hd : d ≤ 2 ^ 33)
    {Tm : List UInt8 → List UInt8 → Prop} (o : OutsideSign w (Headers ext) d) (h : OutsideHeaders w (Headers ext) d Tm) (lit : HeaderLiterals w ext) :
    ∀ (M : Mem 64 → Prop) (lines : List (List UInt8)) (l : BitVec 64) (name v : List UInt8), 0 ∉ name ++ ascii ": " ++ v →
      FnAt (Headers ext) w.lib (d + 0x1820) (entry (Headers ext) "add_field")
        (fun t P => Str w M t.regs.rdx.toBitVec name ∧ Str w M t.regs.rcx.toBitVec v ∧
          P = Jvm w t.regs.rdi.toBitVec false ⋆ (Word l t.regs.rsi.toBitVec ⋆ (w.Slist l lines ⋆ M)))
        (FieldResult w M l lines name v) := by
  intro M lines l name v hz t ra P R ⟨hn, hv, hP⟩ ⟨hal0, hdf, hm⟩
  subst hP
  rw [field_entry]
  obtain ⟨S, hT⟩ : ∃ S, S = t.regs.rsp.toBitVec - 0x1818#64 := ⟨_, rfl⟩
  have hs : t.regs.rsp.toBitVec = S + 0x1818#64 := by rw [hT]; exact (BitVec.sub_add_cancel _ _).symm
  have hal : S.toNat % 16 = 0 := by
    replace hal0 : t.regs.rsp.toBitVec.toNat % 16 = 8 := hal0
    clear hm; bv_omega
  obtain ⟨E, hE⟩ : ∃ E, E = t.regs.rdi.toBitVec := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = t.regs.rsi.toBitVec := ⟨_, rfl⟩
  obtain ⟨np, hnp⟩ : ∃ np, np = t.regs.rdx.toBitVec := ⟨_, rfl⟩
  obtain ⟨vp, hvp⟩ : ∃ vp, vp = t.regs.rcx.toBitVec := ⟨_, rfl⟩
  rw [← hnp] at hn
  rw [← hvp] at hv
  rw [hs, field_frame d S hd, ← hE, ← hH, show RetCell ra (S + 0x1818#64) = Word ra.toBitVec (S + 0x1818#64) from rfl] at hm
  clear hT
  replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 0x1800 S ⋆ (Owned 8 (S + 0x1800#64) ⋆ (Owned 8 (S + 0x1808#64) ⋆ (Owned 8 (S + 0x1810#64) ⋆ (Word ra.toBitVec (S + 0x1818#64) ⋆ (Jvm w E false ⋆ (Word l H ⋆ (w.Slist l lines ⋆ (M ⋆ (w.lib ⋆ (R))))))))))))) hm (by ac_rfl)
  have hcs : CS t t.regs.rbx.toBitVec t.regs.rbp.toBitVec t.regs.r12.toBitVec t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have leave : ∀ (u : MachineData) (Q : Mem 64 → Prop), u.df = false → u.regs.rsp.toBitVec = S →
      u.regs.r12.toBitVec = t.regs.r12.toBitVec → u.regs.r13.toBitVec = t.regs.r13.toBitVec →
      u.regs.r14.toBitVec = t.regs.r14.toBitVec → u.regs.r15.toBitVec = t.regs.r15.toBitVec →
      (∀ s : MachineData, s.regs.rax.toBitVec = u.regs.rax.toBitVec → FieldResult w M l lines name v t s Q) → (u.dmem =⋆ Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 0x1800 S ⋆ (Owned 8 (S + 0x1800#64) ⋆ (Word t.regs.rbx.toBitVec (S + 0x1808#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x1810#64) ⋆ (Word ra.toBitVec (S + 0x1818#64) ⋆ (Q ⋆ (w.lib ⋆ (R)))))))))) →
      Runs (Headers ext) u (pcAt (Headers ext) 594) fun st => st.pc = ra ∧ ∃ Q, FieldResult w M l lines name v t st.data Q ∧
        SysV.Ret (d + 0x1820) (Q ⋆ (w.lib ⋆ R)) ra t st.data := by
    intro u Q hud hus h12 h13 h14 h15 hQ hum
    refine hd_594 ext u S t.regs.rbx.toBitVec t.regs.rbp.toBitVec t.regs.r12.toBitVec t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec ra
      (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 0x1800 S ⋆ (Owned 8 (S + 0x1800#64) ⋆ (Q ⋆ (w.lib ⋆ (R))))))) _ hus h12 h13 h14 h15 (mem_perm hum (by ac_rfl)) ?_
    intro v hcv hdv hsv hax hmv
    refine ⟨rfl, Q, hQ v hax, ?_, hdv.trans hud, ?_, ?_⟩
    · show v.regs.rsp.toBitVec = _
      rw [hsv, hs]; exact (BitVec.add_assoc S 0x1818#64 8#64).symm
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hcv
      exact ⟨reg_ext h1, reg_ext h2, reg_ext h3, reg_ext h4, reg_ext h5, reg_ext h6⟩
    · rw [← hmv] at hum
      replace hum := word_owned (mem_perm (Q := Word t.regs.rbx.toBitVec (S + 0x1808#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 0x1800 S ⋆ (Owned 8 (S + 0x1800#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x1810#64) ⋆ (Word ra.toBitVec (S + 0x1818#64) ⋆ (Q ⋆ (w.lib ⋆ (R)))))))))) hum (by ac_rfl))
      replace hum := word_owned (mem_perm (Q := Word t.regs.rbp.toBitVec (S + 0x1810#64) ⋆ (Owned 8 (S + 0x1808#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 0x1800 S ⋆ (Owned 8 (S + 0x1800#64) ⋆ (Word ra.toBitVec (S + 0x1818#64) ⋆ (Q ⋆ (w.lib ⋆ (R)))))))))) hum (by ac_rfl))
      replace hum := word_owned (mem_perm (Q := Word ra.toBitVec (S + 0x1818#64) ⋆ (Owned 8 (S + 0x1810#64) ⋆ (Owned 8 (S + 0x1808#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 0x1800 S ⋆ (Owned 8 (S + 0x1800#64) ⋆ (Q ⋆ (w.lib ⋆ (R)))))))))) hum (by ac_rfl))
      rw [hs, field_frame d S hd]
      exact mem_perm hum (by ac_rfl)
  have hs0 := hs
  refine hd_572 ext t S t.regs.rbx.toBitVec t.regs.rbp.toBitVec t.regs.r12.toBitVec t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 0x1800 S ⋆ (Owned 8 (S + 0x1800#64) ⋆ (Word ra.toBitVec (S + 0x1818#64) ⋆ (Jvm w E false ⋆ (Word l H ⋆ (w.Slist l lines ⋆ (M ⋆ (w.lib ⋆ (R))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t1 hcs hdu hs a1rax a1rdi a1rsi a1rdx a1rcx a1r8 a1r9 hm
  replace hdf := hdu.trans hdf
  rw [hH.symm] at a1rsi
  rw [hnp.symm] at a1rdx
  rw [hnp.symm] at a1rcx
  rw [hvp.symm] at a1r8
  rw [hH.symm] at hcs
  rw [hE.symm] at hcs
  clear hs0
  refine hd_581 ext t1 _ ?_
  intro t2 hcg hdu hs2 a2rax a2rdi a2rsi a2rcx a2r8 a2r9 a2rdx hmu
  replace hdf := hdu.trans hdf
  replace hcs := hcg _ _ _ _ _ _ hcs
  rw [← hmu] at hm
  replace a2rdi := (congrArg UInt64.toBitVec a2rdi).trans a1rdi
  replace a2rsi := (congrArg UInt64.toBitVec a2rsi).trans a1rsi
  replace a2rcx := (congrArg UInt64.toBitVec a2rcx).trans a1rcx
  replace a2r8 := (congrArg UInt64.toBitVec a2r8).trans a1r8
  replace hs := (congrArg UInt64.toBitVec hs2).trans hs
  refine hd_582 ext t2 S H E t.regs.r12.toBitVec t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec (Word t.regs.rbx.toBitVec (S + 0x1808#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x1810#64) ⋆ (Reserve d (S - 8#64) ⋆ (Owned 0x1800 S ⋆ (Owned 8 (S + 0x1800#64) ⋆ (Word ra.toBitVec (S + 0x1818#64) ⋆ (Jvm w E false ⋆ (Word l H ⋆ (w.Slist l lines ⋆ (M ⋆ (w.lib ⋆ (R)))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t3 hcs hdu hs a3rax a3rdi a3rsi a3rdx a3rcx a3r8 a3r9 hm
  replace hdf := hdu.trans hdf
  rw [a2rdi] at a3rdi
  rw [a2rdx] at a3rdx
  rw [a2rcx] at a3rcx
  rw [a2r8] at a3r8
  have hstr : ∀ a ∈ [(np, name), (vp, v)], Str w M a.1 a.2 := by
    simp only [List.forall_mem_cons]; exact ⟨hn, hv, by simp⟩
  replace hm := mem_perm (Q := Word ((pcAt (Headers ext) 585).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((Owned 0x1800 S ⋆ (M)) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x1808#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x1810#64) ⋆ (Owned 8 (S + 0x1800#64) ⋆ (Word ra.toBitVec (S + 0x1818#64) ⋆ (Jvm w E false ⋆ (Word l H ⋆ (w.Slist l lines ⋆ (R)))))))))))) hm (by ac_rfl)
  refine call_at (P := Owned 0x1800 S ⋆ (M)) (R := Word t.regs.rbx.toBitVec (S + 0x1808#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x1810#64) ⋆ (Owned 8 (S + 0x1800#64) ⋆ (Word ra.toBitVec (S + 0x1818#64) ⋆ (Jvm w E false ⋆ (Word l H ⋆ (w.Slist l lines ⋆ (R)))))))) (o.snprintf M 0x1800 _ _ [(np, name), (vp, v)] [] (by decide) (by decide) (ren_field name v) hstr) S (S - 8#64) rfl hal hs hdf (⟨a3rsi, by rw [a3rdx]; exact lit.field, a3rax, by rw [a3rcx, a3r8]; rfl, by rw [a3rdi]; simp only [Pushed, emp_sep]⟩) hm ?_
  intro t4 Q hQ hsv hdf hs hm
  replace hcs := hcs.saved hsv
  clear hsv
  obtain ⟨out, hol, hpr, hQ⟩ := hQ
  rw [a3rdi] at hQ
  simp only [List.length_nil, Popped, emp_sep] at hQ
  rw [hQ] at hm
  replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x1808#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x1810#64) ⋆ (Owned 8 (S + 0x1800#64) ⋆ (Word ra.toBitVec (S + 0x1818#64) ⋆ (Jvm w E false ⋆ (Word l H ⋆ (w.Slist l lines ⋆ (R ⋆ (Eq (out.At S) ⋆ (M))))))))))))) hm (by ac_rfl)
  refine hd_585 ext t4 S H E t.regs.r12.toBitVec t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x1808#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x1810#64) ⋆ (Owned 8 (S + 0x1800#64) ⋆ (Word ra.toBitVec (S + 0x1818#64) ⋆ (Jvm w E false ⋆ (Word l H ⋆ (w.Slist l lines ⋆ (R ⋆ (Eq (out.At S) ⋆ (M))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t5 hcs hdu hs a5rax a5rdi a5rsi a5rdx a5rcx a5r8 a5r9 hm
  replace hdf := hdu.trans hdf
  split
  all_goals rename_i hc
  · skip
    replace hm := Owned.intro (n := 6144) (mem_perm (Q := Eq (out.At S) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x1808#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x1810#64) ⋆ (Owned 8 (S + 0x1800#64) ⋆ (Word ra.toBitVec (S + 0x1818#64) ⋆ (Jvm w E false ⋆ (Word l H ⋆ (w.Slist l lines ⋆ (R ⋆ (M))))))))))))) hm (by ac_rfl)) (hol)
    refine hd_599 ext t5 _ ?_
    intro t6 hcg hdu hs2 a6rax a6rdi a6rdx a6rcx a6r8 a6r9 a6rsi hmu
    replace hdf := hdu.trans hdf
    replace hcs := hcg _ _ _ _ _ _ hcs
    rw [← hmu] at hm
    replace a6rax := (congrArg UInt64.toBitVec a6rax).trans a5rax
    replace hs := (congrArg UInt64.toBitVec hs2).trans hs
    refine hd_601 ext t6 S H E t.regs.r12.toBitVec t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec (Owned 6144 S ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x1808#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x1810#64) ⋆ (Owned 8 (S + 0x1800#64) ⋆ (Word ra.toBitVec (S + 0x1818#64) ⋆ (Jvm w E false ⋆ (Word l H ⋆ (w.Slist l lines ⋆ (R ⋆ (M)))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
    intro t7 hcs hdu hs a7rax a7rdi a7rsi a7rdx a7rcx a7r8 a7r9 hm
    replace hdf := hdu.trans hdf
    rw [a6rax] at a7rax
    rw [a6rsi] at a7rsi
    replace hm := mem_perm (Q := Word ((pcAt (Headers ext) 603).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((Jvm w E false) ⋆ (w.lib ⋆ (Owned 6144 S ⋆ (Word t.regs.rbx.toBitVec (S + 0x1808#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x1810#64) ⋆ (Owned 8 (S + 0x1800#64) ⋆ (Word ra.toBitVec (S + 0x1818#64) ⋆ (Word l H ⋆ (w.Slist l lines ⋆ (R ⋆ (M))))))))))))) hm (by ac_rfl)
    refine call_at (P := Jvm w E false) (R := Owned 6144 S ⋆ (Word t.regs.rbx.toBitVec (S + 0x1808#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x1810#64) ⋆ (Owned 8 (S + 0x1800#64) ⋆ (Word ra.toBitVec (S + 0x1818#64) ⋆ (Word l H ⋆ (w.Slist l lines ⋆ (R ⋆ (M))))))))) h.jthrow S (S - 8#64) rfl hal hs hdf (⟨⟨_, by rw [a7rsi]; exact lit.longField⟩, by rw [a7rdi]⟩) hm ?_
    intro t8 Q hQ hsv hdf hs hm
    replace hcs := hcs.saved hsv
    clear hsv
    rw [a7rdi] at hQ
    rw [hQ] at hm
    replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Owned 6144 S ⋆ (Word t.regs.rbx.toBitVec (S + 0x1808#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x1810#64) ⋆ (Owned 8 (S + 0x1800#64) ⋆ (Word ra.toBitVec (S + 0x1818#64) ⋆ (Word l H ⋆ (w.Slist l lines ⋆ (R ⋆ (M ⋆ (Jvm w E true))))))))))))) hm (by ac_rfl)
    refine hd_603 ext t8 S H E t.regs.r12.toBitVec t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Owned 6144 S ⋆ (Word t.regs.rbx.toBitVec (S + 0x1808#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x1810#64) ⋆ (Owned 8 (S + 0x1800#64) ⋆ (Word ra.toBitVec (S + 0x1818#64) ⋆ (Word l H ⋆ (w.Slist l lines ⋆ (R ⋆ (M ⋆ (Jvm w E true))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
    intro t9 hcs hdu hs a9rax a9rdi a9rsi a9rdx a9rcx a9r8 a9r9 hm
    replace hdf := hdu.trans hdf
    refine leave t9 (Jvm w E true ⋆ (Word l H ⋆ (w.Slist l lines ⋆ (M)))) hdf hs hcs.2.2.1 hcs.2.2.2.1 hcs.2.2.2.2.1 hcs.2.2.2.2.2 (fun s hsr => .inr ⟨by rw [hsr, a9rax]; decide, unfitted (n := 0x1800) (by decide) hc hpr, by rw [hE, hH]⟩) (mem_perm hm (by ac_rfl))
  obtain ⟨hl2, hax, pad, rfl⟩ := fitted (n := 0x1800) (by decide) (by decide) hc hpr
  refine hd_587 ext t5 S H E t.regs.r12.toBitVec t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec l (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x1808#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x1810#64) ⋆ (Owned 8 (S + 0x1800#64) ⋆ (Word ra.toBitVec (S + 0x1818#64) ⋆ (Jvm w E false ⋆ (w.Slist l lines ⋆ (R ⋆ (Eq (((name ++ ascii ": " ++ v) ++ 0 :: pad).At S) ⋆ (M))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t10 hcs hdu hs a10rax a10rdi a10rsi a10rdx a10rcx a10r8 a10r9 hm
  replace hdf := hdu.trans hdf
  rw [a5rax] at a10rax
  replace hm := mem_perm (Q := Word ((pcAt (Headers ext) 590).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((w.Slist l lines ⋆ (Eq (((name ++ ascii ": " ++ v) ++ 0 :: pad).At S))) ⋆ (w.lib ⋆ (Word l H ⋆ (Word t.regs.rbx.toBitVec (S + 0x1808#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x1810#64) ⋆ (Owned 8 (S + 0x1800#64) ⋆ (Word ra.toBitVec (S + 0x1818#64) ⋆ (Jvm w E false ⋆ (R ⋆ (M)))))))))))) hm (by ac_rfl)
  refine call_at (P := w.Slist l lines ⋆ (Eq (((name ++ ascii ": " ++ v) ++ 0 :: pad).At S))) (R := Word l H ⋆ (Word t.regs.rbx.toBitVec (S + 0x1808#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x1810#64) ⋆ (Owned 8 (S + 0x1800#64) ⋆ (Word ra.toBitVec (S + 0x1818#64) ⋆ (Jvm w E false ⋆ (R ⋆ (M)))))))) (h.append lines (name ++ ascii ": " ++ v) pad hz) S (S - 8#64) rfl hal hs hdf (by rw [a10rdi, a10rsi]) hm ?_
  intro t11 Q hQ hsv hdf hs hm
  replace hcs := hcs.saved hsv
  clear hsv
  obtain ⟨hnull, hQ⟩ := hQ
  rw [a10rdi, a10rsi] at hQ
  obtain ⟨l', hle⟩ : ∃ l', l' = t11.regs.rax.toBitVec := ⟨_, rfl⟩
  rw [← hle] at hQ hnull
  rw [hQ] at hm
  replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word l H ⋆ (Word t.regs.rbx.toBitVec (S + 0x1808#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x1810#64) ⋆ (Owned 8 (S + 0x1800#64) ⋆ (Word ra.toBitVec (S + 0x1818#64) ⋆ (Jvm w E false ⋆ (R ⋆ (M ⋆ ((if l' = 0#64 then w.Slist l lines else w.Slist l' (lines ++ [name ++ ascii ": " ++ v])) ⋆ (Eq (((name ++ ascii ": " ++ v) ++ 0 :: pad).At S)))))))))))))) hm (by ac_rfl)
  replace hm := Owned.intro (n := 6144) (mem_perm (Q := Eq (((name ++ ascii ": " ++ v) ++ 0 :: pad).At S) ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word l H ⋆ (Word t.regs.rbx.toBitVec (S + 0x1808#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x1810#64) ⋆ (Owned 8 (S + 0x1800#64) ⋆ (Word ra.toBitVec (S + 0x1818#64) ⋆ (Jvm w E false ⋆ (R ⋆ (M ⋆ ((if l' = 0#64 then w.Slist l lines else w.Slist l' (lines ++ [name ++ ascii ": " ++ v]))))))))))))))) hm (by ac_rfl)) (hol)
  refine hd_590 ext t11 S H E t.regs.r12.toBitVec t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec (Owned 6144 S ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word l H ⋆ (Word t.regs.rbx.toBitVec (S + 0x1808#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x1810#64) ⋆ (Owned 8 (S + 0x1800#64) ⋆ (Word ra.toBitVec (S + 0x1818#64) ⋆ (Jvm w E false ⋆ (R ⋆ (M ⋆ ((if l' = 0#64 then w.Slist l lines else w.Slist l' (lines ++ [name ++ ascii ": " ++ v]))))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t12 hcs hdu hs a12rax a12rdi a12rsi a12rdx a12rcx a12r8 a12r9 hm
  replace hdf := hdu.trans hdf
  rw [hle.symm] at a12rax
  split
  all_goals rename_i hc
  · skip
    rw [← hle] at hc
    rw [ite_eq_left hc] at hm
    refine hd_605 ext t12 _ ?_
    intro t13 hcg hdu hs2 a13rax a13rdi a13rdx a13rcx a13r8 a13r9 a13rsi hmu
    replace hdf := hdu.trans hdf
    replace hcs := hcg _ _ _ _ _ _ hcs
    rw [← hmu] at hm
    replace a13rax := (congrArg UInt64.toBitVec a13rax).trans a12rax
    replace hs := (congrArg UInt64.toBitVec hs2).trans hs
    refine hd_607 ext t13 S H E t.regs.r12.toBitVec t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec (Owned 6144 S ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word l H ⋆ (Word t.regs.rbx.toBitVec (S + 0x1808#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x1810#64) ⋆ (Owned 8 (S + 0x1800#64) ⋆ (Word ra.toBitVec (S + 0x1818#64) ⋆ (Jvm w E false ⋆ (R ⋆ (M ⋆ (w.Slist l lines)))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
    intro t14 hcs hdu hs a14rax a14rdi a14rsi a14rdx a14rcx a14r8 a14r9 hm
    replace hdf := hdu.trans hdf
    rw [a13rax] at a14rax
    rw [a13rsi] at a14rsi
    replace hm := mem_perm (Q := Word ((pcAt (Headers ext) 609).toBitVec) (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ ((Jvm w E false) ⋆ (w.lib ⋆ (Owned 6144 S ⋆ (Word l H ⋆ (Word t.regs.rbx.toBitVec (S + 0x1808#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x1810#64) ⋆ (Owned 8 (S + 0x1800#64) ⋆ (Word ra.toBitVec (S + 0x1818#64) ⋆ (R ⋆ (M ⋆ (w.Slist l lines))))))))))))) hm (by ac_rfl)
    refine call_at (P := Jvm w E false) (R := Owned 6144 S ⋆ (Word l H ⋆ (Word t.regs.rbx.toBitVec (S + 0x1808#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x1810#64) ⋆ (Owned 8 (S + 0x1800#64) ⋆ (Word ra.toBitVec (S + 0x1818#64) ⋆ (R ⋆ (M ⋆ (w.Slist l lines))))))))) h.jthrow S (S - 8#64) rfl hal hs hdf (⟨⟨_, by rw [a14rsi]; exact lit.noMemory⟩, by rw [a14rdi]⟩) hm ?_
    intro t15 Q hQ hsv hdf hs hm
    replace hcs := hcs.saved hsv
    clear hsv
    rw [a14rdi] at hQ
    rw [hQ] at hm
    replace hm := mem_perm (Q := Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Owned 6144 S ⋆ (Word l H ⋆ (Word t.regs.rbx.toBitVec (S + 0x1808#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x1810#64) ⋆ (Owned 8 (S + 0x1800#64) ⋆ (Word ra.toBitVec (S + 0x1818#64) ⋆ (R ⋆ (M ⋆ (w.Slist l lines ⋆ (Jvm w E true))))))))))))) hm (by ac_rfl)
    refine hd_609 ext t15 S H E t.regs.r12.toBitVec t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Owned 6144 S ⋆ (Word l H ⋆ (Word t.regs.rbx.toBitVec (S + 0x1808#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x1810#64) ⋆ (Owned 8 (S + 0x1800#64) ⋆ (Word ra.toBitVec (S + 0x1818#64) ⋆ (R ⋆ (M ⋆ (w.Slist l lines ⋆ (Jvm w E true))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
    intro t16 hcs hdu hs a16rax a16rdi a16rsi a16rdx a16rcx a16r8 a16r9 hm
    replace hdf := hdu.trans hdf
    refine leave t16 (Jvm w E true ⋆ (Word l H ⋆ (w.Slist l lines ⋆ (M)))) hdf hs hcs.2.2.1 hcs.2.2.2.1 hcs.2.2.2.2.1 hcs.2.2.2.2.2 (fun s hsr => .inr ⟨by rw [hsr, a16rax]; decide, .inl (hnull hc), by rw [hE, hH]⟩) (mem_perm hm (by ac_rfl))
  rw [← hle] at hc
  rw [ite_eq_right hc] at hm
  replace hm := Owned.intro (n := 8) (mem_perm (Q := Word l H ⋆ (Owned 6144 S ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x1808#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x1810#64) ⋆ (Owned 8 (S + 0x1800#64) ⋆ (Word ra.toBitVec (S + 0x1818#64) ⋆ (Jvm w E false ⋆ (R ⋆ (M ⋆ (w.Slist l' (lines ++ [name ++ ascii ": " ++ v])))))))))))))) hm (by ac_rfl)) (Int.toBytes_length 8 _)
  refine hd_592 ext t12 S H E t.regs.r12.toBitVec t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec (Owned 6144 S ⋆ (Owned 8 (S - 8#64) ⋆ (Reserve d (S - 8#64) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S + 0x1808#64) ⋆ (Word t.regs.rbp.toBitVec (S + 0x1810#64) ⋆ (Owned 8 (S + 0x1800#64) ⋆ (Word ra.toBitVec (S + 0x1818#64) ⋆ (Jvm w E false ⋆ (R ⋆ (M ⋆ (w.Slist l' (lines ++ [name ++ ascii ": " ++ v]))))))))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t17 hcs hdu hs a17rax a17rdi a17rsi a17rdx a17rcx a17r8 a17r9 hm
  replace hdf := hdu.trans hdf
  rw [a12rax] at hm
  refine leave t17 (Jvm w E false ⋆ (Word l' H ⋆ (w.Slist l' (lines ++ [name ++ ascii ": " ++ v]) ⋆ (M)))) hdf hs hcs.2.2.1 hcs.2.2.2.1 hcs.2.2.2.2.1 hcs.2.2.2.2.2 (fun s hsr => .inl ⟨by rw [hsr, a17rax]; decide, l', by rw [hE, hH]⟩) (mem_perm hm (by ac_rfl))

/-- The compiled `pure_sign_result_free` frees the header and clears the pointer to it. -/
theorem result_free_correct (ext : Program) [WellFormedLayout (readRangeAsm ++ Headers ext)] (w : World) {d : Nat} (hd : d ≤ 2 ^ 33)
    (o : OutsideSign w (Headers ext) d) :
    ∀ p : BitVec 64, FnAt (Headers ext) w.lib (d + 16) (pcAt (Headers ext) 611)
      (fun t P => t.regs.rdi.toBitVec ≠ 0#64 ∧ P = Word p t.regs.rdi.toBitVec ⋆ Block w p)
      (fun t _ Q => Q = Word 0#64 t.regs.rdi.toBitVec) := by
  intro p t ra P R ⟨hA0, hP⟩ ⟨hal0, hdf, hm⟩
  subst hP
  obtain ⟨S, hS⟩ : ∃ S, S = t.regs.rsp.toBitVec := ⟨_, rfl⟩
  have hs := hS.symm
  have hal : (S - 8#64).toNat % 16 = 0 := by
    replace hal0 : t.regs.rsp.toBitVec.toNat % 16 = 8 := hal0
    clear hm; bv_omega
  obtain ⟨A, hA⟩ : ∃ A, A = t.regs.rdi.toBitVec := ⟨_, rfl⟩
  rw [hs, reserve16 d S (by omega), ← hA, show RetCell ra S = Word ra.toBitVec S from rfl] at hm
  rw [← hA] at hA0
  replace hm := mem_perm (Q := Reserve d (S - 16#64) ⋆ (Owned 8 (S - 16#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Word ra.toBitVec S ⋆ (Word p A ⋆ (Block w p ⋆ (w.lib ⋆ (R)))))))) hm (by ac_rfl)
  have hcs : CS t t.regs.rbx.toBitVec t.regs.rbp.toBitVec t.regs.r12.toBitVec t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have n0 : S - 8#64 - 8#64 = S - 16#64 := sub_sub' _ _ _ _ rfl
  refine hd_611 ext t S t.regs.rbx.toBitVec t.regs.rbp.toBitVec t.regs.r12.toBitVec t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec (Reserve d (S - 16#64) ⋆ (Owned 8 (S - 16#64) ⋆ (Owned 8 (S - 8#64) ⋆ (Word ra.toBitVec S ⋆ (Word p A ⋆ (Block w p ⋆ (w.lib ⋆ (R)))))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t1 hcs hdu hs a1rax a1rdi a1rsi a1rdx a1rcx a1r8 a1r9 hm
  replace hdf := hdu.trans hdf
  rw [hA.symm] at a1rdi
  split
  all_goals rename_i hc
  · exact absurd (hA.trans hc) hA0
  refine hd_614 ext t1 S t.regs.rbx.toBitVec t.regs.rbp.toBitVec t.regs.r12.toBitVec t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec p (Reserve d (S - 16#64) ⋆ (Word ra.toBitVec S ⋆ (Block w p ⋆ (w.lib ⋆ (R))))) _ hs hcs (mem_perm hm (by rw [a1rdi]; ac_rfl)) ?_
  intro t2 hcs hdu hs a2rax a2rdi a2rsi a2rdx a2rcx a2r8 a2r9 hm
  replace hdf := hdu.trans hdf
  rw [a1rdi] at hcs
  rw [a1rdi] at hm
  replace hm := mem_perm (Q := Word ((pcAt (Headers ext) 618).toBitVec) (S - 16#64) ⋆ (Reserve d (S - 16#64) ⋆ ((Block w p) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S - 8#64) ⋆ (Word p A ⋆ (Word ra.toBitVec S ⋆ (R)))))))) hm (by ac_rfl)
  refine call_at (P := Block w p) (R := Word t.regs.rbx.toBitVec (S - 8#64) ⋆ (Word p A ⋆ (Word ra.toBitVec S ⋆ (R)))) (o.free) (S - 8#64) (S - 16#64) n0 hal hs hdf (by rw [a2rdi]) hm ?_
  intro t3 Q hQ hsv hdf hs hm
  replace hcs := hcs.saved hsv
  clear hsv
  rw [hQ] at hm
  rw [emp_sep] at hm
  replace hm := mem_perm (Q := Owned 8 (S - 16#64) ⋆ (Reserve d (S - 16#64) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S - 8#64) ⋆ (Word p A ⋆ (Word ra.toBitVec S ⋆ (R))))))) hm (by ac_rfl)
  replace hm := Owned.intro (n := 8) (mem_perm (Q := Word p A ⋆ (Owned 8 (S - 16#64) ⋆ (Reserve d (S - 16#64) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S - 8#64) ⋆ (Word ra.toBitVec S ⋆ (R))))))) hm (by ac_rfl)) (Int.toBytes_length 8 _)
  refine hd_618 ext t3 (S - 8#64) A t.regs.rbp.toBitVec t.regs.r12.toBitVec t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec (Owned 8 (S - 16#64) ⋆ (Reserve d (S - 16#64) ⋆ (w.lib ⋆ (Word t.regs.rbx.toBitVec (S - 8#64) ⋆ (Word ra.toBitVec S ⋆ (R)))))) _ hs hcs (mem_perm hm (by ac_rfl)) ?_
  intro t4 hcs hdu hs a4rax a4rdi a4rsi a4rdx a4rcx a4r8 a4r9 hm
  replace hdf := hdu.trans hdf
  have e8 : S - 8#64 + 8#64 = S := BitVec.sub_add_cancel _ _
  refine hd_619 ext t4 (S - 8#64) t.regs.rbx.toBitVec t.regs.rbp.toBitVec t.regs.r12.toBitVec t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec ra (Word 0x0#64 A ⋆ (Owned 8 (S - 16#64) ⋆ (Reserve d (S - 16#64) ⋆ (w.lib ⋆ (R))))) _ hs hcs.2.1 hcs.2.2.1 hcs.2.2.2.1 hcs.2.2.2.2.1 hcs.2.2.2.2.2 (by rw [e8]; exact mem_perm hm (by ac_rfl)) ?_
  intro v hcv hdv hsv _ hmv
  rw [← hmv] at hm
  refine ⟨rfl, Word 0#64 A, by rw [hA], ?_, hdv.trans hdf, ?_, ?_⟩
  · show v.regs.rsp.toBitVec = _
    rw [hsv, ← hS]; clear hm; bv_omega
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hcv
    exact ⟨reg_ext h1, reg_ext h2, reg_ext h3, reg_ext h4, reg_ext h5, reg_ext h6⟩
  · replace hm := word_owned (mem_perm (Q := Word t.regs.rbx.toBitVec (S - 8#64) ⋆ (Word ra.toBitVec S ⋆ (Word 0x0#64 A ⋆ (Owned 8 (S - 16#64) ⋆ (Reserve d (S - 16#64) ⋆ (w.lib ⋆ (R))))))) hm (by ac_rfl))
    replace hm := word_owned (mem_perm (Q := Word ra.toBitVec S ⋆ (Owned 8 (S - 8#64) ⋆ (Word 0x0#64 A ⋆ (Owned 8 (S - 16#64) ⋆ (Reserve d (S - 16#64) ⋆ (w.lib ⋆ (R))))))) hm (by ac_rfl))
    rw [← hS, reserve16 d S (by omega)]
    exact mem_perm hm (by ac_rfl)

end LeanS3Kraken.Refinement
