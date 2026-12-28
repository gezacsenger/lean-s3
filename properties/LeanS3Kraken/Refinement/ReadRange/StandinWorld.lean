module

/-
What the stand-ins keep in memory, and the contracts of those that change it:
`malloc` is a pointer that moves through eight blocks, and the curl handle is four words.
-/
import Kraken.SeparationTactics
import Kraken.Tactics
import Kraken.X64.Parser
import Kraken.X64.Sep
public import Kraken.Separation
import all Kraken.Separation
public import Kraken.Mem
import all Kraken.Mem
import Std.Tactic.BVDecide
public import LeanS3Kraken.Refinement.ReadRange.StandinSteps
public import LeanS3Kraken.Refinement.ReadRange
public import LeanS3Kraken.Assumptions.AwsS3Contract

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Parser Kraken.X64.Stack Kraken.X64.SysV Std.ExtHashMap

@[expose] public section

namespace LeanS3Kraken.Refinement

open LeanS3Kraken.Spec LeanS3Kraken.Implementation LeanS3Kraken.Assumptions

set_option maxRecDepth 8000

/-! ### Memory -/

theorem sep_ex {α : Type} {P : α → Mem 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64} (h : m =⋆ (fun m => ∃ x, P x m) ⋆ R) :
    ∃ x, m =⋆ P x ⋆ R :=
  let ⟨a, b, hu, hd, ⟨x, hx⟩, hr⟩ := h
  ⟨x, a, b, hu, hd, hx, hr⟩

/-- Bytes next to other memory do not fill the address space. -/
theorem fits {l : List UInt8} {v a b : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ Eq (l.At a) ⋆ (Word v b ⋆ R)) : l.length < 2 ^ 64 := by
  refine Classical.byContradiction fun hl => ?_
  obtain ⟨x, y, -, hd, rfl, ⟨z, w, rfl, -, rfl, -⟩⟩ := h
  have h1 : b ∈ l.At a := (_root_.mem_At_iff l a b).mpr ⟨(b - a).toNat, by have := (b - a).isLt; omega, by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega⟩
  have h2 : b ∈ (Int.toBytes 8 v.toInt).At b := (_root_.mem_At_iff _ b b).mpr ⟨0, by rw [Int.toBytes_length]; decide, by simp⟩
  have hd := eq_empty_iff_forall_not_mem.mp hd b
  simp only [inter_eq, union_eq, mem_inter_iff, mem_union_iff] at hd
  exact hd ⟨h1, .inl h2⟩

theorem bytes_int {n w : Nat} (hw : w = 8 * n) (bs : List UInt8) (h : bs.length = n) :
    ∃ v : BitVec w, bs = Int.toBytes n v.toInt := by
  refine ⟨BitVec.ofInt w (Int.ofBytes bs), ?_⟩
  have := Int.toBytes_bmod_ofBytes n bs h
  rw [BitVec.toInt_ofInt, hw, Nat.pow_mul]
  simpa using this.symm

theorem at_append (x y : List UInt8) (a : BitVec 64) (h : x.length + y.length ≤ 2 ^ 64) :
    Eq ((x ++ y).At a) = Eq (x.At a) ⋆ Eq (y.At (a + .ofNat 64 x.length)) := Mem.At_append_sep x y a h

theorem owned_word {a : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64} (h : m =⋆ Owned 8 a ⋆ R) : ∃ v, m =⋆ Word v a ⋆ R := by
  obtain ⟨bs, hl, h⟩ := Owned.elim h
  obtain ⟨v, rfl⟩ := bytes_int (w := 64) rfl bs hl
  exact ⟨v, h⟩

theorem fact_eq {c : Prop} {P : Mem 64 → Prop} (h : c) : (fun m => c ∧ P m) = P := by
  funext m; exact propext ⟨fun x => x.2, fun x => ⟨h, x⟩⟩

theorem word_at {v a b : BitVec 64} (h : a = b) : Word v a = Word v b := by rw [h]
theorem owned_at {n : Nat} {a b : BitVec 64} (h : a = b) : Owned n a = Owned n b := by rw [h]

/-! ### The allocator -/

/-- Where the free blocks start if there are `k`. -/
def slot (k : Nat) : BitVec 64 := 0x102580#64 - .ofNat 64 (64 * k)

/-- The pointer to the first free block, and the free blocks. -/
def Arena : Mem 64 → Prop := fun m => ∃ k, k ≤ 8 ∧ (Word (slot k) 0x102340#64 ⋆ Owned (64 * k) (slot k)) m

/-- A free block of 64 bytes, with its size field at `v`. -/
def Free (v : BitVec 64) : Mem 64 → Prop :=
  Owned 8 v ⋆ (Owned 8 (v + 8#64) ⋆ (Owned 8 (v + 16#64) ⋆ (Owned 8 (v + 24#64) ⋆ (Owned 8 (v + 32#64) ⋆ Owned 24 (v + 40#64)))))

theorem free_eq (v : BitVec 64) : Owned 64 v = Free v := by
  have s := fun (i j : Nat) (a : BitVec 64) (h : i + j ≤ 64) => Owned.split i j a (Nat.le_trans h (by decide))
  rw [show Owned 64 v = Owned (8 + (8 + (8 + (8 + (8 + 24))))) v from rfl, s 8 _ _ (by decide), s 8 _ _ (by decide), s 8 _ _ (by decide), s 8 _ _ (by decide), s 8 _ _ (by decide),
    add_add v (.ofNat 64 8) (.ofNat 64 8) 16#64 rfl, add_add v 16#64 (.ofNat 64 8) 24#64 rfl, add_add v 24#64 (.ofNat 64 8) 32#64 rfl, add_add v 32#64 (.ofNat 64 8) 40#64 rfl]
  rfl

/-- Reads the allocator's pointer `v`: there is no free block, or one can be taken. -/
theorem arena_open {R : Mem 64 → Prop} {m : Mem 64} (h : m =⋆ Arena ⋆ R) :
    ∃ v, (∃ B, (m =⋆ Word v 0x102340#64 ⋆ (B ⋆ R)) ∧ ∀ m, (Word v 0x102340#64 ⋆ B) m → Arena m) ∧
      (v ≠ 0x102580#64 → v + 8#64 ≠ 0#64 ∧ ∃ B, (m =⋆ Word v 0x102340#64 ⋆ (Free v ⋆ (B ⋆ R))) ∧
        ∀ m, (Word (v + 0x40#64) 0x102340#64 ⋆ B) m → Arena m) := by
  obtain ⟨k, h⟩ := sep_ex h
  obtain ⟨hk, h⟩ := sep_fact h
  refine ⟨slot k, ⟨Owned (64 * k) (slot k), mem_perm h (by ac_rfl), fun m hm => ⟨k, hk, hm⟩⟩, fun hv => ?_⟩
  cases k with
  | zero => exact absurd (by decide) hv
  | succ j =>
    have hs : slot (j + 1) + 0x40#64 = slot j ∧ slot (j + 1) + 8#64 ≠ 0#64 := by
      have : ∀ j : Fin 8, slot (j.1 + 1) + 0x40#64 = slot j.1 ∧ slot (j.1 + 1) + 8#64 ≠ 0#64 := by decide
      exact this ⟨j, by omega⟩
    refine ⟨hs.2, Owned (64 * j) (slot j), ?_, fun m hm => ⟨j, by omega, by rw [← hs.1]; rw [← hs.1] at hm; exact hm⟩⟩
    refine mem_perm h ?_
    rw [show 64 * (j + 1) = 64 + 64 * j by omega, Owned.split 64 (64 * j) _ (by omega), free_eq, show slot (j + 1) + .ofNat 64 64 = slot j from hs.1]
    ac_rfl

/-! ### The curl handle -/

/-- The only URL the stand-ins make and fetch: `https://b.s3.r.amazonaws.com/k`. -/
def exUrl : List UInt8 := objectUrl (ascii "b") (ascii "k") (ascii "r")

/-- The object behind it. -/
def exObject : List UInt8 := ascii "lean-s3!"

/-- Whether the handle has that URL. -/
def Flag (url : Option (List UInt8)) (a : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ f : BitVec 64, (f = 1#64 → url = some exUrl) ∧ Word f a m

/-- What a handle keeps: the last status, the header list, the callback's argument and the flag. -/
def Handle (h : BitVec 64) (o : CurlOpts) (status : BitVec 64) : Mem 64 → Prop :=
  Word status h ⋆ (Word o.headers (h + 8#64) ⋆ (Word o.writeData (h + 16#64) ⋆ Flag o.url (h + 24#64)))

theorem flag_owned {url : Option (List UInt8)} {a : BitVec 64} {m : Mem 64} (h : Flag url a m) : Owned 8 a m :=
  let ⟨_, _, h⟩ := h
  ⟨_, Int.toBytes_length 8 _, h⟩

theorem word_owned' {v a : BitVec 64} {m : Mem 64} (h : Word v a m) : Owned 8 a m := ⟨_, Int.toBytes_length 8 _, h⟩

/-- What the stand-ins keep in memory. `malloc` stores the size in front of the block, and
    memory it gave out never comes back: it stays in `lib`. A Java string reference is null
    or the one byte the string has. They may fail. -/
def standinWorld [WellFormedLayout (readRangeAsm ++ Link standins)] : World where
  Fails := True
  env _ := none
  lib := Eq (hexDigits.At ((pcAt (Link standins) 254).toBitVec + 0x5eb2#64)) ⋆ (Arena ⋆ (fun _ => True))
  Alloc p n := Word (.ofNat 64 n) (p + 0xfffffffffffffff8#64)
  Slist p lines := fun m => ((p = 0#64 ∧ lines = []) ∨ (p = 1#64 ∧ lines = [rangeLine 0 7])) ∧ emp m
  Easy h o status := fun m => h = 0x102580#64 ∧ Handle h o status m
  Pool := Owned 8 0x102580#64 ⋆ (Owned 8 (0x102580#64 + 8#64) ⋆ (Owned 8 (0x102580#64 + 16#64) ⋆ Owned 8 (0x102580#64 + 24#64)))
  giveBack h o status m := by
    rintro ⟨rfl, hm⟩
    exact sep_mono (fun _ => word_owned') (fun _ => sep_mono (fun _ => word_owned') (fun _ => sep_mono (fun _ => word_owned') (fun _ => flag_owned))) hm
  JvmState env thrown := Word (if thrown then 1#64 else 0#64) (env + 8#64)
  sinkWrite := (pcAt (Link standins) 141).toBitVec + 0x15c2#64
  jniTable := 0xff8f8#64
  checkException := (pcAt (Link standins) 351).toBitVec
  getAddress := (pcAt (Link standins) 338).toBitVec
  getCapacity := (pcAt (Link standins) 341).toBitVec
  Lit _ _ := True
  JStr r o := (r = 0#64 ∧ o = none) ∨ ∃ c : UInt8, c ≠ 0 ∧ r = c.toBitVec.setWidth 64 ∧ o = some [c]
  JBuf r buf cap := r = buf ∧ cap = 8#64

section
variable [WellFormedLayout (readRangeAsm ++ Link standins)]

theorem lib_eq : standinWorld.lib = Eq (hexDigits.At ((pcAt (Link standins) 254).toBitVec + 0x5eb2#64)) ⋆ (Arena ⋆ (fun _ => True)) := rfl

theorem easy_eq {h : BitVec 64} (hh : h = 0x102580#64) (o : CurlOpts) (status : BitVec 64) : standinWorld.Easy h o status = Handle h o status :=
  fact_eq hh

theorem slist_eq {p : BitVec 64} {lines : List (List UInt8)} (h : (p = 0#64 ∧ lines = []) ∨ (p = 1#64 ∧ lines = [rangeLine 0 7])) :
    standinWorld.Slist p lines = emp := fact_eq h

theorem mstr_eq {p : BitVec 64} (h : p ≠ 0#64) (s : List UInt8) :
    MStr standinWorld p s = Eq ((s ++ [0]).At p) ⋆ Word (.ofNat 64 (s ++ [0]).length) (p + 0xfffffffffffffff8#64) := fact_eq h

/-- Memory nobody needs any more goes to `lib`. -/
theorem absorb {P Q R : Mem 64 → Prop} {m : Mem 64} (h : m =⋆ P ⋆ (Q ⋆ (standinWorld.lib ⋆ R))) :
    m =⋆ Q ⋆ (standinWorld.lib ⋆ R) := by
  rw [lib_eq] at h ⊢
  generalize Eq (hexDigits.At ((pcAt (Link standins) 254).toBitVec + 0x5eb2#64)) = X at h ⊢
  have h1 : m =⋆ (fun _ => True) ⋆ (X ⋆ (Arena ⋆ (Q ⋆ R))) :=
    sep_mono (P := P ⋆ (fun _ => True)) (fun _ _ => trivial) (fun _ h => h) (mem_perm h (by ac_rfl))
  exact mem_perm h1 (by ac_rfl)

theorem absorb_lib {P R : Mem 64 → Prop} {m : Mem 64} (h : m =⋆ P ⋆ (standinWorld.lib ⋆ R)) :
    m =⋆ emp ⋆ (standinWorld.lib ⋆ R) :=
  absorb (Q := emp) (mem_perm h (by rw [emp_sep (standinWorld.lib ⋆ R)]))

/-- Takes the allocator out of `lib`; `L` puts it back. -/
theorem lib_open {R : Mem 64 → Prop} {m : Mem 64} (h : m =⋆ standinWorld.lib ⋆ R) :
    ∃ L : Mem 64 → Prop, (m =⋆ Arena ⋆ (L ⋆ R)) ∧ Arena ⋆ L = standinWorld.lib := by
  rw [lib_eq] at h ⊢
  generalize Eq (hexDigits.At ((pcAt (Link standins) 254).toBitVec + 0x5eb2#64)) = X at h ⊢
  exact ⟨X ⋆ (fun _ => True), mem_perm h (by ac_rfl), by ac_rfl⟩

/-! ### Returning -/

omit [WellFormedLayout (readRangeAsm ++ Link standins)] in
/-- The registers and flag the caller relies on. -/
theorem still {t u : MachineData} (hs : Still t u) {v : MachineData} (h1 : SavedRegs u v) (h2 : v.regs.rsp = u.regs.rsp) (h3 : v.df = u.df) : Still t v :=
  ⟨saved_trans hs.1 h1, h2.trans hs.2.1, h3.trans hs.2.2⟩

omit [WellFormedLayout (readRangeAsm ++ Link standins)] in
theorem still_refl (t : MachineData) : Still t t := ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

/-- Returns with `Q` in memory. -/
theorem finish {k : Nat} (hk : RetAt k) {t0 t : MachineData} (d : Nat) (ra : Int64) (R : Mem 64 → Prop) {post : MachineState → Prop}
    (Q : Mem 64 → Prop) (hs : Still t0 t) (hdf : t0.df = false)
    (hm : t.dmem =⋆ RetCell ra t0.regs.rsp.toBitVec ⋆ (Reserve d t0.regs.rsp.toBitVec ⋆ (Q ⋆ (standinWorld.lib ⋆ R))))
    (h : ∀ s : MachineState, s.data.regs.rax = t.regs.rax → s.pc = ra → SysV.Ret d (Q ⋆ (standinWorld.lib ⋆ R)) ra t0 s.data → post s) :
    Runs (Link standins) t (pcAt (Link standins) k) post :=
  hk t ra _ _ (by rw [hs.2.1]; exact hm) fun u um ud us ur ux =>
    h _ ux rfl ⟨by rw [ur, hs.2.1], ud.trans (hs.2.2.trans hdf), saved_trans hs.1 us,
      by rw [um]; exact Owned.intro hm (Int.toBytes_length 8 _)⟩

/-- `Still` across one step that changed only scratch registers, as `ur` and `ud` say. -/
macro "same " hs:term "," ur:term "," ud:term : term =>
  `(still $hs (by rw [SavedRegs, $ur:term]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) (by rw [$ur:term]) $ud)
theorem entry_at {f : Kraken.Label} {k : Nat} (h : (readRangeAsm ++ Link standins).findIdx? (·.isLabel f) = some k) :
    entry (Link standins) f = pcAt (Link standins) k :=
  Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf h)

theorem pc398 : pcAt (Link standins) 398 = pcAt (Link standins) 400 := ((pc_label (l := "jstr") rfl).trans (pc_label (l := "jarg") rfl)).symm
theorem pc399 : pcAt (Link standins) 399 = pcAt (Link standins) 400 := (pc_label (l := "jstr") rfl).symm
theorem pc414 : pcAt (Link standins) 414 = pcAt (Link standins) 415 := (pc_label (l := "asprintf") rfl).symm
theorem pc445 : pcAt (Link standins) 445 = pcAt (Link standins) 446 := (pc_label (l := "curl_pool_acquire") rfl).symm
theorem pc451 : pcAt (Link standins) 451 = pcAt (Link standins) 452 := (pc_label (l := "curl_easy_setopt") rfl).symm
theorem pc460 : pcAt (Link standins) 460 = pcAt (Link standins) 461 := (pc_label (l := "Sheaders") rfl).symm
theorem pc463 : pcAt (Link standins) 463 = pcAt (Link standins) 464 := (pc_label (l := "Surl") rfl).symm
theorem pc484 : pcAt (Link standins) 484 = pcAt (Link standins) 485 := (pc_label (l := "curl_easy_getinfo") rfl).symm
theorem pc488 : pcAt (Link standins) 488 = pcAt (Link standins) 489 := (pc_label (l := "curl_easy_perform") rfl).symm
theorem pc504 : pcAt (Link standins) 504 = pcAt (Link standins) 505 := (pc_label (l := "curl_slist_append") rfl).symm

/-! ### The handle's functions -/

theorem standin_acquire (d : Nat) (host : List UInt8) : FnAt (Link standins) standinWorld.lib d (entry (Link standins) "curl_pool_acquire")
    (fun t P => P = standinWorld.Pool ⋆ Eq (host.At t.regs.rdi.toBitVec))
    (fun t s Q => ∃ status, Q = standinWorld.Easy s.regs.rax.toBitVec {} status ⋆ Eq (host.At t.regs.rdi.toBitVec)) := by
  rintro t ra P R rfl ⟨-, hdf, hm⟩
  rw [entry_at (k := 445) rfl, pc445]
  generalize hH : Eq (host.At t.regs.rdi.toBitVec) = H at hm ⊢
  rw [show standinWorld.Pool = Owned 8 0x102580#64 ⋆ (Owned 8 (0x102580#64 + 8#64) ⋆ (Owned 8 (0x102580#64 + 16#64) ⋆ Owned 8 (0x102580#64 + 24#64))) from rfl] at hm
  generalize hT : RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve d t.regs.rsp.toBitVec ⋆ (H ⋆ (standinWorld.lib ⋆ R))) = T
  obtain ⟨st, hm⟩ := owned_word (R := Owned 8 (0x102580#64 + 8#64) ⋆ (Owned 8 (0x102580#64 + 16#64) ⋆ (Owned 8 (0x102580#64 + 24#64) ⋆ T))) (mem_perm hm (by rw [← hT]; ac_rfl))
  refine set446 t _ fun u ur ud um => ?_
  refine put447 u _ (Word st 0x102580#64 ⋆ (Owned 8 (0x102580#64 + 16#64) ⋆ (Owned 8 (0x102580#64 + 24#64) ⋆ T))) (by rw [um, ur]; (try dsimp only); exact mem_perm hm (by ac_rfl)) fun u1 r1 d1 m1 => ?_
  rw [ur] at m1
  try dsimp only at m1
  refine put448 u1 _ (Word st 0x102580#64 ⋆ (Word 0#64 (0x102580#64 + 8#64) ⋆ (Owned 8 (0x102580#64 + 24#64) ⋆ T))) (by rw [r1, ur]; (try dsimp only); exact mem_perm m1 (by ac_rfl)) fun u2 r2 d2 m2 => ?_
  rw [r1, ur] at m2
  try dsimp only at m2
  refine put449 u2 _ (Word st 0x102580#64 ⋆ (Word 0#64 (0x102580#64 + 8#64) ⋆ (Word 0#64 (0x102580#64 + 16#64) ⋆ T))) (by rw [r2, r1, ur]; (try dsimp only); exact mem_perm m2 (by ac_rfl)) fun u3 r3 d3 m3 => ?_
  rw [r2, r1, ur] at m3
  try dsimp only at m3
  have e : u3.regs = { t.regs with rax := ⟨0x102580#64⟩ } := by rw [r3, r2, r1, ur]
  have m4 : u3.dmem =⋆ Flag none (0x102580#64 + 24#64) ⋆ (Word st 0x102580#64 ⋆ (Word 0#64 (0x102580#64 + 8#64) ⋆ (Word 0#64 (0x102580#64 + 16#64) ⋆ T))) :=
    sep_mono (fun _ h => ⟨0#64, fun h => absurd h (by decide), h⟩) (fun _ h => h) m3
  refine finish ret458 d ra R (standinWorld.Easy 0x102580#64 {} st ⋆ H) (same (still_refl t), e, (by rw [d3, d2, d1, ud])) hdf (mem_perm m4 ?_) fun s hs hp hr => ?_
  case refine_2 => exact ⟨hp, _, ⟨st, by rw [hs, e, hH]⟩, hr⟩
  rw [easy_eq rfl, ← hT]; simp only [Handle]; ac_rfl

theorem standin_getinfo (d : Nat) (o : CurlOpts) (status old : BitVec 64) : FnAt (Link standins) standinWorld.lib d (entry (Link standins) "curl_easy_getinfo")
    (fun t P => t.regs.rsi.toBitVec = responseCode ∧
      P = standinWorld.Easy t.regs.rdi.toBitVec o status ⋆ Word old t.regs.rdx.toBitVec)
    (fun t _ Q => ∃ v, (v = status ∨ v = old) ∧
      Q = standinWorld.Easy t.regs.rdi.toBitVec o status ⋆ Word v t.regs.rdx.toBitVec) := by
  rintro t ra P R ⟨-, rfl⟩ ⟨-, hdf, hm⟩
  rw [entry_at (k := 484) rfl, pc484]
  obtain ⟨hh, -⟩ := sep_fact (mem_perm (Q := standinWorld.Easy t.regs.rdi.toBitVec o status ⋆ (Word old t.regs.rdx.toBitVec ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve d t.regs.rsp.toBitVec ⋆ (standinWorld.lib ⋆ R))))) hm (by ac_rfl))
  simp only [easy_eq hh, Handle] at hm ⊢
  generalize Word o.headers (t.regs.rdi.toBitVec + 8#64) ⋆ (Word o.writeData (t.regs.rdi.toBitVec + 16#64) ⋆ Flag o.url (t.regs.rdi.toBitVec + 24#64)) = K at hm ⊢
  refine get495 t _ status (K ⋆ (Word old t.regs.rdx.toBitVec ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve d t.regs.rsp.toBitVec ⋆ (standinWorld.lib ⋆ R))))) (mem_perm hm (by ac_rfl)) fun u ur ud um => ?_
  refine put486 u _ (Word status t.regs.rdi.toBitVec ⋆ (K ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve d t.regs.rsp.toBitVec ⋆ (standinWorld.lib ⋆ R))))) (by rw [um, ur]; (try dsimp only); exact word_owned (v := old) (mem_perm hm (by ac_rfl))) fun v vr vd vm => ?_
  rw [ur] at vm
  try dsimp only at vm
  refine finish ret495 d ra R (Word status t.regs.rdi.toBitVec ⋆ K ⋆ Word status t.regs.rdx.toBitVec) (same (same (still_refl t), ur, ud), vr, vd) hdf (mem_perm vm (by ac_rfl)) fun s _ hp hr => ?_
  exact ⟨hp, _, ⟨status, .inl rfl, rfl⟩, hr⟩

theorem standin_headers (d : Nat) (o : CurlOpts) (status : BitVec 64) : FnAt (Link standins) standinWorld.lib d (entry (Link standins) "curl_easy_setopt")
    (fun t P => t.regs.rsi.toBitVec = 0x2727#64 ∧ P = standinWorld.Easy t.regs.rdi.toBitVec o status)
    (fun t _ Q => Q = standinWorld.Easy t.regs.rdi.toBitVec { o with headers := t.regs.rdx.toBitVec } status) := by
  rintro t ra P R ⟨hsi, rfl⟩ ⟨-, hdf, hm⟩
  rw [entry_at (k := 451) rfl, pc451]
  obtain ⟨hh, -⟩ := sep_fact (mem_perm (Q := standinWorld.Easy t.regs.rdi.toBitVec o status ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve d t.regs.rsp.toBitVec ⋆ (standinWorld.lib ⋆ R)))) hm (by ac_rfl))
  simp only [easy_eq hh, Handle] at hm ⊢
  generalize Word o.writeData (t.regs.rdi.toBitVec + 16#64) ⋆ Flag o.url (t.regs.rdi.toBitVec + 24#64) = K at hm ⊢
  refine cmp452 t _ (fun h => absurd (hsi.symm.trans h) (by decide)) fun _ u ur ud um => ?_
  refine cmp454 u _ (fun _ v vr vd vm => ?_) (fun h => absurd (by rw [ur, hsi]; rfl) h)
  rw [pc460]
  refine put461 v _ (Word status t.regs.rdi.toBitVec ⋆ (K ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve d t.regs.rsp.toBitVec ⋆ (standinWorld.lib ⋆ R))))) (by rw [vm, um, vr, ur]; (try dsimp only); exact word_owned (v := o.headers) (mem_perm hm (by ac_rfl))) fun w wr wd wm => ?_
  rw [vr, ur] at wm
  try dsimp only at wm
  refine finish ret470 d ra R (Word status t.regs.rdi.toBitVec ⋆ (Word t.regs.rdx.toBitVec (t.regs.rdi.toBitVec + 8#64) ⋆ K)) (same (still_refl t), (wr.trans (vr.trans ur)), (wd.trans (vd.trans ud))) hdf (mem_perm wm (by ac_rfl)) fun s _ hp hr => ?_
  exact ⟨hp, _, rfl, hr⟩

theorem standin_data (d : Nat) (o : CurlOpts) (status : BitVec 64) : FnAt (Link standins) standinWorld.lib d (entry (Link standins) "curl_easy_setopt")
    (fun t P => t.regs.rsi.toBitVec = 0x2711#64 ∧ P = standinWorld.Easy t.regs.rdi.toBitVec o status)
    (fun t _ Q => Q = standinWorld.Easy t.regs.rdi.toBitVec { o with writeData := t.regs.rdx.toBitVec } status) := by
  rintro t ra P R ⟨hsi, rfl⟩ ⟨-, hdf, hm⟩
  rw [entry_at (k := 451) rfl, pc451]
  obtain ⟨hh, -⟩ := sep_fact (mem_perm (Q := standinWorld.Easy t.regs.rdi.toBitVec o status ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve d t.regs.rsp.toBitVec ⋆ (standinWorld.lib ⋆ R)))) hm (by ac_rfl))
  simp only [easy_eq hh, Handle] at hm ⊢
  generalize Flag o.url (t.regs.rdi.toBitVec + 24#64) = K at hm ⊢
  refine cmp452 t _ (fun h => absurd (hsi.symm.trans h) (by decide)) fun _ u ur ud um => ?_
  refine cmp454 u _ (fun h => absurd (by rw [← hsi, ← ur]; exact h) (by decide : ¬ (0x2711#64 = 0x2727#64))) fun _ v vr vd vm => ?_
  refine cmp456 v _ (fun _ x xr xd xm => ?_) (fun h => absurd (by rw [vr, ur, hsi]; rfl) h)
  refine put458 x _ (Word status t.regs.rdi.toBitVec ⋆ (Word o.headers (t.regs.rdi.toBitVec + 8#64) ⋆ (K ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve d t.regs.rsp.toBitVec ⋆ (standinWorld.lib ⋆ R)))))) (by rw [xm, vm, um, xr, vr, ur]; (try dsimp only); exact word_owned (v := o.writeData) (mem_perm hm (by ac_rfl))) fun w wr wd wm => ?_
  rw [xr, vr, ur] at wm
  try dsimp only at wm
  refine finish ret467 d ra R (Word status t.regs.rdi.toBitVec ⋆ (Word o.headers (t.regs.rdi.toBitVec + 8#64) ⋆ (Word t.regs.rdx.toBitVec (t.regs.rdi.toBitVec + 16#64) ⋆ K))) (same (still_refl t), (wr.trans (xr.trans (vr.trans ur))), (wd.trans (xd.trans (vd.trans ud)))) hdf (mem_perm wm (by ac_rfl)) fun s _ hp hr => ?_
  exact ⟨hp, _, rfl, hr⟩

theorem standin_write (d : Nat) (o : CurlOpts) (status : BitVec 64) : FnAt (Link standins) standinWorld.lib d (entry (Link standins) "curl_easy_setopt")
    (fun t P => t.regs.rsi.toBitVec = 0x4e2b#64 ∧ P = standinWorld.Easy t.regs.rdi.toBitVec o status)
    (fun t _ Q => Q = standinWorld.Easy t.regs.rdi.toBitVec { o with writeFn := t.regs.rdx.toBitVec } status) := by
  rintro t ra P R ⟨hsi, rfl⟩ ⟨-, hdf, hm⟩
  rw [entry_at (k := 451) rfl, pc451]
  refine cmp452 t _ (fun h => absurd (hsi.symm.trans h) (by decide)) fun _ u ur ud um => ?_
  refine cmp454 u _ (fun h => absurd (by rw [← hsi, ← ur]; exact h) (by decide : ¬ (0x4e2b#64 = 0x2727#64))) fun _ v vr vd vm => ?_
  refine cmp456 v _ (fun h => absurd (by rw [← hsi, ← ur, ← vr]; exact h) (by decide : ¬ (0x4e2b#64 = 0x2711#64))) (fun _ x xr xd xm => ?_)
  refine finish ret420 d ra R (standinWorld.Easy t.regs.rdi.toBitVec o status) (same (still_refl t), (xr.trans (vr.trans ur)), (xd.trans (vd.trans ud))) hdf (by rw [xm, vm, um]; exact hm) fun s _ hp hr => ?_
  exact ⟨hp, _, rfl, hr⟩

/-! ### The URL -/

omit [WellFormedLayout (readRangeAsm ++ Link standins)] in
/-- 31 bytes as the numbers `curl_easy_setopt` compares. -/
theorem url_words (L : List UInt8) (h : L.length = 31) : ∃ (v1 v2 v3 : BitVec 64) (v4 : BitVec 32) (v5 : BitVec 16) (z : List UInt8), z.length = 1 ∧
    L = Int.toBytes 8 v1.toInt ++ (Int.toBytes 8 v2.toInt ++ (Int.toBytes 8 v3.toInt ++ (Int.toBytes 4 v4.toInt ++ (Int.toBytes 2 v5.toInt ++ z)))) := by
  obtain ⟨v1, h1⟩ := bytes_int (w := 64) (n := 8) rfl (L.take 8) (by simp; omega)
  obtain ⟨v2, h2⟩ := bytes_int (w := 64) (n := 8) rfl ((L.drop 8).take 8) (by simp; omega)
  obtain ⟨v3, h3⟩ := bytes_int (w := 64) (n := 8) rfl ((L.drop 16).take 8) (by simp; omega)
  obtain ⟨v4, h4⟩ := bytes_int (w := 32) (n := 4) rfl ((L.drop 24).take 4) (by simp; omega)
  obtain ⟨v5, h5⟩ := bytes_int (w := 16) (n := 2) rfl ((L.drop 28).take 2) (by simp; omega)
  refine ⟨v1, v2, v3, v4, v5, L.drop 30, by simp; omega, ?_⟩
  rw [← h1, ← h2, ← h3, ← h4, ← h5]
  have e : ∀ i j, (L.drop i).take j ++ L.drop (i + j) = L.drop i := fun i j => by rw [← List.drop_drop]; exact List.take_append_drop _ _
  rw [e 28 2, e 24 4, e 16 8, e 8 8, List.take_append_drop]

omit [WellFormedLayout (readRangeAsm ++ Link standins)] in
theorem url_split (v1 v2 v3 : BitVec 64) (v4 : BitVec 32) (v5 : BitVec 16) (z : List UInt8) (hz : z.length = 1) (a : BitVec 64) :
    Eq ((Int.toBytes 8 v1.toInt ++ (Int.toBytes 8 v2.toInt ++ (Int.toBytes 8 v3.toInt ++ (Int.toBytes 4 v4.toInt ++ (Int.toBytes 2 v5.toInt ++ z))))).At a) =
    Word v1 a ⋆ (Word v2 (a + 8#64) ⋆ (Word v3 (a + 16#64) ⋆ (Eq ((Int.toBytes 4 v4.toInt).At (a + 24#64)) ⋆ (Eq ((Int.toBytes 2 v5.toInt).At (a + 28#64)) ⋆ Eq (z.At (a + 30#64)))))) := by
  have l := Int.toBytes_length
  rw [at_append _ _ _ (by simp [l, hz]), at_append _ _ _ (by simp [l, hz]), at_append _ _ _ (by simp [l, hz]), at_append _ _ _ (by simp [l, hz]), at_append _ _ _ (by simp [l, hz])]
  simp only [l]
  rw [add_add a (.ofNat 64 8) (.ofNat 64 8) 16#64 rfl, add_add a 16#64 (.ofNat 64 8) 24#64 rfl, add_add a 24#64 (.ofNat 64 4) 28#64 rfl, add_add a 28#64 (.ofNat 64 2) 30#64 rfl]

omit [WellFormedLayout (readRangeAsm ++ Link standins)] in
theorem exUrl_words (z : List UInt8) : Int.toBytes 8 (0x2f2f3a7370747468#64).toInt ++ (Int.toBytes 8 (0x612e722e33732e62#64).toInt ++ (Int.toBytes 8 (0x7377616e6f7a616d#64).toInt ++
    (Int.toBytes 4 (0x6d6f632e#32).toInt ++ (Int.toBytes 2 (0x6b2f#16).toInt ++ z)))) = exUrl ++ z := by
  have e : exUrl = Int.toBytes 8 (0x2f2f3a7370747468#64).toInt ++ (Int.toBytes 8 (0x612e722e33732e62#64).toInt ++ (Int.toBytes 8 (0x7377616e6f7a616d#64).toInt ++
    (Int.toBytes 4 (0x6d6f632e#32).toInt ++ (Int.toBytes 2 (0x6b2f#16).toInt)))) := by decide +kernel
  rw [e]; simp only [List.append_assoc]

theorem no_string : OStr standinWorld 0#64 none = emp := by
  funext m; exact propext ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩

omit [WellFormedLayout (readRangeAsm ++ Link standins)] in
theorem len_small {l : List UInt8} {n : Nat} (hl : l.length < 2 ^ 64) (hn : n < 2 ^ 64) (h : BitVec.ofNat 64 l.length = .ofNat 64 n) : l.length = n := by
  have := congrArg BitVec.toNat h
  rwa [small hl, small hn] at this

theorem standin_url (d : Nat) (o : CurlOpts) (status : BitVec 64) (url : Option (List UInt8)) : FnAt (Link standins) standinWorld.lib d (entry (Link standins) "curl_easy_setopt")
    (fun t P => t.regs.rsi.toBitVec = 0x2712#64 ∧ P = standinWorld.Easy t.regs.rdi.toBitVec o status ⋆ OStr standinWorld t.regs.rdx.toBitVec url)
    (fun t _ Q => ∃ v, (v = none ∨ v = url) ∧
      Q = standinWorld.Easy t.regs.rdi.toBitVec { o with url := v } status ⋆ OStr standinWorld t.regs.rdx.toBitVec url) := by
  rintro t ra P R ⟨hsi, rfl⟩ ⟨-, hdf, hm⟩
  rw [entry_at (k := 451) rfl, pc451]
  obtain ⟨hh, -⟩ := sep_fact (mem_perm (Q := standinWorld.Easy t.regs.rdi.toBitVec o status ⋆ (OStr standinWorld t.regs.rdx.toBitVec url ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve d t.regs.rsp.toBitVec ⋆ (standinWorld.lib ⋆ R))))) hm (by ac_rfl))
  simp only [easy_eq hh, Handle] at hm ⊢
  obtain ⟨K, hK⟩ : ∃ K, K = Word status t.regs.rdi.toBitVec ⋆ (Word o.headers (t.regs.rdi.toBitVec + 8#64) ⋆ Word o.writeData (t.regs.rdi.toBitVec + 16#64)) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve d t.regs.rsp.toBitVec ⋆ (standinWorld.lib ⋆ R)) := ⟨_, rfl⟩
  refine cmp452 t _ (fun _ u ur ud um => ?_) (fun h => absurd (by rw [hsi]; rfl) h)
  rw [pc463]
  have h0 : t.dmem =⋆ Flag o.url (t.regs.rdi.toBitVec + 24#64) ⋆ (K ⋆ (OStr standinWorld t.regs.rdx.toBitVec url ⋆ T)) := mem_perm hm (by rw [hK, hT]; ac_rfl)
  refine put464 u _ (K ⋆ (OStr standinWorld t.regs.rdx.toBitVec url ⋆ T)) (by rw [um, ur]; exact sep_mono (fun _ => flag_owned) (fun _ h => h) h0) fun u1 r1 d1 m1 => ?_
  rw [ur] at m1
  have q1 : Still t u1 := same (still_refl t), (r1.trans ur), (d1.trans ud)
  -- the handle is left without a URL
  have bad : ∀ s : MachineData, Still t s → s.dmem = u1.dmem → Runs (Link standins) s (pcAt (Link standins) 412) fun st => st.pc = ra ∧ ∃ Q, (∃ v, (v = none ∨ v = url) ∧
      Q = Word status t.regs.rdi.toBitVec ⋆ (Word o.headers (t.regs.rdi.toBitVec + 8#64) ⋆ (Word o.writeData (t.regs.rdi.toBitVec + 16#64) ⋆ Flag v (t.regs.rdi.toBitVec + 24#64))) ⋆ OStr standinWorld t.regs.rdx.toBitVec url) ∧
      SysV.Ret d (Q ⋆ (standinWorld.lib ⋆ R)) ra t st.data := by
    intro s hs hms
    have m2 : s.dmem =⋆ Flag none (t.regs.rdi.toBitVec + 24#64) ⋆ (K ⋆ (OStr standinWorld t.regs.rdx.toBitVec url ⋆ T)) :=
      sep_mono (fun _ h => ⟨0#64, fun h => absurd h (by decide), h⟩) (fun _ h => h) (by rw [hms]; exact m1)
    refine finish ret420 d ra R (Word status t.regs.rdi.toBitVec ⋆ (Word o.headers (t.regs.rdi.toBitVec + 8#64) ⋆ (Word o.writeData (t.regs.rdi.toBitVec + 16#64) ⋆ Flag none (t.regs.rdi.toBitVec + 24#64))) ⋆ OStr standinWorld t.regs.rdx.toBitVec url)
      hs hdf (mem_perm m2 (by rw [hK, hT]; ac_rfl)) fun s _ hp hr => ⟨hp, _, ⟨none, .inl rfl, rfl⟩, hr⟩
  refine cmp465 u1 _ (fun _ v vr vd vm => bad v (same q1, vr, vd) vm) (fun hne v vr vd vm => ?_)
  rw [r1, ur] at hne
  have q2 : Still t v := same q1, vr, vd
  have e2 : v.regs = t.regs := by rw [vr, r1, ur]
  cases url with
  | none =>
    exact absurd (sep_fact (mem_perm (Q := OStr standinWorld t.regs.rdx.toBitVec none ⋆ (Word 0#64 (t.regs.rdi.toBitVec + 24#64) ⋆ (K ⋆ T))) m1 (by ac_rfl))).1 hne
  | some s =>
  rw [show OStr standinWorld t.regs.rdx.toBitVec (some s) = MStr standinWorld t.regs.rdx.toBitVec s from rfl, mstr_eq hne] at m1
  obtain ⟨A, hA⟩ : ∃ A, A = Word (.ofNat 64 (s ++ [0]).length) (t.regs.rdx.toBitVec + 0xfffffffffffffff8#64) := ⟨_, rfl⟩
  have hl := fits (mem_perm (Q := Eq ((s ++ [0]).At t.regs.rdx.toBitVec) ⋆ (Word (.ofNat 64 (s ++ [0]).length) (t.regs.rdx.toBitVec + 0xfffffffffffffff8#64) ⋆ (Word 0#64 (t.regs.rdi.toBitVec + 24#64) ⋆ (K ⋆ T)))) m1 (by ac_rfl))
  refine cmp467 v _ (.ofNat 64 (s ++ [0]).length) (Eq ((s ++ [0]).At t.regs.rdx.toBitVec) ⋆ (Word 0#64 (t.regs.rdi.toBitVec + 24#64) ⋆ (K ⋆ T))) (by rw [vm, e2]; exact mem_perm m1 (by ac_rfl))
    (fun hc w1 wr1 wd1 wm1 => ?_) (fun _ w wr wd wm => bad w (same q2, wr, wd) (wm.trans vm))
  have h31 : (s ++ [0]).length = 31 := len_small hl (by decide) hc
  have q3 : Still t w1 := same q2, wr1, wd1
  have e3 : w1.regs = t.regs := wr1.trans e2
  obtain ⟨v1, v2, v3, v4, v5, z, hz, hL⟩ := url_words _ h31
  have m3 := m1
  rw [← hA, hL, url_split _ _ _ _ _ _ hz] at m3
  obtain ⟨X, hX⟩ : ∃ X, X = A ⋆ (Word 0#64 (t.regs.rdi.toBitVec + 24#64) ⋆ (K ⋆ (T ⋆ Eq (z.At (t.regs.rdx.toBitVec + 30#64))))) := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = t.regs.rdx.toBitVec := ⟨_, rfl⟩
  rw [← hp] at m3
  replace m3 := mem_perm (Q := Word v1 p ⋆ (Word v2 (p + 8#64) ⋆ (Word v3 (p + 16#64) ⋆ (Eq ((Int.toBytes 4 v4.toInt).At (p + 24#64)) ⋆ (Eq ((Int.toBytes 2 v5.toInt).At (p + 28#64)) ⋆ X))))) m3 (by rw [hX, hp]; ac_rfl)
  refine cmp469 w1 _ v1 _ (by rw [wm1, vm, e3, ← hp]; exact m3) (fun c1 w2 wr2 wd2 wm2 => ?_) (fun _ w wr wd wm => bad w (same q3, wr, wd) (wm.trans (wm1.trans vm)))
  have q4 : Still t w2 := same q3, wr2, wd2
  have e4 : w2.regs.rdx = t.regs.rdx := by rw [wr2, e3]
  have f4 : w2.regs.rdi = t.regs.rdi := by rw [wr2, e3]
  have n4 : w2.dmem = u1.dmem := by rw [wm2, wm1, vm]
  refine cmp472 w2 _ v2 (Word v1 p ⋆ (Word v3 (p + 16#64) ⋆ (Eq ((Int.toBytes 4 v4.toInt).At (p + 24#64)) ⋆ (Eq ((Int.toBytes 2 v5.toInt).At (p + 28#64)) ⋆ X)))) (by rw [n4, e4, ← hp]; exact mem_perm m3 (by ac_rfl))
    (fun c2 w3 wr3 wd3 wm3 => ?_) (fun _ w wr wd wm => bad w (same q4, wr, wd) (wm.trans n4))
  have q5 : Still t w3 := same q4, wr3, wd3
  have e5 : w3.regs.rdx = t.regs.rdx := by rw [wr3]; exact e4
  have f5 : w3.regs.rdi = t.regs.rdi := by rw [wr3]; exact f4
  have n5 : w3.dmem = u1.dmem := by rw [wm3, n4]
  refine cmp475 w3 _ v3 (Word v1 p ⋆ (Word v2 (p + 8#64) ⋆ (Eq ((Int.toBytes 4 v4.toInt).At (p + 24#64)) ⋆ (Eq ((Int.toBytes 2 v5.toInt).At (p + 28#64)) ⋆ X)))) (by rw [n5, e5, ← hp]; exact mem_perm m3 (by ac_rfl))
    (fun c3 w4 wr4 wd4 wm4 => ?_) (fun _ w wr wd wm => bad w (same q5, wr, wd) (wm.trans n5))
  have q6 : Still t w4 := same q5, wr4, wd4
  have e6 : w4.regs.rdx = t.regs.rdx := by rw [wr4]; exact e5
  have f6 : w4.regs.rdi = t.regs.rdi := by rw [wr4]; exact f5
  have n6 : w4.dmem = u1.dmem := by rw [wm4, n5]
  refine cmp478 w4 _ v4 (Word v1 p ⋆ (Word v2 (p + 8#64) ⋆ (Word v3 (p + 16#64) ⋆ (Eq ((Int.toBytes 2 v5.toInt).At (p + 28#64)) ⋆ X)))) (by rw [n6, e6, ← hp]; exact mem_perm m3 (by ac_rfl))
    (fun c4 w5 wr5 wd5 wm5 => ?_) (fun _ w wr wd wm => bad w (same q6, wr, wd) (wm.trans n6))
  have q7 : Still t w5 := same q6, wr5, wd5
  have e7 : w5.regs.rdx = t.regs.rdx := by rw [wr5]; exact e6
  have f7 : w5.regs.rdi = t.regs.rdi := by rw [wr5]; exact f6
  have n7 : w5.dmem = u1.dmem := by rw [wm5, n6]
  refine cmp480 w5 _ v5 (Word v1 p ⋆ (Word v2 (p + 8#64) ⋆ (Word v3 (p + 16#64) ⋆ (Eq ((Int.toBytes 4 v4.toInt).At (p + 24#64)) ⋆ X)))) (by rw [n7, e7, ← hp]; exact mem_perm m3 (by ac_rfl))
    (fun c5 w6 wr6 wd6 wm6 => ?_) (fun _ w wr wd wm => bad w (same q7, wr, wd) (wm.trans n7))
  have q8 : Still t w6 := same q7, wr6, wd6
  have f8 : w6.regs.rdi = t.regs.rdi := by rw [wr6]; exact f7
  have n8 : w6.dmem = u1.dmem := by rw [wm6, n7]
  -- all of it matched
  have hs : s = exUrl := by
    subst c1 c2 c3 c4 c5
    exact (List.append_inj' (hL.trans (exUrl_words z)) (by rw [hz]; rfl)).1
  refine put482 w6 _ (Eq ((s ++ [0]).At t.regs.rdx.toBitVec) ⋆ (A ⋆ (K ⋆ T))) (by rw [n8, f8]; exact word_owned (v := 0#64) (mem_perm m1 (by rw [hA]; ac_rfl))) fun w7 wr7 wd7 wm7 => ?_
  rw [f8] at wm7
  have m8 : w7.dmem =⋆ Flag (some s) (t.regs.rdi.toBitVec + 24#64) ⋆ (Eq ((s ++ [0]).At t.regs.rdx.toBitVec) ⋆ (A ⋆ (K ⋆ T))) :=
    sep_mono (fun _ h => ⟨1#64, fun _ => by rw [hs], h⟩) (fun _ h => h) wm7
  refine finish ret491 d ra R (Word status t.regs.rdi.toBitVec ⋆ (Word o.headers (t.regs.rdi.toBitVec + 8#64) ⋆ (Word o.writeData (t.regs.rdi.toBitVec + 16#64) ⋆ Flag (some s) (t.regs.rdi.toBitVec + 24#64))) ⋆ OStr standinWorld t.regs.rdx.toBitVec (some s))
    (same q8, wr7, wd7) hdf (mem_perm m8 ?_) fun s _ hp hr => ⟨hp, _, ⟨_, .inr rfl, rfl⟩, hr⟩
  rw [show OStr standinWorld t.regs.rdx.toBitVec (some s) = MStr standinWorld t.regs.rdx.toBitVec s from rfl, mstr_eq hne, hA, hK, hT]; ac_rfl

end

end LeanS3Kraken.Refinement
