module

/-
What the instructions of the stand-ins in `Standins.lean` do.
-/
import Kraken.SeparationTactics
import Kraken.Tactics
import Kraken.X64.Parser
import Kraken.X64.Sep
import Std.Tactic.BVDecide
public import LeanS3Kraken.Refinement.ReadRange.Standins

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Parser Kraken.X64.Stack Kraken.X64.SysV Std.ExtHashMap

@[expose] public section

namespace LeanS3Kraken.Refinement

open LeanS3Kraken.Spec LeanS3Kraken.Implementation LeanS3Kraken.Assumptions

set_option maxRecDepth 8000

section
variable [WellFormedLayout (readRangeAsm ++ Link standins)]
/-- The parts of the state that no stand-in changes. -/
abbrev Still (t u : MachineData) : Prop := SavedRegs t u ∧ u.regs.rsp = t.regs.rsp ∧ u.df = t.df

/-- What `cmp $c, a` and `jne Sdone` at instruction `k` do, `a` holding a `w`-bit number. -/
local macro "compare " n:ident k:num j:num w:num b:num c:num "," t:ident a:term : command => `(
  theorem $n ($t : MachineData) (post : MachineState → Prop) (v : BitVec $w) (R : Mem 64 → Prop)
      (hm : ($t).dmem =⋆ Eq ((Int.toBytes $b v.toInt).At ($a)) ⋆ R)
      (h1 : v = $c → ∀ u : MachineData, u.regs = ($t).regs → u.df = ($t).df → u.dmem = ($t).dmem → Runs (Link standins) u (pcAt (Link standins) $j) post)
      (h2 : v ≠ $c → ∀ u : MachineData, u.regs = ($t).regs → u.df = ($t).df → u.dmem = ($t).dmem → Runs (Link standins) u (pcAt (Link standins) 412) post) :
      Runs (Link standins) $t (pcAt (Link standins) $k) post := by
    have rv : BitVec.ofInt $w (Int.ofBytes (Int.toBytes $b v.toInt)) = v := BitVec.ofInt_ofBytes_toBytes $w $b rfl v
    sym =>
    kstep 1
    case h_mem => tactic => simp (config := { zetaDelta := true }); exact hm
    case h_len => exact Int.toBytes_length $b _
    kstep 1
    tactic =>
    refine all_ite (fun hc => h2 ?_ _ rfl rfl rfl) (fun hc => h1 ?_ _ rfl rfl rfl)
    all_goals simp (config := { zetaDelta := true }) [rv] at hc
    all_goals first | exact hc | bv_omega)

/-- The same for 64 bits. -/
local macro "compare_word " n:ident k:num j:num c:num "," t:ident a:term : command => `(
  theorem $n ($t : MachineData) (post : MachineState → Prop) (v : BitVec 64) (R : Mem 64 → Prop)
      (hm : ($t).dmem =⋆ Word v ($a) ⋆ R)
      (h1 : v = $c → ∀ u : MachineData, u.regs = ($t).regs → u.df = ($t).df → u.dmem = ($t).dmem → Runs (Link standins) u (pcAt (Link standins) $j) post)
      (h2 : v ≠ $c → ∀ u : MachineData, u.regs = ($t).regs → u.df = ($t).df → u.dmem = ($t).dmem → Runs (Link standins) u (pcAt (Link standins) 412) post) :
      Runs (Link standins) $t (pcAt (Link standins) $k) post := by
    have rv : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 v.toInt)) = v := BitVec.ofInt_ofBytes_toBytes 64 8 rfl v
    sym =>
    kstep 1
    case h_mem => tactic => simp (config := { zetaDelta := true }); exact hm
    case h_len => exact Int.toBytes_length 8 _
    kstep 1
    tactic =>
    refine all_ite (fun hc => h2 ?_ _ rfl rfl rfl) (fun hc => h1 ?_ _ rfl rfl rfl)
    all_goals simp (config := { zetaDelta := true }) [rv] at hc
    all_goals first | exact hc | bv_omega)

/-- The same with the 64-bit constant in `rax`. -/
local macro "compare_const " n:ident k:num j:num c:num "," t:ident a:term : command => `(
  theorem $n ($t : MachineData) (post : MachineState → Prop) (v : BitVec 64) (R : Mem 64 → Prop)
      (hm : ($t).dmem =⋆ Word v ($a) ⋆ R)
      (h1 : v = $c → ∀ u : MachineData, u.regs = { ($t).regs with rax := ⟨$c⟩ } → u.df = ($t).df → u.dmem = ($t).dmem → Runs (Link standins) u (pcAt (Link standins) $j) post)
      (h2 : v ≠ $c → ∀ u : MachineData, u.regs = { ($t).regs with rax := ⟨$c⟩ } → u.df = ($t).df → u.dmem = ($t).dmem → Runs (Link standins) u (pcAt (Link standins) 412) post) :
      Runs (Link standins) $t (pcAt (Link standins) $k) post := by
    sym =>
    kstep 2
    case h_mem => tactic => simp (config := { zetaDelta := true }); exact hm
    case h_len => exact Int.toBytes_length 8 _
    kstep 1
    tactic =>
    refine all_ite (fun hc => h2 ?_ _ (by simp (config := { zetaDelta := true })) rfl rfl) (fun hc => h1 ?_ _ (by simp (config := { zetaDelta := true })) rfl rfl)
    all_goals simp (config := { zetaDelta := true }) [rt] at hc
    all_goals first | exact hc | bv_omega)

/-- What `cmp $c, %rsi` and the jump at instruction `k` do: to `j` if `rsi` is `c`, else to `i`. -/
local macro "compare_rsi " n:ident k:num c:num "," j:num i:num : command => `(
  theorem $n (t : MachineData) (post : MachineState → Prop)
      (h1 : t.regs.rsi.toBitVec = $c → ∀ u : MachineData, u.regs = t.regs → u.df = t.df → u.dmem = t.dmem → Runs (Link standins) u (pcAt (Link standins) $j) post)
      (h2 : t.regs.rsi.toBitVec ≠ $c → ∀ u : MachineData, u.regs = t.regs → u.df = t.df → u.dmem = t.dmem → Runs (Link standins) u (pcAt (Link standins) $i) post) :
      Runs (Link standins) t (pcAt (Link standins) $k) post := by
    sym =>
    kstep 2
    tactic =>
    refine all_ite (fun hc => h1 ?_ _ rfl rfl rfl) (fun hc => h2 ?_ _ rfl rfl rfl)
    all_goals simp (config := { zetaDelta := true }) at hc
    all_goals first | exact hc | bv_omega)

/-- The `ret` at instruction `k`. -/
def RetAt (k : Nat) : Prop := ∀ (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) (post : MachineState → Prop),
  (t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ R) →
  (∀ u : MachineData, u.dmem = t.dmem → u.df = t.df → SavedRegs t u →
    u.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8 → u.regs.rax = t.regs.rax → post ⟨u, ra⟩) →
  Runs (Link standins) t (pcAt (Link standins) k) post

local macro "ret_at " n:ident k:num : command => `(
  theorem $n : RetAt $k := by
    intro t ra R post hm h
    sym =>
    kstep 1
    kstep 0
    tactic =>
    rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl ra.toBitVec, Int64.ofBitVec_toBitVec]
    exact .done _ (h _ rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (by simp (config := { zetaDelta := true })) rfl))

/-- `movq $c, %rax` at instruction `k`. -/
local macro "set_rax " n:ident k:num j:num c:term : command => `(
  theorem $n (t : MachineData) (post : MachineState → Prop)
      (h : ∀ u : MachineData, u.regs = { t.regs with rax := ⟨$c⟩ } → u.df = t.df → u.dmem = t.dmem → Runs (Link standins) u (pcAt (Link standins) $j) post) :
      Runs (Link standins) t (pcAt (Link standins) $k) post := by
    sym =>
    kstep 1
    tactic => exact h _ (by simp (config := { zetaDelta := true })) rfl rfl)

/-- What `mov v, a` at instruction `k` does. -/
local macro "store " n:ident k:num j:num t:ident a:term "," v:term : command => `(
  theorem $n ($t : MachineData) (post : MachineState → Prop) (R : Mem 64 → Prop)
      (hm : ($t).dmem =⋆ Owned 8 ($a) ⋆ R)
      (h : ∀ u : MachineData, u.regs = ($t).regs → u.df = ($t).df → (u.dmem =⋆ Word ($v) ($a) ⋆ R) →
        Runs (Link standins) u (pcAt (Link standins) $j) post) :
      Runs (Link standins) $t (pcAt (Link standins) $k) post := by
    obtain ⟨o, ho, hm⟩ := Owned.elim hm
    have hst := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, ho⟩ (BitVec.toInt ($v))
    sym =>
    kstep 1
    case h_mem => tactic => simp (config := { zetaDelta := true }); exact hm
    case h_len => exact ho
    kstep 0
    tactic => exact h _ rfl rfl (by simpa (config := { zetaDelta := true }) [LeanS3Kraken.Refinement.Word] using hst))

/-- What `movabs $c, %r9` and `mov %r9, a` at instruction `k` do. -/
local macro "store_const " n:ident k:num j:num t:ident a:term "," c:term : command => `(
  theorem $n ($t : MachineData) (post : MachineState → Prop) (R : Mem 64 → Prop)
      (hm : ($t).dmem =⋆ Owned 8 ($a) ⋆ R)
      (h : ∀ u : MachineData, u.regs = { ($t).regs with r9 := ⟨$c⟩ } → u.df = ($t).df → (u.dmem =⋆ Word $c ($a) ⋆ R) →
        Runs (Link standins) u (pcAt (Link standins) $j) post) :
      Runs (Link standins) $t (pcAt (Link standins) $k) post := by
    obtain ⟨o, ho, hm⟩ := Owned.elim hm
    have hst := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, ho⟩ (BitVec.toInt ($c : BitVec 64))
    sym =>
    kstep 2
    case h_mem => tactic => simp (config := { zetaDelta := true }); exact hm
    case h_len => exact ho
    kstep 0
    tactic => exact h _ (by simp (config := { zetaDelta := true })) rfl (by simpa (config := { zetaDelta := true }) [LeanS3Kraken.Refinement.Word] using hst))

ret_at ret420 412
ret_at ret452 444
ret_at ret458 450
ret_at ret467 459
ret_at ret470 462
ret_at ret491 483
ret_at ret495 487
ret_at ret511 503
ret_at ret551 543

/-! ### `jarg` and `jstr` -/

theorem test_zero (t : MachineData) (post : MachineState → Prop)
    (h1 : t.regs.rsi.toBitVec = 0#64 → ∀ u : MachineData, u.regs = { t.regs with rax := t.regs.rsi } → u.df = t.df → u.dmem = t.dmem → Runs (Link standins) u (pcAt (Link standins) 412) post)
    (h2 : t.regs.rsi.toBitVec ≠ 0#64 → ∀ u : MachineData, u.regs = { t.regs with rax := t.regs.rsi } → u.df = t.df → u.dmem = t.dmem → Runs (Link standins) u (pcAt (Link standins) 403) post) :
    Runs (Link standins) t (pcAt (Link standins) 400) post := by
  sym =>
  kstep 3
  tactic =>
  refine all_ite (fun hc => h1 ?_ _ rfl rfl rfl) (fun hc => h2 ?_ _ rfl rfl rfl)
  all_goals simp (config := { zetaDelta := true }) at hc
  all_goals exact hc

theorem arena1 (t : MachineData) (post : MachineState → Prop) (v : BitVec 64) (R : Mem 64 → Prop) (hm : t.dmem =⋆ Word v 0x102340#64 ⋆ R)
    (h1 : v = 0x102580#64 → ∀ u : MachineData, u.regs = { t.regs with rax := ⟨v⟩, rcx := ⟨0x102340#64⟩ } → u.df = t.df → u.dmem = t.dmem → Runs (Link standins) u (pcAt (Link standins) 354) post)
    (h2 : v ≠ 0x102580#64 → ∀ u : MachineData, u.regs = { t.regs with rax := ⟨v⟩, rcx := ⟨0x102340#64⟩ } → u.df = t.df → u.dmem = t.dmem → Runs (Link standins) u (pcAt (Link standins) 407) post) :
    Runs (Link standins) t (pcAt (Link standins) 403) post := by
  sym =>
  kstep 2
  case h_mem => tactic => simp (config := { zetaDelta := true }); exact hm
  case h_len => exact Int.toBytes_length 8 _
  kstep 2
  tactic =>
  refine all_ite (fun hc => h1 ?_ _ (by simp [rt]) rfl rfl) (fun hc => h2 ?_ _ (by simp [rt]) rfl rfl)
  all_goals simp (config := { zetaDelta := true }) [rt] at hc
  all_goals first | exact hc | bv_omega

/-- Takes the block `rax` points to: moves the pointer and leaves `rax` behind the size field. -/
theorem take1 (t : MachineData) (post : MachineState → Prop) (v : BitVec 64) (R : Mem 64 → Prop) (hc : t.regs.rcx.toBitVec = 0x102340#64) (hm : t.dmem =⋆ Word v 0x102340#64 ⋆ R)
    (h : ∀ u : MachineData, u.regs = { t.regs with rax := ⟨t.regs.rax.toBitVec + 8#64⟩ } → u.df = t.df → (u.dmem =⋆ Word (t.regs.rax.toBitVec + 0x40#64) 0x102340#64 ⋆ R) → Runs (Link standins) u (pcAt (Link standins) 410) post) :
    Runs (Link standins) t (pcAt (Link standins) 407) post := by
  have hst := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, Int.toBytes_length 8 _⟩ (t.regs.rax.toBitVec + 0x40#64).toInt
  rw [← hc] at hm
  sym =>
  kstep 2
  case h_mem => tactic => simp (config := { zetaDelta := true }); exact hm
  case h_len => exact Int.toBytes_length 8 _
  kstep 1
  tactic =>
  have e1 : ∀ x : BitVec 64, 64#64 + x - 56#64 = x + 8#64 := fun x => by bv_omega
  refine h _ (by simp (config := { zetaDelta := true }) [-BitVec.toNat_add, -BitVec.toInt_add, e1]) rfl ?_
  simpa (config := { zetaDelta := true }) [-BitVec.toNat_add, -BitVec.toInt_add, hc, BitVec.add_comm (64#64), LeanS3Kraken.Refinement.Word] using hst

store put410 410 411 t (t.regs.rax.toBitVec + 0xfffffffffffffff8#64), (2#64)
store put411 411 412 t (t.regs.rax.toBitVec), (t.regs.rsi.toBitVec)

/-! ### `asprintf` -/

compare_word cmp415 415 417 2, t (t.regs.rdx.toBitVec + 0xfffffffffffffff8#64)
compare cmp417 417 419 16 2 0x62, t (t.regs.rdx.toBitVec)
compare_word cmp419 419 421 2, t (t.regs.rcx.toBitVec + 0xfffffffffffffff8#64)
compare cmp421 421 423 16 2 0x72, t (t.regs.rcx.toBitVec)
compare cmp423 423 425 8 1 0x6b, t (t.regs.r8.toBitVec)
compare cmp425 425 427 8 1 0, t (t.regs.r8.toBitVec + 1#64)

theorem arena2 (t : MachineData) (post : MachineState → Prop) (v : BitVec 64) (R : Mem 64 → Prop) (hm : t.dmem =⋆ Word v 0x102340#64 ⋆ R)
    (h1 : v = 0x102580#64 → ∀ u : MachineData, u.regs = { t.regs with rax := ⟨v⟩, r10 := ⟨0x102340#64⟩ } → u.df = t.df → u.dmem = t.dmem → Runs (Link standins) u (pcAt (Link standins) 412) post)
    (h2 : v ≠ 0x102580#64 → ∀ u : MachineData, u.regs = { t.regs with rax := ⟨v⟩, r10 := ⟨0x102340#64⟩ } → u.df = t.df → u.dmem = t.dmem → Runs (Link standins) u (pcAt (Link standins) 431) post) :
    Runs (Link standins) t (pcAt (Link standins) 427) post := by
  sym =>
  kstep 2
  case h_mem => tactic => simp (config := { zetaDelta := true }); exact hm
  case h_len => exact Int.toBytes_length 8 _
  kstep 2
  tactic =>
  refine all_ite (fun hc => h1 ?_ _ (by simp [rt]) rfl rfl) (fun hc => h2 ?_ _ (by simp [rt]) rfl rfl)
  all_goals simp (config := { zetaDelta := true }) [rt] at hc
  all_goals first | exact hc | bv_omega

/-- Takes the block `rax` points to: moves the pointer and leaves `rax` behind the size field. -/
theorem take2 (t : MachineData) (post : MachineState → Prop) (v : BitVec 64) (R : Mem 64 → Prop) (hc : t.regs.r10.toBitVec = 0x102340#64) (hm : t.dmem =⋆ Word v 0x102340#64 ⋆ R)
    (h : ∀ u : MachineData, u.regs = { t.regs with rax := ⟨t.regs.rax.toBitVec + 8#64⟩ } → u.df = t.df → (u.dmem =⋆ Word (t.regs.rax.toBitVec + 0x40#64) 0x102340#64 ⋆ R) → Runs (Link standins) u (pcAt (Link standins) 434) post) :
    Runs (Link standins) t (pcAt (Link standins) 431) post := by
  have hst := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, Int.toBytes_length 8 _⟩ (t.regs.rax.toBitVec + 0x40#64).toInt
  rw [← hc] at hm
  sym =>
  kstep 2
  case h_mem => tactic => simp (config := { zetaDelta := true }); exact hm
  case h_len => exact Int.toBytes_length 8 _
  kstep 1
  tactic =>
  have e1 : ∀ x : BitVec 64, 64#64 + x - 56#64 = x + 8#64 := fun x => by bv_omega
  refine h _ (by simp (config := { zetaDelta := true }) [-BitVec.toNat_add, -BitVec.toInt_add, e1]) rfl ?_
  simpa (config := { zetaDelta := true }) [-BitVec.toNat_add, -BitVec.toInt_add, hc, BitVec.add_comm (64#64), LeanS3Kraken.Refinement.Word] using hst

store put434 434 435 t (t.regs.rax.toBitVec + 0xfffffffffffffff8#64), (0x1f#64)
store_const put435 435 437 t (t.regs.rax.toBitVec), (0x2f2f3a7370747468#64)
store_const put437 437 439 t (t.regs.rax.toBitVec + 8#64), (0x612e722e33732e62#64)
store_const put439 439 441 t (t.regs.rax.toBitVec + 16#64), (0x7377616e6f7a616d#64)
store_const put441 441 443 t (t.regs.rax.toBitVec + 24#64), (0x6b2f6d6f632e#64)
store put443 443 444 t (t.regs.rdi.toBitVec), (t.regs.rax.toBitVec)

/-! ### `curl_pool_acquire` -/

set_rax set446 446 447 (0x102580#64)
store put447 447 448 t (t.regs.rax.toBitVec + 8#64), (0#64)
store put448 448 449 t (t.regs.rax.toBitVec + 16#64), (0#64)
store put449 449 450 t (t.regs.rax.toBitVec + 24#64), (0#64)

/-! ### `curl_easy_setopt` -/

compare_rsi cmp452 452 0x2712, 463 454
compare_rsi cmp454 454 0x2727, 460 456

theorem cmp456 (t : MachineData) (post : MachineState → Prop)
    (h1 : t.regs.rsi.toBitVec = 0x2711 → ∀ u : MachineData, u.regs = t.regs → u.df = t.df → u.dmem = t.dmem → Runs (Link standins) u (pcAt (Link standins) 458) post)
    (h2 : t.regs.rsi.toBitVec ≠ 0x2711 → ∀ u : MachineData, u.regs = t.regs → u.df = t.df → u.dmem = t.dmem → Runs (Link standins) u (pcAt (Link standins) 412) post) :
    Runs (Link standins) t (pcAt (Link standins) 456) post := by
  sym =>
  kstep 2
  tactic =>
  refine all_ite (fun hc => h2 ?_ _ rfl rfl rfl) (fun hc => h1 ?_ _ rfl rfl rfl)
  all_goals simp (config := { zetaDelta := true }) at hc
  all_goals first | exact hc | bv_omega

store put458 458 459 t (t.regs.rdi.toBitVec + 16#64), (t.regs.rdx.toBitVec)
store put461 461 462 t (t.regs.rdi.toBitVec + 8#64), (t.regs.rdx.toBitVec)
store put464 464 465 t (t.regs.rdi.toBitVec + 24#64), (0#64)

theorem cmp465 (t : MachineData) (post : MachineState → Prop)
    (h1 : t.regs.rdx.toBitVec = 0#64 → ∀ u : MachineData, u.regs = t.regs → u.df = t.df → u.dmem = t.dmem → Runs (Link standins) u (pcAt (Link standins) 412) post)
    (h2 : t.regs.rdx.toBitVec ≠ 0#64 → ∀ u : MachineData, u.regs = t.regs → u.df = t.df → u.dmem = t.dmem → Runs (Link standins) u (pcAt (Link standins) 467) post) :
    Runs (Link standins) t (pcAt (Link standins) 465) post := by
  sym =>
  kstep 2
  tactic =>
  refine all_ite (fun hc => h1 ?_ _ rfl rfl rfl) (fun hc => h2 ?_ _ rfl rfl rfl)
  all_goals simp (config := { zetaDelta := true }) at hc
  all_goals exact hc

compare_word cmp467 467 469 0x1f, t (t.regs.rdx.toBitVec + 0xfffffffffffffff8#64)
compare_const cmp469 469 472 0x2f2f3a7370747468, t (t.regs.rdx.toBitVec)
compare_const cmp472 472 475 0x612e722e33732e62, t (t.regs.rdx.toBitVec + 8#64)
compare_const cmp475 475 478 0x7377616e6f7a616d, t (t.regs.rdx.toBitVec + 16#64)
compare cmp478 478 480 32 4 0x6d6f632e, t (t.regs.rdx.toBitVec + 24#64)
compare cmp480 480 482 16 2 0x6b2f, t (t.regs.rdx.toBitVec + 28#64)
store put482 482 483 t (t.regs.rdi.toBitVec + 24#64), (1#64)

/-! ### `curl_easy_getinfo` -/

theorem get495 (t : MachineData) (post : MachineState → Prop) (v : BitVec 64) (R : Mem 64 → Prop) (hm : t.dmem =⋆ Word v t.regs.rdi.toBitVec ⋆ R)
    (h : ∀ u : MachineData, u.regs = { t.regs with rax := ⟨v⟩ } → u.df = t.df → u.dmem = t.dmem → Runs (Link standins) u (pcAt (Link standins) 486) post) :
    Runs (Link standins) t (pcAt (Link standins) 485) post := by
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }); exact hm
  case h_len => exact Int.toBytes_length 8 _
  kstep 0
  tactic => exact h _ (by simp [rt]) rfl rfl

store put486 486 487 t (t.regs.rdx.toBitVec), (t.regs.rax.toBitVec)

/-! ### `curl_easy_perform` -/

set_rax set489 489 490 (1#64)
compare_word cmp490 490 492 1, t (t.regs.rdi.toBitVec + 24#64)
compare_word cmp492 492 494 1, t (t.regs.rdi.toBitVec + 8#64)

theorem get504 (t : MachineData) (post : MachineState → Prop) (v : BitVec 64) (R : Mem 64 → Prop) (hm : t.dmem =⋆ Word v (t.regs.rdi.toBitVec + 16#64) ⋆ R)
    (h : ∀ u : MachineData, u.regs = { t.regs with rcx := ⟨v⟩ } → u.df = t.df → u.dmem = t.dmem → Runs (Link standins) u (pcAt (Link standins) 495) post) :
    Runs (Link standins) t (pcAt (Link standins) 494) post := by
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }); exact hm
  case h_len => exact Int.toBytes_length 8 _
  kstep 0
  tactic => exact h _ (by simp [rt]) rfl rfl

compare_word cmp495 495 497 8, t (t.regs.rcx.toBitVec + 8#64)

theorem get507 (t : MachineData) (post : MachineState → Prop) (v : BitVec 64) (R : Mem 64 → Prop) (hm : t.dmem =⋆ Word v t.regs.rcx.toBitVec ⋆ R)
    (h : ∀ u : MachineData, u.regs = { t.regs with rdx := ⟨v⟩, rax := ⟨0x2133732d6e61656c⟩ } → u.df = t.df → u.dmem = t.dmem → Runs (Link standins) u (pcAt (Link standins) 499) post) :
    Runs (Link standins) t (pcAt (Link standins) 497) post := by
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }); exact hm
  case h_len => exact Int.toBytes_length 8 _
  kstep 1
  tactic => exact h _ (by simp (config := { zetaDelta := true }) [rt]) rfl rfl

store put499 499 500 t (t.regs.rdx.toBitVec), (t.regs.rax.toBitVec)
store put500 500 501 t (t.regs.rcx.toBitVec + 16#64), (8#64)
store put501 501 502 t (t.regs.rdi.toBitVec), (0xce#64)
set_rax set502 502 503 (0#64)

/-! ### `curl_slist_append` -/

theorem cmp505 (t : MachineData) (post : MachineState → Prop)
    (h1 : t.regs.rdi.toBitVec = 0#64 → ∀ u : MachineData, u.regs = { t.regs with rax := ⟨0⟩ } → u.df = t.df → u.dmem = t.dmem → Runs (Link standins) u (pcAt (Link standins) 508) post)
    (h2 : t.regs.rdi.toBitVec ≠ 0#64 → ∀ u : MachineData, u.regs = { t.regs with rax := ⟨0⟩ } → u.df = t.df → u.dmem = t.dmem → Runs (Link standins) u (pcAt (Link standins) 412) post) :
    Runs (Link standins) t (pcAt (Link standins) 505) post := by
  sym =>
  kstep 3
  tactic =>
  refine all_ite (fun hc => h2 ?_ _ (by simp (config := { zetaDelta := true })) rfl rfl) (fun hc => h1 ?_ _ (by simp (config := { zetaDelta := true })) rfl rfl)
  all_goals simp (config := { zetaDelta := true }) at hc
  all_goals exact hc

compare cmp508 508 510 8 1 82, t (t.regs.rsi.toBitVec)
compare cmp510 510 512 8 1 97, t (t.regs.rsi.toBitVec + 1#64)
compare cmp512 512 514 8 1 110, t (t.regs.rsi.toBitVec + 2#64)
compare cmp514 514 516 8 1 103, t (t.regs.rsi.toBitVec + 3#64)
compare cmp516 516 518 8 1 101, t (t.regs.rsi.toBitVec + 4#64)
compare cmp518 518 520 8 1 58, t (t.regs.rsi.toBitVec + 5#64)
compare cmp520 520 522 8 1 32, t (t.regs.rsi.toBitVec + 6#64)
compare cmp522 522 524 8 1 98, t (t.regs.rsi.toBitVec + 7#64)
compare cmp524 524 526 8 1 121, t (t.regs.rsi.toBitVec + 8#64)
compare cmp526 526 528 8 1 116, t (t.regs.rsi.toBitVec + 9#64)
compare cmp528 528 530 8 1 101, t (t.regs.rsi.toBitVec + 10#64)
compare cmp530 530 532 8 1 115, t (t.regs.rsi.toBitVec + 11#64)
compare cmp532 532 534 8 1 61, t (t.regs.rsi.toBitVec + 12#64)
compare cmp534 534 536 8 1 48, t (t.regs.rsi.toBitVec + 13#64)
compare cmp536 536 538 8 1 45, t (t.regs.rsi.toBitVec + 14#64)
compare cmp538 538 540 8 1 55, t (t.regs.rsi.toBitVec + 15#64)
compare cmp540 540 542 8 1 0, t (t.regs.rsi.toBitVec + 16#64)
set_rax set542 542 543 (1#64)

end

end LeanS3Kraken.Refinement
