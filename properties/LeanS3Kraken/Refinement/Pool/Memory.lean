module

/-
Taking a handle out of the pool in memory and putting it back.
-/
import all Kraken.Separation
import Kraken.SeparationTactics
import Kraken.Tactics
import Kraken.X64.Parser
import Kraken.X64.Sep
import Std.Tactic.BVDecide
public import LeanS3Kraken.Refinement.Pool.Contracts

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Parser Kraken.X64.Stack Kraken.X64.SysV Std.ExtHashMap

@[expose] public section

namespace LeanS3Kraken.Refinement

open LeanS3Kraken.Spec LeanS3Kraken.Implementation LeanS3Kraken.Assumptions

/-- The part of `Table` that says the pool is `p` with `n` entries of these bytes. -/
def Entries (w : World) (p : BitVec 64) (bs : List UInt8) (n : Nat) : Mem 64 → Prop :=
  Eq (bs.At p) ⋆ (Owned (264 * (8 - n)) (p + .ofNat 64 (264 * n)) ⋆
    (Half (.ofNat 32 n) (p + 0x840#64) ⋆ (Owned 4 (p + 0x844#64) ⋆ w.Alloc p 0x848)))

theorem table_some {w : World} {p : BitVec 64} (hp : p ≠ 0#64) (ss : List Slot) :
    Table w p ss = Entries w p (ss.flatMap slotBytes) ss.length := by
  rw [Table, ite_eq_right hp]; rfl

theorem table_none (w : World) : Table w 0#64 [] = emp := by
  rw [Table, ite_eq_left rfl]; funext m; simp only [true_and]

theorem bytes_length : ∀ {ss : List Slot}, (∀ s ∈ ss, GoodSlot s) → (ss.flatMap slotBytes).length = 264 * ss.length
  | [], _ => rfl
  | s :: ss, h => by
    have h1 := (h s (List.mem_cons_self ..)).1
    have h2 := bytes_length (ss := ss) fun x hx => h x (List.mem_cons_of_mem _ hx)
    rw [List.flatMap_cons, List.length_append, h2, slotBytes, List.length_append, h1, Int.toBytes_length, List.length_cons]; omega

theorem idles_split (T : PoolParts) (s : Slot) : ∀ a b : List Slot, Idles T (a ++ s :: b) = Idle T s.2 ⋆ Idles T (a ++ b)
  | [], _ => rfl
  | x :: a, b => by
    show Idle T x.2 ⋆ Idles T (a ++ s :: b) = _ ⋆ (Idle T x.2 ⋆ Idles T (a ++ b))
    rw [idles_split T s a b]; ac_rfl

/-- One entry: its host and its handle, between the entries before and after. -/
theorem entry_split (a b : List Slot) (s : Slot) (ha : ∀ x ∈ a, GoodSlot x) (hs : GoodSlot s) (hl : (a ++ s :: b).length ≤ 8)
    (hb : ∀ x ∈ b, GoodSlot x) (p : BitVec 64) :
    Eq (((a ++ s :: b).flatMap slotBytes).At p) = Eq ((a.flatMap slotBytes).At p) ⋆ (Eq (s.1.At (p + .ofNat 64 (264 * a.length))) ⋆
      (Word s.2 (p + .ofNat 64 (264 * a.length) + 0x100#64) ⋆ Eq ((b.flatMap slotBytes).At (p + .ofNat 64 (264 * a.length) + 0x100#64 + 8#64)))) := by
  have la := bytes_length ha
  have lb := bytes_length hb
  rw [List.length_append, List.length_cons] at hl
  have l8 : (Int.toBytes 8 s.2.toInt).length = 8 := Int.toBytes_length 8 _
  rw [List.flatMap_append, List.flatMap_cons, slotBytes, List.append_assoc]
  rw [Mem.At_append_sep _ _ _ (by simp only [List.length_append, la, lb, hs.1, l8]; omega), la,
    Mem.At_append_sep s.1 _ _ (by simp only [List.length_append, lb, hs.1, l8]; omega), hs.1,
    Mem.At_append_sep _ _ _ (by simp only [lb, l8]; omega), l8]

set_option maxRecDepth 20000 in
/-- `calloc` gives a pool with no entries. -/
theorem empty_pool (w : World) (p : BitVec 64) {m : Mem 64}
    (h : (Eq ((List.replicate 0x848 (0 : UInt8)).At p) ⋆ w.Alloc p 0x848) m) : Entries w p [] 0 m := by
  have e : List.replicate 0x848 (0 : UInt8) = List.replicate 0x840 0 ++ (Int.toBytes 4 (BitVec.ofNat 32 0).toInt ++ List.replicate 4 0) := by
    rw [show Int.toBytes 4 (BitVec.ofNat 32 0).toInt = List.replicate 4 (0 : UInt8) from by decide, List.replicate_append_replicate, List.replicate_append_replicate]
  have l4 : (Int.toBytes 4 (BitVec.ofNat 32 0).toInt).length = 4 := Int.toBytes_length 4 _
  rw [e, Mem.At_append_sep _ _ _ (by simp only [List.length_append, List.length_replicate, l4]; omega), List.length_replicate,
    Mem.At_append_sep _ _ _ (by simp only [List.length_replicate, l4]; omega), l4,
    show p + BitVec.ofNat 64 0x840 + BitVec.ofNat 64 4 = p + 0x844#64 from by bv_omega] at h
  have h1 := Owned.intro (n := 0x840) (mem_perm (Q := Eq ((List.replicate 0x840 (0 : UInt8)).At p) ⋆ (Eq ((Int.toBytes 4 (0#32).toInt).At (p + 0x840#64)) ⋆ (Eq ((List.replicate 4 (0 : UInt8)).At (p + 0x844#64)) ⋆ w.Alloc p 0x848))) h (by ac_rfl)) List.length_replicate
  have h2 := Owned.intro (n := 4) (mem_perm (Q := Eq ((List.replicate 4 (0 : UInt8)).At (p + 0x844#64)) ⋆ (Owned 0x840 p ⋆ (Eq ((Int.toBytes 4 (0#32).toInt).At (p + 0x840#64)) ⋆ w.Alloc p 0x848))) h1 (by ac_rfl)) List.length_replicate
  rw [Entries, show Eq (([] : List UInt8).At p) = emp from by rw [← Owned.zero p]; funext m; simp [Owned, List.length_eq_zero_iff], emp_sep, show p + BitVec.ofNat 64 (264 * 0) = p from BitVec.add_zero _]
  refine mem_perm h2 ?_
  show _ = Owned 0x840 p ⋆ (Eq ((Int.toBytes 4 (0#32).toInt).At (p + 0x840#64)) ⋆ (Owned 4 (p + 0x844#64) ⋆ w.Alloc p 0x848))
  ac_rfl

theorem owned_slot (q : BitVec 64) : Owned 264 q = Owned 255 q ⋆ (Owned 1 (q + 0xff#64) ⋆ Owned 8 (q + 0x100#64)) := by
  rw [show 264 = 255 + (1 + 8) from rfl, Owned.split 255 _ _ (by omega), Owned.split 1 _ _ (by omega),
    show q + BitVec.ofNat 64 255 + BitVec.ofNat 64 1 = q + 0x100#64 from by bv_omega]

/-- Room for one more entry. -/
theorem entries_room (w : World) (p : BitVec 64) (bs : List UInt8) (n : Nat) (hn : n < 8) :
    Entries w p bs n = Half (.ofNat 32 n) (p + 0x840#64) ⋆ (Owned 255 (p + .ofNat 64 (264 * n)) ⋆ (Owned 1 (p + .ofNat 64 (264 * n) + 0xff#64) ⋆
      (Owned 8 (p + .ofNat 64 (264 * n) + 0x100#64) ⋆ (Eq (bs.At p) ⋆ (Owned (264 * (8 - (n + 1))) (p + .ofNat 64 (264 * (n + 1))) ⋆
      (Owned 4 (p + 0x844#64) ⋆ w.Alloc p 0x848)))))) := by
  rw [Entries, show 264 * (8 - n) = 264 + 264 * (8 - (n + 1)) from by omega, Owned.split 264 _ _ (by omega), owned_slot,
    show p + BitVec.ofNat 64 (264 * n) + BitVec.ofNat 64 264 = p + BitVec.ofNat 64 (264 * (n + 1)) from by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]]
  ac_rfl

/-- What the code writes for a new entry is an entry. -/
theorem new_slot (q h : BitVec 64) (hh : h ≠ 0#64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : m =⋆ Owned 255 q ⋆ (Eq ((Int.toBytes 1 (0#8).toInt).At (q + 0xff#64)) ⋆ (Word h (q + 0x100#64) ⋆ R))) :
    ∃ s : Slot, GoodSlot s ∧ s.2 = h ∧ (m =⋆ Eq ((slotBytes s).At q) ⋆ R) := by
  obtain ⟨bs, hl, hm⟩ := Owned.elim hm
  have e1 : Int.toBytes 1 (0#8).toInt = [(0 : UInt8)] := by decide
  refine ⟨(bs ++ [0], h), ⟨by rw [List.length_append, hl]; rfl, by simp, hh⟩, rfl, ?_⟩
  have l8 : (Int.toBytes 8 h.toInt).length = 8 := Int.toBytes_length 8 _
  rw [slotBytes, List.append_assoc, Mem.At_append_sep _ _ _ (by simp only [List.length_append, hl, l8, List.length_singleton]; omega), hl,
    Mem.At_append_sep _ _ _ (by simp only [l8, List.length_singleton]; omega), List.length_singleton,
    show q + BitVec.ofNat 64 255 + BitVec.ofNat 64 1 = q + 0x100#64 from by bv_omega]
  rw [e1] at hm
  refine mem_perm hm ?_
  show _ = (Eq (bs.At q) ⋆ (Eq (([0] : List UInt8).At (q + 0xff#64)) ⋆ Word h (q + 0x100#64))) ⋆ R
  ac_rfl

theorem first_slot (s : Slot) (b : List Slot) (hs : GoodSlot s) (hb : ∀ x ∈ b, GoodSlot x) (hl : b.length ≤ 7) (p : BitVec 64) :
    Eq (((s :: b).flatMap slotBytes).At p) = Eq (s.1.At p) ⋆ (Word s.2 (p + 0x100#64) ⋆ Eq ((b.flatMap slotBytes).At (p + 0x100#64 + 8#64))) := by
  have lb := bytes_length hb
  have l8 : (Int.toBytes 8 s.2.toInt).length = 8 := Int.toBytes_length 8 _
  rw [List.flatMap_cons, slotBytes, List.append_assoc,
    Mem.At_append_sep s.1 _ _ (by simp only [List.length_append, lb, hs.1, l8]; omega), hs.1,
    Mem.At_append_sep _ _ _ (by simp only [lb, l8]; omega), l8]

/-- Room for the last entry, after the first one is gone. -/
theorem moved (s : Slot) (b : List Slot) (hs : GoodSlot s) (hb : ∀ x ∈ b, GoodSlot x) (hl : b.length = 7) (tail : List UInt8)
    (ht : tail.length = 0x108) (p : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : m =⋆ Eq ((((s :: b).flatMap slotBytes).drop 0x108 ++ tail).At p) ⋆ R) :
    m =⋆ Eq ((b.flatMap slotBytes).At p) ⋆ (Owned 255 (p + 0x738#64) ⋆ (Owned 1 (p + 0x837#64) ⋆ (Owned 8 (p + 0x838#64) ⋆ R))) := by
  have lb := bytes_length hb
  have ls : (slotBytes s).length = 0x108 := by rw [slotBytes, List.length_append, hs.1, Int.toBytes_length]
  rw [List.flatMap_cons, List.drop_left' ls, Mem.At_append_sep _ _ _ (by rw [lb, ht, hl]; omega), lb, hl] at hm
  have h1 := Owned.intro (n := 264) (mem_perm (Q := Eq (tail.At (p + BitVec.ofNat 64 (264 * 7))) ⋆ (Eq ((b.flatMap slotBytes).At p) ⋆ R)) hm (by ac_rfl)) ht
  rw [owned_slot, show p + BitVec.ofNat 64 (264 * 7) = p + 0x738#64 from rfl, show p + 0x738#64 + 0xff#64 = p + 0x837#64 from by bv_omega,
    show p + 0x738#64 + 0x100#64 = p + 0x838#64 from by bv_omega] at h1
  exact mem_perm h1 (by ac_rfl)

theorem entries_add (p : BitVec 64) (ss : List Slot) (s : Slot) (hs : GoodSlot s) (hss : ∀ x ∈ ss, GoodSlot x) (hl : ss.length ≤ 8) :
    Eq ((ss.flatMap slotBytes).At p) ⋆ Eq ((slotBytes s).At (p + .ofNat 64 (264 * ss.length))) = Eq (((ss ++ [s]).flatMap slotBytes).At p) := by
  have l8 : (Int.toBytes 8 s.2.toInt).length = 8 := Int.toBytes_length 8 _
  rw [List.flatMap_append, List.flatMap_singleton, Mem.At_append_sep _ _ _ (by rw [bytes_length hss, slotBytes, List.length_append, hs.1, l8]; omega), bytes_length hss]

/-- The pool's memory is a pool. If the thread's value was not set, the table is lost. -/
theorem pool_of (w : World) (T : PoolParts) (k : BitVec 32) (v p : BitVec 64) (ss : List Slot) (hv : v = p ∨ v = 0#64) (hp : p ≠ 0#64)
    (hl : ss.length ≤ 8) (hg : ∀ s ∈ ss, GoodSlot s) {m : Mem 64}
    (h : (Keyed T k ⋆ (T.Key k v ⋆ (Entries w p (ss.flatMap slotBytes) ss.length ⋆ (Idles T ss ⋆ Lost)))) m) : PoolMem w T m := by
  rcases hv with rfl | rfl
  · exact .inr <| .inr ⟨k, v, ss, hl, hg, by rw [PoolAt, table_some hp]; exact h⟩
  · refine .inr <| .inr ⟨k, 0#64, [], by decide, by simp, ?_⟩
    rw [PoolAt, table_none, emp_sep, show Idles T [] = emp from rfl, emp_sep]
    exact sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun _ _ => trivial) h) h

/-- Lending the handle of an entry. -/
theorem lend (w : World) (T : PoolParts) (k : BitVec 32) (v p : BitVec 64) (a b : List Slot) (s : Slot) (hv : v = p ∨ v = 0#64) (hp : p ≠ 0#64)
    (hl : (a ++ s :: b).length ≤ 8) (hg : ∀ x ∈ a ++ s :: b, GoodSlot x) (status : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ T.Curl s.2 {} status ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Entries w p ((a ++ s :: b).flatMap slotBytes) (a ++ s :: b).length ⋆
      (Idles T (a ++ b) ⋆ (Lost ⋆ R)))))) : m =⋆ LentMem w T s.2 {} status ⋆ R := by
  have h1 := mem_perm (Q := (T.Curl s.2 {} status ⋆ (Keyed T k ⋆ (T.Key k v ⋆ (Entries w p ((a ++ s :: b).flatMap slotBytes) (a ++ s :: b).length ⋆
      (Idles T (a ++ b) ⋆ Lost))))) ⋆ R) h (by ac_rfl)
  refine sep_mono (fun m hx => .inr ⟨(hg s (by simp)).2.2, _, ?_, hx⟩) (fun _ h => h) h1
  intro m hy
  refine pool_of w T k v p (a ++ s :: b) hv hp hl hg ?_
  rw [idles_split]
  exact mem_perm hy (by ac_rfl)

/-- Without a table there is nowhere to keep the handle: it is lost when it is given back. -/
theorem lend_loose (w : World) (T : PoolParts) (k : BitVec 32) (h status : BitVec 64) (hh : h ≠ 0#64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : m =⋆ T.Curl h {} status ⋆ (Keyed T k ⋆ (T.Key k 0#64 ⋆ (Lost ⋆ R)))) : m =⋆ LentMem w T h {} status ⋆ R := by
  refine sep_mono (fun m hx => .inr ⟨hh, Keyed T k ⋆ (T.Key k 0#64 ⋆ Lost), ?_, hx⟩) (fun _ h => h)
    (mem_perm (Q := (T.Curl h {} status ⋆ (Keyed T k ⋆ (T.Key k 0#64 ⋆ Lost))) ⋆ R) hm (by ac_rfl))
  intro m hy
  refine .inr <| .inr ⟨k, 0#64, [], by decide, by simp, ?_⟩
  rw [PoolAt, table_none, emp_sep, show Idles T [] = emp from rfl, emp_sep]
  have hz := mem_perm (Q := Keyed T k ⋆ (T.Key k 0#64 ⋆ (Lost ⋆ Idle T h))) hy (by ac_rfl)
  exact sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun _ _ => trivial) h) hz

theorem lend_null (w : World) (T : PoolParts) {R : Mem 64 → Prop} {m : Mem 64} (hf : w.Fails) (h : m =⋆ PoolMem w T ⋆ R) : m =⋆ LentMem w T 0#64 {} 0#64 ⋆ R :=
  sep_mono (fun _ hx => .inl ⟨rfl, hf, hx⟩) (fun _ h => h) h

/-- A null handle means that something failed. -/
theorem lent_fails {w : World} {T : PoolParts} {h status : BitVec 64} {o : CurlOpts} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : m =⋆ LentMem w T h o status ⋆ R) (h0 : h = 0#64) : w.Fails := by
  obtain ⟨_, _, _, _, ⟨_, hf, _⟩ | ⟨hn, _⟩, _⟩ := hm
  · exact hf
  · exact absurd h0 hn

theorem pool_none (w : World) (T : PoolParts) (k : BitVec 32) {m : Mem 64} (h : (Keyed T k ⋆ (T.Key k 0#64 ⋆ Lost)) m) : PoolMem w T m := by
  refine .inr <| .inr ⟨k, 0#64, [], by decide, by simp, ?_⟩
  rw [PoolAt, table_none, emp_sep, show Idles T [] = emp from rfl, emp_sep]
  exact h

theorem idle_out {T : PoolParts} {h : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64} (hm : m =⋆ Idle T h ⋆ R) :
    ∃ o status, m =⋆ T.Curl h o status ⋆ R := by
  obtain ⟨x, y, hu, hd, ⟨o, st, hx⟩, hy⟩ := hm
  exact ⟨o, st, x, y, hu, hd, hx, hy⟩

/-- Before the setup, after one that failed, or after one that worked. -/
theorem pool_out {w : World} {T : PoolParts} {R : Mem 64 → Prop} {m : Mem 64} (hm : m =⋆ PoolMem w T ⋆ R) :
    (m =⋆ Unset T ⋆ R) ∨ (w.Fails ∧ (m =⋆ Keyless T ⋆ R)) ∨ ∃ k p ss, ss.length ≤ 8 ∧ (∀ s ∈ ss, GoodSlot s) ∧ (m =⋆ PoolAt w T k p ss ⋆ R) := by
  obtain ⟨x, y, hu, hd, hx, hy⟩ := hm
  rcases hx with hx | ⟨hf, hx⟩ | ⟨k, p, ss, h1, h2, hx⟩
  · exact .inl ⟨x, y, hu, hd, hx, hy⟩
  · exact .inr <| .inl ⟨hf, x, y, hu, hd, hx, hy⟩
  · exact .inr <| .inr ⟨k, p, ss, h1, h2, x, y, hu, hd, hx, hy⟩

end LeanS3Kraken.Refinement
