module

/-
The assumptions of `readRange_compiled_exact` can all hold at once, for a call that succeeds.
The stand-ins in `Standins.lean` meet every contract in `Callees` (`standins_callees`), and
`exMachine` is a state from which `readRange` can be called (`readRange_applies`). That this
call succeeds is not proved but run, on every build: see `ExampleRun.lean`.
-/
import Kraken.SeparationTactics
import Kraken.Tactics
import Kraken.X64.Parser
import Kraken.X64.Sep
import Std.Tactic.BVDecide
public import LeanS3Kraken.Refinement.ReadRange.StandinCallees

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Parser Kraken.X64.Stack Kraken.X64.SysV Std.ExtHashMap

@[expose] public section

namespace LeanS3Kraken.Refinement

open LeanS3Kraken.Spec LeanS3Kraken.Implementation LeanS3Kraken.Assumptions

set_option maxRecDepth 8000


/-! ### A state to call it from -/

/-- Every instruction takes one byte, and the code sits where its hex digits are in `cells`. -/
def exLayout : WellFormedLayout (readRangeAsm ++ Link standins) where
  start := 1024151
  instrSize _ := 1
  instrSize_pos := by simp
  alignSize _ := 0
  no_overflow := by decide +kernel
  unique_labels := by decide +kernel

/-- `v` in memory. -/
def cell (v : BitVec 64) : List UInt8 := Int.toBytes 8 v.toInt

/-- Room for the stack. -/
@[irreducible] def exStack : List UInt8 := List.replicate 8928 0

theorem exStack_length : exStack.length = 8928 := by unfold exStack; exact List.length_replicate

/-- The free blocks. -/
@[irreducible] def exBlocks : List UInt8 := List.replicate 512 0

theorem exBlocks_length : exBlocks.length = 512 := by unfold exBlocks; exact List.length_replicate

/-- Memory from `0x100008` on, in order: the `JNIEnv` and the JNI table around the buffer, the
    hex digits, the stack, the return address, the last two arguments, the allocator, and the
    curl handle. -/
def cells (ce ga gc : BitVec 64) : List (List UInt8) :=
  [cell 0xff8f8#64, cell 0#64, cell ce, List.replicate 8 0, cell ga, cell gc, hexDigits,
   exStack, cell 0#64, cell 0x72#64, cell 0#64, cell 0x102380#64, List.replicate 56 0, exBlocks,
   cell 0#64, cell 0#64, cell 0#64, cell 0#64]

/-- The pieces of `cells` one after the other. -/
def Row : List (List UInt8) → BitVec 64 → Mem 64 → Prop
  | [], _ => emp
  | x :: xs, a => Eq (x.At a) ⋆ Row xs (a + .ofNat 64 x.length)

theorem row_flatten : ∀ (xs : List (List UInt8)) (a : BitVec 64), xs.flatten.length ≤ 2 ^ 64 → Eq (xs.flatten.At a) = Row xs a
  | [], a, _ => nil_at a
  | x :: xs, a, h => by
    rw [List.flatten_cons, List.length_append] at h
    rw [List.flatten_cons, Mem.At_append_sep _ _ _ h, Row, row_flatten xs _ (by omega)]

theorem cell_length (v : BitVec 64) : (cell v).length = 8 := Int.toBytes_length 8 _

theorem word_cell {v a b : BitVec 64} (h : a = b) : Word v a = Eq ((cell v).At b) := by subst h; rfl

theorem owned_cell {v a b : BitVec 64} (h : a = b) {m : Mem 64} (hm : Eq ((cell v).At b) m) : Owned 8 a m := by
  subst h; exact ⟨_, cell_length v, hm⟩

/-- The registers for `readRange("b", "k", 0, buffer of 8 bytes, "r", null)`. -/
def exRegs : Reg64s :=
  { rdi := ⟨0x100008#64⟩, rdx := ⟨0x62#64⟩, rcx := ⟨0x6b#64⟩, r8 := ⟨0#64⟩, r9 := ⟨0x100020#64⟩, rsp := ⟨0x102328#64⟩ }

/-- The machine when the JVM makes this call. -/
def exMachine : MachineData :=
  letI := exLayout
  { regs := exRegs, dmem := (cells standinWorld.checkException standinWorld.getAddress standinWorld.getCapacity).flatten.At 0x100008#64 }

theorem reorder (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 X16 X17 : Mem 64 → Prop) :
    X0 ⋆ (X1 ⋆ (X2 ⋆ (X3 ⋆ (X4 ⋆ (X5 ⋆ (X6 ⋆ (X7 ⋆ (X8 ⋆ (X9 ⋆ (X10 ⋆ (X11 ⋆ (X12 ⋆ (X13 ⋆ (X14 ⋆ (X15 ⋆ (X16 ⋆ (X17 ⋆ emp))))))))))))))))) =
    X12 ⋆ ((X14 ⋆ (X15 ⋆ (X16 ⋆ X17))) ⋆ ((X11 ⋆ X13) ⋆ (X8 ⋆ (X7 ⋆ ((X0 ⋆ (X2 ⋆ (X4 ⋆ (X5 ⋆ X1)))) ⋆ (X3 ⋆ (X9 ⋆ (X10 ⋆ X6)))))))) := by
  rw [sep_emp]; ac_rfl

theorem reorder' (T P A C K J D A1 A2 H : Mem 64 → Prop) :
    T ⋆ (P ⋆ (A ⋆ (C ⋆ (K ⋆ (J ⋆ (D ⋆ (A1 ⋆ (A2 ⋆ H)))))))) = C ⋆ (K ⋆ ((J ⋆ (P ⋆ (D ⋆ (A1 ⋆ A2)))) ⋆ (H ⋆ (A ⋆ T)))) := by
  ac_rfl

/-- `cells` as the theorem wants its memory split up. -/
theorem cells_split [WellFormedLayout (readRangeAsm ++ Link standins)] (hx : (pcAt (Link standins) 254).toBitVec + 0x5eb2#64 = 0x100038#64) {m : Mem 64}
    (hm : (cells standinWorld.checkException standinWorld.getAddress standinWorld.getCapacity).flatten.At 0x100008#64 = m) :
    m =⋆ RetCell 0 0x102328#64 ⋆ (Reserve (16 + 0x22d0) 0x102328#64 ⋆
      ((Jvm standinWorld 0x100008#64 false ⋆ (standinWorld.Pool ⋆ (Eq ((List.replicate 8 0).At 0x100020#64) ⋆
          (Word 0x72#64 (0x102328#64 + 8#64) ⋆ Word 0#64 (0x102328#64 + 16#64))))) ⋆ (standinWorld.lib ⋆ emp))) := by
  have n16 : hexDigits.length = 16 := by decide
  have hrow := congrFun (row_flatten (cells standinWorld.checkException standinWorld.getAddress standinWorld.getCapacity) 0x100008#64
    (by simp only [cells, List.flatten_cons, List.flatten_nil, List.length_append (as := cell _), List.length_append (as := List.replicate _ _), List.length_append (as := hexDigits), List.length_append (as := exStack), List.length_append (as := exBlocks), cell_length, exStack_length, exBlocks_length, List.length_replicate, n16, List.length_nil]; decide)) m
  replace hm := hrow.mp hm
  simp only [cells, Row, cell_length, exStack_length, exBlocks_length, List.length_replicate, n16, BitVec.reduceAdd] at hm
  rw [← hx] at hm
  have j1 : Jvm standinWorld 0x100008#64 false = Eq ((cell 0xff8f8#64).At 0x100008#64) ⋆ (Eq ((cell standinWorld.checkException).At 0x100018#64) ⋆
      (Eq ((cell standinWorld.getAddress).At 0x100028#64) ⋆ (Eq ((cell standinWorld.getCapacity).At 0x100030#64) ⋆ Eq ((cell 0#64).At 0x100010#64)))) := by
    rw [Jvm, word_cell (b := 0x100008#64) rfl, word_cell (a := standinWorld.jniTable + 0x720#64) (b := 0x100018#64) (show 0xff8f8#64 + 0x720#64 = _ by decide),
      word_cell (a := standinWorld.jniTable + 0x730#64) (b := 0x100028#64) (show 0xff8f8#64 + 0x730#64 = _ by decide),
      word_cell (a := standinWorld.jniTable + 0x738#64) (b := 0x100030#64) (show 0xff8f8#64 + 0x738#64 = _ by decide),
      show standinWorld.JvmState 0x100008#64 false = Eq ((cell 0#64).At 0x100010#64) from word_cell (by decide)]
    rfl
  have k1 : RetCell 0 0x102328#64 = Eq ((cell 0#64).At 0x102328#64) := rfl
  have base : (0x102328#64 : BitVec 64) - .ofNat 64 (16 + 0x22d0) = 0x100048#64 := by decide
  have v1 : Reserve (16 + 0x22d0) 0x102328#64 = Owned 8928 0x100048#64 := congrArg (Owned 8928) base
  have o0 := mem_perm hm (reorder ..)
  have o1 := sep_mono (P' := fun _ => True) (fun _ _ => trivial) (fun _ h => sep_mono (P' := standinWorld.Pool)
    (fun _ => sep_mono (fun _ => owned_cell rfl) (fun _ => sep_mono (fun _ => owned_cell (by decide)) (fun _ => sep_mono (fun _ => owned_cell (by decide)) (fun _ => owned_cell (by decide)))))
    (fun _ h => sep_mono (P' := Arena) (fun _ h => ⟨8, by decide, sep_mono (fun _ h => h) (fun _ h => ⟨exBlocks, exBlocks_length, h⟩) h⟩)
      (fun _ h => sep_mono (fun _ h => h) (fun _ h => sep_mono (P' := Owned 8928 0x100048#64) (fun _ h => ⟨exStack, exStack_length, h⟩) (fun _ h => h) h) h) h) h) o0
  rw [j1, k1, v1, lib_eq, sep_emp, word_cell (a := 0x102328#64 + 8#64) (b := 0x102330#64) (by decide), word_cell (a := 0x102328#64 + 16#64) (b := 0x102338#64) (by decide)]
  exact mem_perm o1 (reorder' ..)

theorem exState_object : exState.objects (ascii "b") (ascii "k") = some exObject := by simp [exState]

/-- **`readRange_compiled_exact` applies to an actual call**: all its hypotheses hold for the
    stand-ins, for an S3 that has the eight-byte object `k` in the bucket `b`, and for this
    state. So the call returns, and if no exception is then pending the buffer holds the
    object and the result is 8. `ExampleRun.lean` runs the call: no exception is pending. -/
theorem readRange_applies : letI := exLayout
    Runs (Link standins) exMachine (entry (Link standins) "readRangeNative") fun s => s.pc = 0 ∧
      ∃ (thrown : Bool) (data : List UInt8), (thrown = false → data = exObject ∧ (s.data.regs.rax.toBitVec.setWidth 32).toInt = 8) ∧
        (s.data.dmem =⋆ Jvm standinWorld 0x100008#64 thrown ⋆ (Eq (data.At 0x100020#64) ⋆ (fun _ => True))) := by
  letI l := exLayout
  obtain ⟨m, hm⟩ : ∃ m, m = (cells standinWorld.checkException standinWorld.getAddress standinWorld.getCapacity).flatten.At 0x100008#64 := ⟨_, rfl⟩
  rw [show exMachine = { regs := exRegs, dmem := m } from by rw [hm]; rfl]
  replace hm := cells_split (by decide +kernel) hm.symm
  have key := readRange_compiled_exact standins standinWorld (d := 16) (by decide) (by decide) (refServe_contract (ascii "r")) exState
    (standins_callees 16) (ascii "b") (ascii "k") none 0 (List.replicate 8 0) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inl rfl) (by decide)
    (by rw [List.length_replicate]; decide) (by rw [List.length_replicate]; decide)
    { regs := exRegs, dmem := m } 0 0x100008#64 0x62#64 0x6b#64 0x100020#64 0x72#64 0#64 0x100020#64 8#64 emp
    (show 0x10000 ≤ (0x102328#64 : BitVec 64).toNat by decide) rfl rfl rfl rfl rfl
    (.inr ⟨0x62, by decide, by decide, by decide⟩) (.inr ⟨0x6b, by decide, by decide, by decide⟩) (.inr ⟨0x72, by decide, by decide, by decide⟩) (.inl ⟨rfl, rfl⟩) ⟨rfl, rfl⟩
    (by rw [List.length_replicate]; decide) ⟨show (0x102328#64 : BitVec 64).toNat % 16 = 8 by decide, rfl, hm⟩
  refine eventually_trans _ _ _ _ key fun s h => .done _ ?_
  obtain ⟨hpc, thrown, data, hlen, hdata, -, hret⟩ := h
  refine ⟨hpc, thrown, data, fun ht => ?_, ?_⟩
  · obtain ⟨bs, hbs, ⟨rest, hrest⟩, hx⟩ := hdata ht
    have hb : bs = exObject := Option.some.inj (hbs.symm.trans exState_object)
    have h8 : exObject.length = 8 := by decide +kernel
    rw [hb, List.drop_zero, List.length_replicate, show exObject.take 8 = exObject from List.take_of_length_le (by rw [h8]; decide)] at hrest hx
    rw [hrest, List.length_append, List.length_replicate, h8] at hlen
    rw [List.length_eq_zero_iff.mp (by omega : rest.length = 0), List.append_nil] at hrest
    exact ⟨hrest, by rw [hx, h8]; rfl⟩
  · obtain ⟨-, -, -, hmem⟩ := hret
    exact mem_perm (sep_mono (P := standinWorld.Pool ⋆ (Word 0x72#64 (0x102328#64 + 8#64) ⋆ (Word 0#64 (0x102328#64 + 16#64) ⋆ (standinWorld.lib ⋆ (emp ⋆ (Owned 8 0x102328#64 ⋆ Reserve (16 + 0x22d0) 0x102328#64))))))
      (P' := fun _ => True) (fun _ _ => trivial) (fun _ h => h)
      (mem_perm (Q := (standinWorld.Pool ⋆ (Word 0x72#64 (0x102328#64 + 8#64) ⋆ (Word 0#64 (0x102328#64 + 16#64) ⋆ (standinWorld.lib ⋆ (emp ⋆ (Owned 8 0x102328#64 ⋆ Reserve (16 + 0x22d0) 0x102328#64)))))) ⋆
        (Jvm standinWorld 0x100008#64 thrown ⋆ Eq (data.At 0x100020#64))) hmem (by rw [show exRegs.rsp.toBitVec = 0x102328#64 from rfl]; ac_rfl))) (by ac_rfl)

end LeanS3Kraken.Refinement
