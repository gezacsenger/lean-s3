module

/-
Runs the compiled `readRange` in Kraken's model of the processor, from the state
`readRange_applies` is about, and checks that the call succeeds. This is a test, not a proof.
It runs on every build, and the build fails if the check does.
-/
public meta import Kraken.X64.Semantics
public meta import LeanS3Kraken.Refinement.ReadRange.Satisfiable

open Kraken (WellFormedLayout)
open Kraken.X64

public meta section

namespace LeanS3Kraken.Refinement

/-- Runs until control is back at the return address, 0, for at most `n` steps. -/
def runToReturn (e : Executable) : Nat → MachineState → Option MachineData
  | 0, _ => none
  | n + 1, s =>
    if s.pc = 0 then some s.data else
    match (Executable.step e s .done).run 0 with
    | .ok s => runToReturn e n s
    | .error _ => none

/-- `rax`, the word that says whether an exception is pending, and the buffer after the call. -/
def exResult : Option (Nat × Option (List UInt8) × Option (List UInt8)) :=
  letI := exLayout
  (runToReturn (readRangeAsm ++ Link standins).toExecutable 1000 ⟨exMachine, entry (Link standins) "readRangeNative"⟩).map fun t =>
    (t.regs.rax.toNat, Mem.loadBytes t.dmem 0x100010#64 8, Mem.loadBytes t.dmem 0x100020#64 8)

-- It returned 8, no exception is pending, and the buffer holds the object.
#guard exResult = some (8, some (cell 0#64), some exObject)

end LeanS3Kraken.Refinement
