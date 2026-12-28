module

/-
Small functions that stand in for the code `readRange` calls, for the example in
`Satisfiable.lean`, and what the instructions of the simpler ones do.
-/
import Kraken.SeparationTactics
import Kraken.Tactics
import Kraken.X64.Parser
import Kraken.X64.Sep
import Std.Tactic.BVDecide
public import LeanS3Kraken.Refinement.ReadRange

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Parser Kraken.X64.Stack Kraken.X64.SysV Std.ExtHashMap

@[expose] public section

namespace LeanS3Kraken.Refinement

open LeanS3Kraken.Spec LeanS3Kraken.Implementation LeanS3Kraken.Assumptions

/-- Stand-ins for everything `readRange` calls in libc, libcurl, the JVM and our own
    signing code. They can do one read: the eight bytes of `https://b.s3.r.amazonaws.com/k`.
    For any other request the transfer fails, and after eight blocks memory runs out. -/
def standins : Program := ⸨prog|
free:
curl_slist_free_all:
curl_easy_strerror:
  ret
get_buffer_address:
  mov %rsi, %rax
  ret
get_buffer_capacity:
  movq $0x8, %rax
  ret
sign_and_apply_headers:
  movq $0x0, %rax
  ret
strlen:
  mov -0x8(%rdi), %rax
  sub $0x1, %rax
  ret
check_exception:
  mov 0x8(%rdi), %rax
  ret
Sfail:
  movq $0x0, %rax
jthrow:
  movq $0x1, 0x8(%rdi)
  ret
snprintf:
  cmp $0x80, %rsi
  je Sterm
  movabs $0x62203a65676e6152, %rax
  mov %rax, (%rdi)
  movl $0x73657479, 0x8(%rdi)
  movb $0x3d, 0xc(%rdi)
  add $0xd, %rdi
  mov %rcx, %rax
  movq $0xa, %rcx
Snumber:
  mov %rax, %r9
Scount:
  add $0x1, %rdi
  xor %edx, %edx
  div %rcx
  test %rax, %rax
  jne Scount
  mov %r9, %rax
  mov %rdi, %r9
Sput:
  sub $0x1, %r9
  xor %edx, %edx
  div %rcx
  add $0x30, %rdx
  mov %dl, (%r9)
  test %rax, %rax
  jne Sput
  test %rsi, %rsi
  je Sterm
  movb $0x2d, (%rdi)
  add $0x1, %rdi
  mov %r8, %rax
  xor %esi, %esi
  jmp Snumber
Sterm:
build_host:
  movb $0x0, (%rdi)
  ret
jarg:
jstr:
  mov %rsi, %rax
  test %rsi, %rsi
  je Sdone
  movabs $0x102340, %rcx
  mov (%rcx), %rax
  cmp $0x102580, %rax
  je Sfail
  add $0x40, %rax
  mov %rax, (%rcx)
  sub $0x38, %rax
  movq $0x2, -0x8(%rax)
  mov %rsi, (%rax)
Sdone:
  ret
asprintf:
  cmpq $0x2, -0x8(%rdx)
  jne Sdone
  cmpw $0x62, (%rdx)
  jne Sdone
  cmpq $0x2, -0x8(%rcx)
  jne Sdone
  cmpw $0x72, (%rcx)
  jne Sdone
  cmpb $0x6b, (%r8)
  jne Sdone
  cmpb $0x0, 0x1(%r8)
  jne Sdone
  movabs $0x102340, %r10
  mov (%r10), %rax
  cmp $0x102580, %rax
  je Sdone
  add $0x40, %rax
  mov %rax, (%r10)
  sub $0x38, %rax
  movq $0x1f, -0x8(%rax)
  movabs $0x2f2f3a7370747468, %r9
  mov %r9, (%rax)
  movabs $0x612e722e33732e62, %r9
  mov %r9, 0x8(%rax)
  movabs $0x7377616e6f7a616d, %r9
  mov %r9, 0x10(%rax)
  movabs $0x6b2f6d6f632e, %r9
  mov %r9, 0x18(%rax)
  mov %rax, (%rdi)
  ret
curl_pool_acquire:
  movabs $0x102580, %rax
  movq $0x0, 0x8(%rax)
  movq $0x0, 0x10(%rax)
  movq $0x0, 0x18(%rax)
  ret
curl_easy_setopt:
  cmp $0x2712, %rsi
  je Surl
  cmp $0x2727, %rsi
  je Sheaders
  cmp $0x2711, %rsi
  jne Sdone
  mov %rdx, 0x10(%rdi)
  ret
Sheaders:
  mov %rdx, 0x8(%rdi)
  ret
Surl:
  movq $0x0, 0x18(%rdi)
  test %rdx, %rdx
  je Sdone
  cmpq $0x1f, -0x8(%rdx)
  jne Sdone
  movabs $0x2f2f3a7370747468, %rax
  cmp %rax, (%rdx)
  jne Sdone
  movabs $0x612e722e33732e62, %rax
  cmp %rax, 0x8(%rdx)
  jne Sdone
  movabs $0x7377616e6f7a616d, %rax
  cmp %rax, 0x10(%rdx)
  jne Sdone
  cmpl $0x6d6f632e, 0x18(%rdx)
  jne Sdone
  cmpw $0x6b2f, 0x1c(%rdx)
  jne Sdone
  movq $0x1, 0x18(%rdi)
  ret
curl_easy_getinfo:
  mov (%rdi), %rax
  mov %rax, (%rdx)
  ret
curl_easy_perform:
  movq $0x1, %rax
  cmpq $0x1, 0x18(%rdi)
  jne Sdone
  cmpq $0x1, 0x8(%rdi)
  jne Sdone
  mov 0x10(%rdi), %rcx
  cmpq $0x8, 0x8(%rcx)
  jne Sdone
  mov (%rcx), %rdx
  movabs $0x2133732d6e61656c, %rax
  mov %rax, (%rdx)
  movq $0x8, 0x10(%rcx)
  movq $0xce, (%rdi)
  movq $0x0, %rax
  ret
curl_slist_append:
  movq $0x0, %rax
  test %rdi, %rdi
  jne Sdone
  cmpb $0x52, (%rsi)
  jne Sdone
  cmpb $0x61, 0x1(%rsi)
  jne Sdone
  cmpb $0x6e, 0x2(%rsi)
  jne Sdone
  cmpb $0x67, 0x3(%rsi)
  jne Sdone
  cmpb $0x65, 0x4(%rsi)
  jne Sdone
  cmpb $0x3a, 0x5(%rsi)
  jne Sdone
  cmpb $0x20, 0x6(%rsi)
  jne Sdone
  cmpb $0x62, 0x7(%rsi)
  jne Sdone
  cmpb $0x79, 0x8(%rsi)
  jne Sdone
  cmpb $0x74, 0x9(%rsi)
  jne Sdone
  cmpb $0x65, 0xa(%rsi)
  jne Sdone
  cmpb $0x73, 0xb(%rsi)
  jne Sdone
  cmpb $0x3d, 0xc(%rsi)
  jne Sdone
  cmpb $0x30, 0xd(%rsi)
  jne Sdone
  cmpb $0x2d, 0xe(%rsi)
  jne Sdone
  cmpb $0x37, 0xf(%rsi)
  jne Sdone
  cmpb $0x0, 0x10(%rsi)
  jne Sdone
  movq $0x1, %rax
  ret⸩
theorem pc_label {k : Nat} {l : Kraken.Label} [WellFormedLayout (readRangeAsm ++ Link standins)]
    (h : (readRangeAsm ++ Link standins)[k]? = some (.label l)) :
    pcAt (Link standins) (k + 1) = pcAt (Link standins) k := by
  have hs : (readRangeAsm ++ Link standins).toExecutable.program[k]? = some ⟨.label l, 0⟩ := by
    simp only [Kraken.Layout.apply, List.getElem?_mapIdx, h, Option.map_some, Kraken.Layout.size]
  exact (Kraken.Executable.addrOf_succ _ hs).trans (by simp)

theorem nil_at (a : BitVec 64) : Eq (([] : List UInt8).At a) = emp := by
  rw [← Owned.zero a]; funext m
  refine propext ⟨fun h => ⟨[], rfl, h⟩, ?_⟩
  rintro ⟨bs, hl, h⟩
  rwa [List.eq_nil_of_length_eq_zero hl] at h

theorem natToBytes_eq (n : Nat) : natToBytes n = if n < 10 then [0x30 + UInt8.ofNat n] else natToBytes (n / 10) ++ [0x30 + UInt8.ofNat (n % 10)] := by
  have e : ∀ n, natToBytes n = (Nat.toDigits 10 n).map (fun c => c.toUInt8) := fun n => by
    rw [natToBytes, ascii]; congr 1; exact Nat.toList_repr
  have d : ∀ k : Fin 10, (Nat.digitChar k.1).toUInt8 = 0x30 + UInt8.ofNat k.1 := fun k => match k with
    | ⟨0, _⟩ => congrArg Char.toUInt8 (Nat.digitChar_eq_zero.mpr rfl)
    | ⟨1, _⟩ => congrArg Char.toUInt8 (Nat.digitChar_eq_one.mpr rfl)
    | ⟨2, _⟩ => congrArg Char.toUInt8 (Nat.digitChar_eq_two.mpr rfl)
    | ⟨3, _⟩ => congrArg Char.toUInt8 (Nat.digitChar_eq_three.mpr rfl)
    | ⟨4, _⟩ => congrArg Char.toUInt8 (Nat.digitChar_eq_four.mpr rfl)
    | ⟨5, _⟩ => congrArg Char.toUInt8 (Nat.digitChar_eq_five.mpr rfl)
    | ⟨6, _⟩ => congrArg Char.toUInt8 (Nat.digitChar_eq_six.mpr rfl)
    | ⟨7, _⟩ => congrArg Char.toUInt8 (Nat.digitChar_eq_seven.mpr rfl)
    | ⟨8, _⟩ => congrArg Char.toUInt8 (Nat.digitChar_eq_eight.mpr rfl)
    | ⟨9, _⟩ => congrArg Char.toUInt8 (Nat.digitChar_eq_nine.mpr rfl)
  rw [e, Nat.toDigits_eq_ite (by decide)]
  split
  · next h => rw [List.map_singleton]; exact congrArg (fun x => [x]) (d ⟨n, h⟩)
  · rw [List.map_append, ← e, List.map_singleton]; exact congrArg (fun x => _ ++ [x]) (d ⟨n % 10, Nat.mod_lt _ (by decide)⟩)

theorem all_exec [Kraken.Labels] (p : Std.Rco Int64) (e : Unit → Effects) (post : MachineState → Prop) :
    Kraken.Effects.All post (require_exec_access p e) = Kraken.Effects.All post (e ()) := by
  rfl

theorem get_rax (s : Reg64s) : s.get (.low .rax .W64) = s.rax.toBitVec := by
  simp [Reg64s.get, Reg64s.get64, Reg.base, Reg.offset, BitVec.take, BitVec.drop, Width.bits]
theorem get_rcx (s : Reg64s) : s.get (.low .rcx .W64) = s.rcx.toBitVec := by
  simp [Reg64s.get, Reg64s.get64, Reg.base, Reg.offset, BitVec.take, BitVec.drop, Width.bits]
theorem get_rdx (s : Reg64s) : s.get (.low .rdx .W64) = s.rdx.toBitVec := by
  simp [Reg64s.get, Reg64s.get64, Reg.base, Reg.offset, BitVec.take, BitVec.drop, Width.bits]
theorem set_rax' (s : Reg64s) (v : Width.W64.type) : s.set (.low .rax .W64) v = { s with rax := ⟨v⟩ } := rfl
theorem set_rdx' (s : Reg64s) (v : Width.W64.type) : s.set (.low .rdx .W64) v = { s with rdx := ⟨v⟩ } := rfl

set_option maxRecDepth 8000 in
theorem div_effect [Kraken.Labels] (t : MachineData) (p : Std.Rco Int64) (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (post : MachineState → Prop) (hc : t.regs.rcx.toBitVec = 10#64) (hd : t.regs.rdx.toBitVec = 0#64)
    (h : ∀ status, Kraken.Effects.All post (next { t with status, regs := { t.regs with
        rax := ⟨.ofNat 64 (t.regs.rax.toBitVec.toNat / 10)⟩, rdx := ⟨.ofNat 64 (t.regs.rax.toBitVec.toNat % 10)⟩ } })) :
    Kraken.Effects.All post (Directive.interp ⸨dir| div %rcx⸩ t p next jmp) := by
  obtain ⟨regs, z, st, df, mem⟩ := t
  obtain ⟨rax, rbx, rcx, rdx, rsi, rdi, rsp, rbp, r8, r9, r10, r11, r12, r13, r14, r15⟩ := regs
  obtain ⟨rcx⟩ := rcx; obtain ⟨rdx⟩ := rdx
  dsimp only at hc hd h; subst hc; subst hd
  have hlt := rax.toBitVec.isLt
  have hz : (0#64).toNat * 2 ^ 64 + rax.toBitVec.toNat = rax.toBitVec.toNat := by simp
  simp only [Directive.interp, Instr.interp]
  unfold Operation.interp
  rw [all_exec]
  simp only [RegOrMem.interp, MachineData.setReg, get_rax, get_rcx, get_rdx, set_rax', set_rdx']
  show Kraken.Effects.All post (if (10#64 == 0 || (BitVec.ofNat 64 (((0#64).toNat * 2 ^ 64 + rax.toBitVec.toNat) / 10)).toNat != ((0#64).toNat * 2 ^ 64 + rax.toBitVec.toNat) / 10) = true
    then Kraken.Effects.divide_error else
      undefined fun status => next ⟨⟨⟨.ofNat 64 (((0#64).toNat * 2 ^ 64 + rax.toBitVec.toNat) / 10)⟩, rbx, ⟨10#64⟩, ⟨.ofNat 64 (((0#64).toNat * 2 ^ 64 + rax.toBitVec.toNat) % 10)⟩, rsi, rdi, rsp, rbp, r8, r9, r10, r11, r12, r13, r14, r15⟩, z, status, df, mem⟩)
  rw [hz, ite_eq_right (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; simp)]
  exact h

theorem saved_trans {t u v : MachineData} (a : SavedRegs t u) (b : SavedRegs u v) : SavedRegs t v :=
  ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1, b.2.2.2.1.trans a.2.2.2.1,
   b.2.2.2.2.1.trans a.2.2.2.2.1, b.2.2.2.2.2.trans a.2.2.2.2.2⟩

/-- What the digit loops leave alone. -/
structure Quiet (t u : MachineData) : Prop where
  saved : SavedRegs t u
  rsp : u.regs.rsp = t.regs.rsp
  rcx : u.regs.rcx = t.regs.rcx
  rsi : u.regs.rsi = t.regs.rsi
  r8 : u.regs.r8 = t.regs.r8
  df : u.df = t.df

theorem Quiet.trans {t u v : MachineData} (a : Quiet t u) (b : Quiet u v) : Quiet t v :=
  ⟨saved_trans a.saved b.saved, b.rsp.trans a.rsp, b.rcx.trans a.rcx, b.rsi.trans a.rsi, b.r8.trans a.r8, b.df.trans a.df⟩

theorem run_div [WellFormedLayout (readRangeAsm ++ Link standins)] (t : MachineData) (post : MachineState → Prop) {k : Nat}
    (hk : (readRangeAsm ++ Link standins)[k]? = some ⸨dir| div %rcx⸩)
    (hc : t.regs.rcx.toBitVec = 10#64) (hd : t.regs.rdx.toBitVec = 0#64)
    (h : ∀ u, Quiet t u → u.regs.r9 = t.regs.r9 → u.regs.rdi = t.regs.rdi → u.dmem = t.dmem →
      u.regs.rax.toBitVec = .ofNat 64 (t.regs.rax.toBitVec.toNat / 10) → u.regs.rdx.toBitVec = .ofNat 64 (t.regs.rax.toBitVec.toNat % 10) →
      Runs (Link standins) u (pcAt (Link standins) (k+1)) post) :
    Runs (Link standins) t (pcAt (Link standins) k) post :=
  letI := (readRangeAsm ++ Link standins).toExecutable.labels
  step_at hk (div_effect t _ _ _ _ hc hd fun _ => h _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl)

/-- The decimal digits of `n` without the last one. -/
def front (n : Nat) : List UInt8 := if n < 10 then [] else natToBytes (n / 10)

theorem front_append (n : Nat) : natToBytes n = front n ++ [0x30 + UInt8.ofNat (n % 10)] := by
  rw [natToBytes_eq, front]; split
  · next h => rw [Nat.mod_eq_of_lt h, List.nil_append]
  · rfl

theorem run_count1 [WellFormedLayout (readRangeAsm ++ Link standins)] (t : MachineData) (post : MachineState → Prop)
    (h : ∀ u, Quiet t u → u.regs.r9 = t.regs.r9 → u.regs.rax = t.regs.rax → u.dmem = t.dmem → u.regs.rdx.toBitVec = 0#64 →
      u.regs.rdi.toBitVec = t.regs.rdi.toBitVec + 1#64 → Runs (Link standins) u (pcAt (Link standins) 374) post) :
    Runs (Link standins) t (pcAt (Link standins) 371) post := by
  sym =>
  kstep 2
  tactic => exact h _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl (by simp (config := { zetaDelta := true })) (by simp (config := { zetaDelta := true }); exact BitVec.add_comm _ _)

theorem run_count2 [WellFormedLayout (readRangeAsm ++ Link standins)] (t : MachineData) (post : MachineState → Prop)
    (h1 : t.regs.rax.toBitVec ≠ 0#64 → ∀ u, Quiet t u → u.regs.r9 = t.regs.r9 → u.regs.rdi = t.regs.rdi → u.regs.rax = t.regs.rax → u.dmem = t.dmem → Runs (Link standins) u (pcAt (Link standins) 371) post)
    (h2 : t.regs.rax.toBitVec = 0#64 → ∀ u, Quiet t u → u.regs.r9 = t.regs.r9 → u.regs.rdi = t.regs.rdi → u.dmem = t.dmem → Runs (Link standins) u (pcAt (Link standins) 377) post) :
    Runs (Link standins) t (pcAt (Link standins) 375) post := by
  have key : ∀ x : BitVec 64, (!(BitVec.ofNat 64 ((BitVec.ofNat 64 (x.toNat >>> 0)).toNat >>> 0) &&& BitVec.ofNat 64 ((BitVec.ofNat 64 (x.toNat >>> 0)).toNat >>> 0)) == 0#64) = !(x == 0#64) := by
    intro x; simp only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.and_self]
  sym =>
  kstep 2
  tactic =>
  refine all_ite (fun hc => h1 ?_ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl) (fun hc => h2 ?_ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl)
  · replace hc := (key _).symm.trans hc
    simpa only [Bool.not_eq_true', beq_eq_false_iff_ne] using hc
  · replace hc := (key _).symm.trans hc
    simpa only [Bool.not_eq_false', beq_iff_eq] using hc

theorem run_put1 [WellFormedLayout (readRangeAsm ++ Link standins)] (t : MachineData) (post : MachineState → Prop)
    (h : ∀ u, Quiet t u → u.regs.rdi = t.regs.rdi → u.regs.rax = t.regs.rax → u.dmem = t.dmem → u.regs.rdx.toBitVec = 0#64 →
      u.regs.r9.toBitVec = t.regs.r9.toBitVec - 1#64 → Runs (Link standins) u (pcAt (Link standins) 382) post) :
    Runs (Link standins) t (pcAt (Link standins) 379) post := by
  sym =>
  kstep 2
  tactic => exact h _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl (by simp (config := { zetaDelta := true })) (by simp (config := { zetaDelta := true }))

theorem run_ascii [WellFormedLayout (readRangeAsm ++ Link standins)] (t : MachineData) (post : MachineState → Prop)
    (h : ∀ u, Quiet t u → u.regs.r9 = t.regs.r9 → u.regs.rdi = t.regs.rdi → u.regs.rax = t.regs.rax → u.dmem = t.dmem →
      u.regs.rdx.toBitVec = t.regs.rdx.toBitVec + 48#64 → Runs (Link standins) u (pcAt (Link standins) 384) post) :
    Runs (Link standins) t (pcAt (Link standins) 383) post := by
  sym =>
  kstep 1
  tactic => exact h _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl (by simp (config := { zetaDelta := true }); exact BitVec.add_comm _ _)

theorem run_store [WellFormedLayout (readRangeAsm ++ Link standins)] (t : MachineData) (post : MachineState → Prop) (b : List UInt8) (hb : b.length = 1) (R : Mem 64 → Prop) (x : BitVec 8)
    (hx : BitVec.setWidth 8 t.regs.rdx.toBitVec = x)
    (hm : t.dmem =⋆ Eq (b.At t.regs.r9.toBitVec) ⋆ R)
    (h : ∀ u, Quiet t u → u.regs.r9 = t.regs.r9 → u.regs.rdi = t.regs.rdi → u.regs.rax = t.regs.rax →
      (u.dmem =⋆ Eq ((Int.toBytes 1 x.toInt).At t.regs.r9.toBitVec) ⋆ R) → Runs (Link standins) u (pcAt (Link standins) 385) post) :
    Runs (Link standins) t (pcAt (Link standins) 384) post := by
  have hst := Mem.storeInt_sep _ 1 _ _ _ ⟨hm, hb⟩ x.toInt
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }); exact hm
  case h_len => exact hb
  kstep 0
  tactic =>
  refine h _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl ?_
  have hr : BitVec.ofNat 8 t.regs.rdx.toNat = x := by rw [← hx]; exact (BitVec.ofNat_toNat 8 t.regs.rdx.toBitVec)
  simpa (config := { zetaDelta := true }) [hr, -BitVec.toNat_ofNat] using hst

theorem run_put2 [WellFormedLayout (readRangeAsm ++ Link standins)] (t : MachineData) (post : MachineState → Prop) (b : List UInt8) (hb : b.length = 1) (R : Mem 64 → Prop)
    (hm : t.dmem =⋆ Eq (b.At t.regs.r9.toBitVec) ⋆ R)
    (h : ∀ u, Quiet t u → u.regs.r9 = t.regs.r9 → u.regs.rdi = t.regs.rdi → u.regs.rax = t.regs.rax →
      (u.dmem =⋆ Eq ((Int.toBytes 1 (BitVec.setWidth 8 (t.regs.rdx.toBitVec + 48#64)).toInt).At t.regs.r9.toBitVec) ⋆ R) → Runs (Link standins) u (pcAt (Link standins) 385) post) :
    Runs (Link standins) t (pcAt (Link standins) 383) post :=
  run_ascii t _ fun u qu u9 udi uax um udx => run_store u _ b hb R _ (congrArg _ udx) (by rw [u9, um]; exact hm)
    fun v qv v9 vdi vax vm => h v (qu.trans qv) (v9.trans u9) (vdi.trans udi) (vax.trans uax) (by rw [← u9]; exact vm)

theorem run_put3 [WellFormedLayout (readRangeAsm ++ Link standins)] (t : MachineData) (post : MachineState → Prop)
    (h1 : t.regs.rax.toBitVec ≠ 0#64 → ∀ u, Quiet t u → u.regs.r9 = t.regs.r9 → u.regs.rdi = t.regs.rdi → u.regs.rax = t.regs.rax → u.dmem = t.dmem → Runs (Link standins) u (pcAt (Link standins) 379) post)
    (h2 : t.regs.rax.toBitVec = 0#64 → ∀ u, Quiet t u → u.regs.r9 = t.regs.r9 → u.regs.rdi = t.regs.rdi → u.dmem = t.dmem → Runs (Link standins) u (pcAt (Link standins) 387) post) :
    Runs (Link standins) t (pcAt (Link standins) 385) post := by
  have key : ∀ x : BitVec 64, (!(BitVec.ofNat 64 ((BitVec.ofNat 64 (x.toNat >>> 0)).toNat >>> 0) &&& BitVec.ofNat 64 ((BitVec.ofNat 64 (x.toNat >>> 0)).toNat >>> 0)) == 0#64) = !(x == 0#64) := by
    intro x; simp only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.and_self]
  sym =>
  kstep 2
  tactic =>
  refine all_ite (fun hc => h1 ?_ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl) (fun hc => h2 ?_ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl)
  · replace hc := (key _).symm.trans hc
    simpa only [Bool.not_eq_true', beq_eq_false_iff_ne] using hc
  · replace hc := (key _).symm.trans hc
    simpa only [Bool.not_eq_false', beq_iff_eq] using hc

theorem small {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem quot_zero {x : BitVec 64} : BitVec.ofNat 64 (x.toNat / 10) = 0#64 ↔ x.toNat < 10 := by
  have := x.isLt
  rw [← BitVec.toNat_inj, small (by omega)]; simp

theorem quot_toNat (x : BitVec 64) : (BitVec.ofNat 64 (x.toNat / 10)).toNat = x.toNat / 10 :=
  small (by have := x.isLt; omega)

/-- `Scount` moves `rdi` past the digits of `rax`. -/
theorem run_count [WellFormedLayout (readRangeAsm ++ Link standins)] (post : MachineState → Prop) :
    ∀ (n : Nat) (t : MachineData), t.regs.rax.toBitVec.toNat = n → t.regs.rcx.toBitVec = 10#64 →
      (∀ u, Quiet t u → u.regs.r9 = t.regs.r9 → u.dmem = t.dmem →
        u.regs.rdi.toBitVec = t.regs.rdi.toBitVec + .ofNat 64 (natToBytes n).length → Runs (Link standins) u (pcAt (Link standins) 377) post) →
      Runs (Link standins) t (pcAt (Link standins) 371) post := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro t hx hc hk
  refine run_count1 t _ fun u qu u9 uax um udx udi => ?_
  refine run_div u _ rfl (by rw [qu.rcx]; exact hc) udx fun v qv v9 vdi vm vax _ => ?_
  rw [uax, hx] at vax
  have hn : n < 2 ^ 64 := hx ▸ t.regs.rax.toBitVec.isLt
  have q := qu.trans qv
  refine run_count2 v _ (fun hne x qx x9 xdi xax xm => ?_) (fun he x qx x9 xdi xm => ?_)
  · have hge : ¬ n < 10 := fun h => hne (by rw [vax, Nat.div_eq_of_lt h])
    refine ih (n / 10) (by omega) x (by rw [xax, vax]; exact small (by omega)) (by rw [(q.trans qx).rcx]; exact hc) fun y qy y9 ym ydi => ?_
    refine hk y ((q.trans qx).trans qy) (y9.trans (x9.trans (v9.trans u9))) (ym.trans (xm.trans (vm.trans um))) ?_
    rw [ydi, xdi, vdi, udi, natToBytes_eq n, ite_eq_right hge, List.length_append, List.length_singleton, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm]
  · have hlt : n < 10 := by
      have := congrArg BitVec.toNat (vax.symm.trans he)
      rw [small (by omega)] at this
      replace this : n / 10 = 0 := this
      omega
    refine hk x (q.trans qx) (x9.trans (v9.trans u9)) (xm.trans (vm.trans um)) ?_
    rw [xdi, vdi, udi, natToBytes_eq n, ite_eq_left hlt, List.length_singleton]

theorem owned_last (n : Nat) (a : BitVec 64) (h : n + 1 ≤ 2 ^ 64) : Owned (n + 1) a = Owned 1 (a + .ofNat 64 n) ⋆ Owned n a := by
  rw [Owned.split n 1 a h, sep_comm]

/-- `Sput` writes the digits of `rax` backwards, ending before `r9`. -/
theorem run_put [WellFormedLayout (readRangeAsm ++ Link standins)] (post : MachineState → Prop) (e : BitVec 64) :
    ∀ (n : Nat) (t : MachineData) (R : Mem 64 → Prop), t.regs.rax.toBitVec.toNat = n → t.regs.rcx.toBitVec = 10#64 →
      t.regs.r9.toBitVec = e + .ofNat 64 (natToBytes n).length → (natToBytes n).length ≤ 64 →
      (t.dmem =⋆ Owned (natToBytes n).length e ⋆ R) →
      (∀ u, Quiet t u → u.regs.rdi = t.regs.rdi → (u.dmem =⋆ Eq ((natToBytes n).At e) ⋆ R) →
        Runs (Link standins) u (pcAt (Link standins) 387) post) →
      Runs (Link standins) t (pcAt (Link standins) 379) post := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro t R hx hc h9 hlen hm hk
  have hl : (natToBytes n).length = (front n).length + 1 := by rw [front_append]; simp
  rw [hl] at h9 hlen hm
  rw [owned_last _ _ (by omega)] at hm
  obtain ⟨b, hb, hm⟩ := Owned.elim (mem_perm (Q := Owned 1 (e + .ofNat 64 (front n).length) ⋆ (Owned (front n).length e ⋆ R)) hm (by ac_rfl))
  have h9' : t.regs.r9.toBitVec - 1#64 = e + .ofNat 64 (front n).length := by
    rw [h9, BitVec.ofNat_add, ← BitVec.add_assoc]; exact BitVec.add_sub_cancel _ _
  have hdig : Int.toBytes 1 (BitVec.setWidth 8 (BitVec.ofNat 64 (n % 10) + 48#64)).toInt = [0x30 + UInt8.ofNat (n % 10)] := by
    have d : ∀ k : Fin 10, Int.toBytes 1 (BitVec.setWidth 8 (BitVec.ofNat 64 k.1 + 48#64)).toInt = [0x30 + UInt8.ofNat k.1] := by decide +kernel
    exact d ⟨n % 10, Nat.mod_lt _ (by decide)⟩
  have hn : n < 2 ^ 64 := hx ▸ t.regs.rax.toBitVec.isLt
  have join : Eq ((natToBytes n).At e) = Eq ((front n).At e) ⋆ Eq ([0x30 + UInt8.ofNat (n % 10)].At (e + .ofNat 64 (front n).length)) := by
    rw [front_append n]; exact Mem.At_append_sep _ _ _ (by simp; omega)
  refine run_put1 t _ fun u qu udi uax um udx u9 => ?_
  refine run_div u _ rfl (by rw [qu.rcx]; exact hc) udx fun v qv v9 vdi vm vax vdx => ?_
  rw [uax, hx] at vax vdx
  have v9' : v.regs.r9.toBitVec = e + .ofNat 64 (front n).length := by rw [v9, u9, h9']
  refine run_put2 v _ b hb (Owned (front n).length e ⋆ R) (by rw [v9', vm, um]; exact hm) fun w qw w9 wdi wax wm => ?_
  rw [vdx, hdig, v9'] at wm
  have q := (qu.trans qv).trans qw
  refine run_put3 w _ (fun hne x qx x9 xdi xax xm => ?_) (fun he x qx x9 xdi xm => ?_)
  · rw [wax, vax] at hne
    have hge : ¬ n < 10 := fun h => hne (by rw [Nat.div_eq_of_lt h])
    have hf : front n = natToBytes (n / 10) := ite_eq_right hge
    rw [hf] at wm join v9' hlen
    refine ih (n / 10) (by omega) x (Eq ([0x30 + UInt8.ofNat (n % 10)].At (e + .ofNat 64 (natToBytes (n / 10)).length)) ⋆ R)
      (by rw [xax, wax, vax]; exact small (by omega)) (by rw [(q.trans qx).rcx]; exact hc) (by rw [x9, w9, v9']) (by omega)
      (by rw [xm]; exact mem_perm wm (by ac_rfl)) fun y qy ydi ym => ?_
    exact hk y ((q.trans qx).trans qy) (ydi.trans (xdi.trans (wdi.trans (vdi.trans udi)))) (by rw [join]; exact mem_perm ym (by ac_rfl))
  · have hlt : n < 10 := by
      have := congrArg BitVec.toNat (vax.symm.trans (wax ▸ he))
      rw [small (by omega)] at this
      replace this : n / 10 = 0 := this
      omega
    have hf : front n = [] := ite_eq_left hlt
    rw [hf] at wm join
    refine hk x (q.trans qx) (xdi.trans (wdi.trans (vdi.trans udi))) ?_
    rw [join, xm]
    exact mem_perm wm (by
      rw [show Owned ([] : List UInt8).length e = emp from Owned.zero e,
        nil_at]; ac_rfl)

theorem run_is128 [WellFormedLayout (readRangeAsm ++ Link standins)] (t : MachineData) (post : MachineState → Prop) (h0 : t.regs.rsi.toBitVec = 128#64)
    (h : ∀ u : MachineData, u.regs = t.regs → u.df = t.df → u.dmem = t.dmem → Runs (Link standins) u (pcAt (Link standins) 394) post) : Runs (Link standins) t (pcAt (Link standins) 359) post := by
  sym =>
  kstep 2
  tactic => exact all_ite (fun _ => h _ rfl rfl rfl) (fun hc => absurd hc (by simp (config := { zetaDelta := true }) [h0]))

theorem run_is64 [WellFormedLayout (readRangeAsm ++ Link standins)] (t : MachineData) (post : MachineState → Prop) (h0 : t.regs.rsi.toBitVec = 64#64)
    (h : ∀ u : MachineData, u.regs = t.regs → u.df = t.df → u.dmem = t.dmem → Runs (Link standins) u (pcAt (Link standins) 362) post) : Runs (Link standins) t (pcAt (Link standins) 359) post := by
  sym =>
  kstep 2
  tactic => exact all_ite (fun hc => absurd hc (by simp (config := { zetaDelta := true }) [h0])) (fun _ => h _ rfl rfl rfl)

theorem run_text [WellFormedLayout (readRangeAsm ++ Link standins)] (t : MachineData) (post : MachineState → Prop) (b : List UInt8) (hb : b.length = 8) (R : Mem 64 → Prop)
    (hm : t.dmem =⋆ Eq (b.At t.regs.rdi.toBitVec) ⋆ R)
    (h : ∀ u : MachineData, SavedRegs t u → u.regs.rsp = t.regs.rsp → u.regs.rdi = t.regs.rdi → u.regs.rsi = t.regs.rsi →
      u.regs.rcx = t.regs.rcx → u.regs.r8 = t.regs.r8 → u.df = t.df →
      (u.dmem =⋆ Eq ((Int.toBytes 8 (0x62203a65676e6152#64).toInt).At t.regs.rdi.toBitVec) ⋆ R) → Runs (Link standins) u (pcAt (Link standins) 364) post) :
    Runs (Link standins) t (pcAt (Link standins) 362) post := by
  have hst := Mem.storeInt_sep _ 8 _ _ _ ⟨hm, hb⟩ (0x62203a65676e6152#64).toInt
  sym =>
  kstep 2
  case h_mem => tactic => simp (config := { zetaDelta := true }); exact hm
  case h_len => exact hb
  kstep 0
  tactic => exact h _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl (by simpa (config := { zetaDelta := true }) using hst)

theorem run_ytes [WellFormedLayout (readRangeAsm ++ Link standins)] (t : MachineData) (post : MachineState → Prop) (b : List UInt8) (hb : b.length = 4) (R : Mem 64 → Prop)
    (hm : t.dmem =⋆ Eq (b.At (t.regs.rdi.toBitVec + 8#64)) ⋆ R)
    (h : ∀ u : MachineData, u.regs = t.regs → u.df = t.df → (u.dmem =⋆ Eq ((Int.toBytes 4 (0x73657479#32).toInt).At (t.regs.rdi.toBitVec + 8#64)) ⋆ R) → Runs (Link standins) u (pcAt (Link standins) 365) post) :
    Runs (Link standins) t (pcAt (Link standins) 364) post := by
  have hst := Mem.storeInt_sep _ 4 _ _ _ ⟨hm, hb⟩ (0x73657479#32).toInt
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }); exact hm
  case h_len => exact hb
  kstep 0
  tactic => exact h _ rfl rfl (by simpa (config := { zetaDelta := true }) using hst)

theorem run_equals [WellFormedLayout (readRangeAsm ++ Link standins)] (t : MachineData) (post : MachineState → Prop) (b : List UInt8) (hb : b.length = 1) (R : Mem 64 → Prop)
    (hm : t.dmem =⋆ Eq (b.At (t.regs.rdi.toBitVec + 12#64)) ⋆ R)
    (h : ∀ u : MachineData, u.regs = t.regs → u.df = t.df → (u.dmem =⋆ Eq ((Int.toBytes 1 (0x3d#8).toInt).At (t.regs.rdi.toBitVec + 12#64)) ⋆ R) → Runs (Link standins) u (pcAt (Link standins) 366) post) :
    Runs (Link standins) t (pcAt (Link standins) 365) post := by
  have hst := Mem.storeInt_sep _ 1 _ _ _ ⟨hm, hb⟩ (0x3d#8).toInt
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }); exact hm
  case h_len => exact hb
  kstep 0
  tactic => exact h _ rfl rfl (by simpa (config := { zetaDelta := true }) using hst)

theorem run_first [WellFormedLayout (readRangeAsm ++ Link standins)] (t : MachineData) (post : MachineState → Prop)
    (h : ∀ u : MachineData, SavedRegs t u → u.regs.rsp = t.regs.rsp → u.regs.rsi = t.regs.rsi → u.regs.r8 = t.regs.r8 →
      u.df = t.df → u.dmem = t.dmem → u.regs.rdi.toBitVec = t.regs.rdi.toBitVec + 13#64 → u.regs.rax = t.regs.rcx →
      u.regs.rcx.toBitVec = 10#64 → Runs (Link standins) u (pcAt (Link standins) 369) post) :
    Runs (Link standins) t (pcAt (Link standins) 366) post := by
  sym =>
  kstep 3
  tactic => exact h _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl (by simp (config := { zetaDelta := true }); exact BitVec.add_comm _ _) (by simp (config := { zetaDelta := true })) (by simp (config := { zetaDelta := true }))

theorem run_save [WellFormedLayout (readRangeAsm ++ Link standins)] (t : MachineData) (post : MachineState → Prop)
    (h : ∀ u, Quiet t u → u.regs.rdi = t.regs.rdi → u.regs.rax = t.regs.rax → u.dmem = t.dmem → u.regs.r9 = t.regs.rax → Runs (Link standins) u (pcAt (Link standins) 371) post) :
    Runs (Link standins) t (pcAt (Link standins) 369) post := by
  sym =>
  kstep 1
  tactic => exact h _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl (by simp (config := { zetaDelta := true }))

theorem run_back [WellFormedLayout (readRangeAsm ++ Link standins)] (t : MachineData) (post : MachineState → Prop)
    (h : ∀ u, Quiet t u → u.regs.rdi = t.regs.rdi → u.regs.rax = t.regs.r9 → u.dmem = t.dmem → u.regs.r9 = t.regs.rdi → Runs (Link standins) u (pcAt (Link standins) 379) post) :
    Runs (Link standins) t (pcAt (Link standins) 377) post := by
  sym =>
  kstep 2
  tactic => exact h _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩ rfl (by simp (config := { zetaDelta := true })) rfl (by simp (config := { zetaDelta := true }))

theorem run_more [WellFormedLayout (readRangeAsm ++ Link standins)] (t : MachineData) (post : MachineState → Prop)
    (h1 : t.regs.rsi.toBitVec ≠ 0#64 → ∀ u : MachineData, u.regs = t.regs → u.df = t.df → u.dmem = t.dmem → Runs (Link standins) u (pcAt (Link standins) 389) post)
    (h2 : t.regs.rsi.toBitVec = 0#64 → ∀ u : MachineData, u.regs = t.regs → u.df = t.df → u.dmem = t.dmem → Runs (Link standins) u (pcAt (Link standins) 394) post) :
    Runs (Link standins) t (pcAt (Link standins) 387) post := by
  have key : ∀ x : BitVec 64, (BitVec.ofNat 64 ((BitVec.ofNat 64 (x.toNat >>> 0)).toNat >>> 0) &&& BitVec.ofNat 64 ((BitVec.ofNat 64 (x.toNat >>> 0)).toNat >>> 0) == 0#64) = (x == 0#64) := by
    intro x; simp only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.and_self]
  sym =>
  kstep 2
  tactic =>
  refine all_ite (fun hc => h2 ?_ _ rfl rfl rfl) (fun hc => h1 ?_ _ rfl rfl rfl)
  · replace hc := (key _).symm.trans hc
    simpa only [beq_iff_eq] using hc
  · replace hc := (key _).symm.trans hc
    simpa only [beq_eq_false_iff_ne] using hc

theorem run_dash [WellFormedLayout (readRangeAsm ++ Link standins)] (t : MachineData) (post : MachineState → Prop) (b : List UInt8) (hb : b.length = 1) (R : Mem 64 → Prop)
    (hm : t.dmem =⋆ Eq (b.At (t.regs.rdi.toBitVec)) ⋆ R)
    (h : ∀ u : MachineData, u.regs = t.regs → u.df = t.df → (u.dmem =⋆ Eq ((Int.toBytes 1 (0x2d#8).toInt).At (t.regs.rdi.toBitVec)) ⋆ R) → Runs (Link standins) u (pcAt (Link standins) 390) post) :
    Runs (Link standins) t (pcAt (Link standins) 389) post := by
  have hst := Mem.storeInt_sep _ 1 _ _ _ ⟨hm, hb⟩ (0x2d#8).toInt
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }); exact hm
  case h_len => exact hb
  kstep 0
  tactic => exact h _ rfl rfl (by simpa (config := { zetaDelta := true }) using hst)

theorem run_second [WellFormedLayout (readRangeAsm ++ Link standins)] (t : MachineData) (post : MachineState → Prop)
    (h : ∀ u : MachineData, SavedRegs t u → u.regs.rsp = t.regs.rsp → u.regs.rcx = t.regs.rcx → u.df = t.df → u.dmem = t.dmem →
      u.regs.rdi.toBitVec = t.regs.rdi.toBitVec + 1#64 → u.regs.rax = t.regs.r8 → u.regs.rsi.toBitVec = 0#64 → Runs (Link standins) u (pcAt (Link standins) 369) post) :
    Runs (Link standins) t (pcAt (Link standins) 390) post := by
  sym =>
  kstep 4
  tactic => exact h _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl (by simp (config := { zetaDelta := true }); exact BitVec.add_comm _ _) (by simp (config := { zetaDelta := true })) (by simp (config := { zetaDelta := true }))

theorem run_term [WellFormedLayout (readRangeAsm ++ Link standins)] (t : MachineData) (post : MachineState → Prop) (b : List UInt8) (hb : b.length = 1) (R : Mem 64 → Prop)
    (hm : t.dmem =⋆ Eq (b.At (t.regs.rdi.toBitVec)) ⋆ R)
    (h : ∀ u : MachineData, u.regs = t.regs → u.df = t.df → (u.dmem =⋆ Eq ((Int.toBytes 1 (0x0#8).toInt).At (t.regs.rdi.toBitVec)) ⋆ R) → Runs (Link standins) u (pcAt (Link standins) 397) post) :
    Runs (Link standins) t (pcAt (Link standins) 394) post := by
  have hst := Mem.storeInt_sep _ 1 _ _ _ ⟨hm, hb⟩ (0x0#8).toInt
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }); exact hm
  case h_len => exact hb
  kstep 0
  tactic => exact h _ rfl rfl (by simpa (config := { zetaDelta := true }) using hst)

/-- One number: `Snumber` prints `rax` at `rdi` and moves `rdi` past it. -/
theorem run_number [WellFormedLayout (readRangeAsm ++ Link standins)] (t : MachineData) (post : MachineState → Prop) (n : Nat) (R : Mem 64 → Prop)
    (hx : t.regs.rax.toBitVec.toNat = n) (hc : t.regs.rcx.toBitVec = 10#64) (hl : (natToBytes n).length ≤ 64)
    (hm : t.dmem =⋆ Owned (natToBytes n).length t.regs.rdi.toBitVec ⋆ R)
    (h : ∀ u, Quiet t u → u.regs.rdi.toBitVec = t.regs.rdi.toBitVec + .ofNat 64 (natToBytes n).length →
      (u.dmem =⋆ Eq ((natToBytes n).At t.regs.rdi.toBitVec) ⋆ R) → Runs (Link standins) u (pcAt (Link standins) 387) post) :
    Runs (Link standins) t (pcAt (Link standins) 369) post := by
  refine run_save t _ fun u qu udi uax um u9 => ?_
  refine run_count _ n u (by rw [uax]; exact hx) (by rw [qu.rcx]; exact hc) fun v qv v9 vm vdi => ?_
  refine run_back v _ fun w qw wdi wax wm w9 => ?_
  refine run_put _ t.regs.rdi.toBitVec n w R (by rw [wax, v9, u9]; exact hx) (by rw [qw.rcx, qv.rcx, qu.rcx]; exact hc)
    (by rw [w9, vdi, udi]) hl (by rw [wm, vm, um]; exact hm) fun x qx xdi xm => ?_
  exact h x (((qu.trans qv).trans qw).trans qx) (by rw [xdi, wdi, vdi, udi]) xm

theorem ret_any [WellFormedLayout (readRangeAsm ++ Link standins)] (t : MachineData) (ra : Int64)
    (R : Mem 64 → Prop) (post : MachineState → Prop)
    (hm : t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ R)
    (h : ∀ u : MachineData, u.dmem = t.dmem → u.df = t.df → SavedRegs t u →
      u.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8 → post ⟨u, ra⟩) :
    Runs (Link standins) t (pcAt (Link standins) 334) post := by
  sym =>
  kstep 1
  kstep 0
  tactic =>
  rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl ra.toBitVec, Int64.ofBitVec_toBitVec]
  exact .done _ (h _ rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (by simp (config := { zetaDelta := true })))

theorem ret_rsi [WellFormedLayout (readRangeAsm ++ Link standins)] (t : MachineData) (ra : Int64)
    (R : Mem 64 → Prop) (post : MachineState → Prop)
    (hm : t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ R)
    (h : ∀ u : MachineData, u.dmem = t.dmem → u.df = t.df → SavedRegs t u →
      u.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8 → u.regs.rax.toBitVec = t.regs.rsi.toBitVec → post ⟨u, ra⟩) :
    Runs (Link standins) t (pcAt (Link standins) 338) post := by
  sym =>
  kstep 2
  kstep 0
  tactic =>
  rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl ra.toBitVec, Int64.ofBitVec_toBitVec]
  exact .done _ (h _ rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (by simp (config := { zetaDelta := true })) (by simp (config := { zetaDelta := true })))

theorem ret_cap [WellFormedLayout (readRangeAsm ++ Link standins)] (t : MachineData) (ra : Int64)
    (R : Mem 64 → Prop) (post : MachineState → Prop)
    (hm : t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ R)
    (h : ∀ u : MachineData, u.dmem = t.dmem → u.df = t.df → SavedRegs t u →
      u.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8 → u.regs.rax.toBitVec = 8#64 → post ⟨u, ra⟩) :
    Runs (Link standins) t (pcAt (Link standins) 341) post := by
  sym =>
  kstep 2
  kstep 0
  tactic =>
  rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl ra.toBitVec, Int64.ofBitVec_toBitVec]
  exact .done _ (h _ rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (by simp (config := { zetaDelta := true })) (by simp (config := { zetaDelta := true })))

theorem ret_zero [WellFormedLayout (readRangeAsm ++ Link standins)] (t : MachineData) (ra : Int64)
    (R : Mem 64 → Prop) (post : MachineState → Prop)
    (hm : t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ R)
    (h : ∀ u : MachineData, u.dmem = t.dmem → u.df = t.df → SavedRegs t u →
      u.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8 → u.regs.rax.toBitVec = 0#64 → post ⟨u, ra⟩) :
    Runs (Link standins) t (pcAt (Link standins) 344) post := by
  sym =>
  kstep 2
  kstep 0
  tactic =>
  rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl ra.toBitVec, Int64.ofBitVec_toBitVec]
  exact .done _ (h _ rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (by simp (config := { zetaDelta := true })) (by simp (config := { zetaDelta := true })))

theorem ret_jthrow [WellFormedLayout (readRangeAsm ++ Link standins)] (t : MachineData) (ra : Int64)
    (R : Mem 64 → Prop) (post : MachineState → Prop)
    (hm : t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ R)
    (h : ∀ u : MachineData, u.dmem = t.dmem → u.df = t.df → SavedRegs t u →
      u.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8 → u.regs.rax = t.regs.rax → post ⟨u, ra⟩) :
    Runs (Link standins) t (pcAt (Link standins) 358) post := by
  sym =>
  kstep 1
  kstep 0
  tactic =>
  rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl ra.toBitVec, Int64.ofBitVec_toBitVec]
  exact .done _ (h _ rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (by simp (config := { zetaDelta := true })) rfl)

theorem ret_term [WellFormedLayout (readRangeAsm ++ Link standins)] (t : MachineData) (ra : Int64)
    (R : Mem 64 → Prop) (post : MachineState → Prop)
    (hm : t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ R)
    (h : ∀ u : MachineData, u.dmem = t.dmem → u.df = t.df → SavedRegs t u →
      u.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8 → post ⟨u, ra⟩) :
    Runs (Link standins) t (pcAt (Link standins) 397) post := by
  sym =>
  kstep 1
  kstep 0
  tactic =>
  rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl ra.toBitVec, Int64.ofBitVec_toBitVec]
  exact .done _ (h _ rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (by simp (config := { zetaDelta := true })))


set_option maxRecDepth 8000

end LeanS3Kraken.Refinement
