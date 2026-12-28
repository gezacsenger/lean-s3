module

/-
More contracts of the stand-ins: the transfer, the header list, and the functions that
make strings.
-/
import Kraken.SeparationTactics
import Kraken.Tactics
import Kraken.X64.Parser
import Kraken.X64.Sep
import Std.Tactic.BVDecide
public import LeanS3Kraken.Refinement.ReadRange.StandinWorld

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Parser Kraken.X64.Stack Kraken.X64.SysV Std.ExtHashMap

@[expose] public section

namespace LeanS3Kraken.Refinement

open LeanS3Kraken.Spec LeanS3Kraken.Implementation LeanS3Kraken.Assumptions

set_option maxRecDepth 8000

/-- An S3 that has the object `k` in the bucket `b`. -/
def exState : S3State := ⟨fun b k => if b = ascii "b" ∧ k = ascii "k" then some exObject else none⟩

/-- What S3 answers to the request for its eight bytes. -/
theorem exAnswer (req : HttpRequest) (h : curlRequest exUrl [rangeLine 0 7] = some req) :
    (refServe (ascii "r") exState req).1.status = 206 ∧ (refServe (ascii "r") exState req).1.body = exObject := by
  have e := curlRequest_objectUrl (bucket := ascii "b") (region := ascii "r") (by decide) (by decide) (ascii "k") 0 8 []
  have hreq : req = buildRangeRequest (readRangeInput (ascii "b") (ascii "k") (ascii "r") 0 8) [] := Option.some.inj (h.symm.trans e)
  have g := refServe_get (region := ascii "r") (st := exState) (req := req) (bucket := ascii "b") (key := ascii "k") (first := 0) (last := 7)
    (by rw [hreq]; rfl) (by rw [hreq]; exact ⟨rfl, rfl⟩) (by rw [hreq]; exact buildRange_header _ [] (by simp))
  rw [g, show exState.objects (ascii "b") (ascii "k") = some exObject from by simp [exState]]
  exact ⟨rfl, by decide +kernel⟩

section
variable [WellFormedLayout (readRangeAsm ++ Link standins)]

theorem standin_perform (d : Nat) (o : CurlOpts) (status : BitVec 64) (lines : List (List UInt8)) (buf : BitVec 64) (data : List UInt8) :
    FnAt (Link standins) standinWorld.lib d (entry (Link standins) "curl_easy_perform")
    (fun t P => P = standinWorld.Easy t.regs.rdi.toBitVec o status ⋆ (standinWorld.Slist o.headers lines ⋆ (Word buf o.writeData ⋆
      (Word (.ofNat 64 data.length) (o.writeData + 8#64) ⋆ (Word 0#64 (o.writeData + 16#64) ⋆ Eq (data.At buf))))))
    (fun t s Q => ∃ (chunks : List (List UInt8)) (rest : List UInt8) (status' : BitVec 64),
      (receive data.length chunks ++ rest).length = data.length ∧
      (s.regs.rax.toBitVec.setWidth 32 = 0#32 → ∃ url, o.url = some url ∧
        ∀ req, curlRequest url lines = some req →
          status'.toNat = (refServe (ascii "r") exState req).1.status ∧ CurlDelivers (refServe (ascii "r") exState req).1 chunks) ∧
      Q = standinWorld.Easy t.regs.rdi.toBitVec o status' ⋆ (standinWorld.Slist o.headers lines ⋆ (Word buf o.writeData ⋆
        (Word (.ofNat 64 data.length) (o.writeData + 8#64) ⋆
        (Word (.ofNat 64 (receive data.length chunks).length) (o.writeData + 16#64) ⋆
        Eq ((receive data.length chunks ++ rest).At buf)))))) := by
  rintro t ra P R rfl ⟨-, hdf, hm⟩
  rw [entry_at (k := 488) rfl, pc488]
  obtain ⟨hh, -⟩ := sep_fact (mem_perm (Q := standinWorld.Easy t.regs.rdi.toBitVec o status ⋆ ((standinWorld.Slist o.headers lines ⋆ (Word buf o.writeData ⋆
      (Word (.ofNat 64 data.length) (o.writeData + 8#64) ⋆ (Word 0#64 (o.writeData + 16#64) ⋆ Eq (data.At buf))))) ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve d t.regs.rsp.toBitVec ⋆ (standinWorld.lib ⋆ R))))) hm (by ac_rfl))
  obtain ⟨hsl, -⟩ := sep_fact (mem_perm (Q := standinWorld.Slist o.headers lines ⋆ (standinWorld.Easy t.regs.rdi.toBitVec o status ⋆ ((Word buf o.writeData ⋆
      (Word (.ofNat 64 data.length) (o.writeData + 8#64) ⋆ (Word 0#64 (o.writeData + 16#64) ⋆ Eq (data.At buf)))) ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve d t.regs.rsp.toBitVec ⋆ (standinWorld.lib ⋆ R)))))) hm (by ac_rfl))
  simp only [easy_eq hh, slist_eq hsl, emp_sep] at hm ⊢
  obtain ⟨T, hT⟩ : ∃ T, T = RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve d t.regs.rsp.toBitVec ⋆ (standinWorld.lib ⋆ R)) := ⟨_, rfl⟩
  obtain ⟨h, hhd⟩ : ∃ h, h = t.regs.rdi.toBitVec := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = o.writeData := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = BitVec.ofNat 64 data.length := ⟨_, rfl⟩
  have m0 : t.dmem =⋆ Flag o.url (h + 24#64) ⋆ (Word status h ⋆ (Word o.headers (h + 8#64) ⋆ (Word p (h + 16#64) ⋆ (Word buf p ⋆ (Word n (p + 8#64) ⋆ (Word 0#64 (p + 16#64) ⋆ (Eq (data.At buf) ⋆ T))))))) :=
    mem_perm hm (by rw [hT, hhd, hp, hn, Handle]; ac_rfl)
  obtain ⟨f, m1⟩ := sep_ex m0
  obtain ⟨hf, m1⟩ := sep_fact m1
  -- the transfer fails and nothing has changed
  have bad : ∀ s : MachineData, Still t s → s.dmem = t.dmem → s.regs.rax.toBitVec = 1#64 → Runs (Link standins) s (pcAt (Link standins) 412) fun st => st.pc = ra ∧
      ∃ Q, (∃ (chunks : List (List UInt8)) (rest : List UInt8) (status' : BitVec 64), (receive data.length chunks ++ rest).length = data.length ∧
        (st.data.regs.rax.toBitVec.setWidth 32 = 0#32 → ∃ url, o.url = some url ∧ ∀ req, curlRequest url lines = some req →
          status'.toNat = (refServe (ascii "r") exState req).1.status ∧ CurlDelivers (refServe (ascii "r") exState req).1 chunks) ∧
        Q = Handle t.regs.rdi.toBitVec o status' ⋆ (Word buf o.writeData ⋆ (Word (.ofNat 64 data.length) (o.writeData + 8#64) ⋆
          (Word (.ofNat 64 (receive data.length chunks).length) (o.writeData + 16#64) ⋆ Eq ((receive data.length chunks ++ rest).At buf))))) ∧
      SysV.Ret d (Q ⋆ (standinWorld.lib ⋆ R)) ra t st.data := by
    intro s hs hms hx
    refine finish ret420 d ra R _ hs hdf (by rw [hms]; exact hm) fun s hr hp hret => ⟨hp, _, ⟨[], data, status, rfl, fun h0 => ?_, rfl⟩, hret⟩
    rw [hr, hx] at h0; exact absurd h0 (by decide)
  refine set489 t _ fun u ur ud um => ?_
  have q1 : Still t u := same (still_refl t), ur, ud
  have x1 : u.regs.rax.toBitVec = 1#64 := by rw [ur]
  have e1 : u.regs.rdi.toBitVec = h := by rw [ur, hhd]
  refine cmp490 u _ f (Word status h ⋆ (Word o.headers (h + 8#64) ⋆ (Word p (h + 16#64) ⋆ (Word buf p ⋆ (Word n (p + 8#64) ⋆ (Word 0#64 (p + 16#64) ⋆ (Eq (data.At buf) ⋆ T))))))) (by rw [um, e1]; exact m1)
    (fun c1 u2 ur2 ud2 um2 => ?_) (fun _ w wr wd wm => bad w (same q1, wr, wd) (wm.trans um) (by rw [wr, x1]))
  have q2 : Still t u2 := same q1, ur2, ud2
  have n2 : u2.dmem = t.dmem := um2.trans um
  have e2 : u2.regs.rdi.toBitVec = h := by rw [ur2, e1]
  refine cmp492 u2 _ o.headers (Word f (h + 24#64) ⋆ (Word status h ⋆ (Word p (h + 16#64) ⋆ (Word buf p ⋆ (Word n (p + 8#64) ⋆ (Word 0#64 (p + 16#64) ⋆ (Eq (data.At buf) ⋆ T))))))) (by rw [n2, e2]; exact mem_perm m1 (by ac_rfl))
    (fun c2 u3 ur3 ud3 um3 => ?_) (fun _ w wr wd wm => bad w (same q2, wr, wd) (wm.trans n2) (by rw [wr, ur2, x1]))
  have q3 : Still t u3 := same q2, ur3, ud3
  have n3 : u3.dmem = t.dmem := um3.trans n2
  have e3 : u3.regs.rdi.toBitVec = h := by rw [ur3, e2]
  refine get504 u3 _ p (Word f (h + 24#64) ⋆ (Word o.headers (h + 8#64) ⋆ (Word status h ⋆ (Word buf p ⋆ (Word n (p + 8#64) ⋆ (Word 0#64 (p + 16#64) ⋆ (Eq (data.At buf) ⋆ T))))))) (by rw [n3, e3]; exact mem_perm m1 (by ac_rfl)) fun u4 ur4 ud4 um4 => ?_
  have q4 : Still t u4 := same q3, ur4, ud4
  have n4 : u4.dmem = t.dmem := um4.trans n3
  have e4 : u4.regs.rdi.toBitVec = h := by rw [ur4]; exact e3
  have p4 : u4.regs.rcx.toBitVec = p := by rw [ur4]
  refine cmp495 u4 _ n (Word f (h + 24#64) ⋆ (Word o.headers (h + 8#64) ⋆ (Word status h ⋆ (Word p (h + 16#64) ⋆ (Word buf p ⋆ (Word 0#64 (p + 16#64) ⋆ (Eq (data.At buf) ⋆ T))))))) (by rw [n4, p4]; exact mem_perm m1 (by ac_rfl))
    (fun c3 u5 ur5 ud5 um5 => ?_) (fun _ w wr wd wm => bad w (same q4, wr, wd) (wm.trans n4) (by rw [wr, ur4]; show u3.regs.rax.toBitVec = _; rw [ur3, ur2, x1]))
  have q5 : Still t u5 := same q4, ur5, ud5
  have n5 : u5.dmem = t.dmem := um5.trans n4
  have p5 : u5.regs.rcx.toBitVec = p := by rw [ur5, p4]
  have e5 : u5.regs.rdi.toBitVec = h := by rw [ur5, e4]
  have hl := fits (mem_perm (Q := Eq (data.At buf) ⋆ (Word n (p + 8#64) ⋆ (Word f (h + 24#64) ⋆ (Word o.headers (h + 8#64) ⋆ (Word status h ⋆ (Word p (h + 16#64) ⋆ (Word buf p ⋆ (Word 0#64 (p + 16#64) ⋆ T)))))))) m1 (by ac_rfl))
  have h8 : data.length = 8 := len_small hl (by decide) (hn.symm.trans c3)
  refine get507 u5 _ buf (Word f (h + 24#64) ⋆ (Word o.headers (h + 8#64) ⋆ (Word status h ⋆ (Word p (h + 16#64) ⋆ (Word n (p + 8#64) ⋆ (Word 0#64 (p + 16#64) ⋆ (Eq (data.At buf) ⋆ T))))))) (by rw [n5, p5]; exact mem_perm m1 (by ac_rfl)) fun u6 ur6 ud6 um6 => ?_
  have q6 : Still t u6 := same q5, ur6, ud6
  have n6 : u6.dmem = t.dmem := um6.trans n5
  have p6 : u6.regs.rcx.toBitVec = p := by rw [ur6]; exact p5
  have e6 : u6.regs.rdi.toBitVec = h := by rw [ur6]; exact e5
  have b6 : u6.regs.rdx.toBitVec = buf := by rw [ur6]
  have x6 : u6.regs.rax.toBitVec = 0x2133732d6e61656c#64 := by rw [ur6]; rfl
  refine put499 u6 _ (Word f (h + 24#64) ⋆ (Word o.headers (h + 8#64) ⋆ (Word status h ⋆ (Word p (h + 16#64) ⋆ (Word buf p ⋆ (Word n (p + 8#64) ⋆ (Word 0#64 (p + 16#64) ⋆ T))))))) (by rw [n6, b6]; exact Owned.intro (mem_perm m1 (by ac_rfl)) h8) fun u7 ur7 ud7 m7 => ?_
  rw [x6, b6] at m7
  have q7 : Still t u7 := same q6, ur7, ud7
  have p7 : u7.regs.rcx.toBitVec = p := by rw [ur7, p6]
  have e7 : u7.regs.rdi.toBitVec = h := by rw [ur7, e6]
  refine put500 u7 _ (Word f (h + 24#64) ⋆ (Word o.headers (h + 8#64) ⋆ (Word status h ⋆ (Word p (h + 16#64) ⋆ (Word buf p ⋆ (Word n (p + 8#64) ⋆ (Word 0x2133732d6e61656c#64 buf ⋆ T))))))) (by rw [p7]; exact word_owned (v := 0#64) (mem_perm m7 (by ac_rfl))) fun u8 ur8 ud8 m8 => ?_
  rw [p7] at m8
  have q8 : Still t u8 := same q7, ur8, ud8
  have e8 : u8.regs.rdi.toBitVec = h := by rw [ur8, e7]
  refine put501 u8 _ (Word f (h + 24#64) ⋆ (Word o.headers (h + 8#64) ⋆ (Word 8#64 (p + 16#64) ⋆ (Word p (h + 16#64) ⋆ (Word buf p ⋆ (Word n (p + 8#64) ⋆ (Word 0x2133732d6e61656c#64 buf ⋆ T))))))) (by rw [e8]; exact word_owned (v := status) (mem_perm m8 (by ac_rfl))) fun u9 ur9 ud9 m9 => ?_
  rw [e8] at m9
  have q9 : Still t u9 := same q8, ur9, ud9
  refine set502 u9 _ fun u10 ur10 ud10 um10 => ?_
  have q10 : Still t u10 := same q9, ur10, ud10
  rw [← um10] at m9
  have hrec : receive data.length [exObject] = exObject := by rw [h8]; decide +kernel
  have hobj : exObject.length = 8 := by decide +kernel
  have hbytes : Word 0x2133732d6e61656c#64 buf = Eq ((exObject ++ []).At buf) := by
    show Eq (_) = _
    rw [show Int.toBytes 8 (0x2133732d6e61656c#64).toInt = exObject ++ [] from by decide +kernel]
  have m11 : u10.dmem =⋆ Flag o.url (h + 24#64) ⋆ (Word 0xce#64 h ⋆ (Word o.headers (h + 8#64) ⋆ (Word 8#64 (p + 16#64) ⋆ (Word p (h + 16#64) ⋆ (Word buf p ⋆ (Word n (p + 8#64) ⋆ (Eq ((exObject ++ []).At buf) ⋆ T))))))) :=
    sep_mono (fun _ h => ⟨f, hf, h⟩) (fun _ h => h) (mem_perm m9 (by rw [hbytes]; ac_rfl))
  refine finish ret511 d ra R (Handle t.regs.rdi.toBitVec o 0xce#64 ⋆ (Word buf o.writeData ⋆ (Word (.ofNat 64 data.length) (o.writeData + 8#64) ⋆
      (Word (.ofNat 64 (receive data.length [exObject]).length) (o.writeData + 16#64) ⋆ Eq ((receive data.length [exObject] ++ []).At buf)))))
    q10 hdf (mem_perm m11 (by rw [hT, hhd, hp, hn, Handle, hrec, hobj]; ac_rfl)) fun s _ hpc hret => ⟨hpc, _, ⟨[exObject], [], 0xce#64, by rw [hrec, h8]; decide +kernel, fun _ => ⟨exUrl, hf c1, fun req hreq => ?_⟩, rfl⟩, hret⟩
  have hlines : lines = [rangeLine 0 7] := by
    rcases hsl with ⟨h0, -⟩ | ⟨-, h1⟩
    · exact absurd (h0.symm.trans c2) (by decide)
    · exact h1
  rw [hlines] at hreq
  obtain ⟨a1, a2⟩ := exAnswer req hreq
  exact ⟨by rw [a1]; rfl, by rw [CurlDelivers, a2]; simp⟩

/-! ### The header list -/

/-- `cmpb c, i(%rsi)` and `jne Sdone` at instruction `k`. -/
def CmpAt (k i : Nat) (c : UInt8) : Prop :=
  ∀ (t : MachineData) (post : MachineState → Prop) (v : BitVec 8) (R : Mem 64 → Prop),
    (t.dmem =⋆ Eq ((Int.toBytes 1 v.toInt).At (t.regs.rsi.toBitVec + .ofNat 64 i)) ⋆ R) →
    (v = c.toBitVec → ∀ u : MachineData, u.regs = t.regs → u.df = t.df → u.dmem = t.dmem → Runs (Link standins) u (pcAt (Link standins) (k + 2)) post) →
    (v ≠ c.toBitVec → ∀ u : MachineData, u.regs = t.regs → u.df = t.df → u.dmem = t.dmem → Runs (Link standins) u (pcAt (Link standins) 412) post) →
    Runs (Link standins) t (pcAt (Link standins) k) post

/-- Such comparisons one after the other. -/
def CmpsAt : Nat → Nat → List UInt8 → Prop
  | _, _, [] => True
  | k, i, c :: cs => CmpAt k i c ∧ CmpsAt (k + 2) (i + 1) cs

omit [WellFormedLayout (readRangeAsm ++ Link standins)] in
theorem byte_int (x : UInt8) : Int.toBytes 1 x.toBitVec.toInt = [x] := by
  have h : ∀ v : BitVec 8, Int.toBytes 1 v.toInt = [UInt8.ofBitVec v] := by decide +kernel
  exact h x.toBitVec

/-- One comparison: the byte `x` after `pre`. -/
theorem cmp_byte {k i : Nat} {c x : UInt8} (hc : CmpAt k i c) (pre tl : List UInt8) (hi : pre.length = i)
    (hl : (pre ++ x :: tl).length < 2 ^ 64) (t : MachineData) (post : MachineState → Prop) (T : Mem 64 → Prop)
    (hm : t.dmem =⋆ Eq ((pre ++ x :: tl).At t.regs.rsi.toBitVec) ⋆ T)
    (h1 : x = c → ∀ u : MachineData, u.regs = t.regs → u.df = t.df → u.dmem = t.dmem → Runs (Link standins) u (pcAt (Link standins) (k + 2)) post)
    (h2 : ∀ u : MachineData, u.regs = t.regs → u.df = t.df → u.dmem = t.dmem → Runs (Link standins) u (pcAt (Link standins) 412) post) :
    Runs (Link standins) t (pcAt (Link standins) k) post := by
  simp only [List.length_append, List.length_cons] at hl
  have hs : Eq ((pre ++ x :: tl).At t.regs.rsi.toBitVec) = Eq (pre.At t.regs.rsi.toBitVec) ⋆ (Eq ((Int.toBytes 1 x.toBitVec.toInt).At (t.regs.rsi.toBitVec + .ofNat 64 i)) ⋆ Eq (tl.At (t.regs.rsi.toBitVec + .ofNat 64 i + .ofNat 64 1))) := by
    rw [byte_int, at_append _ _ _ (by simp; omega), hi, show x :: tl = [x] ++ tl from rfl, at_append [x] tl _ (by simp; omega)]; rfl
  rw [hs] at hm
  exact hc t post x.toBitVec (Eq (pre.At t.regs.rsi.toBitVec) ⋆ (Eq (tl.At (t.regs.rsi.toBitVec + .ofNat 64 i + .ofNat 64 1)) ⋆ T)) (mem_perm hm (by ac_rfl))
    (fun h => h1 (UInt8.toBitVec_inj.mp h)) (fun _ => h2)

/-- If all comparisons succeed, the string goes on with the bytes `cs`. -/
theorem cmp_bytes (post : MachineState → Prop) (T : Mem 64 → Prop) (line pad : List UInt8) (hl : (line ++ 0 :: pad).length < 2 ^ 64) :
    ∀ (cs : List UInt8) (k : Nat) (pre rest : List UInt8), CmpsAt k pre.length cs → 0 ∉ cs → line = pre ++ rest →
    ∀ t : MachineData, (t.dmem =⋆ Eq ((line ++ 0 :: pad).At t.regs.rsi.toBitVec) ⋆ T) →
    (∀ rest', line = pre ++ cs ++ rest' → ∀ u : MachineData, u.regs = t.regs → u.df = t.df → u.dmem = t.dmem → Runs (Link standins) u (pcAt (Link standins) (k + 2 * cs.length)) post) →
    (∀ u : MachineData, u.regs = t.regs → u.df = t.df → u.dmem = t.dmem → Runs (Link standins) u (pcAt (Link standins) 412) post) →
    Runs (Link standins) t (pcAt (Link standins) k) post
  | [], k, pre, rest, _, _, hr, t, _, h1, _ => h1 rest (by rw [hr, List.append_nil]) t rfl rfl rfl
  | c :: cs, k, pre, rest, hc, h0, hr, t, hm, h1, h2 => by
    obtain ⟨x, tl, hx⟩ : ∃ x tl, rest ++ 0 :: pad = x :: tl := by cases rest with | nil => exact ⟨_, _, rfl⟩ | cons x tl => exact ⟨_, _, rfl⟩
    have hL : line ++ 0 :: pad = pre ++ x :: tl := by rw [hr, List.append_assoc, hx]
    refine cmp_byte hc.1 pre tl rfl (by rw [← hL]; exact hl) t post T (by rw [← hL]; exact hm) (fun hxc u ur ud um => ?_) h2
    cases rest with
    | nil => exact absurd (by rw [← hxc]; exact (List.cons.inj hx).1) (fun h : 0 = c => h0 (by rw [h]; exact List.mem_cons_self))
    | cons y rest =>
      have hy : y = c := (List.cons.inj hx).1.trans hxc
      refine cmp_bytes post T line pad hl cs (k + 2) (pre ++ [c]) rest (by rw [List.length_append]; exact hc.2) (fun h => h0 (List.mem_cons_of_mem _ h)) (by rw [hr, hy]; simp) u (by rw [ur, um]; exact hm)
        (fun rest' h v vr vd vm => ?_) (fun v vr vd vm => h2 v (vr.trans ur) (vd.trans ud) (vm.trans um))
      have := h1 rest' (by rw [h]; simp) v (vr.trans ur) (vd.trans ud) (vm.trans um)
      rwa [show k + 2 * (c :: cs).length = k + 2 + 2 * cs.length by rw [List.length_cons]; omega] at this

/-- The one header line the stand-in accepts. -/
theorem append_cmps : CmpsAt 508 0 [0x52, 0x61, 0x6e, 0x67, 0x65, 0x3a, 0x20, 0x62, 0x79, 0x74, 0x65, 0x73, 0x3d, 0x30, 0x2d, 0x37] :=
  ⟨fun t post v R hm => cmp508 t post v R (by rw [show t.regs.rsi.toBitVec + .ofNat 64 0 = t.regs.rsi.toBitVec from BitVec.add_zero _] at hm; exact hm),
   cmp510, cmp512, cmp514, cmp516, cmp518, cmp520, cmp522, cmp524, cmp526, cmp528, cmp530, cmp532, cmp534, cmp536, cmp538, trivial⟩

theorem standin_append (d : Nat) (lines : List (List UInt8)) (line pad : List UInt8) (hz : 0 ∉ line) :
    FnAt (Link standins) standinWorld.lib d (entry (Link standins) "curl_slist_append")
    (fun t P => P = standinWorld.Slist t.regs.rdi.toBitVec lines ⋆ Eq ((line ++ 0 :: pad).At t.regs.rsi.toBitVec))
    (fun t s Q => Q = (if s.regs.rax.toBitVec = 0#64 then standinWorld.Slist t.regs.rdi.toBitVec lines
      else standinWorld.Slist s.regs.rax.toBitVec (lines ++ [line])) ⋆ Eq ((line ++ 0 :: pad).At t.regs.rsi.toBitVec)) := by
  rintro t ra P R rfl ⟨-, hdf, hm⟩
  rw [entry_at (k := 504) rfl, pc504]
  obtain ⟨hsl, -⟩ := sep_fact (mem_perm (Q := standinWorld.Slist t.regs.rdi.toBitVec lines ⋆ (Eq ((line ++ 0 :: pad).At t.regs.rsi.toBitVec) ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve d t.regs.rsp.toBitVec ⋆ (standinWorld.lib ⋆ R))))) hm (by ac_rfl))
  rw [slist_eq hsl] at hm
  have m1 : t.dmem =⋆ Eq ((line ++ 0 :: pad).At t.regs.rsi.toBitVec) ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve d t.regs.rsp.toBitVec ⋆ (standinWorld.lib ⋆ R))) :=
    mem_perm hm (by rw [emp_sep]; ac_rfl)
  have hl := fits m1
  -- it returns null
  have bad : ∀ s : MachineData, Still t s → s.dmem = t.dmem → s.regs.rax.toBitVec = 0#64 → Runs (Link standins) s (pcAt (Link standins) 412) fun st => st.pc = ra ∧
      ∃ Q, Q = (if st.data.regs.rax.toBitVec = 0#64 then standinWorld.Slist t.regs.rdi.toBitVec lines
        else standinWorld.Slist st.data.regs.rax.toBitVec (lines ++ [line])) ⋆ Eq ((line ++ 0 :: pad).At t.regs.rsi.toBitVec) ∧
      SysV.Ret d (Q ⋆ (standinWorld.lib ⋆ R)) ra t st.data := fun s hs hms hx =>
    finish ret420 d ra R _ hs hdf (by rw [hms]; exact hm) fun s hr hp hret => ⟨hp, _, by rw [hr, hx, ite_eq_left rfl, slist_eq hsl], hret⟩
  refine cmp505 t _ (fun h0 u ur ud um => ?_) (fun _ u ur ud um => bad u (same (still_refl t), ur, ud) um (by rw [ur]; rfl))
  have q1 : Still t u := same (still_refl t), ur, ud
  have e1 : u.regs.rsi = t.regs.rsi := by rw [ur]
  have x1 : u.regs.rax.toBitVec = 0#64 := by rw [ur]; rfl
  refine cmp_bytes _ (RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve d t.regs.rsp.toBitVec ⋆ (standinWorld.lib ⋆ R))) line pad hl _ 508 [] line append_cmps (by decide) rfl u (by rw [um, e1]; exact m1)
    (fun rest hrest v vr vd vm => ?_) (fun v vr vd vm => bad v (same q1, vr, vd) (vm.trans um) (by rw [vr, x1]))
  have q2 : Still t v := same q1, vr, vd
  obtain ⟨x, tl, hx⟩ : ∃ x tl, rest ++ 0 :: pad = x :: tl := by cases rest with | nil => exact ⟨_, _, rfl⟩ | cons x tl => exact ⟨_, _, rfl⟩
  have hL : line ++ 0 :: pad = [0x52, 0x61, 0x6e, 0x67, 0x65, 0x3a, 0x20, 0x62, 0x79, 0x74, 0x65, 0x73, 0x3d, 0x30, 0x2d, 0x37] ++ x :: tl := by
    rw [hrest, List.append_assoc, hx]; rfl
  refine cmp_byte (k := 540) (i := 16) (c := 0) cmp540 _ tl rfl (by rw [← hL]; exact hl) v _ (RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve d t.regs.rsp.toBitVec ⋆ (standinWorld.lib ⋆ R))) (by rw [← hL, vm, um, vr, e1]; exact m1)
    (fun hx0 w wr wd wm => ?_) (fun w wr wd wm => bad w (same q2, wr, wd) (wm.trans (vm.trans um)) (by rw [wr, vr, x1]))
  have hnil : rest = [] := by
    cases rest with
    | nil => rfl
    | cons y r => exact absurd (by rw [hrest, ← hx0, ← (List.cons.inj hx).1]; simp) hz
  have hline : line = rangeLine 0 7 := by
    rw [hrest, hnil, rangeLine, rangeHeaderBytes, natToBytes_eq 0, natToBytes_eq 7]; decide +kernel
  have hlines : lines = [] := by
    rcases hsl with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · exact absurd (h.symm.trans h0) (by decide)
  refine set542 w _ fun y yr yd ym => ?_
  refine finish ret551 d ra R _ (same (same q2, wr, wd), yr, yd) hdf (by rw [ym, wm, vm, um]; exact hm) fun s hr hp hret => ⟨hp, _, ?_, hret⟩
  have hx1 : s.data.regs.rax.toBitVec = 1#64 := by rw [hr, yr]
  show _ = (if s.data.regs.rax.toBitVec = 0#64 then _ else _) ⋆ _
  rw [hx1, ite_eq_right (by decide), hlines, List.nil_append, slist_eq (.inr ⟨rfl, by rw [hline]⟩)]

/-! ### Making strings -/

omit [WellFormedLayout (readRangeAsm ++ Link standins)] in
theorem back8 (v : BitVec 64) : v + 8#64 + 0xfffffffffffffff8#64 = v := by bv_omega

omit [WellFormedLayout (readRangeAsm ++ Link standins)] in
/-- A string whose stored size is 2 has one byte. -/
theorem one_byte {s : List UInt8} (hl : (s ++ [0]).length < 2 ^ 64) (h : BitVec.ofNat 64 (s ++ [0]).length = 2#64) : ∃ x, s = [x] := by
  have := len_small hl (by decide) h
  cases s with
  | nil => simp at this
  | cons x r =>
    cases r with
    | nil => exact ⟨x, rfl⟩
    | cons y r => simp at this

omit [WellFormedLayout (readRangeAsm ++ Link standins)] in
theorem two_bytes (v : BitVec 16) (x c : UInt8) (h : [x] ++ [0] = Int.toBytes 2 v.toInt) (hv : v = c.toBitVec.setWidth 16) : x = c := by
  have e : ∀ c : UInt8, Int.toBytes 2 (c.toBitVec.setWidth 16).toInt = [c, 0] := by
    have e : ∀ c : BitVec 8, Int.toBytes 2 (c.setWidth 16).toInt = [UInt8.ofBitVec c, 0] := by decide +kernel
    exact fun c => e c.toBitVec
  rw [hv, e] at h
  exact (List.cons.inj h).1

theorem standin_asprintf (d : Nat) (a b c pad : List UInt8) (hc0 : 0 ∉ c) : FnAt (Link standins) standinWorld.lib d (entry (Link standins) "asprintf")
    (fun t P => standinWorld.Lit t.regs.rsi.toBitVec (ascii "https://%s.s3.%s.amazonaws.com/%s") ∧
      P = Word 0#64 t.regs.rdi.toBitVec ⋆ (MStr standinWorld t.regs.rdx.toBitVec a ⋆ (MStr standinWorld t.regs.rcx.toBitVec b ⋆
        Eq ((c ++ 0 :: pad).At t.regs.r8.toBitVec))))
    (fun t _ Q => ∃ p url, (url = none ∨ url = some (ascii "https://" ++ a ++ ascii ".s3." ++ b ++ ascii ".amazonaws.com/" ++ c)) ∧
      Q = Word p t.regs.rdi.toBitVec ⋆ (OStr standinWorld p url ⋆ (MStr standinWorld t.regs.rdx.toBitVec a ⋆ (MStr standinWorld t.regs.rcx.toBitVec b ⋆
        Eq ((c ++ 0 :: pad).At t.regs.r8.toBitVec))))) := by
  rintro t ra P R ⟨-, rfl⟩ ⟨-, hdf, hm⟩
  rw [entry_at (k := 414) rfl, pc414]
  obtain ⟨T, hT⟩ : ∃ T, T = RetCell ra t.regs.rsp.toBitVec ⋆ Reserve d t.regs.rsp.toBitVec ⋆ R := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = Eq ((c ++ 0 :: pad).At t.regs.r8.toBitVec) := ⟨_, rfl⟩
  obtain ⟨di, hdi⟩ : ∃ di, di = t.regs.rdi.toBitVec := ⟨_, rfl⟩
  have m0 : t.dmem =⋆ MStr standinWorld t.regs.rdx.toBitVec a ⋆ (MStr standinWorld t.regs.rcx.toBitVec b ⋆ (Word 0#64 di ⋆ (C ⋆ (standinWorld.lib ⋆ T)))) :=
    mem_perm hm (by rw [hT, hC, hdi]; ac_rfl)
  have hd := (sep_fact m0).1
  have hc := (sep_fact (mem_perm (Q := MStr standinWorld t.regs.rcx.toBitVec b ⋆ (MStr standinWorld t.regs.rdx.toBitVec a ⋆ (Word 0#64 di ⋆ (C ⋆ (standinWorld.lib ⋆ T))))) m0 (by ac_rfl))).1
  have m1 := m0
  rw [mstr_eq hd, mstr_eq hc] at m1
  obtain ⟨p, hp⟩ : ∃ p, p = t.regs.rdx.toBitVec := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = t.regs.rcx.toBitVec := ⟨_, rfl⟩
  rw [← hp, ← hq] at m1
  -- nothing was allocated
  have bad : ∀ s : MachineData, Still t s → s.dmem = t.dmem → Runs (Link standins) s (pcAt (Link standins) 412) fun st => st.pc = ra ∧
      ∃ Q, (∃ p url, (url = none ∨ url = some (ascii "https://" ++ a ++ ascii ".s3." ++ b ++ ascii ".amazonaws.com/" ++ c)) ∧
        Q = Word p t.regs.rdi.toBitVec ⋆ (OStr standinWorld p url ⋆ (MStr standinWorld t.regs.rdx.toBitVec a ⋆ (MStr standinWorld t.regs.rcx.toBitVec b ⋆
          Eq ((c ++ 0 :: pad).At t.regs.r8.toBitVec))))) ∧ SysV.Ret d (Q ⋆ (standinWorld.lib ⋆ R)) ra t st.data := fun s hs hms =>
    finish ret420 d ra R (Word 0#64 t.regs.rdi.toBitVec ⋆ (OStr standinWorld 0#64 none ⋆ (MStr standinWorld t.regs.rdx.toBitVec a ⋆ (MStr standinWorld t.regs.rcx.toBitVec b ⋆
          Eq ((c ++ 0 :: pad).At t.regs.r8.toBitVec))))) hs hdf (by rw [hms, no_string, emp_sep]; exact hm) fun s hr hp hret => ⟨hp, _, ⟨0#64, none, .inl rfl, rfl⟩, hret⟩
  obtain ⟨A, hA⟩ : ∃ A, A = Eq ((a ++ [0]).At p) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = Eq ((b ++ [0]).At q) := ⟨_, rfl⟩
  obtain ⟨na, hna⟩ : ∃ n, n = BitVec.ofNat 64 (a ++ [0]).length := ⟨_, rfl⟩
  obtain ⟨nb, hnb⟩ : ∃ n, n = BitVec.ofNat 64 (b ++ [0]).length := ⟨_, rfl⟩
  have m2 : t.dmem =⋆ A ⋆ (Word na (p + 0xfffffffffffffff8#64) ⋆ (B ⋆ (Word nb (q + 0xfffffffffffffff8#64) ⋆ (Word 0#64 di ⋆ (C ⋆ (standinWorld.lib ⋆ T)))))) :=
    mem_perm m1 (by rw [hA, hB, hna, hnb]; ac_rfl)
  have la : (a ++ [0]).length < 2 ^ 64 := fits (by rw [← hA]; exact m2)
  have lb : (b ++ [0]).length < 2 ^ 64 := fits (a := q) (v := na) (b := p + 0xfffffffffffffff8#64) (R := A ⋆ (Word nb (q + 0xfffffffffffffff8#64) ⋆ (Word 0#64 di ⋆ (C ⋆ (standinWorld.lib ⋆ T)))))
    (by rw [← hB]; exact mem_perm m2 (by ac_rfl))
  have lc : (c ++ 0 :: pad).length < 2 ^ 64 := fits (a := t.regs.r8.toBitVec) (v := na) (b := p + 0xfffffffffffffff8#64) (R := A ⋆ (Word nb (q + 0xfffffffffffffff8#64) ⋆ (Word 0#64 di ⋆ (B ⋆ (standinWorld.lib ⋆ T)))))
    (by rw [← hC]; exact mem_perm m2 (by ac_rfl))
  refine cmp415 t _ na (A ⋆ (B ⋆ (Word nb (q + 0xfffffffffffffff8#64) ⋆ (Word 0#64 di ⋆ (C ⋆ (standinWorld.lib ⋆ T)))))) (by rw [← hp]; exact mem_perm m2 (by ac_rfl))
    (fun c1 u1 r1 d1 n1 => ?_) (fun _ w wr wd wm => bad w (same (still_refl t), wr, wd) wm)
  obtain ⟨xa, rfl⟩ := one_byte la (hna.symm.trans c1)
  obtain ⟨va, hva⟩ := bytes_int (w := 16) (n := 2) rfl ([xa] ++ [0]) rfl
  have q1 : Still t u1 := same (still_refl t), r1, d1
  refine cmp417 u1 _ va (Word na (p + 0xfffffffffffffff8#64) ⋆ (B ⋆ (Word nb (q + 0xfffffffffffffff8#64) ⋆ (Word 0#64 di ⋆ (C ⋆ (standinWorld.lib ⋆ T)))))) (by rw [n1, r1, ← hp, ← hva, ← hA]; exact m2)
    (fun c2 u2 r2 d2 n2 => ?_) (fun _ w wr wd wm => bad w (same q1, wr, wd) (wm.trans n1))
  have xa' := two_bytes va xa 0x62 hva c2
  have q2 : Still t u2 := same q1, r2, d2
  have r2 := r2.trans r1
  have n2 := n2.trans n1
  refine cmp419 u2 _ nb (A ⋆ (B ⋆ (Word na (p + 0xfffffffffffffff8#64) ⋆ (Word 0#64 di ⋆ (C ⋆ (standinWorld.lib ⋆ T)))))) (by rw [n2, r2, ← hq]; exact mem_perm m2 (by ac_rfl))
    (fun c3 u3 r3 d3 n3 => ?_) (fun _ w wr wd wm => bad w (same q2, wr, wd) (wm.trans n2))
  obtain ⟨xb, rfl⟩ := one_byte lb (hnb.symm.trans c3)
  obtain ⟨vb, hvb⟩ := bytes_int (w := 16) (n := 2) rfl ([xb] ++ [0]) rfl
  have q3 : Still t u3 := same q2, r3, d3
  have r3 := r3.trans r2
  have n3 := n3.trans n2
  refine cmp421 u3 _ vb (A ⋆ (Word na (p + 0xfffffffffffffff8#64) ⋆ (Word nb (q + 0xfffffffffffffff8#64) ⋆ (Word 0#64 di ⋆ (C ⋆ (standinWorld.lib ⋆ T)))))) (by rw [n3, r3, ← hq, ← hvb, ← hB]; exact mem_perm m2 (by ac_rfl))
    (fun c4 u4 r4 d4 n4 => ?_) (fun _ w wr wd wm => bad w (same q3, wr, wd) (wm.trans n3))
  have xb' := two_bytes vb xb 0x72 hvb c4
  have q4 : Still t u4 := same q3, r4, d4
  have r4 := r4.trans r3
  have n4 := n4.trans n3
  -- the key, one byte at a time
  obtain ⟨x, tl, hx⟩ : ∃ x tl, c ++ 0 :: pad = x :: tl := by cases c with | nil => exact ⟨_, _, rfl⟩ | cons x tl => exact ⟨_, _, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = A ⋆ (Word na (p + 0xfffffffffffffff8#64) ⋆ (B ⋆ (Word nb (q + 0xfffffffffffffff8#64) ⋆ (Word 0#64 di ⋆ (standinWorld.lib ⋆ T))))) := ⟨_, rfl⟩
  have m3 : t.dmem =⋆ Eq ((x :: tl).At t.regs.r8.toBitVec) ⋆ G := mem_perm m2 (by rw [hG, ← hx, ← hC]; ac_rfl)
  rw [hx] at lc
  rw [show x :: tl = [x] ++ tl from rfl, at_append [x] tl _ (by simp at lc ⊢; omega), ← byte_int x] at m3
  refine cmp423 u4 _ x.toBitVec (Eq (tl.At (t.regs.r8.toBitVec + 1#64)) ⋆ G) (by rw [n4, r4]; exact mem_perm m3 (by rw [show (Int.toBytes 1 x.toBitVec.toInt).length = 1 from Int.toBytes_length 1 _]; ac_rfl))
    (fun c5 u5 r5 d5 n5 => ?_) (fun _ w wr wd wm => bad w (same q4, wr, wd) (wm.trans n4))
  have hxk : x = 0x6b := UInt8.toBitVec_inj.mp c5
  have q5 : Still t u5 := same q4, r5, d5
  have r5 := r5.trans r4
  have n5 := n5.trans n4
  obtain ⟨c', rfl⟩ : ∃ c', c = x :: c' := by
    cases c with
    | nil => exact absurd ((List.cons.inj hx).1.trans hxk) (by decide)
    | cons y r => exact ⟨r, by rw [(List.cons.inj hx).1]⟩
  have htl : c' ++ 0 :: pad = tl := (List.cons.inj hx).2
  obtain ⟨y, tl', hy⟩ : ∃ y tl', tl = y :: tl' := by rw [← htl]; cases c' with | nil => exact ⟨_, _, rfl⟩ | cons x tl => exact ⟨_, _, rfl⟩
  rw [hy] at m3 lc
  rw [show y :: tl' = [y] ++ tl' from rfl, at_append [y] tl' _ (by simp at lc ⊢; omega), ← byte_int y, show (Int.toBytes 1 x.toBitVec.toInt).length = 1 from Int.toBytes_length 1 _] at m3
  obtain ⟨Y, hY⟩ : ∃ Y, Y = Eq (tl'.At (t.regs.r8.toBitVec + .ofNat 64 1 + .ofNat 64 (Int.toBytes 1 y.toBitVec.toInt).length)) := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = Eq ((Int.toBytes 1 x.toBitVec.toInt).At t.regs.r8.toBitVec) := ⟨_, rfl⟩
  rw [← hY, ← hX] at m3
  refine cmp425 u5 _ y.toBitVec (X ⋆ (Y ⋆ G)) (by rw [n5, r5]; exact mem_perm m3 (by ac_rfl))
    (fun c6 u6 r6 d6 n6 => ?_) (fun _ w wr wd wm => bad w (same q5, wr, wd) (wm.trans n5))
  have hy0 : y = 0 := UInt8.toBitVec_inj.mp c6
  have hc' : c' = [] := by
    cases c' with
    | nil => rfl
    | cons z r => exact absurd (by rw [← hy0, ← (List.cons.inj (htl.trans hy)).1]; simp) hc0
  have q6 : Still t u6 := same q5, r6, d6
  have r6 := r6.trans r5
  have n6 := n6.trans n5
  -- take a block
  obtain ⟨W, hW⟩ : ∃ W, W = MStr standinWorld t.regs.rdx.toBitVec [xa] ⋆ (MStr standinWorld t.regs.rcx.toBitVec [xb] ⋆ C) := ⟨_, rfl⟩
  obtain ⟨L, m4, hL⟩ := lib_open (mem_perm (Q := standinWorld.lib ⋆ (W ⋆ (Word 0#64 di ⋆ T))) m0 (by rw [hW]; ac_rfl))
  obtain ⟨v, ⟨B0, m5, -⟩, hfree⟩ := arena_open m4
  refine arena2 u6 _ v (B0 ⋆ (L ⋆ (W ⋆ (Word 0#64 di ⋆ T)))) (by rw [n6]; exact m5)
    (fun _ w wr wd wm => bad w (same q6, wr, wd) (wm.trans n6)) (fun hv u7 r7 d7 n7 => ?_)
  obtain ⟨hv0, B1, m6, hback⟩ := hfree hv
  have q7 : Still t u7 := same q6, r7, d7
  have n7 := n7.trans n6
  refine take2 u7 _ v (Free v ⋆ (B1 ⋆ (L ⋆ (W ⋆ (Word 0#64 di ⋆ T))))) (by rw [r7]) (by rw [n7]; exact m6) fun u8 r8 d8 m8 => ?_
  have q8 : Still t u8 := same q7, r8, d8
  have x8 : u8.regs.rax.toBitVec = v + 8#64 := by rw [r8, r7]
  have i8 : u8.regs.rdi = t.regs.rdi := by rw [r8]; show u7.regs.rdi = _; rw [r7]; show u6.regs.rdi = _; rw [r6]
  rw [show u7.regs.rax.toBitVec = v from by rw [r7]] at m8
  have m9 : u8.dmem =⋆ Free v ⋆ (standinWorld.lib ⋆ (W ⋆ (Word 0#64 di ⋆ T))) := by
    rw [← hL]
    exact mem_perm (sep_mono (P := Word (v + 0x40#64) 0x102340#64 ⋆ B1) hback (fun _ h => h) (mem_perm (Q := (Word (v + 0x40#64) 0x102340#64 ⋆ B1) ⋆ (Free v ⋆ (L ⋆ (W ⋆ (Word 0#64 di ⋆ T))))) m8 (by ac_rfl))) (by ac_rfl)
  obtain ⟨M, hM⟩ : ∃ M, M = standinWorld.lib ⋆ (W ⋆ (Word 0#64 di ⋆ T)) := ⟨_, rfl⟩
  rw [← hM, Free] at m9
  have s1 : v + 8#64 + 8#64 = v + 16#64 := add_add v _ _ _ rfl
  have s2 : v + 8#64 + 16#64 = v + 24#64 := add_add v _ _ _ rfl
  have s3 : v + 8#64 + 24#64 = v + 32#64 := add_add v _ _ _ rfl
  refine put434 u8 _ (Owned 8 (v + 8#64) ⋆ (Owned 8 (v + 16#64) ⋆ (Owned 8 (v + 24#64) ⋆ (Owned 8 (v + 32#64) ⋆ (Owned 24 (v + 40#64) ⋆ M))))) (by rw [x8, back8]; exact mem_perm m9 (by ac_rfl)) fun u9 r9 d9 m9 => ?_
  rw [x8, back8] at m9
  have q9 : Still t u9 := same q8, r9, d9
  have x9 : u9.regs.rax.toBitVec = v + 8#64 := by rw [r9, x8]
  have i9 : u9.regs.rdi = t.regs.rdi := by rw [r9, i8]
  refine put435 u9 _ (Word 0x1f#64 v ⋆ (Owned 8 (v + 16#64) ⋆ (Owned 8 (v + 24#64) ⋆ (Owned 8 (v + 32#64) ⋆ (Owned 24 (v + 40#64) ⋆ M))))) (by rw [x9]; exact mem_perm m9 (by ac_rfl)) fun u10 r10 d10 m10 => ?_
  rw [x9] at m10
  have q10 : Still t u10 := same q9, r10, d10
  have x10 : u10.regs.rax.toBitVec = v + 8#64 := by rw [r10]; exact x9
  have i10 : u10.regs.rdi = t.regs.rdi := by rw [r10]; exact i9
  refine put437 u10 _ (Word 0x1f#64 v ⋆ (Word 0x2f2f3a7370747468#64 (v + 8#64) ⋆ (Owned 8 (v + 24#64) ⋆ (Owned 8 (v + 32#64) ⋆ (Owned 24 (v + 40#64) ⋆ M))))) (by rw [x10, s1]; exact mem_perm m10 (by ac_rfl)) fun u11 r11 d11 m11 => ?_
  rw [x10, s1] at m11
  have q11 : Still t u11 := same q10, r11, d11
  have x11 : u11.regs.rax.toBitVec = v + 8#64 := by rw [r11]; exact x10
  have i11 : u11.regs.rdi = t.regs.rdi := by rw [r11]; exact i10
  refine put439 u11 _ (Word 0x1f#64 v ⋆ (Word 0x2f2f3a7370747468#64 (v + 8#64) ⋆ (Word 0x612e722e33732e62#64 (v + 16#64) ⋆ (Owned 8 (v + 32#64) ⋆ (Owned 24 (v + 40#64) ⋆ M))))) (by rw [x11, s2]; exact mem_perm m11 (by ac_rfl)) fun u12 r12 d12 m12 => ?_
  rw [x11, s2] at m12
  have q12 : Still t u12 := same q11, r12, d12
  have x12 : u12.regs.rax.toBitVec = v + 8#64 := by rw [r12]; exact x11
  have i12 : u12.regs.rdi = t.regs.rdi := by rw [r12]; exact i11
  refine put441 u12 _ (Word 0x1f#64 v ⋆ (Word 0x2f2f3a7370747468#64 (v + 8#64) ⋆ (Word 0x612e722e33732e62#64 (v + 16#64) ⋆ (Word 0x7377616e6f7a616d#64 (v + 24#64) ⋆ (Owned 24 (v + 40#64) ⋆ M))))) (by rw [x12, s3]; exact mem_perm m12 (by ac_rfl)) fun u13 r13 d13 m13 => ?_
  rw [x12, s3] at m13
  have q13 : Still t u13 := same q12, r13, d13
  have x13 : u13.regs.rax.toBitVec = v + 8#64 := by rw [r13]; exact x12
  have i13 : u13.regs.rdi = t.regs.rdi := by rw [r13]; exact i12
  obtain ⟨D, hD⟩ : ∃ D, D = Word 0x2f2f3a7370747468#64 (v + 8#64) ⋆ (Word 0x612e722e33732e62#64 (v + 16#64) ⋆ (Word 0x7377616e6f7a616d#64 (v + 24#64) ⋆ Word 0x6b2f6d6f632e#64 (v + 32#64))) := ⟨_, rfl⟩
  refine put443 u13 _ (Word 0x1f#64 v ⋆ (D ⋆ (Owned 24 (v + 40#64) ⋆ (standinWorld.lib ⋆ (W ⋆ T))))) (by rw [i13, ← hdi]; exact word_owned (v := 0#64) (mem_perm m13 (by rw [hM, hD]; ac_rfl))) fun u14 r14 d14 m14 => ?_
  rw [x13, i13, ← hdi] at m14
  have hurl : D = Eq ((exUrl ++ [0]).At (v + 8#64)) ⋆ Eq ([(0 : UInt8)].At (v + 8#64 + 31#64)) := by
    have l := Int.toBytes_length
    have e : Int.toBytes 8 (0x2f2f3a7370747468#64).toInt ++ (Int.toBytes 8 (0x612e722e33732e62#64).toInt ++ (Int.toBytes 8 (0x7377616e6f7a616d#64).toInt ++ Int.toBytes 8 (0x6b2f6d6f632e#64).toInt)) = (exUrl ++ [0]) ++ [0] := by decide +kernel
    have le : (exUrl ++ [0]).length = 31 := by decide +kernel
    have := at_append (exUrl ++ [0]) [0] (v + 8#64) (by rw [le]; decide)
    rw [← e, at_append _ _ _ (by simp [l]), at_append _ _ _ (by simp [l]), at_append _ _ _ (by simp [l])] at this
    simp only [l, le] at this
    rw [hD, ← this, ← s3, ← s2, ← s1, add_add (v + 8#64) (.ofNat 64 8) (.ofNat 64 8) 16#64 rfl, add_add (v + 8#64) 16#64 (.ofNat 64 8) 24#64 rfl]
  have le : (exUrl ++ [0]).length = 31 := by decide +kernel
  have hstr : OStr standinWorld (v + 8#64) (some exUrl) = Eq ((exUrl ++ [0]).At (v + 8#64)) ⋆ Word 0x1f#64 v := by
    rw [show OStr standinWorld (v + 8#64) (some exUrl) = MStr standinWorld (v + 8#64) exUrl from rfl, mstr_eq hv0, back8, le]
  have m15 := absorb (P := Eq ([(0 : UInt8)].At (v + 8#64 + 31#64)) ⋆ Owned 24 (v + 40#64)) (Q := Word (v + 8#64) di ⋆ (OStr standinWorld (v + 8#64) (some exUrl) ⋆ W)) (R := T)
    (mem_perm m14 (by rw [hstr, hurl]; ac_rfl))
  refine finish ret452 d ra R (Word (v + 8#64) t.regs.rdi.toBitVec ⋆ (OStr standinWorld (v + 8#64) (some exUrl) ⋆ (MStr standinWorld t.regs.rdx.toBitVec [xa] ⋆ (MStr standinWorld t.regs.rcx.toBitVec [xb] ⋆
      Eq ((x :: c' ++ 0 :: pad).At t.regs.r8.toBitVec))))) (same q13, r14, d14) hdf (mem_perm m15 (by rw [hT, hW, hC, hdi]; ac_rfl))
    fun s _ hpc hret => ⟨hpc, _, ⟨v + 8#64, some exUrl, .inr ?_, rfl⟩, hret⟩
  rw [xa', xb', hxk, hc']; exact congrArg some (by decide +kernel)

end

end LeanS3Kraken.Refinement
