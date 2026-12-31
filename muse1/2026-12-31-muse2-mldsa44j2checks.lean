import EthLib.Execution.Proofs.Evm.Logic.Rules
import EthLib.Execution.Proofs.Evm.Logic.Stack
import EthLib.Execution.Proofs.Evm.Logic.NatCode
import EthLib.Execution.Proofs.Evm.Logic.LessGas
import EthLib.Execution.Proofs.Evm.Logic.Region
import EthLib.Execution.Proofs.Evm.Logic.Symbolic
import EthLib.Execution.Proofs.Evm.Logic.Copy
import Mathlib.Tactic

/-!
# MLDSA44J2Checks unit bytecode on every call data: exact gas and the mismatch word

The runtime code of `units/MLDSA44J2Checks.hex` from
`nconsigny/evm-pq-verifiers@1329b29` (784 bytes) runs straight through: no jump,
constant memory offsets, and a fixed 32-byte output.

A small symbolic analysis follows the code opcode by opcode: the stack words as
expressions over call-data words, the memory ranges that call-data copies fill,
the memory size and the price of each opcode. Each step of the analysis is
proved sound against the rules of EthLib's interpreter, and the kernel runs the
whole analysis on the code. The output word is the unit's mismatch accumulator:
it is zero exactly when every compared pair of call-data words agrees on the
lanes the unit compares.
-/
namespace Mldsa44J2
open EthLib.Base (Fork U256)
open EthLib.Execution.Evm EthLib.Execution.Evm.Logic GasCosts

inductive E where
  | const (v : U256)
  | cd (o : Nat)
  | and (a b : E)
  | or (a b : E)
  | xor (a b : E)
  | shl (a b : E)
  | shr (a b : E)
deriving DecidableEq

def eval (cd : ByteArray) : E → U256
  | .const v => v
  | .cd o => loadWord cd o 32
  | .and a b => eval cd a &&& eval cd b
  | .or a b => eval cd a ||| eval cd b
  | .xor a b => eval cd a ^^^ eval cd b
  | .shl a b => bitwiseShl (eval cd a) (eval cd b)
  | .shr a b => bitwiseShr (eval cd a) (eval cd b)

abbrev Region := Nat × Nat × Nat

def lookup : List Region → Nat → Option Nat
  | [], _ => none
  | (s, c, l) :: rs, o => if s ≤ o ∧ o + 32 ≤ s + l then some (c + (o - s)) else lookup rs o

def apartAll (s z : Nat) : List Region → Bool
  | [] => true
  | (a, _, l) :: rs => (s + z ≤ a || a + l ≤ s) && apartAll s z rs

def op (n size pc b : Nat) (as : List E) (rs : List Region) (out : Option E) (msz : Nat) :
    Option (Nat × List E × List Region × Option E × Nat × Nat) :=
  if b = 0x16 ∨ b = 0x17 ∨ b = 0x18 ∨ b = 0x1b ∨ b = 0x1c then
    match as with
    | x :: y :: r =>
      some (pc + 1, (if b = 0x16 then E.and x y else if b = 0x17 then E.or x y
        else if b = 0x18 then E.xor x y else if b = 0x1b then E.shl x y else E.shr x y) :: r,
        rs, out, msz, 3)
    | _ => none
  else if b = 0x35 then
    match as with
    | .const o :: r => some (pc + 1, E.cd o.toNat :: r, rs, out, msz, 3)
    | _ => none
  else if b = 0x37 then
    match as with
    | .const s :: .const o :: .const z :: r =>
      if 32 ≤ s.toNat ∧ apartAll s.toNat z.toNat rs = true ∧
          s.toNat + z.toNat ≤ msz + (extendMemory msz [(s, z)]).expandBy then
        some (pc + 1, r, (s.toNat, o.toNat, z.toNat) :: rs, out,
          msz + (extendMemory msz [(s, z)]).expandBy,
          3 + 3 * wordCount z.toNat + (extendMemory msz [(s, z)]).cost)
      else none
    | _ => none
  else if b = 0x50 then
    match as with | _ :: r => some (pc + 1, r, rs, out, msz, 2) | [] => none
  else if b = 0x51 then
    match as with
    | .const s :: r =>
      match lookup rs s.toNat with
      | some c => some (pc + 1, E.cd c :: r, rs, out,
          msz + (extendMemory msz [(s, 32)]).expandBy, 3 + (extendMemory msz [(s, 32)]).cost)
      | none => none
    | _ => none
  else if b = 0x52 then
    match as with
    | .const s :: v :: r =>
      if s.toNat = 0 ∧ 32 ≤ msz + (extendMemory msz [(s, 32)]).expandBy then
        some (pc + 1, r, rs, some v, msz + (extendMemory msz [(s, 32)]).expandBy,
          3 + (extendMemory msz [(s, 32)]).cost)
      else none
    | _ => none
  else if b = 0x5f then
    if as.length < 1024 then some (pc + 1, E.const 0 :: as, rs, out, msz, 2) else none
  else if 0x60 ≤ b ∧ b ≤ 0x7f then
    if pc + (b - 0x5f) < size ∧ as.length < 1024 then
      some (pc + (1 + (b - 0x5f)),
        E.const (BitVec.ofNat 256 (n >>> (8 * (size - 1 - (pc + (b - 0x5f)))) % 256 ^ (b - 0x5f))) :: as,
        rs, out, msz, 3)
    else none
  else if 0x80 ≤ b ∧ b ≤ 0x8f then
    match as[b - 0x80]? with
    | some a => if as.length < 1024 then some (pc + 1, a :: as, rs, out, msz, 3) else none
    | none => none
  else if 0x90 ≤ b ∧ b ≤ 0x9f then
    match as with
    | t :: r =>
      match r[b - 0x90]? with
      | some x => some (pc + 1, x :: r.set (b - 0x90) t, rs, out, msz, 3)
      | none => none
    | [] => none
  else none

def step1 (n size pc : Nat) (as : List E) (rs : List Region) (out : Option E) (msz : Nat) :
    Option (Nat × List E × List Region × Option E × Nat × Nat) :=
  if pc < size then op n size pc (NatCode.natByte n size pc).toNat as rs out msz else none

def run (n size : Nat) : Nat → Nat → List E → List Region → Option E → Nat →
    Option (Nat × Nat × E)
  | 0, _, _, _, _, _ => none
  | f + 1, pc, as, rs, out, msz =>
    if pc < size ∧ (NatCode.natByte n size pc).toNat = 0xf3 then
      match as, out with
      | .const s :: .const l :: _, some e =>
        if s.toNat = 0 ∧ l.toNat = 32 ∧
            s.toNat + l.toNat ≤ msz + (extendMemory msz [(s, l)]).expandBy then
          some ((extendMemory msz [(s, l)]).cost, l.toNat, e)
        else none
      | _, _ => none
    else
      match step1 n size pc as rs out msz with
      | some (pc', as', rs', out', msz', c) =>
        (run n size f pc' as' rs' out' msz').map fun r => (c + r.1, r.2.1, r.2.2)
      | none => none

def codeN : Nat := 0x610320610bcc605837610340610eec6144a037604061122c6107403777ffffffffffffffff000000000000000000000000000000006fffffffffffffffff000000000000000067ffffffffffffffff5f614510518216614628518416176147405185161761096c35186058511817614518518216614630518416176147485185161761098435186078511817614520518216614638518416176147505185161761099c3518609851181761452851821661464051841617614758518516176109b4351860b851181761453051821661464851841617614760518516176109cc351860d851181761453851821661465051841617614768518516176109e4351860f851181761454051821661465851841617614770518516176109fc35186101185118176145485182166146605184161761477851851617610a1435186101385118176145505182166146685184161761478051851617610a2c35186101585118176145585182166146705184161761478851851617610a4435186101785118176145605182166146785184161761479051851617610a5c35186101985118176145685182166146805184161761479851851617610a7435186101b8511817614570518216614688518416176147a051851617610a8c35186101d8511817614578518216614690518416176147a851851617610aa435186101f8511817614580518216614698518416176147b051851617610abc35186102185118176145885182166146a0518416176147b851851617610ad435186102385118176145905182166146a8518416176147c051851617610aec3518610258511817610b0435610278511817610b1c35610298511817610b34356102b8511817610b4c356102d8511817610b64356102f8511817610b7c35610318511817610b9435610338511817610bac3561035851181760401b9250505060585160c01c60c01b60785160c01c60801b1760985160c01c60401b1760b85160c01c1761074051181760d85160c01c60c01b60f85160c01c60801b176101185160c01c60401b176101385160c01c1761076051186101001c175f5260205ff3

def outE : E := (.or (.shr (.const 256) (.xor (.cd 4684) (.or (.shr (.const 192) (.cd 3244)) (.or (.shl (.const 64) (.shr (.const 192) (.cd 3212))) (.or (.shl (.const 128) (.shr (.const 192) (.cd 3180))) (.shl (.const 192) (.shr (.const 192) (.cd 3148)))))))) (.or (.xor (.cd 4652) (.or (.shr (.const 192) (.cd 3116)) (.or (.shl (.const 64) (.shr (.const 192) (.cd 3084))) (.or (.shl (.const 128) (.shr (.const 192) (.cd 3052))) (.shl (.const 192) (.shr (.const 192) (.cd 3020))))))) (.shl (.const 64) (.or (.xor (.cd 3788) (.cd 2988)) (.or (.xor (.cd 3756) (.cd 2964)) (.or (.xor (.cd 3724) (.cd 2940)) (.or (.xor (.cd 3692) (.cd 2916)) (.or (.xor (.cd 3660) (.cd 2892)) (.or (.xor (.cd 3628) (.cd 2868)) (.or (.xor (.cd 3596) (.cd 2844)) (.or (.xor (.cd 3564) (.cd 2820)) (.or (.xor (.cd 3532) (.xor (.cd 2796) (.or (.and (.const 6277101735386680763495507056286727952638980837032266301440) (.cd 4620)) (.or (.and (.const 340282366920938463444927863358058659840) (.cd 4340)) (.and (.const 18446744073709551615) (.cd 4060)))))) (.or (.xor (.cd 3500) (.xor (.cd 2772) (.or (.and (.const 6277101735386680763495507056286727952638980837032266301440) (.cd 4612)) (.or (.and (.const 340282366920938463444927863358058659840) (.cd 4332)) (.and (.const 18446744073709551615) (.cd 4052)))))) (.or (.xor (.cd 3468) (.xor (.cd 2748) (.or (.and (.const 6277101735386680763495507056286727952638980837032266301440) (.cd 4604)) (.or (.and (.const 340282366920938463444927863358058659840) (.cd 4324)) (.and (.const 18446744073709551615) (.cd 4044)))))) (.or (.xor (.cd 3436) (.xor (.cd 2724) (.or (.and (.const 6277101735386680763495507056286727952638980837032266301440) (.cd 4596)) (.or (.and (.const 340282366920938463444927863358058659840) (.cd 4316)) (.and (.const 18446744073709551615) (.cd 4036)))))) (.or (.xor (.cd 3404) (.xor (.cd 2700) (.or (.and (.const 6277101735386680763495507056286727952638980837032266301440) (.cd 4588)) (.or (.and (.const 340282366920938463444927863358058659840) (.cd 4308)) (.and (.const 18446744073709551615) (.cd 4028)))))) (.or (.xor (.cd 3372) (.xor (.cd 2676) (.or (.and (.const 6277101735386680763495507056286727952638980837032266301440) (.cd 4580)) (.or (.and (.const 340282366920938463444927863358058659840) (.cd 4300)) (.and (.const 18446744073709551615) (.cd 4020)))))) (.or (.xor (.cd 3340) (.xor (.cd 2652) (.or (.and (.const 6277101735386680763495507056286727952638980837032266301440) (.cd 4572)) (.or (.and (.const 340282366920938463444927863358058659840) (.cd 4292)) (.and (.const 18446744073709551615) (.cd 4012)))))) (.or (.xor (.cd 3308) (.xor (.cd 2628) (.or (.and (.const 6277101735386680763495507056286727952638980837032266301440) (.cd 4564)) (.or (.and (.const 340282366920938463444927863358058659840) (.cd 4284)) (.and (.const 18446744073709551615) (.cd 4004)))))) (.or (.xor (.cd 3276) (.xor (.cd 2604) (.or (.and (.const 6277101735386680763495507056286727952638980837032266301440) (.cd 4556)) (.or (.and (.const 340282366920938463444927863358058659840) (.cd 4276)) (.and (.const 18446744073709551615) (.cd 3996)))))) (.or (.xor (.cd 3244) (.xor (.cd 2580) (.or (.and (.const 6277101735386680763495507056286727952638980837032266301440) (.cd 4548)) (.or (.and (.const 340282366920938463444927863358058659840) (.cd 4268)) (.and (.const 18446744073709551615) (.cd 3988)))))) (.or (.xor (.cd 3212) (.xor (.cd 2556) (.or (.and (.const 6277101735386680763495507056286727952638980837032266301440) (.cd 4540)) (.or (.and (.const 340282366920938463444927863358058659840) (.cd 4260)) (.and (.const 18446744073709551615) (.cd 3980)))))) (.or (.xor (.cd 3180) (.xor (.cd 2532) (.or (.and (.const 6277101735386680763495507056286727952638980837032266301440) (.cd 4532)) (.or (.and (.const 340282366920938463444927863358058659840) (.cd 4252)) (.and (.const 18446744073709551615) (.cd 3972)))))) (.or (.xor (.cd 3148) (.xor (.cd 2508) (.or (.and (.const 6277101735386680763495507056286727952638980837032266301440) (.cd 4524)) (.or (.and (.const 340282366920938463444927863358058659840) (.cd 4244)) (.and (.const 18446744073709551615) (.cd 3964)))))) (.or (.xor (.cd 3116) (.xor (.cd 2484) (.or (.and (.const 6277101735386680763495507056286727952638980837032266301440) (.cd 4516)) (.or (.and (.const 340282366920938463444927863358058659840) (.cd 4236)) (.and (.const 18446744073709551615) (.cd 3956)))))) (.or (.xor (.cd 3084) (.xor (.cd 2460) (.or (.and (.const 6277101735386680763495507056286727952638980837032266301440) (.cd 4508)) (.or (.and (.const 340282366920938463444927863358058659840) (.cd 4228)) (.and (.const 18446744073709551615) (.cd 3948)))))) (.or (.xor (.cd 3052) (.xor (.cd 2436) (.or (.and (.const 6277101735386680763495507056286727952638980837032266301440) (.cd 4500)) (.or (.and (.const 340282366920938463444927863358058659840) (.cd 4220)) (.and (.const 18446744073709551615) (.cd 3940)))))) (.or (.xor (.cd 3020) (.xor (.cd 2412) (.or (.and (.const 6277101735386680763495507056286727952638980837032266301440) (.cd 4492)) (.or (.and (.const 340282366920938463444927863358058659840) (.cd 4212)) (.and (.const 18446744073709551615) (.cd 3932)))))) (.const 0)))))))))))))))))))))))))))))

theorem run_code : run codeN 784 784 0 [] [] none 0 = some (3996, 32, outE) := by
  decide +kernel

end Mldsa44J2

namespace Mldsa44J2
open EthLib.Base (Fork U256)
open EthLib.Execution.Evm EthLib.Execution.Evm.Logic GasCosts

def Agree (cd : ByteArray) : List E → List U256 → Prop
  | [], [] => True
  | a :: as, v :: vs => eval cd a = v ∧ Agree cd as vs
  | _, _ => False

theorem Agree.length : ∀ {cd : ByteArray} {as : List E} {vs : List U256},
    Agree cd as vs → as.length = vs.length
  | _, [], [], _ => rfl
  | _, _ :: _, _ :: _, h => by simp [Agree.length h.2]
  | _, [], _ :: _, h => h.elim
  | _, _ :: _, [], h => h.elim

theorem Agree.get : ∀ {cd : ByteArray} {as : List E} {vs : List U256} (i : Nat) {a : E},
    Agree cd as vs → as[i]? = some a → ∃ v, vs[i]? = some v ∧ eval cd a = v
  | _, _ :: _, v :: _, 0, _, h, ha => ⟨v, rfl, by simp at ha; exact ha ▸ h.1⟩
  | _, _ :: _, _ :: _, i + 1, _, h, ha => Agree.get i h.2 (by simpa using ha)
  | _, [], [], _, _, _, ha => by simp at ha
  | _, [], _ :: _, _, _, h, _ => h.elim
  | _, _ :: _, [], _, _, h, _ => h.elim

theorem Agree.set : ∀ {cd : ByteArray} {as : List E} {vs : List U256} (i : Nat) {a : E} {v : U256},
    Agree cd as vs → eval cd a = v → Agree cd (as.set i a) (vs.set i v)
  | _, _ :: _, _ :: _, 0, _, _, h, hv => ⟨hv, h.2⟩
  | _, _ :: _, _ :: _, i + 1, _, _, h, hv => ⟨h.1, Agree.set i h.2 hv⟩
  | _, [], [], _, _, _, _, _ => trivial
  | _, [], _ :: _, _, _, _, h, _ => h.elim
  | _, _ :: _, [], _, _, _, h, _ => h.elim

theorem Agree.cons {cd : ByteArray} {a : E} {as : List E} {stack : List U256}
    (h : Agree cd (a :: as) stack) :
    ∃ v vs, stack = v :: vs ∧ eval cd a = v ∧ Agree cd as vs := by
  cases stack with
  | nil => exact h.elim
  | cons v vs => exact ⟨v, vs, rfl, h.1, h.2⟩

def RegionsHold (cd : ByteArray) (memory : ByteArray) (rs : List Region) : Prop :=
  ∀ r ∈ rs, Holds memory r.1 ⟨(bufferRead cd r.2.1 r.2.2).toArray⟩ ∧ 32 ≤ r.1

def OutHolds (cd : ByteArray) (memory : ByteArray) : Option E → Prop
  | none => True
  | some e => Holds memory 0 (wordBytes (eval cd e))

theorem OutHolds.outExtend {cd memory : ByteArray} {out : Option E} (e : Nat)
    (h : OutHolds cd memory out) : OutHolds cd (memoryExtend memory e) out := by
  cases out with
  | none => trivial
  | some e0 => exact Holds.memoryExtend h e

def Ab {fork : Fork} (code : ByteArray) (message : Message fork)
    (state : EthLib.Execution.State.TransactionState) (substate : Substate)
    (returnData : ByteArray) (pc : Nat) (as : List E) (rs : List Region) (out : Option E)
    (msz gas : Nat) (evm : Evm fork Nat) : Prop :=
  ∃ stack memory, At code message pc stack memory gas state substate returnData evm ∧
    Agree message.calldata as stack ∧ memory.size = msz ∧
    RegionsHold message.calldata memory rs ∧ OutHolds message.calldata memory out

variable {fork : Fork} {message : Message fork} {state : EthLib.Execution.State.TransactionState}
  {substate : Substate} {returnData : ByteArray}

theorem byte_of {n size pc k : Nat} (hlt : pc < size) (hb : (NatCode.natByte n size pc).toNat = k) :
    (NatCode.ofNat n size)[pc]'(by rw [NatCode.size_ofNat]; exact hlt) = UInt8.ofNat k := by
  rw [NatCode.getElem_ofNat, ← hb]; simp

theorem lift {code : ByteArray} {pc pc' : Nat} {as as' : List E} {rs rs' : List Region}
    {out out' : Option E} {msz msz' g g' : Nat}
    (h : ∀ stack memory, Agree message.calldata as stack → memory.size = msz →
      RegionsHold message.calldata memory rs → OutHolds message.calldata memory out →
      ∃ stack' memory', Agree message.calldata as' stack' ∧ memory'.size = msz' ∧
        RegionsHold message.calldata memory' rs' ∧ OutHolds message.calldata memory' out' ∧
        HoareGA fork (At code message pc stack memory g state substate returnData)
          (At code message pc' stack' memory' g' state substate returnData)) :
    HoareGA fork (Ab code message state substate returnData pc as rs out msz g)
      (Ab code message state substate returnData pc' as' rs' out' msz' g') := by
  rintro evm ⟨stack, memory, hat, hag, hsz, hreg, hout⟩
  obtain ⟨stack', memory', hag', hsz', hreg', hout', ht⟩ := h stack memory hag hsz hreg hout
  obtain ⟨after, hr, hq⟩ := ht evm hat
  exact ⟨after, hr, stack', memory', hq, hag', hsz', hreg', hout'⟩

def Done {fork : Fork} (message : Message fork) (e : E) (g : Nat)
    (state : EthLib.Execution.State.TransactionState) (substate : Substate)
    (evm : Evm fork Nat) : Prop :=
  evm.running = false ∧ evm.error = none ∧ evm.output = wordBytes (eval message.calldata e) ∧
    evm.gas = g ∧ evm.state = state ∧ evm.substate = substate

theorem Agree.mk {cd : ByteArray} {a : E} {as : List E} {v : U256} {vs : List U256}
    (h : eval cd a = v) (t : Agree cd as vs) : Agree cd (a :: as) (v :: vs) := ⟨h, t⟩

theorem u8_eq {x k : Nat} (h : k ≤ x) : UInt8.ofNat x = Nat.toUInt8 (k + (x - k)) := by
  rw [Nat.add_sub_cancel' h]

theorem u8_add {b k : Nat} (h1 : k ≤ b) :
    UInt8.ofNat b = UInt8.ofNat k + UInt8.ofNat (b - k) := by
  apply UInt8.toNat_inj.mp
  simp only [UInt8.toNat_add, UInt8.toNat_ofNat']
  omega

theorem lookup_spec : ∀ {rs : List Region} {o c : Nat}, lookup rs o = some c →
    ∃ r ∈ rs, r.1 ≤ o ∧ o + 32 ≤ r.1 + r.2.2 ∧ c = r.2.1 + (o - r.1)
  | [], _, _, h => by cases h
  | (s, c0, l) :: rs, o, c, h => by
    unfold lookup at h
    split at h
    · rename_i hle
      cases h
      exact ⟨(s, c0, l), List.mem_cons_self, hle.1, hle.2, rfl⟩
    · obtain ⟨r, hr, h1, h2, h3⟩ := lookup_spec h
      exact ⟨r, List.mem_cons_of_mem _ hr, h1, h2, h3⟩

theorem apartAll_spec : ∀ {rs : List Region} {s z : Nat}, apartAll s z rs = true →
    ∀ r ∈ rs, s + z ≤ r.1 ∨ r.1 + r.2.2 ≤ s
  | [], _, _, _, r, hr => by cases hr
  | (a, c0, l) :: rs, s, z, h, r, hr => by
    unfold apartAll at h
    rw [Bool.and_eq_true] at h
    cases hr with
    | head => simpa using h.1
    | tail _ hr => exact apartAll_spec h.2 r hr

theorem loadWord_region {cd memory : ByteArray} {r : Region} {o : Nat}
    (h : Holds memory r.1 ⟨(bufferRead cd r.2.1 r.2.2).toArray⟩)
    (h1 : r.1 ≤ o) (h2 : o + 32 ≤ r.1 + r.2.2) (e : Nat) :
    loadWord (memoryReadBytes (memoryExtend memory e) o 32) 0 32 =
      loadWord cd (r.2.1 + (o - r.1)) 32 := by
  have hread := (h.memoryExtend e).read (offset := o - r.1) (length := 32) (by
    rw [size_bufferRead]; omega)
  rw [show r.1 + (o - r.1) = o by omega, memoryReadBytes_bufferRead _ (by omega)] at hread
  have h2 := hread.2
  rw [size_bufferRead] at h2
  rw [h2]
  unfold loadWord
  congr 2
  rw [bufferRead_eq]; nth_rewrite 2 [bufferRead_eq]
  apply List.map_congr_left
  intro i hi
  simp only [List.mem_range] at hi
  rw [← bufferBytes_eq, byteAtOrZero_bufferBytes]
  simp [hi]

theorem calldatacopyGA {pc : Nat} {code : ByteArray} {start offset z : U256} {rest : List U256}
    {memory : ByteArray} {gas : Nat}
    (hlt : pc < code.size) (hbyte : code[pc] = 0x37)
    (hgas : 3 + 3 * wordCount z.toNat + (extendMemory memory.size [(start, z)]).cost ≤ gas) :
    HoareGA fork (At code message pc (start :: offset :: z :: rest) memory gas state substate
        returnData)
      (At code message (pc + 1) rest
        (memoryWrite (memoryExtend memory (extendMemory memory.size [(start, z)]).expandBy)
          start.toNat ⟨(bufferRead message.calldata offset.toNat z.toNat).toArray⟩)
        (gas - (3 + 3 * wordCount z.toNat + (extendMemory memory.size [(start, z)]).cost))
        state substate returnData) := by
  apply At.ruleGA hlt hbyte
    (ofByte_of_decode (op := .calldatacopy) rfl (Fork.frontier_le _))
    instruction_calldatacopy (fun _ => rfl)
    (fun evm k => runMono_copyToMemory OPCODE_CALLDATACOPY_BASE evm.message.calldata evm k)
    (fun evm => noAbort_copyToMemory OPCODE_CALLDATACOPY_BASE evm.message.calldata evm)
  rintro evm ⟨hcode, hj, hm, hpc, hst, hmem, hg, hrun', herr, hout, hs, hss, hrd⟩
  have hword : OPCODE_COPY_PER_WORD = 3 := rfl
  have hbase : OPCODE_CALLDATACOPY_BASE = 3 := rfl
  rw [hm, copyToMemory_cons hst]
  dsimp only
  rw [hword, hbase, hmem, hg, charge_nat hgas]
  exact ⟨_, rfl, hcode, hj, hm, by simp [hpc], rfl, rfl, rfl, hrun', herr, hout, hs, hss, hrd⟩


theorem mload_case {n size pc msz g c : Nat} {s : U256} {r : List E} {rs : List Region}
    {out : Option E} (hlt : pc < size)
    (hbv : (NatCode.natByte n size pc).toNat = 0x51) (hlook : lookup rs s.toNat = some c)
    (hg : 3 + (extendMemory msz [(s, 32)]).cost ≤ g) :
    HoareGA fork (Ab (NatCode.ofNat n size) message state substate returnData pc
        (.const s :: r) rs out msz g)
      (Ab (NatCode.ofNat n size) message state substate returnData (pc + 1) (.cd c :: r) rs out
        (msz + (extendMemory msz [(s, 32)]).expandBy)
        (g - (3 + (extendMemory msz [(s, 32)]).cost))) := by
  have hlt' : pc < (NatCode.ofNat n size).size := by rw [NatCode.size_ofNat]; exact hlt
  apply lift
  intro stack memory hag hsz hreg hout
  obtain ⟨xv, rest, rfl, hx, h1⟩ := hag.cons
  obtain rfl : xv = s := hx.symm
  subst hsz
  obtain ⟨reg, hmem, h1o, h2o, hc⟩ := lookup_spec hlook
  have hag' : Agree message.calldata (.cd c :: r)
      (loadWord (memoryReadBytes
        (memoryExtend memory (extendMemory memory.size [(xv, 32)]).expandBy) xv.toNat 32) 0 32 ::
        rest) :=
    Agree.mk (by
      show loadWord message.calldata c 32 = _
      rw [hc]
      exact (loadWord_region (hreg reg hmem).1 h1o h2o _).symm) h1
  have hreg' : RegionsHold message.calldata
      (memoryExtend memory (extendMemory memory.size [(xv, 32)]).expandBy) rs :=
    fun r hr => ⟨(hreg r hr).1.memoryExtend _, (hreg r hr).2⟩
  have hout' : OutHolds message.calldata
      (memoryExtend memory (extendMemory memory.size [(xv, 32)]).expandBy) out :=
    OutHolds.outExtend _ hout
  refine ⟨_, _, hag', size_memoryExtend _ _, hreg', hout', ?_⟩
  exact mloadGA hlt' (byte_of hlt hbv) hg

theorem step_ok {n size pc pc' msz msz' c g : Nat} {as as' : List E} {rs rs' : List Region}
    {out out' : Option E} (hfork : .shapella ≤ fork)
    (h : step1 n size pc as rs out msz = some (pc', as', rs', out', msz', c)) (hg : c ≤ g) :
    HoareGA fork (Ab (NatCode.ofNat n size) message state substate returnData pc as rs out msz g)
      (Ab (NatCode.ofNat n size) message state substate returnData pc' as' rs' out' msz' (g - c)) := by
  unfold step1 at h
  split at h
  case isFalse => cases h
  rename_i hlt
  generalize hbv : (NatCode.natByte n size pc).toNat = b at h
  unfold op at h
  have hlt' : pc < (NatCode.ofNat n size).size := by rw [NatCode.size_ofNat]; exact hlt
  by_cases hb : b = 0x16 ∨ b = 0x17 ∨ b = 0x18 ∨ b = 0x1b ∨ b = 0x1c
  · rw [ite_eq_left hb] at h
    split at h
    case h_2 => cases h
    rename_i x y r
    cases h
    apply lift
    intro stack memory hag hsz hreg hout
    obtain ⟨xv, s1, rfl, hx, h1⟩ := hag.cons
    obtain ⟨yv, rest, rfl, hy, h2⟩ := h1.cons
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · refine ⟨(xv &&& yv) :: rest, memory, Agree.mk ?_ h2, hsz, hreg, hout, ?_⟩
      · change eval message.calldata (E.and x y) = xv &&& yv
        rw [show eval message.calldata (E.and x y) = eval message.calldata x &&& eval message.calldata y from rfl, hx, hy]
      · exact binaryGA hlt' (byte_of hlt hbv)
          (ofByte_of_decode (op := .and) rfl (Fork.frontier_le _)) (instruction_of_stackOnlyStep rfl)
          (fun _ => rfl) hg
    · refine ⟨(xv ||| yv) :: rest, memory, Agree.mk ?_ h2, hsz, hreg, hout, ?_⟩
      · change eval message.calldata (E.or x y) = xv ||| yv
        rw [show eval message.calldata (E.or x y) = eval message.calldata x ||| eval message.calldata y from rfl, hx, hy]
      · exact binaryGA hlt' (byte_of hlt hbv)
          (ofByte_of_decode (op := .or) rfl (Fork.frontier_le _)) (instruction_of_stackOnlyStep rfl)
          (fun _ => rfl) hg
    · refine ⟨(xv ^^^ yv) :: rest, memory, Agree.mk ?_ h2, hsz, hreg, hout, ?_⟩
      · change eval message.calldata (E.xor x y) = xv ^^^ yv
        rw [show eval message.calldata (E.xor x y) = eval message.calldata x ^^^ eval message.calldata y from rfl, hx, hy]
      · exact binaryGA hlt' (byte_of hlt hbv)
          (ofByte_of_decode (op := .xor) rfl (Fork.frontier_le _)) (instruction_of_stackOnlyStep rfl)
          (fun _ => rfl) hg
    · refine ⟨bitwiseShl xv yv :: rest, memory, Agree.mk ?_ h2, hsz, hreg, hout, ?_⟩
      · change eval message.calldata (E.shl x y) = bitwiseShl xv yv
        rw [show eval message.calldata (E.shl x y) =
          bitwiseShl (eval message.calldata x) (eval message.calldata y) from rfl, hx, hy]
      · exact binaryGA hlt' (byte_of hlt hbv)
          (ofByte_of_decode (op := .shl) rfl (Nat.le_trans (by decide) hfork))
          (instruction_of_stackOnlyStep rfl) (fun _ => rfl) hg
    · refine ⟨bitwiseShr xv yv :: rest, memory, Agree.mk ?_ h2, hsz, hreg, hout, ?_⟩
      · change eval message.calldata (E.shr x y) = bitwiseShr xv yv
        rw [show eval message.calldata (E.shr x y) =
          bitwiseShr (eval message.calldata x) (eval message.calldata y) from rfl, hx, hy]
      · exact binaryGA hlt' (byte_of hlt hbv)
          (ofByte_of_decode (op := .shr) rfl (Nat.le_trans (by decide) hfork))
          (instruction_of_stackOnlyStep rfl) (fun _ => rfl) hg
  rw [ite_eq_right hb] at h
  by_cases hb : b = 0x35
  · rw [ite_eq_left hb] at h
    split at h
    case h_2 => cases h
    rename_i o r
    cases h
    apply lift
    intro stack memory hag hsz hreg hout
    obtain ⟨xv, rest, rfl, hx, h1⟩ := hag.cons
    obtain rfl : xv = o := hx.symm
    refine ⟨_, memory, Agree.mk rfl h1, hsz, hreg, hout, ?_⟩
    exact calldataloadGA hlt' (byte_of hlt (hbv.trans hb)) hg
  rw [ite_eq_right hb] at h
  by_cases hb : b = 0x37
  · rw [ite_eq_left hb] at h
    split at h
    case h_2 => cases h
    rename_i s o z r
    split at h
    case isFalse => cases h
    rename_i hfit
    cases h
    apply lift
    intro stack memory hag hsz hreg hout
    obtain ⟨xv, s1, rfl, hx, h1⟩ := hag.cons
    obtain ⟨yv, s2, rfl, hy, h2⟩ := h1.cons
    obtain ⟨wv, rest, rfl, hz, h3⟩ := h2.cons
    obtain rfl : xv = s := hx.symm
    obtain rfl : yv = o := hy.symm
    obtain rfl : wv = z := hz.symm
    subst hsz
    refine ⟨_, _, h3, ?_, ?_, ?_, calldatacopyGA hlt' (byte_of hlt (hbv.trans hb)) hg⟩
    · rw [size_memoryWrite (by rw [size_bufferRead, size_memoryExtend]; exact hfit.2.2),
        size_memoryExtend]
    · intro r hr
      cases hr with
      | head =>
        exact ⟨holds_extend_write (by rw [size_bufferRead]; exact hfit.2.2), hfit.1⟩
      | tail _ hr =>
        obtain ⟨hhold, h32⟩ := hreg r hr
        refine ⟨?_, h32⟩
        have hd := apartAll_spec hfit.2.1 r hr
        exact (hhold.memoryExtend _).memoryWrite_of_disjoint
          (by rw [size_bufferRead, size_memoryExtend]; exact hfit.2.2) (by
            simp only [size_bufferRead]
            rcases hd with hd | hd
            · exact Or.inr hd
            · exact Or.inl (by omega))
    · cases out with
      | none => trivial
      | some e =>
        exact (hout.memoryExtend _).memoryWrite_of_disjoint
          (by rw [size_bufferRead, size_memoryExtend]; exact hfit.2.2) (by
            rw [size_wordBytes, size_bufferRead]; exact Or.inl (by omega))
  rw [ite_eq_right hb] at h
  by_cases hb : b = 0x50
  · rw [ite_eq_left hb] at h
    split at h
    case h_2 => cases h
    cases h
    apply lift
    intro stack memory hag hsz hreg hout
    obtain ⟨xv, rest, rfl, -, h1⟩ := hag.cons
    exact ⟨_, memory, h1, hsz, hreg, hout, popGA hlt' (byte_of hlt (hbv.trans hb)) hg⟩
  rw [ite_eq_right hb] at h
  by_cases hb : b = 0x51
  · rw [ite_eq_left hb] at h
    split at h
    case h_2 => cases h
    rename_i s r
    split at h
    case h_2 => cases h
    rename_i c hlook
    cases h
    exact mload_case hlt (hbv.trans hb) hlook hg
  rw [ite_eq_right hb] at h
  by_cases hb : b = 0x52
  · rw [ite_eq_left hb] at h
    split at h
    case h_2 => cases h
    rename_i s v r
    split at h
    case isFalse => cases h
    rename_i hfit
    cases h
    apply lift
    intro stack memory hag hsz hreg hout
    obtain ⟨xv, s1, rfl, hx, h1⟩ := hag.cons
    obtain ⟨yv, rest, rfl, hy, h2⟩ := h1.cons
    obtain rfl : xv = s := hx.symm
    subst hsz
    refine ⟨rest, memoryWrite (memoryExtend memory (extendMemory memory.size [(xv, 32)]).expandBy)
          xv.toNat (wordBytes yv), h2, ?_, ?_, ?_,
        mstoreGA hlt' (byte_of hlt (hbv.trans hb)) hg⟩
    · rw [size_memoryWrite (by rw [size_wordBytes, size_memoryExtend]; have := hfit.1; omega),
        size_memoryExtend]
    · intro r hr
      obtain ⟨hhold, h32⟩ := hreg r hr
      refine ⟨?_, h32⟩
      exact (hhold.memoryExtend _).memoryWrite_of_disjoint
        (by rw [size_wordBytes, size_memoryExtend]; have := hfit.1; omega) (by
          rw [size_wordBytes, hfit.1]; exact Or.inr (by omega))
    · rw [← hy, hfit.1]
      exact holds_extend_write (by rw [size_wordBytes]; have := hfit.1; omega)
  rw [ite_eq_right hb] at h
  by_cases hb : b = 0x5f
  · rw [ite_eq_left hb] at h
    split at h
    case isFalse => cases h
    rename_i hlen
    cases h
    apply lift
    intro stack memory hag hsz hreg hout
    exact ⟨_, memory, Agree.mk rfl hag, hsz, hreg, hout,
      push0GA hfork hlt' (byte_of hlt (hbv.trans hb)) hg (by rw [← hag.length]; exact hlen)⟩
  rw [ite_eq_right hb] at h
  by_cases hb : 0x60 ≤ b ∧ b ≤ 0x7f
  · rw [ite_eq_left hb] at h
    split at h
    case isFalse => cases h
    rename_i hk
    cases h
    apply lift
    intro stack memory hag hsz hreg hout
    subst hbv
    refine ⟨_, memory, Agree.mk rfl hag, hsz, hreg, hout,
      pushGA (n := ⟨(NatCode.natByte n size pc).toNat - 0x5f, by omega⟩) (by simp; omega) hlt'
        ?_ (decode_push _ (by simp; omega)) (NatCode.pushData_ofNat n size pc _ hk.1) hg
        (by rw [← hag.length]; exact hk.2)⟩
    rw [byte_of hlt rfl]
    exact u8_add (k := 0x5f) (by omega)
  rw [ite_eq_right hb] at h
  by_cases hb : 0x80 ≤ b ∧ b ≤ 0x8f
  · rw [ite_eq_left hb] at h
    split at h
    case h_2 => cases h
    rename_i a ha
    split at h
    case isFalse => cases h
    rename_i hlen
    cases h
    apply lift
    intro stack memory hag hsz hreg hout
    subst hbv
    obtain ⟨v, hv, hav⟩ := hag.get _ ha
    refine ⟨_, memory, Agree.mk hav hag, hsz, hreg, hout,
      dupGA ⟨(NatCode.natByte n size pc).toNat - 0x80, by omega⟩ hlt' ?_ hv hg
        (by rw [← hag.length]; exact hlen)⟩
    rw [byte_of hlt rfl]
    exact u8_eq (k := 0x80) (by omega)
  rw [ite_eq_right hb] at h
  by_cases hb : 0x90 ≤ b ∧ b ≤ 0x9f
  · rw [ite_eq_left hb] at h
    split at h
    case h_2 => cases h
    rename_i t r
    split at h
    case h_2 => cases h
    rename_i a ha
    cases h
    apply lift
    intro stack memory hag hsz hreg hout
    subst hbv
    obtain ⟨top, rest, rfl, htop, h1⟩ := hag.cons
    obtain ⟨v, hv, hav⟩ := h1.get _ ha
    refine ⟨_, memory, Agree.mk hav (h1.set _ htop), hsz, hreg, hout,
      swapGA ⟨(NatCode.natByte n size pc).toNat - 0x90, by omega⟩ hlt' ?_ hv hg⟩
    rw [byte_of hlt rfl]
    exact u8_eq (k := 0x90) (by omega)
  rw [ite_eq_right hb] at h
  cases h

theorem run_ok {n size : Nat} (hfork : .shapella ≤ fork) : ∀ (f pc : Nat) (as : List E)
    (rs : List Region) (out : Option E) (msz C L : Nat) (e : E),
    run n size f pc as rs out msz = some (C, L, e) → ∀ g, C ≤ g →
    SpecGA fork (Ab (NatCode.ofNat n size) message state substate returnData pc as rs out msz g)
      (Done message e (g - C) state substate) := by
  intro f
  induction f with
  | zero => intro pc as rs out msz C L e h; cases h
  | succ f ih =>
    intro pc as rs out msz C L e h g hg
    unfold run at h
    by_cases hr : pc < size ∧ (NatCode.natByte n size pc).toNat = 0xf3
    · rw [ite_eq_left hr] at h
      split at h
      case h_2 => cases h
      rename_i s l r e0
      split at h
      case isFalse => cases h
      rename_i hfit
      cases h
      rintro evm ⟨stack, memory, hat, hag, hsz, hreg, hout⟩
      obtain ⟨x, s1, rfl, hx, h1⟩ := hag.cons
      obtain ⟨y, rest, rfl, hy, -⟩ := h1.cons
      obtain rfl : x = s := hx.symm
      obtain rfl : y = l := hy.symm
      subst hsz
      have hlt' : pc < (NatCode.ofNat n size).size := by rw [NatCode.size_ofNat]; exact hr.1
      obtain ⟨after, hreach, ha, hb, hc, hd, he, hf, hg2⟩ :=
        returnGA hlt' (byte_of hr.1 hr.2) hg evm hat
      obtain rfl : x = 0 := by
        apply BitVec.eq_of_toNat_eq
        simp [hfit.1]
      obtain rfl : y = 32 := by
        apply BitVec.eq_of_toNat_eq
        simp [hfit.2.1]
      refine ⟨after, hreach, ha, hb, by simpa using hc, ?_, he, hf, hg2⟩
      rw [hd]
      have hhold : Holds (memoryExtend memory (extendMemory memory.size [(0, 32)]).expandBy) 0
          (wordBytes (eval message.calldata e)) :=
        Holds.memoryExtend hout _
      have hh := hhold.2
      rw [size_wordBytes] at hh
      exact hh
    · rw [ite_eq_right hr] at h
      split at h
      case h_2 => cases h
      rename_i pc' as' rs' out' msz' c hs
      cases hrun : run n size f pc' as' rs' out' msz' with
      | none => rw [hrun] at h; cases h
      | some r =>
        obtain ⟨C', L', e'⟩ := r
        rw [hrun] at h
        cases h
        exact SpecGA.seq (step_ok hfork hs (by omega))
          (SpecGA.consequence (ih pc' as' rs' out' msz' C' L' e' hrun (g - c) (by omega))
            (fun _ h => h) fun _ h => by rwa [show g - c - C' = g - (c + C') by omega] at h)

end Mldsa44J2

namespace Mldsa44J2
open EthLib.Base (Fork U256)
open EthLib.Execution.Evm EthLib.Execution.Evm.Logic GasCosts


theorem and_or (a b c : U256) : (a ||| b) &&& c = (a &&& c) ||| (b &&& c) := by
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_or]
  cases a[i] <;> cases b[i] <;> cases c[i] <;> rfl

theorem mask_bit (i : Nat) (hi : i < 256) :
    (6277101735386680763835789423207666416102355444464034512895 : U256)[i] = decide (i < 192) := by
  rw [BitVec.getElem_eq_testBit_toNat _ i hi,
    show (6277101735386680763835789423207666416102355444464034512895 : U256).toNat = 2^192 - 1 by decide +kernel,
    Nat.testBit_two_pow_sub_one]

theorem shl64_zero (v : U256) : (v <<< 64) = 0#256 ↔ (v &&& (6277101735386680763835789423207666416102355444464034512895 : U256)) = 0#256 := by
  constructor
  · intro h
    ext i hi
    by_cases hi2 : i < 192
    · have h2 := congrArg (fun w : U256 => w[i + 64]'(by omega)) h
      simp only [BitVec.getElem_shiftLeft] at h2
      simp only [BitVec.getElem_and, mask_bit i hi, hi2, decide_true, Bool.and_true]
      simpa using h2
    · simp only [BitVec.getElem_and]
      rw [mask_bit i hi, decide_eq_false hi2]
      simp
  · intro h
    ext i hi
    by_cases hi2 : 64 ≤ i
    · have h2 := congrArg (fun w : U256 => w[i - 64]'(by omega)) h
      simp only [BitVec.getElem_and, mask_bit (i - 64) (by omega)] at h2
      simp only [BitVec.getElem_shiftLeft]
      simp [hi2, show i - 64 < 192 by omega] at h2 ⊢
      exact h2
    · simp [BitVec.getElem_shiftLeft, hi2]

theorem shl64 (v : U256) : bitwiseShl 64 v = v <<< 64 := rfl
theorem shl128 (v : U256) : bitwiseShl 128 v = v <<< 128 := rfl
theorem shl192 (v : U256) : bitwiseShl 192 v = v <<< 192 := rfl
theorem shr192 (v : U256) : bitwiseShr 192 v = v >>> 192 := rfl
theorem shr256 (v : U256) : bitwiseShr 256 v = 0 := rfl

/-- The mismatch word is zero exactly when every compared pair agrees: for the
17 junction rows and the 8 rows past them, the given word and the computed word
agree on their low three lanes, and the challenge word equals the word assembled
from the top lanes of the first four computed words. -/
def Conditions (cd : ByteArray) : Prop :=
      (∀ i, i < 17 →
        ((loadWord cd (3020 + 32 * i) 32 ^^^
          (loadWord cd (2412 + 24 * i) 32 ^^^
            (((6277101735386680763495507056286727952638980837032266301440 : U256) &&& loadWord cd (4492 + 8 * i) 32) |||
              (((340282366920938463444927863358058659840 : U256) &&& loadWord cd (4212 + 8 * i) 32) |||
                ((18446744073709551615 : U256) &&& loadWord cd (3932 + 8 * i) 32))))) &&&
          (6277101735386680763835789423207666416102355444464034512895 : U256)) = 0) ∧
      (∀ i, 17 ≤ i → i < 25 →
        ((loadWord cd (3020 + 32 * i) 32 ^^^ loadWord cd (2412 + 24 * i) 32) &&&
          (6277101735386680763835789423207666416102355444464034512895 : U256)) = 0) ∧
      loadWord cd 4652 32 =
        ((loadWord cd 3116 32 >>> 192) |||
          (((loadWord cd 3084 32 >>> 192) <<< 64) |||
            (((loadWord cd 3052 32 >>> 192) <<< 128) |||
              ((loadWord cd 3020 32 >>> 192) <<< 192))))

theorem components_of_zero (cd : ByteArray) (h : eval cd outE = 0) : Conditions cd := by
  rw [show (0 : U256) = 0#256 from rfl] at h
  simp only [outE, eval, shl64, shl128, shl192, shr192, shr256, BitVec.or_eq_zero_iff,
    BitVec.xor_eq_zero_iff] at h
  obtain ⟨-, hchal, hdiffer⟩ := h
  rw [shl64_zero] at hdiffer
  simp only [and_or, BitVec.or_eq_zero_iff] at hdiffer
  obtain ⟨h24, h23, h22, h21, h20, h19, h18, h17, h16, h15, h14, h13, h12, h11, h10, h9,
    h8, h7, h6, h5, h4, h3, h2, h1, h0, -⟩ := hdiffer
  refine ⟨fun i hi => match i, hi with
    | 0, _ => h0
    | 1, _ => h1
    | 2, _ => h2
    | 3, _ => h3
    | 4, _ => h4
    | 5, _ => h5
    | 6, _ => h6
    | 7, _ => h7
    | 8, _ => h8
    | 9, _ => h9
    | 10, _ => h10
    | 11, _ => h11
    | 12, _ => h12
    | 13, _ => h13
    | 14, _ => h14
    | 15, _ => h15
    | 16, _ => h16
    | _ + 17, hi => absurd hi (by omega), fun i hi1 hi2 => ?_, hchal⟩
  interval_cases i <;>
    first
      | exact h17
      | exact h18
      | exact h19
      | exact h20
      | exact h21
      | exact h22
      | exact h23
      | exact h24

theorem functional_mp (cd : ByteArray) (h : eval cd outE = 0) : Conditions cd :=
  components_of_zero cd h

theorem functional_mpr (cd : ByteArray) (h : Conditions cd) : eval cd outE = 0 := by
  obtain ⟨h17, h25, hchal⟩ := h
  rw [show (0 : U256) = 0#256 from rfl]
  simp only [outE, eval, shl64, shl128, shl192, shr192, shr256, BitVec.or_eq_zero_iff,
    BitVec.xor_eq_zero_iff]
  refine ⟨rfl, hchal, ?_⟩
  rw [shl64_zero]
  simp only [and_or, BitVec.or_eq_zero_iff]
  have h0 : ∀ i, i < 17 →
        ((loadWord cd (3020 + 32 * i) 32 ^^^
          (loadWord cd (2412 + 24 * i) 32 ^^^
            (((6277101735386680763495507056286727952638980837032266301440 : U256) &&& loadWord cd (4492 + 8 * i) 32) |||
              (((340282366920938463444927863358058659840 : U256) &&& loadWord cd (4212 + 8 * i) 32) |||
                ((18446744073709551615 : U256) &&& loadWord cd (3932 + 8 * i) 32))))) &&& (6277101735386680763835789423207666416102355444464034512895 : U256)) = 0 := by
    exact h17
  have h1 : ∀ i, 17 ≤ i → i < 25 →
        ((loadWord cd (3020 + 32 * i) 32 ^^^ loadWord cd (2412 + 24 * i) 32) &&& (6277101735386680763835789423207666416102355444464034512895 : U256)) = 0 := by
    exact h25
  refine ⟨h1 24 (by norm_num) (by norm_num), h1 23 (by norm_num) (by norm_num),
    h1 22 (by norm_num) (by norm_num), h1 21 (by norm_num) (by norm_num),
    h1 20 (by norm_num) (by norm_num), h1 19 (by norm_num) (by norm_num),
    h1 18 (by norm_num) (by norm_num), h1 17 (by norm_num) (by norm_num),
    h0 16 (by norm_num), h0 15 (by norm_num), h0 14 (by norm_num), h0 13 (by norm_num),
    h0 12 (by norm_num), h0 11 (by norm_num), h0 10 (by norm_num), h0 9 (by norm_num),
    h0 8 (by norm_num), h0 7 (by norm_num), h0 6 (by norm_num), h0 5 (by norm_num),
    h0 4 (by norm_num), h0 3 (by norm_num), h0 2 (by norm_num), h0 1 (by norm_num),
    h0 0 (by norm_num), by simp⟩

theorem functional (cd : ByteArray) : eval cd outE = 0 ↔ Conditions cd :=
  ⟨functional_mp cd, functional_mpr cd⟩

/-- For every call data, the runtime code of `units/MLDSA44J2Checks.hex` at
`nconsigny/evm-pq-verifiers@1329b29` halts with no error exactly when the frame
starts with at least 3,996 gas, then with 3,996 gas spent, a 32-byte output and
its state and substate unchanged; with less gas it halts with an error. The
output word is zero exactly when every compared pair of call-data words agrees
on the lanes the unit compares. -/
theorem result :
    ∀ (fork : Fork), .shapella ≤ fork →
    ∀ (message : Message fork) (gas : Nat) (state : EthLib.Execution.State.TransactionState)
      (substate : Substate) (returnData : ByteArray) (bound : Nat)
      (runChild : MessageRunner fork Nat bound) (evm : Evm fork Nat)
      (within : GasMeter.gasHeld evm.gas ≤ bound),
      At (NatCode.ofNat (nat_lit 0x610320610bcc605837610340610eec6144a037604061122c6107403777ffffffffffffffff000000000000000000000000000000006fffffffffffffffff000000000000000067ffffffffffffffff5f614510518216614628518416176147405185161761096c35186058511817614518518216614630518416176147485185161761098435186078511817614520518216614638518416176147505185161761099c3518609851181761452851821661464051841617614758518516176109b4351860b851181761453051821661464851841617614760518516176109cc351860d851181761453851821661465051841617614768518516176109e4351860f851181761454051821661465851841617614770518516176109fc35186101185118176145485182166146605184161761477851851617610a1435186101385118176145505182166146685184161761478051851617610a2c35186101585118176145585182166146705184161761478851851617610a4435186101785118176145605182166146785184161761479051851617610a5c35186101985118176145685182166146805184161761479851851617610a7435186101b8511817614570518216614688518416176147a051851617610a8c35186101d8511817614578518216614690518416176147a851851617610aa435186101f8511817614580518216614698518416176147b051851617610abc35186102185118176145885182166146a0518416176147b851851617610ad435186102385118176145905182166146a8518416176147c051851617610aec3518610258511817610b0435610278511817610b1c35610298511817610b34356102b8511817610b4c356102d8511817610b64356102f8511817610b7c35610318511817610b9435610338511817610bac3561035851181760401b9250505060585160c01c60c01b60785160c01c60801b1760985160c01c60401b1760b85160c01c1761074051181760d85160c01c60c01b60f85160c01c60801b176101185160c01c60401b176101385160c01c1761076051186101001c175f5260205ff3) (nat_lit 784)) message 0 [] .empty gas state substate returnData evm →
      ∃ s, runFrame (step fork) (step_decreases fork) bound runChild evm within = .ok s ∧
        (s.error = none ↔ 3996 ≤ gas) ∧
        (s.error = none → s.running = false ∧ s.gas = gas - 3996 ∧
          s.state = state ∧ s.substate = substate ∧
          ∃ w : U256, s.output = wordBytes w ∧
            (w = 0 ↔
              (∀ i, i < 17 →
                ((loadWord message.calldata (3020 + 32 * i) 32 ^^^
                  (loadWord message.calldata (2412 + 24 * i) 32 ^^^
                    (((6277101735386680763495507056286727952638980837032266301440 : U256) &&&
                        loadWord message.calldata (4492 + 8 * i) 32) |||
                      (((340282366920938463444927863358058659840 : U256) &&&
                          loadWord message.calldata (4212 + 8 * i) 32) |||
                        ((18446744073709551615 : U256) &&&
                          loadWord message.calldata (3932 + 8 * i) 32))))) &&&
                  (6277101735386680763835789423207666416102355444464034512895 : U256)) = 0) ∧
              (∀ i, 17 ≤ i → i < 25 →
                ((loadWord message.calldata (3020 + 32 * i) 32 ^^^
                    loadWord message.calldata (2412 + 24 * i) 32) &&&
                  (6277101735386680763835789423207666416102355444464034512895 : U256)) = 0) ∧
              loadWord message.calldata 4652 32 =
                ((loadWord message.calldata 3116 32 >>> 192) |||
                  (((loadWord message.calldata 3084 32 >>> 192) <<< 64) |||
                    (((loadWord message.calldata 3052 32 >>> 192) <<< 128) |||
                      ((loadWord message.calldata 3020 32 >>> 192) <<< 192)))))) := by
  intro fork hfork message gas state substate returnData bound runChild evm within start
  have hrun : run codeN 784 784 0 [] [] none 0 = some (3996, 32, outE) := run_code
  have hs : ∀ g, 3996 ≤ g → SpecGA fork
      (At (NatCode.ofNat codeN (nat_lit 784)) message 0 [] .empty g state substate returnData)
      (Done message outE (g - 3996) state substate) := fun g hg =>
    SpecGA.consequence (run_ok hfork 784 0 [] [] none 0 3996 32 outE hrun g hg)
      (fun _ h => ⟨[], .empty, h, trivial, rfl, ⟨fun r hr => (List.not_mem_nil hr).elim, trivial⟩⟩) fun _ h => h
  have ne := no_error (B := 3996) (runChild := runChild) hs start within
  cases hr : runFrame (step fork) (step_decreases fork) bound runChild evm within with
  | error e => exact absurd hr (ne e)
  | ok s =>
    have low : s.error = none → Done message outE (gas + 3996 - 3996) state substate
        (addGas 3996 s) :=
      fun hok => SpecG.low (hs (gas + 3996) (Nat.le_add_left _ _)).toG (start.addGas 3996) within
        hr hok
    refine ⟨s, rfl, ⟨fun hok => ?_, fun hg => ?_⟩, fun hok => ?_⟩
    · obtain ⟨-, -, -, h, -, -⟩ := low hok
      simp only [addGas] at h
      omega
    · obtain ⟨t, ht, -, he, -⟩ := SpecG.runFrame (hs gas hg).toG start within
      rw [hr] at ht
      cases ht
      exact he
    · obtain ⟨h1, -, h3, h4, h5, h6⟩ := low hok
      simp only [addGas] at h1 h3 h4 h5 h6
      refine ⟨h1, by omega, h5, h6,
        eval message.calldata outE, h3, functional message.calldata⟩

end Mldsa44J2
